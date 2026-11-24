import Gacs.Sec09.ComputingMedium
import Gacs.Sec04_Universal

/-!
# Section 9.2: Self-reference and the rule language

Gács, §9.2, pp. 82–89.

* Remark 9.4: abstract Kleene fixpoint (`kleene_fixpoint`) and its `My-rules` form
  (`myText_fixpoint`).
* `StdSym` / bit-string encoding helpers (`boolToSym`, `encodeBits`, ...).
* Rule-language syntax and semantics (Definitions 9.6–9.14): `NbOffset`, `FieldSlice`,
  `Location`, `LinCond`, `LinTimeOp`, `ParamEnv`, `ElemRule`, `RuleStmt`
  (`guard`/`ite`/`par`/`seqAge`/`cfor`/`pfor`/`writeRun`/`writeParam`/`writeMyRules`), with the
  desugaring theorem `RuleStmt.desugar_equiv`. The `let` construct (Definition 9.9) is not modelled.
* Example 9.10 (`March_0`): `march0Tr`, `march0_sync_step`, and the rule-language fragment
  `march0AgePrevRule`.

The former monolithic files each carried a copy of this syntax; the copy from
`Sec09_RuleInterpreter.lean` (a strict superset) is the one kept here, moved from namespace
`Gacs.Sec09.Interpreter` to `Gacs.Sec09`. Theorem 9.2 itself is not yet formalized.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ## Section 9.2: The Rule Language, Self-Simulation, and Theorem 9.2 -/

/-! ### Remark 9.4: Self-Simulation / Kleene Fixpoint Theorem -/

/-- **Remark 9.4 (Kleene Fixpoint / Recursion Theorem):**
Given a universal evaluator `u : Prog → Input → Option Out` and an s-m-n / diagonalization
operator `smn : Prog → Prog → Prog` such that for any computable program transformer
`τ : Prog → Prog` there is a code `e_τ` satisfying `u (smn e_τ p) x = u (τ (smn p p)) x`,
there exists a fixed-point program `q` with `∀ x, u q x = u (τ q) x`. -/
theorem kleene_fixpoint {Prog Input Out : Type*}
    (u : Prog → Input → Option Out)
    (smn : Prog → Prog → Prog)
    (τ : Prog → Prog)
    (hdiag : ∃ e : Prog, ∀ (p : Prog) (x : Input), u (smn e p) x = u (τ (smn p p)) x) :
    ∃ q : Prog, ∀ x : Input, u q x = u (τ q) x := by
  obtain ⟨e, he⟩ := hdiag
  exact ⟨smn e e, fun x => he e x⟩

/-- **Remark 9.4 (`MyText()` / `My-rules` form):**
In a language whose evaluator passes the program's own text as `My-rules` (Definition 9.14),
any transformer `τ` has an immediate self-referential fixed point `q_τ` satisfying
`evalWithSelf q_τ x = u (τ q_τ) x`. -/
theorem myText_fixpoint {Prog Input Out : Type*}
    (u : Prog → Input → Option Out)
    (evalWithSelf : (Prog → Input → Option Out) → Prog → Input → Option Out)
    (hself : ∀ f p x, evalWithSelf f p x = f p x)
    (τ : Prog → Prog) (q : Prog) :
    evalWithSelf (fun myText x => u (τ myText) x) q = fun x => u (τ q) x := by
  funext x
  exact hself _ q x

/-! ### Bit-String / `StdSym` Encoding Helpers -/

/-- Encode a `Bool` as `.zero` / `.one`. -/
def boolToSym : Bool → StdSym
  | false => .zero
  | true  => .one

/-- Decode `.one` to `true`, everything else to `false`. -/
def symToBool : StdSym → Bool
  | .one => true
  | _    => false

@[simp] theorem symToBool_boolToSym (b : Bool) : symToBool (boolToSym b) = b := by
  cases b <;> rfl

theorem boolToSym_ne_hash (b : Bool) : boolToSym b ≠ .hash := by cases b <;> decide
theorem boolToSym_ne_star (b : Bool) : boolToSym b ≠ .star := by cases b <;> decide

/-- Encode `BitString Cap` as a length-`Cap` list of `.zero`/`.one` symbols. -/
def encodeBits {Cap : ℕ} (v : BitString Cap) : List StdSym :=
  List.ofFn fun i : Fin Cap => boolToSym (v i)

@[simp] theorem encodeBits_length {Cap : ℕ} (v : BitString Cap) :
    (encodeBits v).length = Cap := by simp [encodeBits]

theorem encodeBits_no_hash {Cap : ℕ} (v : BitString Cap) :
    ∀ a ∈ encodeBits v, a ≠ .hash := by
  intro a ha
  simp only [encodeBits, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  exact boolToSym_ne_hash _

theorem encodeBits_no_star {Cap : ℕ} (v : BitString Cap) :
    ∀ a ∈ encodeBits v, a ≠ .star := by
  intro a ha
  simp only [encodeBits, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  exact boolToSym_ne_star _

/-! ### Full Rule Language Syntax and Semantics (Definitions 9.6–9.14 & Example 9.10) -/

/-- Neighbor offset `j ∈ {-1, 0, 1}` (Notation 9.5). -/
inductive NbOffset : Type
  | left  : NbOffset
  | self  : NbOffset
  | right : NbOffset
  deriving DecidableEq, Repr

/-- Select neighbor state `r_j` from `(r_{-1}, r_0, r_1)`. -/
def NbOffset.select {S : Type*} (r : S × S × S) : NbOffset → S
  | .left  => r.1
  | .self  => r.2.1
  | .right => r.2.2

/-- Contiguous bit-slice field `F = [start, start + len)`. -/
structure FieldSlice where
  start : ℕ
  len   : ℕ
  deriving DecidableEq, Repr

namespace FieldSlice

/-- Read little-endian binary natural number in slice `F` of `s : BitString Cap`. -/
def readNat {Cap : ℕ} (F : FieldSlice) (s : BitString Cap) : ℕ :=
  ∑ i ∈ Finset.range F.len,
    if h : F.start + i < Cap then (if s ⟨F.start + i, h⟩ then 2 ^ i else 0) else 0

/-- Write natural number `v` (mod `2^F.len`) in little-endian binary into slice `F` of `s`. -/
def writeNat {Cap : ℕ} (F : FieldSlice) (v : ℕ) (s : BitString Cap) : BitString Cap :=
  fun j =>
    if F.start ≤ j.1 ∧ j.1 < F.start + F.len then
      Nat.testBit v (j.1 - F.start)
    else
      s j

lemma sum_two_pow_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma sum_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i + 1 = (2 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith

theorem readNat_lt_two_pow_len {Cap : ℕ} (F : FieldSlice) (s : BitString Cap) :
    F.readNat s < 2 ^ F.len := by
  unfold readNat
  have hle : (∑ i ∈ Finset.range F.len,
      if h : F.start + i < Cap then (if s ⟨F.start + i, h⟩ then 2 ^ i else 0) else 0) ≤
      ∑ i ∈ Finset.range F.len, 2 ^ i := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> first | exact Nat.zero_le _ | exact le_refl _
  have hgeom := sum_two_pow_nat F.len
  omega

theorem readNat_lt_two_pow_cap {Cap : ℕ} (F : FieldSlice) (s : BitString Cap) :
    F.readNat s < 2 ^ Cap := by
  unfold readNat
  have hsplit : (∑ i ∈ Finset.range F.len,
      if h : F.start + i < Cap then (if s ⟨F.start + i, h⟩ then 2 ^ i else 0) else 0) ≤
      ∑ i ∈ Finset.range Cap, 2 ^ i := by
    have h1 : ∀ i ∈ Finset.range F.len,
        (if h : F.start + i < Cap then (if s ⟨F.start + i, h⟩ then 2 ^ i else 0) else 0) ≤
        if i < Cap then 2 ^ i else 0 := by
      intro i _
      split_ifs <;> first | exact le_refl _ | exact Nat.zero_le _ | omega
    calc (∑ i ∈ Finset.range F.len, _)
        ≤ ∑ i ∈ Finset.range F.len, (if i < Cap then 2 ^ i else 0) := Finset.sum_le_sum h1
      _ ≤ ∑ i ∈ Finset.range Cap, 2 ^ i := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact hi.2
        · intro _ _ _; exact Nat.zero_le _
  have hgeom := sum_two_pow_nat Cap
  omega

theorem writeNat_outside {Cap : ℕ} (F : FieldSlice) (v : ℕ) (s : BitString Cap)
    {j : Fin Cap} (hj : j.1 < F.start ∨ F.start + F.len ≤ j.1) :
    F.writeNat v s j = s j := by
  unfold writeNat
  have : ¬ (F.start ≤ j.1 ∧ j.1 < F.start + F.len) := by omega
  simp [this]

end FieldSlice

/-- Definition 9.11 (Location): a track `F` over an address interval `[lo, hi)`. -/
structure Location where
  field : FieldSlice
  lo    : ℕ
  hi    : ℕ
  deriving DecidableEq, Repr

def Location.space (L : Location) : Set ℕ := { a | L.lo ≤ a ∧ a < L.hi }

/-- Definition 9.6 (Linear condition): `∑ a_i * val(F_i^{j_i}) ≤ b`. -/
structure LinCond where
  terms : List (ℤ × NbOffset × FieldSlice)
  bound : ℤ
  deriving DecidableEq, Repr

def LinCond.eval {Cap : ℕ} (c : LinCond) (r : BitString Cap × BitString Cap × BitString Cap) :
    Bool :=
  decide ((c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum ≤ c.bound)

/-- Linear-time field operations (Definitions 9.6 & 9.14, matching `Sec09_RuleLanguage.lean`). -/
inductive LinTimeOp : Type
  | const (v : ℕ) : LinTimeOp
  | copy (j : NbOffset) (F : FieldSlice) : LinTimeOp
  | addConst (j : NbOffset) (F : FieldSlice) (c : ℕ) : LinTimeOp
  | addMod (j : NbOffset) (F : FieldSlice) (c m : ℕ) : LinTimeOp
  | add (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | sub (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | mul (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | div (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | mod (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | paramAt (paramIdx : ℕ) (addrField : FieldSlice) (offset : ℕ) : LinTimeOp
  | myRulesAt (addrField : FieldSlice) (offset : ℕ) : LinTimeOp
  deriving DecidableEq, Repr

/-- Named parameter environment `Param_1 = s_1, ...` plus `My-rules` (Definition 9.14). -/
structure ParamEnv where
  params  : List (List ℕ)
  myRules : List ℕ
  deriving DecidableEq, Repr

def LinTimeOp.eval {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) : LinTimeOp → ℕ
  | .const v => v
  | .copy j F => F.readNat (j.select r)
  | .addConst j F c => F.readNat (j.select r) + c
  | .addMod j F c m => if m = 0 then 0 else (F.readNat (j.select r) + c) % m
  | .add j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) + F₂.readNat (j₂.select r)
  | .sub j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) - F₂.readNat (j₂.select r)
  | .mul j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) * F₂.readNat (j₂.select r)
  | .div j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) / F₂.readNat (j₂.select r)
  | .mod j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) % F₂.readNat (j₂.select r)
  | .paramAt idx aF off =>
      let a := aF.readNat r.2.1
      (env.params.getD idx []).getD (a - off) 0
  | .myRulesAt aF off =>
      let a := aF.readNat r.2.1
      env.myRules.getD (a - off) 0

/-- Elementary rule `if C_1 ∧ ... ∧ C_k then F ← f(...)` (Definition 9.6). -/
structure ElemRule where
  conds  : List LinCond
  target : FieldSlice
  rhs    : LinTimeOp
  deriving DecidableEq, Repr

def ElemRule.apply {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) (rl : ElemRule) (acc : BitString Cap) :
    BitString Cap :=
  if rl.conds.all (·.eval r) then
    rl.target.writeNat (rl.rhs.eval env r) acc
  else
    acc

def evalElemRules {Cap : ℕ} (env : ParamEnv) (rules : List ElemRule)
    (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) : BitString Cap :=
  rules.foldl (fun s rl => rl.apply env r s) acc

theorem evalElemRules_append {Cap : ℕ} (env : ParamEnv) (rs₁ rs₂ : List ElemRule)
    (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) :
    evalElemRules env (rs₁ ++ rs₂) r acc = evalElemRules env rs₂ r (evalElemRules env rs₁ r acc) := by
  simp [evalElemRules, List.foldl_append]

/-- Linear condition `lo ≤ F.self ∧ F.self < hi`. -/
def inRangeConds (F : FieldSlice) (lo hi : ℕ) : List LinCond :=
  if hi = 0 then [{ terms := [], bound := -1 }]
  else
    [ { terms := [(-1, .self, F)], bound := -(lo : ℤ) },
      { terms := [(1, .self, F)],  bound := (hi - 1 : ℤ) } ]

theorem inRangeConds_eval {Cap : ℕ} (F : FieldSlice) (lo hi : ℕ)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (inRangeConds F lo hi).all (·.eval r) = decide (lo ≤ F.readNat r.2.1 ∧ F.readNat r.2.1 < hi) := by
  unfold inRangeConds
  split_ifs with h0
  · subst h0; simp [LinCond.eval]
  · simp only [List.all_cons, List.all_nil, Bool.and_true, LinCond.eval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, NbOffset.select]
    by_cases h1 : lo ≤ F.readNat r.2.1 <;> by_cases h2 : F.readNat r.2.1 < hi <;>
      simp [h1, h2]

/-- Negation of a single linear condition `∑ a_i F_i ≤ b` is `∑ (-a_i) F_i ≤ -b - 1`. -/
def LinCond.neg (c : LinCond) : LinCond :=
  { terms := c.terms.map fun (a, j, F) => (-a, j, F), bound := -c.bound - 1 }

theorem LinCond.neg_eval {Cap : ℕ} (c : LinCond)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    c.neg.eval r = !c.eval r := by
  unfold LinCond.neg LinCond.eval
  have hsum : ((c.terms.map fun (a, j, F) => (-a, j, F)).map
      fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum =
      -(c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum := by
    induction c.terms with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨a, j, F⟩
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsum]
  by_cases h : (c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum ≤ c.bound
  · have h2 : ¬ (-(c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum ≤ -c.bound - 1) := by omega
    simp [h, h2]
  · have h2 : -(c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum ≤ -c.bound - 1 := by omega
    simp [h, h2]

/-- Full structured Rule Language (Definitions 9.7–9.14), including `ite` (single-cond branching),
`cfor` (priority conditional list), `pfor`, `seqAge`, `Write`, `Write-param`, and `Write-myRules`. -/
inductive RuleStmt : Type
  | skip : RuleStmt
  | elem (rl : ElemRule) : RuleStmt
  | guard (cs : List LinCond) (body : RuleStmt) : RuleStmt
  | ite (c : LinCond) (thenBr elseBr : RuleStmt) : RuleStmt
  | par (s₁ s₂ : RuleStmt) : RuleStmt
  | seqAge (ageF : FieldSlice) (t₁ t₂ t₃ : ℕ) (s₁ s₂ : RuleStmt) : RuleStmt
  | cfor (branches : List (LinCond × RuleStmt)) : RuleStmt
  | pfor (stmts : List RuleStmt) : RuleStmt
  | writeRun (addrF targetF : FieldSlice) (Q a m n v₀ v₁ : ℕ) : RuleStmt
  | writeParam (addrF targetF : FieldSlice) (Q a len paramIdx : ℕ) : RuleStmt
  | writeMyRules (addrF targetF : FieldSlice) (Q a len : ℕ) : RuleStmt
  deriving Repr

/-- Direct denotational semantics of structured `RuleStmt`. -/
def RuleStmt.eval {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    RuleStmt → BitString Cap → BitString Cap
  | .skip, acc => acc
  | .elem rl, acc => rl.apply env r acc
  | .guard cs body, acc => if cs.all (·.eval r) then body.eval env r acc else acc
  | .ite c tBr eBr, acc => if c.eval r then tBr.eval env r acc else eBr.eval env r acc
  | .par s₁ s₂, acc => s₂.eval env r (s₁.eval env r acc)
  | .seqAge ageF t₁ t₂ t₃ s₁ s₂, acc =>
      let acc₁ := if (inRangeConds ageF t₁ t₂).all (·.eval r) then s₁.eval env r acc else acc
      if (inRangeConds ageF t₂ t₃).all (·.eval r) then s₂.eval env r acc₁ else acc₁
  | .cfor [], acc => acc
  | .cfor ((c, br) :: rest), acc =>
      if c.eval r then br.eval env r acc else (RuleStmt.cfor rest).eval env r acc
  | .pfor stmts, acc => stmts.foldl (fun a s => s.eval env r a) acc
  | .writeRun addrF targetF Q a m n v₀ v₁, acc =>
      let acc₁ :=
        if (inRangeConds addrF a (min Q (a + m))).all (·.eval r) then
          targetF.writeNat v₀ acc
        else acc
      if (inRangeConds addrF (a + m) (min Q (a + m + n))).all (·.eval r) then
        targetF.writeNat v₁ acc₁
      else acc₁
  | .writeParam addrF targetF Q a len paramIdx, acc =>
      if (inRangeConds addrF a (min Q (a + len))).all (·.eval r) then
        targetF.writeNat ((LinTimeOp.paramAt paramIdx addrF a).eval env r) acc
      else acc
  | .writeMyRules addrF targetF Q a len, acc =>
      if (inRangeConds addrF a (min Q (a + len))).all (·.eval r) then
        targetF.writeNat ((LinTimeOp.myRulesAt addrF a).eval env r) acc
      else acc

/-- Translation of any structured `RuleStmt` into a flat priority list of `ElemRule`s. -/
def RuleStmt.desugar : RuleStmt → List ElemRule
  | .skip => []
  | .elem rl => [rl]
  | .guard cs body => body.desugar.map fun rl => { rl with conds := cs ++ rl.conds }
  | .ite c tBr eBr =>
      (tBr.desugar.map fun rl => { rl with conds := c :: rl.conds }) ++
      (eBr.desugar.map fun rl => { rl with conds := c.neg :: rl.conds })
  | .par s₁ s₂ => s₁.desugar ++ s₂.desugar
  | .seqAge ageF t₁ t₂ t₃ s₁ s₂ =>
      (s₁.desugar.map fun rl => { rl with conds := inRangeConds ageF t₁ t₂ ++ rl.conds }) ++
      (s₂.desugar.map fun rl => { rl with conds := inRangeConds ageF t₂ t₃ ++ rl.conds })
  | .cfor [] => []
  | .cfor ((c, br) :: rest) =>
      (br.desugar.map fun rl => { rl with conds := c :: rl.conds }) ++
      ((RuleStmt.cfor rest).desugar.map fun rl => { rl with conds := c.neg :: rl.conds })
  | .pfor stmts => stmts.flatMap RuleStmt.desugar
  | .writeRun addrF targetF Q a m n v₀ v₁ =>
      [ { conds := inRangeConds addrF a (min Q (a + m)), target := targetF, rhs := .const v₀ },
        { conds := inRangeConds addrF (a + m) (min Q (a + m + n)), target := targetF, rhs := .const v₁ } ]
  | .writeParam addrF targetF Q a len paramIdx =>
      [ { conds := inRangeConds addrF a (min Q (a + len)),
          target := targetF, rhs := .paramAt paramIdx addrF a } ]
  | .writeMyRules addrF targetF Q a len =>
      [ { conds := inRangeConds addrF a (min Q (a + len)),
          target := targetF, rhs := .myRulesAt addrF a } ]

private lemma evalElemRules_map_guard {Cap : ℕ} (env : ParamEnv) (cs : List LinCond)
    (rs : List ElemRule) (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) :
    evalElemRules env (rs.map fun rl => { rl with conds := cs ++ rl.conds }) r acc =
      if cs.all (·.eval r) then evalElemRules env rs r acc else acc := by
  induction rs generalizing acc with
  | nil => simp [evalElemRules]
  | cons rl rest ih =>
    have hstep : evalElemRules env
        ((rl :: rest).map fun rl => { rl with conds := cs ++ rl.conds }) r acc =
        evalElemRules env (rest.map fun rl => { rl with conds := cs ++ rl.conds }) r
          (ElemRule.apply env r { rl with conds := cs ++ rl.conds } acc) := rfl
    rw [hstep]
    by_cases hc : cs.all (·.eval r) = true
    · have happ : ElemRule.apply env r { rl with conds := cs ++ rl.conds } acc =
          ElemRule.apply env r rl acc := by
        simp [ElemRule.apply, List.all_append, hc]
      rw [happ, ih]; simp [hc, evalElemRules]
    · have happ : ElemRule.apply env r { rl with conds := cs ++ rl.conds } acc = acc := by
        simp [ElemRule.apply, List.all_append, hc]
      rw [happ, ih]; simp [hc]

/-- **Desugaring Soundness (Section 9.2, lines 3911–3912):**
Every structured `RuleStmt` (including `ite`, `cfor`, `pfor`, `seqAge`, `Write`, `Write-param`,
`Write-myRules`) is semantically equivalent to its desugared list of elementary rules. -/
theorem RuleStmt.desugar_equiv {Cap : ℕ} (env : ParamEnv) :
    ∀ (s : RuleStmt) (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap),
      evalElemRules env s.desugar r acc = s.eval env r acc
  | .skip, _, _ => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .elem rl, r, acc => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .guard cs body, r, acc => by
      simp only [desugar, RuleStmt.eval, evalElemRules_map_guard]
      rw [RuleStmt.desugar_equiv env body r acc]
  | .ite c tBr eBr, r, acc => by
      simp only [desugar, evalElemRules_append, RuleStmt.eval]
      have h1 := evalElemRules_map_guard env [c] tBr.desugar r acc
      have h2 := evalElemRules_map_guard env [c.neg] eBr.desugar r
        (evalElemRules env (tBr.desugar.map fun rl => { rl with conds := c :: rl.conds }) r acc)
      simp only [List.singleton_append, List.all_cons, List.all_nil, Bool.and_true,
        LinCond.neg_eval] at h1 h2
      rw [h2, h1]
      cases hc : c.eval r
      · simp [RuleStmt.desugar_equiv env eBr r acc]
      · simp [RuleStmt.desugar_equiv env tBr r acc]
  | .par s₁ s₂, r, acc => by
      simp only [desugar, RuleStmt.eval, evalElemRules_append]
      rw [RuleStmt.desugar_equiv env s₁ r acc, RuleStmt.desugar_equiv env s₂ r _]
  | .seqAge ageF t₁ t₂ t₃ s₁ s₂, r, acc => by
      simp only [desugar, RuleStmt.eval, evalElemRules_append, evalElemRules_map_guard]
      rw [RuleStmt.desugar_equiv env s₁ r acc, RuleStmt.desugar_equiv env s₂ r _]
  | .cfor [], _, _ => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .cfor ((c, br) :: rest), r, acc => by
      simp only [desugar, evalElemRules_append, RuleStmt.eval]
      have h1 := evalElemRules_map_guard env [c] br.desugar r acc
      have h2 := evalElemRules_map_guard env [c.neg] (RuleStmt.cfor rest).desugar r
        (evalElemRules env (br.desugar.map fun rl => { rl with conds := c :: rl.conds }) r acc)
      simp only [List.singleton_append, List.all_cons, List.all_nil, Bool.and_true,
        LinCond.neg_eval] at h1 h2
      rw [h2, h1]
      cases hc : c.eval r
      · simp [RuleStmt.desugar_equiv env (.cfor rest) r acc]
      · simp [RuleStmt.desugar_equiv env br r acc]
  | .pfor [], _, _ => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .pfor (st :: rest), r, acc => by
      simp only [desugar, List.flatMap_cons, evalElemRules_append, RuleStmt.eval, List.foldl_cons]
      rw [RuleStmt.desugar_equiv env st r acc]
      simpa [desugar, RuleStmt.eval] using RuleStmt.desugar_equiv env (.pfor rest) r _
  | .writeRun addrF targetF Q a m n v₀ v₁, r, acc => by
      simp [desugar, evalElemRules, RuleStmt.eval, ElemRule.apply, LinTimeOp.eval]
  | .writeParam addrF targetF Q a len paramIdx, r, acc => by
      simp [desugar, evalElemRules, RuleStmt.eval, ElemRule.apply]
  | .writeMyRules addrF targetF Q a len, r, acc => by
      simp [desugar, evalElemRules, RuleStmt.eval, ElemRule.apply]

/-! ### Example 9.10: Algorithm 9.1 (`March_0`) Expressed in the Rule Language -/

/-- Cell state for `Algorithm 9.1: rule March_0` (Example 9.10, p. 87). -/
structure MarchCell (S : Type*) (U : ℕ) where
  cur  : S
  prev : S
  age  : Fin U
  deriving DecidableEq

def marchReady {U : ℕ} (a b : Fin U) : Bool :=
  b.1 = a.1 ∨ b.1 = (a.1 + 1) % U

def march0Tr {S : Type*} {U : ℕ} (hU : 0 < U) (Tr₂ : DetTr S) : DetTr (MarchCell S U) :=
  fun (rL, rC, rR) =>
    let pick (nb : MarchCell S U) : S := if nb.age = rC.age then nb.cur else nb.prev
    if marchReady rC.age rL.age && marchReady rC.age rR.age then
      { prev := rC.cur
        cur  := Tr₂ (pick rL, rC.cur, pick rR)
        age  := ⟨(rC.age.1 + 1) % U, Nat.mod_lt _ hU⟩ }
    else
      rC

theorem march0_sync_step {S : Type*} {U : ℕ} (hU : 0 < U) (Tr₂ : DetTr S)
    (ξ prevξ : ℤ → S) (a : Fin U) :
    stepZ (march0Tr hU Tr₂) (fun x => ⟨ξ x, prevξ x, a⟩) =
      fun x => ⟨stepZ Tr₂ ξ x, ξ x, ⟨(a.1 + 1) % U, Nat.mod_lt _ hU⟩⟩ := by
  funext x; simp [stepZ, march0Tr, marchReady]

/-- Exact `RuleStmt` encoding of the age-advance & `Prev ← Cur` skeleton of `March_0`
(Example 9.10) for synchronized neighbors (`Age_j = Age`), demonstrating `addMod` & `par`. -/
def march0AgePrevRule (curF prevF ageF : FieldSlice) (U : ℕ) : RuleStmt :=
  let eqAge (j : NbOffset) : List LinCond :=
    [ { terms := [(1, j, ageF), (-1, .self, ageF)], bound := 0 },
      { terms := [(-1, j, ageF), (1, .self, ageF)], bound := 0 } ]
  .guard (eqAge .left ++ eqAge .right)
    (.par (.elem { conds := [], target := prevF, rhs := .copy .self curF })
          (.elem { conds := [], target := ageF,  rhs := .addMod .self ageF 1 U }))

end Gacs.Sec09
