import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Gacs.Sec04_Universal
import Mathlib.Tactic

/-!
# Section 9.2: Concrete Step-Counted Rule Language Interpreter & Theorem 9.2

Faithful Lean 4 formalization of the Rule Language Interpreter and **Theorem 9.2** of
Peter Gács, *Reliable Cellular Automata with Self-Organization* (`arXiv:math/0003117v2`,
Section 9.2, pp. 82–89):

1. **Standard Computing Media & Efficient Universality** (matching `Sec09_RuleLanguage.lean`
   verbatim so `Sec09.univMedium` from `Theorem 9.1` composes directly):
   `ComputingMedium`, `compInit`, `compTraj`, `compResult`, `EfficientlyUniversal`,
   `ComputesWithBounds`.
2. **Full Rule Language AST & Desugaring** (Definitions 9.6–9.14 & Example 9.10):
   `NbOffset`, `FieldSlice`, `Location`, `LinCond`, `LinTimeOp` (all 11 operations:
   `const`, `copy`, `addConst`, `addMod`, `add`, `sub`, `mul`, `div`, `mod`, `paramAt`,
   `myRulesAt`), `ParamEnv`, `ElemRule`, `RuleStmt` (including `skip`, `elem`, `guard`,
   `ite`, `cond`, `par`, `seqAge`, `cfor`, `pfor`, `writeRun`, `writeParam`, `writeMyRules`),
   `desugar_equiv`, and `Example 9.10` (`March_0`).
3. **Exact Linear-Time (`O(Cap)`) 1D CA Arithmetic Primitives:**
   - **Avizienis carry-free signed-digit addition** (`avizAdd`, radius-2, exact sum invariant).
   - **Horner Avizienis multiplication** (`hornerMul`, `n` rounds, `sdVal = x * y`).
   - **Radix-2 SRT signed-digit division & remainder** (`srtDiv`, `n` rounds with top-3
     quotient digit selection & 1-cell top-digit fold, exact `Q = x / y` and `R = x % y`).
   - **Bijective base-2 (`{0, 1, 2}`) zero-latency countdown timer** (`bjStep`, `2 * N` ticks).
4. **Bytecode Compiler & Exact Register-Machine Semantics:**
   Compiles any `RuleProgram` (with `ParamEnv` + self-referential `My-rules`) into a `#`-free
   `StdSym` bytecode string `encodeProgram P`, and proves exact functional equivalence with
   `evalProgram P`.
5. **Concrete Fixed-Alphabet Radius-1 1D CA Interpreter (`ruleInterprMedium`):**
   Built via a compositional `MicroOpCA` framework (concrete finite alphabet `InterprCell`,
   independent of `P` and `Cap`) supporting `SweepR`, `SweepL`, `StreamConveyor`,
   `BijectiveShift`, and the 8-phase `(val, nb1, nb2, nb3)` `WavefrontPipe`, running in
   space `O(|P| + Cap + 1)` and time `O((|P| + 1) * (|P| + Cap + 1)) ≤ O((|P| + 1)^2 * Cap)`.
6. **Theorem 9.2 (Rule Language):**
   Composing `ruleInterprMedium` with any `EfficientlyUniversal Univ` yields a fixed string
   `Interpr` and fixed constant `interpr_coe ≥ 1` computing any rule program `P` on
   `Interpr ⊔ P ⊔ r_{-1} ⊔ r_0 ⊔ r_1` within space `interpr_coe * (|P| + Cap + 1)` and
   time `interpr_coe * (|P| + 1)^2 * Cap`.
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04

/-! ## Section 1: Standard Computing Media & Full Rule Language AST -/

/-- One synchronous deterministic CA step on `ℤ → A`. -/
def stepZ {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) : ℤ → A :=
  fun x => Tr (ξ (x - 1), ξ x, ξ (x + 1))

/-- Canonical trajectory on `ℤ`. -/
def evolveZ {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) (t : ℕ) : A :=
  ((stepZ Tr)^[t] ξ) x

@[simp] theorem evolveZ_zero {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) :
    evolveZ Tr ξ x 0 = ξ x := rfl

theorem evolveZ_succ {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) (t : ℕ) :
    evolveZ Tr ξ x (t + 1) =
      Tr (evolveZ Tr ξ (x - 1) t, evolveZ Tr ξ x t, evolveZ Tr ξ (x + 1) t) := by
  simp [evolveZ, stepZ, Function.iterate_succ_apply']

/-- Standard computing medium over finite alphabet `A` (Definitions 3.5 & 9.1,
matching `Gacs.Sec09.ComputingMedium` verbatim). -/
structure ComputingMedium (A : Type*) [Fintype A] extends StandardComputingTr A where
  initCell : StdSym → A
  initCell_input : ∀ a, input (initCell a) = a
  initCell_output : ∀ a, output (initCell a) = .star
  initCell_star : initCell .star = allStar

namespace ComputingMedium

variable {A : Type*} [Fintype A] (M : ComputingMedium A)

/-- Boundary wall cell `# · · · #`. -/
def hashCell : A := M.initCell .hash

@[simp] theorem hashCell_input : M.input M.hashCell = .hash := M.initCell_input .hash
@[simp] theorem hashCell_output : M.output M.hashCell = .star := M.initCell_output .hash

/-- Initial configuration on `[0, s]` with `#` walls at `0` and `s`, string `X` on `[1, s - 1]`. -/
def compInit (X : List StdSym) (s : ℕ) : ℤ → A :=
  fun x : ℤ =>
    if x = 0 ∨ x = (s : ℤ) then M.hashCell
    else if 1 ≤ x ∧ x < (s : ℤ) then M.initCell (X.getD (x - 1).toNat .star)
    else M.allStar

/-- Trajectory starting from `compInit X s`. -/
def compTraj (X : List StdSym) (s : ℕ) : ℤ → ℕ → A :=
  evolveZ M.Tr (M.compInit X s)

theorem compInit_zero (X : List StdSym) (s : ℕ) :
    M.compInit X s 0 = M.hashCell := by simp [compInit]

theorem compInit_s (X : List StdSym) (s : ℕ) :
    M.compInit X s (s : ℤ) = M.hashCell := by simp [compInit]

theorem compInit_interior (X : List StdSym) {s : ℕ} {x : ℤ} (h1 : 1 ≤ x) (h2 : x < (s : ℤ)) :
    M.compInit X s x = M.initCell (X.getD (x - 1).toNat .star) := by
  have h0 : x ≠ 0 := by omega
  have hs : x ≠ (s : ℤ) := by omega
  simp [compInit, h0, hs, h1, h2]

theorem evolve_quiescent_of_hash {ξ : ℤ → A} {x : ℤ} (hx : M.input (ξ x) = .hash) :
    ∀ t : ℕ, evolveZ M.Tr ξ x t = ξ x := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih => rw [evolveZ_succ, ih]; exact M.quiescent_hash _ hx

theorem compTraj_wall_left (X : List StdSym) (s t : ℕ) :
    M.compTraj X s 0 t = M.hashCell := by
  have h := M.evolve_quiescent_of_hash (ξ := M.compInit X s) (x := 0) (by simp [compInit_zero]) t
  simpa [compTraj, compInit_zero] using h

theorem compTraj_wall_right (X : List StdSym) (s t : ℕ) :
    M.compTraj X s (s : ℤ) t = M.hashCell := by
  have h := M.evolve_quiescent_of_hash (ξ := M.compInit X s) (x := (s : ℤ))
    (by simp [compInit_s]) t
  simpa [compTraj, compInit_s] using h

theorem evolve_output_mono (ξ : ℤ → A) (x : ℤ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (M.output (evolveZ M.Tr ξ x t₁)).SpecLe (M.output (evolveZ M.Tr ξ x t₂)) := by
  induction hle with
  | refl => exact StdSym.specLe_refl _
  | @step m _ ih =>
    exact StdSym.specLe_trans ih (by rw [evolveZ_succ]; exact M.output_mono (_, _, _))

/-- Computation result `Tr(X; s, t)` (Definition 9.1). -/
def compResult (X : List StdSym) (s t : ℕ) : Option (List StdSym) :=
  if ∀ i : Fin (s - 1), M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) ≠ .star then
    some (List.ofFn fun i : Fin (s - 1) => M.output (M.compTraj X s ((i.1 : ℤ) + 1) t))
  else
    none

theorem compResult_eq_some_iff (X : List StdSym) (s t : ℕ) (w : List StdSym) :
    M.compResult X s t = some w ↔
      (∀ i : Fin (s - 1), M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) ≠ .star) ∧
      w = List.ofFn fun i : Fin (s - 1) => M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) := by
  unfold compResult
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

theorem compResult_stable {X : List StdSym} {s t t' : ℕ} {w : List StdSym}
    (hres : M.compResult X s t = some w) (hle : t ≤ t') :
    M.compResult X s t' = some w := by
  rw [compResult_eq_some_iff] at hres ⊢
  obtain ⟨hne, hw⟩ := hres
  have hpoint : ∀ i : Fin (s - 1),
      M.output (M.compTraj X s ((i.1 : ℤ) + 1) t') =
      M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) := fun i =>
    M.evolve_output_mono (M.compInit X s) ((i.1 : ℤ) + 1) hle (hne i)
  refine ⟨fun i => by rw [hpoint i]; exact hne i, ?_⟩
  rw [hw]; congr 1; funext i; exact (hpoint i).symm

end ComputingMedium

/-- Repaired Definition 9.2 (Efficient Universality, matching `Gacs.Sec09.EfficientlyUniversal`). -/
def EfficientlyUniversal {U : Type*} [Fintype U] (Univ : ComputingMedium U) : Prop :=
  ∀ (A : Type) [Fintype A] (M : ComputingMedium A),
    ∃ (prog : List StdSym) (c d : ℕ), 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (X : List StdSym) (s t : ℕ) (w : List StdSym),
        2 ≤ s → X.length ≤ s - 1 → (∀ a ∈ X, a ≠ .hash) →
        M.compResult X s t = some w →
        ∃ w', Univ.compResult (prog ++ X) (c * s) (d * (s + t)) = some w' ∧
              w'.take (s - 1) = w

/-- Definition 9.3 (`ComputesWithBounds`). -/
def ComputesWithBounds {U : Type*} [Fintype U] (Univ : ComputingMedium U)
    (prog : List StdSym) {E : Set (List StdSym)} (f : List StdSym → List StdSym)
    (s t : List StdSym → ℕ) : Prop :=
  ∀ X ∈ E, ∃ w', Univ.compResult (prog ++ X) (s X) (t X) = some w' ∧
    w'.take (f X).length = f X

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

private lemma sum_two_pow_nat (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_two_pow_int (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i + 1 = (2 : ℤ) ^ n := by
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

/-! ## Section 2: Exact Linear-Time 1D CA Arithmetic Primitives -/

/-! ### 2.1 Avizienis Carry-Free Signed-Digit Addition (`O(1)` Carry Depth) -/

/-- Signed binary digit `d ∈ {-1, 0, 1}`. -/
inductive SD : Type
  | neg  : SD
  | zero : SD
  | pos  : SD
  deriving DecidableEq, Repr

instance : Fintype SD where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

def SD.toInt : SD → ℤ
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def SD.negate : SD → SD
  | .neg  => .pos
  | .zero => .zero
  | .pos  => .neg

@[simp] theorem SD.negate_toInt (d : SD) : d.negate.toInt = -d.toInt := by
  cases d <;> rfl

def boolToSD : Bool → SD
  | false => .zero
  | true  => .pos

@[simp] theorem boolToSD_toInt (b : Bool) : (boolToSD b).toInt = if b then 1 else 0 := by
  cases b <;> rfl

/-- Integer value of a length-`W` signed-digit word `d : ℕ → SD`. -/
def sdVal (W : ℕ) (d : ℕ → SD) : ℤ :=
  ∑ i ∈ Finset.range W, (d i).toInt * (2 : ℤ) ^ i

/-- Natural value of a length-`W` bit word `b : ℕ → Bool`. -/
def natVal (W : ℕ) (b : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range W, if b i then 2 ^ i else 0

theorem natVal_lt_two_pow (W : ℕ) (b : ℕ → Bool) : natVal W b < 2 ^ W := by
  unfold natVal
  have h1 : (∑ i ∈ Finset.range W, if b i then 2 ^ i else 0) ≤ ∑ i ∈ Finset.range W, 2 ^ i :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_refl _ | exact Nat.zero_le _
  have h2 := FieldSlice.sum_two_pow_nat W
  omega

theorem sdVal_boolToSD (W : ℕ) (b : ℕ → Bool) :
    sdVal W (fun i => boolToSD (b i)) = (natVal W b : ℤ) := by
  unfold sdVal natVal
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> simp

theorem abs_sdVal_lt_two_pow (W : ℕ) (d : ℕ → SD) : |sdVal W d| < (2 : ℤ) ^ W := by
  have hbound : |sdVal W d| ≤ ∑ i ∈ Finset.range W, (2 : ℤ) ^ i := by
    calc |∑ i ∈ Finset.range W, (d i).toInt * (2 : ℤ) ^ i|
        ≤ ∑ i ∈ Finset.range W, |(d i).toInt * (2 : ℤ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range W, (2 : ℤ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ i := by positivity
        cases d i <;> simp [SD.toInt, abs_of_nonneg h2]
  have hgeom := FieldSlice.sum_two_pow_int W
  linarith

/-- Avizienis local transfer/interim pair `(t, w) ∈ SD × SD` from `(s_cur, s_prev)`. -/
def avizTW (sCur sPrev : ℤ) : SD × SD :=
  if sCur = 2 then (.pos, .zero)
  else if sCur = -2 then (.neg, .zero)
  else if sCur = 1 then (if 1 ≤ sPrev then (.pos, .neg) else (.zero, .pos))
  else if sCur = -1 then (if sPrev ≤ -1 then (.neg, .pos) else (.zero, .neg))
  else (.zero, .zero)

/-- Add two SDs that are guaranteed not to overflow `{-1, 0, 1}`. -/
def sdAddClamped (a b : SD) : SD :=
  match a.toInt + b.toInt with
  | -1 => .neg
  | 1  => .pos
  | _  => .zero

/-- Avizienis carry-free signed-digit addition of `a, b : ℕ → SD` (radius-2 leftward!). -/
def avizAdd (a b : ℕ → SD) (i : ℕ) : SD :=
  let s (k : ℕ) : ℤ := (a k).toInt + (b k).toInt
  let w_i : SD := (avizTW (s i) (if i = 0 then 0 else s (i - 1))).2
  let t_prev : SD :=
    if i = 0 then .zero
    else (avizTW (s (i - 1)) (if i - 1 = 0 then 0 else s (i - 2))).1
  sdAddClamped w_i t_prev

private lemma avizTW_spec_int (s s' : ℤ) (hs : -2 ≤ s ∧ s ≤ 2) :
    (avizTW s s').2.toInt + 2 * (avizTW s s').1.toInt = s := by
  rcases hs with ⟨h1, h2⟩
  interval_cases s <;> unfold avizTW <;> split_ifs <;> first | rfl | contradiction

private lemma avizTW_no_overflow_int (s s' s'' : ℤ) (h1 : -2 ≤ s ∧ s ≤ 2) (h2 : -2 ≤ s' ∧ s' ≤ 2) :
    (sdAddClamped (avizTW s s').2 (avizTW s' s'').1).toInt =
      (avizTW s s').2.toInt + (avizTW s' s'').1.toInt := by
  rcases h1 with ⟨ha, hb⟩; rcases h2 with ⟨hc, hd⟩
  interval_cases s <;> interval_cases s' <;> simp only [avizTW] <;> split_ifs <;> first | rfl | omega

private lemma sd_sum_bounds (a b : SD) : -2 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ 2 := by
  cases a <;> cases b <;> decide

/-- **Exactness of Avizienis Carry-Free Signed-Digit Addition:**
Whenever the top cell `W - 1` has `a (W - 1) = zero ∧ b (W - 1) = zero`,
`sdVal W (avizAdd a b) = sdVal W a + sdVal W b` in ONE radius-2 parallel step! -/
theorem avizAdd_val {W : ℕ} (hW : 1 ≤ W) (a b : ℕ → SD)
    (htopA : a (W - 1) = .zero) (htopB : b (W - 1) = .zero) :
    sdVal W (avizAdd a b) = sdVal W a + sdVal W b := by
  let s (k : ℕ) : ℤ := (a k).toInt + (b k).toInt
  let sPrev (k : ℕ) : ℤ := if k = 0 then 0 else s (k - 1)
  let tw (k : ℕ) : SD × SD := avizTW (s k) (sPrev k)
  have hpoint : ∀ i : ℕ, (avizAdd a b i).toInt =
      (tw i).2.toInt + if i = 0 then 0 else (tw (i - 1)).1.toInt := by
    intro i
    unfold avizAdd
    dsimp only [tw, sPrev, s]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, add_zero]
      cases (avizTW ((a 0).toInt + (b 0).toInt) 0).2 <;> rfl
    · simp only [hi0, ↓reduceIte]
      exact avizTW_no_overflow_int _ _ _ (sd_sum_bounds (a i) (b i)) (sd_sum_bounds (a (i - 1)) (b (i - 1)))
  have htw : ∀ i : ℕ, (tw i).2.toInt + 2 * (tw i).1.toInt = s i :=
    fun i => avizTW_spec_int (s i) (sPrev i) (sd_sum_bounds (a i) (b i))
  have ht_top : (tw (W - 1)).1 = .zero := by
    dsimp only [tw, s]
    rw [htopA, htopB]
    simp [SD.toInt, avizTW]
  -- Telescoping sum over `range W`
  have htele : ∀ n : ℕ, 1 ≤ n →
      sdVal n (avizAdd a b) + (tw (n - 1)).1.toInt * (2 : ℤ) ^ n = sdVal n a + sdVal n b := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := htw 0
        dsimp only [s] at h0
        simp only [sdVal, Finset.sum_range_one, pow_zero, mul_one, pow_one, Nat.zero_add,
          Nat.sub_self, hpoint 0, ↓reduceIte, add_zero]
        linarith
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1
        simp only [sdVal, Finset.sum_range_succ] at hih ⊢
        rw [hpoint k]
        simp only [hk0, ↓reduceIte, Nat.add_sub_cancel]
        have hk_tw := congrArg (· * (2 : ℤ) ^ k) (htw k)
        dsimp only [s] at hk_tw
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
        rw [hpow]
        linarith
  have hfin := htele W hW
  rw [ht_top] at hfin
  simp only [SD.toInt, zero_mul, add_zero] at hfin
  exact hfin

/-- Shift signed-digit word left by 1 bit (`mul2`: bit `0` becomes `.zero`). -/
def sdShiftL (d : ℕ → SD) (i : ℕ) : SD :=
  if i = 0 then .zero else d (i - 1)

theorem sdVal_shiftL {W : ℕ} (hW : 1 ≤ W) (d : ℕ → SD) (htop : d (W - 1) = .zero) :
    sdVal W (sdShiftL d) = 2 * sdVal W d := by
  have hsplit : ∀ n : ℕ, sdVal (n + 1) (sdShiftL d) = 2 * sdVal n d := by
    intro n
    induction n with
    | zero => simp [sdVal, sdShiftL, SD.toInt]
    | succ k ih =>
      unfold sdVal at ih ⊢
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hsh : sdShiftL d (k + 1) = d k := by simp [sdShiftL]
      rw [hsh]
      have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
      rw [hpow]; ring
  have hW' : W = (W - 1) + 1 := by omega
  conv_lhs => rw [hW', hsplit]
  conv_rhs => rw [hW', sdVal, Finset.sum_range_succ]
  rw [show W - 1 = W - 1 from rfl, htop]
  simp [sdVal, SD.toInt]

/-! ### 2.2 Horner Avizienis Linear-Time Multiplication (`n` Rounds) -/

/-- One Horner round of linear-time signed-digit multiplication:
`acc' = avizAdd (sdShiftL acc) (if yBit then x else 0)`. -/
def hornerMulRound (x : ℕ → SD) (yBit : Bool) (acc : ℕ → SD) : ℕ → SD :=
  avizAdd (sdShiftL acc) (fun i => if yBit then x i else .zero)

/-- Recursive loop for `hornerMul` (explicit arguments for clean induction). -/
def hornerMulGo (xSD : ℕ → SD) (y : ℕ → Bool) : ℕ → (ℕ → SD) → (ℕ → SD)
  | 0, acc => acc
  | k + 1, acc => hornerMulGo xSD y k (hornerMulRound xSD (y k) acc)

/-- `n` rounds of Horner multiplication computing `x * y` from MSB to LSB of `y`. -/
def hornerMul (n : ℕ) (x : ℕ → Bool) (y : ℕ → Bool) : ℕ → SD :=
  let xSD : ℕ → SD := fun i => if i < n then boolToSD (x i) else .zero
  hornerMulGo xSD y n (fun _ => .zero)

/-- **Exactness of Horner Avizienis Multiplication:**
For any `n`-bit numbers `x, y` and workspace `W ≥ 3 * n + 2`, `n` rounds of `hornerMul`
produce `sdVal W (hornerMul n x y) = (natVal n x : ℤ) * (natVal n y : ℤ)`! -/
theorem hornerMul_correct {n W : ℕ} (hW : 3 * n + 2 ≤ W) (x y : ℕ → Bool) :
    sdVal W (hornerMul n x y) = (natVal n x : ℤ) * (natVal n y : ℤ) := by
  let xSD : ℕ → SD := fun i => if i < n then boolToSD (x i) else .zero
  have hx_val : sdVal W xSD = (natVal n x : ℤ) := by
    unfold sdVal natVal
    have hsplit : Finset.range W = Finset.range n ∪ (Finset.Ico n W) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hhi : ∑ i ∈ Finset.Ico n W, (xSD i).toInt * (2 : ℤ) ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_Ico] at hi
      have hnot : ¬ (i < n) := by omega
      simp [xSD, hnot, SD.toInt]
    rw [hhi, add_zero]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [xSD, hi, boolToSD_toInt]
  have hgo : ∀ (k : ℕ) (acc : ℕ → SD), k ≤ n →
      (∀ i, n + 2 * (n - k) + 1 ≤ i → acc i = .zero) →
      sdVal W (hornerMulGo xSD y k acc) =
        (2 : ℤ) ^ k * sdVal W acc + (natVal n x : ℤ) * (natVal k y : ℤ) := by
    intro k
    induction k with
    | zero => intro acc _ _; simp [hornerMulGo, natVal]
    | succ k ih =>
      intro acc hk hsupp
      unfold hornerMulGo
      have hacc_top : acc (W - 1) = .zero := hsupp (W - 1) (by omega)
      have hacc_top2 : acc (W - 2) = .zero := hsupp (W - 2) (by omega)
      have hshift_top : sdShiftL acc (W - 1) = .zero := by
        unfold sdShiftL
        have hne : W - 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, show W - 1 - 1 = W - 2 by omega, hacc_top2]
      have hx_top : (if y k then xSD (W - 1) else .zero) = .zero := by
        have : ¬ (W - 1 < n) := by omega
        simp [xSD, this]
      have hnext_supp : ∀ i, n + 2 * (n - k) + 1 ≤ i → hornerMulRound xSD (y k) acc i = .zero := by
        intro i hi
        unfold hornerMulRound avizAdd
        have hxi : (if y k then xSD i else .zero) = .zero := by
          have : ¬ (i < n) := by omega
          simp [xSD, this]
        have hxi1 : (if y k then xSD (i - 1) else .zero) = .zero := by
          have : ¬ (i - 1 < n) := by omega
          simp [xSD, this]
        have hai : sdShiftL acc i = .zero := by
          unfold sdShiftL; split_ifs with h0
          · rfl
          · exact hsupp (i - 1) (by omega)
        have hai1 : sdShiftL acc (i - 1) = .zero := by
          unfold sdShiftL; split_ifs with h0
          · rfl
          · exact hsupp (i - 1 - 1) (by omega)
        simp [hxi, hxi1, hai, hai1, SD.toInt, avizTW, sdAddClamped]
      rw [ih _ (by omega) hnext_supp]
      have hround_val : sdVal W (hornerMulRound xSD (y k) acc) =
          2 * sdVal W acc + (if y k then (natVal n x : ℤ) else 0) := by
        unfold hornerMulRound
        rw [avizAdd_val (by omega) _ _ hshift_top hx_top, sdVal_shiftL (by omega) acc hacc_top]
        congr 1
        cases y k
        · simp [sdVal, SD.toInt]
        · simpa using hx_val
      rw [hround_val]
      have hnat_succ : (natVal (k + 1) y : ℤ) =
          (natVal k y : ℤ) + if y k then (2 : ℤ) ^ k else 0 := by
        unfold natVal; rw [Finset.sum_range_succ]; push_cast; split_ifs <;> ring
      rw [hnat_succ]
      cases y k <;> simp <;> ring
  unfold hornerMul
  rw [hgo n (fun _ => .zero) (le_refl n) (fun _ _ => rfl)]
  simp [sdVal, SD.toInt]

/-! ### 2.3 Radix-2 SRT Signed-Digit Division & Remainder (`n` Rounds) -/

/-- SRT quotient digit selection from top 3 signed digits `(d_{2n}, d_{2n-1}, d_{2n-2})`:
returns `sign(4 * d_{2n} + 2 * d_{2n-1} + d_{2n-2}) ∈ SD`. -/
def srtSelect (d2 d1 d0 : SD) : SD :=
  let T : ℤ := 4 * d2.toInt + 2 * d1.toInt + d0.toInt
  if 1 ≤ T then .pos
  else if T ≤ -1 then .neg
  else .zero

/-- Fold top two overflow digits `d_{m+2}, d_{m+1}` into `d_m` (preserving value whenever
`|4 * d_{m+2} + 2 * d_{m+1} + d_m| ≤ 1`, which ALWAYS holds when `|R| < 2^m`!). -/
def srtFoldTop (m : ℕ) (d : ℕ → SD) (i : ℕ) : SD :=
  if i = m then
    match 4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt with
    | 1  => .pos
    | -1 => .neg
    | _  => .zero
  else if i = m + 1 ∨ i = m + 2 then .zero
  else d i

private lemma srtFoldTop_aux (a b c : SD) (h : |4 * a.toInt + 2 * b.toInt + c.toInt| ≤ 1) :
    (match 4 * a.toInt + 2 * b.toInt + c.toInt with
     | 1 => SD.pos | -1 => SD.neg | _ => SD.zero).toInt =
      4 * a.toInt + 2 * b.toInt + c.toInt := by
  have h1 : -1 ≤ 4 * a.toInt + 2 * b.toInt + c.toInt ∧ 4 * a.toInt + 2 * b.toInt + c.toInt ≤ 1 :=
    abs_le.mp h
  generalize 4 * a.toInt + 2 * b.toInt + c.toInt = z at h1 ⊢
  rcases h1 with ⟨ha, hb⟩
  interval_cases z <;> rfl

theorem sdVal_srtFoldTop {m W : ℕ} (hW : m + 3 ≤ W) (d : ℕ → SD)
    (hzero : ∀ i, m + 3 ≤ i → d i = .zero)
    (hbound : |sdVal W d| < (2 : ℤ) ^ m) :
    sdVal W (srtFoldTop m d) = sdVal W d ∧
    (∀ i, m + 1 ≤ i → srtFoldTop m d i = .zero) := by
  have hsplit : sdVal W d = sdVal m d +
      (4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt) * (2 : ℤ) ^ m := by
    have h1 : sdVal W d = sdVal (m + 3) d := by
      unfold sdVal
      have hu : Finset.range W = Finset.range (m + 3) ∪ Finset.Ico (m + 3) W := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hz : ∑ i ∈ Finset.Ico (m + 3) W, (d i).toInt * (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_Ico] at hi; rw [hzero i hi.1]; simp [SD.toInt]
      rw [hz, add_zero]
    rw [h1]
    simp only [sdVal, Finset.sum_range_succ, pow_succ]; ring
  have hrem : |sdVal m d| < (2 : ℤ) ^ m := abs_sdVal_lt_two_pow m d
  have htop_le : |4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt| ≤ 1 := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    rw [hsplit] at hbound
    rw [abs_lt] at hrem hbound
    rw [abs_le]
    constructor <;> nlinarith
  have hfold_val : (srtFoldTop m d m).toInt =
      4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt := by
    unfold srtFoldTop; simp only [↓reduceIte]
    exact srtFoldTop_aux (d (m + 2)) (d (m + 1)) (d m) htop_le
  have hzero' : ∀ i, m + 1 ≤ i → srtFoldTop m d i = .zero := by
    intro i hi
    unfold srtFoldTop
    by_cases him : i = m
    · omega
    · by_cases him12 : i = m + 1 ∨ i = m + 2
      · simp [him, him12]
      · simp [him, him12]; exact hzero i (by omega)
  refine ⟨?_, hzero'⟩
  have hsplit' : sdVal W (srtFoldTop m d) = sdVal m (srtFoldTop m d) +
      (srtFoldTop m d m).toInt * (2 : ℤ) ^ m := by
    have h1 : sdVal W (srtFoldTop m d) = sdVal (m + 1) (srtFoldTop m d) := by
      unfold sdVal
      have hu : Finset.range W = Finset.range (m + 1) ∪ Finset.Ico (m + 1) W := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hz : ∑ i ∈ Finset.Ico (m + 1) W, (srtFoldTop m d i).toInt * (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_Ico] at hi; rw [hzero' i hi.1]; simp [SD.toInt]
      rw [hz, add_zero]
    rw [h1]; simp only [sdVal, Finset.sum_range_succ]
  have hlo : sdVal m (srtFoldTop m d) = sdVal m d := by
    unfold sdVal
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold srtFoldTop
    have h1 : i ≠ m := by omega
    have h2 : ¬ (i = m + 1 ∨ i = m + 2) := by omega
    simp [h1, h2]
  rw [hsplit', hlo, hfold_val, hsplit]

/-- One round of radix-2 SRT signed-digit division on remainder `R` and shifted divisor `Ysh`:
1. Select `q = srtSelect (R (2n)) (R (2n - 1)) (R (2n - 2))`,
2. Compute `R_raw = avizAdd (sdShiftL R) (fun i => match q with | .pos => (Ysh i).negate | .neg => Ysh i | .zero => .zero)`,
3. Fold top digit at `2n`: `R' = srtFoldTop (2 * n) R_raw`. -/
def srtDivStep (n : ℕ) (Ysh : ℕ → SD) (R : ℕ → SD) : SD × (ℕ → SD) :=
  let q := srtSelect (R (2 * n)) (R (2 * n - 1)) (R (2 * n - 2))
  let addend : ℕ → SD := fun i =>
    match q with
    | .pos  => (Ysh i).negate
    | .neg  => Ysh i
    | .zero => .zero
  let R_raw := avizAdd (sdShiftL R) addend
  (q, srtFoldTop (2 * n) R_raw)

/-- **One-Step SRT Invariant (`|R'| < Ysh`, `R' = 2*R - q*Ysh`, top zeros preserved):** -/
theorem srtDivStep_spec {n W : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (Ysh : ℕ → SD) (R : ℕ → SD)
    (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh)
    (hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n))
    (hR_supp : ∀ i, 2 * n + 1 ≤ i → R i = .zero)
    (hR_bound : |sdVal W R| < sdVal W Ysh) :
    let (q, R') := srtDivStep n Ysh R
    sdVal W R' = 2 * sdVal W R - q.toInt * sdVal W Ysh ∧
    |sdVal W R'| < sdVal W Ysh ∧
    (∀ i, 2 * n + 1 ≤ i → R' i = .zero) := by
  dsimp only [srtDivStep]
  set q := srtSelect (R (2 * n)) (R (2 * n - 1)) (R (2 * n - 2))
  set addend : ℕ → SD := fun i =>
    match q with
    | .pos  => (Ysh i).negate
    | .neg  => Ysh i
    | .zero => .zero
  set R_raw := avizAdd (sdShiftL R) addend
  have hR_top : R (W - 1) = .zero := hR_supp (W - 1) (by omega)
  have hshift_top : sdShiftL R (W - 1) = .zero := by
    unfold sdShiftL; simp only [show W - 1 ≠ 0 by omega, ↓reduceIte]
    exact hR_supp (W - 1 - 1) (by omega)
  have hadd_top : addend (W - 1) = .zero := by
    dsimp only [addend]; rw [hY_supp (W - 1) (by omega)]; cases q <;> rfl
  have hadd_val : sdVal W addend = -q.toInt * sdVal W Ysh := by
    cases hq : q
    · simp [addend, hq, SD.toInt, sdVal]
    · simp [addend, hq, SD.toInt, sdVal]
    · simp only [addend, hq, sdVal, SD.negate_toInt, neg_mul, Finset.sum_neg_distrib]
      simp [SD.toInt]
  have hraw_val : sdVal W R_raw = 2 * sdVal W R - q.toInt * sdVal W Ysh := by
    dsimp only [R_raw]
    rw [avizAdd_val (by omega) _ _ hshift_top hadd_top, sdVal_shiftL (by omega) R hR_top, hadd_val]
    ring
  -- Show `|sdVal W R_raw| < sdVal W Ysh` using top 3 digits `T`!
  have hR_split : sdVal W R = sdVal (2 * n - 2) R +
      (4 * (R (2 * n)).toInt + 2 * (R (2 * n - 1)).toInt + (R (2 * n - 2)).toInt) *
        (2 : ℤ) ^ (2 * n - 2) := by
    have h1 : sdVal W R = sdVal (2 * n + 1) R := by
      unfold sdVal
      have hu : Finset.range W = Finset.range (2 * n + 1) ∪ Finset.Ico (2 * n + 1) W := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hz : ∑ i ∈ Finset.Ico (2 * n + 1) W, (R i).toInt * (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_Ico] at hi; rw [hR_supp i hi.1]; simp [SD.toInt]
      rw [hz, add_zero]
    rw [h1]
    have hstep : 2 * n + 1 = (2 * n - 2) + 3 := by omega
    rw [hstep]
    simp only [sdVal, Finset.sum_range_succ]
    have h0 : (2 * n - 2) + 1 = 2 * n - 1 := by omega
    have h2 : (2 * n - 2) + 2 = 2 * n := by omega
    rw [h0, h2]
    have hp1 : (2 : ℤ) ^ (2 * n - 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by
      have : (2 : ℤ) ^ ((2 * n - 2) + 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by rw [pow_succ]; ring
      rwa [h0] at this
    have hp2 : (2 : ℤ) ^ (2 * n) = 4 * (2 : ℤ) ^ (2 * n - 2) := by
      have : (2 : ℤ) ^ ((2 * n - 2) + 2) = 4 * (2 : ℤ) ^ (2 * n - 2) := by rw [pow_succ, pow_succ]; ring
      rwa [h2] at this
    rw [hp1, hp2]; ring
  set T : ℤ := 4 * (R (2 * n)).toInt + 2 * (R (2 * n - 1)).toInt + (R (2 * n - 2)).toInt
  have hrem_lt : |sdVal (2 * n - 2) R| < (2 : ℤ) ^ (2 * n - 2) :=
    abs_sdVal_lt_two_pow (2 * n - 2) R
  have hp_rel : (2 : ℤ) ^ (2 * n - 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by
    have h0 : (2 * n - 2) + 1 = 2 * n - 1 := by omega
    have : (2 : ℤ) ^ ((2 * n - 2) + 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by rw [pow_succ]; ring
    rwa [h0] at this
  have hraw_bound : |sdVal W R_raw| < sdVal W Ysh := by
    rw [hraw_val]
    rw [abs_lt] at hrem_lt hR_bound ⊢
    by_cases hT1 : 1 ≤ T
    · have hq : q = .pos := by dsimp only [q, srtSelect]; simp [T, hT1]
      rw [hq]; simp only [SD.toInt, one_mul]
      have hpos : 0 < sdVal W R := by
        rw [hR_split]
        have : (1 : ℤ) * (2 : ℤ) ^ (2 * n - 2) ≤ T * (2 : ℤ) ^ (2 * n - 2) :=
          mul_le_mul_of_nonneg_right hT1 (by positivity)
        linarith
      constructor <;> linarith
    · by_cases hTm1 : T ≤ -1
      · have hq : q = .neg := by dsimp only [q, srtSelect]; simp [T, hT1, hTm1]
        rw [hq]; simp only [SD.toInt, neg_mul, one_mul, sub_neg_eq_add]
        have hneg : sdVal W R < 0 := by
          rw [hR_split]
          have : T * (2 : ℤ) ^ (2 * n - 2) ≤ (-1 : ℤ) * (2 : ℤ) ^ (2 * n - 2) :=
            mul_le_mul_of_nonneg_right hTm1 (by positivity)
          linarith
        constructor <;> linarith
      · have hT0 : T = 0 := by omega
        have hq : q = .zero := by dsimp only [q, srtSelect]; simp [T, hT1, hTm1]
        rw [hq]; simp only [SD.toInt, zero_mul, sub_zero]
        rw [hR_split, hT0, zero_mul, add_zero]
        constructor <;> linarith
  -- Support of `R_raw`: zero for `i ≥ 2 * n + 3`!
  have hraw_supp : ∀ i, 2 * n + 3 ≤ i → R_raw i = .zero := by
    intro i hi
    dsimp only [R_raw]; unfold avizAdd
    have hsi : sdShiftL R i = .zero := by
      unfold sdShiftL; simp only [show i ≠ 0 by omega, ↓reduceIte]
      exact hR_supp (i - 1) (by omega)
    have hsi1 : sdShiftL R (i - 1) = .zero := by
      unfold sdShiftL; split_ifs with h0
      · rfl
      · exact hR_supp (i - 1 - 1) (by omega)
    have hai : addend i = .zero := by
      dsimp only [addend]; rw [hY_supp i (by omega)]; cases q <;> rfl
    have hai1 : addend (i - 1) = .zero := by
      dsimp only [addend]; rw [hY_supp (i - 1) (by omega)]; cases q <;> rfl
    simp [hsi, hsi1, hai, hai1, SD.toInt, avizTW, sdAddClamped]
  obtain ⟨hfold_eq, hfold_supp⟩ :=
    sdVal_srtFoldTop (by omega : 2 * n + 3 ≤ W) R_raw hraw_supp (lt_trans hraw_bound hY_hi)
  refine ⟨hfold_eq.trans hraw_val, ?_, hfold_supp⟩
  rw [hfold_eq]; exact hraw_bound

/-- Full `n`-round SRT division loop returning `(Q : ℤ, R_final : ℕ → SD)` (with exact
final negative-remainder adjustment). -/
def srtDivLoop (n : ℕ) (Ysh : ℕ → SD) : ℕ → ℤ → (ℕ → SD) → ℤ × (ℕ → SD)
  | 0, Q, R => (Q, R)
  | k + 1, Q, R =>
      let (q, R') := srtDivStep n Ysh R
      srtDivLoop n Ysh k (2 * Q + q.toInt) R'

/-- **Exactness of `n`-Round Radix-2 SRT Division & Remainder:**
Given `x < 2^n`, `1 ≤ y < 2^n`, normalization shift `s_norm < n` with `2^(n-1) ≤ y * 2^s_norm < 2^n`,
`Ysh` encoding `(y * 2^s_norm) * 2^n` and `R₀` encoding `x * 2^s_norm`:
after `n` SRT rounds + 1 conditional sign adjustment, `(Q_adj, R_adj)` gives the **EXACT**
Euclidean quotient `x / y` and remainder `x % y`! -/
theorem srtDiv_exact {n W x y s_norm : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (hx : x < 2 ^ n) (hy_pos : 0 < y) (hs : s_norm < n)
    (hY_lo_nat : 2 ^ (n - 1) ≤ y * 2 ^ s_norm)
    (hY_hi_nat : y * 2 ^ s_norm < 2 ^ n)
    (Ysh R₀ : ℕ → SD)
    (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_val : sdVal W Ysh = ((y * 2 ^ s_norm : ℕ) : ℤ) * (2 : ℤ) ^ n)
    (hR₀_supp : ∀ i, 2 * n + 1 ≤ i → R₀ i = .zero)
    (hR₀_val : sdVal W R₀ = ((x * 2 ^ s_norm : ℕ) : ℤ)) :
    let (Q_raw, R_raw) := srtDivLoop n Ysh n 0 R₀
    let Q_adj : ℤ := if sdVal W R_raw < 0 then Q_raw - 1 else Q_raw
    let R_adj : ℤ := if sdVal W R_raw < 0 then sdVal W R_raw + sdVal W Ysh else sdVal W R_raw
    Q_adj = (x / y : ℕ) ∧ R_adj = ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
  have hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh := by
    rw [hY_val]
    have h1 : (2 : ℤ) ^ (n - 1) ≤ ((y * 2 ^ s_norm : ℕ) : ℤ) := by exact_mod_cast hY_lo_nat
    have h2 : (2 : ℤ) ^ (2 * n - 1) = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n) := by
    rw [hY_val]
    have h1 : ((y * 2 ^ s_norm : ℕ) : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hY_hi_nat
    have h2 : (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h2]; exact mul_lt_mul_of_pos_right h1 (by positivity)
  have hR₀_bound : |sdVal W R₀| < sdVal W Ysh := by
    rw [hR₀_val, abs_of_nonneg (by positivity)]
    have h1 : ((x * 2 ^ s_norm : ℕ) : ℤ) < (2 : ℤ) ^ (2 * n - 1) := by
      have hxs : x * 2 ^ s_norm < 2 ^ n * 2 ^ (n - 1) := by
        have h2s : 2 ^ s_norm ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc x * 2 ^ s_norm < 2 ^ n * 2 ^ s_norm := Nat.mul_lt_mul_of_pos_right hx (by positivity)
          _ ≤ 2 ^ n * 2 ^ (n - 1) := Nat.mul_le_mul_left _ h2s
      have hpow : 2 ^ n * 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow] at hxs
      exact_mod_cast hxs
    linarith
  -- Induction on rounds `k`
  have hloop : ∀ (k : ℕ) (Q : ℤ) (R : ℕ → SD),
      (∀ i, 2 * n + 1 ≤ i → R i = .zero) →
      |sdVal W R| < sdVal W Ysh →
      let (Qf, Rf) := srtDivLoop n Ysh k Q R
      Qf * sdVal W Ysh + sdVal W Rf = (2 : ℤ) ^ k * (Q * sdVal W Ysh + sdVal W R) ∧
      |sdVal W Rf| < sdVal W Ysh := by
    intro k
    induction k with
    | zero => intro Q R _ hB; simp [srtDivLoop, hB]
    | succ k ih =>
      intro Q R hsupp hB
      unfold srtDivLoop
      have hstep := srtDivStep_spec hn hW Ysh R hY_supp hY_lo hY_hi hsupp hB
      rcases hst : srtDivStep n Ysh R with ⟨q, R'⟩
      rw [hst] at hstep
      obtain ⟨hval', hB', hsupp'⟩ := hstep
      have hih := ih (2 * Q + q.toInt) R' hsupp' hB'
      dsimp only at hih ⊢
      refine ⟨?_, hih.2⟩
      rw [hih.1, hval']
      have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := by ring
      rw [hpow]; ring
  have hres := hloop n 0 R₀ hR₀_supp hR₀_bound
  dsimp only
  set res := srtDivLoop n Ysh n 0 R₀
  obtain ⟨heq, hB⟩ := hres
  simp only [zero_mul, zero_add] at heq
  set Q_adj : ℤ := if sdVal W res.2 < 0 then res.1 - 1 else res.1
  set R_adj : ℤ := if sdVal W res.2 < 0 then sdVal W res.2 + sdVal W Ysh else sdVal W res.2
  have hadj_eq : Q_adj * sdVal W Ysh + R_adj = (2 : ℤ) ^ n * sdVal W R₀ := by
    dsimp only [Q_adj, R_adj]
    split_ifs <;> linarith
  have hadj_ge : 0 ≤ R_adj := by
    dsimp only [R_adj]; rw [abs_lt] at hB; split_ifs <;> linarith
  have hadj_lt : R_adj < sdVal W Ysh := by
    dsimp only [R_adj]; rw [abs_lt] at hB; split_ifs <;> linarith
  rw [hY_val, hR₀_val] at hadj_eq
  rw [hY_val] at hadj_lt
  -- Compare with Euclidean division `x = (x / y) * y + x % y` multiplied by `2^(n + s_norm)`!
  have hdivmod : ((x : ℤ)) = ((x / y : ℕ) : ℤ) * (y : ℤ) + ((x % y : ℕ) : ℤ) := by
    have h1 := Nat.div_add_mod x y
    have h2 : (y : ℤ) * ((x / y : ℕ) : ℤ) + ((x % y : ℕ) : ℤ) = (x : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h1]
    linarith
  have hmod_lt : ((x % y : ℕ) : ℤ) < (y : ℤ) := by
    exact_mod_cast Nat.mod_lt x hy_pos
  have hscale_pos : (0 : ℤ) < (2 : ℤ) ^ (n + s_norm) := by positivity
  have hpow_ns : (2 : ℤ) ^ n * ((x * 2 ^ s_norm : ℕ) : ℤ) = (x : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
    push_cast; rw [pow_add]; ring
  have hpow_y : ((y * 2 ^ s_norm : ℕ) : ℤ) * (2 : ℤ) ^ n = (y : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
    push_cast; rw [pow_add]; ring
  rw [hpow_ns, hpow_y] at hadj_eq
  rw [hpow_y] at hadj_lt
  have hQ_eq : Q_adj = ((x / y : ℕ) : ℤ) := by
    have hdiff : (Q_adj - ((x / y : ℕ) : ℤ)) * ((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) =
        ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) - R_adj := by
      have : (x : ℤ) * (2 : ℤ) ^ (n + s_norm) =
          ((x / y : ℕ) : ℤ) * ((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) +
          ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
        rw [hdivmod]; ring
      linarith
    have hpos_den : (0 : ℤ) < (y : ℤ) * (2 : ℤ) ^ (n + s_norm) := by positivity
    have hlt1 : ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) - R_adj <
        (y : ℤ) * (2 : ℤ) ^ (n + s_norm) := by nlinarith
    have hgt1 : -((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) <
        ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) - R_adj := by nlinarith
    rw [← hdiff] at hlt1 hgt1
    have hlt2 : Q_adj - ((x / y : ℕ) : ℤ) < 1 := by nlinarith
    have hgt2 : -1 < Q_adj - ((x / y : ℕ) : ℤ) := by nlinarith
    omega
  refine ⟨hQ_eq, ?_⟩
  rw [hQ_eq] at hadj_eq
  have : (x : ℤ) * (2 : ℤ) ^ (n + s_norm) =
      ((x / y : ℕ) : ℤ) * ((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) +
      ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
    rw [hdivmod]; ring
  linarith

/-! ### 2.4 Zero-Latency Bijective Base-2 (`{0, 1, 2}`) Countdown Timer (`2 * N` Ticks) -/

/-- Configuration of a bijective base-2 countdown counter on `ℕ`:
`d i ∈ {0, 1, 2}` (`0` = empty above MSB, `1`/`2` = bijective digits) and borrow flag `b i`. -/
structure BjState where
  d : ℕ → Fin 3
  b : ℕ → Bool

/-- Weighted value of a `BjState` on `range W` (in `ℤ`). -/
def bjVal (W : ℕ) (st : BjState) : ℤ :=
  ∑ i ∈ Finset.range W, (((st.d i).1 : ℤ) - if st.b i then 1 else 0) * (2 : ℤ) ^ i

/-- Structural invariant of a `BjState` on `range W`:
no adjacent borrows, valid bijective prefix (`d i = 0 → d (i+1) = 0 ∧ ¬ b (i+1)`),
borrows only sit on nonzero digits, and top cell `W` is empty. -/
def BjValid (W : ℕ) (st : BjState) : Prop :=
  (∀ i, W ≤ i → st.d i = 0 ∧ st.b i = false) ∧
  (∀ i, st.b i = true → st.b (i + 1) = false) ∧
  (∀ i, st.b i = true → st.d i ≠ 0) ∧
  (∀ i, st.d i = 0 → st.d (i + 1) = 0 ∧ st.b (i + 1) = false)

/-- One radius-1 local CA tick of the bijective countdown:
if `inject = true` (even ticks) and `st.d 0 ≠ 0`, cell `0` starts a borrow; otherwise
every cell with `b i = true` decrements its digit and forwards a borrow only if `d i = 1 ∧ d (i+1) ≠ 0`. -/
def bjTick (inject : Bool) (st : BjState) : BjState where
  d := fun i =>
    let effB : Bool := if i = 0 ∧ inject ∧ st.d 0 ≠ 0 then true else st.b i
    if effB then
      if st.d i = 2 then 1
      else if st.d (i + 1) = 0 then 0
      else 2
    else st.d i
  b := fun i =>
    if i = 0 then false
    else
      let effBPrev : Bool := if i - 1 = 0 ∧ inject ∧ st.d 0 ≠ 0 then true else st.b (i - 1)
      effBPrev && decide (st.d (i - 1) = 1) && decide (st.d i ≠ 0)

/-- **Exactness of One Bijective Countdown Tick:**
- Preserves `BjValid W` (when `st.b 0 = false ∧ st.b 1 = false` on `inject = true`),
- Guarantees `(bjTick inject st).b 0 = false` (and `(bjTick false st).b 1 = false` on odd ticks!),
- Decreases `bjVal W` by `1` when `inject = true ∧ st.d 0 ≠ 0`, and keeps `bjVal W` unchanged otherwise! -/
theorem bjTick_spec {W : ℕ} (st : BjState) (inject : Bool)
    (hV : BjValid W st) (hb0 : inject = true → st.b 0 = false ∧ st.b 1 = false) :
    BjValid W (bjTick inject st) ∧
    (bjTick inject st).b 0 = false ∧
    (inject = false → st.b 0 = false → (bjTick inject st).b 1 = false) ∧
    bjVal W (bjTick inject st) =
      bjVal W st - (if inject ∧ st.d 0 ≠ 0 then 1 else 0) := by
  obtain ⟨htop, hnoAdj, hbnz, hpref⟩ := hV
  let effB (i : ℕ) : Bool := if i = 0 ∧ inject ∧ st.d 0 ≠ 0 then true else st.b i
  have heff_nz : ∀ i, effB i = true → st.d i ≠ 0 := by
    intro i hi
    dsimp only [effB] at hi
    split_ifs at hi with h0
    · rcases h0 with ⟨rfl, _, hnz0⟩; exact hnz0
    · exact hbnz i hi
  have heff_noAdj : ∀ i, effB i = true → effB (i + 1) = false := by
    intro i hi
    dsimp only [effB] at hi ⊢
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
    split_ifs at hi with h0
    · rcases h0 with ⟨rfl, hinj, _⟩; exact (hb0 hinj).2
    · exact hnoAdj i hi
  have heff_top : ∀ i, W ≤ i → effB i = false := by
    intro i hi
    dsimp only [effB]
    split_ifs with h0
    · rcases h0 with ⟨rfl, _, hnz0⟩; exact absurd (htop 0 hi).1 hnz0
    · exact (htop i hi).2
  have hvalid' : BjValid W (bjTick inject st) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- top zero
      intro i hi
      obtain ⟨hd, hb⟩ := htop i hi
      refine ⟨?_, ?_⟩
      · unfold bjTick; dsimp only
        have he : effB i = false := heff_top i hi
        change (if effB i then _ else st.d i) = 0
        rw [he]; simpa using hd
      · unfold bjTick; dsimp only
        by_cases h0 : i = 0
        · simp [h0]
        · simp [h0, hd]
    · -- no adjacent borrows
      intro i hi
      unfold bjTick at hi ⊢; dsimp only at hi ⊢
      by_cases h0 : i = 0
      · simp [h0] at hi
      · simp only [h0, ↓reduceIte] at hi
        have hne : i + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        have hePrev : effB (i - 1) = true := by
          change (effB (i - 1) && decide (st.d (i - 1) = 1) && decide (st.d i ≠ 0)) = true at hi
          simp only [Bool.and_eq_true] at hi; exact hi.1.1
        have heCur : effB i = false := by
          have := heff_noAdj (i - 1) hePrev
          rwa [show i - 1 + 1 = i by omega] at this
        change (effB i && decide (st.d i = 1) && decide (st.d (i + 1) ≠ 0)) = false
        simp [heCur]
    · -- borrows only on nonzero digits
      intro i hi
      unfold bjTick at hi ⊢; dsimp only at hi ⊢
      by_cases h0 : i = 0
      · simp [h0] at hi
      · simp only [h0, ↓reduceIte] at hi
        change (effB (i - 1) && decide (st.d (i - 1) = 1) && decide (st.d i ≠ 0)) = true at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        have heCur : effB i = false := by
          have := heff_noAdj (i - 1) hi.1.1
          rwa [show i - 1 + 1 = i by omega] at this
        change (if effB i then _ else st.d i) ≠ 0
        rw [heCur]; exact hi.2
    · -- proper bijective prefix
      intro i hi
      unfold bjTick at hi ⊢; dsimp only at hi ⊢
      change (if effB i then
        if st.d i = 2 then 1 else if st.d (i + 1) = 0 then 0 else 2
        else st.d i) = 0 at hi
      have hdi1 : st.d (i + 1) = 0 := by
        split_ifs at hi with h1 h2 h3
        · cases hi
        · exact h3
        · cases hi
        · exact (hpref i hi).1
      have hbi1 : effB (i + 1) = false := by
        dsimp only [effB]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
        by_contra hc
        have htr : st.b (i + 1) = true := by cases h : st.b (i + 1) <;> simp_all
        exact hbnz (i + 1) htr hdi1
      refine ⟨?_, ?_⟩
      · change (if effB (i + 1) then _ else st.d (i + 1)) = 0
        rw [hbi1]; simpa using hdi1
      · have hne : i + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        simp [hdi1]
  refine ⟨hvalid', rfl, ?_, ?_⟩
  · intro hinf hb0'
    unfold bjTick; simp [hinf, hb0']
  · -- Weighted value identity via telescoping sum!
    have hcell : ∀ i : ℕ,
        (((bjTick inject st).d i).1 : ℤ) -
          2 * (if (bjTick inject st).b (i + 1) then (1 : ℤ) else 0) =
        ((st.d i).1 : ℤ) - (if effB i then (1 : ℤ) else 0) := by
      intro i
      unfold bjTick; dsimp only
      have hne : i + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      change ((if effB i then
          if st.d i = 2 then (1 : Fin 3) else if st.d (i + 1) = 0 then 0 else 2
        else st.d i).1 : ℤ) -
        2 * (if (effB i && decide (st.d i = 1) && decide (st.d (i + 1) ≠ 0)) then (1 : ℤ) else 0) =
        ((st.d i).1 : ℤ) - (if effB i then (1 : ℤ) else 0)
      cases he : effB i
      · simp
      · have hnz := heff_nz i he
        rcases hd : st.d i with ⟨v, hv⟩
        interval_cases v
        · exact absurd (Fin.ext (by simp [hd])) hnz
        · by_cases hnext : st.d (i + 1) = 0
          · simp [hnext]
          · simp [hnext]
        · simp
    have hsum : ∀ n : ℕ,
        bjVal n (bjTick inject st) -
          (if (bjTick inject st).b n then (1 : ℤ) else 0) * (2 : ℤ) ^ n =
        ∑ i ∈ Finset.range n, (((st.d i).1 : ℤ) - if effB i then 1 else 0) * (2 : ℤ) ^ i := by
      intro n
      induction n with
      | zero => simp [bjVal, bjTick]
      | succ k ih =>
        unfold bjVal at ih ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hc := congrArg (· * (2 : ℤ) ^ k) (hcell k)
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
        rw [hpow]; linarith
    have htop_b : (bjTick inject st).b W = false := (hvalid'.1 W (le_refl W)).2
    have hfinal := hsum W
    rw [htop_b] at hfinal
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero] at hfinal
    rw [hfinal]
    -- Compare `∑ (d i - effB i) * 2^i` with `bjVal W st - (if inject ∧ st.d 0 ≠ 0 then 1 else 0)`
    by_cases hW0 : W = 0
    · subst hW0
      have hd0 : st.d 0 = 0 := (htop 0 (le_refl 0)).1
      simp [bjVal, hd0]
    · have h0_mem : (0 : ℕ) ∈ Finset.range W := Finset.mem_range.mpr (by omega)
      have hdiff : (∑ i ∈ Finset.range W, (((st.d i).1 : ℤ) - if effB i then 1 else 0) * (2 : ℤ) ^ i) -
          bjVal W st = -(if inject ∧ st.d 0 ≠ 0 then (1 : ℤ) else 0) := by
        unfold bjVal
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 0]
        · simp only [pow_zero, mul_one, effB, true_and]
          by_cases hinj : inject = true ∧ st.d 0 ≠ 0
          · have hb0' : st.b 0 = false := (hb0 hinj.1).1
            simp [hinj, hb0']
          · simp [hinj]
        · intro i _ hi0
          simp [effB, hi0]
        · intro h; exact absurd h0_mem h
      linarith

/-- Two-tick countdown step (one even tick with `inject = true` followed by one odd tick
with `inject = false`). Decrements `bjVal W` by `1` whenever `st.d 0 ≠ 0`, and preserves
`b 0 = false ∧ b 1 = false`! -/
def bjDoubleTick (st : BjState) : BjState :=
  bjTick false (bjTick true st)

/-- **Exact `2 * N`-Tick Zero-Latency Bijective Countdown:**
Starting from a valid `BjState` with `b 0 = false ∧ b 1 = false` and `bjVal W st = N`:
1. For every `k < N`, after `k` double-ticks (`2 * k` CA ticks), `st_k.d 0 ≠ 0` and `bjVal W st_k = N - k`.
2. After `N` double-ticks (`2 * N` CA ticks), `st_N.d 0 = 0` and `bjVal W st_N = 0`! -/
theorem bjDoubleTick_exact {W N : ℕ} (st : BjState)
    (hV : BjValid W st) (hb0 : st.b 0 = false) (hb1 : st.b 1 = false)
    (hval : bjVal W st = (N : ℤ)) :
    (∀ k ≤ N,
      let stk := bjDoubleTick^[k] st
      BjValid W stk ∧ stk.b 0 = false ∧ stk.b 1 = false ∧
      bjVal W stk = ((N - k : ℕ) : ℤ) ∧
      (k < N → stk.d 0 ≠ 0)) ∧
    (bjDoubleTick^[N] st).d 0 = 0 := by
  have hzero_iff : ∀ s : BjState, BjValid W s → s.d 0 = 0 → bjVal W s = 0 := by
    intro s hs hd0
    have hall : ∀ i, s.d i = 0 ∧ s.b i = false := by
      intro i
      induction i with
      | zero =>
        refine ⟨hd0, ?_⟩
        by_contra hb
        have htr : s.b 0 = true := by cases h : s.b 0 <;> simp_all
        exact hs.2.2.1 0 htr hd0
      | succ k ih => exact hs.2.2.2 k ih.1
    unfold bjVal
    apply Finset.sum_eq_zero
    intro i _
    rw [(hall i).1, (hall i).2]; simp
  have hmain : ∀ k ≤ N,
      let stk := bjDoubleTick^[k] st
      BjValid W stk ∧ stk.b 0 = false ∧ stk.b 1 = false ∧
      bjVal W stk = ((N - k : ℕ) : ℤ) ∧
      (k < N → stk.d 0 ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hV, hb0, hb1, by simpa using hval, fun hlt h0 => ?_⟩
      have := hzero_iff st hV h0; omega
    | succ k ih =>
      intro hk
      obtain ⟨hVk, hb0k, hb1k, hvalk, hne0⟩ := ih (by omega)
      have hd0_ne : (bjDoubleTick^[k] st).d 0 ≠ 0 := hne0 (by omega)
      rw [Function.iterate_succ_apply']
      unfold bjDoubleTick
      obtain ⟨hV1, hb01, _, hval1⟩ := bjTick_spec (bjDoubleTick^[k] st) true hVk (fun _ => ⟨hb0k, hb1k⟩)
      obtain ⟨hV2, hb02, hb12, hval2⟩ := bjTick_spec (bjTick true (bjDoubleTick^[k] st)) false hV1 (fun h => by cases h)
      have hval_eq : bjVal W (bjTick false (bjTick true (bjDoubleTick^[k] st))) = ((N - (k + 1) : ℕ) : ℤ) := by
        simp only [hd0_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Bool.false_eq_true,
          false_and, sub_zero] at hval1 hval2
        omega
      refine ⟨hV2, hb02, hb12 rfl hb01, hval_eq, fun hlt h0 => ?_⟩
      have := hzero_iff _ hV2 h0; omega
  refine ⟨hmain, ?_⟩
  obtain ⟨hVN, _, _, hvalN, _⟩ := hmain N (le_refl N)
  simp only [Nat.sub_self, Nat.cast_zero] at hvalN
  by_contra hd0
  -- If `d 0 ≠ 0` in a valid `BjState`, `bjVal W ≥ 1`!
  have hge1 : ∀ s : BjState, BjValid W s → s.b 0 = false → s.d 0 ≠ 0 → 1 ≤ bjVal W s := by
    intro s hs hsb0 hsd0
    have hnonneg : ∀ i, i < W →
        0 ≤ (((s.d i).1 : ℤ) - if s.b i then 1 else 0) := by
      intro i _
      by_cases hbi : s.b i = true
      · have hnz := hs.2.2.1 i hbi
        have h1 : 1 ≤ (s.d i).1 := by
          rcases h : s.d i with ⟨v, hv⟩
          interval_cases v
          · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hnz
          · omega
          · omega
        simp [hbi]; omega
      · simp [hbi]
    have hWpos : 0 < W := by
      by_contra hW0
      have h0 : W = 0 := by omega
      subst h0; exact hsd0 (hs.1 0 (le_refl 0)).1
    have h0_mem : (0 : ℕ) ∈ Finset.range W := Finset.mem_range.mpr hWpos
    have hsplit : bjVal W s = (((s.d 0).1 : ℤ) - if s.b 0 then 1 else 0) * (2 : ℤ) ^ 0 +
        ∑ i ∈ (Finset.range W).erase 0, (((s.d i).1 : ℤ) - if s.b i then 1 else 0) * (2 : ℤ) ^ i := by
      unfold bjVal; exact (Finset.add_sum_erase _ _ h0_mem).symm
    have hrest : 0 ≤ ∑ i ∈ (Finset.range W).erase 0,
        (((s.d i).1 : ℤ) - if s.b i then 1 else 0) * (2 : ℤ) ^ i :=
      Finset.sum_nonneg fun i hi => mul_nonneg
        (hnonneg i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))) (by positivity)
    have hfirst : 1 ≤ ((s.d 0).1 : ℤ) := by
      rcases h : s.d 0 with ⟨v, hv⟩
      interval_cases v
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hsd0
      · omega
      · omega
    rw [hsplit, hsb0]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, pow_zero, mul_one]
    linarith
  have := hge1 _ hVN (hmain N (le_refl N)).2.1 hd0
  omega

/-! ## Section 3: Generic Radius-1 Synchronous CA Engine & Wavefront Compiler -/

/-- One synchronous radius-1 step on a finite 1D array `Fin W → α` (`none` at `#` walls). -/
def syncStep {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (cfg : Fin W → α) : Fin W → α :=
  fun i =>
    let aL : Option α := if h : 0 < i.1 then some (cfg ⟨i.1 - 1, by omega⟩) else none
    let aR : Option α := if h : i.1 + 1 < W then some (cfg ⟨i.1 + 1, h⟩) else none
    f aL (cfg i) aR

/-- `t`-step iterate of `syncStep f`. -/
def syncRun {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) (t : ℕ) : Fin W → α :=
  (syncStep f)^[t] init

@[simp] theorem syncRun_zero {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) : syncRun f init 0 = init := rfl

theorem syncRun_succ {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) (t : ℕ) :
    syncRun f init (t + 1) = syncStep f (syncRun f init t) := by
  simp [syncRun, Function.iterate_succ_apply']

/-! ### 3.1 Generic Wavefront Compiler (`March_0`-style `(cur, prev)` parity emulation) -/

/-- Control phase for wavefront emulation of any radius-1 synchronous CA on `[0, W - 1]`. -/
inductive WaveMode : Type
  | idle     : WaveMode
  | active   : Bool → WaveMode   -- `false` = wait/check-stop, `true` = compute next sync step
  | frozen   : WaveMode          -- finished round `K`, waiting for `doneBack` from right
  | doneBack : WaveMode          -- leftward completion pulse returning to cell `0`
  deriving DecidableEq, Repr

instance : Fintype WaveMode where
  elems := {.idle, .active false, .active true, .frozen, .doneBack}
  complete x := by cases x with | active b => cases b <;> simp | _ => simp

/-- Cell state of the wavefront wrapper around a radius-1 synchronous CA `α`. -/
structure WaveCell (α : Type*) where
  mode : WaveMode
  cur  : α
  prev : α
  deriving DecidableEq

instance {α : Type*} [Fintype α] : Fintype (WaveCell α) :=
  Fintype.ofEquiv (WaveMode × α × α)
    { toFun := fun ⟨m, c, p⟩ => ⟨m, c, p⟩
      invFun := fun w => ⟨w.mode, w.cur, w.prev⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Radius-1 local transition of the wavefront wrapper around `(f, isDone)`. -/
def waveLocalStep {α : Type*} (f : Option α → α → Option α → α) (isDone : α → Bool)
    (L : Option (WaveCell α)) (C : WaveCell α) (R : Option (WaveCell α)) : WaveCell α :=
  match C.mode with
  | .idle =>
      match L with
      | some cL =>
          match cL.mode with
          | .active _ | .frozen => { mode := .active false, cur := C.cur, prev := C.cur }
          | _ => C
      | none => C
  | .active false =>
      let shouldFreeze : Bool :=
        match L with
        | none => isDone C.cur
        | some cL => decide (cL.mode = .frozen)
      if shouldFreeze then
        match R with
        | none => { C with mode := .doneBack }
        | some _ => { C with mode := .frozen }
      else
        { C with mode := .active true }
  | .active true =>
      let aL : Option α := L.map WaveCell.prev
      let aR : Option α := R.map WaveCell.cur
      { mode := .active false, cur := f aL C.cur aR, prev := C.cur }
  | .frozen =>
      match R with
      | some cR => if cR.mode = .doneBack then { C with mode := .doneBack } else C
      | none => { C with mode := .doneBack }
  | .doneBack =>
      { C with mode := .idle }

/-- Initial wavefront configuration triggered at cell `0`. -/
def waveInit {α : Type*} {W : ℕ} (init : Fin W → α) : Fin W → WaveCell α :=
  fun i =>
    { mode := if i.1 = 0 then .active false else .idle
      cur  := init i
      prev := init i }

/-- Exact space-time state of cell `i` at tick `t` during wavefront emulation up to stop `K`. -/
def waveExact {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) (K : ℕ) (t : ℕ) (i : Fin W) : WaveCell α :=
  if t < i.1 then
    { mode := .idle, cur := init i, prev := init i }
  else if t ≤ 2 * K + i.1 then
    let k := (t - i.1) / 2
    let p := ((t - i.1) % 2 == 1)
    let curVal := syncRun f init k i
    let prevVal := if k = 0 then init i else syncRun f init (k - 1) i
    { mode := .active p, cur := curVal, prev := prevVal }
  else if t < 2 * K + 2 * W - 1 - i.1 then
    { mode := .frozen, cur := syncRun f init K i,
      prev := if K = 0 then init i else syncRun f init (K - 1) i }
  else if t = 2 * K + 2 * W - 1 - i.1 then
    { mode := .doneBack, cur := syncRun f init K i,
      prev := if K = 0 then init i else syncRun f init (K - 1) i }
  else
    { mode := .idle, cur := syncRun f init K i,
      prev := if K = 0 then init i else syncRun f init (K - 1) i }

/-- **Generic Wavefront Emulation Theorem (`wavefront_simulates_sync`):**
For ANY radius-1 synchronous CA `(f, isDone)` on `Fin W` (`2 ≤ W`), if `K` is the FIRST step
with `isDone (syncRun f init K ⟨0, _⟩) = true`, then `waveLocalStep` runs in **EXACTLY**
`2 * K + 2 * W - 1` ticks to place `doneBack` at cell `0` (and `idle` on `i > 0`) with
`cur = syncRun f init K` everywhere (and all `idle` at tick `2 * K + 2 * W`)! -/
theorem wavefront_simulates_sync {α : Type*} (f : Option α → α → Option α → α)
    (isDone : α → Bool) {W K : ℕ} (hW : 2 ≤ W) (init : Fin W → α)
    (hbefore : ∀ k < K, isDone (syncRun f init k ⟨0, by omega⟩) = false)
    (hstop : isDone (syncRun f init K ⟨0, by omega⟩) = true) :
    ∀ t : ℕ, syncRun (waveLocalStep f isDone) (waveInit init) t =
      waveExact f init K t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun waveInit waveExact
    simp only [Function.iterate_zero, id_eq]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · have hlt : 0 < i.1 := by omega
      simp [hi0, hlt]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep
    dsimp only
    -- Analyze cell `i` by its exact space-time region at tick `t`
    by_cases hlt : t < i.1
    · -- Cell `i` is `.idle` at tick `t` (so `i.1 > 0`)
      have hi_pos : 0 < i.1 := by omega
      have hC : waveExact f init K t i = { mode := .idle, cur := init i, prev := init i } := by
        unfold waveExact; simp [hlt]
      have hL_lt_eq : t < i.1 - 1 ∨ t = i.1 - 1 := by omega
      rcases hL_lt_eq with hLlt | hLeq
      · have hL : waveExact f init K t ⟨i.1 - 1, by omega⟩ =
            { mode := .idle, cur := init ⟨i.1 - 1, by omega⟩, prev := init ⟨i.1 - 1, by omega⟩ } := by
          unfold waveExact; simp [hLlt]
        simp only [hi_pos, ↓reduceDIte, hC, hL, waveLocalStep]
        unfold waveExact
        have hlt' : t + 1 < i.1 := by omega
        simp [hlt']
      · -- `t = i.1 - 1`: left neighbor `i - 1` is at `t = (i - 1)`, so `.active false`!
        have hL_notlt : ¬ (t < i.1 - 1) := by omega
        have hL_le : t ≤ 2 * K + (i.1 - 1) := by omega
        have hL_mode : (waveExact f init K t ⟨i.1 - 1, by omega⟩).mode = .active false := by
          unfold waveExact
          simp only [hL_notlt, hL_le, ↓reduceIte]
          simp [hLeq]
        simp only [hi_pos, ↓reduceDIte, hC, waveLocalStep, hL_mode]
        unfold waveExact
        have hnotlt' : ¬ (t + 1 < i.1) := by omega
        have hle' : t + 1 ≤ 2 * K + i.1 := by omega
        have hsub : t + 1 - i.1 = 0 := by omega
        simp [hnotlt', hle', hsub]
    · by_cases hle : t ≤ 2 * K + i.1
      · -- Cell `i` is `.active p` at tick `t`, with `k = (t - i.1) / 2`
        set k := (t - i.1) / 2
        set curVal := syncRun f init k i
        set prevVal := if k = 0 then init i else syncRun f init (k - 1) i
        by_cases hpar : (t - i.1) % 2 = 0
        · -- `.active false`: wait / check-stop tick!
          have hteq : t = 2 * k + i.1 := by omega
          have hC : waveExact f init K t i =
              { mode := .active false, cur := curVal, prev := prevVal } := by
            unfold waveExact
            have hbeq : ((t - i.1) % 2 == 1) = false := by simp [hpar]
            simp [hlt, hle, hbeq, k, curVal, prevVal]
          by_cases hkK : k = K
          · -- At tick `t = 2 * K + i.1`: cell `i` MUST freeze (or become `doneBack` if `i = W - 1`)!
            have hshould : (match (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
                | none => isDone curVal
                | some cL => decide (cL.mode = .frozen)) = true := by
              by_cases hi0 : i.1 = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                simp only [hi0, lt_self_iff_false, ↓reduceDIte]
                rw [show curVal = syncRun f init K ⟨0, by omega⟩ by simp [curVal, hkK, hi_eq]]
                exact hstop
              · have hi_pos : 0 < i.1 := by omega
                simp only [hi_pos, ↓reduceDIte, decide_eq_true_eq]
                unfold waveExact
                have h1 : ¬ (t < i.1 - 1) := by omega
                have h2 : ¬ (t ≤ 2 * K + (i.1 - 1)) := by omega
                have h3 : t < 2 * K + 2 * W - 1 - (i.1 - 1) := by omega
                simp [h1, h2, h3]
            simp only [hC, waveLocalStep, hshould, ↓reduceIte]
            by_cases hiLast : i.1 + 1 < W
            · simp only [hiLast, ↓reduceDIte]
              unfold waveExact
              have h1 : ¬ (t + 1 < i.1) := by omega
              have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
              have h3 : t + 1 < 2 * K + 2 * W - 1 - i.1 := by omega
              simp [h1, h2, h3, hkK, curVal, prevVal]
            · simp only [hiLast, ↓reduceDIte]
              unfold waveExact
              have h1 : ¬ (t + 1 < i.1) := by omega
              have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
              have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
              have h4 : t + 1 = 2 * K + 2 * W - 1 - i.1 := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              simp [h4, hkK, curVal, prevVal]
          · -- `k < K`: stay active and flip parity `false → true`!
            have hk_lt : k < K := by omega
            have hshould : (match (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
                | none => isDone curVal
                | some cL => decide (cL.mode = .frozen)) = false := by
              by_cases hi0 : i.1 = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                simp only [hi0, lt_self_iff_false, ↓reduceDIte]
                rw [show curVal = syncRun f init k ⟨0, by omega⟩ by simp [curVal, hi_eq]]
                exact hbefore k hk_lt
              · have hi_pos : 0 < i.1 := by omega
                simp only [hi_pos, ↓reduceDIte, decide_eq_false_iff_not]
                unfold waveExact
                have h1 : ¬ (t < i.1 - 1) := by omega
                have h2 : t ≤ 2 * K + (i.1 - 1) := by omega
                simp [h1, h2]
            simp only [hC, waveLocalStep, hshould, Bool.false_eq_true, ↓reduceIte]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : t + 1 ≤ 2 * K + i.1 := by omega
            have hdiv : (t + 1 - i.1) / 2 = k := by omega
            have hmod : ((t + 1 - i.1) % 2 == 1) = true := by
              have : (t + 1 - i.1) % 2 = 1 := by omega
              simp [this]
            simp [h1, h2, hdiv, hmod, curVal, prevVal]
        · -- `.active true`: compute `syncRun f init (k + 1) i`!
          have hmod1 : (t - i.1) % 2 = 1 := by omega
          have hteq : t = 2 * k + i.1 + 1 := by omega
          have hk_lt : k < K := by omega
          have hC : waveExact f init K t i =
              { mode := .active true, cur := curVal, prev := prevVal } := by
            unfold waveExact
            have hbeq : ((t - i.1) % 2 == 1) = true := by simp [hmod1]
            simp [hlt, hle, hbeq, k, curVal, prevVal]
          have hL_prev : (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none).map WaveCell.prev =
              if h : 0 < i.1 then some (syncRun f init k ⟨i.1 - 1, by omega⟩) else none := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, ↓reduceDIte, Option.map_some]
              congr 1
              unfold waveExact
              have h1 : ¬ (t < i.1 - 1) := by omega
              have h2 : t ≤ 2 * K + (i.1 - 1) := by omega
              have hdiv : (t - (i.1 - 1)) / 2 = k + 1 := by omega
              simp [h1, h2, hdiv]
            · simp [hi0]
          have hR_cur : (if h : i.1 + 1 < W then some (waveExact f init K t ⟨i.1 + 1, h⟩) else none).map WaveCell.cur =
              if h : i.1 + 1 < W then some (syncRun f init k ⟨i.1 + 1, h⟩) else none := by
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, ↓reduceDIte, Option.map_some]
              congr 1
              unfold waveExact
              have h1 : ¬ (t < i.1 + 1) := by omega
              have h2 : t ≤ 2 * K + (i.1 + 1) := by omega
              have hdiv : (t - (i.1 + 1)) / 2 = k := by omega
              simp [h1, h2, hdiv]
            · simp [hiR]
          simp only [hC, waveLocalStep, hL_prev, hR_cur]
          unfold waveExact
          have h1 : ¬ (t + 1 < i.1) := by omega
          have h2 : t + 1 ≤ 2 * K + i.1 := by omega
          have hdiv : (t + 1 - i.1) / 2 = k + 1 := by omega
          have hmod : ((t + 1 - i.1) % 2 == 1) = false := by
            have : (t + 1 - i.1) % 2 = 0 := by omega
            simp [this]
          simp only [h1, h2, hdiv, hmod, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          congr 1
          rw [syncRun_succ]; rfl
      · by_cases hfrz : t < 2 * K + 2 * W - 1 - i.1
        · -- `.frozen` (notice `i.1 + 1 < W` since `2 * K + i.1 < t < 2 * K + 2 * W - 1 - i.1`!)
          have hiR : i.1 + 1 < W := by omega
          have hC : waveExact f init K t i =
              { mode := .frozen, cur := syncRun f init K i,
                prev := if K = 0 then init i else syncRun f init (K - 1) i } := by
            unfold waveExact; simp [hlt, hle, hfrz]
          by_cases hhit : t + 1 = 2 * K + 2 * W - 1 - i.1
          · -- Right neighbor `i + 1` is at `.doneBack`!
            have hR_mode : (waveExact f init K t ⟨i.1 + 1, hiR⟩).mode = .doneBack := by
              unfold waveExact
              have h1 : ¬ (t < i.1 + 1) := by omega
              have h2 : ¬ (t ≤ 2 * K + (i.1 + 1)) := by omega
              have h3 : ¬ (t < 2 * K + 2 * W - 1 - (i.1 + 1)) := by omega
              have h4 : t = 2 * K + 2 * W - 1 - (i.1 + 1) := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              simp [h4]
            simp only [hiR, ↓reduceDIte, hC, waveLocalStep, hR_mode, ↓reduceIte]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            simp [hhit]
          · -- Right neighbor `i + 1` is still `.frozen` (or `.active`)!
            have hR_ne : (waveExact f init K t ⟨i.1 + 1, hiR⟩).mode ≠ .doneBack := by
              unfold waveExact
              by_cases ha : t < i.1 + 1
              · simp [ha]
              · by_cases hb : t ≤ 2 * K + (i.1 + 1)
                · simp [ha, hb]
                · have hc : t < 2 * K + 2 * W - 1 - (i.1 + 1) := by omega
                  simp [ha, hb, hc]
            simp only [hiR, ↓reduceDIte, hC, waveLocalStep, hR_ne, ↓reduceIte]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : t + 1 < 2 * K + 2 * W - 1 - i.1 := by omega
            simp [h1, h2, h3]
        · by_cases hdone : t = 2 * K + 2 * W - 1 - i.1
          · -- `.doneBack` → becomes `.idle`!
            have hC : waveExact f init K t i =
                { mode := .doneBack, cur := syncRun f init K i,
                  prev := if K = 0 then init i else syncRun f init (K - 1) i } := by
              unfold waveExact
              simp only [hlt, hle, hfrz, ↓reduceIte]
              simp [hdone]
            simp only [hC, waveLocalStep]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
            have h4 : ¬ (t + 1 = 2 * K + 2 * W - 1 - i.1) := by omega
            simp [h1, h2, h3, h4]
          · -- Already `.idle` after `doneBack` passed! Stay `.idle` (since `L` is either `none`, `.doneBack`, or `.idle`)!
            have hC : waveExact f init K t i =
                { mode := .idle, cur := syncRun f init K i,
                  prev := if K = 0 then init i else syncRun f init (K - 1) i } := by
              unfold waveExact; simp [hlt, hle, hfrz, hdone]
            have hL_ok : match (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
                | some cL => match cL.mode with | .active _ | .frozen => False | _ => True
                | none => True := by
              by_cases hi0 : 0 < i.1
              · simp only [hi0, ↓reduceDIte]
                unfold waveExact
                have h1 : ¬ (t < i.1 - 1) := by omega
                have h2 : ¬ (t ≤ 2 * K + (i.1 - 1)) := by omega
                have h3 : ¬ (t < 2 * K + 2 * W - 1 - (i.1 - 1)) := by omega
                simp only [h1, h2, h3, ↓reduceIte]
                by_cases h4 : t = 2 * K + 2 * W - 1 - (i.1 - 1) <;> simp [h4]
              · simp [hi0]
            have hstay : waveLocalStep f isDone
                (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none)
                (waveExact f init K t i)
                (if h : i.1 + 1 < W then some (waveExact f init K t ⟨i.1 + 1, h⟩) else none) =
                waveExact f init K t i := by
              simp only [hC, waveLocalStep]
              cases hL : (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
              | none => rfl
              | some cL =>
                rw [hL] at hL_ok
                cases hm : cL.mode with
                | idle => simp [hm]
                | doneBack => simp [hm]
                | active _ => simp [hm] at hL_ok
                | frozen => simp [hm] at hL_ok
            rw [hstay, hC]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
            have h4 : ¬ (t + 1 = 2 * K + 2 * W - 1 - i.1) := by omega
            simp [h1, h2, h3, h4]

/-- Corollary: At tick `2 * K + 2 * W`, every cell is `.idle` with `cur = syncRun f init K i`! -/
theorem wavefront_finishes {α : Type*} (f : Option α → α → Option α → α)
    (isDone : α → Bool) {W K : ℕ} (hW : 2 ≤ W) (init : Fin W → α)
    (hbefore : ∀ k < K, isDone (syncRun f init k ⟨0, by omega⟩) = false)
    (hstop : isDone (syncRun f init K ⟨0, by omega⟩) = true) (i : Fin W) :
    (syncRun (waveLocalStep f isDone) (waveInit init) (2 * K + 2 * W) i).mode = .idle ∧
    (syncRun (waveLocalStep f isDone) (waveInit init) (2 * K + 2 * W) i).cur =
      syncRun f init K i := by
  rw [wavefront_simulates_sync f isDone hW init hbefore hstop]
  unfold waveExact
  have h1 : ¬ (2 * K + 2 * W < i.1) := by omega
  have h2 : ¬ (2 * K + 2 * W ≤ 2 * K + i.1) := by omega
  have h3 : ¬ (2 * K + 2 * W < 2 * K + 2 * W - 1 - i.1) := by omega
  have h4 : ¬ (2 * K + 2 * W = 2 * K + 2 * W - 1 - i.1) := by omega
  simp [h1, h2, h3, h4]

/-! ### 3.2 Concrete Radius-1 Synchronous Conveyor (`O(W)` Segment Alignment & PC Streaming) -/

/-- Cell state of the universal segment conveyor shifting `[p, p + len)` left to `[0, len)`. -/
structure ConvCell where
  src    : Bool
  inSeg  : Bool
  trig   : Bool
  pkt    : Option Bool
  dst    : Bool
  filled : Bool
  deriving DecidableEq

/-- One radius-1 synchronous tick of the universal conveyor (`pos(b_i, t) = p + 2*i - t`). -/
def convStep (L : Option ConvCell) (C : ConvCell) (R : Option ConvCell) : ConvCell :=
  let trig' : Bool :=
    match L with
    | some cL => cL.trig && C.inSeg
    | none    => false
  let launch : Option Bool := if C.trig && C.inSeg then some C.src else none
  let inc : Option Bool := R.bind ConvCell.pkt
  let arr : Option Bool := launch.orElse (fun _ => inc)
  let canAbsorb : Bool :=
    !C.filled && match L with | none => true | some cL => cL.filled
  match arr with
  | some b =>
      if canAbsorb then
        { C with trig := trig', pkt := none, dst := b, filled := true }
      else
        { C with trig := trig', pkt := some b }
  | none =>
      { C with trig := trig', pkt := none }

/-- Initial state for `conveyor` shifting `[p, p + len)` (`p + len ≤ W`). -/
def convInit {W : ℕ} (src : Fin W → Bool) (p len : ℕ) : Fin W → ConvCell :=
  fun i =>
    { src    := src i
      inSeg  := decide (p ≤ i.1 ∧ i.1 < p + len)
      trig   := decide (i.1 = p ∧ 0 < len)
      pkt    := none
      dst    := false
      filled := false }

/-- Exact space-time state of `convStep` at tick `t` and cell `i` (`p + len ≤ W`). -/
def convExact {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W)
    (t : ℕ) (i : Fin W) : ConvCell :=
  let pktAt : Option Bool :=
    if h1 : p + 1 ≤ i.1 + t ∧ (i.1 + t - (p + 1)) % 2 = 0 then
      let k := (i.1 + t - (p + 1)) / 2
      if hk : k < len ∧ k < i.1 ∧ i.1 ≤ p + k then
        some (src ⟨p + k, by omega⟩)
      else none
    else none
  let doneAt : Bool := decide (i.1 < len ∧ p + i.1 < t)
  { src    := src i
    inSeg  := decide (p ≤ i.1 ∧ i.1 < p + len)
    trig   := decide (i.1 = p + t ∧ t < len)
    pkt    := pktAt
    dst    := if h : i.1 < len ∧ p + i.1 < t then src ⟨p + i.1, by omega⟩ else false
    filled := doneAt }

/-- **Exactness of the Universal Radius-1 Conveyor (`conveyor_exact`):**
At every tick `t`, `syncRun convStep (convInit src p len) t = convExact src p len hpl t`;
in particular, at tick `t = p + len ≤ W`, cells `[0, len)` hold `src[p .. p + len)` with
`filled = true` and all cells `≥ len` have `dst = false, filled = false`! -/
theorem conveyor_exact {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W) :
    ∀ t : ℕ, syncRun convStep (convInit src p len) t = convExact src p len hpl t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun convInit convExact
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.not_lt_zero, and_false,
      decide_false, ↓reduceDIte]
    congr 1
    split_ifs with h1 hk
    · omega
    · rfl
    · rfl
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep convStep
    dsimp only
    -- Compute `trig'`, `arr`, `canAbsorb` from `convExact src p len hpl t`
    have htrig' : (match (if h : 0 < i.1 then some (convExact src p len hpl t ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.trig && (convExact src p len hpl t i).inSeg
        | none => false) = decide (i.1 = p + (t + 1) ∧ t + 1 < len) := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, convExact]
        by_cases h1 : i.1 = p + (t + 1) ∧ t + 1 < len
        · have h2 : i.1 - 1 = p + t ∧ t < len := by omega
          simp [h1, h2]
        · by_cases h2 : i.1 - 1 = p + t ∧ t < len
          · simp [h1, h2]; omega
          · simp [h1, h2]
      · simp only [hi0, ↓reduceDIte]
        have hnot : ¬ (i.1 = p + (t + 1) ∧ t + 1 < len) := by omega
        simp [hnot]
    -- Characterize `arr` = `launch.orElse inc` at tick `t`!
    -- `launch` fires iff `i = p + t ∧ t < len` (producing `some (src ⟨p + t, _⟩)` = `k = t`!).
    -- `inc` arrives iff `i + 1 < W` and `pkt(i + 1)` at `t` has `k` with `2k = (i + 1) + t - (p + 1) = i + t - p`,
    -- `k < len`, `k < i + 1`, `i + 1 ≤ p + k` (which forces `k ≠ t`, i.e., `i < p + t`!).
    -- Combined: `arr = some (src ⟨p + k, _⟩)` iff `p ≤ i + t ∧ (i + t - p) % 2 = 0 ∧ k < len ∧ k ≤ i ∧ i ≤ p + k`!
    set arrTarget : Option Bool :=
      if h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0 then
        let k := (i.1 + t - p) / 2
        if hk : k < len ∧ k ≤ i.1 ∧ i.1 ≤ p + k then
          some (src ⟨p + k, by omega⟩)
        else none
      else none
    have harr_eq : ((if (convExact src p len hpl t i).trig && (convExact src p len hpl t i).inSeg then
          some (convExact src p len hpl t i).src else none).orElse fun _ =>
          (if h : i.1 + 1 < W then some (convExact src p len hpl t ⟨i.1 + 1, h⟩) else none).bind ConvCell.pkt) =
        arrTarget := by
      dsimp only [arrTarget]
      by_cases hLch : i.1 = p + t ∧ t < len
      · have htrig : (convExact src p len hpl t i).trig = true := by simp [convExact, hLch]
        have hseg : (convExact src p len hpl t i).inSeg = true := by
          simp [convExact]; omega
        simp only [htrig, hseg, Bool.and_self, ↓reduceIte, Option.orElse_some]
        have h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0 := by omega
        have hk_eq : (i.1 + t - p) / 2 = t := by omega
        have hk : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 ≤ i.1 ∧
            i.1 ≤ p + (i.1 + t - p) / 2 := by omega
        simp only [h1, hk, convExact]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · have htrig : (convExact src p len hpl t i).trig = false := by simp [convExact, hLch]
        simp only [htrig, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.orElse_none]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, ↓reduceDIte, Option.bind_some, convExact]
          have hsub : i.1 + 1 + t - (p + 1) = i.1 + t - p := by omega
          have hcond1 : (p + 1 ≤ i.1 + 1 + t ∧ (i.1 + 1 + t - (p + 1)) % 2 = 0) ↔
              (p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0) := by omega
          by_cases h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0
          · have h1' : p + 1 ≤ i.1 + 1 + t ∧ (i.1 + 1 + t - (p + 1)) % 2 = 0 := hcond1.mpr h1
            simp only [h1, h1', hsub]
            by_cases hk : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 ≤ i.1 ∧
                i.1 ≤ p + (i.1 + t - p) / 2
            · have hk' : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 < i.1 + 1 ∧
                  i.1 + 1 ≤ p + (i.1 + t - p) / 2 := by
                refine ⟨hk.1, by omega, ?_⟩
                by_contra hgt
                have : i.1 = p + (i.1 + t - p) / 2 := by omega
                have hkt : (i.1 + t - p) / 2 = t := by omega
                exact hLch ⟨by omega, by omega⟩
              simp only [hk, hk']
            · have hk' : ¬ ((i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 < i.1 + 1 ∧
                  i.1 + 1 ≤ p + (i.1 + t - p) / 2) := by omega
              simp only [hk, hk']
          · have h1' : ¬ (p + 1 ≤ i.1 + 1 + t ∧ (i.1 + 1 + t - (p + 1)) % 2 = 0) :=
              fun h => h1 (hcond1.mp h)
            simp only [h1, h1', ↓reduceDIte]
        · simp only [hiR, ↓reduceDIte, Option.bind_none]
          symm
          split_ifs with h1 hk
          · exfalso
            have : i.1 = p + (i.1 + t - p) / 2 := by omega
            exact hLch ⟨by omega, by omega⟩
          · rfl
          · rfl
    have habsorb : (!(convExact src p len hpl t i).filled &&
        match (if h : 0 < i.1 then some (convExact src p len hpl t ⟨i.1 - 1, by omega⟩) else none) with
        | none => true
        | some cL => cL.filled) =
        decide (¬ (i.1 < len ∧ p + i.1 < t) ∧ (i.1 = 0 ∨ (i.1 - 1 < len ∧ p + (i.1 - 1) < t))) := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, convExact]
        by_cases h1 : i.1 < len ∧ p + i.1 < t <;>
        by_cases h2 : i.1 - 1 < len ∧ p + (i.1 - 1) < t <;>
        simp [h1, h2, show i.1 ≠ 0 by omega]
      · have h0 : i.1 = 0 := by omega
        simp only [h0, true_or, and_true, convExact]
        by_cases ha : 0 < len <;> by_cases hb : p < t <;> simp [ha, hb]
    rw [htrig', harr_eq, habsorb]
    unfold convExact
    dsimp only [arrTarget]
    by_cases h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0
    · by_cases hk : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 ≤ i.1 ∧
          i.1 ≤ p + (i.1 + t - p) / 2
      · simp only [h1, hk]
        set k := (i.1 + t - p) / 2
        by_cases hki : k = i.1
        · -- Absorption case! `k = i`, so `t = p + i` and `i < len`!
          have ht_eq : t = p + i.1 := by omega
          have hcan : decide (¬ (i.1 < len ∧ p + i.1 < t) ∧
              (i.1 = 0 ∨ i.1 - 1 < len ∧ p + (i.1 - 1) < t)) = true := by
            simp only [decide_eq_true_eq]
            refine ⟨by omega, ?_⟩
            by_cases hi0 : i.1 = 0
            · exact Or.inl hi0
            · exact Or.inr ⟨by omega, by omega⟩
          simp only [hcan, ↓reduceIte]
          have hdone' : i.1 < len ∧ p + i.1 < t + 1 := by omega
          have hpkt' : (if h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 then
              if hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
                  (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
                  i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 then
                some (src ⟨p + (i.1 + (t + 1) - (p + 1)) / 2, by omega⟩)
              else none else none) = none := by
            split_ifs with h1' hk'
            · omega
            · rfl
            · rfl
          simp only [hdone', hpkt']
          simp [k, hki]
        · -- Pass-through case! `k < i`, so `p + (i - 1) ≥ t` (cannot absorb!)!
          have hcan : decide (¬ (i.1 < len ∧ p + i.1 < t) ∧
              (i.1 = 0 ∨ i.1 - 1 < len ∧ p + (i.1 - 1) < t)) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp only [hcan, Bool.false_eq_true, ↓reduceIte]
          have h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 := by omega
          have hsub' : i.1 + (t + 1) - (p + 1) = i.1 + t - p := by omega
          have hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
              (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
              i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 := by omega
          have hnot_eq : t ≠ p + i.1 := by omega
          have hdone_iff : (i.1 < len ∧ p + i.1 < t) ↔ (i.1 < len ∧ p + i.1 < t + 1) := by omega
          simp only [h1', hdone_iff, hsub']
          simp; exact ⟨h1.2, hk.1, by omega, hk.2.2⟩
      · have hnot_hit : ¬ (i.1 < len ∧ t = p + i.1) := by
          intro hc; apply hk; refine ⟨by omega, by omega, by omega⟩
        have hdone_iff : (i.1 < len ∧ p + i.1 < t) ↔ (i.1 < len ∧ p + i.1 < t + 1) := by omega
        have hpkt' : (if h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 then
            if hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
                (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
                i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 then
              some (src ⟨p + (i.1 + (t + 1) - (p + 1)) / 2, by omega⟩)
            else none else none) = none := by
          split_ifs with h1' hk'
          · exfalso; apply hk
            have hsub' : i.1 + (t + 1) - (p + 1) = i.1 + t - p := by omega
            rw [hsub'] at hk'
            exact ⟨hk'.1, by omega, hk'.2.2⟩
          · rfl
          · rfl
        simp [h1, hk, hdone_iff]; omega
    · simp only [h1, ↓reduceDIte]
      have hnot_hit : ¬ (i.1 < len ∧ t = p + i.1) := by
        intro hc; apply h1; omega
      have hdone_iff : (i.1 < len ∧ p + i.1 < t) ↔ (i.1 < len ∧ p + i.1 < t + 1) := by omega
      have hpkt' : (if h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 then
          if hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
              (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
              i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 then
            some (src ⟨p + (i.1 + (t + 1) - (p + 1)) / 2, by omega⟩)
          else none else none) = none := by
        split_ifs with h1' hk'
        · exfalso; apply h1; omega
        · rfl
        · rfl
      simp only [hpkt', hdone_iff]

/-- Corollary: At tick `t = p + len` (or any `t ≥ p + len`), `convStep` has copied
`src[p .. p + len)` verbatim into `dst[0 .. len)` with `filled = decide (i < len)`. -/
theorem conveyor_done {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W)
    {t : ℕ} (ht : p + len ≤ t) (i : Fin W) :
    (syncRun convStep (convInit src p len) t i).filled = decide (i.1 < len) ∧
    (syncRun convStep (convInit src p len) t i).dst =
      if h : i.1 < len then src ⟨p + i.1, by omega⟩ else false := by
  rw [conveyor_exact src p len hpl t]
  unfold convExact
  by_cases hi : i.1 < len
  · have hlt : p + i.1 < t := by omega
    simp [hi, hlt]
  · simp [hi]

/-! ### 3.3 Concrete Radius-1 Synchronous Third-Splitter (`O(W)` Exact `Cap` Discovery) -/

/-- Cell state of the speed-1 vs speed-1/2 third-splitter finding `L + Cap` and `L + 2*Cap`
inside `[L, W)` where `W - L = 3 * Cap`. -/
structure ThirdCell where
  wA     : Option Bool   -- speed-1/2 rightward from `L` (`some false` = wait, `some true` = move)
  wB     : Bool          -- speed-1 leftward from `W - 1`
  wC     : Bool          -- speed-1 rightward from `L`
  wD     : Option Bool   -- speed-1/2 leftward from `W - 1`
  markC  : Bool          -- latched at `L + Cap`
  markR  : Bool          -- latched at `L + 2 * Cap`
  done0  : Bool          -- latched at cell `0` when `wB` arrives
  deriving DecidableEq

/-- One radius-1 synchronous tick of `thirdSplitStep`. -/
def thirdSplitStep (L : Option ThirdCell) (C : ThirdCell) (R : Option ThirdCell) : ThirdCell :=
  let wA' : Option Bool :=
    match C.wA with
    | some false => some true
    | _ =>
      match L with
      | some cL => if cL.wA = some true then some false else none
      | none    => none
  let wB' : Bool := match R with | some cR => cR.wB | none => false
  let wC' : Bool := match L with | some cL => cL.wC | none => false
  let wD' : Option Bool :=
    match C.wD with
    | some false => some true
    | _ =>
      match R with
      | some cR => if cR.wD = some true then some false else none
      | none    => none
  let hitC : Bool :=
    C.wB && match L with | some cL => decide (cL.wA = some true) | none => false
  let hitR : Bool :=
    decide (C.wD = some true) && match L with | some cL => cL.wC | none => false
  let hit0 : Bool := C.wB && L.isNone
  { wA := wA', wB := wB', wC := wC', wD := wD',
    markC := C.markC || hitC,
    markR := C.markR || hitR,
    done0 := C.done0 || hit0 }

/-- Initial state for `thirdSplit` on `[L, W)` with `W = L + 3 * Cap` (`1 ≤ Cap`). -/
def thirdSplitInit {W : ℕ} (L : ℕ) : Fin W → ThirdCell :=
  fun i =>
    { wA := if i.1 = L then some false else none
      wB := decide (i.1 + 1 = W)
      wC := decide (i.1 = L)
      wD := if i.1 + 1 = W then some false else none
      markC := false
      markR := false
      done0 := false }

/-- Exact space-time state of `thirdSplitStep` at tick `t` for `W = L + 3 * Cap` (`1 ≤ Cap`). -/
def thirdSplitExact {W L Cap : ℕ} (_hW : W = L + 3 * Cap) (_hCap : 1 ≤ Cap)
    (t : ℕ) (i : Fin W) : ThirdCell :=
  { wA := if i.1 = L + t / 2 then some (t % 2 == 1) else none
    wB := decide (i.1 + t + 1 = W)
    wC := decide (i.1 = L + t)
    wD := if i.1 + t / 2 + 1 = W then some (t % 2 == 1) else none
    markC := decide (i.1 = L + Cap ∧ 2 * Cap ≤ t)
    markR := decide (i.1 = L + 2 * Cap ∧ 2 * Cap ≤ t)
    done0 := decide (i.1 = 0 ∧ W ≤ t) }

/-- **Exactness of the Speed-1 vs Speed-1/2 Third-Splitter (`thirdSplit_exact`):**
For `W = L + 3 * Cap` (`1 ≤ Cap`), at tick `t = W` (when `done0` becomes `true` at cell `0`),
`markC` is `true` iff `i = L + Cap` and `markR` is `true` iff `i = L + 2 * Cap`! -/
theorem thirdSplit_exact {W L Cap : ℕ} (hW : W = L + 3 * Cap) (hCap : 1 ≤ Cap) :
    ∀ t : ℕ, syncRun thirdSplitStep (thirdSplitInit (W := W) L) t =
      thirdSplitExact hW hCap t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun thirdSplitInit thirdSplitExact
    simp only [Function.iterate_zero, id_eq, Nat.zero_div, Nat.add_zero, Nat.zero_mod,
      show (0 == 1) = false by decide, show ¬ (2 * Cap ≤ 0) by omega,
      show ¬ (W ≤ 0) by omega, and_false, decide_false]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep thirdSplitStep thirdSplitExact
    dsimp only
    congr 1
    · -- `wA'`
      by_cases h1 : i.1 = L + t / 2
      · by_cases hpar : t % 2 = 0
        · have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hmod : ((t + 1) % 2 == 1) = true := by
            have : (t + 1) % 2 = 1 := by omega
            simp [this]
          have hmod0 : (t % 2 == 1) = false := by simp [hpar]
          simp [h1, hmod0, hdiv, hmod]
        · have hmod1 : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          have hne : ¬ (i.1 = L + (t + 1) / 2) := by omega
          simp only [hne, ↓reduceIte]
          by_cases hi0 : 0 < i.1
          · have hLne : ¬ (i.1 - 1 = L + t / 2) := by omega
            simp only [hi0, ↓reduceDIte, hLne, ↓reduceIte]
            simp [h1, hmod1]
          · simp only [hi0, ↓reduceDIte]
            simp [h1, hmod1]
      · simp only [h1, ↓reduceIte]
        by_cases hi0 : 0 < i.1
        · simp only [hi0, ↓reduceDIte]
          by_cases hL : i.1 - 1 = L + t / 2 ∧ t % 2 = 1
          · have hmod1 : (t % 2 == 1) = true := by simp [hL.2]
            have hdiv : i.1 = L + (t + 1) / 2 := by omega
            have hmod0 : ((t + 1) % 2 == 1) = false := by
              have : (t + 1) % 2 = 0 := by omega
              simp [this]
            simp only [hL.1, hmod1, ↓reduceIte]
            simp [hdiv, hmod0]
          · have hnot : ¬ (i.1 = L + (t + 1) / 2) := by omega
            by_cases hL1 : i.1 - 1 = L + t / 2
            · have hmod0 : (t % 2 == 1) = false := by
                have : t % 2 = 0 := by omega
                simp [this]
              simp [hL1, hmod0, hnot]
            · simp [hL1, hnot]
        · have hnot : ¬ (i.1 = L + (t + 1) / 2) := by omega
          simp [hi0, hnot]
    · -- `wB'`
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, ↓reduceDIte]
        have : (i.1 + 1 + t + 1 = W) ↔ (i.1 + (t + 1) + 1 = W) := by omega
        simp [this]
      · have hnot : ¬ (i.1 + (t + 1) + 1 = W) := by omega
        simp [hiR, hnot]
    · -- `wC'`
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte]
        have : (i.1 - 1 = L + t) ↔ (i.1 = L + (t + 1)) := by omega
        simp [this]
      · have hnot : ¬ (i.1 = L + (t + 1)) := by omega
        simp [hi0, hnot]
    · -- `wD'`
      by_cases h1 : i.1 + t / 2 + 1 = W
      · by_cases hpar : t % 2 = 0
        · have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hmod : ((t + 1) % 2 == 1) = true := by
            have : (t + 1) % 2 = 1 := by omega
            simp [this]
          have hmod0 : (t % 2 == 1) = false := by simp [hpar]
          simp [h1, hmod0, hdiv, hmod]
        · have hmod1 : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          have hne : ¬ (i.1 + (t + 1) / 2 + 1 = W) := by omega
          simp only [hne, ↓reduceIte]
          by_cases hiR : i.1 + 1 < W
          · have hRne : ¬ (i.1 + 1 + t / 2 + 1 = W) := by omega
            simp only [hiR, ↓reduceDIte, hRne, ↓reduceIte, h1, hmod1]
            simp
          · simp only [hiR, ↓reduceDIte, h1, hmod1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, ↓reduceDIte]
          by_cases hR : i.1 + 1 + t / 2 + 1 = W ∧ t % 2 = 1
          · have hmod1 : (t % 2 == 1) = true := by simp [hR.2]
            have hdiv : i.1 + (t + 1) / 2 + 1 = W := by omega
            have hmod0 : ((t + 1) % 2 == 1) = false := by
              have : (t + 1) % 2 = 0 := by omega
              simp [this]
            simp only [hR.1, hmod1, ↓reduceIte, hdiv, hmod0]
          · have hnot : ¬ (i.1 + (t + 1) / 2 + 1 = W) := by omega
            by_cases hR1 : i.1 + 1 + t / 2 + 1 = W
            · have hmod0 : (t % 2 == 1) = false := by
                have : t % 2 = 0 := by omega
                simp [this]
              simp [hR1, hmod0, hnot]
            · simp [hR1, hnot]
        · have hnot : ¬ (i.1 + (t + 1) / 2 + 1 = W) := by omega
          simp [hiR, hnot]
    · -- `markC`
      have hhit : (decide (i.1 + t + 1 = W) &&
          match (if h : 0 < i.1 then some (if i.1 - 1 = L + t / 2 then some (t % 2 == 1) else none) else none) with
          | some opt => decide (opt = some true)
          | none => false) = decide (i.1 = L + Cap ∧ t = 2 * Cap - 1) := by
        by_cases hEq : i.1 = L + Cap ∧ t = 2 * Cap - 1
        · have hi0 : 0 < i.1 := by omega
          have hB : i.1 + t + 1 = W := by omega
          have hA : i.1 - 1 = L + t / 2 := by omega
          have hpar : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          simp only [hi0, ↓reduceDIte, hB, hA, hpar, ↓reduceIte, decide_true, Bool.and_self]
          simp [hEq]
        · simp only [hEq, decide_false]
          by_cases hB : i.1 + t + 1 = W
          · by_cases hi0 : 0 < i.1
            · simp only [hB, decide_true, Bool.true_and, hi0, ↓reduceDIte]
              by_cases hA : i.1 - 1 = L + t / 2
              · by_cases hpar : t % 2 = 1
                · exfalso; apply hEq; omega
                · have hmod0 : (t % 2 == 1) = false := by
                    have : t % 2 = 0 := by omega
                    simp [this]
                  simp [hA, hmod0]
              · simp [hA]
            · simp [hi0]
          · simp [hB]
      have hhit' : (decide (i.1 + t + 1 = W) &&
          match (if h : 0 < i.1 then
            some ({ wA := if i.1 - 1 = L + t / 2 then some (t % 2 == 1) else none,
                    wB := decide (i.1 - 1 + t + 1 = W), wC := decide (i.1 - 1 = L + t),
                    wD := if i.1 - 1 + t / 2 + 1 = W then some (t % 2 == 1) else none,
                    markC := decide (i.1 - 1 = L + Cap ∧ 2 * Cap ≤ t),
                    markR := decide (i.1 - 1 = L + 2 * Cap ∧ 2 * Cap ≤ t),
                    done0 := decide (i.1 - 1 = 0 ∧ W ≤ t) } : ThirdCell)
          else none) with
          | some cL => decide (cL.wA = some true)
          | none => false) = decide (i.1 = L + Cap ∧ t = 2 * Cap - 1) := by
        convert hhit using 2
        by_cases hi0 : 0 < i.1 <;> simp [hi0]
      rw [hhit']
      by_cases hi : i.1 = L + Cap <;> by_cases ht1 : 2 * Cap ≤ t <;> by_cases ht2 : t = 2 * Cap - 1 <;>
        simp [hi, ht1, ht2] <;> omega
    · -- `markR`
      have hhit' : (decide ((if i.1 + t / 2 + 1 = W then some (t % 2 == 1) else none) = some true) &&
          match (if h : 0 < i.1 then
            some ({ wA := if i.1 - 1 = L + t / 2 then some (t % 2 == 1) else none,
                    wB := decide (i.1 - 1 + t + 1 = W), wC := decide (i.1 - 1 = L + t),
                    wD := if i.1 - 1 + t / 2 + 1 = W then some (t % 2 == 1) else none,
                    markC := decide (i.1 - 1 = L + Cap ∧ 2 * Cap ≤ t),
                    markR := decide (i.1 - 1 = L + 2 * Cap ∧ 2 * Cap ≤ t),
                    done0 := decide (i.1 - 1 = 0 ∧ W ≤ t) } : ThirdCell)
          else none) with
          | some cL => cL.wC
          | none => false) = decide (i.1 = L + 2 * Cap ∧ t = 2 * Cap - 1) := by
        by_cases hEq : i.1 = L + 2 * Cap ∧ t = 2 * Cap - 1
        · have hi0 : 0 < i.1 := by omega
          have hD : i.1 + t / 2 + 1 = W := by omega
          have hC : i.1 - 1 = L + t := by omega
          have hpar : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          simp only [hi0, ↓reduceDIte, hD, hC, hpar, ↓reduceIte, decide_true, Bool.and_self]
          simp [hEq]
        · simp only [hEq, decide_false]
          by_cases hD : i.1 + t / 2 + 1 = W
          · by_cases hpar : t % 2 = 1
            · have hmod1 : (t % 2 == 1) = true := by simp [hpar]
              simp only [hD, hmod1, ↓reduceIte, decide_true, Bool.true_and]
              by_cases hi0 : 0 < i.1
              · simp only [hi0, ↓reduceDIte]
                have hCne : ¬ (i.1 - 1 = L + t) := by omega
                simp [hCne]
              · simp [hi0]
            · have hmod0 : (t % 2 == 1) = false := by
                have : t % 2 = 0 := by omega
                simp [this]
              simp [hD, hmod0]
          · simp [hD]
      rw [hhit']
      by_cases hi : i.1 = L + 2 * Cap <;> by_cases ht1 : 2 * Cap ≤ t <;> by_cases ht2 : t = 2 * Cap - 1 <;>
        simp [hi, ht1, ht2] <;> omega
    · -- `done0`
      by_cases hi0 : i.1 = 0
      · have hnotpos : ¬ (0 < i.1) := by omega
        simp only [hnotpos, ↓reduceDIte, Option.isNone_none, Bool.and_true]
        simp only [hi0, Nat.zero_add, true_and]
        by_cases ht1 : W ≤ t <;> by_cases ht2 : t + 1 = W <;> simp [ht1, ht2] <;> omega
      · have hpos : 0 < i.1 := by omega
        simp [hi0, hpos]

/-! ### 3.4 Generic Left-to-Right & Right-to-Left Single-Token Sweeps (`2 * W` Ticks) -/

/-- Cell state for a single-token rightward sweep with carry `C` and persistent register `R`. -/
structure SweepRCell (R C : Type*) where
  reg  : R
  fwd  : Option C   -- rightward carry token
  back : Option C   -- leftward return-value token
  deriving DecidableEq

/-- One radius-1 synchronous tick of `sweepRStep f` on `Fin W` (`2 ≤ W`). -/
def sweepRStep {R C : Type*} (f : R → C → R × C)
    (L : Option (SweepRCell R C)) (M : SweepRCell R C) (Rnb : Option (SweepRCell R C)) :
    SweepRCell R C :=
  let incFwd : Option C := L.bind SweepRCell.fwd
  let incBack : Option C := Rnb.bind SweepRCell.back
  match incFwd with
  | some c =>
      let (r', c') := f M.reg c
      match Rnb with
      | none   => { reg := r', fwd := none, back := some c' }
      | some _ => { reg := r', fwd := some c', back := incBack }
  | none =>
      { reg := M.reg, fwd := none, back := incBack }

/-- Carry sequence for left-to-right fold `sweepFoldR`. -/
def sweepCarryR {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) : ℕ → C
  | 0     => c0
  | k + 1 => if h : k < W then (f (regs ⟨k, h⟩) (sweepCarryR f c0 regs k)).2 else sweepCarryR f c0 regs k

/-- Pure functional left-to-right fold `sweepFoldR f c0 regs` returning updated array + final carry. -/
def sweepFoldR {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) :
    (Fin W → R) × C :=
  (fun i => (f (regs i) (sweepCarryR f c0 regs i.1)).1, sweepCarryR f c0 regs W)

/-- Initial state for a rightward sweep starting at cell `0` with initial carry `c0`:
cell `0` immediately processes `(regs 0, c0)` and places outgoing carry in `fwd`. -/
def sweepRInit {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) :
    Fin W → SweepRCell R C :=
  fun i =>
    if i.1 = 0 then
      let (r', c') := f (regs i) c0
      if W ≤ 1 then { reg := r', fwd := none, back := some c' }
      else { reg := r', fwd := some c', back := none }
    else
      { reg := regs i, fwd := none, back := none }

/-- Exact space-time state of `sweepRStep f` at tick `t` (`2 ≤ W`). -/
def sweepRExact {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R)
    (t : ℕ) (i : Fin W) : SweepRCell R C :=
  let carry := sweepCarryR f c0 regs
  { reg  := if i.1 ≤ t then (f (regs i) (carry i.1)).1 else regs i
    fwd  := if i.1 = t ∧ t + 1 < W then some (carry (t + 1)) else none
    back := if i.1 + t = 2 * W - 2 then some (carry W) else none }

/-- **Exactness of Generic Rightward Sweep (`sweepR_exact`):**
For ANY `f : R → C → R × C` and `2 ≤ W`, at tick `t = 2 * W - 2`, every cell `i` holds the
exact folded register `(sweepFoldR f c0 regs).1 i` and cell `0` holds `back = some (sweepFoldR f c0 regs).2`! -/
theorem sweepR_exact {R C : Type*} (f : R → C → R × C) {W : ℕ} (hW : 2 ≤ W)
    (c0 : C) (regs : Fin W → R) :
    ∀ t : ℕ, syncRun (sweepRStep f) (sweepRInit f c0 regs) t = sweepRExact f c0 regs t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun sweepRInit sweepRExact
    simp only [Function.iterate_zero, id_eq]
    by_cases hi0 : i.1 = 0
    · have hW1 : ¬ (W ≤ 1) := by omega
      have h01 : 0 + 1 < W := by omega
      have hback : ¬ (0 = 2 * W - 2) := by omega
      have hcarry0 : sweepCarryR f c0 regs 0 = c0 := rfl
      have hcarry1 : sweepCarryR f c0 regs 1 = (f (regs i) c0).2 := by
        unfold sweepCarryR
        have hlt : 0 < W := by omega
        simp only [hlt, dite_true, hcarry0]
        rw [show (⟨0, hlt⟩ : Fin W) = i from Fin.ext hi0.symm]
      simp [hi0, hW1, h01, hback, hcarry0, hcarry1]
    · have hnotle : ¬ (i.1 ≤ 0) := by omega
      have hback : ¬ (i.1 = 2 * W - 2) := by omega
      simp [hi0, hnotle, hback]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep sweepRStep
    dsimp only
    set carry := sweepCarryR f c0 regs
    have hback_inc : (if h : i.1 + 1 < W then some (sweepRExact f c0 regs t ⟨i.1 + 1, h⟩) else none).bind
        SweepRCell.back = if i.1 + (t + 1) = 2 * W - 2 ∧ i.1 + 1 < W then some (carry W) else none := by
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true, Option.bind_some, sweepRExact, and_true]
        have heq : (i.1 + 1 + t = 2 * W - 2) ↔ (i.1 + (t + 1) = 2 * W - 2) := by omega
        simp [heq, carry]
      · simp [hiR]
    have hfwd_inc : (if h : 0 < i.1 then some (sweepRExact f c0 regs t ⟨i.1 - 1, by omega⟩) else none).bind
        SweepRCell.fwd = if i.1 = t + 1 ∧ t + 1 < W then some (carry (t + 1)) else none := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, dite_true, Option.bind_some, sweepRExact]
        have heq : (i.1 - 1 = t ∧ t + 1 < W) ↔ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [heq, carry]
      · have hnot : ¬ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [hi0, hnot]
    rw [hfwd_inc, hback_inc]
    unfold sweepRExact
    by_cases hhit : i.1 = t + 1 ∧ t + 1 < W
    · have hhit_eq : (if i.1 = t + 1 ∧ t + 1 < W then some (carry (t + 1)) else none) =
          some (carry (t + 1)) := by simp [hhit]
      rw [hhit_eq]
      dsimp only
      have hnotle : ¬ (i.1 ≤ t) := by omega
      have hle' : i.1 ≤ t + 1 := by omega
      simp only [hnotle, hle', ite_false, ite_true]
      have hcarry_next : (f (regs i) (carry (t + 1))).2 = carry (t + 1 + 1) := by
        dsimp only [carry]; conv_rhs => rw [sweepCarryR]
        simp only [hhit.2, dite_true]
        rw [show (⟨t + 1, hhit.2⟩ : Fin W) = i from Fin.ext hhit.1.symm]
      by_cases hiR : i.1 + 1 < W
      · have ht2 : t + 1 + 1 < W := by omega
        have hback_ne : ¬ (i.1 + (t + 1) = 2 * W - 2) := by omega
        simp only [hiR, dite_true, ht2, hback_ne, false_and, ite_false, hcarry_next, carry]
        simp [hhit.1]
      · have hnot2 : ¬ (t + 1 + 1 < W) := by omega
        have hback_eq : i.1 + (t + 1) = 2 * W - 2 := by omega
        have hW_eq : t + 1 + 1 = W := by omega
        simp only [hiR, dite_false, hnot2, and_false, hback_eq, ite_true, ite_false, hcarry_next,
          carry]
        rw [hhit.1, hW_eq]
    · have hhit_eq : (if i.1 = t + 1 ∧ t + 1 < W then some (carry (t + 1)) else none) = none := by
        simp [hhit]
      rw [hhit_eq]
      dsimp only
      have hle_iff : (i.1 ≤ t) ↔ (i.1 ≤ t + 1) := by
        constructor <;> intro h
        · omega
        · by_contra hc; apply hhit; exact ⟨by omega, by omega⟩
      have hnot_fwd : ¬ (i.1 = t + 1 ∧ t + 1 + 1 < W) := fun h => hhit ⟨h.1, by omega⟩
      have hback_iff : (i.1 + (t + 1) = 2 * W - 2 ∧ i.1 + 1 < W) ↔
          (i.1 + (t + 1) = 2 * W - 2) := by
        constructor
        · exact And.left
        · intro h; refine ⟨h, ?_⟩
          by_contra hc; apply hhit; exact ⟨by omega, by omega⟩
      simp only [hle_iff, hnot_fwd, hback_iff, ite_false, carry]

/-- Cell state for a single-token leftward sweep (trigger rightward to `W - 1`, fold leftward
to `0` returning final carry at tick `2 * W - 2`). -/
structure SweepLCell (R C : Type*) where
  reg  : R
  goR  : Bool
  back : Option C
  deriving DecidableEq

/-- Carry sequence for right-to-left fold `sweepFoldL`. -/
def sweepCarryL {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) : ℕ → C
  | 0     => c0
  | k + 1 => if h : W - 1 - k < W then (f (regs ⟨W - 1 - k, h⟩) (sweepCarryL f c0 regs k)).2 else sweepCarryL f c0 regs k

/-- Pure functional right-to-left fold `sweepFoldL f c0 regs` returning updated array + final carry. -/
def sweepFoldL {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) :
    (Fin W → R) × C :=
  (fun i => (f (regs i) (sweepCarryL f c0 regs (W - 1 - i.1))).1, sweepCarryL f c0 regs W)

/-- One radius-1 synchronous tick of `sweepLStep f c0`. -/
def sweepLStep {R C : Type*} (f : R → C → R × C) (c0 : C)
    (L : Option (SweepLCell R C)) (M : SweepLCell R C) (Rnb : Option (SweepLCell R C)) :
    SweepLCell R C :=
  let incGo : Bool := match L with | some cL => cL.goR | none => false
  let incBack : Option C := Rnb.bind SweepLCell.back
  if incGo then
    match Rnb with
    | none =>
        let (r', c') := f M.reg c0
        { reg := r', goR := false, back := some c' }
    | some _ => { reg := M.reg, goR := true, back := none }
  else
    match incBack with
    | some c =>
        let (r', c') := f M.reg c
        { reg := r', goR := false, back := some c' }
    | none => { reg := M.reg, goR := false, back := none }

def sweepLInit {R C : Type*} {W : ℕ} (regs : Fin W → R) : Fin W → SweepLCell R C :=
  fun i => { reg := regs i, goR := decide (i.1 = 0), back := none }

def sweepLExact {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R)
    (t : ℕ) (i : Fin W) : SweepLCell R C :=
  let carry := sweepCarryL f c0 regs
  { reg  := if 2 * W - 2 - i.1 ≤ t then (f (regs i) (carry (W - 1 - i.1))).1 else regs i
    goR  := decide (i.1 = t ∧ t + 1 < W)
    back := if i.1 + t = 2 * W - 2 ∧ W - 1 ≤ t then some (carry (W - i.1)) else none }

/-- **Exactness of Generic Leftward Sweep (`sweepL_exact`):**
For ANY `f : R → C → R × C` and `2 ≤ W`, at tick `t = 2 * W - 2`, every cell `i` holds
`(sweepFoldL f c0 regs).1 i` and cell `0` holds `back = some (sweepFoldL f c0 regs).2`! -/
theorem sweepL_exact {R C : Type*} (f : R → C → R × C) {W : ℕ} (hW : 2 ≤ W)
    (c0 : C) (regs : Fin W → R) :
    ∀ t : ℕ, syncRun (sweepLStep f c0) (sweepLInit regs) t = sweepLExact f c0 regs t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun sweepLInit sweepLExact
    simp only [Function.iterate_zero, id_eq]
    have h1 : ¬ (2 * W - 2 - i.1 ≤ 0) := by omega
    have h2 : 0 + 1 < W := by omega
    have h3 : ¬ (W - 1 ≤ 0) := by omega
    simp [h1, h2, h3]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep sweepLStep
    dsimp only
    set carry := sweepCarryL f c0 regs
    have hgo_inc : (match (if h : 0 < i.1 then some (sweepLExact f c0 regs t ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.goR | none => false) = decide (i.1 = t + 1 ∧ t + 1 < W) := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, sweepLExact]
        have : (i.1 - 1 = t ∧ t + 1 < W) ↔ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [this]
      · have hnot : ¬ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [hi0, hnot]
    have hback_inc : (if h : i.1 + 1 < W then some (sweepLExact f c0 regs t ⟨i.1 + 1, h⟩) else none).bind
        SweepLCell.back =
        if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W then
          some (carry (W - 1 - i.1))
        else none := by
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true, Option.bind_some, sweepLExact, and_true]
        have heq : i.1 + 1 + t = i.1 + (t + 1) := by omega
        have hsub : W - (i.1 + 1) = W - 1 - i.1 := by omega
        simp [heq, hsub, carry]
      · simp [hiR]
    rw [hgo_inc, hback_inc]
    unfold sweepLExact
    by_cases hgo : i.1 = t + 1 ∧ t + 1 < W
    · simp only [decide_eq_true hgo, ite_true]
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true]
        have h1 : ¬ (2 * W - 2 - i.1 ≤ t) := by omega
        have h2 : ¬ (2 * W - 2 - i.1 ≤ t + 1) := by omega
        have h3 : t + 1 + 1 < W := by omega
        have h4 : ¬ (i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1) := by omega
        simp only [h1, h2, h4, ite_false]
        simp [h3, hgo.1]
      · -- Hit right wall `i = W - 1` at `t + 1 = W - 1`!
        simp only [hiR, dite_false]
        have h1 : ¬ (2 * W - 2 - i.1 ≤ t) := by omega
        have h2 : 2 * W - 2 - i.1 ≤ t + 1 := by omega
        have h3 : ¬ (t + 1 + 1 < W) := by omega
        have h4 : i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1 := by omega
        have hzero : W - 1 - i.1 = 0 := by omega
        have hone : W - i.1 = 1 := by omega
        have hc0 : carry 0 = c0 := rfl
        have hc1 : carry 1 = (f (regs i) c0).2 := by
          dsimp only [carry]; rw [sweepCarryL]
          have hlt : W - 1 - 0 < W := by omega
          simp only [hlt, dite_true]
          rw [show (⟨W - 1 - 0, hlt⟩ : Fin W) = i from Fin.ext (by dsimp only; omega)]
          rfl
        simp only [h1, h2, h3, h4, hzero, hone, hc0, hc1, and_self, and_false, decide_false,
          ite_true, ite_false, carry]
    · simp only [decide_eq_false hgo, Bool.false_eq_true, ite_false]
      have hnot_go : ¬ (i.1 = t + 1 ∧ t + 1 + 1 < W) := fun h => hgo ⟨h.1, by omega⟩
      by_cases hbk : i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W
      · have hbk_eq : (if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W then
            some (carry (W - 1 - i.1)) else none) = some (carry (W - 1 - i.1)) := by simp [hbk]
        rw [hbk_eq]
        dsimp only
        have h1 : ¬ (2 * W - 2 - i.1 ≤ t) := by omega
        have h2 : 2 * W - 2 - i.1 ≤ t + 1 := by omega
        have h4 : i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1 := by omega
        have hstep : (f (regs i) (carry (W - 1 - i.1))).2 = carry (W - i.1) := by
          dsimp only [carry]
          have heqW : W - i.1 = (W - 1 - i.1) + 1 := by omega
          rw [heqW, sweepCarryL]
          have hlt : W - 1 - (W - 1 - i.1) < W := by omega
          simp only [hlt, dite_true]
          rw [show (⟨W - 1 - (W - 1 - i.1), hlt⟩ : Fin W) = i from Fin.ext (by dsimp only; omega)]
        simp only [h1, h2, hnot_go, h4, hstep, and_self, decide_false, ite_true, ite_false, carry]
      · have hbk_eq : (if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W then
            some (carry (W - 1 - i.1)) else none) = none := by
          split_ifs
          rfl
        rw [hbk_eq]
        dsimp only
        have hle_iff : (2 * W - 2 - i.1 ≤ t) ↔ (2 * W - 2 - i.1 ≤ t + 1) := by
          constructor <;> intro h
          · omega
          · by_contra hc
            by_cases hiR : i.1 + 1 < W
            · apply hbk; exact ⟨by omega, by omega, hiR⟩
            · apply hgo; exact ⟨by omega, by omega⟩
        have hnot_bk : (if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1 then
            some (carry (W - i.1)) else none) = none := by
          split_ifs with h
          · exfalso
            by_cases hiR : i.1 + 1 < W
            · exact hbk ⟨h.1, by omega, hiR⟩
            · exact hgo ⟨by omega, by omega⟩
          · rfl
        simp only [hle_iff, hnot_go, decide_false]
        rw [hnot_bk]

/-! ### 3.5 Concrete Radius-1 Synchronous `BjShift` (`O(W)` Exact `N`-Cell Shift & Mask) -/

/-- Mode for `BjShift`: shift left by `N`, shift right by `N`, fill `N` ones into mask,
or consume the first `N` delimiter flags (`val = true`) left-to-right (for `paramAt`/`myRulesAt`). -/
inductive ShiftMode : Type
  | shiftLeft    : ShiftMode
  | shiftRight   : ShiftMode
  | fillMask     : ShiftMode
  | consumeDelim : ShiftMode
  deriving DecidableEq, Repr

instance : Fintype ShiftMode where
  elems := {.shiftLeft, .shiftRight, .fillMask, .consumeDelim}
  complete x := by cases x <;> simp

/-- Cell state for `bjShiftStep`: runs `bjTick` simultaneously with rightward shift waves
spaced by 2 cells (`pos(wave_k, t) = t - 2*k`), stopping when `bj.d 0 = 0` sends `stopR` to `W - 1`. -/
structure BjShiftCell where
  isZero : Bool          -- true iff cell index `i = 0`
  d      : Fin 3
  b      : Bool
  parity : Bool          -- `false` = even tick (`inject`), `true` = odd tick
  val    : Bool          -- primary bit track being shifted/filled
  val2   : Bool          -- secondary bit track (shifted in lockstep on `shiftRight`!)
  tok    : Option (Bool × Bool) -- rightward shift wave carrying `(b1, b2)`
  stopR  : Bool          -- rightward stop marker launched at `t = 2 * N`
  done0  : Bool          -- true at cell `0` once `stopR` has swept to `W - 1` and returned
  deriving DecidableEq

/-- One radius-1 synchronous tick of `bjShiftStep mode` (using exact `bjTick` dynamics!). -/
def bjShiftStep (mode : ShiftMode)
    (L : Option BjShiftCell) (C : BjShiftCell) (R : Option BjShiftCell) : BjShiftCell :=
  let inject : Bool := !C.parity
  let effB : Bool := if C.isZero && inject && decide (C.d ≠ 0) then true else C.b
  let dR : Fin 3 := match R with | some cR => cR.d | none => 0
  let d' : Fin 3 :=
    if effB then
      if C.d = 2 then 1 else if dR = 0 then 0 else 2
    else C.d
  let b' : Bool :=
    match L with
    | none => false
    | some cL =>
        let effBL : Bool := if cL.isZero && (!cL.parity) && decide (cL.d ≠ 0) then true else cL.b
        effBL && decide (cL.d = 1) && decide (C.d ≠ 0)
  -- Shift-wave token arrival: cell `0` injects on even ticks when `C.d ≠ 0`; cell `i > 0` receives `L.tok`.
  let incTok : Option (Bool × Bool) :=
    if C.isZero then
      if inject && decide (C.d ≠ 0) then
        match mode with
        | .shiftLeft    => some (false, false)
        | .shiftRight   => some (false, false)
        | .fillMask     => some (true, false)
        | .consumeDelim => some (false, false)
      else none
    else
      L.bind BjShiftCell.tok
  let (val', val2', tok') : Bool × Bool × Option (Bool × Bool) :=
    match incTok with
    | none => (C.val, C.val2, none)
    | some (b1, b2) =>
        match mode with
        | .shiftLeft =>
            let vR : Bool := match R with | some cR => cR.val | none => false
            (vR, C.val2, some (false, false))
        | .shiftRight =>
            (b1, b2, some (C.val, C.val2))
        | .fillMask =>
            (b1, C.val2, some (C.val, false))
        | .consumeDelim =>
            if C.val then (false, C.val2, none) else (false, C.val2, some (false, false))
  -- Stop & done signals: when `C.isZero && inject && C.d = 0 && !C.done0`, send `stopR` rightward!
  let stopR' : Bool :=
    if C.isZero then (inject && decide (C.d = 0) && !C.stopR && !C.done0)
    else match L with | some cL => cL.stopR | none => false
  let done0' : Bool :=
    C.done0 || (match R with | some cR => cR.done0 | none => C.stopR)
  { C with d := d', b := b', parity := !C.parity, val := val', val2 := val2',
           tok := tok', stopR := stopR', done0 := done0' }

/-- Initial state for `bjShiftStep` with valid `BjState` `st0` (`bjVal W st0 = N`) and bit arrays `v1, v2`. -/
def bjShiftInit {W : ℕ} (st0 : BjState) (v1 v2 : Fin W → Bool) : Fin W → BjShiftCell :=
  fun i =>
    { isZero := decide (i.1 = 0)
      d := st0.d i.1
      b := st0.b i.1
      parity := false
      val := v1 i
      val2 := v2 i
      tok := none
      stopR := false
      done0 := false }

/-- Pure `k`-step iterate of `bjTick` alternating `true, false, true, false, ...`. -/
def bjIter (st0 : BjState) : ℕ → BjState
  | 0     => st0
  | t + 1 => bjTick (t % 2 == 0) (bjIter st0 t)

theorem bjIter_even (st0 : BjState) (k : ℕ) :
    bjIter st0 (2 * k) = bjDoubleTick^[k] st0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, bjIter, bjIter, ih,
      Function.iterate_succ_apply']
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    simp [h1, h2, bjDoubleTick]

/-- The `(d, b, parity)` projection of `bjShiftStep` tracks `bjIter st0 t` identically! -/
theorem bjShift_tracks_bjIter (mode : ShiftMode) {W : ℕ} (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (v1 v2 : Fin W → Bool) :
    ∀ (t : ℕ) (i : Fin W),
      let c := syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2) t i
      c.isZero = decide (i.1 = 0) ∧
      c.parity = (t % 2 == 1) ∧
      c.d = (bjIter st0 t).d i.1 ∧
      c.b = (bjIter st0 t).b i.1 := by
  have hV_iter : ∀ t : ℕ, BjValid W (bjIter st0 t) ∧
      (bjIter st0 t).b 0 = false ∧
      (t % 2 = 0 → (bjIter st0 t).b 1 = false) := by
    intro t
    induction t with
    | zero => exact ⟨hV, hb0, fun _ => hb1⟩
    | succ t ih =>
      obtain ⟨hVt, hb0t, hb1t⟩ := ih
      unfold bjIter
      by_cases hpar : t % 2 = 0
      · have hmod : (t % 2 == 0) = true := by simp [hpar]
        rw [hmod]
        obtain ⟨hV', hb0', _, _⟩ := bjTick_spec (bjIter st0 t) true hVt (fun _ => ⟨hb0t, hb1t hpar⟩)
        exact ⟨hV', hb0', fun h => by omega⟩
      · have hmod : (t % 2 == 0) = false := by
          have : t % 2 = 1 := by omega
          simp [this]
        rw [hmod]
        obtain ⟨hV', hb0', hb1', _⟩ := bjTick_spec (bjIter st0 t) false hVt (fun h => by cases h)
        exact ⟨hV', hb0', fun _ => hb1' rfl hb0t⟩
  intro t
  induction t with
  | zero =>
    intro i; simp [syncRun, bjShiftInit, bjIter]
  | succ t ih =>
    intro i
    rw [syncRun_succ]
    generalize hcur : syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2) t = cur at ih ⊢
    unfold syncStep bjShiftStep
    dsimp only
    obtain ⟨hiz, hpar, hd, hb⟩ := ih i
    have hpar_not : (!(t % 2 == 1)) = (t % 2 == 0) := by
      by_cases h : t % 2 = 0
      · simp [h]
      · have : t % 2 = 1 := by omega
        simp [this]
    have hpar_succ : (!(t % 2 == 1)) = ((t + 1) % 2 == 1) := by
      by_cases h : t % 2 = 0
      · have h1 : (t + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : t % 2 = 1 := by omega
        have h2 : (t + 1) % 2 = 0 := by omega
        simp [h1, h2]
    have hdR_eq : (match (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none) with
        | some cR => cR.d | none => 0) = (bjIter st0 t).d (i.1 + 1) := by
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true]; exact (ih ⟨i.1 + 1, hiR⟩).2.2.1
      · simp only [hiR, dite_false]
        exact ((hV_iter t).1.1 (i.1 + 1) (by omega)).1.symm
    refine ⟨hiz, by rw [hpar, hpar_succ], ?_, ?_⟩
    · -- `d'`
      rw [hiz, hpar, hpar_not, hd, hb, hdR_eq, bjIter]
      unfold bjTick
      dsimp only
      by_cases hi0 : i.1 = 0
      · by_cases hmod : t % 2 = 0 <;> by_cases hd0 : (bjIter st0 t).d 0 = 0 <;>
          simp [hi0, hmod, hd0]
      · simp [hi0]
    · -- `b'`
      rw [bjIter]
      unfold bjTick
      dsimp only
      by_cases hi0 : 0 < i.1
      · have hne0 : i.1 ≠ 0 := by omega
        obtain ⟨hizL, hparL, hdL, hbL⟩ := ih ⟨i.1 - 1, by omega⟩
        simp only [hi0, dite_true, hne0, ite_false, hizL, hparL, hpar_not, hdL, hbL, hd]
        by_cases h1 : i.1 - 1 = 0
        · by_cases hmod : t % 2 = 0 <;> by_cases hd0 : (bjIter st0 t).d 0 = 0 <;>
            simp [h1, hmod, hd0]
        · simp [h1]
      · have h0 : i.1 = 0 := by omega
        simp [h0]

/-! ### 3.6 Concrete 8-Phase Radius-1 Synchronous Pipeline (`Pipe8` for `HornerMul` & `SRTDiv`) -/

/-- Cell state of the generic 8-phase `(val, nb1, nb2, nb3)` radius-1 synchronous pipeline. -/
@[ext] structure Pipe8Cell (PVal BVal : Type*) where
  phase  : Fin 8
  active : Bool
  val    : PVal
  nb1    : PVal
  nb2    : PVal
  nb3    : PVal
  bcast  : Option BVal
  deriving DecidableEq

/-- One radius-1 synchronous tick of the 8-phase pipeline with:
- `defaultVal : PVal` (boundary value at left of cell `0`),
- `selectBcast : PVal → PVal → PVal → PVal → BVal` (computed at top cell `R = none`),
- `updateVal : BVal → PVal → PVal → PVal → PVal → PVal` (left-radius-3 update!). -/
def pipe8Step {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    (L : Option (Pipe8Cell PVal BVal)) (C : Pipe8Cell PVal BVal)
    (R : Option (Pipe8Cell PVal BVal)) : Pipe8Cell PVal BVal :=
  let nextPhase : Fin 8 := ⟨(C.phase.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩
  if !C.active then
    match R with
    | none =>
        -- Top cell `W - 1` starts round 0 immediately at tick 0!
        let g := selectBcast C.val C.nb1 C.nb2 C.nb3
        { C with active := true, phase := ⟨1, by omega⟩,
                 val := updateVal g C.val C.nb1 C.nb2 C.nb3, bcast := some g }
    | some cR =>
        match cR.bcast with
        | some g =>
            { C with active := true, phase := ⟨1, by omega⟩,
                     val := updateVal g C.val C.nb1 C.nb2 C.nb3, bcast := some g }
        | none => C
  else
    match C.phase.1 with
    | 0 =>
        let gOpt : Option BVal :=
          match R with
          | none    => some (selectBcast C.val C.nb1 C.nb2 C.nb3)
          | some cR => cR.bcast
        match gOpt with
        | some g =>
            { C with phase := nextPhase,
                     val := updateVal g C.val C.nb1 C.nb2 C.nb3, bcast := some g }
        | none => { C with phase := nextPhase, bcast := none }
    | 2 =>
        let vL := match L with | some cL => cL.val | none => defaultVal
        { C with phase := nextPhase, nb1 := vL, bcast := none }
    | 4 =>
        let vL := match L with | some cL => cL.nb1 | none => defaultVal
        { C with phase := nextPhase, nb2 := vL, bcast := none }
    | 6 =>
        let vL := match L with | some cL => cL.nb2 | none => defaultVal
        { C with phase := nextPhase, nb3 := vL, bcast := none }
    | _ =>
        { C with phase := nextPhase, bcast := none }

/-- Pure synchronous round-by-round specification of `Pipe8` on `Fin M` (`1 ≤ M`):
each round computes `g = selectBcast` at top cell `M - 1`, then updates every cell `i`
from `(g, cur i, cur (i-1), cur (i-2), cur (i-3))`. -/
def pipe8Round {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (_hM : 1 ≤ M) (cur : Fin M → PVal) : Fin M → PVal :=
  let getAt (k : ℤ) : PVal :=
    if h : 0 ≤ k ∧ k < (M : ℤ) then cur ⟨k.toNat, by omega⟩ else defaultVal
  let g := selectBcast (getAt (M - 1)) (getAt (M - 2)) (getAt (M - 3)) (getAt (M - 4))
  fun i => updateVal g (getAt i.1) (getAt (i.1 - 1)) (getAt (i.1 - 2)) (getAt (i.1 - 3))

def pipe8Spec {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (hM : 1 ≤ M) (init : Fin M → PVal) (k : ℕ) : Fin M → PVal :=
  (pipe8Round defaultVal selectBcast updateVal hM)^[k] init

/-- Initial `Pipe8Cell` configuration with pre-loaded `(val, nb1, nb2, nb3)` from `init`. -/
def pipe8Init {PVal BVal : Type*} (defaultVal : PVal) {M : ℕ} (init : Fin M → PVal) :
    Fin M → Pipe8Cell PVal BVal :=
  let getAt (k : ℤ) : PVal :=
    if h : 0 ≤ k ∧ k < (M : ℤ) then init ⟨k.toNat, by omega⟩ else defaultVal
  fun i =>
    { phase := ⟨0, by omega⟩
      active := false
      val := getAt i.1
      nb1 := getAt (i.1 - 1)
      nb2 := getAt (i.1 - 2)
      nb3 := getAt (i.1 - 3)
      bcast := none }

/-- Exact space-time state of `pipe8Step` at tick `t` and cell `i : Fin M` (`1 ≤ M`). -/
def pipe8Exact {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (hM : 1 ≤ M) (init : Fin M → PVal) (t : ℕ) (i : Fin M) : Pipe8Cell PVal BVal :=
  let d := M - 1 - i.1
  let getSpec (r : ℕ) (k : ℤ) : PVal :=
    if h : 0 ≤ k ∧ k < (M : ℤ) then pipe8Spec defaultVal selectBcast updateVal hM init r ⟨k.toNat, by omega⟩
    else defaultVal
  if t ≤ d then
    pipe8Init defaultVal init i
  else
    let dt := t - d
    let k := (dt - 1) / 8
    let ph := dt % 8
    let rVal := k + 1
    let rNb1 := if 3 ≤ ph ∨ ph = 0 then k + 1 else k
    let rNb2 := if 5 ≤ ph ∨ ph = 0 then k + 1 else k
    let rNb3 := if 7 ≤ ph ∨ ph = 0 then k + 1 else k
    let g := selectBcast (getSpec k (M - 1)) (getSpec k (M - 2)) (getSpec k (M - 3)) (getSpec k (M - 4))
    { phase  := ⟨ph, Nat.mod_lt _ (by omega)⟩
      active := true
      val    := getSpec rVal i.1
      nb1    := getSpec rNb1 (i.1 - 1)
      nb2    := getSpec rNb2 (i.1 - 2)
      nb3    := getSpec rNb3 (i.1 - 3)
      bcast  := if ph = 1 then some g else none }

/-- **Exactness of the 8-Phase Radius-1 Synchronous Pipeline (`pipe8_exact`):**
At EVERY tick `t` and EVERY cell `i : Fin M`, `pipe8Step` equals `pipe8Exact`!
In particular, after `t = 8 * K + M - 1` ticks (specifically at `t = 8 * K + (M - 1 - i)` + 1,
or frozen at round `K` via `val` at `t = 8 * K + (M - 1 - i) + 1`), cell `i` holds the
**EXACT** `K`-round iterate `pipe8Spec ... init K i`! -/
theorem pipe8_exact {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (hM : 1 ≤ M) (init : Fin M → PVal) :
    ∀ t : ℕ, syncRun (pipe8Step defaultVal selectBcast updateVal) (pipe8Init defaultVal init) t =
      pipe8Exact defaultVal selectBcast updateVal hM init t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun pipe8Exact
    simp only [Function.iterate_zero, id_eq, Nat.zero_le, ↓reduceIte]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep pipe8Step
    dsimp only
    set d := M - 1 - i.1
    let getSpec (r : ℕ) (k : ℤ) : PVal :=
      if h : 0 ≤ k ∧ k < (M : ℤ) then pipe8Spec defaultVal selectBcast updateVal hM init r ⟨k.toNat, by omega⟩
      else defaultVal
    have hspec_succ : ∀ (k : ℕ) (j : Fin M),
        pipe8Spec defaultVal selectBcast updateVal hM init (k + 1) j =
          updateVal (selectBcast (getSpec k (M - 1)) (getSpec k (M - 2)) (getSpec k (M - 3)) (getSpec k (M - 4)))
            (getSpec k j.1) (getSpec k (j.1 - 1)) (getSpec k (j.1 - 2)) (getSpec k (j.1 - 3)) := by
      intro k j; simp [pipe8Spec, Function.iterate_succ_apply', pipe8Round, getSpec]
    by_cases hlt : t < d
    · -- Still waiting (`t + 1 ≤ d`): neither top cell nor has `R.bcast = some`!
      have hiR : i.1 + 1 < M := by omega
      have hC : pipe8Exact defaultVal selectBcast updateVal hM init t i = pipe8Init defaultVal init i := by
        unfold pipe8Exact; simp [show t ≤ M - 1 - i.1 by omega]
      have hR_le : t ≤ M - 1 - (i.1 + 1) := by omega
      have hR : pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 + 1, hiR⟩ =
          pipe8Init defaultVal init ⟨i.1 + 1, hiR⟩ := by
        unfold pipe8Exact; simp [hR_le]
      simp only [hiR, ↓reduceDIte, hC, hR, pipe8Init, Bool.not_false, ↓reduceIte]
      unfold pipe8Exact
      simp [show t + 1 ≤ M - 1 - i.1 by omega, pipe8Init]
    · by_cases heq : t = d
      · -- Exact activation tick `t = d` → becomes `active := true, phase := 1, val := round 1 i`!
        have hC : pipe8Exact defaultVal selectBcast updateVal hM init t i = pipe8Init defaultVal init i := by
          unfold pipe8Exact; simp [show t ≤ M - 1 - i.1 by omega]
        set g0 := selectBcast (getSpec 0 (M - 1)) (getSpec 0 (M - 2)) (getSpec 0 (M - 3)) (getSpec 0 (M - 4))
        have hval1 : updateVal g0 (pipe8Init (BVal := BVal) defaultVal init i).val
            (pipe8Init (BVal := BVal) defaultVal init i).nb1
            (pipe8Init (BVal := BVal) defaultVal init i).nb2
            (pipe8Init (BVal := BVal) defaultVal init i).nb3 = getSpec 1 i.1 := by
          have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (M : ℤ) := by omega
          have hget1 : getSpec 1 i.1 = pipe8Spec defaultVal selectBcast updateVal hM init 1 i := by
            simp [getSpec, hi_in]
          rw [hget1, show (1 : ℕ) = 0 + 1 from rfl, hspec_succ 0 i]
          simp only [g0, getSpec, pipe8Init, pipe8Spec, Function.iterate_zero, id_eq]
        by_cases hiR : i.1 + 1 < M
        · -- Non-top cell: `R` is at `dt = t - (d - 1) = 1`, so `R.bcast = some g0`!
          have hR_gt : ¬ (t ≤ M - 1 - (i.1 + 1)) := by omega
          have hR_dt : t - (M - 1 - (i.1 + 1)) = 1 := by omega
          have hR_bc : (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 + 1, hiR⟩).bcast =
              some g0 := by
            unfold pipe8Exact
            simp only [hR_gt, ite_false, hR_dt, Nat.sub_self, Nat.zero_div,
              show 1 % 8 = 1 by decide, ite_true, g0, getSpec]
          have hC_act : (pipe8Init (BVal := BVal) defaultVal init i).active = false := rfl
          simp only [hiR, dite_true, hC, hC_act, Bool.not_false, ite_true, hR_bc, hval1]
          unfold pipe8Exact
          have hgt' : ¬ (t + 1 ≤ M - 1 - i.1) := by omega
          have hdt' : t + 1 - (M - 1 - i.1) = 1 := by omega
          simp only [hgt', ite_false, hdt', Nat.sub_self, Nat.zero_div, show 1 % 8 = 1 by decide,
            show ¬ (3 ≤ 1 ∨ 1 = 0) by decide, show ¬ (5 ≤ 1 ∨ 1 = 0) by decide,
            show ¬ (7 ≤ 1 ∨ 1 = 0) by decide, ite_true, ite_false]
          simp only [pipe8Init, getSpec, pipe8Spec, Function.iterate_zero, id_eq, g0]
        · -- Top cell `i = M - 1`, `t = 0`: computes `g0` locally!
          have hM1 : ((i.1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
          have hM2 : ((i.1 : ℕ) : ℤ) - 1 = (M : ℤ) - 2 := by omega
          have hM3 : ((i.1 : ℕ) : ℤ) - 2 = (M : ℤ) - 3 := by omega
          have hM4 : ((i.1 : ℕ) : ℤ) - 3 = (M : ℤ) - 4 := by omega
          have hg0_eq : selectBcast (pipe8Init (BVal := BVal) defaultVal init i).val
              (pipe8Init (BVal := BVal) defaultVal init i).nb1
              (pipe8Init (BVal := BVal) defaultVal init i).nb2
              (pipe8Init (BVal := BVal) defaultVal init i).nb3 = g0 := by
            dsimp only [g0, getSpec, pipe8Init, pipe8Spec]
            simp only [Function.iterate_zero, id_eq]
            rw [hM2, hM3, hM4, hM1]
          have hC_act : (pipe8Init (BVal := BVal) defaultVal init i).active = false := rfl
          simp only [hiR, dite_false, hC, hC_act, Bool.not_false, ite_true, hg0_eq, hval1]
          unfold pipe8Exact
          have hgt' : ¬ (t + 1 ≤ M - 1 - i.1) := by omega
          have hdt' : t + 1 - (M - 1 - i.1) = 1 := by omega
          simp only [hgt', ite_false, hdt', Nat.sub_self, Nat.zero_div, show 1 % 8 = 1 by decide,
            show ¬ (3 ≤ 1 ∨ 1 = 0) by decide, show ¬ (5 ≤ 1 ∨ 1 = 0) by decide,
            show ¬ (7 ≤ 1 ∨ 1 = 0) by decide, ite_true, ite_false]
          simp only [pipe8Init, getSpec, pipe8Spec, Function.iterate_zero, id_eq, g0]
      · -- Active cell `t > d`: split on `ph = (t - d) % 8 ∈ {0, 1, 2, 3, 4, 5, 6, 7}`!
        have hgt : ¬ (t ≤ M - 1 - i.1) := by omega
        have hgt' : ¬ (t + 1 ≤ M - 1 - i.1) := by omega
        set dt := t - (M - 1 - i.1)
        set k := (dt - 1) / 8
        set ph := dt % 8
        have hdt_pos : 1 ≤ dt := by omega
        have hdt_succ : t + 1 - (M - 1 - i.1) = dt + 1 := by omega
        have hph_lt : ph < 8 := Nat.mod_lt _ (by omega)
        have hC_eq : pipe8Exact defaultVal selectBcast updateVal hM init t i =
            { phase  := ⟨ph, hph_lt⟩
              active := true
              val    := getSpec (k + 1) i.1
              nb1    := getSpec (if 3 ≤ ph ∨ ph = 0 then k + 1 else k) (i.1 - 1)
              nb2    := getSpec (if 5 ≤ ph ∨ ph = 0 then k + 1 else k) (i.1 - 2)
              nb3    := getSpec (if 7 ≤ ph ∨ ph = 0 then k + 1 else k) (i.1 - 3)
              bcast  := if ph = 1 then
                some (selectBcast (getSpec k (M - 1)) (getSpec k (M - 2))
                  (getSpec k (M - 3)) (getSpec k (M - 4))) else none } := by
          unfold pipe8Exact; simp only [hgt, ite_false, dt, k, ph, getSpec]
        rw [hC_eq]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        interval_cases hph : ph
        · -- `ph = 0`: start of round `k + 1`! All `(val, nb1, nb2, nb3)` are at round `k + 1`!
          have hk' : ((dt + 1) - 1) / 8 = k + 1 := by omega
          have hph' : (dt + 1) % 8 = 1 := by omega
          have hg_next : (match (if h : i.1 + 1 < M then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 + 1, h⟩) else none) with
              | none => some (selectBcast (getSpec (k + 1) i.1)
                  (getSpec (if 3 ≤ 0 ∨ 0 = 0 then k + 1 else k) (i.1 - 1))
                  (getSpec (if 5 ≤ 0 ∨ 0 = 0 then k + 1 else k) (i.1 - 2))
                  (getSpec (if 7 ≤ 0 ∨ 0 = 0 then k + 1 else k) (i.1 - 3)))
              | some cR => cR.bcast) =
              some (selectBcast (getSpec (k + 1) (M - 1)) (getSpec (k + 1) (M - 2))
                (getSpec (k + 1) (M - 3)) (getSpec (k + 1) (M - 4))) := by
            by_cases hiR : i.1 + 1 < M
            · simp only [hiR, dite_true]
              unfold pipe8Exact
              have hRgt : ¬ (t ≤ M - 1 - (i.1 + 1)) := by omega
              have hRdt : t - (M - 1 - (i.1 + 1)) = dt + 1 := by omega
              simp only [hRgt, ite_false, hRdt, hk', hph', ite_true, getSpec]
            · simp only [hiR, dite_false, or_true, ite_true]
              have hM1 : ((i.1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
              have hM2 : ((i.1 : ℕ) : ℤ) - 1 = (M : ℤ) - 2 := by omega
              have hM3 : ((i.1 : ℕ) : ℤ) - 2 = (M : ℤ) - 3 := by omega
              have hM4 : ((i.1 : ℕ) : ℤ) - 3 = (M : ℤ) - 4 := by omega
              rw [hM2, hM3, hM4, hM1]
          rw [hg_next]
          unfold pipe8Exact
          simp only [hgt', ite_false, hdt_succ, hk', hph',
            show (0 + 1) % 8 = 1 by decide,
            show ¬ (3 ≤ 1 ∨ 1 = 0) by decide, show ¬ (5 ≤ 1 ∨ 1 = 0) by decide,
            show ¬ (7 ≤ 1 ∨ 1 = 0) by decide, or_true, ite_true, ite_false, getSpec]
          refine Pipe8Cell.ext rfl rfl ?_ rfl rfl rfl rfl
          simpa [getSpec, show (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (M : ℤ) by omega] using
            (hspec_succ (k + 1) i).symm
        · -- `ph = 1 → 2` (wait tick)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 2 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 2 → 3`: latch `nb1 ← L.val` (which is at `rVal = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 3 := by omega
          have hLval : (match (if h : 0 < i.1 then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 - 1, by omega⟩) else none) with
              | some cL => cL.val | none => defaultVal) = getSpec (k + 1) (i.1 - 1) := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, dite_true]
              unfold pipe8Exact
              have hLgt : ¬ (t ≤ M - 1 - (i.1 - 1)) := by omega
              have hLk : (t - (M - 1 - (i.1 - 1)) - 1) / 8 = k := by omega
              simp only [hLgt, ite_false, hLk, getSpec]
              have hcast : ((i.1 - 1 : ℕ) : ℤ) = (i.1 : ℤ) - 1 := by omega
              rw [hcast]
            · have hi0' : i.1 = 0 := by omega
              simp [hi0', getSpec]
          rw [hLval]
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 3 → 4` (wait tick)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 4 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 4 → 5`: latch `nb2 ← L.nb1` (`L` is at `ph = 3`, so `rNb1 = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 5 := by omega
          have hLnb1 : (match (if h : 0 < i.1 then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 - 1, by omega⟩) else none) with
              | some cL => cL.nb1 | none => defaultVal) = getSpec (k + 1) (i.1 - 2) := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, dite_true]
              unfold pipe8Exact
              have hLgt : ¬ (t ≤ M - 1 - (i.1 - 1)) := by omega
              have hLk : (t - (M - 1 - (i.1 - 1)) - 1) / 8 = k := by omega
              have hLph : (t - (M - 1 - (i.1 - 1))) % 8 = 3 := by omega
              simp only [hLgt, ite_false, hLk, hLph, show 3 ≤ 3 ∨ 3 = 0 by decide, ite_true, getSpec]
              have hcast : ((i.1 - 1 : ℕ) : ℤ) - 1 = (i.1 : ℤ) - 2 := by omega
              rw [hcast]
            · have hi0' : i.1 = 0 := by omega
              simp [hi0', getSpec]
          rw [hLnb1]
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 5 → 6` (wait tick)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 6 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 6 → 7`: latch `nb3 ← L.nb2` (`L` is at `ph = 5`, so `rNb2 = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 7 := by omega
          have hLnb2 : (match (if h : 0 < i.1 then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 - 1, by omega⟩) else none) with
              | some cL => cL.nb2 | none => defaultVal) = getSpec (k + 1) (i.1 - 3) := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, dite_true]
              unfold pipe8Exact
              have hLgt : ¬ (t ≤ M - 1 - (i.1 - 1)) := by omega
              have hLk : (t - (M - 1 - (i.1 - 1)) - 1) / 8 = k := by omega
              have hLph : (t - (M - 1 - (i.1 - 1))) % 8 = 5 := by omega
              simp only [hLgt, ite_false, hLk, hLph, show 5 ≤ 5 ∨ 5 = 0 by decide, ite_true, getSpec]
              have hcast : ((i.1 - 1 : ℕ) : ℤ) - 2 = (i.1 : ℤ) - 3 := by omega
              rw [hcast]
            · have hi0' : i.1 = 0 := by omega
              simp [hi0', getSpec]
          rw [hLnb2]
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 7 → 0`: advance to phase `0` of next round (`k` stays `k`, `ph' = 0` so all `r = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 0 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]

/-! ### 3.7 Mirror Lemma, Sweep Arithmetic (`addBin`, `subBin`, `sdToBin`, `binToBj`), `BjShift` Exactness, and `Pipe8` Instantiations -/

/-- Left-right mirror of any radius-1 synchronous transition function. -/
def mirrorStep {α : Type*} (step : Option α → α → Option α → α) :
    Option α → α → Option α → α :=
  fun L C R => step R C L

/-- Reversing `Fin W` conjugates `syncRun step` into `syncRun (mirrorStep step)`. -/
theorem syncRun_mirror {α : Type*} (step : Option α → α → Option α → α)
    {W : ℕ} (init : Fin W → α) :
    ∀ (t : ℕ) (i : Fin W),
      syncRun (mirrorStep step) (fun j => init ⟨W - 1 - j.1, by omega⟩) t i =
        syncRun step init t ⟨W - 1 - i.1, by omega⟩ := by
  intro t
  induction t with
  | zero => intro i; simp [syncRun]
  | succ t ih =>
    intro i
    rw [syncRun_succ, syncRun_succ]
    generalize hcur : syncRun (mirrorStep step) (fun j : Fin W => init ⟨W - 1 - j.1, by have := j.isLt; omega⟩) t = cur at ih ⊢
    unfold syncStep mirrorStep
    have hL : (if h : 0 < i.1 then some (cur ⟨i.1 - 1, by have := i.isLt; omega⟩) else none) =
        (if h : W - 1 - i.1 + 1 < W then some (syncRun step init t ⟨W - 1 - i.1 + 1, h⟩) else none) := by
      by_cases hi0 : 0 < i.1
      · have hR : W - 1 - i.1 + 1 < W := by omega
        simp only [hi0, hR, dite_true]
        rw [ih ⟨i.1 - 1, by have := i.isLt; omega⟩]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · have hR : ¬ (W - 1 - i.1 + 1 < W) := by omega
        simp [hi0, hR]
    have hR : (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none) =
        (if h : 0 < W - 1 - i.1 then some (syncRun step init t ⟨W - 1 - i.1 - 1, by omega⟩) else none) := by
      by_cases hiR : i.1 + 1 < W
      · have hL' : 0 < W - 1 - i.1 := by omega
        simp only [hiR, hL', dite_true]
        rw [ih ⟨i.1 + 1, hiR⟩]
      · have hL' : ¬ (0 < W - 1 - i.1) := by omega
        simp [hiR, hL']
    dsimp only
    rw [hL, hR, ih i]

/-- Mirror conveyor (`mirrorStep convStep`) right-aligns any segment `[p, p + len)` to `[W - len, W)`! -/
theorem conveyorR_done {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W)
    {t : ℕ} (ht : W - p ≤ t) (i : Fin W) :
    let revSrc : Fin W → Bool := fun k => src ⟨W - 1 - k.1, by have := k.isLt; omega⟩
    let mInit : Fin W → ConvCell := fun j =>
      convInit revSrc (W - (p + len)) len ⟨W - 1 - j.1, by have := j.isLt; omega⟩
    (syncRun (mirrorStep convStep) mInit t i).dst =
      (if h : W - len ≤ i.1 then src ⟨p + (i.1 - (W - len)), by have := i.isLt; omega⟩ else false) ∧
    (syncRun (mirrorStep convStep) mInit t i).filled = decide (W - len ≤ i.1) := by
  intro revSrc mInit
  have hmir := syncRun_mirror convStep (convInit revSrc (W - (p + len)) len) t i
  change (syncRun (mirrorStep convStep) mInit t i) = _ at hmir
  rw [hmir]
  have hpl' : W - (p + len) + len ≤ W := by omega
  have ht' : W - (p + len) + len ≤ t := by omega
  have hd := conveyor_done revSrc (W - (p + len)) len hpl' ht' ⟨W - 1 - i.1, by have := i.isLt; omega⟩
  have hiff : (W - 1 - i.1 < len) ↔ (W - len ≤ i.1) := by omega
  refine ⟨?_, ?_⟩
  · rw [hd.2]
    by_cases h : W - len ≤ i.1
    · have h' : W - 1 - i.1 < len := hiff.mpr h
      simp only [h, h', dite_true, revSrc]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · have h' : ¬ (W - 1 - i.1 < len) := fun hc => h (hiff.mp hc)
      simp only [h, h', dite_false]
  · rw [hd.1]; simp [hiff]

/-! #### Generic Telescoping Lemma for `sweepCarryR` / `sweepFoldR` Arithmetic -/

/-- Generic positional-base-2 telescoping lemma for ANY rightward sweep `sweepFoldR step c0 regs`. -/
theorem sweepFoldR_telescope {R C : Type*} (step : R → C → R × C)
    (phi outVal : R → ℤ) (psi : C → ℤ)
    (hcell : ∀ r c, outVal (step r c).1 - 2 * psi (step r c).2 = phi r - psi c)
    {W : ℕ} (c0 : C) (regs : Fin W → R) :
    ∀ k ≤ W,
      (∑ i ∈ Finset.range k,
          (if h : i < W then outVal ((sweepFoldR step c0 regs).1 ⟨i, h⟩) else 0) * (2 : ℤ) ^ i) -
        (2 : ℤ) ^ k * psi (sweepCarryR step c0 regs k) =
      (∑ i ∈ Finset.range k,
          (if h : i < W then phi (regs ⟨i, h⟩) else 0) * (2 : ℤ) ^ i) - psi c0 := by
  intro k hk
  induction k with
  | zero => simp [sweepCarryR]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : k < W := by omega
    have hcarry_succ : sweepCarryR step c0 regs (k + 1) =
        (step (regs ⟨k, hlt⟩) (sweepCarryR step c0 regs k)).2 := by
      rw [sweepCarryR]; simp only [hlt, dite_true]
    have hfold_k : (sweepFoldR step c0 regs).1 ⟨k, hlt⟩ =
        (step (regs ⟨k, hlt⟩) (sweepCarryR step c0 regs k)).1 := rfl
    have hc := congrArg (· * (2 : ℤ) ^ k) (hcell (regs ⟨k, hlt⟩) (sweepCarryR step c0 regs k))
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have ih' := ih (by omega)
    simp only [hlt, dite_true, hcarry_succ, hfold_k] at ih' ⊢
    rw [hpow]; linarith

/-- One-cell ripple-carry binary addition step (`(a, b) + cin → (sumBit, cout)`). -/
def addBinStep (ab : Bool × Bool) (cin : Bool) : Bool × Bool :=
  let s : ℕ := (if ab.1 then 1 else 0) + (if ab.2 then 1 else 0) + (if cin then 1 else 0)
  (decide (s % 2 = 1), decide (2 ≤ s))

/-- Exact positional value of ripple-carry addition (`sweepFoldR addBinStep false`). -/
theorem addBin_val {W : ℕ} (a b : Fin W → Bool) :
    let res := sweepFoldR (fun (p : Bool × Bool) (c : Bool) =>
      let (s, c') := addBinStep p c; ((s, false), c')) false (fun i => (a i, b i))
    natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩).1 else false) +
      (if res.2 then 2 ^ W else 0) =
    natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) +
    natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) := by
  intro res
  have htel := sweepFoldR_telescope
    (fun (p : Bool × Bool) (c : Bool) => let (s, c') := addBinStep p c; ((s, false), c'))
    (fun p => (if p.1 then (1 : ℤ) else 0) + (if p.2 then 1 else 0))
    (fun p => if p.1 then (1 : ℤ) else 0)
    (fun c => if c then -(1 : ℤ) else 0)
    (fun p c => by rcases p with ⟨x, y⟩; cases x <;> cases y <;> cases c <;> rfl)
    false (fun i => (a i, b i)) W (le_refl W)
  have hnat : ∀ (f : Fin W → Bool),
      ((natVal W (fun i => if h : i < W then f ⟨i, h⟩ else false) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range W, (if h : i < W then if f ⟨i, h⟩ then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    intro f
    unfold natVal
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]
    cases f ⟨i, hlt⟩ <;> simp
  have h1 := hnat (fun i => (res.1 i).1)
  have h2 := hnat a
  have h3 := hnat b
  have hsum_add : (∑ i ∈ Finset.range W,
      (if h : i < W then (if a ⟨i, h⟩ then (1 : ℤ) else 0) + (if b ⟨i, h⟩ then 1 else 0) else 0) * (2 : ℤ) ^ i) =
      ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) : ℕ) : ℤ) +
      ((natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
    rw [h2, h3, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; ring
  have hcarry_eq : sweepCarryR (fun (p : Bool × Bool) (c : Bool) =>
      let (s, c') := addBinStep p c; ((s, false), c')) false (fun i => (a i, b i)) W = res.2 := rfl
  rw [← h1, hsum_add, hcarry_eq] at htel
  have hz : ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩).1 else false) +
      (if res.2 then 2 ^ W else 0) : ℕ) : ℤ) =
      ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) +
        natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
    push_cast
    cases hres2 : res.2 <;> simp [hres2] at htel ⊢ <;> linarith
  exact_mod_cast hz

/-- One-cell ripple-borrow binary subtraction step (`a - b - bin → (diffBit, bout)`). -/
def subBinStep (ab : Bool × Bool) (bin : Bool) : Bool × Bool :=
  let v : ℤ := (if ab.1 then 1 else 0) - (if ab.2 then 1 else 0) - (if bin then 1 else 0)
  (decide (v % 2 ≠ 0), decide (v < 0))

/-- Exact positional value of ripple-borrow subtraction (`sweepFoldR subBinStep false`).
Notice: `res.2 = true ↔ natVal W a < natVal W b`! -/
theorem subBin_val {W : ℕ} (a b : Fin W → Bool) :
    let res := sweepFoldR (fun (p : Bool × Bool) (c : Bool) =>
      let (d, c') := subBinStep p c; ((d, false), c')) false (fun i => (a i, b i))
    ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩).1 else false) : ℕ) : ℤ) -
      (if res.2 then (2 : ℤ) ^ W else 0) =
    ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) : ℕ) : ℤ) -
    ((natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
  intro res
  have htel := sweepFoldR_telescope
    (fun (p : Bool × Bool) (c : Bool) => let (d, c') := subBinStep p c; ((d, false), c'))
    (fun p => (if p.1 then (1 : ℤ) else 0) - (if p.2 then 1 else 0))
    (fun p => if p.1 then (1 : ℤ) else 0)
    (fun c => if c then (1 : ℤ) else 0)
    (fun p c => by rcases p with ⟨x, y⟩; cases x <;> cases y <;> cases c <;> rfl)
    false (fun i => (a i, b i)) W (le_refl W)
  have hnat : ∀ (f : Fin W → Bool),
      ((natVal W (fun i => if h : i < W then f ⟨i, h⟩ else false) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range W, (if h : i < W then if f ⟨i, h⟩ then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    intro f; unfold natVal; push_cast
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; cases f ⟨i, hlt⟩ <;> simp
  have hsum_sub : (∑ i ∈ Finset.range W,
      (if h : i < W then (if a ⟨i, h⟩ then (1 : ℤ) else 0) - (if b ⟨i, h⟩ then 1 else 0) else 0) * (2 : ℤ) ^ i) =
      ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) : ℕ) : ℤ) -
      ((natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
    rw [hnat a, hnat b, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; ring
  have hcarry_eq : sweepCarryR (fun (p : Bool × Bool) (c : Bool) =>
      let (d, c') := subBinStep p c; ((d, false), c')) false (fun i => (a i, b i)) W = res.2 := rfl
  rw [← hnat (fun i => (res.1 i).1), hsum_sub, hcarry_eq] at htel
  cases hres2 : res.2 <;> simp [hres2] at htel ⊢ <;> linarith

/-- One-cell signed-digit `SD` → unsigned binary step (`d - bin → (bit, bout)`). -/
def sdToBinStep (d : SD) (bin : Bool) : Bool × Bool :=
  let v : ℤ := d.toInt - (if bin then 1 else 0)
  (decide (v % 2 ≠ 0), decide (v < 0))

/-- Exact conversion from signed-digit array `d : Fin W → SD` to binary + sign borrow flag
via ONE rightward sweep (`sweepFoldR`). -/
theorem sdToBin_val {W : ℕ} (d : Fin W → SD) :
    let res := sweepFoldR (fun (x : SD) (c : Bool) =>
      let (b, c') := sdToBinStep x c; (if b then SD.pos else SD.zero, c')) false d
    ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩ == SD.pos) else false) : ℕ) : ℤ) -
      (if res.2 then (2 : ℤ) ^ W else 0) =
    sdVal W (fun i => if h : i < W then d ⟨i, h⟩ else .zero) := by
  intro res
  have htel := sweepFoldR_telescope
    (fun (x : SD) (c : Bool) => let (b, c') := sdToBinStep x c; (if b then SD.pos else SD.zero, c'))
    (fun x => x.toInt)
    (fun x => if x == SD.pos then (1 : ℤ) else 0)
    (fun c => if c then (1 : ℤ) else 0)
    (fun x c => by cases x <;> cases c <;> rfl)
    false d W (le_refl W)
  have hL : ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩ == SD.pos) else false) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range W, (if h : i < W then if res.1 ⟨i, h⟩ == SD.pos then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    unfold natVal; push_cast
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; cases res.1 ⟨i, hlt⟩ <;> simp
  have hR : sdVal W (fun i => if h : i < W then d ⟨i, h⟩ else .zero) =
      ∑ i ∈ Finset.range W, (if h : i < W then (d ⟨i, h⟩).toInt else 0) * (2 : ℤ) ^ i := by
    unfold sdVal
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]
  have hcarry_eq : sweepCarryR (fun (x : SD) (c : Bool) =>
      let (b, c') := sdToBinStep x c; (if b then SD.pos else SD.zero, c')) false d W = res.2 := rfl
  rw [← hL, ← hR, hcarry_eq] at htel
  cases hres2 : res.2 <;> simp [hres2] at htel ⊢ <;> linarith

/-- Step 1 of `binToBj` (leftward sweep `sweepFoldL`): computes `hasAbove[i] = ∃ j > i, bits[j]`. -/
def hasAboveStep (bit : Bool × Bool) (seenOne : Bool) : (Bool × Bool) × Bool :=
  ((bit.1, seenOne), seenOne || bit.1)

/-- Step 2 of `binToBj` (rightward sweep `sweepFoldR`): converts `(bit, hasAbove)` to bijective
base-2 digit `d ∈ {0, 1, 2}` and borrow `bor'`. -/
def binToBjStep (ba : Bool × Bool) (bor : Bool) : Fin 3 × Bool :=
  let v : ℤ := (if ba.1 then 1 else 0) - (if bor then 1 else 0)
  if !ba.2 && v == 0 then (0, false)
  else if v == 1 then (1, false)
  else if v == 0 then (2, true)
  else (1, true)

/-- Exactness of the 2-sweep binary-to-bijective base-2 converter (`sweepL` + `sweepR`, `4 * W` ticks):
produces a valid `BjState` with `BjValid W st`, `st.b = all false`, and `bjVal W st = natVal W bits`! -/
theorem binToBj_spec {W : ℕ} (bits : Fin W → Bool) :
    let step1 := (sweepFoldL hasAboveStep false (fun i => (bits i, false))).1
    let step2 := (sweepFoldR (fun (r : Bool × Bool × Fin 3) (c : Bool) =>
      let (d', c') := binToBjStep (r.1, r.2.1) c; ((r.1, r.2.1, d'), c'))
      false (fun i => (bits i, (step1 i).2, (0 : Fin 3)))).1
    let st : BjState := ⟨fun i => if h : i < W then (step2 ⟨i, h⟩).2.2 else 0, fun _ => false⟩
    BjValid W st ∧ st.b 0 = false ∧ st.b 1 = false ∧
    bjVal W st = ((natVal W (fun i => if h : i < W then bits ⟨i, h⟩ else false) : ℕ) : ℤ) := by
  intro step1 step2 st
  -- Characterize `sweepCarryL hasAboveStep` (true iff some bit at index `≥ W - k` is true)
  have hcarryL : ∀ k ≤ W,
      sweepCarryL hasAboveStep false (fun i => (bits i, false)) k = true ↔
        ∃ j : Fin W, W - k ≤ j.1 ∧ bits j = true := by
    intro k hk
    induction k with
    | zero =>
      simp only [sweepCarryL, Nat.sub_zero, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj; have := j.isLt; omega
    | succ k ih =>
      rw [sweepCarryL]
      have hlt : W - 1 - k < W := by omega
      simp only [hlt, dite_true, hasAboveStep, Bool.or_eq_true, ih (by omega)]
      constructor
      · rintro (⟨j, hj, hb⟩ | hb)
        · exact ⟨j, by omega, hb⟩
        · exact ⟨⟨W - 1 - k, hlt⟩, by dsimp only; omega, hb⟩
      · rintro ⟨j, hj, hb⟩
        by_cases hge : W - k ≤ j.1
        · exact Or.inl ⟨j, hge, hb⟩
        · right
          have hjeq : j = ⟨W - 1 - k, hlt⟩ := Fin.ext (by dsimp only; omega)
          rwa [← hjeq]
  have habove : ∀ i : Fin W, (step1 i).2 = true ↔ ∃ j : Fin W, i.1 < j.1 ∧ bits j = true := by
    intro i
    change sweepCarryL hasAboveStep false (fun k => (bits k, false)) (W - 1 - i.1) = true ↔ _
    rw [hcarryL (W - 1 - i.1) (by omega)]
    constructor <;> rintro ⟨j, hj, hb⟩ <;> exact ⟨j, by omega, hb⟩
  -- Characterize `sweepCarryR binToBjStep`: borrow `= true` implies some bit at index `≥ k` is true!
  let f2 := fun (r : Bool × Bool × Fin 3) (c : Bool) =>
    let (d', c') := binToBjStep (r.1, r.2.1) c; ((r.1, r.2.1, d'), c')
  let r2 : Fin W → Bool × Bool × Fin 3 := fun i => (bits i, (step1 i).2, 0)
  have hbor_imp : ∀ k ≤ W,
      sweepCarryR f2 false r2 k = true → ∃ j : Fin W, k ≤ j.1 ∧ bits j = true := by
    intro k hk
    induction k with
    | zero => simp [sweepCarryR]
    | succ k ih =>
      rw [sweepCarryR]
      have hlt : k < W := by omega
      simp only [hlt, dite_true]
      intro htrue
      by_cases hab : (step1 ⟨k, hlt⟩).2 = true
      · obtain ⟨j, hj, hbj⟩ := (habove ⟨k, hlt⟩).mp hab
        dsimp only at hj
        exact ⟨j, by omega, hbj⟩
      · have habF : (step1 ⟨k, hlt⟩).2 = false := by
          cases h : (step1 ⟨k, hlt⟩).2 <;> simp_all
        cases hck : sweepCarryR f2 false r2 k
        · rw [hck] at htrue
          cases hbk : bits ⟨k, hlt⟩ <;> simp [f2, r2, binToBjStep, habF, hbk] at htrue
        · rw [hck] at htrue
          cases hbk : bits ⟨k, hlt⟩
          · obtain ⟨j, hj, hbj⟩ := ih (by omega) hck
            have hjne : j.1 ≠ k := by
              intro heq
              have : j = ⟨k, hlt⟩ := Fin.ext heq
              rw [this, hbk] at hbj; cases hbj
            exact ⟨j, by omega, hbj⟩
          · simp [f2, r2, binToBjStep, habF, hbk] at htrue
  -- At `k = W`, borrow MUST be `false`!
  have hborW : sweepCarryR f2 false r2 W = false := by
    cases h : sweepCarryR f2 false r2 W
    · rfl
    · exfalso; obtain ⟨j, hj, _⟩ := hbor_imp W (le_refl W) h; omega
  -- If `step2 i` has `d = 0`, then `above i = false` and `carry (i+1) = false`, so all `j > i` have `d = 0`!
  have hd_zero_imp : ∀ i : Fin W, (step2 i).2.2 = 0 →
      (step1 i).2 = false ∧ sweepCarryR f2 false r2 (i.1 + 1) = false := by
    intro i hd0
    change (binToBjStep (bits i, (step1 i).2) (sweepCarryR f2 false r2 i.1)).1 = 0 at hd0
    have hnext : sweepCarryR f2 false r2 (i.1 + 1) =
        (binToBjStep (bits i, (step1 i).2) (sweepCarryR f2 false r2 i.1)).2 := by
      rw [sweepCarryR]; simp [i.isLt, f2, r2]
    rw [hnext]
    cases h1 : bits i <;> cases h2 : (step1 i).2 <;> cases h3 : sweepCarryR f2 false r2 i.1 <;>
      simp [binToBjStep, h1, h2, h3] at hd0 ⊢
  -- Prove `BjValid W st`
  have hvalid : BjValid W st := by
    refine ⟨fun i hi => ⟨by simp [st, show ¬ (i < W) by omega], rfl⟩,
            fun _ h => (by cases h),
            fun _ h => (by cases h), ?_⟩
    intro i hd0
    refine ⟨?_, rfl⟩
    by_cases hi1 : i + 1 < W
    · have hi : i < W := by omega
      simp only [st, hi, hi1, dite_true] at hd0 ⊢
      obtain ⟨habF, hcarF⟩ := hd_zero_imp ⟨i, hi⟩ hd0
      have hbi1 : bits ⟨i + 1, hi1⟩ = false := by
        cases h : bits ⟨i + 1, hi1⟩
        · rfl
        · exfalso
          have : (step1 ⟨i, hi⟩).2 = true := (habove ⟨i, hi⟩).mpr ⟨⟨i + 1, hi1⟩, by dsimp only; omega, h⟩
          rw [habF] at this; cases this
      have habi1 : (step1 ⟨i + 1, hi1⟩).2 = false := by
        cases h : (step1 ⟨i + 1, hi1⟩).2
        · rfl
        · exfalso
          obtain ⟨j, hj, hbj⟩ := (habove ⟨i + 1, hi1⟩).mp h
          have : (step1 ⟨i, hi⟩).2 = true := (habove ⟨i, hi⟩).mpr ⟨j, by dsimp only at hj ⊢; omega, hbj⟩
          rw [habF] at this; cases this
      change (binToBjStep (bits ⟨i + 1, hi1⟩, (step1 ⟨i + 1, hi1⟩).2)
        (sweepCarryR f2 false r2 (i + 1))).1 = 0
      rw [hbi1, habi1, hcarF]; rfl
    · simp [st, hi1]
  -- Prove `bjVal W st = natVal W bits` via `sweepFoldR_telescope`!
  have htel := sweepFoldR_telescope f2
    (fun r => if r.1 then (1 : ℤ) else 0)
    (fun r => (r.2.2.1 : ℤ))
    (fun c => if c then (1 : ℤ) else 0)
    (fun r c => by
      rcases r with ⟨b, a, d⟩
      cases b <;> cases a <;> cases c <;> rfl)
    false r2 W (le_refl W)
  rw [hborW] at htel
  simp only [Bool.false_eq_true, ite_false, mul_zero, sub_zero] at htel
  refine ⟨hvalid, rfl, rfl, ?_⟩
  unfold bjVal natVal
  rw [Nat.cast_sum]
  have hL : (∑ i ∈ Finset.range W, (((st.d i).1 : ℤ) - if st.b i then 1 else 0) * (2 : ℤ) ^ i) =
      ∑ i ∈ Finset.range W, (if h : i < W then ((step2 ⟨i, h⟩).2.2.1 : ℤ) else 0) * (2 : ℤ) ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp [st, hlt]
  have hR : (∑ i ∈ Finset.range W, ((if (if h : i < W then bits ⟨i, h⟩ else false) = true then 2 ^ i else 0 : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range W, (if h : i < W then if bits ⟨i, h⟩ = true then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; cases bits ⟨i, hlt⟩ <;> simp
  rw [hL, hR]
  exact htel

/-! #### Exactness of `bjShiftStep` for All 4 Modes (`shiftLeft`, `shiftRight`, `fillMask`, `consumeDelim`) -/

/-- Pure specification of `k` steps of `shiftLeft`, `shiftRight`, or `fillMask`. -/
def shiftApply (mode : ShiftMode) {W : ℕ} (v1 v2 : Fin W → Bool) (k : ℕ) (i : Fin W) :
    Bool × Bool :=
  match mode with
  | .shiftLeft =>
      (if h : i.1 + k < W then v1 ⟨i.1 + k, h⟩ else false, v2 i)
  | .shiftRight =>
      (if h : k ≤ i.1 then v1 ⟨i.1 - k, by omega⟩ else false,
       if h : k ≤ i.1 then v2 ⟨i.1 - k, by omega⟩ else false)
  | .fillMask =>
      (if h : k ≤ i.1 then v1 ⟨i.1 - k, by omega⟩ else true, v2 i)
  | .consumeDelim => (v1 i, v2 i)

/-- Number of delimiters (`v1 j = true`) strictly to the left of position `x`. -/
def delimRank {W : ℕ} (v1 : Fin W → Bool) (x : ℕ) : ℕ :=
  ((Finset.range x).filter fun j => if h : j < W then v1 ⟨j, h⟩ else false).card

lemma delimRank_zero {W : ℕ} (v1 : Fin W → Bool) : delimRank v1 0 = 0 := by
  simp [delimRank]

lemma delimRank_succ {W : ℕ} (v1 : Fin W → Bool) (i : Fin W) :
    delimRank v1 (i.1 + 1) = delimRank v1 i.1 + (if v1 i then 1 else 0) := by
  unfold delimRank
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnot : i.1 ∉ (Finset.range i.1).filter
      (fun j => if h : j < W then v1 ⟨j, h⟩ else false) := by
    simp
  by_cases hv : v1 i = true
  · simp [i.isLt, hv, Finset.card_insert_of_notMem hnot]
  · have hvF : v1 i = false := by cases h : v1 i <;> simp_all
    simp [i.isLt, hvF]

/-- Exact characterization of `(bjIter st0 t).d 0` at every even tick `2 * k`! -/
theorem bjIter_d0_even {W N : ℕ} (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (hval : bjVal W st0 = (N : ℤ)) :
    ∀ k : ℕ, (bjIter st0 (2 * k)).d 0 ≠ 0 ↔ k < N := by
  obtain ⟨hleq, hdN⟩ := bjDoubleTick_exact st0 hV hb0 hb1 hval
  have hzero_fix : ∀ s : BjState, BjValid W s → s.d 0 = 0 →
      (∀ i, s.d i = 0 ∧ s.b i = false) ∧ bjDoubleTick s = s := by
    intro s hs hd0
    have hall : ∀ i, s.d i = 0 ∧ s.b i = false := by
      intro i
      induction i with
      | zero =>
        refine ⟨hd0, ?_⟩
        by_contra h
        have hbt : s.b 0 = true := by cases hb : s.b 0 <;> simp_all
        exact hs.2.2.1 0 hbt hd0
      | succ m ih => exact hs.2.2.2 m ih.1
    have htick : ∀ inj, bjTick inj s = s := by
      intro inj
      cases s with
      | mk d b =>
        dsimp only at hall ⊢
        unfold bjTick
        congr 1 <;> funext i
        · simp [(hall 0).1, (hall i).2]
        · by_cases hi0 : i = 0
          · simp [hi0, (hall 0).2]
          · simp [hi0, (hall 0).1, (hall (i - 1)).2, (hall i).1, (hall i).2]
    exact ⟨hall, by unfold bjDoubleTick; rw [htick true, htick false]⟩
  have hgeN : ∀ m : ℕ, bjDoubleTick^[N + m] st0 = bjDoubleTick^[N] st0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Function.iterate_succ_apply', ih]
      exact (hzero_fix _ (hleq N (le_refl N)).1 hdN).2
  intro k
  rw [bjIter_even]
  by_cases hk : k < N
  · exact ⟨fun _ => hk, fun _ => (hleq k (by omega)).2.2.2.2 hk⟩
  · have hkeq : k = N + (k - N) := by omega
    rw [hkeq, hgeN (k - N), hdN]
    simp [hk]

/-- **Exactness of `bjShiftStep` for ALL 4 modes (`shiftLeft`, `shiftRight`, `fillMask`, `consumeDelim`)!**
Starting from valid `BjState` `st0` with `bjVal W st0 = N` (`1 ≤ W`), at tick `t = 2 * N + 2 * W`:
1. `done0` at cell `0` FIRST becomes `true` at tick `2 * N + 2 * W` (and is `false` for all `t < 2 * N + 2 * W`!),
2. For `shiftLeft`/`shiftRight`/`fillMask`, every cell `i : Fin W` holds `(val, val2) = shiftApply mode v1 v2 N i`,
3. For `consumeDelim`, every cell `i : Fin W` holds `val = decide (v1 i = true ∧ N ≤ delimRank v1 i.1)`! -/
theorem bjShift_exact (mode : ShiftMode) {W N : ℕ} (hW : 1 ≤ W) (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (hval : bjVal W st0 = (N : ℤ)) (v1 v2 : Fin W → Bool) :
    let run := syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2)
    (∀ t < 2 * N + 2 * W, (run t ⟨0, hW⟩).done0 = false) ∧
    (run (2 * N + 2 * W) ⟨0, hW⟩).done0 = true ∧
    (∀ i : Fin W,
      match mode with
      | .consumeDelim =>
          (run (2 * N + 2 * W) i).val = decide (v1 i = true ∧ N ≤ delimRank v1 i.1)
      | _ =>
          ((run (2 * N + 2 * W) i).val, (run (2 * N + 2 * W) i).val2) =
            shiftApply mode v1 v2 N i) := by
  intro run
  have htr := bjShift_tracks_bjIter mode st0 hV hb0 hb1 v1 v2
  have hd0 := bjIter_d0_even st0 hV hb0 hb1 hval
  -- Helper: inject-fire condition at cell `0` at tick `t`
  have hfire0 : ∀ t : ℕ,
      (!(run t ⟨0, hW⟩).parity && decide ((run t ⟨0, hW⟩).d ≠ 0)) =
        decide (t % 2 = 0 ∧ t / 2 < N) := by
    intro t
    obtain ⟨_, hpar, hd, _⟩ := htr t ⟨0, hW⟩
    rw [hpar, hd]
    by_cases hmod : t % 2 = 0
    · have h1 : (t % 2 == 1) = false := by
        have : t % 2 ≠ 1 := by omega
        simp [this]
      have ht2 : t = 2 * (t / 2) := by omega
      rw [h1, Bool.not_false, Bool.true_and]
      conv_lhs => rw [ht2]
      by_cases hlt : t / 2 < N
      · have hnz : (bjIter st0 (2 * (t / 2))).d 0 ≠ 0 := (hd0 (t / 2)).mpr hlt
        simp [hnz, hmod, hlt]
      · have hz : (bjIter st0 (2 * (t / 2))).d 0 = 0 := by
          by_contra hnz; exact hlt ((hd0 (t / 2)).mp hnz)
        simp [hz, hmod, hlt]
    · have h1 : (t % 2 == 1) = true := by
        have : t % 2 = 1 := by omega
        simp [this]
      simp [h1, hmod]
  -- Part A: Exact space-time trajectory of `stopR` and `done0`!
  -- `stopR(t, i)` is `false` for `t < 2*N + 1 + i`, and `true` at `t = 2*N + 1 + i`;
  -- `done0(t, i) = decide (2*N + 2*W - i ≤ t)`!
  have hstop_done : ∀ (t : ℕ) (i : Fin W),
      (t < 2 * N + 1 + i.1 → (run t i).stopR = false) ∧
      (t = 2 * N + 1 + i.1 → (run t i).stopR = true) ∧
      (run t i).done0 = decide (2 * N + 2 * W - i.1 ≤ t) := by
    intro t
    induction t with
    | zero =>
      intro i
      refine ⟨fun _ => rfl, fun h => by omega, ?_⟩
      change false = decide (2 * N + 2 * W - i.1 ≤ 0)
      have : ¬ (2 * N + 2 * W - i.1 ≤ 0) := by omega
      simp [this]
    | succ t ih =>
      intro i
      have hstep : run (t + 1) i = syncStep (bjShiftStep mode) (run t) i := by
        dsimp only [run]; rw [syncRun_succ]
      rw [hstep]; unfold syncStep bjShiftStep; dsimp only
      obtain ⟨hiz, hpar, hd, _⟩ := htr t i
      refine ⟨?_, ?_, ?_⟩
      · -- `t + 1 < 2*N + 1 + i` → `stopR' = false`
        intro hlt
        rw [hiz]
        by_cases hi0 : i.1 = 0
        · simp only [hi0, decide_true, ite_true]
          have ht2N : t < 2 * N := by omega
          by_cases hmod : t % 2 = 0
          · have hnz : (bjIter st0 t).d 0 ≠ 0 := by
              rw [show t = 2 * (t / 2) by omega]
              exact (hd0 (t / 2)).mpr (by omega)
            rw [hd, hi0]; simp [hnz]
          · have h1 : (t % 2 == 1) = true := by
              have : t % 2 = 1 := by omega
              simp [this]
            rw [hpar, h1]; simp
        · have hi_pos : 0 < i.1 := by omega
          simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true]
          exact (ih ⟨i.1 - 1, by have := i.isLt; omega⟩).1 (by dsimp only; omega)
      · -- `t + 1 = 2*N + 1 + i` → `stopR' = true`
        intro heq
        rw [hiz]
        by_cases hi0 : i.1 = 0
        · have ht2N : t = 2 * N := by omega
          have hz : (bjIter st0 t).d 0 = 0 := by
            rw [ht2N]; by_contra hnz; have := (hd0 N).mp hnz; omega
          have h1 : (t % 2 == 1) = false := by
            have : t % 2 = 0 := by omega
            simp [this]
          have hstF : (run t i).stopR = false := (ih i).1 (by omega)
          have hdnF : (run t i).done0 = false := by
            rw [(ih i).2.2]; simp [show ¬ (2 * N + 2 * W - i.1 ≤ t) by omega]
          rw [hpar, hd, h1, hstF, hdnF]
          simp [hi0, hz]
        · have hi_pos : 0 < i.1 := by omega
          simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true]
          exact (ih ⟨i.1 - 1, by have := i.isLt; omega⟩).2.1 (by dsimp only; omega)
      · -- `done0' = decide (2*N + 2*W - i ≤ t + 1)`
        rw [(ih i).2.2]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, dite_true, (ih ⟨i.1 + 1, hiR⟩).2.2]
          by_cases h1 : 2 * N + 2 * W - i.1 ≤ t
          · have h2 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : 2 * N + 2 * W - (i.1 + 1) ≤ t
            · have h3 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
              simp [h1, h2, h3]
            · have h3 : ¬ (2 * N + 2 * W - i.1 ≤ t + 1) := by omega
              simp [h1, h2, h3]
        · simp only [hiR, dite_false]
          have hiW : i.1 = W - 1 := by omega
          by_cases h1 : 2 * N + 2 * W - i.1 ≤ t
          · have h2 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : t = 2 * N + 1 + i.1
            · have h3 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
              rw [(ih i).2.1 h2]; simp [h3]
            · have hlt : t < 2 * N + 1 + i.1 := by omega
              have h3 : ¬ (2 * N + 2 * W - i.1 ≤ t + 1) := by omega
              rw [(ih i).1 hlt]; simp [h1, h3]
  -- Part B: Exact space-time trajectory of `(val, val2, tok)`!
  refine ⟨fun t ht => by rw [(hstop_done t ⟨0, hW⟩).2.2]; simp [show ¬ (2 * N + 2 * W ≤ t) by omega],
          by rw [(hstop_done (2 * N + 2 * W) ⟨0, hW⟩).2.2]; simp, ?_⟩
  cases mode with
  | consumeDelim =>
    -- Exact invariant for `consumeDelim`:
    -- `val(t, i) = decide (v1 i = true ∧ ¬ (delimRank v1 i < N ∧ 2 * delimRank v1 i + i < t))`
    -- `tok(t, i) = if i < t ∧ (t - 1 - i) % 2 = 0 ∧ delimRank v1 (i + 1) ≤ (t - 1 - i) / 2 ∧ (t - 1 - i) / 2 < N then some (false, false) else none`
    have hcd : ∀ (t : ℕ) (i : Fin W),
        (run t i).val = decide (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t)) ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧
              delimRank v1 (i.1 + 1) ≤ (t - 1 - i.1) / 2 ∧ (t - 1 - i.1) / 2 < N then
            some (false, false)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · change v1 i = decide (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < 0))
          cases v1 i <;> simp
        · change none = if i.1 < 0 ∧ _ then _ else none
          simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .consumeDelim) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        -- Incoming token at cell `i` at tick `t`:
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (false, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N then
              some (false, false)
            else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, delimRank_zero, Nat.sub_zero,
              Nat.zero_le, true_and]
            split_ifs <;> simp_all
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub1 : i.1 - 1 + 1 = i.1 := by omega
            have hsub2 : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp [hsub1, hsub2, hiff]
        rw [hinc, (ih i).1]
        have hrsucc := delimRank_succ v1 i
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = some (false, false) := by simp [htok]
          rw [htok_eq]; dsimp only
          set k := (t - i.1) / 2
          by_cases hunc : v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t)
          · -- Absorbed! Must have `k = delimRank v1 i.1`, `delimRank v1 (i.1 + 1) = k + 1`!
            have hk_eq : k = delimRank v1 i.1 := by omega
            simp only [decide_eq_true hunc, ite_true]
            refine ⟨?_, ?_⟩
            · have hcons : delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t + 1 := by omega
              simp [hcons]
            · have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧
                  delimRank v1 (i.1 + 1) ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N) := by
                intro hc; rw [hrsucc, hunc.1] at hc; simp at hc; omega
              simp only [Nat.add_sub_cancel, hno, ite_false]
          · -- Forwarded! Either `v1 i = false` (so `rank(i+1) = rank(i) ≤ k`), or already consumed (`rank(i) < k`, so `rank(i+1) ≤ k`)!
            simp only [decide_eq_false hunc, Bool.false_eq_true, ite_false]
            refine ⟨?_, ?_⟩
            · have hstill : ¬ (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t + 1)) := by
                intro hc; apply hunc; exact ⟨hc.1, fun h => hc.2 ⟨h.1, by omega⟩⟩
              simp only [hstill, decide_false]
            · have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧
                  delimRank v1 (i.1 + 1) ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N := by
                refine ⟨by omega, by omega, ?_, by omega⟩
                rw [hrsucc]
                by_cases hvi : v1 i = true
                · have hlt : delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t := by
                    by_contra hc; exact hunc ⟨hvi, hc⟩
                  simp only [hvi, ite_true]; omega
                · simp [hvi]; omega
              simp only [Nat.add_sub_cancel, hyes, and_self, ite_true]
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = none := by simp [htok]
          rw [htok_eq]; dsimp only
          refine ⟨?_, ?_⟩
          · have hiff : (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t)) ↔
                (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t + 1)) := by
              constructor
              · rintro ⟨hv, hn⟩; refine ⟨hv, fun hc => hn ⟨hc.1, ?_⟩⟩
                by_contra hge
                have hteq : t = 2 * delimRank v1 i.1 + i.1 := by omega
                apply htok; exact ⟨by omega, by omega, by omega, by omega⟩
              · rintro ⟨hv, hn⟩; exact ⟨hv, fun hc => hn ⟨hc.1, by omega⟩⟩
            simp only [hiff]
          · have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧
                delimRank v1 (i.1 + 1) ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N) := by
              intro hc; apply htok
              rw [hrsucc] at hc
              refine ⟨by omega, by omega, ?_, by omega⟩
              split_ifs at hc <;> omega
            simp only [Nat.add_sub_cancel, hno, ite_false]
    intro i
    rw [(hcd (2 * N + 2 * W) i).1]
    have hlt : ∀ r, r < N → 2 * r + i.1 < 2 * N + 2 * W := fun r hr => by omega
    by_cases hv : v1 i = true <;> by_cases hr : N ≤ delimRank v1 i.1
    · simp [hv, hr, show ¬ (delimRank v1 i.1 < N) by omega]
    · have hr' : delimRank v1 i.1 < N := by omega
      simp [hv, hr, hr', hlt _ hr']
    · simp [hv]
    · simp [hv]
  | shiftLeft =>
    -- Exact invariant for `shiftLeft`:
    -- Let `cnt(t, i) = if t ≤ i then 0 else min N ((t - i + 1) / 2)`.
    -- `(val, val2) = shiftApply .shiftLeft v1 v2 (cnt t i) i`,
    -- `tok = if i < t ∧ (t - 1 - i) % 2 = 0 ∧ (t - 1 - i) / 2 < N then some (false, false) else none`!
    let cnt (t idx : ℕ) : ℕ := if t ≤ idx then 0 else min N ((t - idx + 1) / 2)
    have hsl : ∀ (t : ℕ) (i : Fin W),
        ((run t i).val, (run t i).val2) = shiftApply .shiftLeft v1 v2 (cnt t i.1) i ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧ (t - 1 - i.1) / 2 < N then
            some (false, false)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · simp [run, syncRun, bjShiftInit, shiftApply, cnt]
        · change none = if i.1 < 0 ∧ _ then _ else none; simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .shiftLeft) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (false, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then some (false, false) else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, Nat.sub_zero, Nat.zero_le, true_and]
            split_ifs <;> simp_all
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp [hsub, hiff]
        rw [hinc]
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = some (false, false) := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_succ : cnt (t + 1) i.1 = cnt t i.1 + 1 := by
            dsimp only [cnt]; split_ifs <;> omega
          have hcnt_R : cnt t (i.1 + 1) = cnt t i.1 := by
            dsimp only [cnt]; split_ifs <;> omega
          have hval2 : (run t i).val2 = v2 i := by
            have := congrArg Prod.snd (ih i).1; simpa [shiftApply] using this
          refine ⟨?_, ?_⟩
          · rw [hval2, hcnt_succ]
            unfold shiftApply; congr 1
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, dite_true]
              have hvR := congrArg Prod.fst (ih ⟨i.1 + 1, hiR⟩).1
              simp only [shiftApply, hcnt_R] at hvR
              rw [hvR]
              by_cases hlt : i.1 + (cnt t i.1 + 1) < W
              · have hlt' : i.1 + 1 + cnt t i.1 < W := by omega
                simp only [hlt, hlt', dite_true]; congr 1; exact Fin.ext (by dsimp only; omega)
              · have hlt' : ¬ (i.1 + 1 + cnt t i.1 < W) := by omega
                simp [hlt, hlt']
            · have hnot : ¬ (i.1 + (cnt t i.1 + 1) < W) := by omega
              simp [hiR, hnot]
          · have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N := by omega
            simp [hyes]
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = none := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt (t + 1) i.1 = cnt t i.1 := by
            dsimp only [cnt]; split_ifs <;> omega
          have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N) := by omega
          exact ⟨by rw [hcnt_eq]; exact (ih i).1, by simp only [Nat.add_sub_cancel, hno, ite_false]⟩
    intro i
    have hcntN : cnt (2 * N + 2 * W) i.1 = N := by dsimp only [cnt]; split_ifs <;> omega
    have hres := (hsl (2 * N + 2 * W) i).1
    rwa [hcntN] at hres
  | shiftRight =>
    let cnt (t idx : ℕ) : ℕ := if t ≤ idx then 0 else min N ((t - idx + 1) / 2)
    have hsr : ∀ (t : ℕ) (i : Fin W),
        ((run t i).val, (run t i).val2) = shiftApply .shiftRight v1 v2 (cnt t i.1) i ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧ (t - 1 - i.1) / 2 < N then
            some (shiftApply .shiftRight v1 v2 ((t - 1 - i.1) / 2) i)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · simp [run, syncRun, bjShiftInit, shiftApply, cnt]
        · change none = if i.1 < 0 ∧ _ then _ else none; simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .shiftRight) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (false, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i)
            else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, Nat.sub_zero, Nat.zero_le, true_and]
            by_cases h : t % 2 = 0 ∧ t / 2 < N <;> simp [h, shiftApply]
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp only [hsub, hiff]
            split_ifs
            · congr 1
              unfold shiftApply
              have hle_iff : ((t - i.1) / 2 ≤ i.1 - 1) ↔ ((t - i.1) / 2 + 1 ≤ i.1) := by omega
              by_cases hle : (t - i.1) / 2 + 1 ≤ i.1
              · have hle' : (t - i.1) / 2 ≤ i.1 - 1 := hle_iff.mpr hle
                simp only [hle, hle', dite_true]
                have hidx : (⟨i.1 - 1 - (t - i.1) / 2, by omega⟩ : Fin W) =
                    ⟨i.1 - ((t - i.1) / 2 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx]
              · have hle' : ¬ ((t - i.1) / 2 ≤ i.1 - 1) := fun hc => hle (hle_iff.mp hc)
                simp [hle, hle']
            · rfl
        rw [hinc]
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i) else none) =
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i) := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt t i.1 = (t - i.1) / 2 := by dsimp only [cnt]; split_ifs <;> omega
          have hcnt_succ : cnt (t + 1) i.1 = (t - i.1) / 2 + 1 := by dsimp only [cnt]; split_ifs <;> omega
          have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N := by omega
          refine ⟨by rw [hcnt_succ], ?_⟩
          simp only [Nat.add_sub_cancel, hyes, ite_true]
          congr 1; rw [← hcnt_eq]; exact (ih i).1
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i) else none) = none := by
            simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt (t + 1) i.1 = cnt t i.1 := by dsimp only [cnt]; split_ifs <;> omega
          have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N) := by omega
          exact ⟨by rw [hcnt_eq]; exact (ih i).1, by simp only [Nat.add_sub_cancel, hno, ite_false]⟩
    intro i
    have hcntN : cnt (2 * N + 2 * W) i.1 = N := by dsimp only [cnt]; split_ifs <;> omega
    have hres := (hsr (2 * N + 2 * W) i).1
    rwa [hcntN] at hres
  | fillMask =>
    let cnt (t idx : ℕ) : ℕ := if t ≤ idx then 0 else min N ((t - idx + 1) / 2)
    have hfm : ∀ (t : ℕ) (i : Fin W),
        ((run t i).val, (run t i).val2) = shiftApply .fillMask v1 v2 (cnt t i.1) i ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧ (t - 1 - i.1) / 2 < N then
            some ((shiftApply .fillMask v1 v2 ((t - 1 - i.1) / 2) i).1, false)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · simp [run, syncRun, bjShiftInit, shiftApply, cnt]
        · change none = if i.1 < 0 ∧ _ then _ else none; simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .fillMask) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (true, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false)
            else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, Nat.sub_zero, Nat.zero_le, true_and]
            by_cases h : t % 2 = 0 ∧ t / 2 < N <;> simp [h, shiftApply]
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp only [hsub, hiff]
            split_ifs
            · congr 1; congr 1
              unfold shiftApply
              have hle_iff : ((t - i.1) / 2 ≤ i.1 - 1) ↔ ((t - i.1) / 2 + 1 ≤ i.1) := by omega
              by_cases hle : (t - i.1) / 2 + 1 ≤ i.1
              · have hle' : (t - i.1) / 2 ≤ i.1 - 1 := hle_iff.mpr hle
                simp only [hle, hle', dite_true]
                congr 1; exact Fin.ext (by dsimp only; omega)
              · have hle' : ¬ ((t - i.1) / 2 ≤ i.1 - 1) := fun hc => hle (hle_iff.mp hc)
                simp [hle, hle']
            · rfl
        rw [hinc]
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false) else none) =
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false) := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt t i.1 = (t - i.1) / 2 := by dsimp only [cnt]; split_ifs <;> omega
          have hcnt_succ : cnt (t + 1) i.1 = (t - i.1) / 2 + 1 := by dsimp only [cnt]; split_ifs <;> omega
          have hval1 : (run t i).val = (shiftApply .fillMask v1 v2 ((t - i.1) / 2) i).1 := by
            rw [← hcnt_eq]; exact congrArg Prod.fst (ih i).1
          have hval2 : (run t i).val2 = v2 i := by
            have := congrArg Prod.snd (ih i).1; simpa [shiftApply] using this
          have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N := by omega
          refine ⟨?_, ?_⟩
          · rw [hval2, hcnt_succ]; rfl
          · simp only [Nat.add_sub_cancel, hyes, and_self, ite_true, hval1]
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false) else none) = none := by
            simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt (t + 1) i.1 = cnt t i.1 := by dsimp only [cnt]; split_ifs <;> omega
          have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N) := by omega
          exact ⟨by rw [hcnt_eq]; exact (ih i).1, by simp only [Nat.add_sub_cancel, hno, ite_false]⟩
    intro i
    have hcntN : cnt (2 * N + 2 * W) i.1 = N := by dsimp only [cnt]; split_ifs <;> omega
    have hres := (hfm (2 * N + 2 * W) i).1
    rwa [hcntN] at hres

/-! #### Concrete `Pipe8` Instantiations for `HornerMul` and `SRTDiv` -/

/-- Clamp an integer in `{-1, 0, 1}` to `SD`. -/
def SD.ofInt : ℤ → SD
  | 1  => .pos
  | -1 => .neg
  | _  => .zero

/-- Negated product `-q * d` in `SD`, matching `srtDivStep`'s `addend`. -/
def sdMulNeg (q d : SD) : SD :=
  match q with
  | .pos  => d.negate
  | .neg  => d
  | .zero => .zero

@[simp] lemma sdMulNeg_zero (q : SD) : sdMulNeg q .zero = .zero := by
  cases q <;> rfl

/-- Cell payload for `Pipe8`-based Horner multiplication: `(accDigit, xBit, yBit, yActive)`. -/
abbrev MulPVal := SD × Bool × Bool × Bool
/-- Broadcast payload for `Pipe8`-based Horner multiplication: `(curYBit, isActive)`. -/
abbrev MulBVal := Bool × Bool

def mulSelect (v _nb1 _nb2 _nb3 : MulPVal) : MulBVal := (v.2.2.1, v.2.2.2)

/-- Local left-radius-3 Horner-Avizienis update matching `hornerMulRound`! -/
def mulUpdate (g : MulBVal) (v nb1 nb2 nb3 : MulPVal) : MulPVal :=
  if !g.2 then v
  else
    let b0 : SD := if g.1 && v.2.1   then .pos else .zero
    let b1 : SD := if g.1 && nb1.2.1 then .pos else .zero
    let b2 : SD := if g.1 && nb2.2.1 then .pos else .zero
    let s0 : ℤ := nb1.1.toInt + b0.toInt
    let s1 : ℤ := nb2.1.toInt + b1.toInt
    let s2 : ℤ := nb3.1.toInt + b2.toInt
    let acc' : SD := sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1
    (acc', v.2.1, nb1.2.2.1, nb1.2.2.2)

def mulPipeInit {W : ℕ} (n : ℕ) (x y : ℕ → Bool) : Fin W → MulPVal :=
  fun i =>
    (SD.zero,
     if i.1 < n then x i.1 else false,
     if W - n ≤ i.1 then y (i.1 - (W - n)) else false,
     decide (W - n ≤ i.1))

/-- Forward-indexed Horner prefix: `k` rounds processing `y(n-1), ..., y(n-k)`. -/
def hornerPrefix (xSD : ℕ → SD) (y : ℕ → Bool) (n : ℕ) : ℕ → (ℕ → SD)
  | 0     => fun _ => .zero
  | k + 1 => hornerMulRound xSD (y (n - 1 - k)) (hornerPrefix xSD y n k)

private lemma hornerPrefix_eq_hornerMulGo (xSD : ℕ → SD) (y : ℕ → Bool) (n : ℕ) :
    ∀ m ≤ n, hornerMulGo xSD y (n - m) (hornerPrefix xSD y n m) =
      hornerMulGo xSD y n (fun _ => .zero) := by
  intro m hm
  induction m with
  | zero => simp [hornerPrefix]
  | succ m ih =>
    have h1 : n - m = (n - (m + 1)) + 1 := by omega
    have hprev := ih (by omega)
    rw [h1, hornerMulGo] at hprev
    have hidx : n - (m + 1) = n - 1 - m := by omega
    rwa [show hornerPrefix xSD y n (m + 1) = hornerMulRound xSD (y (n - 1 - m)) (hornerPrefix xSD y n m) from rfl,
      ← hidx]

/-- **Exactness of `Pipe8` Horner Multiplication (`pipe8Mul_exact`):**
For `1 ≤ W`, `3 * n + 2 ≤ W`, starting from `mulPipeInit n x y` (obtained via 1 `conveyorR`!),
`pipe8Step` finishes at exact tick `t_done = 8 * n + W` (with `bcast = some (_, false)` at cell `0`),
and every cell `i : Fin W` holds `val.1 = hornerMul n x y i`, hence
`sdVal W = natVal n x * natVal n y`! -/
theorem pipe8Mul_exact {W n : ℕ} (hW : 1 ≤ W) (hnW : 3 * n + 2 ≤ W) (x y : ℕ → Bool) :
    let step := pipe8Step (SD.zero, false, false, false) mulSelect mulUpdate
    let init := pipe8Init (BVal := MulBVal) (SD.zero, false, false, false) (mulPipeInit n x y)
    let isDone (c : Pipe8Cell MulPVal MulBVal) : Bool :=
      match c.bcast with | some (_, false) => true | _ => false
    (∀ t < 8 * n + W, isDone (syncRun step init t ⟨0, hW⟩) = false) ∧
    isDone (syncRun step init (8 * n + W) ⟨0, hW⟩) = true ∧
    sdVal W (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.1 else .zero) =
      ((natVal n x * natVal n y : ℕ) : ℤ) := by
  intro step init isDone
  let xM (i : ℕ) : Bool := if i < n then x i else false
  let xSD (i : ℕ) : SD := if i < n then boolToSD (x i) else .zero
  have hspec : ∀ (k : ℕ) (i : Fin W),
      pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k i =
        (if k ≤ n then
          (hornerPrefix xSD y n k i.1,
           xM i.1,
           if W - n + k ≤ i.1 then y (i.1 - (W - n + k)) else false,
           decide (W - n + k ≤ i.1))
        else
          (hornerPrefix xSD y n n i.1,
           xM i.1,
           false,
           false)) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [pipe8Spec, mulPipeInit, hornerPrefix, xM]
    | succ k ih =>
      intro i
      rw [pipe8Spec, Function.iterate_succ_apply']
      change pipe8Round (SD.zero, false, false, false) mulSelect mulUpdate hW
        (pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k) i = _
      unfold pipe8Round
      dsimp only
      have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
      have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hkn : k < n
      · have hle : k ≤ n := by omega
        have hle' : k + 1 ≤ n := by omega
        have htop_val := ih ⟨W - 1, by omega⟩
        dsimp only at htop_val
        simp only [hle, ite_true, show W - n + k ≤ W - 1 by omega, decide_true] at htop_val
        have hsel : ∀ a b c, mulSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, false, false, false)) a b c = (y (n - 1 - k), true) := by
          intro a b c
          simp only [htop_in, and_self, dite_true, htop_idx, htop_val, mulSelect]
          congr 2; omega
        rw [hsel]
        simp only [hle', ite_true, mulUpdate, Bool.not_true, Bool.false_eq_true, ite_false]
        have hget : ∀ (m : ℕ),
            (if h : 0 ≤ (i.1 : ℤ) - (m : ℤ) ∧ (i.1 : ℤ) - (m : ℤ) < (W : ℤ) then
              pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k
                ⟨((i.1 : ℤ) - (m : ℤ)).toNat, by omega⟩
            else (SD.zero, false, false, false)) =
            if m ≤ i.1 then
              (hornerPrefix xSD y n k (i.1 - m),
               xM (i.1 - m),
               if W - n + k ≤ i.1 - m then y (i.1 - m - (W - n + k)) else false,
               decide (W - n + k ≤ i.1 - m))
            else (SD.zero, false, false, false) := by
          intro m
          by_cases hm : m ≤ i.1
          · have hin : 0 ≤ (i.1 : ℤ) - (m : ℤ) ∧ (i.1 : ℤ) - (m : ℤ) < (W : ℤ) := by omega
            simp only [hin, and_self, hm, dite_true, ite_true, ih, hle]
            have hnat : ((i.1 : ℤ) - (m : ℤ)).toNat = i.1 - m := by omega
            simp [hnat]
          · have hnout : ¬ (0 ≤ (i.1 : ℤ) - (m : ℤ) ∧ (i.1 : ℤ) - (m : ℤ) < (W : ℤ)) := by omega
            simp [hm, hnout]
        have hg0 := hget 0; simp only [Nat.cast_zero, sub_zero, Nat.zero_le, ite_true, Nat.sub_zero] at hg0
        have hg1 := hget 1; simp only [Nat.cast_one] at hg1
        have hg2 := hget 2; simp only [Nat.cast_ofNat] at hg2
        have hg3 := hget 3; simp only [Nat.cast_ofNat] at hg3
        rw [hg0, hg1, hg2, hg3]
        have hbx : ∀ (yb : Bool) (idx : ℕ),
            (if yb = true ∧ xM idx = true then SD.pos else SD.zero) =
            (if yb = true then xSD idx else SD.zero) := by
          intro yb idx; dsimp only [xM, xSD]
          by_cases h : idx < n
          · simp only [h, ite_true]; cases yb <;> simp [boolToSD]; cases x idx <;> rfl
          · simp [h]
        have hacc_eq :
            (let nb1 := if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
                if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)
             let nb2 := if 2 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 2), xM (i.1 - 2),
                if W - n + k ≤ i.1 - 2 then y (i.1 - 2 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 2)) else (SD.zero, false, false, false)
             let nb3 := if 3 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 3), xM (i.1 - 3),
                if W - n + k ≤ i.1 - 3 then y (i.1 - 3 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 3)) else (SD.zero, false, false, false)
             let b0 : SD := if y (n - 1 - k) && xM i.1 then .pos else .zero
             let b1 : SD := if y (n - 1 - k) && nb1.2.1 then .pos else .zero
             let b2 : SD := if y (n - 1 - k) && nb2.2.1 then .pos else .zero
             let s0 : ℤ := nb1.1.toInt + b0.toInt
             let s1 : ℤ := nb2.1.toInt + b1.toInt
             let s2 : ℤ := nb3.1.toInt + b2.toInt
             sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1) =
            hornerPrefix xSD y n (k + 1) i.1 := by
          have hp1 : (if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
              if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)).1 =
            if 1 ≤ i.1 then hornerPrefix xSD y n k (i.1 - 1) else .zero := by split_ifs <;> rfl
          have hp2 : (if 2 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 2), xM (i.1 - 2),
              if W - n + k ≤ i.1 - 2 then y (i.1 - 2 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 2)) else (SD.zero, false, false, false)).1 =
            if 2 ≤ i.1 then hornerPrefix xSD y n k (i.1 - 2) else .zero := by split_ifs <;> rfl
          have hp3 : (if 3 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 3), xM (i.1 - 3),
              if W - n + k ≤ i.1 - 3 then y (i.1 - 3 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 3)) else (SD.zero, false, false, false)).1 =
            if 3 ≤ i.1 then hornerPrefix xSD y n k (i.1 - 3) else .zero := by split_ifs <;> rfl
          have hpx1 : (if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
              if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)).2.1 =
            if 1 ≤ i.1 then xM (i.1 - 1) else false := by split_ifs <;> rfl
          have hpx2 : (if 2 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 2), xM (i.1 - 2),
              if W - n + k ≤ i.1 - 2 then y (i.1 - 2 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 2)) else (SD.zero, false, false, false)).2.1 =
            if 2 ≤ i.1 then xM (i.1 - 2) else false := by split_ifs <;> rfl
          dsimp only
          rw [hp1, hp2, hp3, hpx1, hpx2]
          conv_rhs => rw [hornerPrefix]; unfold hornerMulRound avizAdd sdShiftL
          dsimp only
          have hi_cases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ 3 ≤ i.1 := by omega
          rcases hi_cases with h0 | h1 | h2 | h3
          · simp [h0, hbx, avizTW, SD.toInt]
          · simp [h1, hbx, avizTW, SD.toInt]
          · simp [h2, hbx, SD.toInt]
          · have h1 : 1 ≤ i.1 := by omega
            have h2 : 2 ≤ i.1 := by omega
            have hi0 : i.1 ≠ 0 := by omega
            have hi1 : i.1 - 1 ≠ 0 := by omega
            have hi2 : i.1 - 2 ≠ 0 := by omega
            have hs1 : i.1 - 1 - 1 = i.1 - 2 := by omega
            have hs2 : i.1 - 2 - 1 = i.1 - 3 := by omega
            simp [h1, h2, h3, hi0, hi1, hi2, hs1, hs2, hbx]
        have hy_eq :
            (if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
                if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)).2.2 =
            (if W - n + (k + 1) ≤ i.1 then y (i.1 - (W - n + (k + 1))) else false,
             decide (W - n + (k + 1) ≤ i.1)) := by
          by_cases hge : W - n + (k + 1) ≤ i.1
          · have h1 : 1 ≤ i.1 := by omega
            have hge' : W - n + k ≤ i.1 - 1 := by omega
            simp only [h1, hge, hge', ite_true, decide_true]
            congr 1; congr 1; omega
          · by_cases h1 : 1 ≤ i.1
            · have hge' : ¬ (W - n + k ≤ i.1 - 1) := by omega
              simp [h1, hge, hge']
            · simp [h1, hge]
        refine Prod.ext hacc_eq (Prod.ext rfl hy_eq)
      · -- `n ≤ k`: `yAct` at `W - 1` is `false` → `mulUpdate` is identity!
        have hnotlt : ¬ (k + 1 ≤ n) := by omega
        have htop_act : (pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW
            (mulPipeInit n x y) k ⟨W - 1, by omega⟩).2.2.2 = false := by
          rw [ih ⟨W - 1, by omega⟩]
          by_cases hkeq : k = n
          · rw [hkeq]; simp [show ¬ (W - n + n ≤ W - 1) by omega]
          · simp [show ¬ (k ≤ n) by omega]
        have hsel_f : ∀ a b c, (mulSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, false, false, false)) a b c).2 = false := by
          intro a b c
          simp only [htop_in, and_self, dite_true, htop_idx, mulSelect, htop_act]
        simp only [mulUpdate, hsel_f, Bool.not_false, ite_true, hnotlt, ite_false]
        have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
        simp only [hi_in, and_self, dite_true, Int.toNat_natCast, Fin.eta]
        rw [ih i]
        by_cases hkeq : k = n
        · rw [hkeq]
          have hno : ¬ (W - n + n ≤ i.1) := by omega
          simp [hno]
        · simp [show ¬ (k ≤ n) by omega]
  -- Now apply `pipe8_exact`!
  have hex := pipe8_exact (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y)
  refine ⟨?_, ?_, ?_⟩
  · -- For `t < 8 * n + W`, `isDone` at cell `0` is `false`!
    intro t ht
    rw [hex t]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    by_cases hle : t ≤ W - 1
    · simp [hle, pipe8Init]
    · simp only [hle, ite_false]
      by_cases hph1 : (t - (W - 1)) % 8 = 1
      · simp only [hph1, ite_true]
        set kk := (t - (W - 1) - 1) / 8
        have hkk : kk < n := by omega
        have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
        have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [htop_in, and_self, dite_true, htop_idx, hspec kk, show kk ≤ n by omega, ite_true,
          mulSelect, show W - n + kk ≤ W - 1 by omega, decide_true]
      · simp [hph1]
  · -- At `t = 8 * n + W`, `isDone` at cell `0` is `true`!
    rw [hex (8 * n + W)]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    have hgt : ¬ (8 * n + W ≤ W - 1) := by omega
    have hdt : 8 * n + W - (W - 1) = 8 * n + 1 := by omega
    have hk_eq : (8 * n + 1 - 1) / 8 = n := by omega
    have hph1 : (8 * n + 1) % 8 = 1 := by omega
    have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
    have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [hgt, ite_false, hdt, hk_eq, hph1, ite_true, htop_in, and_self, dite_true, htop_idx,
      hspec n, le_refl, mulSelect, show ¬ (W - n + n ≤ W - 1) by omega, decide_false]
  · -- At `t = 8 * n + W`, EVERY cell `i : Fin W` holds `hornerPrefix xSD y n n i = hornerMul n x y i`!
    have hpref_eq : hornerPrefix xSD y n n = hornerMul n x y := by
      have h := hornerPrefix_eq_hornerMulGo xSD y n n (le_refl n)
      simpa [hornerMul, hornerMulGo, xSD] using h
    have hcell : ∀ i : Fin W,
        (syncRun step init (8 * n + W) i).val.1 = hornerMul n x y i.1 := by
      intro i
      rw [hex (8 * n + W)]
      unfold pipe8Exact
      have hgt : ¬ (8 * n + W ≤ W - 1 - i.1) := by omega
      have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
      simp only [hgt, ite_false, hi_in, and_self, dite_true, Int.toNat_natCast, Fin.eta, hspec]
      have hnotle : ¬ ((8 * n + W - (W - 1 - i.1) - 1) / 8 + 1 ≤ n) := by omega
      simp [hnotle, hpref_eq]
    have hsd : sdVal W (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.1 else .zero) =
        sdVal W (hornerMul n x y) := by
      unfold sdVal
      apply Finset.sum_congr rfl; intro i hi
      have hlt : i < W := Finset.mem_range.mp hi
      simp only [hlt, dite_true, hcell ⟨i, hlt⟩]
    rw [hsd, hornerMul_correct hnW x y]
    push_cast; rfl

/-- Cell payload for `Pipe8`-based radix-2 SRT division:
`(R_digit, D_digit, Q_digit, cntActive, isTopCell, isZeroCell)`. -/
abbrev DivPVal := SD × SD × SD × Bool × Bool × Bool
/-- Broadcast payload for `Pipe8`-based SRT division: `(q_digit, isActive)`. -/
abbrev DivBVal := SD × Bool

def divSelect (v nb1 nb2 _nb3 : DivPVal) : DivBVal :=
  (srtSelect v.1 nb1.1 nb2.1, v.2.2.2.1)

/-- Local left-radius-3 SRT-Avizienis update matching `srtDivStep` (including top-cell `srtFoldTop`!) -/
def divUpdate (g : DivBVal) (v nb1 nb2 nb3 : DivPVal) : DivPVal :=
  if !g.2 then v
  else
    let q : SD := g.1
    let b0 := sdMulNeg q v.2.1
    let b1 := sdMulNeg q nb1.2.1
    let b2 := sdMulNeg q nb2.2.1
    let s0 : ℤ := nb1.1.toInt + b0.toInt
    let s1 : ℤ := nb2.1.toInt + b1.toInt
    let s2 : ℤ := nb3.1.toInt + b2.toInt
    let rRaw0 : SD := sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1
    let r' : SD :=
      if v.2.2.2.2.1 then
        let rRaw1 : SD := sdAddClamped (avizTW v.1.toInt s0).2 (avizTW s0 s1).1
        let rRaw2 : SD := (avizTW v.1.toInt s0).1
        SD.ofInt (4 * rRaw2.toInt + 2 * rRaw1.toInt + rRaw0.toInt)
      else rRaw0
    let q' : SD := if v.2.2.2.2.2 then q else nb1.2.2.1
    (r', v.2.1, q', nb1.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2)

def divPipeInit {W : ℕ} (n : ℕ) (R₀ Ysh : ℕ → SD) : Fin W → DivPVal :=
  let off := W - 1 - 2 * n
  fun i =>
    (if off ≤ i.1 then R₀ (i.1 - off) else .zero,
     if off ≤ i.1 then Ysh (i.1 - off) else .zero,
     SD.zero,
     decide (W - n ≤ i.1),
     decide (i.1 = W - 1),
     decide (i.1 = 0))

private lemma srtDivLoop_succ_step (n : ℕ) (Ysh : ℕ → SD) :
    ∀ (r : ℕ) (Q : ℤ) (R : ℕ → SD),
      srtDivLoop n Ysh (r + 1) Q R =
        let (q, R') := srtDivStep n Ysh (srtDivLoop n Ysh r Q R).2
        (2 * (srtDivLoop n Ysh r Q R).1 + q.toInt, R') := by
  intro r
  induction r with
  | zero => intro Q R; rfl
  | succ r ihr =>
    intro Q R
    unfold srtDivLoop
    exact ihr _ _

/-- **Exactness of `Pipe8` Radix-2 SRT Division (`pipe8Div_exact`):**
For `1 ≤ n`, `2 * n + 4 ≤ W`, normalized `Ysh` (`2^(2n-1) ≤ Ysh < 2^(2n)`), and `|R₀| < Ysh`,
`pipe8Step` finishes at exact tick `t_done = 8 * n + W` (with `bcast = some (_, false)` at cell `0`),
and produces the exact `(Q_raw, R_raw) = srtDivLoop n Ysh n 0 R₀` (with `Q_raw` in `[0, n)` and
`R_raw` right-aligned at `[W - 1 - 2*n, W)`)! -/
theorem pipe8Div_exact {W n : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (Ysh R₀ : ℕ → SD)
    (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh)
    (hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n))
    (hR₀_supp : ∀ i, 2 * n + 1 ≤ i → R₀ i = .zero)
    (hR₀_bound : |sdVal W R₀| < sdVal W Ysh) :
    let hW1 : 1 ≤ W := by omega
    let step := pipe8Step (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate
    let init := pipe8Init (BVal := DivBVal) (SD.zero, SD.zero, SD.zero, false, false, false)
      (divPipeInit n R₀ Ysh)
    let isDone (c : Pipe8Cell DivPVal DivBVal) : Bool :=
      match c.bcast with | some (_, false) => true | _ => false
    let res := srtDivLoop n Ysh n 0 R₀
    let off := W - 1 - 2 * n
    (∀ t < 8 * n + W, isDone (syncRun step init t ⟨0, hW1⟩) = false) ∧
    isDone (syncRun step init (8 * n + W) ⟨0, hW1⟩) = true ∧
    sdVal n (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.2.2.1 else .zero) =
      res.1 ∧
    (∀ (j : ℕ) (hj : j ≤ 2 * n), (syncRun step init (8 * n + W) ⟨off + j, by omega⟩).val.1 = res.2 j) ∧
    (∀ i : Fin W, i.1 < off → (syncRun step init (8 * n + W) i).val.1 = .zero) := by
  intro hW1 step init isDone res off
  let loopAt (k : ℕ) : ℤ × (ℕ → SD) := srtDivLoop n Ysh k 0 R₀
  have hloop_succ : ∀ k : ℕ,
      loopAt (k + 1) =
        let (q, R') := srtDivStep n Ysh (loopAt k).2
        (2 * (loopAt k).1 + q.toInt, R') := fun k => srtDivLoop_succ_step n Ysh k 0 R₀
  have hloop_inv : ∀ k ≤ n,
      (∀ i, 2 * n + 1 ≤ i → (loopAt k).2 i = .zero) ∧
      |sdVal W (loopAt k).2| < sdVal W Ysh := by
    intro k hk
    induction k with
    | zero => exact ⟨hR₀_supp, hR₀_bound⟩
    | succ k ih =>
      obtain ⟨hsupp, hB⟩ := ih (by omega)
      have hst := srtDivStep_spec hn hW Ysh (loopAt k).2 hY_supp hY_lo hY_hi hsupp hB
      rw [hloop_succ k]
      rcases h1 : srtDivStep n Ysh (loopAt k).2 with ⟨q, R'⟩
      rw [h1] at hst
      exact ⟨hst.2.2, hst.2.1⟩
  let qArr : ℕ → ℕ → SD := Nat.rec (fun _ => .zero) fun k prev =>
    let q := (srtDivStep n Ysh (loopAt k).2).1
    fun j => if j = 0 then q else prev (j - 1)
  have hqArr_val : ∀ k : ℕ, sdVal k (qArr k) = (loopAt k).1 ∧ ∀ j, k ≤ j → qArr k j = .zero := by
    intro k
    induction k with
    | zero => simp [qArr, sdVal, loopAt, srtDivLoop]
    | succ k ih =>
      have hsucc := hloop_succ k
      rcases h1 : srtDivStep n Ysh (loopAt k).2 with ⟨q, R'⟩
      rw [h1] at hsucc
      refine ⟨?_, ?_⟩
      · rw [hsucc]; dsimp only
        unfold sdVal
        rw [Finset.sum_range_succ']
        simp only [qArr, h1, ite_true, pow_zero, mul_one]
        have hshift : (∑ j ∈ Finset.range k, (if j + 1 = 0 then q else qArr k (j + 1 - 1)).toInt * (2 : ℤ) ^ (j + 1)) =
            2 * sdVal k (qArr k) := by
          unfold sdVal; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; ring
        rw [hshift, ih.1]
      · intro j hj
        have hj0 : j ≠ 0 := by omega
        simp only [qArr, hj0, ite_false]
        exact ih.2 (j - 1) (by omega)
  have hspec : ∀ (k : ℕ) (i : Fin W),
      pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
        (divPipeInit n R₀ Ysh) k i =
      let rk := min k n
      (if off ≤ i.1 then (loopAt rk).2 (i.1 - off) else .zero,
       if off ≤ i.1 then Ysh (i.1 - off) else .zero,
       qArr rk i.1,
       decide (W - n + rk ≤ i.1 ∧ k ≤ n),
       decide (i.1 = W - 1),
       decide (i.1 = 0)) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [pipe8Spec, divPipeInit, loopAt, srtDivLoop, qArr, off]
    | succ k ih =>
      intro i
      rw [pipe8Spec, Function.iterate_succ_apply']
      change pipe8Round (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
        (pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
          (divPipeInit n R₀ Ysh) k) i = _
      unfold pipe8Round; dsimp only
      have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
      have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hkn : k < n
      · have hmink : min k n = k := by omega
        have hmink1 : min (k + 1) n = k + 1 := by omega
        -- Check `divSelect` at top cell `W - 1`: `v.1 = R[2n]`, `nb1.1 = R[2n-1]`, `nb2.1 = R[2n-2]`!
        have hget : ∀ (m : ℕ) (idx : Fin W),
            (if h : 0 ≤ (idx.1 : ℤ) - (m : ℤ) ∧ (idx.1 : ℤ) - (m : ℤ) < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((idx.1 : ℤ) - (m : ℤ)).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false)) =
            if m ≤ idx.1 then
              (if off ≤ idx.1 - m then (loopAt k).2 (idx.1 - m - off) else .zero,
               if off ≤ idx.1 - m then Ysh (idx.1 - m - off) else .zero,
               qArr k (idx.1 - m),
               decide (W - n + k ≤ idx.1 - m),
               decide (idx.1 - m = W - 1),
               decide (idx.1 - m = 0))
            else (SD.zero, SD.zero, SD.zero, false, false, false) := by
          intro m idx
          by_cases hm : m ≤ idx.1
          · have hin : 0 ≤ (idx.1 : ℤ) - (m : ℤ) ∧ (idx.1 : ℤ) - (m : ℤ) < (W : ℤ) := by omega
            simp only [hin, hm, dite_true, ite_true, ih, hmink, show k ≤ n by omega, and_true]
            have hnat : ((idx.1 : ℤ) - (m : ℤ)).toNat = idx.1 - m := by omega
            simp [hnat]
          · have hnout : ¬ (0 ≤ (idx.1 : ℤ) - (m : ℤ) ∧ (idx.1 : ℤ) - (m : ℤ) < (W : ℤ)) := by omega
            simp [hm, hnout]
        have hsel : ∀ d3, divSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false))
            (if h : 0 ≤ (W : ℤ) - 2 ∧ (W : ℤ) - 2 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 2).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false))
            (if h : 0 ≤ (W : ℤ) - 3 ∧ (W : ℤ) - 3 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 3).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false))
            d3 = ((srtDivStep n Ysh (loopAt k).2).1, true) := by
          intro d3
          have ht0 := hget 0 ⟨W - 1, by omega⟩
          have ht1 := hget 1 ⟨W - 1, by omega⟩
          have ht2 := hget 2 ⟨W - 1, by omega⟩
          have hW1' : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
          have hW2' : ((W - 1 : ℕ) : ℤ) - 1 = (W : ℤ) - 2 := by omega
          have hW3' : ((W - 1 : ℕ) : ℤ) - 2 = (W : ℤ) - 3 := by omega
          simp only [Nat.cast_zero, sub_zero, Nat.zero_le, ite_true, Nat.sub_zero, hW1',
            show off ≤ W - 1 by omega, show W - 1 - off = 2 * n by omega,
            show W - n + k ≤ W - 1 by omega, decide_true] at ht0
          simp only [Nat.cast_one, hW2', show 1 ≤ W - 1 by omega, ite_true,
            show off ≤ W - 1 - 1 by omega, show W - 1 - 1 - off = 2 * n - 1 by omega] at ht1
          simp only [Nat.cast_ofNat, hW3', show 2 ≤ W - 1 by omega, ite_true,
            show off ≤ W - 1 - 2 by omega, show W - 1 - 2 - off = 2 * n - 2 by omega] at ht2
          rw [ht0, ht1, ht2]
          simp [divSelect, srtDivStep]
        rw [hsel]
        simp only [divUpdate, Bool.not_true, Bool.false_eq_true, ite_false, hmink1,
          show k + 1 ≤ n by omega, and_true]
        have hg0 := hget 0 i; simp only [Nat.cast_zero, sub_zero, Nat.zero_le, ite_true, Nat.sub_zero] at hg0
        have hg1 := hget 1 i; simp only [Nat.cast_one] at hg1
        have hg2 := hget 2 i; simp only [Nat.cast_ofNat] at hg2
        have hg3 := hget 3 i; simp only [Nat.cast_ofNat] at hg3
        rw [hg0, hg1, hg2, hg3]
        -- Check `q'` matches `qArr (k + 1) i.1` and `cnt'` matches `decide (W - n + (k + 1) ≤ i.1)`!
        have hq_eq : (if decide (i.1 = 0) = true then (srtDivStep n Ysh (loopAt k).2).1
            else (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.2.1) = qArr (k + 1) i.1 := by
          by_cases hi0 : i.1 = 0
          · simp [hi0, qArr]
          · have h1 : 1 ≤ i.1 := by omega
            simp [hi0, h1, qArr]
        have hcnt_eq : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
              if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
              decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
            else (SD.zero, SD.zero, SD.zero, false, false, false)).2.2.2.1 =
            decide (W - n + (k + 1) ≤ i.1) := by
          by_cases h1 : 1 ≤ i.1
          · simp only [h1, ite_true]
            have hiff : (W - n + k ≤ i.1 - 1) ↔ (W - n + (k + 1) ≤ i.1) := by omega
            simp [hiff]
          · have hno : ¬ (W - n + (k + 1) ≤ i.1) := by omega
            simp [h1, hno]
        -- Check `r'` matches `(if off ≤ i.1 then (loopAt (k + 1)).2 (i.1 - off) else .zero)`!
        have hr_eq :
            (let q := (srtDivStep n Ysh (loopAt k).2).1
             let nb1 := if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                 if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                 decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
               else (SD.zero, SD.zero, SD.zero, false, false, false)
             let nb2 := if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                 if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                 decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
               else (SD.zero, SD.zero, SD.zero, false, false, false)
             let nb3 := if 3 ≤ i.1 then (if off ≤ i.1 - 3 then (loopAt k).2 (i.1 - 3 - off) else .zero,
                 if off ≤ i.1 - 3 then Ysh (i.1 - 3 - off) else .zero, qArr k (i.1 - 3),
                 decide (W - n + k ≤ i.1 - 3), decide (i.1 - 3 = W - 1), decide (i.1 - 3 = 0))
               else (SD.zero, SD.zero, SD.zero, false, false, false)
             let b0 := sdMulNeg q (if off ≤ i.1 then Ysh (i.1 - off) else .zero)
             let b1 := sdMulNeg q nb1.2.1
             let b2 := sdMulNeg q nb2.2.1
             let s0 : ℤ := nb1.1.toInt + b0.toInt
             let s1 : ℤ := nb2.1.toInt + b1.toInt
             let s2 : ℤ := nb3.1.toInt + b2.toInt
             let rRaw0 : SD := sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1
             if decide (i.1 = W - 1) = true then
               let rRaw1 : SD := sdAddClamped (avizTW (if off ≤ i.1 then (loopAt k).2 (i.1 - off) else .zero).toInt s0).2 (avizTW s0 s1).1
               let rRaw2 : SD := (avizTW (if off ≤ i.1 then (loopAt k).2 (i.1 - off) else .zero).toInt s0).1
               SD.ofInt (4 * rRaw2.toInt + 2 * rRaw1.toInt + rRaw0.toInt)
             else rRaw0) =
            (if off ≤ i.1 then (loopAt (k + 1)).2 (i.1 - off) else .zero) := by
          rw [hloop_succ k]; dsimp only
          have hsuppR : ∀ j, 2 * n + 1 ≤ j → (loopAt k).2 j = .zero := (hloop_inv k (by omega)).1
          by_cases hoff : off ≤ i.1
          · simp only [hoff, ite_true]
            set j := i.1 - off
            have hj_le : j ≤ 2 * n := by omega
            have hnbR : ∀ m : ℕ,
                (if m ≤ i.1 then if off ≤ i.1 - m then (loopAt k).2 (i.1 - m - off) else .zero else .zero) =
                (if m ≤ j then (loopAt k).2 (j - m) else .zero) := by
              intro m
              by_cases hmj : m ≤ j
              · have h1 : m ≤ i.1 := by dsimp only [j] at hmj; omega
                have h2 : off ≤ i.1 - m := by dsimp only [j] at hmj; omega
                simp only [h1, h2, hmj, ite_true]
                rw [Nat.sub_right_comm]
              · by_cases h1 : m ≤ i.1
                · have h2 : ¬ (off ≤ i.1 - m) := by dsimp only [j] at hmj; omega
                  simp [h1, h2, hmj]
                · simp [h1, hmj]
            have hnbY : ∀ m : ℕ,
                (if m ≤ i.1 then if off ≤ i.1 - m then Ysh (i.1 - m - off) else .zero else .zero) =
                (if m ≤ j then Ysh (j - m) else .zero) := by
              intro m
              by_cases hmj : m ≤ j
              · have h1 : m ≤ i.1 := by dsimp only [j] at hmj; omega
                have h2 : off ≤ i.1 - m := by dsimp only [j] at hmj; omega
                simp only [h1, h2, hmj, ite_true]
                rw [Nat.sub_right_comm]
              · by_cases h1 : m ≤ i.1
                · have h2 : ¬ (off ≤ i.1 - m) := by dsimp only [j] at hmj; omega
                  simp [h1, h2, hmj]
                · simp [h1, hmj]
            have h1R := hnbR 1; have h2R := hnbR 2; have h3R := hnbR 3
            have h1Y := hnbY 1; have h2Y := hnbY 2
            have hraw : ∀ u : ℕ,
                avizAdd (sdShiftL (loopAt k).2)
                  (fun t => sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh t)) u =
                let q := (srtDivStep n Ysh (loopAt k).2).1
                let a0 := if 1 ≤ u then (loopAt k).2 (u - 1) else .zero
                let a1 := if 2 ≤ u then (loopAt k).2 (u - 2) else .zero
                let a2 := if 3 ≤ u then (loopAt k).2 (u - 3) else .zero
                let b0 := sdMulNeg q (Ysh u)
                let b1 := if 1 ≤ u then sdMulNeg q (Ysh (u - 1)) else .zero
                let b2 := if 2 ≤ u then sdMulNeg q (Ysh (u - 2)) else .zero
                let s0 : ℤ := a0.toInt + b0.toInt
                let s1 : ℤ := a1.toInt + b1.toInt
                let s2 : ℤ := a2.toInt + b2.toInt
                sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1 := by
              intro u
              unfold avizAdd sdShiftL
              have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u := by omega
              rcases hu with rfl | rfl | rfl | h3
              · simp [avizTW, SD.toInt]
              · simp [avizTW, SD.toInt]
              · simp [SD.toInt]
              · have h1 : 1 ≤ u := by omega
                have h2 : 2 ≤ u := by omega
                have hu0 : u ≠ 0 := by omega
                have hu1 : u - 1 ≠ 0 := by omega
                have hu2 : u - 2 ≠ 0 := by omega
                have hs1 : u - 1 - 1 = u - 2 := by omega
                have hs2 : u - 2 - 1 = u - 3 := by omega
                simp [h1, h2, h3, hu0, hu1, hu2, hs1, hs2]
            have hproj1 : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 =
              if 1 ≤ j then (loopAt k).2 (j - 1) else .zero := by
              rw [← h1R]; split_ifs <;> rfl
            have hproj2 : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 =
              if 2 ≤ j then (loopAt k).2 (j - 2) else .zero := by
              rw [← h2R]; split_ifs <;> rfl
            have hproj3 : (if 3 ≤ i.1 then (if off ≤ i.1 - 3 then (loopAt k).2 (i.1 - 3 - off) else .zero,
                if off ≤ i.1 - 3 then Ysh (i.1 - 3 - off) else .zero, qArr k (i.1 - 3),
                decide (W - n + k ≤ i.1 - 3), decide (i.1 - 3 = W - 1), decide (i.1 - 3 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 =
              if 3 ≤ j then (loopAt k).2 (j - 3) else .zero := by
              rw [← h3R]; split_ifs <;> rfl
            have hproj1Y : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 =
              if 1 ≤ j then Ysh (j - 1) else .zero := by
              rw [← h1Y]; split_ifs <;> rfl
            have hproj2Y : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 =
              if 2 ≤ j then Ysh (j - 2) else .zero := by
              rw [← h2Y]; split_ifs <;> rfl
            rw [hproj1, hproj2, hproj3, hproj1Y, hproj2Y]
            have hneg_if1 : sdMulNeg (srtDivStep n Ysh (loopAt k).2).1
                (if 1 ≤ j then Ysh (j - 1) else .zero) =
                if 1 ≤ j then sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh (j - 1)) else .zero := by
              split_ifs <;> simp
            have hneg_if2 : sdMulNeg (srtDivStep n Ysh (loopAt k).2).1
                (if 2 ≤ j then Ysh (j - 2) else .zero) =
                if 2 ≤ j then sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh (j - 2)) else .zero := by
              split_ifs <;> simp
            rw [hneg_if1, hneg_if2]
            have hadd_eq : (fun t => match srtSelect ((loopAt k).2 (2 * n)) ((loopAt k).2 (2 * n - 1)) ((loopAt k).2 (2 * n - 2)) with
                | .pos => (Ysh t).negate | .neg => Ysh t | .zero => .zero) =
                (fun t => sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh t)) := rfl
            by_cases htop : i.1 = W - 1
            · -- Top cell `j = 2 * n`!
              have hj2n : j = 2 * n := by omega
              simp only [htop, decide_true, ite_true]
              conv_rhs => unfold srtDivStep srtFoldTop
              dsimp only
              simp only [hj2n, ite_true]
              rw [hadd_eq, hraw (2 * n), hraw (2 * n + 1), hraw (2 * n + 2)]
              have h1_2n : 1 ≤ 2 * n := by omega
              have h2_2n : 2 ≤ 2 * n := by omega
              have h1_2n1 : 1 ≤ 2 * n + 1 := by omega
              have h2_2n1 : 2 ≤ 2 * n + 1 := by omega
              have h3_2n1 : 3 ≤ 2 * n + 1 := by omega
              have h1_2n2 : 1 ≤ 2 * n + 2 := by omega
              have h2_2n2 : 2 ≤ 2 * n + 2 := by omega
              have h3_2n2 : 3 ≤ 2 * n + 2 := by omega
              have hY2n : Ysh (2 * n) = .zero := hY_supp (2 * n) (le_refl _)
              have hY2n1 : Ysh (2 * n + 1) = .zero := hY_supp (2 * n + 1) (by omega)
              have hY2n2 : Ysh (2 * n + 2) = .zero := hY_supp (2 * n + 2) (by omega)
              have hR2n1 : (loopAt k).2 (2 * n + 1) = .zero := hsuppR (2 * n + 1) (le_refl _)
              have htw0 : ∀ x : ℤ, (avizTW 0 x).2 = .zero := fun x => by unfold avizTW; simp
              have hcl0 : ∀ d : SD, sdAddClamped .zero d = d := fun d => by cases d <;> rfl
              simp only [h1_2n, h2_2n, h1_2n1, h2_2n1, h3_2n1, h1_2n2, h2_2n2, h3_2n2, ite_true,
                show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega,
                show 2 * n + 1 - 3 = 2 * n - 2 by omega,
                show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 2 - 2 = 2 * n by omega,
                show 2 * n + 2 - 3 = 2 * n - 1 by omega,
                hY2n, hY2n1, hY2n2, hR2n1, sdMulNeg_zero, SD.toInt, add_zero, htw0, hcl0]
              rfl
            · -- Non-top cell `j < 2 * n`!
              have hjne : j ≠ 2 * n := by omega
              have hjne12 : ¬ (j = 2 * n + 1 ∨ j = 2 * n + 2) := by omega
              simp only [htop, decide_false, Bool.false_eq_true, ite_false]
              conv_rhs => unfold srtDivStep srtFoldTop
              dsimp only
              simp only [hjne, hjne12, ite_false]
              rw [hadd_eq, hraw j]
          · -- Below `off`: all neighbors in `[0, i]` are below `off`, so all `R, Y = .zero` → `r' = .zero`!
            have hnotTop : i.1 ≠ W - 1 := by omega
            have h1 : ¬ (off ≤ i.1 - 1) := by omega
            have h2 : ¬ (off ≤ i.1 - 2) := by omega
            have h3 : ¬ (off ≤ i.1 - 3) := by omega
            simp only [hoff, hnotTop, decide_false, Bool.false_eq_true, ite_false]
            have hzero1 : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 = .zero := by
              split_ifs <;> simp [h1]
            have hzero2 : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 = .zero := by
              split_ifs <;> simp [h2]
            have hzero3 : (if 3 ≤ i.1 then (if off ≤ i.1 - 3 then (loopAt k).2 (i.1 - 3 - off) else .zero,
                if off ≤ i.1 - 3 then Ysh (i.1 - 3 - off) else .zero, qArr k (i.1 - 3),
                decide (W - n + k ≤ i.1 - 3), decide (i.1 - 3 = W - 1), decide (i.1 - 3 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 = .zero := by
              split_ifs <;> simp [h3]
            have hzero1Y : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 = .zero := by
              split_ifs <;> simp [h1]
            have hzero2Y : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 = .zero := by
              split_ifs <;> simp [h2]
            rw [hzero1, hzero2, hzero3, hzero1Y, hzero2Y]
            simp [avizTW, SD.toInt, sdAddClamped]
        exact Prod.ext hr_eq (Prod.ext rfl (Prod.ext hq_eq (Prod.ext hcnt_eq (Prod.ext rfl rfl))))
      · -- `n ≤ k`: `cntActive` at `W - 1` is `false` → `divUpdate` freezes!
        have hmink : min k n = n := by omega
        have hmink1 : min (k + 1) n = n := by omega
        have htop_act : (pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect
            divUpdate hW1 (divPipeInit n R₀ Ysh) k ⟨W - 1, by omega⟩).2.2.2.1 = false := by
          rw [ih ⟨W - 1, by omega⟩]
          simp [hmink, show ¬ (W - n + n ≤ W - 1 ∧ k ≤ n) by omega]
        have hsel_f : ∀ a b c, (divSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false)) a b c).2 = false := by
          intro a b c
          simp only [htop_in, and_self, dite_true, htop_idx, divSelect, htop_act]
        simp only [divUpdate, hsel_f, Bool.not_false, ite_true, hmink1]
        have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
        simp only [hi_in, and_self, dite_true, Int.toNat_natCast, Fin.eta, ih i, hmink]
        have hno1 : ¬ (W - n + n ≤ i.1 ∧ k ≤ n) := by omega
        have hno2 : ¬ (W - n + n ≤ i.1 ∧ k + 1 ≤ n) := by omega
        simp [hno1, hno2]; omega
  -- Apply `pipe8_exact`!
  have hex := pipe8_exact (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
    (divPipeInit n R₀ Ysh)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hex t]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    by_cases hle : t ≤ W - 1
    · simp [hle, pipe8Init]
    · simp only [hle, ite_false]
      by_cases hph1 : (t - (W - 1)) % 8 = 1
      · simp only [hph1, ite_true]
        set kk := (t - (W - 1) - 1) / 8
        have hkk : kk < n := by omega
        have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
        have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [htop_in, and_self, dite_true, htop_idx, hspec kk, show min kk n = kk by omega,
          divSelect, show W - n + kk ≤ W - 1 ∧ kk ≤ n by omega, decide_true]
      · simp [hph1]
  · rw [hex (8 * n + W)]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    have hgt : ¬ (8 * n + W ≤ W - 1) := by omega
    have hdt : 8 * n + W - (W - 1) = 8 * n + 1 := by omega
    have hk_eq : (8 * n + 1 - 1) / 8 = n := by omega
    have hph1 : (8 * n + 1) % 8 = 1 := by omega
    have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
    have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [hgt, ite_false, hdt, hk_eq, hph1, ite_true, htop_in, and_self, dite_true, htop_idx,
      hspec n, min_self, divSelect, show ¬ (W - n + n ≤ W - 1 ∧ n ≤ n) by omega, decide_false]
  · -- `sdVal n Q = res.1`
    have hq_cell : ∀ i : Fin W, (syncRun step init (8 * n + W) i).val.2.2.1 = qArr n i.1 := by
      intro i
      rw [hex (8 * n + W)]; unfold pipe8Exact
      have hgt : ¬ (8 * n + W ≤ W - 1 - i.1) := by omega
      have hmin : min ((8 * n + W - (W - 1 - i.1) - 1) / 8 + 1) n = n := by omega
      have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
      simp [hgt, hi_in, hspec, hmin]
    have hsd : sdVal n (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.2.2.1 else .zero) =
        sdVal n (qArr n) := by
      unfold sdVal; apply Finset.sum_congr rfl; intro i hi
      have hlt : i < W := by have := Finset.mem_range.mp hi; omega
      simp [hlt, hq_cell ⟨i, hlt⟩]
    rw [hsd, (hqArr_val n).1]
  · -- `R` at `[off, W)` equals `res.2`!
    intro j hj
    rw [hex (8 * n + W)]; unfold pipe8Exact
    have hgt : ¬ (8 * n + W ≤ W - 1 - (off + j)) := by omega
    have hmin : min ((8 * n + W - (W - 1 - (off + j)) - 1) / 8 + 1) n = n := by omega
    have hi_in : (0 : ℤ) ≤ ((off + j : ℕ) : ℤ) ∧ ((off + j : ℕ) : ℤ) < (W : ℤ) := by omega
    simp only [hgt, ite_false, hi_in, and_self, dite_true, Int.toNat_natCast, hspec, hmin,
      show off ≤ off + j by omega, ite_true, Nat.add_sub_cancel_left]
    rfl
  · -- `R` below `off` is `.zero`!
    intro i hi
    rw [hex (8 * n + W)]; unfold pipe8Exact
    have hgt : ¬ (8 * n + W ≤ W - 1 - i.1) := by omega
    have hmin : min ((8 * n + W - (W - 1 - i.1) - 1) / 8 + 1) n = n := by omega
    have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
    simp [hgt, hi_in, hspec, hmin, show ¬ (off ≤ i.1) by omega]

/-! ## Section 4: Generic `MacroCA` Framework, Bytecode Compiler, & Concrete `ruleInterprMedium` -/

/-! ### 4.1 Generic Finite-Alphabet Radius-1 `MacroCA` Orchestrator -/

/-- Specification of a concrete radius-1 1D macro-orchestrated cellular automaton whose
controller at cell `0` sequentially dispatches verified `sweepR`, `sweepL`, and `wave`
micro-operations across `[1, W]` between `#` walls at `0` and `W + 1`. -/
structure MacroSpec where
  Reg   : Type
  Ctrl  : Type
  ROp   : Type
  LOp   : Type
  WOp   : Type
  WCell : Type
  [finReg   : Fintype Reg]
  [finCtrl  : Fintype Ctrl]
  [finROp   : Fintype ROp]
  [finLOp   : Fintype LOp]
  [finWOp   : Fintype WOp]
  [finWCell : Fintype WCell]
  [decReg   : DecidableEq Reg]
  [decCtrl  : DecidableEq Ctrl]
  [decROp   : DecidableEq ROp]
  [decLOp   : DecidableEq LOp]
  [decWOp   : DecidableEq WOp]
  [decWCell : DecidableEq WCell]
  initReg   : StdSym → Reg
  ctrl0     : Ctrl
  rStep     : ROp → Reg → Bool → Reg × Bool
  lStep     : LOp → Reg → Bool → Reg × Bool
  wInit     : WOp → Reg → WCell
  wStep     : WOp → Option WCell → WCell → Option WCell → WCell
  wIsDone   : WOp → WCell → Bool
  wCommit   : WOp → Reg → WCell → Reg
  /-- Output symbol written to `out` when a cell commits on `rCommitOut = true` (always `.zero`/`.one`!). -/
  rWritesOut : ROp → Bool
  outOfReg   : Reg → Bool
  /-- Next macro command issued by cell `0` in controller state `c`. -/
  dispatch  : Ctrl → Sum (ROp × Bool × Ctrl × Ctrl)
                    (Sum (LOp × Bool × Ctrl × Ctrl)
                    (Sum (WOp × Ctrl) Unit))

attribute [instance] MacroSpec.finReg MacroSpec.finCtrl MacroSpec.finROp MacroSpec.finLOp
  MacroSpec.finWOp MacroSpec.finWCell MacroSpec.decReg MacroSpec.decCtrl MacroSpec.decROp
  MacroSpec.decLOp MacroSpec.decWOp MacroSpec.decWCell

/-- Engine state of a cell in `MacroCA S`. -/
inductive MacroEng (S : MacroSpec) : Type
  | boot   : MacroEng S
  | idle   : MacroEng S
  | disp   : MacroEng S
  | swR    : S.ROp → Option Bool → Option Bool → MacroEng S
  | swL    : S.LOp → Bool → Option Bool → MacroEng S
  | wav    : S.WOp → WaveCell S.WCell → MacroEng S
  | halted : MacroEng S

/-- Cell state of the concrete finite-alphabet radius-1 computing medium `MacroCA S`. -/
structure MacroCell (S : MacroSpec) where
  inp  : StdSym
  out  : StdSym
  reg  : S.Reg
  ctrl : S.Ctrl
  eng  : MacroEng S

/-- Concrete `Fintype` instance for `MacroEng S` (using `S`'s finite component types). -/
instance instFintypeMacroEng (S : MacroSpec) : Fintype (MacroEng S) := by
  let e : MacroEng S ≃
      Unit ⊕ Unit ⊕ Unit ⊕ (S.ROp × Option Bool × Option Bool) ⊕
      (S.LOp × Bool × Option Bool) ⊕ (S.WOp × WaveCell S.WCell) ⊕ Unit :=
    { toFun := fun
        | .boot => .inl ()
        | .idle => .inr (.inl ())
        | .disp => .inr (.inr (.inl ()))
        | .swR op f b => .inr (.inr (.inr (.inl (op, f, b))))
        | .swL op g b => .inr (.inr (.inr (.inr (.inl (op, g, b)))))
        | .wav op w => .inr (.inr (.inr (.inr (.inr (.inl (op, w))))))
        | .halted => .inr (.inr (.inr (.inr (.inr (.inr ())))))
      invFun := fun
        | .inl () => .boot
        | .inr (.inl ()) => .idle
        | .inr (.inr (.inl ())) => .disp
        | .inr (.inr (.inr (.inl (op, f, b)))) => .swR op f b
        | .inr (.inr (.inr (.inr (.inl (op, g, b))))) => .swL op g b
        | .inr (.inr (.inr (.inr (.inr (.inl (op, w)))))) => .wav op w
        | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .halted
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨op, f, b⟩ | ⟨op, g, b⟩ | ⟨op, w⟩ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

instance instFintypeMacroCell (S : MacroSpec) : Fintype (MacroCell S) := by
  let e : MacroCell S ≃ StdSym × StdSym × S.Reg × S.Ctrl × MacroEng S :=
    { toFun := fun c => (c.inp, c.out, c.reg, c.ctrl, c.eng)
      invFun := fun (i, o, r, ct, eg) => ⟨i, o, r, ct, eg⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

namespace MacroCA

/-- Helper: write output symbol monotonically (only if `out == .star`). -/
def writeOutMono (S : MacroSpec) (curOut : StdSym) (r : S.Reg) (doWrite : Bool) : StdSym :=
  if doWrite && curOut == .star then boolToSym (S.outOfReg r) else curOut

/-- Shared quiet-cell reaction to incoming `swR`/`swL`/`wav` signals from neighbors. -/
def stepQuiet (S : MacroSpec) (L C R : MacroCell S) : MacroCell S :=
  let leftWall  : Bool := L.inp == .hash
  let rightWall : Bool := R.inp == .hash
  let fromL_swR : Option (S.ROp × Bool) :=
    if leftWall then none
    else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none
  let fromR_swR : Option (S.ROp × Bool) :=
    if rightWall then none
    else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none
  let fromL_swL : Option S.LOp :=
    if leftWall then none
    else match L.eng with | .swL op true _ => some op | _ => none
  let fromR_swL : Option (S.LOp × Bool) :=
    if rightWall then none
    else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none
  let fromL_wav : Option (S.WOp × WaveCell S.WCell) :=
    if leftWall then none
    else match L.eng with
      | .wav op wL => if wL.mode == .active false then some (op, wL) else none
      | _ => none
  match fromL_swR with
  | some (op, c) =>
      let (r', c') := S.rStep op C.reg c
      let out' := writeOutMono S C.out r' (S.rWritesOut op)
      let eng' : MacroEng S :=
        if rightWall then .swR op none (some c') else .swR op (some c') none
      { C with reg := r', out := out', eng := eng' }
  | none =>
    match fromR_swR with
    | some (op, cW) => { C with eng := .swR op none (some cW) }
    | none =>
      match fromL_swL with
      | some op =>
          if rightWall then
            let (r', c') := S.lStep op C.reg false
            { C with reg := r', eng := .swL op false (some c') }
          else
            { C with eng := .swL op true none }
      | none =>
        match fromR_swL with
        | some (op, c) =>
            let (r', c') := S.lStep op C.reg c
            { C with reg := r', eng := .swL op false (some c') }
        | none =>
          match fromL_wav with
          | some (op, wL) =>
              let x := S.wInit op C.reg
              let optR : Option (WaveCell S.WCell) :=
                if rightWall then none
                else let xr := S.wInit op R.reg; some { mode := .idle, cur := xr, prev := xr }
              let wc' := waveLocalStep (S.wStep op) (S.wIsDone op) (some wL)
                { mode := .idle, cur := x, prev := x } optR
              { C with eng := .wav op wc' }
          | none => C

/-- Concrete radius-1 transition function of `MacroCA S`. -/
def step (S : MacroSpec) (L C R : MacroCell S) : MacroCell S :=
  if C.inp == .hash then C
  else
    let leftWall  : Bool := L.inp == .hash
    let rightWall : Bool := R.inp == .hash
    match C.eng with
    | .halted => C
    | .disp =>
        match S.dispatch C.ctrl with
        | .inl (op, c0, _, _) =>
            let (r', c') := S.rStep op C.reg c0
            let out' := writeOutMono S C.out r' (S.rWritesOut op)
            let eng' : MacroEng S :=
              if rightWall then .swR op none (some c') else .swR op (some c') none
            { C with reg := r', out := out', eng := eng' }
        | .inr (.inl (op, _, _, _)) =>
            { C with eng := .swL op true none }
        | .inr (.inr (.inl (op, _))) =>
            let w0 : S.WCell := S.wInit op C.reg
            { C with eng := .wav op { mode := .active false, cur := w0, prev := w0 } }
        | .inr (.inr (.inr ())) =>
            { C with eng := .halted }
    | .swR op _ back =>
        match back with
        | some cW =>
            if leftWall then
              let nextC := match S.dispatch C.ctrl with
                | .inl (_, _, nF, nT) => if cW then nT else nF
                | _ => C.ctrl
              { C with ctrl := nextC, eng := .disp }
            else
              { C with eng := .idle }
        | none =>
            let incFwd : Option Bool :=
              if leftWall then none
              else match L.eng with | .swR _ f _ => f | _ => none
            let incBack : Option Bool :=
              if rightWall then none
              else match R.eng with | .swR _ _ b => b | _ => none
            match incFwd with
            | some c =>
                let (r', c') := S.rStep op C.reg c
                let out' := writeOutMono S C.out r' (S.rWritesOut op)
                let eng' : MacroEng S :=
                  if rightWall then .swR op none (some c') else .swR op (some c') none
                { C with reg := r', out := out', eng := eng' }
            | none =>
                match incBack with
                | some cW => { C with eng := .swR op none (some cW) }
                | none    => { C with eng := .idle }
    | .swL op _ back =>
        match back with
        | some cW =>
            if leftWall then
              let nextC := match S.dispatch C.ctrl with
                | .inr (.inl (_, _, nF, nT)) => if cW then nT else nF
                | _ => C.ctrl
              { C with ctrl := nextC, eng := .disp }
            else
              { C with eng := .idle }
        | none =>
            let incGo : Bool :=
              if leftWall then false
              else match L.eng with | .swL _ g _ => g | _ => false
            let incBack : Option Bool :=
              if rightWall then none
              else match R.eng with | .swL _ _ b => b | _ => none
            if incGo then
              if rightWall then
                let (r', c') := S.lStep op C.reg false
                { C with reg := r', eng := .swL op false (some c') }
              else
                { C with eng := .swL op true none }
            else
              match incBack with
              | some c =>
                  let (r', c') := S.lStep op C.reg c
                  { C with reg := r', eng := .swL op false (some c') }
              | none => { C with eng := .idle }
    | .wav op wc =>
        if wc.mode == .doneBack then
          let r' := S.wCommit op C.reg wc.cur
          if leftWall then
            let nextC := match S.dispatch C.ctrl with
              | .inr (.inr (.inl (_, nextC))) => nextC
              | _ => C.ctrl
            { C with reg := r', ctrl := nextC, eng := .disp }
          else
            { C with reg := r', eng := .idle }
        else
          let optL : Option (WaveCell S.WCell) :=
            if leftWall then none
            else match L.eng with
              | .wav _ wL => some wL
              | _ => let x := S.wInit op L.reg; some { mode := .idle, cur := x, prev := x }
          let optR : Option (WaveCell S.WCell) :=
            if rightWall then none
            else match R.eng with
              | .wav _ wR => some wR
              | _ => let x := S.wInit op R.reg; some { mode := .idle, cur := x, prev := x }
          let wc' := waveLocalStep (S.wStep op) (S.wIsDone op) optL wc optR
          { C with eng := .wav op wc' }
    | .boot =>
        if leftWall then { C with eng := .disp }
        else stepQuiet S L C R
    | .idle =>
        stepQuiet S L C R

private lemma stepQuiet_input (S : MacroSpec) (L C R : MacroCell S) :
    (stepQuiet S L C R).inp = C.inp := by
  unfold stepQuiet
  dsimp only
  cases (if (L.inp == .hash) = true then none else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none) with
  | some p => rfl
  | none =>
    cases (if (R.inp == .hash) = true then none else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none) with
    | some p => rfl
    | none =>
      cases (if (L.inp == .hash) = true then none else match L.eng with | .swL op true _ => some op | _ => none) with
      | some op => split_ifs <;> rfl
      | none =>
        cases (if (R.inp == .hash) = true then none else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none) with
        | some p => rfl
        | none =>
          cases (if (L.inp == .hash) = true then none else match L.eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) <;> rfl

private lemma stepQuiet_output_mono (S : MacroSpec) (L C R : MacroCell S) (hne : C.out ≠ .star) :
    (stepQuiet S L C R).out = C.out := by
  have hwo : ∀ r b, writeOutMono S C.out r b = C.out := fun r b => by
    unfold writeOutMono
    have hst : (C.out == .star) = false := by cases h : C.out <;> simp_all
    simp [hst]
  unfold stepQuiet
  dsimp only
  cases (if (L.inp == .hash) = true then none else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none) with
  | some p => simp [hwo]
  | none =>
    cases (if (R.inp == .hash) = true then none else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none) with
    | some p => rfl
    | none =>
      cases (if (L.inp == .hash) = true then none else match L.eng with | .swL op true _ => some op | _ => none) with
      | some op => split_ifs <;> rfl
      | none =>
        cases (if (R.inp == .hash) = true then none else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none) with
        | some p => rfl
        | none =>
          cases (if (L.inp == .hash) = true then none else match L.eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) <;> rfl

/-- Concrete `ComputingMedium (MacroCell S)` satisfying ALL 4 `StandardComputingTr` axioms! -/
def toMedium (S : MacroSpec) : ComputingMedium (MacroCell S) where
  Tr := fun (L, C, R) => step S L C R
  input  := MacroCell.inp
  output := MacroCell.out
  allStar := { inp := .star, out := .star, reg := S.initReg .star, ctrl := S.ctrl0, eng := .boot }
  allStar_input := rfl
  allStar_output := rfl
  initCell := fun a => { inp := a, out := .star, reg := S.initReg a, ctrl := S.ctrl0, eng := .boot }
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl
  input_preserved := fun ⟨L, C, R⟩ => by
    dsimp only; unfold step
    by_cases hH : (C.inp == .hash) = true
    · simp [hH]
    · simp only [hH, ite_false]
      cases C.eng with
      | halted => rfl
      | disp =>
        cases S.dispatch C.ctrl with
        | inl p => rcases p with ⟨op, c0, nF, nT⟩; rfl
        | inr r => rcases r with ⟨op, c0, nF, nT⟩ | ⟨op, nx⟩ | u <;> rfl
      | swR op f b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          cases (if (L.inp == .hash) = true then none else match L.eng with | .swR _ f _ => f | _ => none) with
          | some c => rfl
          | none =>
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swR _ _ b => b | _ => none) <;> rfl
      | swL op g b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          by_cases hgo : (if (L.inp == .hash) = true then false else match L.eng with | .swL _ g _ => g | _ => false) = true
          · simp only [hgo, ite_true]; split_ifs <;> rfl
          · simp only [hgo, ite_false]
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swL _ _ b => b | _ => none) <;> rfl
      | wav op wc =>
        dsimp only
        by_cases hdb : (wc.mode == .doneBack) = true
        · simp only [hdb, ite_true]; split_ifs <;> rfl
        · simp only [hdb, ite_false]; rfl
      | boot =>
        dsimp only
        by_cases hL : (L.inp == .hash) = true
        · simp [hL]
        · simp only [hL, ite_false]; exact stepQuiet_input S L C R
      | idle => exact stepQuiet_input S L C R
  output_mono := fun ⟨L, C, R⟩ hne => by
    dsimp only at hne ⊢
    have hwo : ∀ r b, writeOutMono S C.out r b = C.out := fun r b => by
      unfold writeOutMono
      have hst : (C.out == .star) = false := by cases h : C.out <;> simp_all
      simp [hst]
    unfold step
    by_cases hH : (C.inp == .hash) = true
    · simp [hH]
    · simp only [hH, ite_false]
      cases C.eng with
      | halted => rfl
      | disp =>
        cases S.dispatch C.ctrl with
        | inl p => rcases p with ⟨op, c0, nF, nT⟩; simp [hwo]
        | inr r => rcases r with ⟨op, c0, nF, nT⟩ | ⟨op, nx⟩ | u <;> rfl
      | swR op f b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          cases (if (L.inp == .hash) = true then none else match L.eng with | .swR _ f _ => f | _ => none) with
          | some c => simp [hwo]
          | none =>
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swR _ _ b => b | _ => none) <;> rfl
      | swL op g b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          by_cases hgo : (if (L.inp == .hash) = true then false else match L.eng with | .swL _ g _ => g | _ => false) = true
          · simp only [hgo, ite_true]; split_ifs <;> rfl
          · simp only [hgo, ite_false]
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swL _ _ b => b | _ => none) <;> rfl
      | wav op wc =>
        dsimp only
        by_cases hdb : (wc.mode == .doneBack) = true
        · simp only [hdb, ite_true]; split_ifs <;> rfl
        · simp only [hdb, ite_false]; rfl
      | boot =>
        dsimp only
        by_cases hL : (L.inp == .hash) = true
        · simp [hL]
        · simp only [hL, ite_false]; exact stepQuiet_output_mono S L C R hne
      | idle => exact stepQuiet_output_mono S L C R hne
  quiescent_hash := fun ⟨L, C, R⟩ hC => by
    dsimp only at hC ⊢
    unfold step; simp [hC]
  quiescent_star := by
    change step S _ _ _ = _
    simp [step, stepQuiet]

/-- Synchronized ready state of `MacroCA S` at tick `t` on interior `[1, W]` between `#` walls `0` and `W + 1`:
every interior cell `i : Fin W` has `inp = X.getD i.1 .star ≠ .hash`, `reg = regs i`, `out = outs i`,
`ctrl = if i.1 = 0 then ctrl else S.ctrl0`, and `eng = .disp` at `i = 0`, `.idle` or `.boot` at `i > 0`! -/
def ReadyAt (S : MacroSpec) {W : ℕ} (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl) : Prop :=
  ∀ i : Fin W,
    let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t
    c.inp ≠ .hash ∧
    c.reg = regs i ∧
    c.out = outs i ∧
    (i.1 = 0 → c.ctrl = ctrl ∧ c.eng = .disp) ∧
    (0 < i.1 → c.eng = .idle ∨ c.eng = .boot)

private lemma beq_hash_false {a : StdSym} (h : a ≠ .hash) : (a == .hash) = false := by
  cases a <;> simp_all

private lemma beq_doneBack_false {m : WaveMode} (h : m ≠ .doneBack) : (m == .doneBack) = false := by
  cases m <;> simp_all

/-- Helper: `#` wall at `x = 0` and `x = W + 1` stays `#` for all ticks `t`. -/
lemma wall_left (S : MacroSpec) (X : List StdSym) (W t : ℕ) :
    ((toMedium S).compTraj X (W + 1) 0 t).inp = .hash := by
  have h := (toMedium S).compTraj_wall_left X (W + 1) t
  rw [h]; rfl

lemma wall_right (S : MacroSpec) (X : List StdSym) (W t : ℕ) :
    ((toMedium S).compTraj X (W + 1) ((W + 1 : ℕ) : ℤ) t).inp = .hash := by
  have h := (toMedium S).compTraj_wall_right X (W + 1) t
  rw [h]; rfl

/-- **Generic Boot Lemma (`MacroCA.boot_ready`):**
From `compInit X (W + 1)` (`1 ≤ W`, `∀ a ∈ X, a ≠ .hash`), at tick `t = 1` the CA is in
`ReadyAt S X 1 (fun i => S.initReg (X.getD i.1 .star)) (fun _ => .star) S.ctrl0`! -/
theorem boot_ready (S : MacroSpec) {W : ℕ} (hW : 1 ≤ W) (X : List StdSym)
    (hnoH : ∀ a ∈ X, a ≠ .hash) :
    ReadyAt S (W := W) X 1 (fun i => S.initReg (X.getD i.1 .star)) (fun _ => .star) S.ctrl0 := by
  have hXne : ∀ k : ℕ, X.getD k .star ≠ .hash := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < X.length
    · rw [List.getElem?_eq_getElem hk]; exact hnoH _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; decide
  intro i
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) 1 =
      step S ((toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 - 1))
             ((toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1))
             ((toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 + 1)) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) 0
  have hC : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1) =
      (toMedium S).initCell (X.getD i.1 .star) := by
    have h := (toMedium S).compInit_interior X (s := W + 1) (x := (i.1 : ℤ) + 1) (by omega) (by omega)
    simpa using h
  have hCne : (X.getD i.1 .star == .hash) = false := beq_hash_false (hXne i.1)
  dsimp only
  rw [hstep, hC]
  by_cases hi0 : i.1 = 0
  · have hL : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 - 1) = (toMedium S).hashCell := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact (toMedium S).compInit_zero X (W + 1)
    rw [hL]
    dsimp only [toMedium, ComputingMedium.hashCell, step]
    simp only [hCne, ite_false, beq_self_eq_true, ite_true]
    exact ⟨hXne i.1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  · have hL : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 - 1) =
        (toMedium S).initCell (X.getD (i.1 - 1) .star) := by
      have h := (toMedium S).compInit_interior X (s := W + 1) (x := (i.1 : ℤ) + 1 - 1) (by omega) (by omega)
      have hnat : ((i.1 : ℤ) + 1 - 1 - 1).toNat = i.1 - 1 := by omega
      rwa [hnat] at h
    have hLne : (X.getD (i.1 - 1) .star == .hash) = false := by
      have := hXne (i.1 - 1); cases h : X.getD (i.1 - 1) .star <;> simp_all
    rw [hL]
    by_cases hiR : i.1 + 1 < W
    · have hR : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 + 1) =
          (toMedium S).initCell (X.getD (i.1 + 1) .star) := by
        have h := (toMedium S).compInit_interior X (s := W + 1) (x := (i.1 : ℤ) + 1 + 1) (by omega) (by omega)
        have hnat : ((i.1 : ℤ) + 1 + 1 - 1).toNat = i.1 + 1 := by omega
        rwa [hnat] at h
      rw [hR]
      dsimp only [toMedium, step, stepQuiet]
      simp only [hCne, hLne, ite_false]
      have hRne : (X.getD (i.1 + 1) .star == .hash) = false := by
        have := hXne (i.1 + 1); cases h : X.getD (i.1 + 1) .star <;> simp_all
      simp only [hRne, ite_false]
      exact ⟨hXne i.1, rfl, rfl, fun h => absurd h hi0, fun _ => Or.inr rfl⟩
    · have hR : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 + 1) = (toMedium S).hashCell := by
        have : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [this]; exact (toMedium S).compInit_s X (W + 1)
      rw [hR]
      dsimp only [toMedium, ComputingMedium.hashCell, step, stepQuiet]
      simp only [hCne, hLne, beq_self_eq_true, ite_true, ite_false]
      exact ⟨hXne i.1, rfl, rfl, fun h => absurd h hi0, fun _ => Or.inr rfl⟩

/-- **Generic `sweepR` Lifting Lemma (`MacroCA.exec_sweepR`):**
From `ReadyAt S X t regs outs ctrl` (`2 ≤ W`), when `S.dispatch ctrl = .inl (op, c0, nF, nT)`,
after **EXACTLY `2 * W` ticks**, the tape is in `ReadyAt` with updated `regs' = (sweepFoldR (S.rStep op) c0 regs).1`,
`ctrl' = if (sweepFoldR ...).2 then nT else nF`, and monotonically updated `outs'`! -/
theorem exec_sweepR (S : MacroSpec) {W : ℕ} (hW : 2 ≤ W) (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl)
    (op : S.ROp) (c0 : Bool) (nF nT : S.Ctrl)
    (hR : ReadyAt S X t regs outs ctrl)
    (hD : S.dispatch ctrl = .inl (op, c0, nF, nT)) :
    let res := sweepFoldR (S.rStep op) c0 regs
    let outs' : Fin W → StdSym := fun i => writeOutMono S (outs i) (res.1 i) (S.rWritesOut op)
    ReadyAt S X (t + 2 * W) res.1 outs' (if res.2 then nT else nF) := by
  intro res outs'
  -- Step 1: Track exact cell state at `t + 1 + k` for `0 ≤ k ≤ 2 * W - 2` using `sweepRExact`!
  have hmid : ∀ k ≤ 2 * W - 2, ∀ i : Fin W,
      let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
      let sw := sweepRExact (S.rStep op) c0 regs k i
      c.inp ≠ .hash ∧
      c.reg = sw.reg ∧
      c.out = (if i.1 ≤ k then outs' i else outs i) ∧
      (i.1 = 0 → c.ctrl = ctrl) ∧
      ((sw.fwd ≠ none ∨ sw.back ≠ none) → c.eng = .swR op sw.fwd sw.back) ∧
      (sw.fwd = none ∧ sw.back = none →
        c.eng = .idle ∨ (0 < i.1 ∧ c.eng = .boot) ∨ c.eng = .swR op none none) := by
    intro k hk
    induction k with
    | zero =>
      intro i
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + 0) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t) := by
        simpa [ComputingMedium.compTraj, toMedium] using evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) t
      rw [hstep]
      obtain ⟨hne, hreg, hout, h0, hgt⟩ := hR i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp <;> simp_all
      by_cases hi0 : i.1 = 0
      · obtain ⟨hct, heng⟩ := h0 hi0
        have hRne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = false := by
          have h1 : (i.1 : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 := by omega
          rw [h1]
          have hne1 := (hR ⟨1, by omega⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((1 : ℕ) : ℤ) + 1) t).inp <;> simp_all
        unfold step
        simp only [hCne, ite_false, heng, hct, hD, hRne, hreg, hout]
        have hsw : sweepRExact (S.rStep op) c0 regs 0 i =
            { reg := (S.rStep op (regs i) c0).1
              fwd := some (S.rStep op (regs i) c0).2
              back := none } := by
          unfold sweepRExact
          have h01 : 0 + 1 < W := by omega
          have hnb : ¬ (0 = 2 * W - 2) := by omega
          have hc0 : sweepCarryR (S.rStep op) c0 regs 0 = c0 := rfl
          have hc1 : sweepCarryR (S.rStep op) c0 regs 1 = (S.rStep op (regs i) c0).2 := by
            rw [sweepCarryR]; simp only [show 0 < W by omega, dite_true, hc0]
            rw [show (⟨0, by omega⟩ : Fin W) = i from Fin.ext hi0.symm]
          simp [hi0, h01, hnb, hc0, hc1]
        rw [hsw]
        have hres_i : res.1 i = (S.rStep op (regs i) c0).1 := by
          change (S.rStep op (regs i) (sweepCarryR (S.rStep op) c0 regs i.1)).1 = _
          rw [hi0]; rfl
        refine ⟨hne, rfl, ?_, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h.1⟩
        simp [hi0, outs', hres_i]
      · have hpos : 0 < i.1 := by omega
        have hsw : sweepRExact (S.rStep op) c0 regs 0 i = { reg := regs i, fwd := none, back := none } := by
          unfold sweepRExact
          have hnotle : ¬ (i.1 ≤ 0) := by omega
          have hnb : ¬ (i.1 = 2 * W - 2) := by omega
          simp [hi0, hnotle, hnb]
        rw [hsw]
        have hqu : (step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t)) =
            (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t := by
          have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = false := by
            have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]
            have := (hR ⟨i.1 - 1, by omega⟩).1
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) t).inp <;> simp_all
          have hR_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
            by_cases hiR : i.1 + 1 < W
            · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
              rw [h1]
              rcases (hR ⟨i.1 + 1, hiR⟩).2.2.2.2 (by dsimp only; omega) with h | h <;> simp [h]
            · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
              rw [h1, wall_right S X W t]; simp
          have hL_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swL op true _ => some op | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
            have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]
            by_cases hm : i.1 - 1 = 0
            · have := ((hR ⟨i.1 - 1, by omega⟩).2.2.2.1 hm).2; simp [this]
            · rcases (hR ⟨i.1 - 1, by omega⟩).2.2.2.2 (by dsimp only; omega) with h | h <;> simp [h]
          unfold step
          simp only [hCne, ite_false]
          rcases hgt hpos with h | h <;> rw [h]
          · unfold stepQuiet; simp [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          · simp only [hLne, ite_false]; unfold stepQuiet
            simp [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
        rw [hqu]
        refine ⟨hne, hreg, by simp [show ¬ (i.1 ≤ 0) by omega, hout], fun h => absurd h hi0,
          fun h => by rcases h with h | h <;> exact absurd rfl h,
          fun _ => by rcases hgt hpos with h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨hpos, h⟩)⟩
    | succ k ih =>
      intro i
      have ih' := ih (by omega)
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (k + 1)) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)) := by
        have ht' : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
        rw [ht']
        simpa [ComputingMedium.compTraj, toMedium] using
          evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + k)
      rw [hstep]
      obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := ih' i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
      have hback0_none : i.1 = 0 → (sweepRExact (S.rStep op) c0 regs k i).back = none := by
        intro hi0; unfold sweepRExact; simp [show ¬ (i.1 + k = 2 * W - 2) by omega]
      have hsw_step : sweepRExact (S.rStep op) c0 regs (k + 1) i =
          syncStep (sweepRStep (S.rStep op)) (sweepRExact (S.rStep op) c0 regs k) i := by
        have h1 := sweepR_exact (S.rStep op) hW c0 regs (k + 1)
        have h2 := sweepR_exact (S.rStep op) hW c0 regs k
        rw [← h1, syncRun_succ, h2]
      have hL_fwd : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swR op' (some c) _ => some (op', c) | _ => none) =
          ((if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind SweepRCell.fwd).map (fun c => (op, c)) := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneL, _, _, _, hactL, hquiL⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hi0, dite_true, hLne, ite_false, Option.bind_some]
          cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd with
          | some c => rw [hactL (Or.inl (by simp [hf])), hf]; rfl
          | none =>
            cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [hactL (Or.inr (by simp [hb])), hf]; rfl
            | none => rcases hquiL ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hL_fwd_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swR _ f _ => f | _ => none) =
          (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind SweepRCell.fwd := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneL, _, _, _, hactL, hquiL⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hi0, dite_true, hLne, ite_false, Option.bind_some]
          cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd with
          | some c => rw [hactL (Or.inl (by simp [hf])), hf]; rfl
          | none =>
            cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [hactL (Or.inr (by simp [hb])), hf]; rfl
            | none => rcases hquiL ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hR_back : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swR op' _ (some c) => some (op', c) | _ => none) =
          ((if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind SweepRCell.back).map (fun c => (op, c)) := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneR, _, _, _, hactR, hquiR⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [hactR (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).fwd with
            | some f => rw [hactR (Or.inl (by simp [hf])), hb]; rfl
            | none => rcases hquiR ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hR_back_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swR _ _ b => b | _ => none) =
          (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind SweepRCell.back := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneR, _, _, _, hactR, hquiR⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [hactR (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).fwd with
            | some f => rw [hactR (Or.inl (by simp [hf])), hb]; rfl
            | none => rcases hquiR ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hno_other_L :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swL op true _ => some op | _ => none) = none ∧
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          by_cases hact : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd ≠ none ∨
              (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact; rcases hq hact with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp
      have hno_other_R :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          by_cases hact : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).fwd ≠ none ∨
              (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact; rcases hq hact with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp
      have hRwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) =
          decide (¬ (i.1 + 1 < W)) := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          exact beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hLwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) =
          decide (i.1 = 0) := by
        by_cases hi0 : i.1 = 0
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
      rw [hsw_step]
      unfold syncStep sweepRStep
      dsimp only
      cases hbkC : (sweepRExact (S.rStep op) c0 regs k i).back with
      | some cW =>
        have hi_pos : 0 < i.1 := by
          by_contra hc; have h0 : i.1 = 0 := by omega
          rw [hback0_none h0] at hbkC; cases hbkC
        have hsum_k : i.1 + k = 2 * W - 2 := by
          unfold sweepRExact at hbkC; split_ifs at hbkC with h; exact h; cases hbkC
        have hincF_none : (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind
            SweepRCell.fwd = none := by
          simp only [hi_pos, dite_true, Option.bind_some, sweepRExact]
          split_ifs with h <;> first | omega | rfl
        have hincB_none : (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind
            SweepRCell.back = none := by
          split_ifs with hiR
          · simp only [Option.bind_some, sweepRExact]; split_ifs with h <;> first | omega | rfl
          · rfl
        have hengC := hactC (Or.inr (by simp [hbkC]))
        unfold step
        simp only [hCne, ite_false, hengC, hbkC, hLwall, show i.1 ≠ 0 by omega, decide_false,
          hincF_none, hincB_none, hregC, houtC]
        have hle1 : i.1 ≤ k := by omega
        have hle2 : i.1 ≤ k + 1 := by omega
        simp only [hle1, hle2, ite_true]
        exact ⟨hneC, rfl, rfl, fun h => by omega,
          fun h => by rcases h with h | h <;> exact absurd rfl h, fun _ => Or.inl rfl⟩
      | none =>
        -- Here `sw(k, i).back = none`! Both `.swR op _ none` and quiet states `.idle`/`.boot` behave identically!
        -- First establish the incoming `incFwd` and `incBack` options:
        set incF := (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind SweepRCell.fwd
        set incB := (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind SweepRCell.back
        -- Also note: `incF = some c` implies `i.1 = k + 1` (and `c = sweepCarryR ... (k + 1)`), while `incF = none` implies `i.1 ≠ k + 1`!
        have hincF_iff : ∀ c, incF = some c → i.1 = k + 1 ∧ c = sweepCarryR (S.rStep op) c0 regs i.1 := by
          intro c hc
          dsimp only [incF] at hc
          split_ifs at hc with hi0
          · simp only [Option.bind_some, sweepRExact] at hc
            split_ifs at hc with h
            · cases hc; exact ⟨by omega, congrArg _ (by omega)⟩
            · cases hc
          · cases hc
        have hincF_none_iff : incF = none → (i.1 ≤ k ↔ i.1 ≤ k + 1) := by
          intro hn
          constructor
          · intro h; omega
          · intro h; by_contra hc
            have heq : i.1 = k + 1 := by omega
            have hi0 : 0 < i.1 := by omega
            dsimp only [incF] at hn
            simp only [hi0, dite_true, Option.bind_some, sweepRExact] at hn
            have hcond : i.1 - 1 = k ∧ k + 1 < W := ⟨by omega, by omega⟩
            simp [hcond] at hn
        -- Helper proving the goal once `step` reduces to the uniform `incF`/`incB` match!
        have hfinish_swR :
            let c0Cell := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
            let nextCell : MacroCell S :=
              match incF with
              | some c =>
                  let (r', c') := S.rStep op c0Cell.reg c
                  let out' := writeOutMono S c0Cell.out r' (S.rWritesOut op)
                  let eng' : MacroEng S :=
                    if decide (¬ (i.1 + 1 < W)) then .swR op none (some c') else .swR op (some c') none
                  { c0Cell with reg := r', out := out', eng := eng' }
              | none =>
                  match incB with
                  | some cW => { c0Cell with eng := .swR op none (some cW) }
                  | none    => { c0Cell with eng := if c0Cell.eng matches .swR _ _ _ then .idle else c0Cell.eng }
            nextCell.inp ≠ .hash ∧
            nextCell.reg = (match incF with
              | some c =>
                  let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                  match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                  | none   => { reg := r', fwd := none, back := some c' }
                  | some _ => { reg := r', fwd := some c', back := none }
              | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).reg ∧
            nextCell.out = (if i.1 ≤ k + 1 then outs' i else outs i) ∧
            (i.1 = 0 → nextCell.ctrl = ctrl) ∧
            (((match incF with
              | some c =>
                  let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                  match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                  | none   => { reg := r', fwd := none, back := some c' }
                  | some _ => { reg := r', fwd := some c', back := none }
              | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).fwd ≠ none ∨
              (match incF with
              | some c =>
                  let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                  match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                  | none   => { reg := r', fwd := none, back := some c' }
                  | some _ => { reg := r', fwd := some c', back := none }
              | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).back ≠ none) →
              nextCell.eng = .swR op
                (match incF with
                  | some c =>
                      let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                      match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                      | none   => { reg := r', fwd := none, back := some c' }
                      | some _ => { reg := r', fwd := some c', back := none }
                  | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).fwd
                (match incF with
                  | some c =>
                      let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                      match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                      | none   => { reg := r', fwd := none, back := some c' }
                      | some _ => { reg := r', fwd := some c', back := none }
                  | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).back) ∧
            (((match incF with
              | some c =>
                  let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                  match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                  | none   => { reg := r', fwd := none, back := some c' }
                  | some _ => { reg := r', fwd := some c', back := none }
              | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).fwd = none ∧
              (match incF with
              | some c =>
                  let (r', c') := S.rStep op (sweepRExact (S.rStep op) c0 regs k i).reg c
                  match (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none) with
                  | none   => { reg := r', fwd := none, back := some c' }
                  | some _ => { reg := r', fwd := some c', back := none }
              | none => { reg := (sweepRExact (S.rStep op) c0 regs k i).reg, fwd := none, back := incB }).back = none) →
              nextCell.eng = .idle ∨ (0 < i.1 ∧ nextCell.eng = .boot) ∨ nextCell.eng = .swR op none none) := by
          dsimp only
          cases hF : incF with
          | some c =>
            obtain ⟨hik, hcc⟩ := hincF_iff c hF
            have hnotle : ¬ (i.1 ≤ k) := by omega
            have hle1 : i.1 ≤ k + 1 := by omega
            have hreg_old : (sweepRExact (S.rStep op) c0 regs k i).reg = regs i := by
              unfold sweepRExact; simp [hnotle]
            have hout_old : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).out = outs i := by
              rw [houtC]; simp [hnotle]
            have hres_i : (S.rStep op (regs i) c).1 = res.1 i := by
              rw [hcc]; rfl
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, dite_true, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
                hregC, hreg_old, hout_old, hle1, ite_true, outs', hres_i]
              exact ⟨hneC, rfl, rfl, hctrlC, fun _ => rfl, fun h => absurd rfl h.1⟩
            · simp only [hiR, dite_false, not_false_eq_true, decide_true, ite_true,
                hregC, hreg_old, hout_old, hle1, outs', hres_i]
              exact ⟨hneC, rfl, rfl, hctrlC, fun _ => rfl, fun h => by cases h.2 rfl⟩
          | none =>
            have hle_iff := hincF_none_iff hF
            cases hB : incB with
            | some cW =>
              simp only [hregC, houtC, hle_iff]
              exact ⟨hneC, rfl, rfl, hctrlC, fun _ => rfl, fun h => by cases h.2 rfl⟩
            | none =>
              simp only [hregC, houtC, hle_iff]
              refine ⟨hneC, rfl, rfl, hctrlC, fun h => by rcases h with h | h <;> exact absurd rfl h, fun _ => ?_⟩
              cases hfC : (sweepRExact (S.rStep op) c0 regs k i).fwd with
              | some f => rw [hactC (Or.inl (by simp [hfC]))]; exact Or.inl rfl
              | none =>
                rcases hquiC ⟨hfC, hbkC⟩ with h | ⟨hpos, h⟩ | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨hpos, rfl⟩)
                · exact Or.inl rfl
        -- Now show `step S ...` equals `nextCell` in ALL cases of `c.eng`!
        have hstep_eq : step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k))
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k))
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)) =
            (let c0Cell := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
             match incF with
              | some c =>
                  let (r', c') := S.rStep op c0Cell.reg c
                  let out' := writeOutMono S c0Cell.out r' (S.rWritesOut op)
                  let eng' : MacroEng S :=
                    if decide (¬ (i.1 + 1 < W)) then .swR op none (some c') else .swR op (some c') none
                  { c0Cell with reg := r', out := out', eng := eng' }
              | none =>
                  match incB with
                  | some cW => { c0Cell with eng := .swR op none (some cW) }
                  | none    => { c0Cell with eng := if c0Cell.eng matches .swR _ _ _ then .idle else c0Cell.eng }) := by
          unfold step
          simp only [hCne, ite_false]
          cases hfC : (sweepRExact (S.rStep op) c0 regs k i).fwd with
          | some f =>
            rw [hactC (Or.inl (by simp [hfC])), hfC, hbkC]
            dsimp only
            rw [hL_fwd_opt, hR_back_opt, hRwall]
            cases incF <;> cases incB <;> rfl
          | none =>
            rcases hquiC ⟨hfC, hbkC⟩ with h | ⟨hpos, h⟩ | h
            · rw [h]; unfold stepQuiet; dsimp only
              rw [hL_fwd, hR_back, hno_other_L.1, hno_other_L.2, hno_other_R, hRwall]
              cases incF <;> cases incB <;> rfl
            · rw [h, hLwall, show i.1 ≠ 0 by omega, decide_false, ite_false]
              unfold stepQuiet; dsimp only
              rw [hL_fwd, hR_back, hno_other_L.1, hno_other_L.2, hno_other_R, hRwall]
              cases incF <;> cases incB <;> rfl
            · rw [h]; dsimp only
              rw [hL_fwd_opt, hR_back_opt, hRwall]
              cases incF <;> cases incB <;> rfl
        rw [hstep_eq]
        exact hfinish_swR
  -- Step 2: One final tick from `t + 1 + (2 * W - 2) = t + 2 * W - 1` to `t + 2 * W`!
  intro i
  have ht2W : t + 2 * W = (t + 1 + (2 * W - 2)) + 1 := by omega
  rw [ht2W]
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) ((t + 1 + (2 * W - 2)) + 1) =
      step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))
  rw [hstep]
  have hlast := hmid (2 * W - 2) (le_refl _)
  obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := hlast i
  have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).inp == .hash) = false := by
    cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).inp <;> simp_all
  have hleW : i.1 ≤ 2 * W - 2 := by omega
  have hreg_res : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) i).reg = res.1 i := by
    unfold sweepRExact; simp [hleW]; rfl
  have hout_res : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).out = outs' i := by
    rw [houtC]; simp [hleW]
  by_cases hi0 : i.1 = 0
  · have hsw0 : sweepRExact (S.rStep op) c0 regs (2 * W - 2) i =
        { reg := res.1 i, fwd := none, back := some res.2 } := by
      unfold sweepRExact
      have hnf : ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) := by omega
      have hbk : i.1 + (2 * W - 2) = 2 * W - 2 := by omega
      simp [hleW, hnf, hbk]; rfl
    have heng0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng =
        .swR op none (some res.2) := by
      have h := hactC (Or.inr (by rw [hsw0]; simp))
      rwa [hsw0] at h
    have hL0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp = .hash := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact wall_left S X W _
    unfold step
    simp only [hCne, ite_false, heng0, hL0, beq_self_eq_true, ite_true, hctrlC hi0, hD, hregC, hreg_res, hout_res]
    exact ⟨hneC, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  · have hpos : 0 < i.1 := by omega
    have hsw_none : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) i).fwd = none ∧
        (sweepRExact (S.rStep op) c0 regs (2 * W - 2) i).back = none := by
      unfold sweepRExact; exact ⟨by simp [show ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
        by simp [show ¬ (i.1 + (2 * W - 2) = 2 * W - 2) by omega]⟩
    -- Neither `L` nor `R` sends any token to `i > 0` at `k = 2 * W - 2`!
    have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp == .hash) = false := by
      have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
      rw [h1]
      have := (hlast ⟨i.1 - 1, by omega⟩).1
      cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * W - 2))).inp <;> simp_all
    have hL_nofwd : ∀ j : Fin W,
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swR _ f _ => f | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swL op true _ => some op | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
      intro j
      obtain ⟨_, _, _, _, ha, hq⟩ := hlast j
      have hf : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) j).fwd = none := by
        unfold sweepRExact; simp [show ¬ (j.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega]
      cases hb : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) j).back with
      | some c => rw [ha (Or.inr (by simp [hb])), hf]; exact ⟨rfl, rfl, rfl, rfl⟩
      | none => rcases hq ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hR_noback :
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swR _ _ b => b | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
      by_cases hiR : i.1 + 1 < W
      · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
        rw [h1]
        obtain ⟨_, _, _, _, _, hq⟩ := hlast ⟨i.1 + 1, hiR⟩
        have hfb : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).fwd = none ∧
            (sweepRExact (S.rStep op) c0 regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).back = none := by
          unfold sweepRExact; exact ⟨by simp [show ¬ (i.1 + 1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
            by simp [show ¬ (i.1 + 1 + (2 * W - 2) = 2 * W - 2) by omega]⟩
        rcases hq hfb with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
      · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [h1, wall_right S X W _]; simp
    have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
    have hLnf := hL_nofwd ⟨i.1 - 1, by omega⟩
    unfold step
    simp only [hCne, ite_false]
    rcases hquiC hsw_none with h | ⟨_, h⟩ | h <;> rw [h]
    · unfold stepQuiet
      simp only [hLne, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLnf.2.1, hLnf.2.2.1, hLnf.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun h0 => absurd h0 hi0, fun _ => Or.inl h⟩
    · simp only [hLne, ite_false]; unfold stepQuiet
      simp only [hLne, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLnf.2.1, hLnf.2.2.1, hLnf.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun h0 => absurd h0 hi0, fun _ => Or.inr h⟩
    · dsimp only
      simp only [hLne, ite_false, hR_noback.1]
      rw [hLidx, hLnf.1]
      exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun h0 => absurd h0 hi0, fun _ => Or.inl rfl⟩

/-- **Generic `sweepL` Lifting Lemma (`MacroCA.exec_sweepL`):**
From `ReadyAt S X t regs outs ctrl` (`2 ≤ W`), when `S.dispatch ctrl = .inr (.inl (op, false, nF, nT))`,
after **EXACTLY `2 * W` ticks**, the tape is in `ReadyAt` with `regs' = (sweepFoldL (S.lStep op) false regs).1`,
`ctrl' = if (sweepFoldL ...).2 then nT else nF`, and `outs` unchanged! -/
theorem exec_sweepL (S : MacroSpec) {W : ℕ} (hW : 2 ≤ W) (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl)
    (op : S.LOp) (nF nT : S.Ctrl)
    (hR : ReadyAt S X t regs outs ctrl)
    (hD : S.dispatch ctrl = .inr (.inl (op, false, nF, nT))) :
    let res := sweepFoldL (S.lStep op) false regs
    ReadyAt S X (t + 2 * W) res.1 outs (if res.2 then nT else nF) := by
  intro res
  have hmid : ∀ k ≤ 2 * W - 2, ∀ i : Fin W,
      let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
      let sw := sweepLExact (S.lStep op) false regs k i
      c.inp ≠ .hash ∧
      c.reg = sw.reg ∧
      c.out = outs i ∧
      (i.1 = 0 → c.ctrl = ctrl) ∧
      ((sw.goR = true ∨ sw.back ≠ none) → c.eng = .swL op sw.goR sw.back) ∧
      (sw.goR = false ∧ sw.back = none →
        c.eng = .idle ∨ (0 < i.1 ∧ c.eng = .boot) ∨ c.eng = .swL op false none) := by
    intro k hk
    induction k with
    | zero =>
      intro i
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + 0) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t) := by
        simpa [ComputingMedium.compTraj, toMedium] using evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) t
      rw [hstep]
      obtain ⟨hne, hreg, hout, h0, hgt⟩ := hR i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp <;> simp_all
      by_cases hi0 : i.1 = 0
      · obtain ⟨hct, heng⟩ := h0 hi0
        have hsw : sweepLExact (S.lStep op) false regs 0 i =
            { reg := regs i, goR := true, back := none } := by
          unfold sweepLExact
          simp [hi0, show ¬ (2 * W - 2 - 0 ≤ 0) by omega, show 0 < W - 1 by omega,
            show ¬ (W - 1 ≤ 0) by omega]
        rw [hsw]
        unfold step
        simp only [hCne, ite_false, heng, hct, hD, hreg, hout]
        exact ⟨hne, rfl, rfl, fun _ => rfl, fun _ => rfl, fun h => by cases h.1⟩
      · have hpos : 0 < i.1 := by omega
        have hsw : sweepLExact (S.lStep op) false regs 0 i =
            { reg := regs i, goR := false, back := none } := by
          unfold sweepLExact
          simp [hi0, show ¬ (2 * W - 2 - i.1 ≤ 0) by omega, show ¬ (W - 1 ≤ 0) by omega]
        rw [hsw]
        have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = false := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          have := (hR ⟨i.1 - 1, by omega⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) t).inp <;> simp_all
        have hR_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
          by_cases hiR : i.1 + 1 < W
          · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]
            rcases (hR ⟨i.1 + 1, hiR⟩).2.2.2.2 (by dsimp only; omega) with h | h <;> simp [h]
          · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
            rw [h1, wall_right S X W t]; simp
        have hL_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swL op true _ => some op | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          by_cases hm : i.1 - 1 = 0
          · have := ((hR ⟨i.1 - 1, by omega⟩).2.2.2.1 hm).2; simp [this]
          · rcases (hR ⟨i.1 - 1, by omega⟩).2.2.2.2 (by dsimp only; omega) with h | h <;> simp [h]
        unfold step
        simp only [hCne, ite_false]
        rcases hgt hpos with h | h <;> rw [h]
        · unfold stepQuiet; simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hreg, hout, fun h0 => absurd h0 hi0, fun hc => by rcases hc with hc | hc <;> simp at hc, fun _ => Or.inl h⟩
        · simp only [hLne, ite_false]; unfold stepQuiet
          simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hreg, hout, fun h0 => absurd h0 hi0, fun hc => by rcases hc with hc | hc <;> simp at hc, fun _ => Or.inr (Or.inl ⟨hpos, h⟩)⟩
    | succ k ih =>
      intro i
      have ih' := ih (by omega)
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (k + 1)) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)) := by
        have ht' : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
        rw [ht']
        simpa [ComputingMedium.compTraj, toMedium] using
          evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + k)
      rw [hstep]
      obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := ih' i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
      have hback0_none : i.1 = 0 → (sweepLExact (S.lStep op) false regs k i).back = none := by
        intro hi0; unfold sweepLExact; split_ifs <;> first | rfl | omega
      have hsw_step : sweepLExact (S.lStep op) false regs (k + 1) i =
          syncStep (sweepLStep (S.lStep op) false) (sweepLExact (S.lStep op) false regs k) i := by
        have h1 := sweepL_exact (S.lStep op) hW false regs (k + 1)
        have h2 := sweepL_exact (S.lStep op) hW false regs k
        rw [← h1, syncRun_succ, h2]
      have hRwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) =
          decide (¬ (i.1 + 1 < W)) := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; have := (ih' ⟨i.1 + 1, hiR⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hLwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) =
          decide (i.1 = 0) := by
        by_cases hi0 : i.1 = 0
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; have := (ih' ⟨i.1 - 1, by omega⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
      set incGo : Bool := match (if h : 0 < i.1 then some (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.goR | none => false
      set incB : Option Bool := (if h : i.1 + 1 < W then some (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, h⟩) else none).bind SweepLCell.back
      have hL_go_bool : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then false
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swL _ g _ => g | _ => false) = incGo := by
        dsimp only [incGo]
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneL, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hi0, dite_true, hLne, ite_false]
          cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR with
          | true => rw [ha (Or.inl hg), hg]; rfl
          | false =>
            cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [ha (Or.inr (by simp [hb])), hg]; rfl
            | none => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hL_go_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swL op' true _ => some op' | _ => none) =
          if incGo then some op else none := by
        dsimp only [incGo]
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneL, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hi0, dite_true, hLne, ite_false]
          cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR with
          | true => rw [ha (Or.inl hg), hg]; rfl
          | false =>
            cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [ha (Or.inr (by simp [hb])), hg]; rfl
            | none => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hR_back_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swL _ _ b => b | _ => none) = incB := by
        dsimp only [incB]
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneR, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [ha (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR with
            | true => rw [ha (Or.inl hg), hb]; rfl
            | false => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hR_back_map : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swL op' _ (some c) => some (op', c) | _ => none) =
          incB.map (fun c => (op, c)) := by
        dsimp only [incB]
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneR, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [ha (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR with
            | true => rw [ha (Or.inl hg), hb]; rfl
            | false => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hno_other_L :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          by_cases hact : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR = true ∨
              (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact
            have hgF : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR = false :=
              Bool.eq_false_iff.mpr hact.1
            rcases hq ⟨hgF, hact.2⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp
      have hno_other_R :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          by_cases hact : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR = true ∨
              (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact
            have hgF : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR = false :=
              Bool.eq_false_iff.mpr hact.1
            rcases hq ⟨hgF, hact.2⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp
      rw [hsw_step]; unfold syncStep sweepLStep; dsimp only
      cases hbkC : (sweepLExact (S.lStep op) false regs k i).back with
      | some cW =>
        have hi_pos : 0 < i.1 := by
          by_contra hc; have h0 : i.1 = 0 := by omega
          rw [hback0_none h0] at hbkC; cases hbkC
        have hsum_k : i.1 + k = 2 * W - 2 ∧ W - 1 ≤ k := by
          unfold sweepLExact at hbkC; split_ifs at hbkC with h; exact h; cases hbkC
        have hincG_f : incGo = false := by
          dsimp only [incGo]; simp only [hi_pos, dite_true, sweepLExact]
          simp [show ¬ (i.1 - 1 = k ∧ k + 1 < W) by omega]
        have hincB_n : incB = none := by
          dsimp only [incB]; split_ifs with hiR
          · simp only [Option.bind_some, sweepLExact]; split_ifs with h <;> first | omega | rfl
          · rfl
        have hengC := hactC (Or.inr (by simp [hbkC]))
        unfold step
        simp only [hCne, ite_false, hengC, hbkC, hLwall, show i.1 ≠ 0 by omega, decide_false,
          hincG_f, hincB_n, hregC, houtC]
        exact ⟨hneC, rfl, rfl, fun h => by omega, fun h => by rcases h with h | h <;> simp at h, fun _ => Or.inl rfl⟩
      | none =>
        have hstep_eq : step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k))
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k))
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)) =
            (let c0Cell := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
             if incGo then
               if decide (¬ (i.1 + 1 < W)) then
                 let (r', c') := S.lStep op c0Cell.reg false
                 { c0Cell with reg := r', eng := .swL op false (some c') }
               else { c0Cell with eng := .swL op true none }
             else
               match incB with
               | some c =>
                   let (r', c') := S.lStep op c0Cell.reg c
                   { c0Cell with reg := r', eng := .swL op false (some c') }
               | none => { c0Cell with eng := if c0Cell.eng matches .swL _ _ _ then .idle else c0Cell.eng }) := by
          unfold step; simp only [hCne, ite_false]
          cases hgC : (sweepLExact (S.lStep op) false regs k i).goR with
          | true =>
            rw [hactC (Or.inl hgC), hgC, hbkC]; dsimp only
            rw [hL_go_bool, hR_back_opt, hRwall]
            cases incGo <;> cases incB <;> rfl
          | false =>
            rcases hquiC ⟨hgC, hbkC⟩ with h | ⟨hpos, h⟩ | h
            · rw [h]; unfold stepQuiet; dsimp only
              rw [hno_other_L.1, hno_other_L.2, hno_other_R, hL_go_opt, hR_back_map, hRwall]
              cases incGo <;> cases incB <;> rfl
            · rw [h, hLwall, show i.1 ≠ 0 by omega, decide_false, ite_false]
              unfold stepQuiet; dsimp only
              rw [hno_other_L.1, hno_other_L.2, hno_other_R, hL_go_opt, hR_back_map, hRwall]
              cases incGo <;> cases incB <;> rfl
            · rw [h]; dsimp only
              rw [hL_go_bool, hR_back_opt, hRwall]
              cases incGo <;> cases incB <;> rfl
        rw [hstep_eq]; dsimp only
        cases hG : incGo with
        | true =>
          by_cases hiR : i.1 + 1 < W
          · simp only [hiR, dite_true, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, hregC, houtC]
            exact ⟨hneC, rfl, rfl, hctrlC, fun _ => rfl, fun h => by cases h.1⟩
          · simp only [hiR, dite_false, not_false_eq_true, decide_true, ite_true, hregC, houtC]
            exact ⟨hneC, rfl, rfl, hctrlC, fun _ => rfl, fun h => by cases h.2 rfl⟩
        | false =>
          cases hB : incB with
          | some c =>
            simp only [hregC, houtC]
            exact ⟨hneC, rfl, rfl, hctrlC, fun _ => rfl, fun h => by cases h.2 rfl⟩
          | none =>
            simp only [hregC, houtC]
            refine ⟨hneC, rfl, rfl, hctrlC, fun h => by rcases h with h | h <;> simp at h, fun _ => ?_⟩
            cases hgC : (sweepLExact (S.lStep op) false regs k i).goR with
            | true => rw [hactC (Or.inl hgC)]; exact Or.inl rfl
            | false =>
              rcases hquiC ⟨hgC, hbkC⟩ with h | ⟨hpos, h⟩ | h <;> rw [h]
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨hpos, rfl⟩)
              · exact Or.inl rfl
  -- Step 2: Final tick `t + 2 * W - 1 → t + 2 * W`!
  intro i
  have ht2W : t + 2 * W = (t + 1 + (2 * W - 2)) + 1 := by omega
  rw [ht2W]
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) ((t + 1 + (2 * W - 2)) + 1) =
      step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))
  rw [hstep]
  have hlast := hmid (2 * W - 2) (le_refl _)
  obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := hlast i
  have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).inp == .hash) = false := by
    cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).inp <;> simp_all
  have hleW : 2 * W - 2 - i.1 ≤ 2 * W - 2 := by omega
  have hreg_res : (sweepLExact (S.lStep op) false regs (2 * W - 2) i).reg = res.1 i := by
    unfold sweepLExact; simp [hleW]; rfl
  by_cases hi0 : i.1 = 0
  · have hsw0 : sweepLExact (S.lStep op) false regs (2 * W - 2) i =
        { reg := res.1 i, goR := false, back := some res.2 } := by
      unfold sweepLExact
      have hng : ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) := by omega
      have hbk : i.1 + (2 * W - 2) = 2 * W - 2 ∧ W - 1 ≤ 2 * W - 2 := by omega
      simp [hleW, hng, hbk, hi0]; rfl
    have heng0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng =
        .swL op false (some res.2) := by
      have h := hactC (Or.inr (by rw [hsw0]; simp))
      rwa [hsw0] at h
    have hL0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp = .hash := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact wall_left S X W _
    unfold step
    simp only [hCne, ite_false, heng0, hL0, beq_self_eq_true, ite_true, hctrlC hi0, hD, hregC, hreg_res, houtC]
    exact ⟨hneC, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  · have hpos : 0 < i.1 := by omega
    have hsw_none : (sweepLExact (S.lStep op) false regs (2 * W - 2) i).goR = false ∧
        (sweepLExact (S.lStep op) false regs (2 * W - 2) i).back = none := by
      unfold sweepLExact; exact ⟨by simp [show ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
        by simp [show ¬ (i.1 + (2 * W - 2) = 2 * W - 2 ∧ W - 1 ≤ 2 * W - 2) by omega]⟩
    have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp == .hash) = false := by
      have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
      rw [h1]; have := (hlast ⟨i.1 - 1, by omega⟩).1
      cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * W - 2))).inp <;> simp_all
    have hL_nogo : ∀ j : Fin W,
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swL _ g _ => g | _ => false) = false ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swL op true _ => some op | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
      intro j
      obtain ⟨_, _, _, _, ha, hq⟩ := hlast j
      have hg : (sweepLExact (S.lStep op) false regs (2 * W - 2) j).goR = false := by
        unfold sweepLExact; simp [show ¬ (j.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega]
      cases hb : (sweepLExact (S.lStep op) false regs (2 * W - 2) j).back with
      | some c => rw [ha (Or.inr (by simp [hb])), hg]; exact ⟨rfl, rfl, rfl, rfl⟩
      | none => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hR_noback :
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swL _ _ b => b | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none := by
      by_cases hiR : i.1 + 1 < W
      · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
        rw [h1]; obtain ⟨_, _, _, _, _, hq⟩ := hlast ⟨i.1 + 1, hiR⟩
        have hgb : (sweepLExact (S.lStep op) false regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).goR = false ∧
            (sweepLExact (S.lStep op) false regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).back = none := by
          unfold sweepLExact; exact ⟨by simp [show ¬ (i.1 + 1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
            by simp [show ¬ (i.1 + 1 + (2 * W - 2) = 2 * W - 2 ∧ W - 1 ≤ 2 * W - 2) by omega]⟩
        rcases hq hgb with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
      · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [h1, wall_right S X W _]; simp
    have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
    have hLng := hL_nogo ⟨i.1 - 1, by omega⟩
    unfold step; simp only [hCne, ite_false]
    rcases hquiC hsw_none with h | ⟨_, h⟩ | h <;> rw [h]
    · unfold stepQuiet
      simp only [hLne, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLng.2.1, hLng.2.2.1, hLng.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun h0 => absurd h0 hi0, fun _ => Or.inl h⟩
    · simp only [hLne, ite_false]; unfold stepQuiet
      simp only [hLne, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLng.2.1, hLng.2.2.1, hLng.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun h0 => absurd h0 hi0, fun _ => Or.inr h⟩
    · dsimp only; simp only [hLne, ite_false, hR_noback.1]
      rw [hLidx, hLng.1]
      exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun h0 => absurd h0 hi0, fun _ => Or.inl rfl⟩

/-- **Generic `wave` Lifting Lemma (`MacroCA.exec_wave`):**
From `ReadyAt S X t regs outs ctrl` (`2 ≤ W`), when `S.dispatch ctrl = .inr (.inr (.inl (op, nextC)))`,
and the synchronous radius-1 CA `(S.wStep op, S.wIsDone op)` finishes at tick `K` (`1 ≤ K`),
after **`2 * K + 2 * W + 1` ticks**, the tape is in `ReadyAt` with every cell `i` holding
`S.wCommit op (regs i) (syncRun (S.wStep op) (fun j => S.wInit op (regs j)) K i)` and `ctrl' = nextC`! -/
theorem exec_wave (S : MacroSpec) {W K : ℕ} (hW : 2 ≤ W) (hK : 1 ≤ K) (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl)
    (op : S.WOp) (nextC : S.Ctrl)
    (hR : ReadyAt S X t regs outs ctrl)
    (hD : S.dispatch ctrl = .inr (.inr (.inl (op, nextC))))
    (hBefore : ∀ k < K, S.wIsDone op (syncRun (S.wStep op) (fun j => S.wInit op (regs j)) k ⟨0, by omega⟩) = false)
    (hAt : S.wIsDone op (syncRun (S.wStep op) (fun j => S.wInit op (regs j)) K ⟨0, by omega⟩) = true) :
    let run := syncRun (S.wStep op) (fun j => S.wInit op (regs j))
    ReadyAt S X (t + (2 * K + 2 * W + 1)) (fun i => S.wCommit op (regs i) (run K i)) outs nextC := by
  intro run
  let wInitFn : Fin W → S.WCell := fun j => S.wInit op (regs j)
  let wEx (m : ℕ) (i : Fin W) : WaveCell S.WCell := waveExact (S.wStep op) wInitFn K m i
  have hwsim := wavefront_simulates_sync (S.wStep op) (S.wIsDone op) (K := K) hW wInitFn hBefore hAt
  -- Track exact cell state at `t + 1 + m` for `0 ≤ m ≤ 2 * K + 2 * W - 1`!
  have hmid : ∀ m ≤ 2 * K + 2 * W - 1, ∀ i : Fin W,
      let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m)
      c.inp ≠ .hash ∧
      c.out = outs i ∧
      (i.1 = 0 → c.ctrl = ctrl) ∧
      (m < i.1 → c.reg = regs i ∧ (c.eng = .idle ∨ (0 < i.1 ∧ c.eng = .boot))) ∧
      (i.1 ≤ m ∧ m ≤ 2 * K + 2 * W - 1 - i.1 → c.reg = regs i ∧ c.eng = .wav op (wEx m i)) ∧
      (2 * K + 2 * W - i.1 ≤ m → c.reg = S.wCommit op (regs i) (run K i) ∧ c.eng = .idle) := by
    intro m hm
    induction m with
    | zero =>
      intro i
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + 0) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t) := by
        simpa [ComputingMedium.compTraj, toMedium] using evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) t
      rw [hstep]
      obtain ⟨hne, hreg, hout, h0, hgt⟩ := hR i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp <;> simp_all
      by_cases hi0 : i.1 = 0
      · obtain ⟨hct, heng⟩ := h0 hi0
        unfold step
        simp only [hCne, ite_false, heng, hct, hD, hreg, hout]
        have hw0 : wEx 0 i = { mode := .active false, cur := S.wInit op (regs i), prev := S.wInit op (regs i) } := by
          change waveExact (S.wStep op) wInitFn K 0 i = _
          rw [← hwsim 0]
          simp [syncRun, waveInit, hi0, wInitFn]
        rw [hw0]
        exact ⟨hne, rfl, fun _ => rfl, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
      · have hpos : 0 < i.1 := by omega
        have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = false := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; have := (hR ⟨i.1 - 1, by omega⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) t).inp <;> simp_all
        have hR_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
          by_cases hiR : i.1 + 1 < W
          · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]; rcases (hR ⟨i.1 + 1, hiR⟩).2.2.2.2 (by dsimp only; omega) with h | h <;> simp [h]
          · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
            rw [h1, wall_right S X W t]; simp
        have hL_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swL op true _ => some op | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          by_cases hm : i.1 - 1 = 0
          · have := ((hR ⟨i.1 - 1, by omega⟩).2.2.2.1 hm).2; simp [this]
          · rcases (hR ⟨i.1 - 1, by omega⟩).2.2.2.2 (by dsimp only; omega) with h | h <;> simp [h]
        unfold step; simp only [hCne, ite_false]
        rcases hgt hpos with h | h <;> rw [h]
        · unfold stepQuiet; simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hout, fun h0 => absurd h0 hi0, fun _ => ⟨hreg, Or.inl h⟩, fun h => by omega, fun h => by omega⟩
        · simp only [hLne, ite_false]; unfold stepQuiet
          simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hout, fun h0 => absurd h0 hi0, fun _ => ⟨hreg, Or.inr ⟨hpos, h⟩⟩, fun h => by omega, fun h => by omega⟩
    | succ m ih =>
      intro i
      have ih' := ih (by omega)
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (m + 1)) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)) := by
        have ht' : t + 1 + (m + 1) = (t + 1 + m) + 1 := by omega
        rw [ht']
        simpa [ComputingMedium.compTraj, toMedium] using
          evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + m)
      rw [hstep]
      obtain ⟨hneC, houtC, hctrlC, hpreC, hactC, hpostC⟩ := ih' i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m)).inp <;> simp_all
      -- Helper: no cell has `.swR` or `.swL` at tick `t + 1 + m`!
      have hno_sw : ∀ j : Fin W,
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swL op true _ => some op | _ => none) = none ∧
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
        intro j
        obtain ⟨_, _, _, hp, ha, hpo⟩ := ih' j
        by_cases h1 : m < j.1
        · rcases (hp h1).2 with h | ⟨_, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · by_cases h2 : m ≤ 2 * K + 2 * W - 1 - j.1
          · rw [(ha ⟨by omega, h2⟩).2]; exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [(hpo (by omega)).2]; exact ⟨rfl, rfl, rfl, rfl⟩
      -- Helper: for any cell `j : Fin W` with `m ≤ 2 * K + 2 * W - 1 - j.1`, the virtual `WaveCell` equals `wEx m j`!
      have hvirt : ∀ j : Fin W, m ≤ 2 * K + 2 * W - 1 - j.1 →
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with
            | .wav _ w => some w
            | _ => let x := S.wInit op ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).reg
                   some { mode := .idle, cur := x, prev := x }) = some (wEx m j) := by
        intro j hj
        obtain ⟨_, _, _, hp, ha, _⟩ := ih' j
        by_cases h1 : m < j.1
        · obtain ⟨hrj, hej⟩ := hp h1
          have hw_idle : wEx m j = { mode := .idle, cur := S.wInit op (regs j), prev := S.wInit op (regs j) } := by
            unfold wEx waveExact; simp [h1, wInitFn]
          rw [hw_idle]
          rcases hej with h | ⟨_, h⟩ <;> rw [h, hrj]
        · rw [(ha ⟨by omega, hj⟩).2]
      -- Step relation of `wEx`:
      have hw_step : wEx (m + 1) i =
          syncStep (waveLocalStep (S.wStep op) (S.wIsDone op)) (wEx m) i := by
        dsimp only [wEx]
        rw [← hwsim (m + 1), syncRun_succ, hwsim m]
      -- Now split into 5 exhaustive regimes for `m + 1` relative to `i.1` and `2 * K + 2 * W - 1 - i.1`!
      by_cases h1 : m + 1 < i.1
      · -- Still pre-activation (`m + 1 < i`): `L` is also pre-activation (`m < i - 1`), so `L` is NOT in `.wav`!
        obtain ⟨hreg, heng⟩ := hpreC (by omega)
        have hpos : 0 < i.1 := by omega
        have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
        have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
          rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
        have hL_notwav : (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng with
            | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
          rcases ((ih' ⟨i.1 - 1, by omega⟩).2.2.2.1 (by omega)).2 with h | ⟨_, h⟩ <;> rw [h]
        have hLns := hno_sw ⟨i.1 - 1, by omega⟩
        have hRns : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
          by_cases hiR : i.1 + 1 < W
          · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
            rw [hRidx]; have := hno_sw ⟨i.1 + 1, hiR⟩; simp [this.2.1, this.2.2.2]
          · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
            rw [hRidx, wall_right S X W _]; simp
        unfold step; simp only [hCne, ite_false]
        rcases heng with h | ⟨_, h⟩ <;> rw [h]
        · unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
          rw [hLidx, hLns.1, hLns.2.2.1, hL_notwav]
          exact ⟨hneC, houtC, hctrlC, fun _ => ⟨hreg, Or.inl h⟩, fun h => by omega, fun h => by omega⟩
        · simp only [hLne, ite_false]; unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
          rw [hLidx, hLns.1, hLns.2.2.1, hL_notwav]
          exact ⟨hneC, houtC, hctrlC, fun _ => ⟨hreg, Or.inr ⟨hpos, h⟩⟩, fun h => by omega, fun h => by omega⟩
      · by_cases h2 : m + 1 = i.1
        · -- Activation tick! `m = i.1 - 1`, `L` is in `.wav op (wEx m (i-1))` with `mode = .start`!
          obtain ⟨hreg, heng⟩ := hpreC (by omega)
          have hpos : 0 < i.1 := by omega
          have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
            rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
          have hLeng : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng =
              .wav op (wEx m ⟨i.1 - 1, by omega⟩) :=
            ((ih' ⟨i.1 - 1, by omega⟩).2.2.2.2.1 ⟨by omega, by omega⟩).2
          have hLstart : (wEx m ⟨i.1 - 1, by omega⟩).mode = .active false := by
            unfold wEx waveExact
            have h1' : ¬ (m < i.1 - 1) := by omega
            have h2' : m ≤ 2 * K + (i.1 - 1) := by omega
            have h3' : m - (i.1 - 1) = 0 := by omega
            simp [h1', h2', h3']
          have hRns : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
            by_cases hiR : i.1 + 1 < W
            · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
              rw [hRidx]; have := hno_sw ⟨i.1 + 1, hiR⟩; simp [this.2.1, this.2.2.2]
            · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
              rw [hRidx, wall_right S X W _]; simp
          have hoptR : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
              else let xr := S.wInit op ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).reg
                   some { mode := .idle, cur := xr, prev := xr }) =
              (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) := by
            by_cases hiR : i.1 + 1 < W
            · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
              rw [hRidx]
              have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
                exact beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1
              have hRreg : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + m)).reg = regs ⟨i.1 + 1, hiR⟩ :=
                ((ih' ⟨i.1 + 1, hiR⟩).2.2.2.1 (by omega)).1
              have hRw : wEx m ⟨i.1 + 1, hiR⟩ = { mode := .idle, cur := S.wInit op (regs ⟨i.1 + 1, hiR⟩), prev := S.wInit op (regs ⟨i.1 + 1, hiR⟩) } := by
                unfold wEx waveExact; simp [show m < i.1 + 1 by omega, wInitFn]
              simp [hiR, hRne, hRreg, hRw]
            · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
              rw [hRidx, wall_right S X W _]; simp [hiR]
          have hwC : wEx m i = { mode := .idle, cur := S.wInit op (regs i), prev := S.wInit op (regs i) } := by
            unfold wEx waveExact; simp [show m < i.1 by omega, wInitFn]
          have hwc' : waveLocalStep (S.wStep op) (S.wIsDone op) (some (wEx m ⟨i.1 - 1, by omega⟩))
              { mode := .idle, cur := S.wInit op (regs i), prev := S.wInit op (regs i) }
              (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) = wEx (m + 1) i := by
            rw [hw_step]; unfold syncStep; simp [hpos, hwC]
          unfold step; simp only [hCne, ite_false]
          rcases heng with h | ⟨_, h⟩ <;> rw [h]
          · unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
            rw [hLidx, hLeng, hLstart, beq_self_eq_true]; dsimp only
            rw [hreg, hoptR, hwc']
            exact ⟨hneC, houtC, hctrlC, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
          · simp only [hLne, ite_false]; unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
            rw [hLidx, hLeng, hLstart, beq_self_eq_true]; dsimp only
            rw [hreg, hoptR, hwc']
            exact ⟨hneC, houtC, hctrlC, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · by_cases h3 : m + 1 ≤ 2 * K + 2 * W - 1 - i.1
          · -- Active interior tick (`i ≤ m`, `m + 1 ≤ 2*K + 2*W - 1 - i`): `wEx m i` is `.start` or `.freeze` (NOT `.doneBack`!)
            obtain ⟨hreg, heng⟩ := hactC ⟨by omega, by omega⟩
            have hnot_db : (wEx m i).mode ≠ .doneBack := by
              unfold wEx waveExact
              have h1' : ¬ (m < i.1) := by omega
              simp only [h1', ite_false]
              split_ifs <;> first | omega | decide
            have hdbF : ((wEx m i).mode == .doneBack) = false := beq_doneBack_false hnot_db
            have hoptL : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).eng with
                  | .wav _ wL => some wL
                  | _ => let x := S.wInit op ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).reg
                         some { mode := .idle, cur := x, prev := x }) =
                (if h : 0 < i.1 then some (wEx m ⟨i.1 - 1, by omega⟩) else none) := by
              by_cases hi0 : 0 < i.1
              · have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
                rw [hLidx]
                have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
                  exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
                simp only [hi0, dite_true, hLne, ite_false]
                exact hvirt ⟨i.1 - 1, by omega⟩ (by dsimp only; omega)
              · have hLidx : (i.1 : ℤ) + 1 - 1 = 0 := by omega
                rw [hLidx, wall_left S X W _]; simp [hi0]
            have hoptR : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with
                  | .wav _ wR => some wR
                  | _ => let x := S.wInit op ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).reg
                         some { mode := .idle, cur := x, prev := x }) =
                (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) := by
              by_cases hiR : i.1 + 1 < W
              · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
                rw [hRidx]
                have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
                  exact beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1
                simp only [hiR, dite_true, hRne, ite_false]
                exact hvirt ⟨i.1 + 1, hiR⟩ (by dsimp only; omega)
              · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
                rw [hRidx, wall_right S X W _]; simp [hiR]
            unfold step; simp only [hCne, ite_false, heng, hdbF]
            rw [hoptL, hoptR]
            have hwc' : waveLocalStep (S.wStep op) (S.wIsDone op)
                (if h : 0 < i.1 then some (wEx m ⟨i.1 - 1, by omega⟩) else none) (wEx m i)
                (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) = wEx (m + 1) i := by
              rw [hw_step]; rfl
            rw [hwc']
            exact ⟨hneC, houtC, hctrlC, fun h => by omega, fun _ => ⟨hreg, rfl⟩, fun h => by omega⟩
          · by_cases h4 : m + 1 = 2 * K + 2 * W - i.1
            · -- Exit tick for `i > 0`! `m = 2 * K + 2 * W - 1 - i.1`, so `wEx m i` has `.doneBack` and `cur = run K i`!
              have hpos : 0 < i.1 := by omega
              obtain ⟨hreg, heng⟩ := hactC ⟨by omega, by omega⟩
              have hdb_cur : (wEx m i).mode = .doneBack ∧ (wEx m i).cur = run K i := by
                unfold wEx waveExact
                have h1' : ¬ (m < i.1) := by omega
                have h2' : ¬ (m ≤ 2 * K + i.1) := by omega
                have h3' : ¬ (m + i.1 < 2 * K + 2 * W - 1) := by omega
                have h4' : m + i.1 = 2 * K + 2 * W - 1 := by omega
                simp [h1', h2', h3', h4', run, wInitFn]
              have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
                have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
                rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
              unfold step
              simp only [hCne, ite_false, heng, hdb_cur.1, beq_self_eq_true, ite_true, hLne, hreg, hdb_cur.2]
              exact ⟨hneC, houtC, fun h0 => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
            · -- Already exited (`2 * K + 2 * W - i ≤ m`, `0 < i`): `c.eng = .idle`, `L` is NOT in `.start`!
              have hpos : 0 < i.1 := by omega
              obtain ⟨hreg, heng⟩ := hpostC (by omega)
              have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
              have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
                rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
              have hL_notstart : (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng with
                  | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
                by_cases hmL : m ≤ 2 * K + 2 * W - 1 - (i.1 - 1)
                · rw [((ih' ⟨i.1 - 1, by omega⟩).2.2.2.2.1 ⟨by omega, hmL⟩).2]
                  have hns : (wEx m ⟨i.1 - 1, by omega⟩).mode ≠ .active false := by
                    unfold wEx waveExact
                    have h1' : ¬ (m < i.1 - 1) := by omega
                    have h2' : ¬ (m ≤ 2 * K + (i.1 - 1)) := by omega
                    simp only [h1', h2', ite_false]; split_ifs <;> decide
                  cases hm : (wEx m ⟨i.1 - 1, by omega⟩).mode with
                  | active b => cases b with | false => exact absurd hm hns | true => rfl
                  | _ => rfl
                · rw [((ih' ⟨i.1 - 1, by omega⟩).2.2.2.2.2 (by dsimp only; omega)).2]
              have hLns := hno_sw ⟨i.1 - 1, by omega⟩
              have hRns : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                    else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
                  (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                    else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
                by_cases hiR : i.1 + 1 < W
                · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
                  rw [hRidx]; have := hno_sw ⟨i.1 + 1, hiR⟩; simp [this.2.1, this.2.2.2]
                · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
                  rw [hRidx, wall_right S X W _]; simp
              unfold step; simp only [hCne, ite_false, heng]
              unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
              rw [hLidx, hLns.1, hLns.2.2.1, hL_notstart]
              exact ⟨hneC, houtC, fun h0 => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨hreg, heng⟩⟩
  -- Final tick: `t + 1 + (2 * K + 2 * W - 1) → t + (2 * K + 2 * W + 1)`!
  intro i
  have htFin : t + (2 * K + 2 * W + 1) = (t + 1 + (2 * K + 2 * W - 1)) + 1 := by omega
  rw [htFin]
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) ((t + 1 + (2 * K + 2 * W - 1)) + 1) =
      step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * K + 2 * W - 1)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))
  rw [hstep]
  have hlast := hmid (2 * K + 2 * W - 1) (le_refl _)
  obtain ⟨hneC, houtC, hctrlC, _, hactC, hpostC⟩ := hlast i
  have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = false := by
    cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).inp <;> simp_all
  by_cases hi0 : i.1 = 0
  · obtain ⟨hreg, heng⟩ := hactC ⟨by omega, by omega⟩
    have hdb0 : (wEx (2 * K + 2 * W - 1) i).mode = .doneBack ∧ (wEx (2 * K + 2 * W - 1) i).cur = run K i := by
      unfold wEx waveExact
      simp [hi0, show ¬ (2 * K + 2 * W - 1 ≤ 2 * K) by omega, run, wInitFn]
    have hL0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * K + 2 * W - 1))).inp = .hash := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact wall_left S X W _
    unfold step
    simp only [hCne, ite_false, heng, hdb0.1, beq_self_eq_true, ite_true, hL0, hctrlC hi0, hD, hreg, hdb0.2, houtC]
    exact ⟨hneC, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  · have hpos : 0 < i.1 := by omega
    obtain ⟨hreg, heng⟩ := hpostC (by omega)
    have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
    have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = false := by
      rw [hLidx]; have := (hlast ⟨i.1 - 1, by omega⟩).1
      cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).inp <;> simp_all
    have hL_quiet :
        (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swL op true _ => some op | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
      by_cases hm0 : i.1 - 1 = 0
      · rw [((hlast ⟨i.1 - 1, by omega⟩).2.2.2.2.1 ⟨by omega, by omega⟩).2]
        have hdbL : (wEx (2 * K + 2 * W - 1) ⟨i.1 - 1, by omega⟩).mode = .doneBack := by
          unfold wEx waveExact; simp [hm0, show ¬ (2 * K + 2 * W - 1 ≤ 2 * K) by omega]
        simp [hdbL]
      · rw [((hlast ⟨i.1 - 1, by omega⟩).2.2.2.2.2 (by dsimp only; omega)).2]; exact ⟨rfl, rfl, rfl⟩
    have hR_quiet :
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
      by_cases hiR : i.1 + 1 < W
      · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
        rw [hRidx, ((hlast ⟨i.1 + 1, hiR⟩).2.2.2.2.2 (by dsimp only; omega)).2]; simp
      · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [hRidx, wall_right S X W _]; simp
    unfold step; simp only [hCne, ite_false, heng]
    unfold stepQuiet; simp only [hLne, ite_false, hR_quiet.1, hR_quiet.2]
    rw [hLidx, hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2]
    exact ⟨hneC, hreg, houtC, fun h0 => absurd h0 hi0, fun _ => Or.inl heng⟩

/-- **Generic Output Commit / Result Lemma (`MacroCA.compResult_of_ready`):**
Whenever `ReadyAt S X t regs outs ctrl` has `∀ i : Fin W, outs i = boolToSym (outBits i)`,
`(toMedium S).compResult X (W + 1) t = some (List.ofFn fun i : Fin W => boolToSym (outBits i))`! -/
theorem compResult_of_ready (S : MacroSpec) {W : ℕ} (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outBits : Fin W → Bool) (ctrl : S.Ctrl)
    (hR : ReadyAt S X t regs (fun i => boolToSym (outBits i)) ctrl) :
    (toMedium S).compResult X (W + 1) t =
      some (List.ofFn fun i : Fin W => boolToSym (outBits i)) := by
  rw [ComputingMedium.compResult_eq_some_iff]
  have hsub : W + 1 - 1 = W := by omega
  refine ⟨?_, ?_⟩
  · intro i
    have hi := (hR ⟨i.1, by omega⟩).2.2.1
    change ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).out ≠ .star
    rw [hi]; exact boolToSym_ne_star _
  · apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      have hk : k < W := by simpa using hk2
      exact (hR ⟨k, hk⟩).2.2.1.symm

end MacroCA

end Gacs.Sec09.Interpreter
