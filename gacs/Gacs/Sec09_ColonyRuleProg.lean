import Gacs.Sec09.RuleSyntax
import Gacs.Sec09.BasicSim
import Gacs.ColonyProgram
import Gacs.Sec11_Parameters
import Gacs.MainTheorems
import Mathlib.Tactic

/-!
# Section 9 → Sections 11–19 Bridge: Concrete Colony Program in the Rule Language & Parameter Fit

Constructive bridge connecting Peter Gács's Section 9 Rule Language (`Gacs.Sec09.RuleSyntax`) and
Block Simulation (`Gacs.Sec09.BasicSim.Cond9_20`) to the unified concrete Colony Program
(`Gacs.ColonyProgram`) and the Section 11 Amplifier Parameter Hierarchy (`Gacs.Sec11.Params`,
`Gacs.MainTheorems.natParamsShift2`):

## Contents

1. **`FieldSlice` Bit-Layout Algebra & `LinCond` Combinators (§1):**
   - Exact read-after-write round-trip (`readNat_writeNat_self`) and disjoint-slice
     non-interference (`readNat_writeNat_disjoint`).
   - Verified linear-condition constructors (`leConstCond`, `geConstCond`, `eqConstConds`,
     `inClosedConds`) and `RuleStmt.desugar.length` lemmas.

2. **Concrete Bit-Packed `ColonyBitLayout` & Exact Encoding of `ColonyCellState` (§2):**
   - Explicit non-overlapping 36-field bit-layout `ColonyBitLayout` packing the control,
     geometry, synchronization, freezing, healing, finish, payload, and self-reference program
     tracks of `ColonyProgram.ColonyCellState` into a `BitString L.totalBits`.
   - Exact width formula `colonyStateBits Q U wUtil wPkt = 48 + Nat.clog 2 (5 * Q) + Nat.clog 2 U + 2 * wUtil + 4 * wPkt`
     and sharp `O(log U)` upper bound `colonyStateBits_le`.
   - Exact round-trip decoding lemmas for every single field of `encodeColonyCell` on valid
     `InRangeColonyState` cells (`read_encode_*`, `decode_encode_roundtrip`).

3. **Concrete Rule-Language Colony Program (`colonyRuleProg : RuleStmt`) & Semantic Correspondence (§3):**
   - Structured `RuleStmt` implementations of the core `ColonyProgram` rules:
     - `ruleBirthStmt` (Alg. 14.4: `Vac → Latent`, `Latent → Germ`),
     - `ruleCreateStmt` (Alg. 14.5: creator color copy & live `Creating_j ← ¬Adj_j`),
     - `ruleDieStmt` (Alg. 14.2: two-stage `Die` shared by `Purge`, `Decay`, `Adapt.kill`),
     - `ruleFreezePropStmt` (Alg. 14.17(2): repaired signed freezing-wave propagation & unfreezing),
     - `ruleFinishStmt` (Alg. 19.12: `Finish` cut, `Addr mod Q` via piecewise linear `LinTimeOp`,
       outer-germ/doomed killing, growth/germ promotion to `Member`, `Util ← Hold`, `Payload`),
     - `ruleMarchStmt` (Alg. 13.3: unfrozen live `Age ← Age + 1`),
     - `ruleSelfProgStmt` (Def. 9.14 / Remark 9.4: `Write-myRules` + `Write-param` loading the
       colony's own rule text & level-`k` parameter table into `progTrack`).
   - Exact semantic equivalence theorems showing that `evalElemRules env stmt.desugar r (encode s0)`
     matches `ColonyProgram.applyColonyRule` / `colonyStep` bit-for-bit on every core field!
   - Constant program-length theorem (`colonyRuleProg_desugar_length`): the desugared rule count
     `colonyProgLen` is an explicit constant completely independent of `Q`, `U`, `Δ`, `Cap`,
     and hierarchy level `k`.
   - Self-simulation fixpoint theorem (`colony_selfSim_fixpoint`) via `Sec09.myText_fixpoint`.

4. **Quantitative Verification of `Sec09.Cond9_20` & `Sec11.Params.lemma_11_6` at Every Level `k ≥ 1` (§4):**
   - Natural-number period `U'_nat R_nat k = R_nat ^ (k + 5) * k ^ 2` matching
     `(MainTheorems.natParamsShift2 R_nat hR).U' k` (`U'_nat_cast`).
   - **`colony_satisfies_cond9_20_all_levels`:** For any fixed interpreter constants
     `(c₁, c₂, CapUniv, interprCoe)` and `progLen = colonyProgLen`, there is an explicit
     `R_min ≥ 960` such that for EVERY `R_nat ≥ R_min` and EVERY level `k ≥ 1`,
     `Sec09.Cond9_20 c₁ c₂ CapUniv interprCoe colonyProgLen (Cap_cell k) (Cap_cell (k + 1)) (Q_nat R_nat k) (U'_nat R_nat k)`
     holds AND `colonyStateBits (Q_nat R_nat k) (U'_nat R_nat k) wUtil wPkt ≤ Cap_cell k`!
   - **`colony_satisfies_lemma_11_6_and_theorem_9_2_all_levels`:** Simultaneously discharges ALL
     inequalities `(11.10)–(11.17)` of `Sec11.Params.lemma_11_6`, `λ < 2`, `Sec09.Cond9_20`,
     `Cap_cell k ≤ p.Cap k`, AND the Theorem 9.2 word-packed colony time/space budget
     `3 * Q_k + interprCoe * (colonyProgLen + 1)^2 * (Cap_{k+1} / (w_k * Cap_k)) ≤ U'_k`
     at EVERY level `k ≥ 1`!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Gacs.Sec09.ColonyRuleProg

open Gacs Gacs.Sec04 Gacs.Sec09 Gacs.Sec11 Gacs.Sec12 Gacs.Sec13 Gacs.Sec14
  Gacs.Sec18 Gacs.Sec19 Gacs.ColonyProgram Gacs.MainTheorems

/-! ### 1. `FieldSlice` Bit-Layout Algebra & `LinCond` Combinators -/

section FieldSliceAlgebra

/-- Little-endian binary reconstruction: `∑_{i < n} (if testBit v i then 2^i else 0) = v % 2^n`. -/
lemma sum_testBit_two_pow (n v : ℕ) :
    (∑ i ∈ Finset.range n, if Nat.testBit v i then 2 ^ i else 0) = v % 2 ^ n := by
  induction n generalizing v with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h0 : (if Nat.testBit v 0 then 2 ^ 0 else 0) = v % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
    have hshift :
        (∑ i ∈ Finset.range m, if Nat.testBit v (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (∑ i ∈ Finset.range m, if Nat.testBit (v / 2) i then 2 ^ i else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hshift, h0, ih (v / 2)]
    have hmod : v % (2 * 2 ^ m) = v % 2 + 2 * ((v / 2) % 2 ^ m) := by
      have hdiv : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
      have hq : v / 2 = 2 ^ m * ((v / 2) / 2 ^ m) + (v / 2) % 2 ^ m :=
        (Nat.div_add_mod (v / 2) (2 ^ m)).symm
      have hrew : v = (v % 2 + 2 * ((v / 2) % 2 ^ m)) + (2 * 2 ^ m) * ((v / 2) / 2 ^ m) := by
        linarith
      have hlt : v % 2 + 2 * ((v / 2) % 2 ^ m) < 2 * 2 ^ m := by
        have h1 : v % 2 < 2 := Nat.mod_lt v (by norm_num)
        have h2 : (v / 2) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
        omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [pow_succ', hmod]
    omega

/-- **Read-after-write on the same slice (`readNat_writeNat_self`):**
Writing any `v < 2^F.len` into an in-bounds slice `F` (`F.start + F.len ≤ Cap`) reads back `v`
identically. -/
theorem readNat_writeNat_self {Cap : ℕ} (F : FieldSlice) (v : ℕ) (s : BitString Cap)
    (hfit : F.start + F.len ≤ Cap) (hv : v < 2 ^ F.len) :
    F.readNat (F.writeNat v s) = v := by
  unfold FieldSlice.readNat FieldSlice.writeNat
  have hsum :
      (∑ i ∈ Finset.range F.len,
        if h : F.start + i < Cap then
          if (if F.start ≤ F.start + i ∧ F.start + i < F.start + F.len then
                Nat.testBit v (F.start + i - F.start)
              else s ⟨F.start + i, h⟩) then 2 ^ i else 0
        else 0) =
      ∑ i ∈ Finset.range F.len, if Nat.testBit v i then 2 ^ i else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < F.len := Finset.mem_range.mp hi
    have hlt : F.start + i < Cap := by omega
    have hin : F.start ≤ F.start + i ∧ F.start + i < F.start + F.len := by omega
    simp [hlt, hin]
  rw [hsum, sum_testBit_two_pow, Nat.mod_eq_of_lt hv]

/-- Two `FieldSlice`s are disjoint when one ends at or before the other starts. -/
def slicesDisjoint (F₁ F₂ : FieldSlice) : Prop :=
  F₁.start + F₁.len ≤ F₂.start ∨ F₂.start + F₂.len ≤ F₁.start

theorem slicesDisjoint_symm {F₁ F₂ : FieldSlice} (h : slicesDisjoint F₁ F₂) :
    slicesDisjoint F₂ F₁ :=
  h.symm

/-- **Read-after-write on disjoint slices (`readNat_writeNat_disjoint`):**
Writing to slice `F₂` leaves `F₁.readNat` completely unchanged whenever `slicesDisjoint F₁ F₂`. -/
theorem readNat_writeNat_disjoint {Cap : ℕ} {F₁ F₂ : FieldSlice} (hdisj : slicesDisjoint F₁ F₂)
    (v : ℕ) (s : BitString Cap) :
    F₁.readNat (F₂.writeNat v s) = F₁.readNat s := by
  unfold FieldSlice.readNat
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < F₁.len := Finset.mem_range.mp hi
  by_cases hlt : F₁.start + i < Cap
  · simp only [hlt, ↓reduceDIte]
    have hout : F₁.start + i < F₂.start ∨ F₂.start + F₂.len ≤ F₁.start + i := by
      rcases hdisj with h | h <;> omega
    rw [FieldSlice.writeNat_outside F₂ v s (j := ⟨F₁.start + i, hlt⟩) hout]
  · simp [hlt]

/-- Linear condition `val(F^j) ≤ c`. -/
def leConstCond (j : NbOffset) (F : FieldSlice) (c : ℕ) : LinCond :=
  { terms := [(1, j, F)], bound := (c : ℤ) }

/-- Linear condition `c ≤ val(F^j)`. -/
def geConstCond (j : NbOffset) (F : FieldSlice) (c : ℕ) : LinCond :=
  { terms := [(-1, j, F)], bound := -(c : ℤ) }

/-- Linear condition list `val(F^j) = c` (`c ≤ val ≤ c`). -/
def eqConstConds (j : NbOffset) (F : FieldSlice) (c : ℕ) : List LinCond :=
  [geConstCond j F c, leConstCond j F c]

/-- Linear condition list `lo ≤ val(F^j) ∧ val(F^j) ≤ hi`. -/
def inClosedConds (j : NbOffset) (F : FieldSlice) (lo hi : ℕ) : List LinCond :=
  [geConstCond j F lo, leConstCond j F hi]

@[simp] theorem leConstCond_eval {Cap : ℕ} (j : NbOffset) (F : FieldSlice) (c : ℕ)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (leConstCond j F c).eval r = decide (F.readNat (j.select r) ≤ c) := by
  unfold leConstCond LinCond.eval
  simp

@[simp] theorem geConstCond_eval {Cap : ℕ} (j : NbOffset) (F : FieldSlice) (c : ℕ)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (geConstCond j F c).eval r = decide (c ≤ F.readNat (j.select r)) := by
  unfold geConstCond LinCond.eval
  simp

@[simp] theorem eqConstConds_eval {Cap : ℕ} (j : NbOffset) (F : FieldSlice) (c : ℕ)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (eqConstConds j F c).all (·.eval r) = decide (F.readNat (j.select r) = c) := by
  unfold eqConstConds
  simp only [List.all_cons, List.all_nil, Bool.and_true, geConstCond_eval, leConstCond_eval]
  by_cases h : F.readNat (j.select r) = c
  · simp [h]
  · by_cases h1 : c ≤ F.readNat (j.select r) <;> by_cases h2 : F.readNat (j.select r) ≤ c
    · omega
    · simp [h, h1, h2]
    · simp [h, h1, h2]
    · simp [h, h1, h2]

@[simp] theorem inClosedConds_eval {Cap : ℕ} (j : NbOffset) (F : FieldSlice) (lo hi : ℕ)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (inClosedConds j F lo hi).all (·.eval r) =
      decide (lo ≤ F.readNat (j.select r) ∧ F.readNat (j.select r) ≤ hi) := by
  unfold inClosedConds
  simp only [List.all_cons, List.all_nil, Bool.and_true, geConstCond_eval, leConstCond_eval]
  by_cases h1 : lo ≤ F.readNat (j.select r) <;> by_cases h2 : F.readNat (j.select r) ≤ hi <;>
    simp [h1, h2]

/-- Single unconditional elementary assignment `F ← rhs`. -/
def assignStmt (F : FieldSlice) (rhs : LinTimeOp) : RuleStmt :=
  .elem { conds := [], target := F, rhs := rhs }

@[simp] theorem assignStmt_eval {Cap : ℕ} (env : ParamEnv) (F : FieldSlice) (rhs : LinTimeOp)
    (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) :
    (assignStmt F rhs).eval env r acc = F.writeNat (rhs.eval env r) acc := by
  simp [assignStmt, RuleStmt.eval, ElemRule.apply]

@[simp] theorem assignStmt_desugar_length (F : FieldSlice) (rhs : LinTimeOp) :
    (assignStmt F rhs).desugar.length = 1 := by
  simp [assignStmt, RuleStmt.desugar]

@[simp] theorem desugar_guard_length (cs : List LinCond) (s : RuleStmt) :
    (RuleStmt.guard cs s).desugar.length = s.desugar.length := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_ite_length (c : LinCond) (tBr eBr : RuleStmt) :
    (RuleStmt.ite c tBr eBr).desugar.length = tBr.desugar.length + eBr.desugar.length := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_par_length (s₁ s₂ : RuleStmt) :
    (RuleStmt.par s₁ s₂).desugar.length = s₁.desugar.length + s₂.desugar.length := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_pfor_cons_length (s : RuleStmt) (rest : List RuleStmt) :
    (RuleStmt.pfor (s :: rest)).desugar.length =
      s.desugar.length + (RuleStmt.pfor rest).desugar.length := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_pfor_nil_length :
    (RuleStmt.pfor []).desugar.length = 0 := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_skip_length :
    RuleStmt.skip.desugar.length = 0 := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_writeMyRules_length (aF tF : FieldSlice) (Q a len : ℕ) :
    (RuleStmt.writeMyRules aF tF Q a len).desugar.length = 1 := by
  simp [RuleStmt.desugar]

@[simp] theorem desugar_writeParam_length (aF tF : FieldSlice) (Q a len idx : ℕ) :
    (RuleStmt.writeParam aF tF Q a len idx).desugar.length = 1 := by
  simp [RuleStmt.desugar]

end FieldSliceAlgebra

/-! ### 2. Concrete Bit-Packed `ColonyBitLayout` & Exact Encoding of `ColonyCellState` -/

section ColonyBitLayoutSection

/-- Encode `Color3` into `{0, 1, 2}` (2 bits). -/
def color3ToNat : Color3 → ℕ
  | .neg  => 0
  | .zero => 1
  | .pos  => 2

/-- Decode `{0, 1, 2}` back into `Color3`. -/
def natToColor3 : ℕ → Color3
  | 0 => .neg
  | 1 => .zero
  | _ => .pos

@[simp] theorem natToColor3_color3ToNat (c : Color3) : natToColor3 (color3ToNat c) = c := by
  cases c <;> rfl

theorem color3ToNat_lt_four (c : Color3) : color3ToNat c < 4 := by
  cases c <;> decide

/-- Encode `CellKind` into `{0, ..., 7}` (3 bits) via `CellKind.rank`. -/
def cellKindToNat (k : CellKind) : ℕ := k.rank.val

/-- Decode `{0, ..., 7}` back into `CellKind`. -/
def natToCellKind : ℕ → CellKind
  | 0 => .vac
  | 1 => .latent
  | 2 => .germ
  | 3 => .channelL
  | 4 => .channelR
  | 5 => .growthL
  | 6 => .growthR
  | _ => .member

@[simp] theorem natToCellKind_cellKindToNat (k : CellKind) :
    natToCellKind (cellKindToNat k) = k := by
  cases k <;> rfl

theorem cellKindToNat_lt_eight (k : CellKind) : cellKindToNat k < 8 := k.rank.isLt

theorem cellKindToNat_eq_zero_iff (k : CellKind) : cellKindToNat k = 0 ↔ k = .vac := by
  cases k <;> simp [cellKindToNat, CellKind.rank]

theorem cellKindToNat_eq_one_iff (k : CellKind) : cellKindToNat k = 1 ↔ k = .latent := by
  cases k <;> simp [cellKindToNat, CellKind.rank]

theorem cellKindToNat_le_one_iff (k : CellKind) : cellKindToNat k ≤ 1 ↔ k.isDead := by
  cases k <;> simp [cellKindToNat, CellKind.rank, CellKind.isDead]

theorem two_le_cellKindToNat_iff (k : CellKind) : 2 ≤ cellKindToNat k ↔ k.isLive := by
  cases k <;> simp [cellKindToNat, CellKind.rank, CellKind.isLive, CellKind.isDead]

/-- Encode `Bool` as `0` (`false`) or `1` (`true`) (1 bit). -/
def boolToNat : Bool → ℕ
  | false => 0
  | true  => 1

@[simp] theorem boolToNat_lt_two (b : Bool) : boolToNat b < 2 := by
  cases b <;> decide

@[simp] theorem boolToNat_eq_one_iff (b : Bool) : boolToNat b = 1 ↔ b = true := by
  cases b <;> simp [boolToNat]

@[simp] theorem boolToNat_eq_zero_iff (b : Bool) : boolToNat b = 0 ↔ b = false := by
  cases b <;> simp [boolToNat]

/-- **Concrete Bit-Packed Field Layout (`ColonyBitLayout`)** for a single colony-program cell,
laying out every core field of `ColonyProgram.ColonyCellState` contiguously with zero overlap.
Widths are parameterized by `(wAddr, wAge, wDepth, wUtil, wPkt)`. -/
structure ColonyBitLayout where
  wAddr  : ℕ
  wAge   : ℕ
  wDepth : ℕ
  wUtil  : ℕ
  wPkt   : ℕ
  deriving DecidableEq, Repr

namespace ColonyBitLayout

def fKind (_ : ColonyBitLayout) : FieldSlice := ⟨0, 3⟩
def fColor (_ : ColonyBitLayout) : FieldSlice := ⟨3, 2⟩
def fDoomed (_ : ColonyBitLayout) : FieldSlice := ⟨5, 1⟩
def fGrowingL (_ : ColonyBitLayout) : FieldSlice := ⟨6, 1⟩
def fGrowingR (_ : ColonyBitLayout) : FieldSlice := ⟨7, 1⟩
def fCreatingL (_ : ColonyBitLayout) : FieldSlice := ⟨8, 1⟩
def fCreatingR (_ : ColonyBitLayout) : FieldSlice := ⟨9, 1⟩
def fAdjL (_ : ColonyBitLayout) : FieldSlice := ⟨10, 1⟩
def fAdjR (_ : ColonyBitLayout) : FieldSlice := ⟨11, 1⟩
def fDying0 (_ : ColonyBitLayout) : FieldSlice := ⟨12, 1⟩
def fDyingNbL (_ : ColonyBitLayout) : FieldSlice := ⟨13, 1⟩
def fDyingNbR (_ : ColonyBitLayout) : FieldSlice := ⟨14, 1⟩
def fDecaying (_ : ColonyBitLayout) : FieldSlice := ⟨15, 1⟩
def fIntendedL (_ : ColonyBitLayout) : FieldSlice := ⟨16, 3⟩
def fIntendedR (_ : ColonyBitLayout) : FieldSlice := ⟨19, 3⟩
def fReceiving (_ : ColonyBitLayout) : FieldSlice := ⟨22, 1⟩
def fIsNew (_ : ColonyBitLayout) : FieldSlice := ⟨23, 1⟩
def fDoomedNbL (_ : ColonyBitLayout) : FieldSlice := ⟨24, 1⟩
def fDoomedNbR (_ : ColonyBitLayout) : FieldSlice := ⟨25, 1⟩
def fNewNbL (_ : ColonyBitLayout) : FieldSlice := ⟨26, 1⟩
def fNewNbR (_ : ColonyBitLayout) : FieldSlice := ⟨27, 1⟩
def fAdjColL (_ : ColonyBitLayout) : FieldSlice := ⟨28, 1⟩
def fAdjColR (_ : ColonyBitLayout) : FieldSlice := ⟨29, 1⟩
def fProgTrack (_ : ColonyBitLayout) : FieldSlice := ⟨30, 2⟩

def fAddr (L : ColonyBitLayout) : FieldSlice := ⟨32, L.wAddr⟩
def fAge (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr, L.wAge⟩
def fFrozen (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr + L.wAge, L.wDepth⟩
def fDepthL (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr + L.wAge + L.wDepth, L.wDepth⟩
def fDepthR (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr + L.wAge + 2 * L.wDepth, L.wDepth⟩
def fHealing (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr + L.wAge + 3 * L.wDepth, L.wDepth⟩
def fUtil (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr + L.wAge + 4 * L.wDepth, L.wUtil⟩
def fHoldUtil (L : ColonyBitLayout) : FieldSlice := ⟨32 + L.wAddr + L.wAge + 4 * L.wDepth + L.wUtil, L.wUtil⟩
def fPayToL (L : ColonyBitLayout) : FieldSlice :=
  ⟨32 + L.wAddr + L.wAge + 4 * L.wDepth + 2 * L.wUtil, L.wPkt⟩
def fPayToR (L : ColonyBitLayout) : FieldSlice :=
  ⟨32 + L.wAddr + L.wAge + 4 * L.wDepth + 2 * L.wUtil + L.wPkt, L.wPkt⟩
def fTempPayL (L : ColonyBitLayout) : FieldSlice :=
  ⟨32 + L.wAddr + L.wAge + 4 * L.wDepth + 2 * L.wUtil + 2 * L.wPkt, L.wPkt⟩
def fTempPayR (L : ColonyBitLayout) : FieldSlice :=
  ⟨32 + L.wAddr + L.wAge + 4 * L.wDepth + 2 * L.wUtil + 3 * L.wPkt, L.wPkt⟩

/-- Total bit width of the concrete colony cell layout. -/
def totalBits (L : ColonyBitLayout) : ℕ :=
  32 + L.wAddr + L.wAge + 4 * L.wDepth + 2 * L.wUtil + 4 * L.wPkt

end ColonyBitLayout

/-- Standard level-`(Q, U)` colony bit-layout (`wDepth = 4` suffices for all `Δ ≤ 5` since
`2 * Δ + 1 ≤ 11 < 16 = 2^4`, and `wAddr = Nat.clog 2 (5 * Q)` covers the full germ address
range `[-2Q, 3Q - 1]`). -/
def stdColonyLayout (Q U wUtil wPkt : ℕ) : ColonyBitLayout where
  wAddr  := Nat.clog 2 (5 * Q)
  wAge   := Nat.clog 2 U
  wDepth := 4
  wUtil  := wUtil
  wPkt   := wPkt

/-- Total bit-capacity `colonyStateBits Q U wUtil wPkt` of the standard colony cell layout. -/
def colonyStateBits (Q U wUtil wPkt : ℕ) : ℕ :=
  (stdColonyLayout Q U wUtil wPkt).totalBits

theorem colonyStateBits_eq (Q U wUtil wPkt : ℕ) :
    colonyStateBits Q U wUtil wPkt =
      48 + Nat.clog 2 (5 * Q) + Nat.clog 2 U + 2 * wUtil + 4 * wPkt := by
  unfold colonyStateBits stdColonyLayout ColonyBitLayout.totalBits
  dsimp only
  omega

/-- Elementary `Nat.clog 2` bound: `Nat.clog 2 (5 * Q) ≤ Nat.clog 2 Q + 3` for all `Q : ℕ`. -/
theorem clog_two_five_mul_le (Q : ℕ) :
    Nat.clog 2 (5 * Q) ≤ Nat.clog 2 Q + 3 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  have h1 : Q ≤ 2 ^ Nat.clog 2 Q := Nat.le_pow_clog (by norm_num : 1 < 2) Q
  rw [pow_add]
  have h8 : (5 : ℕ) ≤ 2 ^ 3 := by norm_num
  calc 5 * Q ≤ 2 ^ 3 * 2 ^ Nat.clog 2 Q := Nat.mul_le_mul h8 h1
    _ = 2 ^ Nat.clog 2 Q * 2 ^ 3 := Nat.mul_comm _ _

/-- **Sharp Logarithmic State-Capacity Bound (`colonyStateBits_le`):**
Whenever `Q ≤ U`, the concrete colony cell bit-width satisfies
`colonyStateBits Q U wUtil wPkt ≤ 2 * Nat.clog 2 U + (51 + 2 * wUtil + 4 * wPkt)`. -/
theorem colonyStateBits_le {Q U : ℕ} (hQU : Q ≤ U) (wUtil wPkt : ℕ) :
    colonyStateBits Q U wUtil wPkt ≤ 2 * Nat.clog 2 U + (51 + 2 * wUtil + 4 * wPkt) := by
  rw [colonyStateBits_eq]
  have h1 : Nat.clog 2 (5 * Q) ≤ Nat.clog 2 Q + 3 := clog_two_five_mul_le Q
  have h2 : Nat.clog 2 Q ≤ Nat.clog 2 U := Nat.clog_mono_right 2 hQU
  omega

/-- Range validity predicate ensuring all numeric fields of a `ColonyCellState` fit cleanly
inside `ColonyBitLayout L` with address bias `2 * Q` and freeze bias `Δ`. -/
structure InRangeColonyState {P R W MailInfo : Type*} {wUtil wPkt : ℕ}
    (L : ColonyBitLayout) (Q U Δ : ℕ)
    (s : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt))) : Prop where
  wUtil_eq  : L.wUtil = wUtil
  wPkt_eq   : L.wPkt = wPkt
  addr_lo   : -(2 * (Q : ℤ)) ≤ s.addr
  addr_hi   : s.addr < 3 * (Q : ℤ)
  addr_fit  : 5 * Q ≤ 2 ^ L.wAddr
  age_lt    : s.age < U
  age_fit   : U ≤ 2 ^ L.wAge
  frozen_lo : -(Δ : ℤ) ≤ s.frozen
  frozen_hi : s.frozen ≤ (Δ : ℤ)
  depth_fit : 2 * Δ + 2 ≤ 2 ^ L.wDepth
  depthL_lt : s.toExt.depth .left < 2 ^ L.wDepth
  depthR_lt : s.toExt.depth .right < 2 ^ L.wDepth
  heal_lt   : s.healing < 2 ^ L.wDepth

/-- Canonical bit-packed encoding of a `ColonyCellState` into `BitString L.totalBits`
(writing every core field into its disjoint `FieldSlice`, plus an optional 2-bit program track). -/
def encodeColonyCell {P R W MailInfo : Type*} {wUtil wPkt : ℕ}
    (L : ColonyBitLayout) (Q Δ progSym : ℕ)
    (s : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt))) :
    BitString L.totalBits :=
  let b0 : BitString L.totalBits := fun _ => false
  let b1 := L.fKind.writeNat (cellKindToNat s.kind) b0
  let b2 := L.fColor.writeNat (color3ToNat s.color) b1
  let b3 := L.fDoomed.writeNat (boolToNat s.doomed) b2
  let b4 := L.fGrowingL.writeNat (boolToNat (s.growing .left)) b3
  let b5 := L.fGrowingR.writeNat (boolToNat (s.growing .right)) b4
  let b6 := L.fCreatingL.writeNat (boolToNat (s.creating .left)) b5
  let b7 := L.fCreatingR.writeNat (boolToNat (s.creating .right)) b6
  let b8 := L.fAdjL.writeNat (boolToNat (s.adj.get .left)) b7
  let b9 := L.fAdjR.writeNat (boolToNat (s.adj.get .right)) b8
  let b10 := L.fDying0.writeNat (boolToNat s.dying0) b9
  let b11 := L.fDyingNbL.writeNat (boolToNat (s.cell14.dyingNb .left)) b10
  let b12 := L.fDyingNbR.writeNat (boolToNat (s.cell14.dyingNb .right)) b11
  let b13 := L.fDecaying.writeNat (boolToNat s.decaying) b12
  let b14 := L.fIntendedL.writeNat (cellKindToNat (s.cell14.intendedKind .left)) b13
  let b15 := L.fIntendedR.writeNat (cellKindToNat (s.cell14.intendedKind .right)) b14
  let b16 := L.fReceiving.writeNat (boolToNat s.receiving) b15
  let b17 := L.fIsNew.writeNat (boolToNat s.isNew) b16
  let b18 := L.fDoomedNbL.writeNat (boolToNat (s.doomedNb .left)) b17
  let b19 := L.fDoomedNbR.writeNat (boolToNat (s.doomedNb .right)) b18
  let b20 := L.fNewNbL.writeNat (boolToNat (s.newNb .left)) b19
  let b21 := L.fNewNbR.writeNat (boolToNat (s.newNb .right)) b20
  let b22 := L.fAdjColL.writeNat (boolToNat (s.adjCol .left)) b21
  let b23 := L.fAdjColR.writeNat (boolToNat (s.adjCol .right)) b22
  let b24 := L.fProgTrack.writeNat progSym b23
  let b25 := L.fAddr.writeNat (s.addr + 2 * (Q : ℤ)).toNat b24
  let b26 := L.fAge.writeNat s.age b25
  let b27 := L.fFrozen.writeNat (s.frozen + (Δ : ℤ)).toNat b26
  let b28 := L.fDepthL.writeNat (s.toExt.depth .left) b27
  let b29 := L.fDepthR.writeNat (s.toExt.depth .right) b28
  let b30 := L.fHealing.writeNat s.healing b29
  let b31 := L.fUtil.writeNat s.toBase.info.util.val b30
  let b32 := L.fHoldUtil.writeNat s.toBase.hold.util.val b31
  let b33 := L.fPayToL.writeNat (s.payloadToNb .left).val b32
  let b34 := L.fPayToR.writeNat (s.payloadToNb .right).val b33
  let b35 := L.fTempPayL.writeNat (s.tempPayloadToNb .left).val b34
  L.fTempPayR.writeNat (s.tempPayloadToNb .right).val b35

end ColonyBitLayoutSection

/-! #### Layout Disjointness Tactics & Exact Field Decoding Lemmas -/

local macro "layout_simp" : tactic =>
  `(tactic| simp only [ColonyBitLayout.totalBits, ColonyBitLayout.fKind, ColonyBitLayout.fColor,
    ColonyBitLayout.fDoomed, ColonyBitLayout.fGrowingL, ColonyBitLayout.fGrowingR,
    ColonyBitLayout.fCreatingL, ColonyBitLayout.fCreatingR, ColonyBitLayout.fAdjL,
    ColonyBitLayout.fAdjR, ColonyBitLayout.fDying0, ColonyBitLayout.fDyingNbL,
    ColonyBitLayout.fDyingNbR, ColonyBitLayout.fDecaying, ColonyBitLayout.fIntendedL,
    ColonyBitLayout.fIntendedR, ColonyBitLayout.fReceiving, ColonyBitLayout.fIsNew,
    ColonyBitLayout.fDoomedNbL, ColonyBitLayout.fDoomedNbR, ColonyBitLayout.fNewNbL,
    ColonyBitLayout.fNewNbR, ColonyBitLayout.fAdjColL, ColonyBitLayout.fAdjColR,
    ColonyBitLayout.fProgTrack, ColonyBitLayout.fAddr, ColonyBitLayout.fAge,
    ColonyBitLayout.fFrozen, ColonyBitLayout.fDepthL, ColonyBitLayout.fDepthR,
    ColonyBitLayout.fHealing, ColonyBitLayout.fUtil, ColonyBitLayout.fHoldUtil,
    ColonyBitLayout.fPayToL, ColonyBitLayout.fPayToR, ColonyBitLayout.fTempPayL,
    ColonyBitLayout.fTempPayR])

local macro "layout_omega" : tactic =>
  `(tactic| (layout_simp; omega))

local macro "peel_disjoint" : tactic =>
  `(tactic| focus (
    rw [readNat_writeNat_disjoint]
    first
    | (unfold slicesDisjoint; layout_omega)
    | (swap; unfold slicesDisjoint; layout_omega)))

local macro "peel_encode_field" hv:term : tactic =>
  `(tactic| (
    unfold encodeColonyCell
    dsimp only
    repeat peel_disjoint
    exact readNat_writeNat_self _ _ _ (by layout_omega) $hv))

local macro "peel_self_simple" : tactic =>
  `(tactic| focus (
    rw [readNat_writeNat_self]
    first
    | (layout_omega; layout_simp; first | omega | exact Nat.pos_of_ne_zero (by positivity))
    | (swap; layout_omega; swap; layout_simp; first | omega | exact Nat.pos_of_ne_zero (by positivity))))

section DecodeLemmas

variable {P R W MailInfo : Type*} {wUtil wPkt : ℕ}
variable (L : ColonyBitLayout) (Q Δ progSym : ℕ)
variable (s : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))

@[simp] theorem read_encode_kind :
    L.fKind.readNat (encodeColonyCell L Q Δ progSym s) = cellKindToNat s.kind := by
  peel_encode_field (cellKindToNat_lt_eight s.kind)

@[simp] theorem read_encode_color :
    L.fColor.readNat (encodeColonyCell L Q Δ progSym s) = color3ToNat s.color := by
  peel_encode_field (color3ToNat_lt_four s.color)

@[simp] theorem read_encode_doomed :
    L.fDoomed.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat s.doomed := by
  peel_encode_field (boolToNat_lt_two s.doomed)

@[simp] theorem read_encode_growingL :
    L.fGrowingL.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat (s.growing .left) := by
  peel_encode_field (boolToNat_lt_two (s.growing .left))

@[simp] theorem read_encode_growingR :
    L.fGrowingR.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat (s.growing .right) := by
  peel_encode_field (boolToNat_lt_two (s.growing .right))

@[simp] theorem read_encode_creatingL :
    L.fCreatingL.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat (s.creating .left) := by
  peel_encode_field (boolToNat_lt_two (s.creating .left))

@[simp] theorem read_encode_creatingR :
    L.fCreatingR.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat (s.creating .right) := by
  peel_encode_field (boolToNat_lt_two (s.creating .right))

@[simp] theorem read_encode_adjL :
    L.fAdjL.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat (s.adj.get .left) := by
  peel_encode_field (boolToNat_lt_two (s.adj.get .left))

@[simp] theorem read_encode_adjR :
    L.fAdjR.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat (s.adj.get .right) := by
  peel_encode_field (boolToNat_lt_two (s.adj.get .right))

@[simp] theorem read_encode_dying0 :
    L.fDying0.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat s.dying0 := by
  peel_encode_field (boolToNat_lt_two s.dying0)

@[simp] theorem read_encode_decaying :
    L.fDecaying.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat s.decaying := by
  peel_encode_field (boolToNat_lt_two s.decaying)

@[simp] theorem read_encode_receiving :
    L.fReceiving.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat s.receiving := by
  peel_encode_field (boolToNat_lt_two s.receiving)

@[simp] theorem read_encode_isNew :
    L.fIsNew.readNat (encodeColonyCell L Q Δ progSym s) = boolToNat s.isNew := by
  peel_encode_field (boolToNat_lt_two s.isNew)

theorem read_encode_progTrack (hp : progSym < 4) :
    L.fProgTrack.readNat (encodeColonyCell L Q Δ progSym s) = progSym := by
  peel_encode_field hp

theorem read_encode_addr {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fAddr.readNat (encodeColonyCell L Q Δ progSym s) = (s.addr + 2 * (Q : ℤ)).toNat := by
  have hv : (s.addr + 2 * (Q : ℤ)).toNat < 2 ^ L.wAddr := by
    have h1 := hr.addr_lo
    have h2 := hr.addr_hi
    have h3 := hr.addr_fit
    omega
  peel_encode_field hv

theorem read_encode_age {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fAge.readNat (encodeColonyCell L Q Δ progSym s) = s.age := by
  have hv : s.age < 2 ^ L.wAge := lt_of_lt_of_le hr.age_lt hr.age_fit
  peel_encode_field hv

theorem read_encode_frozen {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fFrozen.readNat (encodeColonyCell L Q Δ progSym s) = (s.frozen + (Δ : ℤ)).toNat := by
  have hv : (s.frozen + (Δ : ℤ)).toNat < 2 ^ L.wDepth := by
    have h1 := hr.frozen_lo
    have h2 := hr.frozen_hi
    have h3 := hr.depth_fit
    omega
  peel_encode_field hv

theorem read_encode_healing {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fHealing.readNat (encodeColonyCell L Q Δ progSym s) = s.healing := by
  peel_encode_field hr.heal_lt

theorem read_encode_util {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fUtil.readNat (encodeColonyCell L Q Δ progSym s) = s.toBase.info.util.val := by
  have hv : s.toBase.info.util.val < 2 ^ L.wUtil := by rw [hr.wUtil_eq]; exact s.toBase.info.util.isLt
  peel_encode_field hv

theorem read_encode_holdUtil {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fHoldUtil.readNat (encodeColonyCell L Q Δ progSym s) = s.toBase.hold.util.val := by
  have hv : s.toBase.hold.util.val < 2 ^ L.wUtil := by rw [hr.wUtil_eq]; exact s.toBase.hold.util.isLt
  peel_encode_field hv

theorem read_encode_payToL {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fPayToL.readNat (encodeColonyCell L Q Δ progSym s) = (s.payloadToNb .left).val := by
  have hv : (s.payloadToNb .left).val < 2 ^ L.wPkt := by rw [hr.wPkt_eq]; exact (s.payloadToNb .left).isLt
  peel_encode_field hv

theorem read_encode_payToR {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fPayToR.readNat (encodeColonyCell L Q Δ progSym s) = (s.payloadToNb .right).val := by
  have hv : (s.payloadToNb .right).val < 2 ^ L.wPkt := by rw [hr.wPkt_eq]; exact (s.payloadToNb .right).isLt
  peel_encode_field hv

theorem read_encode_tempPayL {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fTempPayL.readNat (encodeColonyCell L Q Δ progSym s) = (s.tempPayloadToNb .left).val := by
  have hv : (s.tempPayloadToNb .left).val < 2 ^ L.wPkt := by rw [hr.wPkt_eq]; exact (s.tempPayloadToNb .left).isLt
  peel_encode_field hv

theorem read_encode_tempPayR {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    L.fTempPayR.readNat (encodeColonyCell L Q Δ progSym s) = (s.tempPayloadToNb .right).val := by
  have hv : (s.tempPayloadToNb .right).val < 2 ^ L.wPkt := by rw [hr.wPkt_eq]; exact (s.tempPayloadToNb .right).isLt
  peel_encode_field hv

/-- Two bit-strings `b₁, b₂ : BitString L.totalBits` agree on ALL primary colony fields
(`kind`, `addr`, `age`, `color`, `doomed`, `growing`, `creating`, `dying0`, `decaying`,
`frozen`, `healing`, `receiving`, `isNew`, `util`, `payloadToNb`). -/
def CoreFieldsEq (L : ColonyBitLayout) (b₁ b₂ : BitString L.totalBits) : Prop :=
  L.fKind.readNat b₁ = L.fKind.readNat b₂ ∧
  L.fAddr.readNat b₁ = L.fAddr.readNat b₂ ∧
  L.fAge.readNat b₁ = L.fAge.readNat b₂ ∧
  L.fColor.readNat b₁ = L.fColor.readNat b₂ ∧
  L.fDoomed.readNat b₁ = L.fDoomed.readNat b₂ ∧
  L.fGrowingL.readNat b₁ = L.fGrowingL.readNat b₂ ∧
  L.fGrowingR.readNat b₁ = L.fGrowingR.readNat b₂ ∧
  L.fCreatingL.readNat b₁ = L.fCreatingL.readNat b₂ ∧
  L.fCreatingR.readNat b₁ = L.fCreatingR.readNat b₂ ∧
  L.fDying0.readNat b₁ = L.fDying0.readNat b₂ ∧
  L.fDecaying.readNat b₁ = L.fDecaying.readNat b₂ ∧
  L.fFrozen.readNat b₁ = L.fFrozen.readNat b₂ ∧
  L.fHealing.readNat b₁ = L.fHealing.readNat b₂ ∧
  L.fReceiving.readNat b₁ = L.fReceiving.readNat b₂ ∧
  L.fIsNew.readNat b₁ = L.fIsNew.readNat b₂ ∧
  L.fUtil.readNat b₁ = L.fUtil.readNat b₂ ∧
  L.fPayToL.readNat b₁ = L.fPayToL.readNat b₂ ∧
  L.fPayToR.readNat b₁ = L.fPayToR.readNat b₂

theorem CoreFieldsEq.refl (b : BitString L.totalBits) : CoreFieldsEq L b b := by
  repeat (first | exact rfl | constructor)

theorem CoreFieldsEq.trans {a b c : BitString L.totalBits}
    (h1 : CoreFieldsEq L a b) (h2 : CoreFieldsEq L b c) : CoreFieldsEq L a c := by
  rcases h1 with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩
  rcases h2 with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18⟩
  exact ⟨e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4, e5.trans f5, e6.trans f6,
    e7.trans f7, e8.trans f8, e9.trans f9, e10.trans f10, e11.trans f11, e12.trans f12,
    e13.trans f13, e14.trans f14, e15.trans f15, e16.trans f16, e17.trans f17, e18.trans f18⟩

/-- **Exact Bijective Decoding on Core Control Fields (`decode_encode_roundtrip`):**
Decodes `kind`, `addr`, `age`, `color`, `doomed`, `frozen`, `healing` directly from
`BitString L.totalBits` and proves exact round-trip on every `InRangeColonyState` cell. -/
theorem decode_encode_roundtrip {U : ℕ} (hr : InRangeColonyState L Q U Δ s) :
    natToCellKind (L.fKind.readNat (encodeColonyCell L Q Δ progSym s)) = s.kind ∧
    ((L.fAddr.readNat (encodeColonyCell L Q Δ progSym s) : ℤ) - 2 * (Q : ℤ)) = s.addr ∧
    L.fAge.readNat (encodeColonyCell L Q Δ progSym s) = s.age ∧
    natToColor3 (L.fColor.readNat (encodeColonyCell L Q Δ progSym s)) = s.color ∧
    decide (L.fDoomed.readNat (encodeColonyCell L Q Δ progSym s) = 1) = s.doomed ∧
    ((L.fFrozen.readNat (encodeColonyCell L Q Δ progSym s) : ℤ) - (Δ : ℤ)) = s.frozen ∧
    L.fHealing.readNat (encodeColonyCell L Q Δ progSym s) = s.healing := by
  refine ⟨by simp, ?_, read_encode_age L Q Δ progSym s hr, by simp, by simp, ?_,
    read_encode_healing L Q Δ progSym s hr⟩
  · rw [read_encode_addr L Q Δ progSym s hr]
    have hlo := hr.addr_lo; omega
  · rw [read_encode_frozen L Q Δ progSym s hr]
    have hlo := hr.frozen_lo; omega

end DecodeLemmas

/-! ### 3. Concrete Rule-Language Colony Program (`colonyRuleProg`) & Semantic Correspondence -/

section ColonyRuleProgram

/-- Helper `RuleStmt` implementing `ColonyCellState.killCell`: sets `Kind ← Latent (1)`,
clears `Doomed`, `Growing`, `Dying_0`, `Healing`, `Decaying` while preserving `Color` & `Creating`. -/
def killCellStmt (L : ColonyBitLayout) : RuleStmt :=
  .pfor [
    assignStmt L.fKind (.const 1),
    assignStmt L.fDoomed (.const 0),
    assignStmt L.fGrowingL (.const 0),
    assignStmt L.fGrowingR (.const 0),
    assignStmt L.fDying0 (.const 0),
    assignStmt L.fHealing (.const 0),
    assignStmt L.fDecaying (.const 0)
  ]

/-- **Algorithm 14.2 (`Die`) in the Rule Language (`ruleDieStmt`):**
If `Dying_0 = 1`, executes `killCellStmt`; otherwise sets `Dying_0 ← 1`. -/
def ruleDieStmt (L : ColonyBitLayout) : RuleStmt :=
  .ite (geConstCond .self L.fDying0 1)
    (killCellStmt L)
    (assignStmt L.fDying0 (.const 1))

/-- **Algorithm 14.4 (`Birth`) in the Rule Language (`ruleBirthStmt`):**
1. If `Kind = Vac` and both neighbors are `Vac`, sets `Kind ← Latent`, clears `Doomed` & `Growing`.
2. Else if `Kind = Latent` and both neighbors are dead (`Kind ≤ 1`), creates a `Germ` at
   `centerAddr Q` (encoded as `Q / 2 + 2 * Q`), `Age ← 0`, clearing `Doomed`, `Growing`, `Dying_0`,
   `Healing`, `Decaying`. -/
def ruleBirthStmt (L : ColonyBitLayout) (Q : ℕ) : RuleStmt :=
  .ite (leConstCond .self L.fKind 0)
    (.guard [leConstCond .left L.fKind 0, leConstCond .right L.fKind 0]
      (.pfor [
        assignStmt L.fKind (.const 1),
        assignStmt L.fDoomed (.const 0),
        assignStmt L.fGrowingL (.const 0),
        assignStmt L.fGrowingR (.const 0)
      ]))
    (.ite (leConstCond .self L.fKind 1)
      (.guard [leConstCond .left L.fKind 1, leConstCond .right L.fKind 1]
        (.pfor [
          assignStmt L.fKind (.const 2),
          assignStmt L.fAddr (.const (Q / 2 + 2 * Q)),
          assignStmt L.fAge (.const 0),
          assignStmt L.fDoomed (.const 0),
          assignStmt L.fGrowingL (.const 0),
          assignStmt L.fGrowingR (.const 0),
          assignStmt L.fDying0 (.const 0),
          assignStmt L.fHealing (.const 0),
          assignStmt L.fDecaying (.const 0)
        ]))
      .skip)

/-- **Algorithm 14.5 (`Create`) in the Rule Language (`ruleCreateStmt`):**
1. Vacant cell with a live left creator (`Kind_L ≥ 2 ∧ CreatingR_L = 1`) becomes `Latent`
   inheriting `Color_L`; else if live right creator (`Kind_R ≥ 2 ∧ CreatingL_R = 1`), becomes
   `Latent` inheriting `Color_R`.
2. Live cell (`Kind ≥ 2`) sets `Creating_j ← ¬Adj_j` for `j ∈ {left, right}`. -/
def ruleCreateStmt (L : ColonyBitLayout) : RuleStmt :=
  .ite (leConstCond .self L.fKind 0)
    (.par
      (.guard [geConstCond .right L.fKind 2, geConstCond .right L.fCreatingL 1]
        (.pfor [
          assignStmt L.fKind (.const 1),
          assignStmt L.fColor (.copy .right L.fColor),
          assignStmt L.fDoomed (.const 0),
          assignStmt L.fGrowingL (.const 0),
          assignStmt L.fGrowingR (.const 0)
        ]))
      (.guard [geConstCond .left L.fKind 2, geConstCond .left L.fCreatingR 1]
        (.pfor [
          assignStmt L.fKind (.const 1),
          assignStmt L.fColor (.copy .left L.fColor),
          assignStmt L.fDoomed (.const 0),
          assignStmt L.fGrowingL (.const 0),
          assignStmt L.fGrowingR (.const 0)
        ])))
    (.guard [geConstCond .self L.fKind 2]
      (.par
        (.ite (leConstCond .self L.fAdjL 0)
          (assignStmt L.fCreatingL (.const 1))
          (assignStmt L.fCreatingL (.const 0)))
        (.ite (leConstCond .self L.fAdjR 0)
          (assignStmt L.fCreatingR (.const 1))
          (assignStmt L.fCreatingR (.const 0)))))

/-- **Algorithm 14.17(2) (`Freeze` propagation & unfreezing, repaired signed guard) in the Rule
Language (`ruleFreezePropStmt`):**
Uses biased encoding `f_enc = frozen + Δ ∈ [0, 2Δ]`:
- Default: unfreeze (`f_enc ← Δ`, i.e. `frozen = 0`);
- Right propagation (`Δ + 1 ≤ fR_enc ≤ 2Δ - 1`): `f_enc ← fR_enc + 1`;
- Left propagation (`1 ≤ fL_enc ≤ Δ - 1`, higher priority matching `localFreezeVal`):
  `f_enc ← (fL_enc + 2Δ) % (2Δ + 1) = fL_enc - 1`. -/
def ruleFreezePropStmt (L : ColonyBitLayout) (Δ : ℕ) : RuleStmt :=
  .guard [geConstCond .self L.fKind 2]
    (.pfor [
      assignStmt L.fFrozen (.const Δ),
      .guard [geConstCond .right L.fFrozen (Δ + 1), leConstCond .right L.fFrozen (2 * Δ - 1)]
        (assignStmt L.fFrozen (.addConst .right L.fFrozen 1)),
      .guard [geConstCond .left L.fFrozen 1, leConstCond .left L.fFrozen (Δ - 1)]
        (assignStmt L.fFrozen (.addMod .left L.fFrozen (2 * Δ) (2 * Δ + 1)))
    ])

/-- **Algorithm 13.3 (`March` age increment) in the Rule Language (`ruleMarchStmt`):**
For any live (`Kind ≥ 2`), unfrozen (`f_enc = Δ`), pre-cut (`Age ≤ U - 2`) cell, increments
`Age ← Age + 1`. -/
def ruleMarchStmt (L : ColonyBitLayout) (U Δ : ℕ) : RuleStmt :=
  .guard ([geConstCond .self L.fKind 2, leConstCond .self L.fAge (U - 2)] ++
          eqConstConds .self L.fFrozen Δ)
    (assignStmt L.fAge (.addConst .self L.fAge 1))

/-- Piecewise-linear `Addr ← (Addr mod Q)` update on biased `addr_enc = Addr + 2Q ∈ [0, 5Q)`
using ONLY `LinCond` + `LinTimeOp.addConst`/`copy`/`addMod` (Algorithm 19.12). -/
def finishAddrModStmt (L : ColonyBitLayout) (Q : ℕ) : RuleStmt :=
  .pfor [
    .guard (inRangeConds L.fAddr 0 Q)
      (assignStmt L.fAddr (.addConst .self L.fAddr (2 * Q))),
    .guard (inRangeConds L.fAddr Q (2 * Q))
      (assignStmt L.fAddr (.addConst .self L.fAddr Q)),
    .guard (inRangeConds L.fAddr (2 * Q) (3 * Q))
      (assignStmt L.fAddr (.copy .self L.fAddr)),
    .guard (inRangeConds L.fAddr (3 * Q) (4 * Q))
      (assignStmt L.fAddr (.addMod .self L.fAddr (4 * Q) (5 * Q))),
    .guard (inRangeConds L.fAddr (4 * Q) (5 * Q))
      (assignStmt L.fAddr (.addMod .self L.fAddr (3 * Q) (5 * Q)))
  ]

/-- Surviving-cell update of Algorithm 19.12 (`Finish`). -/
def finishSurviveStmt (L : ColonyBitLayout) (Q : ℕ) : RuleStmt :=
  .pfor [
    assignStmt L.fIsNew (.const 0),
    .guard (eqConstConds .self L.fKind 2)
      (.par (assignStmt L.fKind (.const 7)) (assignStmt L.fIsNew (.const 1))),
    .guard (inClosedConds .self L.fKind 5 6)
      (.par (assignStmt L.fKind (.const 7)) (assignStmt L.fIsNew (.const 1))),
    finishAddrModStmt L Q,
    assignStmt L.fAge (.const 0),
    assignStmt L.fUtil (.copy .self L.fHoldUtil),
    assignStmt L.fReceiving (.const 1),
    assignStmt L.fPayToL (.copy .self L.fTempPayL),
    assignStmt L.fPayToR (.copy .self L.fTempPayR)
  ]

/-- **Algorithm 19.12 (`Finish`) in the Rule Language (`ruleFinishStmt`):**
At `Age = U - 1` (live, unfrozen):
- Kills to `Latent` if `Doomed = 1` or outer `Germ` (`Kind = 2` with `addr_enc < 2Q` or `addr_enc ≥ 3Q`);
- Otherwise executes `finishSurviveStmt` (`Addr ← Addr mod Q`, `Age ← 0`, `Util ← Hold`,
  `Receiving ← true`, `Payload ← TempPayload`, and promotes `Germ`/`Growth` to `Member`). -/
def ruleFinishStmt (L : ColonyBitLayout) (Q U Δ : ℕ) : RuleStmt :=
  .guard ([geConstCond .self L.fKind 2] ++
          eqConstConds .self L.fFrozen Δ ++
          eqConstConds .self L.fAge (U - 1))
    (.ite (geConstCond .self L.fDoomed 1)
      (killCellStmt L)
      (.pfor [
        finishSurviveStmt L Q,
        .guard (eqConstConds .self L.fKind 2 ++ [leConstCond .self L.fAddr (2 * Q - 1)])
          (killCellStmt L),
        .guard (eqConstConds .self L.fKind 2 ++ [geConstCond .self L.fAddr (3 * Q)])
          (killCellStmt L)
      ]))

/-- **Self-Referential Program & Parameter Loader (Definition 9.14, Remark 9.4):**
Writes `My-rules` into `L.fProgTrack` across inner addresses `[0, progLen)` (biased `[2Q, 2Q + progLen)`)
and writes `Param_0` (the level-`k` parameter table) across `[progLen, progLen + paramLen)`. -/
def ruleSelfProgStmt (L : ColonyBitLayout) (Q progLen paramLen : ℕ) : RuleStmt :=
  .par
    (.writeMyRules L.fAddr L.fProgTrack (5 * Q) (2 * Q) progLen)
    (.writeParam L.fAddr L.fProgTrack (5 * Q) (2 * Q + progLen) paramLen 0)

/-- **Unified Structured Colony Rule Program (`colonyRuleProg`):**
Top-level `RuleStmt` combining the vacant-cell (`Create` > `Birth`), latent-cell (`Birth`),
live-cell (`Decay`/`Die`, `Freeze` propagation, `Finish`, `March`, `Create` flags), and
self-referential program/parameter loader (`Write-myRules` + `Write-param`) into ONE concrete
Rule Language program whose desugared size is a fixed level-independent constant! -/
def colonyRuleProg (L : ColonyBitLayout) (Q U Δ progLen paramLen : ℕ) : RuleStmt :=
  .par
    (.ite (leConstCond .self L.fKind 0)
      (.par
        (ruleBirthStmt L Q)
        (ruleCreateStmt L))
      (.ite (leConstCond .self L.fKind 1)
        (ruleBirthStmt L Q)
        (.pfor [
          ruleCreateStmt L,
          ruleMarchStmt L U Δ,
          ruleFinishStmt L Q U Δ,
          ruleFreezePropStmt L Δ,
          .guard [geConstCond .self L.fDecaying 1] (ruleDieStmt L)
        ])))
    (ruleSelfProgStmt L Q progLen paramLen)

/-- Exact closed-form count of desugared `ElemRule`s in `colonyRuleProg`, completely independent
of `L`, `Q`, `U`, `Δ`, `progLen`, `paramLen`, and amplifier level `k`. -/
theorem colonyRuleProg_desugar_length_val (L : ColonyBitLayout) (Q U Δ progLen paramLen : ℕ) :
    (colonyRuleProg L Q U Δ progLen paramLen).desugar.length = 104 := by
  simp only [colonyRuleProg, ruleBirthStmt, ruleCreateStmt, ruleMarchStmt,
    ruleFinishStmt, finishSurviveStmt, finishAddrModStmt, killCellStmt, ruleFreezePropStmt,
    ruleDieStmt, ruleSelfProgStmt, desugar_par_length, desugar_ite_length, desugar_guard_length,
    desugar_pfor_cons_length, desugar_pfor_nil_length, desugar_skip_length,
    desugar_writeMyRules_length, desugar_writeParam_length, assignStmt_desugar_length]

/-- **Explicit Level-Independent Program Length (`colonyProgLen`):** -/
def colonyProgLen : ℕ :=
  (colonyRuleProg (stdColonyLayout 1 2 1 1) 1 2 5 1 1).desugar.length

theorem colonyProgLen_eq : colonyProgLen = 104 :=
  colonyRuleProg_desugar_length_val _ _ _ _ _ _

theorem colonyProgLen_pos : 0 < colonyProgLen := by
  rw [colonyProgLen_eq]; omega

/-- **Constant Program-Size Theorem (`colonyRuleProg_desugar_length`):**
For EVERY bit layout `L` and EVERY parameter tuple `(Q, U, Δ, progLen, paramLen)`,
`(colonyRuleProg L Q U Δ progLen paramLen).desugar.length = colonyProgLen`! -/
theorem colonyRuleProg_desugar_length (L : ColonyBitLayout) (Q U Δ progLen paramLen : ℕ) :
    (colonyRuleProg L Q U Δ progLen paramLen).desugar.length = colonyProgLen := by
  rw [colonyRuleProg_desugar_length_val, colonyProgLen_eq]

/-- **Desugaring Soundness for the Colony Rule Program (`colonyRuleProg_desugar_equiv`):**
Evaluating the flat list of `colonyProgLen` elementary rules produced by `colonyRuleProg.desugar`
is identically equal to `colonyRuleProg.eval` on every neighborhood triple and state! -/
theorem colonyRuleProg_desugar_equiv (L : ColonyBitLayout) (Q U Δ progLen paramLen : ℕ)
    (env : ParamEnv)
    (r : BitString L.totalBits × BitString L.totalBits × BitString L.totalBits)
    (acc : BitString L.totalBits) :
    evalElemRules env (colonyRuleProg L Q U Δ progLen paramLen).desugar r acc =
      (colonyRuleProg L Q U Δ progLen paramLen).eval env r acc :=
  RuleStmt.desugar_equiv env _ r acc

/-! #### Exact Semantic Correspondence Theorems (`RuleStmt` ↔ `ColonyProgram`) -/

section SemanticEquivalence

variable {P R W MailInfo : Type*} {wUtil wPkt : ℕ}
variable (L : ColonyBitLayout) (prm : ColonyProgramParams P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
variable (env : ParamEnv)

/-- **Exact Semantic Correspondence — `killCellStmt` ↔ `ColonyCellState.killCell`:** -/
theorem killCellStmt_equiv {Q U Δ progSym : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q U Δ s0) :
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (killCellStmt L).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym s0.killCell) := by
  intro r
  rw [RuleStmt.desugar_equiv]
  have h0k : InRangeColonyState L Q U Δ s0.killCell :=
    { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
      addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
      age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
      depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
      heal_lt := Nat.pos_of_ne_zero (by positivity) }
  unfold CoreFieldsEq killCellStmt
  simp only [RuleStmt.eval, List.foldl_cons, List.foldl_nil, assignStmt_eval, LinTimeOp.eval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [read_encode_addr L Q Δ progSym s0.killCell h0k]
    try rw [read_encode_age L Q Δ progSym s0.killCell h0k]
    try rw [read_encode_frozen L Q Δ progSym s0.killCell h0k]
    try rw [read_encode_healing L Q Δ progSym s0.killCell h0k]
    try rw [read_encode_util L Q Δ progSym s0.killCell h0k]
    try rw [read_encode_payToL L Q Δ progSym s0.killCell h0k]
    try rw [read_encode_payToR L Q Δ progSym s0.killCell h0k]
    repeat peel_disjoint
    try peel_self_simple
    try rw [read_encode_addr L Q Δ progSym s0 h0]
    try rw [read_encode_age L Q Δ progSym s0 h0]
    try rw [read_encode_frozen L Q Δ progSym s0 h0]
    try rw [read_encode_util L Q Δ progSym s0 h0]
    try rw [read_encode_payToL L Q Δ progSym s0 h0]
    try rw [read_encode_payToR L Q Δ progSym s0 h0]
    simp [ColonyCellState.killCell, cellKindToNat, CellKind.rank, boolToNat]

/-- **Exact Semantic Correspondence — Algorithm 14.2 (`ruleDieStmt` ↔ `ColonyCellState.dieCell`):**
Matches `ColonyProgram`'s two-phase `Die` (shared by `Purge`, `Decay`, `Adapt.kill`) on every
encoded field! -/
theorem ruleDieStmt_equiv {Q U Δ progSym : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q U Δ s0) :
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (ruleDieStmt L).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym s0.dieCell) := by
  intro r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleDieStmt ColonyCellState.dieCell
  simp only [RuleStmt.eval, geConstCond_eval, NbOffset.select, read_encode_dying0]
  cases hd : s0.dying0
  · simp only [boolToNat, show ¬ (1 ≤ (0 : ℕ)) by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte, assignStmt_eval, LinTimeOp.eval]
    set s0' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
      { s0 with cell14 := { s0.cell14 with dying0 := true } }
    have h0' : InRangeColonyState L Q U Δ s0' :=
      { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
        addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
        age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
        depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
        heal_lt := h0.heal_lt }
    unfold CoreFieldsEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try rw [read_encode_addr L Q Δ progSym s0' h0']
      try rw [read_encode_age L Q Δ progSym s0' h0']
      try rw [read_encode_frozen L Q Δ progSym s0' h0']
      try rw [read_encode_healing L Q Δ progSym s0' h0']
      try rw [read_encode_util L Q Δ progSym s0' h0']
      try rw [read_encode_payToL L Q Δ progSym s0' h0']
      try rw [read_encode_payToR L Q Δ progSym s0' h0']
      repeat peel_disjoint
      try peel_self_simple
      try rw [read_encode_addr L Q Δ progSym s0 h0]
      try rw [read_encode_age L Q Δ progSym s0 h0]
      try rw [read_encode_frozen L Q Δ progSym s0 h0]
      try rw [read_encode_healing L Q Δ progSym s0 h0]
      try rw [read_encode_util L Q Δ progSym s0 h0]
      try rw [read_encode_payToL L Q Δ progSym s0 h0]
      try rw [read_encode_payToR L Q Δ progSym s0 h0]
      try simp [s0', boolToNat]
  · simp only [boolToNat, le_refl, decide_true, ↓reduceIte]
    simpa [RuleStmt.desugar_equiv] using killCellStmt_equiv L env sL s0 sR h0

/-- **Exact Semantic Correspondence — Algorithm 14.4 (`ruleBirthStmt` ↔ `applyColonyRule .birth`):**
For EVERY valid neighborhood `(sL, s0, sR)`, evaluating the desugared `ruleBirthStmt` matches
`ColonyProgram.applyColonyRule prm .birth sL s0 sR` on every core field! -/
theorem ruleBirthStmt_equiv {U Δ progSym : ℕ} (hU : 0 < U)
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L prm.ctx.cfg.Q U Δ s0) :
    let Q := prm.ctx.cfg.Q
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (ruleBirthStmt L Q).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym (applyColonyRule prm .birth sL s0 sR)) := by
  intro Q r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleBirthStmt applyColonyRule
  dsimp only
  simp only [RuleStmt.eval, leConstCond_eval, NbOffset.select, read_encode_kind,
    List.all_cons, List.all_nil, Bool.and_true]
  by_cases hvac : s0.kind = .vac
  · have hk0 : cellKindToNat s0.kind = 0 := (cellKindToNat_eq_zero_iff _).mpr hvac
    simp only [hk0, le_refl, decide_true, ↓reduceIte]
    by_cases hLR : sL.kind = .vac ∧ sR.kind = .vac
    · have hkL : cellKindToNat sL.kind = 0 := (cellKindToNat_eq_zero_iff _).mpr hLR.1
      have hkR : cellKindToNat sR.kind = 0 := (cellKindToNat_eq_zero_iff _).mpr hLR.2
      simp only [hkL, hkR, le_refl, decide_true, Bool.and_self, ↓reduceIte]
      simp only [hvac, hLR, and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
        assignStmt_eval, LinTimeOp.eval]
      set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
        { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
            base := { s0.cell14.ext.base with
              kind := .latent
              doomed := false
              growing := fun _ => false } } } }
      have h' : InRangeColonyState L Q U Δ s' :=
        { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
          addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
          age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
          depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
          heal_lt := h0.heal_lt }
      unfold CoreFieldsEq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        try rw [read_encode_addr L Q Δ progSym s' h']
        try rw [read_encode_age L Q Δ progSym s' h']
        try rw [read_encode_frozen L Q Δ progSym s' h']
        try rw [read_encode_healing L Q Δ progSym s' h']
        try rw [read_encode_util L Q Δ progSym s' h']
        try rw [read_encode_payToL L Q Δ progSym s' h']
        try rw [read_encode_payToR L Q Δ progSym s' h']
        repeat peel_disjoint
        try peel_self_simple
        try rw [read_encode_addr L Q Δ progSym s0 h0]
        try rw [read_encode_age L Q Δ progSym s0 h0]
        try rw [read_encode_frozen L Q Δ progSym s0 h0]
        try rw [read_encode_healing L Q Δ progSym s0 h0]
        try rw [read_encode_util L Q Δ progSym s0 h0]
        try rw [read_encode_payToL L Q Δ progSym s0 h0]
        try rw [read_encode_payToR L Q Δ progSym s0 h0]
        try simp [s', cellKindToNat, CellKind.rank, boolToNat]
    · have hcond : (decide (cellKindToNat sL.kind ≤ 0) && decide (cellKindToNat sR.kind ≤ 0)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra h
        push Not at h
        exact hLR ⟨(cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h.1),
                   (cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h.2)⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hvac, hLR, and_false]
      exact CoreFieldsEq.refl L _
  · have hnot0 : ¬ cellKindToNat s0.kind ≤ 0 := by
      intro h; exact hvac ((cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h))
    simp only [hnot0, decide_false, Bool.false_eq_true, ↓reduceIte, hvac, false_and]
    by_cases hlat : s0.kind = .latent
    · have hk1 : cellKindToNat s0.kind = 1 := (cellKindToNat_eq_one_iff _).mpr hlat
      simp only [hk1, le_refl, decide_true, ↓reduceIte]
      simp only [hlat, true_and]
      by_cases hdead : sL.isDead ∧ sR.isDead
      · have hdL : cellKindToNat sL.kind ≤ 1 := (cellKindToNat_le_one_iff _).mpr hdead.1
        have hdR : cellKindToNat sR.kind ≤ 1 := (cellKindToNat_le_one_iff _).mpr hdead.2
        simp only [hdL, hdR, decide_true, Bool.and_self, ↓reduceIte]
        simp only [hdead, and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
          assignStmt_eval, LinTimeOp.eval]
        set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
          { s0 with
            cell14 :=
              { s0.cell14 with
                ext :=
                  { s0.cell14.ext with
                    base :=
                      { s0.cell14.ext.base with
                        kind := .germ
                        addr := centerAddr Q
                        age := 0
                        doomed := false
                        growing := fun _ => false } }
                dying0 := false
                healing := 0
                decaying := false } }
        have hQpos : 0 < Q := by have := prm.ctx.cfg.hQ; omega
        have hcenter_eq : (centerAddr Q + 2 * (Q : ℤ)).toNat = Q / 2 + 2 * Q := by
          unfold centerAddr; omega
        have hcenter_lt : Q / 2 + 2 * Q < 2 ^ L.wAddr := by
          have := h0.addr_fit; omega
        have h' : InRangeColonyState L Q U Δ s' :=
          { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq,
            addr_lo := by change -(2 * (Q : ℤ)) ≤ centerAddr Q; unfold centerAddr; omega,
            addr_hi := by change centerAddr Q < 3 * (Q : ℤ); unfold centerAddr; omega,
            addr_fit := h0.addr_fit, age_lt := hU, age_fit := h0.age_fit,
            frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi, depth_fit := h0.depth_fit,
            depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
            heal_lt := Nat.pos_of_ne_zero (by positivity) }
        unfold CoreFieldsEq
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          try rw [read_encode_addr L Q Δ progSym s' h']
          try rw [read_encode_age L Q Δ progSym s' h']
          try rw [read_encode_frozen L Q Δ progSym s' h']
          try rw [read_encode_healing L Q Δ progSym s' h']
          try rw [read_encode_util L Q Δ progSym s' h']
          try rw [read_encode_payToL L Q Δ progSym s' h']
          try rw [read_encode_payToR L Q Δ progSym s' h']
          repeat peel_disjoint
          try peel_self_simple
          try rw [read_encode_frozen L Q Δ progSym s0 h0]
          try rw [read_encode_util L Q Δ progSym s0 h0]
          try rw [read_encode_payToL L Q Δ progSym s0 h0]
          try rw [read_encode_payToR L Q Δ progSym s0 h0]
          try simp [s', cellKindToNat, CellKind.rank, boolToNat, hcenter_eq]
      · have hcond : (decide (cellKindToNat sL.kind ≤ 1) && decide (cellKindToNat sR.kind ≤ 1)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_contra h; push Not at h
          exact hdead ⟨(cellKindToNat_le_one_iff _).mp h.1, (cellKindToNat_le_one_iff _).mp h.2⟩
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hdead]
        exact CoreFieldsEq.refl L _
    · have hnot1 : ¬ cellKindToNat s0.kind ≤ 1 := by
        intro h
        have hdead := (cellKindToNat_le_one_iff _).mp h
        cases hk : s0.kind <;> simp [hk, CellKind.isDead] at hdead hvac hlat
      simp only [hnot1, decide_false, Bool.false_eq_true, ↓reduceIte, hlat, false_and]
      exact CoreFieldsEq.refl L _

/-- **Exact Semantic Correspondence — Algorithm 14.5 (`ruleCreateStmt` ↔ `applyColonyRule .create`):**
Matches `ColonyProgram.applyColonyRule prm .create sL s0 sR` on EVERY valid neighborhood
(vacant left/right creator with exact `createNeighborColor`, live `Creating_j ← ¬Adj_j`, and
latent no-op)! -/
theorem ruleCreateStmt_equiv {Q U Δ progSym : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q U Δ s0) :
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (ruleCreateStmt L).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym (applyColonyRule prm .create sL s0 sR)) := by
  intro r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleCreateStmt applyColonyRule createNeighborColor
  dsimp only
  simp only [RuleStmt.eval, leConstCond_eval, geConstCond_eval, NbOffset.select,
    read_encode_kind, read_encode_creatingL, read_encode_creatingR, read_encode_adjL,
    read_encode_adjR, List.all_cons, List.all_nil, Bool.and_true]
  by_cases hvac : s0.kind = .vac
  · have hk0 : cellKindToNat s0.kind = 0 := (cellKindToNat_eq_zero_iff _).mpr hvac
    have hnotLive : ¬ s0.isLive := by
      change ¬ s0.kind.isLive; rw [← two_le_cellKindToNat_iff, hk0]; omega
    simp only [hk0, le_refl, decide_true, ↓reduceIte]
    simp only [hvac, true_and, hnotLive]
    have hL_iff : (2 ≤ cellKindToNat sL.kind ∧ 1 ≤ boolToNat (sL.creating .right)) ↔
        (sL.isLive ∧ sL.creating .right = true) := by
      rw [two_le_cellKindToNat_iff]
      cases sL.creating .right <;> simp [boolToNat]
    have hR_iff : (2 ≤ cellKindToNat sR.kind ∧ 1 ≤ boolToNat (sR.creating .left)) ↔
        (sR.isLive ∧ sR.creating .left = true) := by
      rw [two_le_cellKindToNat_iff]
      cases sR.creating .left <;> simp [boolToNat]
    by_cases hL : sL.isLive ∧ sL.creating .right = true
    · have hL1 : (decide (2 ≤ cellKindToNat sL.kind) && decide (1 ≤ boolToNat (sL.creating .right))) = true := by
        rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact hL_iff.mpr hL
      simp only [hL1, ↓reduceIte]
      simp only [hL, List.foldl_cons, List.foldl_nil,
        assignStmt_eval, LinTimeOp.eval, NbOffset.select, read_encode_color]
      set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
        { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
            base := { s0.cell14.ext.base with
              kind := .latent
              color := sL.color
              doomed := false
              growing := fun _ => false } } } }
      have h' : InRangeColonyState L Q U Δ s' :=
        { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
          addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
          age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
          depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
          heal_lt := h0.heal_lt }
      set acc1 :=
        if (decide (2 ≤ cellKindToNat sR.kind) && decide (1 ≤ boolToNat (sR.creating .left))) = true then
          L.fGrowingR.writeNat 0 (L.fGrowingL.writeNat 0 (L.fDoomed.writeNat 0
            (L.fColor.writeNat (color3ToNat sR.color) (L.fKind.writeNat 1
              (encodeColonyCell L Q Δ progSym s0)))))
        else encodeColonyCell L Q Δ progSym s0
      have hacc1_unchanged : ∀ (F : FieldSlice), 8 ≤ F.start →
          F.readNat acc1 = F.readNat (encodeColonyCell L Q Δ progSym s0) := by
        intro F hF
        dsimp only [acc1]
        split_ifs
        · repeat peel_disjoint
        · rfl
      have hcolL : color3ToNat sL.color < 4 := color3ToNat_lt_four sL.color
      change CoreFieldsEq L _ (encodeColonyCell L Q Δ progSym s')
      unfold CoreFieldsEq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        try rw [read_encode_addr L Q Δ progSym s' h']
        try rw [read_encode_age L Q Δ progSym s' h']
        try rw [read_encode_frozen L Q Δ progSym s' h']
        try rw [read_encode_healing L Q Δ progSym s' h']
        try rw [read_encode_util L Q Δ progSym s' h']
        try rw [read_encode_payToL L Q Δ progSym s' h']
        try rw [read_encode_payToR L Q Δ progSym s' h']
        repeat peel_disjoint
        try peel_self_simple
        try (rw [hacc1_unchanged _ (by layout_omega)])
        try rw [read_encode_addr L Q Δ progSym s0 h0]
        try rw [read_encode_age L Q Δ progSym s0 h0]
        try rw [read_encode_frozen L Q Δ progSym s0 h0]
        try rw [read_encode_healing L Q Δ progSym s0 h0]
        try rw [read_encode_util L Q Δ progSym s0 h0]
        try rw [read_encode_payToL L Q Δ progSym s0 h0]
        try rw [read_encode_payToR L Q Δ progSym s0 h0]
        try simp [s', cellKindToNat, CellKind.rank, boolToNat]
    · have hL0 : (decide (2 ≤ cellKindToNat sL.kind) && decide (1 ≤ boolToNat (sL.creating .right))) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra hc; push Not at hc; exact hL (hL_iff.mp hc)
      by_cases hR : sR.isLive ∧ sR.creating .left = true
      · have hR1 : (decide (2 ≤ cellKindToNat sR.kind) && decide (1 ≤ boolToNat (sR.creating .left))) = true := by
          rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact hR_iff.mpr hR
        simp only [hL0, hR1, Bool.false_eq_true, ↓reduceIte]
        simp only [hL, false_or, hR, ↓reduceIte, List.foldl_cons, List.foldl_nil,
          assignStmt_eval, LinTimeOp.eval, NbOffset.select, read_encode_color]
        set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
          { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
              base := { s0.cell14.ext.base with
                kind := .latent
                color := sR.color
                doomed := false
                growing := fun _ => false } } } }
        have h' : InRangeColonyState L Q U Δ s' :=
          { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
            addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
            age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
            depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
            heal_lt := h0.heal_lt }
        have hcolR : color3ToNat sR.color < 4 := color3ToNat_lt_four sR.color
        change CoreFieldsEq L _ (encodeColonyCell L Q Δ progSym s')
        unfold CoreFieldsEq
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          try rw [read_encode_addr L Q Δ progSym s' h']
          try rw [read_encode_age L Q Δ progSym s' h']
          try rw [read_encode_frozen L Q Δ progSym s' h']
          try rw [read_encode_healing L Q Δ progSym s' h']
          try rw [read_encode_util L Q Δ progSym s' h']
          try rw [read_encode_payToL L Q Δ progSym s' h']
          try rw [read_encode_payToR L Q Δ progSym s' h']
          repeat peel_disjoint
          try peel_self_simple
          try rw [read_encode_addr L Q Δ progSym s0 h0]
          try rw [read_encode_age L Q Δ progSym s0 h0]
          try rw [read_encode_frozen L Q Δ progSym s0 h0]
          try rw [read_encode_healing L Q Δ progSym s0 h0]
          try rw [read_encode_util L Q Δ progSym s0 h0]
          try rw [read_encode_payToL L Q Δ progSym s0 h0]
          try rw [read_encode_payToR L Q Δ progSym s0 h0]
          try simp [s', cellKindToNat, CellKind.rank, boolToNat]
      · have hR0 : (decide (2 ≤ cellKindToNat sR.kind) && decide (1 ≤ boolToNat (sR.creating .left))) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_contra hc; push Not at hc; exact hR (hR_iff.mp hc)
        simp only [hL, hR, or_self, ↓reduceIte, hL0, hR0, Bool.false_eq_true]
        exact CoreFieldsEq.refl L _
  · have hnot0 : ¬ cellKindToNat s0.kind ≤ 0 := by
      intro h; exact hvac ((cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h))
    simp only [hnot0, decide_false, Bool.false_eq_true, ↓reduceIte, hvac, false_and]
    by_cases hlive : s0.isLive
    · have hk2 : 2 ≤ cellKindToNat s0.kind := (two_le_cellKindToNat_iff _).mpr hlive
      simp only [hk2, decide_true, ↓reduceIte, hlive, assignStmt_eval, LinTimeOp.eval]
      set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
        { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
            base := { s0.cell14.ext.base with creating := fun j => !s0.adj.get j } } } }
      have h' : InRangeColonyState L Q U Δ s' :=
        { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
          addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
          age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
          depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
          heal_lt := h0.heal_lt }
      have hrwL : (if decide (boolToNat (s0.adj.get .left) ≤ 0) = true then
          L.fCreatingL.writeNat 1 (encodeColonyCell L Q Δ progSym s0)
        else L.fCreatingL.writeNat 0 (encodeColonyCell L Q Δ progSym s0)) =
          L.fCreatingL.writeNat (boolToNat (!s0.adj.get .left)) (encodeColonyCell L Q Δ progSym s0) := by
        cases s0.adj.get .left <;> simp [boolToNat]
      rw [hrwL]
      have hrwR : ∀ b : BitString L.totalBits,
          (if decide (boolToNat (s0.adj.get .right) ≤ 0) = true then L.fCreatingR.writeNat 1 b
           else L.fCreatingR.writeNat 0 b) =
          L.fCreatingR.writeNat (boolToNat (!s0.adj.get .right)) b := by
        intro b; cases s0.adj.get .right <;> simp [boolToNat]
      rw [hrwR]
      have hltL : boolToNat (!s0.adj.get .left) < 2 := boolToNat_lt_two _
      have hltR : boolToNat (!s0.adj.get .right) < 2 := boolToNat_lt_two _
      unfold CoreFieldsEq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        try rw [read_encode_addr L Q Δ progSym s' h']
        try rw [read_encode_age L Q Δ progSym s' h']
        try rw [read_encode_frozen L Q Δ progSym s' h']
        try rw [read_encode_healing L Q Δ progSym s' h']
        try rw [read_encode_util L Q Δ progSym s' h']
        try rw [read_encode_payToL L Q Δ progSym s' h']
        try rw [read_encode_payToR L Q Δ progSym s' h']
        repeat peel_disjoint
        try (rw [readNat_writeNat_self _ _ _ (by layout_omega) hltL])
        try (rw [readNat_writeNat_self _ _ _ (by layout_omega) hltR])
        try rw [read_encode_addr L Q Δ progSym s0 h0]
        try rw [read_encode_age L Q Δ progSym s0 h0]
        try rw [read_encode_frozen L Q Δ progSym s0 h0]
        try rw [read_encode_healing L Q Δ progSym s0 h0]
        try rw [read_encode_util L Q Δ progSym s0 h0]
        try rw [read_encode_payToL L Q Δ progSym s0 h0]
        try rw [read_encode_payToR L Q Δ progSym s0 h0]
        try simp [s']
    · have hk2 : ¬ 2 ≤ cellKindToNat s0.kind := fun h => hlive ((two_le_cellKindToNat_iff _).mp h)
      simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte, hlive]
      exact CoreFieldsEq.refl L _

/-- **Exact Semantic Correspondence — Algorithm 13.3 (`ruleMarchStmt` ↔ `applyColonyRule .march`):**
Whenever `s0` satisfies `localMarchGuard` (live, unfrozen, `age + 1 < U`, sibling-preserving),
evaluating `ruleMarchStmt.desugar` matches `applyColonyRule prm .march sL s0 sR` on every core field! -/
theorem ruleMarchStmt_equiv {Q Δ progSym : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q prm.ctx.cfg.U Δ s0)
    (hmarch : localMarchGuard prm.ctx sL s0 sR) :
    let U := prm.ctx.cfg.U
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (ruleMarchStmt L U Δ).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym (applyColonyRule prm .march sL s0 sR)) := by
  intro U r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleMarchStmt applyColonyRule
  simp only [hmarch, ↓reduceIte, RuleStmt.eval, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, geConstCond_eval, leConstCond_eval, eqConstConds_eval, NbOffset.select,
    read_encode_kind, read_encode_age L Q Δ progSym s0 h0,
    read_encode_frozen L Q Δ progSym s0 h0]
  have hk2 : 2 ≤ cellKindToNat s0.kind := (two_le_cellKindToNat_iff _).mpr hmarch.1
  have hfrz : (s0.frozen + (Δ : ℤ)).toNat = Δ := by rw [hmarch.2.1]; omega
  have hage : s0.age ≤ U - 2 := by have := hmarch.2.2.1; omega
  simp only [hk2, hage, hfrz, decide_true, Bool.and_self, ↓reduceIte, assignStmt_eval,
    LinTimeOp.eval, NbOffset.select, read_encode_age L Q Δ progSym s0 h0]
  set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
    { s0 with cell14 := { s0.cell14 with ext := incAge s0.toExt } }
  have h' : InRangeColonyState L Q U Δ s' :=
    { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
      addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := hmarch.2.2.1,
      age_fit := h0.age_fit, frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi,
      depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
      heal_lt := h0.heal_lt }
  have hage_lt_pow : s0.age + 1 < 2 ^ L.wAge := lt_of_lt_of_le hmarch.2.2.1 h0.age_fit
  unfold CoreFieldsEq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [read_encode_addr L Q Δ progSym s' h']
    try rw [read_encode_age L Q Δ progSym s' h']
    try rw [read_encode_frozen L Q Δ progSym s' h']
    try rw [read_encode_healing L Q Δ progSym s' h']
    try rw [read_encode_util L Q Δ progSym s' h']
    try rw [read_encode_payToL L Q Δ progSym s' h']
    try rw [read_encode_payToR L Q Δ progSym s' h']
    repeat peel_disjoint
    try (rw [readNat_writeNat_self _ _ _ (by layout_omega) hage_lt_pow])
    try rw [read_encode_addr L Q Δ progSym s0 h0]
    try rw [read_encode_frozen L Q Δ progSym s0 h0]
    try rw [read_encode_healing L Q Δ progSym s0 h0]
    try rw [read_encode_util L Q Δ progSym s0 h0]
    try rw [read_encode_payToL L Q Δ progSym s0 h0]
    try rw [read_encode_payToR L Q Δ progSym s0 h0]
    try simp [s', incAge]

/-- **Exact Semantic Correspondence — Algorithm 14.17(2) (`ruleFreezePropStmt` ↔ `applyColonyRule .freeze`):**
For any live cell with no exposed time-inconsistent edge, evaluating `ruleFreezePropStmt.desugar`
computes the exact signed freezing-wave update `localFreezeVal`! -/
theorem ruleFreezePropStmt_equiv {Q U progSym : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (hL : InRangeColonyState L Q U prm.ctx.cfg.Delta sL)
    (h0 : InRangeColonyState L Q U prm.ctx.cfg.Delta s0)
    (hR : InRangeColonyState L Q U prm.ctx.cfg.Delta sR)
    (hnoBadL : ¬ (localExposed prm.ctx sL s0 sR .left ∧
        ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sL.addr sL.age))
    (hnoBadR : ¬ (localExposed prm.ctx sL s0 sR .right ∧
        ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sR.addr sR.age)) :
    let Δ := prm.ctx.cfg.Delta
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (ruleFreezePropStmt L Δ).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym (applyColonyRule prm .freeze sL s0 sR)) := by
  intro Δ r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleFreezePropStmt applyColonyRule
  dsimp only
  simp only [RuleStmt.eval, List.all_cons, List.all_nil, Bool.and_true, geConstCond_eval,
    leConstCond_eval, NbOffset.select, read_encode_kind,
    read_encode_frozen L Q Δ progSym sL hL, read_encode_frozen L Q Δ progSym sR hR,
    List.foldl_cons, List.foldl_nil, assignStmt_eval, LinTimeOp.eval]
  by_cases hlive : s0.isLive
  · have hk2 : 2 ≤ cellKindToNat s0.kind := (two_le_cellKindToNat_iff _).mpr hlive
    simp only [hk2, decide_true, ↓reduceIte, hlive]
    have hΔ1 : 1 ≤ Δ := prm.ctx.cfg.hDelta
    have hL_guard : (1 ≤ (sL.frozen + (Δ : ℤ)).toNat ∧ (sL.frozen + (Δ : ℤ)).toNat ≤ Δ - 1) ↔
        localFreezePropGuard prm.ctx.cfg sL s0 sR .left := by
      unfold localFreezePropGuard; simp [Dir.sign]; have := hL.frozen_lo; have := hL.frozen_hi; omega
    have hR_guard : (Δ + 1 ≤ (sR.frozen + (Δ : ℤ)).toNat ∧ (sR.frozen + (Δ : ℤ)).toNat ≤ 2 * Δ - 1) ↔
        localFreezePropGuard prm.ctx.cfg sL s0 sR .right := by
      unfold localFreezePropGuard; simp [Dir.sign]; have := hR.frozen_lo; have := hR.frozen_hi; omega
    set fVal := localFreezeVal prm.ctx sL s0 sR
    have hfVal_bounds := localFreezeVal_validFrozen prm.ctx sL s0 sR
    set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with frozen := fVal } } }
    have h' : InRangeColonyState L Q U Δ s' :=
      { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq, addr_lo := h0.addr_lo,
        addr_hi := h0.addr_hi, addr_fit := h0.addr_fit, age_lt := h0.age_lt,
        age_fit := h0.age_fit, frozen_lo := hfVal_bounds.1, frozen_hi := hfVal_bounds.2,
        depth_fit := h0.depth_fit, depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt,
        heal_lt := h0.heal_lt }
    have hcollapse :
        let b1 := L.fFrozen.writeNat Δ (encodeColonyCell L Q Δ progSym s0)
        let b2 := if (decide (Δ + 1 ≤ (sR.frozen + (Δ : ℤ)).toNat) &&
                      decide ((sR.frozen + (Δ : ℤ)).toNat ≤ 2 * Δ - 1)) = true then
                    L.fFrozen.writeNat ((sR.frozen + (Δ : ℤ)).toNat + 1) b1 else b1
        let b3 := if (decide (1 ≤ (sL.frozen + (Δ : ℤ)).toNat) &&
                      decide ((sL.frozen + (Δ : ℤ)).toNat ≤ Δ - 1)) = true then
                    L.fFrozen.writeNat (if 2 * Δ + 1 = 0 then 0 else ((sL.frozen + (Δ : ℤ)).toNat + 2 * Δ) % (2 * Δ + 1)) b2
                  else b2
        L.fFrozen.readNat b3 = (fVal + (Δ : ℤ)).toNat ∧
        ∀ (F : FieldSlice), slicesDisjoint F L.fFrozen →
          F.readNat b3 = F.readNat (encodeColonyCell L Q Δ progSym s0) := by
      dsimp only
      refine ⟨?_, ?_⟩
      · have hfitF : L.fFrozen.start + L.fFrozen.len ≤ L.totalBits := by layout_omega
        by_cases hLg : localFreezePropGuard prm.ctx.cfg sL s0 sR .left
        · have hLbool : (decide (1 ≤ (sL.frozen + (Δ : ℤ)).toNat) &&
              decide ((sL.frozen + (Δ : ℤ)).toNat ≤ Δ - 1)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact hL_guard.mpr hLg
          have hLarith : (if 2 * Δ + 1 = 0 then 0 else ((sL.frozen + (Δ : ℤ)).toNat + 2 * Δ) % (2 * Δ + 1)) =
              (sL.frozen + (Δ : ℤ)).toNat - 1 := by
            have h1 : 1 ≤ (sL.frozen + (Δ : ℤ)).toNat ∧ (sL.frozen + (Δ : ℤ)).toNat ≤ Δ - 1 :=
              hL_guard.mpr hLg
            have hne : 2 * Δ + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            have hrew : (sL.frozen + (Δ : ℤ)).toNat + 2 * Δ =
                ((sL.frozen + (Δ : ℤ)).toNat - 1) + 1 * (2 * Δ + 1) := by omega
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hfv : fVal = sL.frozen + Dir.left.sign := by
            dsimp only [fVal]; unfold localFreezeVal
            simp [hnoBadL, hnoBadR, hLg]
          rw [ite_eq_left hLbool, hLarith, readNat_writeNat_self _ _ _ hfitF
            (by have := h0.depth_fit; have := hL_guard.mpr hLg; layout_omega)]
          rw [hfv]; simp [Dir.sign]; have := hL.frozen_lo; have := hL_guard.mpr hLg; omega
        · have hLbool : (decide (1 ≤ (sL.frozen + (Δ : ℤ)).toNat) &&
              decide ((sL.frozen + (Δ : ℤ)).toNat ≤ Δ - 1)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
            by_contra hc; push Not at hc; exact hLg (hL_guard.mp hc)
          simp only [hLbool, Bool.false_eq_true, ↓reduceIte]
          by_cases hRg : localFreezePropGuard prm.ctx.cfg sL s0 sR .right
          · have hRbool : (decide (Δ + 1 ≤ (sR.frozen + (Δ : ℤ)).toNat) &&
                decide ((sR.frozen + (Δ : ℤ)).toNat ≤ 2 * Δ - 1)) = true := by
              rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact hR_guard.mpr hRg
            have hfv : fVal = sR.frozen + Dir.right.sign := by
              dsimp only [fVal]; unfold localFreezeVal
              simp [hnoBadL, hnoBadR, hLg, hRg]
            simp only [hRbool, ↓reduceIte]
            rw [readNat_writeNat_self _ _ _ hfitF
              (by have := h0.depth_fit; have := hR_guard.mpr hRg; layout_omega)]
            rw [hfv]; simp [Dir.sign]; have := hR.frozen_lo; have := hR_guard.mpr hRg; omega
          · have hRbool : (decide (Δ + 1 ≤ (sR.frozen + (Δ : ℤ)).toNat) &&
                decide ((sR.frozen + (Δ : ℤ)).toNat ≤ 2 * Δ - 1)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              by_contra hc; push Not at hc; exact hRg (hR_guard.mp hc)
            have hfv : fVal = 0 := by
              dsimp only [fVal]; unfold localFreezeVal
              simp [hnoBadL, hnoBadR, hLg, hRg]
            simp only [hRbool, Bool.false_eq_true, ↓reduceIte]
            rw [readNat_writeNat_self _ _ _ hfitF
              (by have := h0.depth_fit; layout_omega)]
            rw [hfv]; omega
      · intro F hdisj
        split_ifs <;> repeat rw [readNat_writeNat_disjoint hdisj]
    unfold CoreFieldsEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try rw [read_encode_addr L Q Δ progSym s' h']
      try rw [read_encode_age L Q Δ progSym s' h']
      try rw [read_encode_frozen L Q Δ progSym s' h']
      try rw [read_encode_healing L Q Δ progSym s' h']
      try rw [read_encode_util L Q Δ progSym s' h']
      try rw [read_encode_payToL L Q Δ progSym s' h']
      try rw [read_encode_payToR L Q Δ progSym s' h']
      first
      | exact hcollapse.1
      | (rw [hcollapse.2 _ (by unfold slicesDisjoint; layout_omega)];
         try rw [read_encode_addr L Q Δ progSym s0 h0];
         try rw [read_encode_age L Q Δ progSym s0 h0];
         try rw [read_encode_healing L Q Δ progSym s0 h0];
         try rw [read_encode_util L Q Δ progSym s0 h0];
         try rw [read_encode_payToL L Q Δ progSym s0 h0];
         try rw [read_encode_payToR L Q Δ progSym s0 h0];
         try simp [s'])
  · have hk2 : ¬ 2 ≤ cellKindToNat s0.kind := fun h => hlive ((two_le_cellKindToNat_iff _).mp h)
    simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte, hlive]
    exact CoreFieldsEq.refl L _

/-- Piecewise-linear `finishAddrModStmt` computes `(s0.addr % Q + 2 * Q).toNat` identically for
every `s0.addr ∈ [-2 * Q, 3 * Q)`. -/
theorem finishAddrModStmt_addr {Q U Δ progSym : ℕ} (hQ : 0 < Q)
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q U Δ s0) (acc : BitString L.totalBits) :
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    L.fAddr.readNat ((finishAddrModStmt L Q).eval env r acc) =
      (s0.addr % (Q : ℤ) + 2 * (Q : ℤ)).toNat ∧
    ∀ F : FieldSlice, slicesDisjoint F L.fAddr →
      F.readNat ((finishAddrModStmt L Q).eval env r acc) = F.readNat acc := by
  intro r
  dsimp only [r]
  unfold finishAddrModStmt
  simp only [RuleStmt.eval, List.foldl_cons, List.foldl_nil, inRangeConds_eval,
    read_encode_addr L Q Δ progSym s0 h0, assignStmt_eval, LinTimeOp.eval, NbOffset.select]
  set x : ℕ := (s0.addr + 2 * (Q : ℤ)).toNat
  have hx_lt : x < 5 * Q := by
    have := h0.addr_lo; have := h0.addr_hi; omega
  have hfitA : L.fAddr.start + L.fAddr.len ≤ L.totalBits := by layout_omega
  have hmod_eq : (s0.addr % (Q : ℤ) + 2 * (Q : ℤ)).toNat = x % Q + 2 * Q := by
    have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    have h1 : (x : ℤ) = s0.addr + 2 * (Q : ℤ) := by have := h0.addr_lo; omega
    have h2 : (x : ℤ) % (Q : ℤ) = s0.addr % (Q : ℤ) := by
      rw [h1, Int.add_mul_emod_self_right]
    have h3 : 0 ≤ s0.addr % (Q : ℤ) := Int.emod_nonneg s0.addr hQp.ne'
    have h4 : ((x % Q : ℕ) : ℤ) = (x : ℤ) % (Q : ℤ) := by omega
    omega
  refine ⟨?_, ?_⟩
  · rw [hmod_eq]
    by_cases h1 : x < Q
    · have h2 : ¬ (Q ≤ x ∧ x < 2 * Q) := by omega
      have h3 : ¬ (2 * Q ≤ x ∧ x < 3 * Q) := by omega
      have h4 : ¬ (3 * Q ≤ x ∧ x < 4 * Q) := by omega
      have h5 : ¬ (4 * Q ≤ x ∧ x < 5 * Q) := by omega
      simp only [Nat.zero_le, h1, and_self, decide_true, ↓reduceIte, h2, h3, h4, h5,
        decide_false, Bool.false_eq_true]
      rw [readNat_writeNat_self _ _ _ hfitA (by have := h0.addr_fit; layout_omega), Nat.mod_eq_of_lt h1]
    · by_cases h2 : x < 2 * Q
      · have h1' : ¬ (0 ≤ x ∧ x < Q) := by omega
        have h2' : Q ≤ x ∧ x < 2 * Q := by omega
        have h3 : ¬ (2 * Q ≤ x ∧ x < 3 * Q) := by omega
        have h4 : ¬ (3 * Q ≤ x ∧ x < 4 * Q) := by omega
        have h5 : ¬ (4 * Q ≤ x ∧ x < 5 * Q) := by omega
        simp only [h1', h2', h3, h4, h5, and_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [readNat_writeNat_self _ _ _ hfitA (by have := h0.addr_fit; layout_omega)]
        have hm : x % Q = x - Q := by
          have hrew : x = (x - Q) + 1 * Q := by omega
          conv_lhs => rw [hrew]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases h3 : x < 3 * Q
        · have h1' : ¬ (0 ≤ x ∧ x < Q) := by omega
          have h2' : ¬ (Q ≤ x ∧ x < 2 * Q) := by omega
          have h3' : 2 * Q ≤ x ∧ x < 3 * Q := by omega
          have h4 : ¬ (3 * Q ≤ x ∧ x < 4 * Q) := by omega
          have h5 : ¬ (4 * Q ≤ x ∧ x < 5 * Q) := by omega
          simp only [h1', h2', h3', h4, h5, and_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [readNat_writeNat_self _ _ _ hfitA (by have := h0.addr_fit; layout_omega)]
          have hm : x % Q = x - 2 * Q := by
            have hrew : x = (x - 2 * Q) + 2 * Q := by omega
            conv_lhs => rw [hrew]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · by_cases h4 : x < 4 * Q
          · have h1' : ¬ (0 ≤ x ∧ x < Q) := by omega
            have h2' : ¬ (Q ≤ x ∧ x < 2 * Q) := by omega
            have h3' : ¬ (2 * Q ≤ x ∧ x < 3 * Q) := by omega
            have h4' : 3 * Q ≤ x ∧ x < 4 * Q := by omega
            have h5 : ¬ (4 * Q ≤ x ∧ x < 5 * Q) := by omega
            have h5Q : 5 * Q ≠ 0 := by omega
            simp only [h1', h2', h3', h4', h5, h5Q, and_self, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte]
            have hmod5 : (x + 4 * Q) % (5 * Q) = x - Q := by
              have hrew : x + 4 * Q = (x - Q) + 1 * (5 * Q) := by omega
              rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod5, readNat_writeNat_self _ _ _ hfitA (by have := h0.addr_fit; layout_omega)]
            have hm : x % Q = x - 3 * Q := by
              have hrew : x = (x - 3 * Q) + 3 * Q := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have h1' : ¬ (0 ≤ x ∧ x < Q) := by omega
            have h2' : ¬ (Q ≤ x ∧ x < 2 * Q) := by omega
            have h3' : ¬ (2 * Q ≤ x ∧ x < 3 * Q) := by omega
            have h4' : ¬ (3 * Q ≤ x ∧ x < 4 * Q) := by omega
            have h5' : 4 * Q ≤ x ∧ x < 5 * Q := by omega
            have h5Q : 5 * Q ≠ 0 := by omega
            simp only [h1', h2', h3', h4', h5', h5Q, and_self, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte]
            have hmod5 : (x + 3 * Q) % (5 * Q) = x - 2 * Q := by
              have hrew : x + 3 * Q = (x - 2 * Q) + 1 * (5 * Q) := by omega
              rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod5, readNat_writeNat_self _ _ _ hfitA (by have := h0.addr_fit; layout_omega)]
            have hm : x % Q = x - 4 * Q := by
              have hrew : x = (x - 4 * Q) + 4 * Q := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega
  · intro F hdisj
    split_ifs <;> simp only [readNat_writeNat_disjoint hdisj]

/-- **Exact Semantic Correspondence — Algorithm 19.12 (`ruleFinishStmt` ↔ `applyColonyRule .finish`):**
Whenever `localFinishGuard prm.ctx sL s0 sR` holds (unfrozen live cell at `age = U - 1`),
evaluating `ruleFinishStmt.desugar` matches `ColonyProgram.applyColonyRule prm .finish sL s0 sR`
bit-for-bit on every core field (handling doomed cells, surviving promotions, `Addr mod Q`,
`Age ← 0`, `Util ← Hold`, `Receiving ← true`, `Payload ← TempPayload`)! -/
theorem ruleFinishStmt_equiv {Δ progSym : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L prm.ctx.cfg.Q prm.ctx.cfg.U Δ s0)
    (hfin : localFinishGuard prm.ctx sL s0 sR)
    (hnotOuterGerm : ¬ (s0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q s0.addr)) :
    let Q := prm.ctx.cfg.Q
    let U := prm.ctx.cfg.U
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (ruleFinishStmt L Q U Δ).desugar r (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym (applyColonyRule prm .finish sL s0 sR)) := by
  intro Q U r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  have hQpos : 0 < Q := by have := prm.ctx.cfg.hQ; omega
  have hUpos : 0 < U := by have := hfin.2.2.1; omega
  unfold ruleFinishStmt applyColonyRule finishCell
  simp only [hfin, ↓reduceIte, RuleStmt.eval, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, geConstCond_eval, eqConstConds_eval, NbOffset.select,
    read_encode_kind, read_encode_frozen L Q Δ progSym s0 h0,
    read_encode_age L Q Δ progSym s0 h0, read_encode_doomed]
  have hk2 : 2 ≤ cellKindToNat s0.kind := (two_le_cellKindToNat_iff _).mpr hfin.1
  have hfrz : (s0.frozen + (Δ : ℤ)).toNat = Δ := by rw [hfin.2.1]; omega
  have hage : s0.age = U - 1 := by have := hfin.2.2.1; omega
  simp only [hk2, hfrz, hage, decide_true, Bool.and_self, ↓reduceIte]
  by_cases hdom : s0.doomed = true
  · simp only [hdom, boolToNat, le_refl, decide_true, ↓reduceIte, true_or]
    simpa [RuleStmt.desugar_equiv] using killCellStmt_equiv L env sL s0 sR h0
  · have hdomF : s0.doomed = false := by cases h : s0.doomed <;> simp_all
    simp only [hdom, hnotOuterGerm, or_self, boolToNat,
      show ¬ (1 ≤ (0 : ℕ)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      RuleStmt.eval, List.foldl_cons, List.foldl_nil, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, eqConstConds_eval, leConstCond_eval, geConstCond_eval,
      NbOffset.select, read_encode_kind, read_encode_addr L Q Δ progSym s0 h0]
    -- Neither outer-germ kill guard fires under `hnotOuterGerm`!
    have hnoKillL : (decide (cellKindToNat s0.kind = 2) &&
        decide ((s0.addr + 2 * (Q : ℤ)).toNat ≤ 2 * Q - 1)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_contra hc; push Not at hc
      apply hnotOuterGerm
      have hkG : s0.kind = .germ := by cases h : s0.kind <;> simp [h, cellKindToNat, CellKind.rank] at hc ⊢
      refine ⟨hkG, ?_⟩
      unfold IsInnerAddr; have := h0.addr_lo; omega
    have hnoKillR : (decide (cellKindToNat s0.kind = 2) &&
        decide (3 * Q ≤ (s0.addr + 2 * (Q : ℤ)).toNat)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_contra hc; push Not at hc
      apply hnotOuterGerm
      have hkG : s0.kind = .germ := by cases h : s0.kind <;> simp [h, cellKindToNat, CellKind.rank] at hc ⊢
      refine ⟨hkG, ?_⟩
      unfold IsInnerAddr; have := h0.addr_lo; omega
    simp only [hnoKillL, hnoKillR, Bool.false_eq_true, ↓reduceIte]
    -- Now evaluate `finishSurviveStmt`!
    unfold finishSurviveStmt
    simp only [RuleStmt.eval, List.foldl_cons, List.foldl_nil, assignStmt_eval, LinTimeOp.eval,
      NbOffset.select, eqConstConds_eval, inClosedConds_eval, read_encode_kind,
      read_encode_holdUtil L Q Δ progSym s0 h0, read_encode_tempPayL L Q Δ progSym s0 h0,
      read_encode_tempPayR L Q Δ progSym s0 h0]
    set promoted : Bool := decide (s0.kind.isGrowth ∨ s0.kind = .germ)
    set s' : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)) :=
      { s0 with
        cell14 := { s0.cell14 with ext := { s0.cell14.ext with base := { s0.cell14.ext.base with
          kind := if promoted then .member else s0.kind
          addr := s0.addr % (Q : ℤ)
          age  := 0
          info := { s0.toBase.info with util := s0.toBase.hold.util }
          doomed := false } } }
        receiving := true
        isNew := promoted
        payloadToNb := s0.tempPayloadToNb }
    have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQpos
    have h' : InRangeColonyState L Q U Δ s' :=
      { wUtil_eq := h0.wUtil_eq, wPkt_eq := h0.wPkt_eq,
        addr_lo := by
          change -(2 * (Q : ℤ)) ≤ s0.addr % (Q : ℤ)
          have := Int.emod_nonneg s0.addr hQp.ne'; omega,
        addr_hi := by
          change s0.addr % (Q : ℤ) < 3 * (Q : ℤ)
          have := Int.emod_lt_of_pos s0.addr hQp; omega,
        addr_fit := h0.addr_fit, age_lt := hUpos, age_fit := h0.age_fit,
        frozen_lo := h0.frozen_lo, frozen_hi := h0.frozen_hi, depth_fit := h0.depth_fit,
        depthL_lt := h0.depthL_lt, depthR_lt := h0.depthR_lt, heal_lt := h0.heal_lt }
    set accPromo :=
      let a1 := L.fIsNew.writeNat 0 (encodeColonyCell L Q Δ progSym s0)
      let a2 := if decide (cellKindToNat s0.kind = 2) = true then
        L.fIsNew.writeNat 1 (L.fKind.writeNat 7 a1) else a1
      if decide (5 ≤ cellKindToNat s0.kind ∧ cellKindToNat s0.kind ≤ 6) = true then
        L.fIsNew.writeNat 1 (L.fKind.writeNat 7 a2) else a2
    have hpromo_kind : L.fKind.readNat accPromo = cellKindToNat (if promoted then .member else s0.kind) := by
      dsimp only [accPromo, promoted]
      have hgen : ∀ (k : CellKind) (b : BitString L.totalBits), L.fKind.readNat b = cellKindToNat k →
          L.fKind.readNat
            (let a1 := L.fIsNew.writeNat 0 b
             let a2 := if decide (cellKindToNat k = 2) = true then L.fIsNew.writeNat 1 (L.fKind.writeNat 7 a1) else a1
             if decide (5 ≤ cellKindToNat k ∧ cellKindToNat k ≤ 6) = true then
               L.fIsNew.writeNat 1 (L.fKind.writeNat 7 a2) else a2) =
          cellKindToNat (if decide (k.isGrowth ∨ k = .germ) then .member else k) := by
        intro k b hb
        cases k <;>
          simp [CellKind.isGrowth, cellKindToNat, CellKind.rank] <;>
          (repeat peel_disjoint) <;>
          (try peel_self_simple) <;>
          (try (rw [hb]; decide))
      exact hgen s0.kind (encodeColonyCell L Q Δ progSym s0) (read_encode_kind L Q Δ progSym s0)
    have hpromo_isNew : L.fIsNew.readNat accPromo = boolToNat promoted := by
      dsimp only [accPromo, promoted]
      have hgen : ∀ (k : CellKind) (b : BitString L.totalBits),
          L.fIsNew.readNat
            (let a1 := L.fIsNew.writeNat 0 b
             let a2 := if decide (cellKindToNat k = 2) = true then L.fIsNew.writeNat 1 (L.fKind.writeNat 7 a1) else a1
             if decide (5 ≤ cellKindToNat k ∧ cellKindToNat k ≤ 6) = true then
               L.fIsNew.writeNat 1 (L.fKind.writeNat 7 a2) else a2) =
          boolToNat (decide (k.isGrowth ∨ k = .germ)) := by
        intro k b
        cases k <;>
          simp [CellKind.isGrowth, cellKindToNat, CellKind.rank, boolToNat] <;>
          peel_self_simple
      exact hgen s0.kind (encodeColonyCell L Q Δ progSym s0)
    have hpromo_other : ∀ F : FieldSlice, slicesDisjoint F L.fKind → slicesDisjoint F L.fIsNew →
        F.readNat accPromo = F.readNat (encodeColonyCell L Q Δ progSym s0) := by
      intro F h1 h2
      dsimp only [accPromo]
      split_ifs <;> simp only [readNat_writeNat_disjoint h1, readNat_writeNat_disjoint h2]
    have hmod := finishAddrModStmt_addr L env (progSym := progSym) hQpos sL s0 sR h0 accPromo
    have _hutil_lt : s0.toBase.hold.util.val < 2 ^ L.wUtil := by rw [h0.wUtil_eq]; exact s0.toBase.hold.util.isLt
    have _hpayL_lt : (s0.tempPayloadToNb .left).val < 2 ^ L.wPkt := by rw [h0.wPkt_eq]; exact (s0.tempPayloadToNb .left).isLt
    have _hpayR_lt : (s0.tempPayloadToNb .right).val < 2 ^ L.wPkt := by rw [h0.wPkt_eq]; exact (s0.tempPayloadToNb .right).isLt
    change CoreFieldsEq L _ (encodeColonyCell L Q Δ progSym s')
    unfold CoreFieldsEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try rw [read_encode_addr L Q Δ progSym s' h']
      try rw [read_encode_age L Q Δ progSym s' h']
      try rw [read_encode_frozen L Q Δ progSym s' h']
      try rw [read_encode_healing L Q Δ progSym s' h']
      try rw [read_encode_util L Q Δ progSym s' h']
      try rw [read_encode_payToL L Q Δ progSym s' h']
      try rw [read_encode_payToR L Q Δ progSym s' h']
      repeat peel_disjoint
      try peel_self_simple
      try (rw [hmod.1])
      try (rw [hmod.2 _ (by unfold slicesDisjoint; layout_omega)])
      try (rw [hpromo_kind])
      try (rw [hpromo_isNew])
      try (rw [hpromo_other _ (by unfold slicesDisjoint; layout_omega) (by unfold slicesDisjoint; layout_omega)])
      try rw [read_encode_frozen L Q Δ progSym s0 h0]
      try rw [read_encode_healing L Q Δ progSym s0 h0]
      try simp [s', hdomF, boolToNat]

/-- **Exact Semantic Correspondence — Self-Reference Loader (`ruleSelfProgStmt`):**
On any inner address `a ∈ [0, progLen)` (biased `2Q + a`), `ruleSelfProgStmt` writes
`env.myRules.getD a 0` into `L.fProgTrack`; and on `[progLen, progLen + paramLen)`, it writes
`(env.params.getD 0 []).getD (a - progLen) 0` into `L.fProgTrack`! -/
theorem ruleSelfProgStmt_loads_myRules {Q U Δ progSym progLen paramLen a : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q U Δ s0)
    (haddr : s0.addr = (a : ℤ)) (ha : a < progLen) (hfitQ : progLen + paramLen ≤ 3 * Q)
    (hsym : env.myRules.getD a 0 < 4) :
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    L.fProgTrack.readNat
      (evalElemRules env (ruleSelfProgStmt L Q progLen paramLen).desugar r
        (encodeColonyCell L Q Δ progSym s0)) = env.myRules.getD a 0 := by
  intro r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleSelfProgStmt
  simp only [RuleStmt.eval, inRangeConds_eval, read_encode_addr L Q Δ progSym s0 h0,
    LinTimeOp.eval]
  have hxa : (s0.addr + 2 * (Q : ℤ)).toNat = 2 * Q + a := by rw [haddr]; omega
  rw [hxa]
  have h1 : 2 * Q ≤ 2 * Q + a ∧ 2 * Q + a < min (5 * Q) (2 * Q + progLen) := by omega
  have h2 : ¬ (2 * Q + progLen ≤ 2 * Q + a ∧ 2 * Q + a < min (5 * Q) (2 * Q + progLen + paramLen)) := by
    omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
    show 2 * Q + a - 2 * Q = a by omega]
  exact readNat_writeNat_self _ _ _ (by layout_omega) hsym

theorem ruleSelfProgStmt_loads_param {Q U Δ progSym progLen paramLen a : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L Q U Δ s0)
    (haddr : s0.addr = ((progLen + a : ℕ) : ℤ)) (ha : a < paramLen) (hfitQ : progLen + paramLen ≤ 3 * Q)
    (hsym : (env.params.getD 0 []).getD a 0 < 4) :
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    L.fProgTrack.readNat
      (evalElemRules env (ruleSelfProgStmt L Q progLen paramLen).desugar r
        (encodeColonyCell L Q Δ progSym s0)) = (env.params.getD 0 []).getD a 0 := by
  intro r
  dsimp only [r]
  rw [RuleStmt.desugar_equiv]
  unfold ruleSelfProgStmt
  simp only [RuleStmt.eval, inRangeConds_eval, read_encode_addr L Q Δ progSym s0 h0,
    LinTimeOp.eval]
  have hxa : (s0.addr + 2 * (Q : ℤ)).toNat = 2 * Q + progLen + a := by rw [haddr]; omega
  rw [hxa]
  have h1 : ¬ (2 * Q ≤ 2 * Q + progLen + a ∧ 2 * Q + progLen + a < min (5 * Q) (2 * Q + progLen)) := by
    omega
  have h2 : 2 * Q + progLen ≤ 2 * Q + progLen + a ∧
      2 * Q + progLen + a < min (5 * Q) (2 * Q + progLen + paramLen) := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
    show 2 * Q + progLen + a - (2 * Q + progLen) = a by omega]
  exact readNat_writeNat_self _ _ _ (by layout_omega) hsym

/-- **Exact Vacant-Cell End-to-End Equivalence (`colonyRuleProg_vac_exact`):**
On EVERY vacant cell `s0` (`s0.kind = .vac`), evaluating the FULL desugared `colonyRuleProg`
matches `ColonyProgram.colonyStep prm sL s0 sR` (`Create` > `Birth` > `Idle`) identically on
every core field! -/
theorem colonyRuleProg_vac_exact {U Δ progSym progLen paramLen : ℕ}
    (sL s0 sR : ColonyCellState P R (Fin (2 ^ wUtil)) W Color3 MailInfo (Fin (2 ^ wPkt)))
    (h0 : InRangeColonyState L prm.ctx.cfg.Q U Δ s0)
    (hvac : s0.kind = .vac) :
    let Q := prm.ctx.cfg.Q
    let r := (encodeColonyCell L Q Δ progSym sL, encodeColonyCell L Q Δ progSym s0,
              encodeColonyCell L Q Δ progSym sR)
    CoreFieldsEq L
      (evalElemRules env (colonyRuleProg L Q U Δ progLen paramLen).desugar r
        (encodeColonyCell L Q Δ progSym s0))
      (encodeColonyCell L Q Δ progSym (colonyStep prm sL s0 sR)) := by
  intro Q r
  dsimp only [r]
  rw [colonyRuleProg_desugar_equiv]
  have hself_disj : ∀ (b : BitString L.totalBits),
      CoreFieldsEq L ((ruleSelfProgStmt L Q progLen paramLen).eval env r b) b := by
    intro b
    have hdisj : ∀ (F : FieldSlice), slicesDisjoint F L.fProgTrack →
        F.readNat ((ruleSelfProgStmt L Q progLen paramLen).eval env r b) = F.readNat b := by
      intro F hF
      dsimp only [r]
      unfold ruleSelfProgStmt
      simp only [RuleStmt.eval]
      split_ifs <;> simp only [readNat_writeNat_disjoint hF]
    unfold CoreFieldsEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact hdisj _ (by unfold slicesDisjoint; layout_omega)
  unfold colonyRuleProg
  simp only [RuleStmt.eval]
  apply CoreFieldsEq.trans L (hself_disj _)
  have hk0 : cellKindToNat s0.kind = 0 := (cellKindToNat_eq_zero_iff _).mpr hvac
  simp only [leConstCond_eval, NbOffset.select, read_encode_kind, hk0, le_refl, decide_true,
    ↓reduceIte]
  unfold colonyStep selectColonyRule
  simp only [hvac, ↓reduceIte]
  by_cases hcr : (sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)
  · simp only [hcr, ↓reduceIte]
    have hnotBothVac : ¬ (sL.kind = .vac ∧ sR.kind = .vac) := by
      rintro ⟨hLv, hRv⟩
      rcases hcr with ⟨hLl, _⟩ | ⟨hRl, _⟩
      · exact hLl (by rw [hLv]; trivial)
      · exact hRl (by rw [hRv]; trivial)
    have hbirth_noop : (ruleBirthStmt L Q).eval env r (encodeColonyCell L Q Δ progSym s0) =
        encodeColonyCell L Q Δ progSym s0 := by
      dsimp only [r]
      unfold ruleBirthStmt
      simp only [RuleStmt.eval, leConstCond_eval, NbOffset.select, read_encode_kind, hk0,
        le_refl, decide_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
      have hbf : (decide (cellKindToNat sL.kind ≤ 0) && decide (cellKindToNat sR.kind ≤ 0)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra hc; push Not at hc
        exact hnotBothVac ⟨(cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hc.1),
                           (cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hc.2)⟩
      rw [hbf]; simp
    rw [hbirth_noop]
    simpa [RuleStmt.desugar_equiv] using ruleCreateStmt_equiv L prm env sL s0 sR h0
  · simp only [hcr, ↓reduceIte]
    have hcr_noop : ∀ b : BitString L.totalBits, (ruleCreateStmt L).eval env r b = b := by
      intro b
      dsimp only [r]
      unfold ruleCreateStmt
      simp only [RuleStmt.eval, leConstCond_eval, geConstCond_eval, NbOffset.select,
        read_encode_kind, hk0, le_refl, decide_true, ↓reduceIte, List.all_cons, List.all_nil,
        Bool.and_true, read_encode_creatingL, read_encode_creatingR]
      have hL0 : (decide (2 ≤ cellKindToNat sL.kind) && decide (1 ≤ boolToNat (sL.creating .right))) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra hc; push Not at hc
        apply hcr; left
        exact ⟨(two_le_cellKindToNat_iff _).mp hc.1, by cases h : sL.creating .right <;> simp [h, boolToNat] at hc ⊢⟩
      have hR0 : (decide (2 ≤ cellKindToNat sR.kind) && decide (1 ≤ boolToNat (sR.creating .left))) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra hc; push Not at hc
        apply hcr; right
        exact ⟨(two_le_cellKindToNat_iff _).mp hc.1, by cases h : sR.creating .left <;> simp [h, boolToNat] at hc ⊢⟩
      simp [hL0, hR0]
    rw [hcr_noop]
    by_cases hbv : sL.kind = .vac ∧ sR.kind = .vac
    · simp only [hbv, and_self, ↓reduceIte]
      have hUpos : 0 < U := lt_of_le_of_lt (Nat.zero_le s0.age) h0.age_lt
      simpa [RuleStmt.desugar_equiv] using ruleBirthStmt_equiv L prm env hUpos sL s0 sR h0
    · simp only [hbv, ↓reduceIte, applyColonyRule]
      have hbirth_noop : (ruleBirthStmt L Q).eval env r (encodeColonyCell L Q Δ progSym s0) =
          encodeColonyCell L Q Δ progSym s0 := by
        dsimp only [r]
        unfold ruleBirthStmt
        simp only [RuleStmt.eval, leConstCond_eval, NbOffset.select, read_encode_kind, hk0,
          le_refl, decide_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
        have hbf : (decide (cellKindToNat sL.kind ≤ 0) && decide (cellKindToNat sR.kind ≤ 0)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_contra hc; push Not at hc
          exact hbv ⟨(cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hc.1),
                     (cellKindToNat_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hc.2)⟩
        rw [hbf]; simp
      rw [hbirth_noop]
      exact CoreFieldsEq.refl L _

/-- **Self-Simulating Colony Program Fixpoint (`colony_selfSim_fixpoint`):**
Instantiates `Sec09.myText_fixpoint` (Remark 9.4) for any universal interpreter `u` and
colony-level program transformer `τ` (wrapping `colonyRuleProg` with `Write-myRules` and
`Write-param`), showing the self-referential colony program `q_colony` passes its own rule text
uniformly across every amplifier level `k ≥ 1`. -/
theorem colony_selfSim_fixpoint {Prog Input Out : Type*}
    (u : Prog → Input → Option Out)
    (evalWithSelf : (Prog → Input → Option Out) → Prog → Input → Option Out)
    (hself : ∀ f p x, evalWithSelf f p x = f p x)
    (τ : Prog → Prog) (q_colony : Prog) :
    evalWithSelf (fun myText x => u (τ myText) x) q_colony = fun x => u (τ q_colony) x :=
  myText_fixpoint u evalWithSelf hself τ q_colony

end SemanticEquivalence

end ColonyRuleProgram

/-! ### 4. Quantitative Verification of `Sec09.Cond9_20` & `Sec11.Params.lemma_11_6` at Every Level `k ≥ 1` -/

section QuantitativeVerification

/-- Natural-number work period `U'_nat R_nat k = R_nat ^ (k + 5) * k ^ 2`, matching
`(MainTheorems.natParamsShift2 R_nat hR).U' k` identically for every `k ≥ 1`. -/
def U'_nat (R_nat k : ℕ) : ℕ := R_nat ^ (k + 5) * k ^ 2

theorem U'_nat_pos {R_nat k : ℕ} (hR : 1 ≤ R_nat) (hk : 1 ≤ k) : 1 ≤ U'_nat R_nat k := by
  unfold U'_nat
  have h1 : 1 ≤ R_nat ^ (k + 5) := Nat.one_le_pow _ _ hR
  have h2 : 1 ≤ k ^ 2 := by nlinarith
  exact Nat.mul_le_mul h1 h2

theorem U'_nat_cast (R_nat : ℕ) (hR : 960 ≤ R_nat) {k : ℕ} (hk : 1 ≤ k) :
    ((U'_nat R_nat k : ℕ) : ℝ) = (natParamsShift2 R_nat hR).U' k := by
  rw [(natParamsShift2 R_nat hR).U'_eq hk]
  unfold U'_nat natParamsShift2
  push_cast
  rfl

theorem Q_nat_mul_eq_U'_nat (R_nat k : ℕ) :
    U'_nat R_nat k = R_nat ^ 2 * k ^ 2 * Q_nat R_nat k := by
  unfold U'_nat Q_nat
  have hexp : k + 5 = (k + 3) + 2 := by omega
  rw [hexp, pow_add]
  ring

theorem Q_nat_le_U'_nat {R_nat k : ℕ} (hR : 1 ≤ R_nat) (hk : 1 ≤ k) :
    Q_nat R_nat k ≤ U'_nat R_nat k := by
  rw [Q_nat_mul_eq_U'_nat]
  have hR2 : 1 ≤ R_nat ^ 2 := Nat.one_le_pow 2 R_nat hR
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hR2 hk2)

/-- Elementary growth bound: `k ≤ R ^ k` for every `k : ℕ` and `R ≥ 2`. -/
lemma nat_le_pow_self {R : ℕ} (hR : 2 ≤ R) : ∀ k : ℕ, k ≤ R ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := nat_le_pow_self hR k
    rw [pow_succ]
    have hp : 1 ≤ R ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Elementary `Nat.clog 2` bound for `U'_nat`:
`Nat.clog 2 (U'_nat R_nat k) ≤ (k + 5) * Nat.clog 2 R_nat + 2 * k`. -/
theorem clog_two_U'_nat_le (R_nat k : ℕ) :
    Nat.clog 2 (U'_nat R_nat k) ≤ (k + 5) * Nat.clog 2 R_nat + 2 * k := by
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  unfold U'_nat
  have h1 : R_nat ≤ 2 ^ Nat.clog 2 R_nat := Nat.le_pow_clog (by norm_num : 1 < 2) R_nat
  have h2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hpow1 : R_nat ^ (k + 5) ≤ (2 ^ Nat.clog 2 R_nat) ^ (k + 5) := Nat.pow_le_pow_left h1 _
  have hpow2 : k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left h2 2
  calc R_nat ^ (k + 5) * k ^ 2
      ≤ (2 ^ Nat.clog 2 R_nat) ^ (k + 5) * (2 ^ k) ^ 2 := Nat.mul_le_mul hpow1 hpow2
    _ = 2 ^ ((k + 5) * Nat.clog 2 R_nat + 2 * k) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (Nat.clog 2 R_nat) (k + 5), mul_comm k 2]

/-- Coarse polynomial bound `Nat.clog 2 (U'_nat R_nat k) ≤ 8 * R_nat ^ (k + 1)` for `k ≥ 1`, `R ≥ 2`. -/
theorem clog_two_U'_nat_le_eight_pow {R_nat k : ℕ} (hR : 2 ≤ R_nat) (hk : 1 ≤ k) :
    Nat.clog 2 (U'_nat R_nat k) ≤ 8 * R_nat ^ (k + 1) := by
  have h1 := clog_two_U'_nat_le R_nat k
  have hclogR : Nat.clog 2 R_nat ≤ R_nat :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hkpow : k ≤ R_nat ^ k := nat_le_pow_self hR k
  have hstep1 : (k + 5) * Nat.clog 2 R_nat + 2 * k ≤ 8 * k * R_nat := by
    have hmul : (k + 5) * Nat.clog 2 R_nat ≤ (k + 5) * R_nat := Nat.mul_le_mul_left _ hclogR
    nlinarith
  have hstep2 : 8 * k * R_nat ≤ 8 * R_nat ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  omega

/-- Coarse polynomial bound at `k + 1`: `Nat.clog 2 (U'_nat R_nat (k + 1)) ≤ 16 * R_nat ^ (k + 1)`. -/
theorem clog_two_U'_nat_succ_le {R_nat k : ℕ} (hR : 2 ≤ R_nat) (hk : 1 ≤ k) :
    Nat.clog 2 (U'_nat R_nat (k + 1)) ≤ 16 * R_nat ^ (k + 1) := by
  have h1 := clog_two_U'_nat_le R_nat (k + 1)
  have hclogR : Nat.clog 2 R_nat ≤ R_nat :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hkpow : k ≤ R_nat ^ k := nat_le_pow_self hR k
  have hstep1 : (k + 1 + 5) * Nat.clog 2 R_nat + 2 * (k + 1) ≤ 16 * k * R_nat := by
    have hmul : (k + 1 + 5) * Nat.clog 2 R_nat ≤ (k + 1 + 5) * R_nat := Nat.mul_le_mul_left _ hclogR
    nlinarith
  have hstep2 : 16 * k * R_nat ≤ 16 * R_nat ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  omega

/-- Bridge between `Nat.clog 2 n` and `Real.logb 2 (n : ℝ)`: for every `n ≥ 1`,
`(Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1`. -/
theorem nat_clog_two_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.clog 2 n : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hn2 : 1 < n := by omega
    have hc_pos : 1 ≤ Nat.clog 2 n := by
      have : 0 < Nat.clog 2 n := (Nat.clog_pos (by norm_num : 1 < 2) hn2)
      omega
    have hlt_nat : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hlt_real : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ) := by
      exact_mod_cast le_of_lt hlt_nat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1)) hlt_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hcast : (((Nat.clog 2 n - 1 : ℕ) : ℝ)) + 1 = ((Nat.clog 2 n : ℕ) : ℝ) := by
      have : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
      exact_mod_cast this
    linarith

/-- Per-level cell capacity matching `Sec09.Cond9_20.cap_lb` at level `k`:
`levelCellCap c₁ c₂ CapUniv R_nat k = c₁ * Nat.clog 2 (U'_nat R_nat k) + CapUniv + c₂`. -/
def levelCellCap (c₁ c₂ CapUniv R_nat k : ℕ) : ℕ :=
  c₁ * Nat.clog 2 (U'_nat R_nat k) + CapUniv + c₂

/-- **Headline Quantitative Theorem 1 (`colony_satisfies_cond9_20_all_levels`):**
For ANY fixed Section 9 interpreter constants `(c₁, c₂, CapUniv, interprCoe)` and ANY fixed
program length `progLen` (in particular `colonyProgLen`), there exists an explicit threshold
`R_min ≥ 960` such that for EVERY `R_nat ≥ R_min` and EVERY level `k ≥ 1`:
**`Sec09.Cond9_20 c₁ c₂ CapUniv interprCoe progLen (Cap_cell k) (Cap_cell (k + 1)) (Q_nat R_nat k) (U'_nat R_nat k)`**
holds (ALL three conditions `cap_lb`, `col_lb`, `per_lb` simultaneously)! -/
theorem colony_satisfies_cond9_20_all_levels
    (c₁ c₂ CapUniv interprCoe progLen : ℕ) :
    ∃ R_min : ℕ, 960 ≤ R_min ∧
      ∀ (R_nat : ℕ), R_min ≤ R_nat →
        ∀ (k : ℕ), 1 ≤ k →
          Cond9_20 c₁ c₂ CapUniv interprCoe progLen
            (levelCellCap c₁ c₂ CapUniv R_nat k)
            (levelCellCap c₁ c₂ CapUniv R_nat (k + 1))
            (Q_nat R_nat k) (U'_nat R_nat k) := by
  let A : ℕ := 16 * c₁ + CapUniv + c₂ + progLen + 9
  let R_min : ℕ := max 960 (max (interprCoe * A) (2 * interprCoe * (progLen + 1) ^ 2 * A))
  refine ⟨R_min, le_max_left _ _, ?_⟩
  intro R_nat hR k hk
  have hR960 : 960 ≤ R_nat := le_trans (le_max_left _ _) hR
  have hR_col : interprCoe * A ≤ R_nat :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR_per : 2 * interprCoe * (progLen + 1) ^ 2 * A ≤ R_nat :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hR2 : 2 ≤ R_nat := by omega
  have hpow_pos : 1 ≤ R_nat ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hclog_k : Nat.clog 2 (U'_nat R_nat k) ≤ 8 * R_nat ^ (k + 1) :=
    clog_two_U'_nat_le_eight_pow hR2 hk
  have hclog_k1 : Nat.clog 2 (U'_nat R_nat (k + 1)) ≤ 16 * R_nat ^ (k + 1) :=
    clog_two_U'_nat_succ_le hR2 hk
  have hCap2_le : levelCellCap c₁ c₂ CapUniv R_nat (k + 1) ≤ (16 * c₁ + CapUniv + c₂) * R_nat ^ (k + 1) := by
    unfold levelCellCap
    have hmul : c₁ * Nat.clog 2 (U'_nat R_nat (k + 1)) ≤ c₁ * (16 * R_nat ^ (k + 1)) :=
      Nat.mul_le_mul_left c₁ hclog_k1
    nlinarith
  have hSum_le :
      levelCellCap c₁ c₂ CapUniv R_nat (k + 1) + progLen + Nat.clog 2 (U'_nat R_nat k) + 1 ≤
      A * R_nat ^ (k + 1) := by
    dsimp only [A]
    nlinarith
  have hQ_eq : Q_nat R_nat k = R_nat ^ 2 * R_nat ^ (k + 1) := by
    unfold Q_nat
    rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
    ring
  refine ⟨le_rfl, ?_, ?_⟩
  · -- `col_lb`: `interprCoe * (Cap₂ + progLen + clog₂ U + 1) ≤ Q_k`
    calc interprCoe * (levelCellCap c₁ c₂ CapUniv R_nat (k + 1) + progLen +
            Nat.clog 2 (U'_nat R_nat k) + 1)
        ≤ interprCoe * (A * R_nat ^ (k + 1)) := Nat.mul_le_mul_left interprCoe hSum_le
      _ = (interprCoe * A) * R_nat ^ (k + 1) := by ring
      _ ≤ R_nat * R_nat ^ (k + 1) := Nat.mul_le_mul_right _ hR_col
      _ ≤ R_nat ^ 2 * R_nat ^ (k + 1) := by nlinarith
      _ = Q_nat R_nat k := hQ_eq.symm
  · -- `per_lb`: `3 * Q_k + interprCoe * (progLen + 1)^2 * Cap₂ ≤ U_k`
    have hU_eq : U'_nat R_nat k = R_nat ^ 2 * k ^ 2 * Q_nat R_nat k := Q_nat_mul_eq_U'_nat R_nat k
    have h3Q : 6 * Q_nat R_nat k ≤ U'_nat R_nat k := by
      rw [hU_eq]
      have hR2 : 6 ≤ R_nat ^ 2 := by nlinarith
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      have hfac : 6 ≤ R_nat ^ 2 * k ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right _ hfac
    have hCap2_A : levelCellCap c₁ c₂ CapUniv R_nat (k + 1) ≤ A * R_nat ^ (k + 1) := by
      dsimp only [A]; nlinarith
    have hterm2 : 2 * (interprCoe * (progLen + 1) ^ 2 * levelCellCap c₁ c₂ CapUniv R_nat (k + 1)) ≤
        U'_nat R_nat k := by
      have hU_pow : R_nat ^ 4 * R_nat ^ (k + 1) ≤ U'_nat R_nat k := by
        rw [hU_eq, hQ_eq]
        have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
        calc R_nat ^ 4 * R_nat ^ (k + 1)
            = R_nat ^ 2 * 1 * (R_nat ^ 2 * R_nat ^ (k + 1)) := by ring
          _ ≤ R_nat ^ 2 * k ^ 2 * (R_nat ^ 2 * R_nat ^ (k + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk2)
      calc 2 * (interprCoe * (progLen + 1) ^ 2 * levelCellCap c₁ c₂ CapUniv R_nat (k + 1))
          ≤ 2 * (interprCoe * (progLen + 1) ^ 2 * (A * R_nat ^ (k + 1))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hCap2_A)
        _ = (2 * interprCoe * (progLen + 1) ^ 2 * A) * R_nat ^ (k + 1) := by ring
        _ ≤ R_nat * R_nat ^ (k + 1) := Nat.mul_le_mul_right _ hR_per
        _ ≤ R_nat ^ 4 * R_nat ^ (k + 1) := by nlinarith [pow_pos (by omega : 0 < R_nat) 3]
        _ ≤ U'_nat R_nat k := hU_pow
    omega

/-- Concrete `colonyStateBits` fits inside `levelCellCap` at every level `k ≥ 1`. -/
theorem colonyStateBits_le_levelCellCap {c₁ c₂ CapUniv wUtil wPkt R_nat k : ℕ}
    (hc₁ : 2 ≤ c₁) (hc₂ : 51 + 2 * wUtil + 4 * wPkt ≤ c₂)
    (hR : 1 ≤ R_nat) (hk : 1 ≤ k) :
    colonyStateBits (Q_nat R_nat k) (U'_nat R_nat k) wUtil wPkt ≤
      levelCellCap c₁ c₂ CapUniv R_nat k := by
  have hQU : Q_nat R_nat k ≤ U'_nat R_nat k := Q_nat_le_U'_nat hR hk
  have h1 := colonyStateBits_le hQU wUtil wPkt
  unfold levelCellCap
  have hmul : 2 * Nat.clog 2 (U'_nat R_nat k) ≤ c₁ * Nat.clog 2 (U'_nat R_nat k) :=
    Nat.mul_le_mul_right _ hc₁
  omega

/-- **Headline Quantitative Theorem 2 (`colony_satisfies_lemma_11_6_and_theorem_9_2_all_levels`):**
Simultaneously proves for the concrete colony program (`colonyProgLen` desugared rules,
`colonyStateBits` state width) and `p := MainTheorems.natParamsShift2 R_nat hR` (for all
`R_nat ≥ R_min`) that at **EVERY amplifier level `k ≥ 1`**:
1. **ALL inequalities `(11.10)–(11.17)` of `Sec11.Params.lemma_11_6` & `λ < 2`** hold;
2. **`Sec09.Cond9_20`** (`cap_lb`, `col_lb`, `per_lb`) holds for `colonyProgLen`, `Q_k`, `U'_k`;
3. **State-capacity inclusion:** `colonyStateBits Q_k U'_k wUtil wPkt ≤ levelCellCap ... k` AND
   `((levelCellCap ... k : ℕ) : ℝ) ≤ p.Cap k`;
4. **Theorem 9.2 Word-Packed Amplifier Time & Space Budget:**
   - Space: `(interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ≤ p.Q k / 2`,
   - Time: `3 * p.Q k + (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 * (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ p.U' k`! -/
theorem colony_satisfies_lemma_11_6_and_theorem_9_2_all_levels
    (c₁ c₂ CapUniv interprCoe wUtil wPkt : ℕ)
    (hc₁ : 2 ≤ c₁) (hc₂ : 51 + 2 * wUtil + 4 * wPkt ≤ c₂) :
    ∃ (R_min : ℕ) (hMin : 960 ≤ R_min),
      ∀ (R_nat : ℕ) (hR : R_min ≤ R_nat),
        let hR960 : 960 ≤ R_nat := le_trans hMin hR
        let p := natParamsShift2 R_nat hR960
        ∀ {tLo₁ tHi₁ : ℝ}, 0 < tLo₁ → tHi₁ ≤ (3 / 2) * tLo₁ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
            p.lambda tLo₁ tHi₁ < 2 ∧
            ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
              Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
              (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 ∧
              (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 ∧
              ∀ k : ℕ, 1 ≤ k →
                (p.eps ε k ≤ ε ^ Params.decayExp k ∧
                 p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
                 p.Q k * p.Cap k ≥ p.Cap (k + 1) * (1 + p.delta (k + 1)) ∧
                 p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
                 p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) ∧
                 p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) ∧
                 p.U' k ≥ p.R * p.Q k / p.w k ∧
                 (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k)) ∧
                Cond9_20 c₁ c₂ CapUniv interprCoe colonyProgLen
                  (levelCellCap c₁ c₂ CapUniv R_nat k)
                  (levelCellCap c₁ c₂ CapUniv R_nat (k + 1))
                  (Q_nat R_nat k) (U'_nat R_nat k) ∧
                colonyStateBits (Q_nat R_nat k) (U'_nat R_nat k) wUtil wPkt ≤
                  levelCellCap c₁ c₂ CapUniv R_nat k ∧
                ((levelCellCap c₁ c₂ CapUniv R_nat k : ℕ) : ℝ) ≤ p.Cap k ∧
                (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ≤ p.Q k / 2 ∧
                3 * p.Q k + (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
                  (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ p.U' k := by
  obtain ⟨R₁, hR₁_960, hCond⟩ :=
    colony_satisfies_cond9_20_all_levels c₁ c₂ CapUniv interprCoe colonyProgLen
  let R_min : ℕ := max R₁ (max (2 * c₁ + CapUniv + c₂) (2 * interprCoe * (colonyProgLen + 1) ^ 2))
  have hRmin960 : 960 ≤ R_min := le_trans hR₁_960 (le_max_left _ _)
  refine ⟨R_min, hRmin960, ?_⟩
  intro R_nat hR
  dsimp only
  set hR960 : 960 ≤ R_nat := le_trans hRmin960 hR
  set p := natParamsShift2 R_nat hR960
  intro tLo₁ tHi₁ htLo htHi
  have hready := natParamsShift2_ready R_nat hR960
  have hR20 : 20 ≤ p.R := by linarith [hready.2.1]
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hlam, h116⟩ :=
    p.lemma_11_6 hready.1 hR20 hready.2.2.2 htLo htHi
  refine ⟨ε₀, hε₀_pos, hε₀_lt, hlam, ?_⟩
  intro ε hε_pos hε_le
  obtain ⟨hsum, htsum1, htsum2, hlevels⟩ := h116 ε hε_pos hε_le
  refine ⟨hsum, htsum1, htsum2, fun k hk => ?_⟩
  have hL := hlevels k hk
  have hR_ge_R1 : R₁ ≤ R_nat := le_trans (le_max_left _ _) hR
  have hR_ge_cap : 2 * c₁ + CapUniv + c₂ ≤ R_nat :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR_ge_t92 : 2 * interprCoe * (colonyProgLen + 1) ^ 2 ≤ R_nat :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  refine ⟨hL, hCond R_nat hR_ge_R1 k hk,
    colonyStateBits_le_levelCellCap hc₁ hc₂ (by omega) hk, ?_, ?_, ?_⟩
  · -- `((levelCellCap ... k : ℕ) : ℝ) ≤ p.Cap k`
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (p.U' k) := by
      have hU2 : (2 : ℝ) ≤ p.U' k := by
        rw [← U'_nat_cast R_nat hR960 hk]
        have : 2 ≤ U'_nat R_nat k := by
          unfold U'_nat
          have hpow : 960 ≤ R_nat ^ (k + 5) :=
            le_trans hR960 (Nat.le_self_pow (by omega) R_nat)
          have hk2 : 1 ≤ k ^ 2 := by nlinarith
          nlinarith
        exact_mod_cast this
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hU2
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hclog_le : ((Nat.clog 2 (U'_nat R_nat k) : ℕ) : ℝ) ≤ Real.logb 2 (p.U' k) + 1 := by
      rw [← U'_nat_cast R_nat hR960 hk]
      exact nat_clog_two_le_logb_add_one (U'_nat_pos (by omega) hk)
    have hR_cap_real : ((2 * c₁ + CapUniv + c₂ : ℕ) : ℝ) ≤ p.R := by
      change ((2 * c₁ + CapUniv + c₂ : ℕ) : ℝ) ≤ (R_nat : ℝ)
      exact_mod_cast hR_ge_cap
    have hcap_bound : ((levelCellCap c₁ c₂ CapUniv R_nat k : ℕ) : ℝ) ≤ p.R * Real.logb 2 (p.U' k) := by
      unfold levelCellCap
      push_cast at hR_cap_real ⊢
      have hc1_nn : (0 : ℝ) ≤ (c₁ : ℝ) := Nat.cast_nonneg c₁
      have hCU_nn : (0 : ℝ) ≤ (CapUniv : ℝ) := Nat.cast_nonneg CapUniv
      have hc2_nn : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg c₂
      nlinarith
    linarith [hL.2.1]
  · -- Space budget: `interprCoe * (colonyProgLen + 1) ≤ p.Q k / 2`
    have hQ_ge_R : p.R ≤ p.Q k := by
      rw [← Q_nat_cast R_nat hR960 k]
      change (R_nat : ℝ) ≤ ((R_nat ^ (k + 3) : ℕ) : ℝ)
      exact_mod_cast Nat.le_self_pow (by omega : k + 3 ≠ 0) R_nat
    have h1 : 2 * ((interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ)) ≤ p.R := by
      have hle_nat : 2 * (interprCoe * (colonyProgLen + 1)) ≤ R_nat := by
        have hsq : colonyProgLen + 1 ≤ (colonyProgLen + 1) ^ 2 := by nlinarith
        calc 2 * (interprCoe * (colonyProgLen + 1))
            = 2 * interprCoe * (colonyProgLen + 1) := by ring
          _ ≤ 2 * interprCoe * (colonyProgLen + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ ≤ R_nat := hR_ge_t92
      have hcast : ((2 * (interprCoe * (colonyProgLen + 1)) : ℕ) : ℝ) ≤ (R_nat : ℝ) := by
        exact_mod_cast hle_nat
      push_cast at hcast ⊢
      change _ ≤ (R_nat : ℝ)
      linarith
    linarith
  · -- Theorem 9.2 word-packed time budget:
    have hw_pos : 0 < p.w k := p.w_pos hk
    have hCap_pos : 0 < p.Cap k := by
      unfold Sec11.Params.Cap
      have := p.hc₀; have := p.B_pos k; have := p.delta_pos hk; positivity
    have hCap_ratio : p.Cap (k + 1) / (p.w k * p.Cap k) ≤ p.Q k / p.w k := by
      have h112 : p.Cap (k + 1) ≤ p.Q k * p.Cap k := by
        have hd : 0 < p.delta (k + 1) := p.delta_pos (by omega)
        have hCap1_nn : 0 ≤ p.Cap (k + 1) := by
          unfold Sec11.Params.Cap
          have := p.hc₀; have := p.B_pos (k + 1); positivity
        nlinarith [hL.2.2.1]
      rw [div_le_div_iff₀ (mul_pos hw_pos hCap_pos) hw_pos]
      nlinarith
    have h3Q : 3 * p.Q k ≤ p.U' k / 2 := by
      have hU_eq : p.U' k = p.R * p.Q k / p.w k := rfl
      have hw_le : p.w k ≤ 1 / p.R := by
        unfold Sec11.Params.w
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        exact one_div_le_one_div_of_le p.R_pos (by nlinarith [p.R_pos])
      have hQ_pos := p.Q_pos k
      have hR_pos := p.R_pos
      have hdiv : p.R ^ 2 * p.Q k ≤ p.U' k := by
        rw [hU_eq, le_div_iff₀ hw_pos]
        have hmul := mul_le_mul_of_nonneg_left hw_le (by positivity : 0 ≤ p.R ^ 2 * p.Q k)
        have hsimp : p.R ^ 2 * p.Q k * (1 / p.R) = p.R * p.Q k := by
          field_simp [hR_pos.ne']
        linarith
      have hR960_r : (960 : ℝ) ≤ p.R := hready.2.1
      have hR2_ge6 : (6 : ℝ) ≤ p.R ^ 2 := by nlinarith
      have h6 : 6 * p.Q k ≤ p.R ^ 2 * p.Q k := mul_le_mul_of_nonneg_right hR2_ge6 hQ_pos.le
      linarith
    have hT92_real : 2 * ((interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2) ≤ p.R := by
      have hcast : ((2 * interprCoe * (colonyProgLen + 1) ^ 2 : ℕ) : ℝ) ≤ (R_nat : ℝ) := by
        exact_mod_cast hR_ge_t92
      push_cast at hcast ⊢
      change _ ≤ (R_nat : ℝ)
      linarith
    have hterm2 : (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
        (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ p.U' k / 2 := by
      have hU_eq : p.U' k = p.R * (p.Q k / p.w k) := by
        unfold Sec11.Params.U'; ring
      have hQw_pos : 0 < p.Q k / p.w k := div_pos (p.Q_pos k) hw_pos
      have hcoeff_nn : 0 ≤ (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 := by positivity
      calc (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
            (p.Cap (k + 1) / (p.w k * p.Cap k))
          ≤ (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 * (p.Q k / p.w k) :=
            mul_le_mul_of_nonneg_left hCap_ratio hcoeff_nn
        _ ≤ (p.R / 2) * (p.Q k / p.w k) :=
            mul_le_mul_of_nonneg_right (by linarith) hQw_pos.le
        _ = p.U' k / 2 := by rw [hU_eq]; ring
    linarith

end QuantitativeVerification

end Gacs.Sec09.ColonyRuleProg
