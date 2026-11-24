import Gacs.Sec12_ProgramOutline
import Mathlib.Tactic

/-!
# Section 13: Local Consistency

Faithful Lean 4 formalization of Section 13 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 13.1 (Local maintenance):** `deltaConst = 5` (eq. (13.4)), `maxDepth = heal-span`
  (eq. (13.3)), locally maintained fields (`LocMaintField`, `LocMaintSpec`, Def. 13.1, Ex. 13.2),
  stability and simple stability of ages, covering bound for unstable ages, and Condition 13.3.
- **Section 13.2 (Fitting neighbors):**
  - Color fitting `ColorFit` (Def. 13.4), both Variant 1 (equality) and Variant 2 (`Color3 = {-1, 0, 1}`
    with `c ≤ d ≤ c + 1`), including the monotonicity & intermediate-zero theorem for `Color3` domains.
  - Time consistency (`SameWorkPeriod`, `StraddlesWorkPeriod`, `TimeConsistent`, Def. 13.5, eq. (13.2)).
  - Siblings (`Siblings`, Def. 13.6), symmetry, non-transitivity, and address-step modulo `Q`.
  - Domains, `n`-supports, relatives, full colonies, and depths (`Defs 13.7–13.8`).
  - Rules `Watch-depth` (Alg. 13.1), `Loc-maintain` (Alg. 13.2), `Frozen` (Def. 13.9),
    sub-rule `March` (Alg. 13.3), and Condition 13.10 (Address and Age).
- **Section 13.3 (Edges):**
  - Colony endcells (`e_{-1} = 0`, `e_1 = Q - 1`, eq. (14.2)) and germ endcells (`e'_{-1} = -2Q`,
    `e'_1 = 3Q - 1`, eq. (14.3)).
  - Protected and exposed edges (`Def 13.11` together with the germ edge rules of §14.4).
  - **`Lemma 13.12`** (propagation of exposed edges when a neighbor dies, with exact boundary
    hypotheses plus a machine-verified counterexample for the omitted `Age = grow-start` edge case).
  - Multi-domains (`Def 13.13`), equivalence with unions of adjacent domains meeting in protected
    colony endcells, and **`Lemma 13.14`** (parts (a) and (b), plus a machine-verified counterexample
    showing that in a doubly protected expanding germ domain the center cell at `⌊Q/2⌋` can exceed
    `grow-end` while both edge cells remain in `(0, grow-end]`).
-/

namespace Gacs.Sec13

open Gacs.Sec12

/-! ### Section 13.1: Local Maintenance (Definition 13.1, Example 13.2, Condition 13.3) -/

/-- Number of cells directly affected by a single damage event: `Δ = 5` (eq. (13.4), p. 125).
(Note: Def. 13.1 on p. 122 mistakenly cites `(15.3)` instead of `(13.4)`.) -/
def deltaConst : ℕ := 5

/-- Maximum tracked depth `max-depth = heal-span = 2Δ + 1` (eq. (13.3), Def. 13.7). -/
def maxDepth (c : ProgramConfig) : ℕ := c.healSpan

theorem maxDepth_ge_three (c : ProgramConfig) : 3 ≤ maxDepth c :=
  c.healSpan_ge_three

/-- The named locally maintained fields of Example 13.2. -/
inductive LocMaintField : Type
  | doomed     : LocMaintField
  | growing    : Dir → LocMaintField
  | plCommands : LocMaintField
  deriving DecidableEq, Repr

instance : Fintype LocMaintField where
  elems := {.doomed, .growing .left, .growing .right, .plCommands}
  complete := fun f => by
    cases f with
    | doomed | plCommands => simp
    | growing j => cases j <;> simp

/-- Specification of the update ages for a finite family `F` of locally maintained fields
(Definition 13.1). -/
structure LocMaintSpec (F : Type*) [Fintype F] [DecidableEq F] where
  updateAges : F → Finset ℕ

namespace LocMaintSpec

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- Union of all update ages across all locally maintained fields. -/
def allUpdateAges (spec : LocMaintSpec F) : Finset ℕ :=
  Finset.univ.biUnion spec.updateAges

/-- `n_{l-m}` (eq. (13.1)): number of update ages for locally maintained fields. -/
def nLM (spec : LocMaintSpec F) : ℕ :=
  spec.allUpdateAges.card

/-- Symmetric distance `|a - b|` on natural numbers. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem natDist_symm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

theorem natDist_self (a : ℕ) : natDist a a = 0 := by
  unfold natDist; omega

theorem natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist; omega

/-- Age `n` is at distance `≥ Δ` from age `u`. -/
def ageFarFrom (Δ u n : ℕ) : Prop :=
  Δ ≤ natDist n u

instance (Δ u n : ℕ) : Decidable (ageFarFrom Δ u n) := by
  unfold ageFarFrom; infer_instance

/-- **Definition 13.1:** Age `n` is *stable for field `f`* iff `n` is at distance `≥ Δ`
from every update age of `f`. -/
def isStableFor (Δ : ℕ) (spec : LocMaintSpec F) (f : F) (n : ℕ) : Prop :=
  ∀ u ∈ spec.updateAges f, ageFarFrom Δ u n

instance (Δ : ℕ) (spec : LocMaintSpec F) (f : F) (n : ℕ) :
    Decidable (spec.isStableFor Δ f n) := by
  unfold isStableFor; infer_instance

/-- **Definition 13.1:** Age `n` is *simply stable* iff it is stable for all locally maintained
fields and at distance `≥ Δ` from `0`, `compute-start`, and `grow-end`. -/
def isSimplyStable (c : ProgramConfig) (spec : LocMaintSpec F) (n : ℕ) : Prop :=
  (∀ f : F, spec.isStableFor c.Delta f n) ∧
  ageFarFrom c.Delta 0 n ∧
  ageFarFrom c.Delta c.computeStart n ∧
  ageFarFrom c.Delta c.growEnd n

/-- Unstable window around a single update age `u`: `[u + 1 - Δ, u + Δ)`. -/
def unstableWindow (Δ u : ℕ) : Finset ℕ :=
  Finset.Ico (u + 1 - Δ) (u + Δ)

theorem mem_unstableWindow_iff {Δ u n : ℕ} (_hΔ : 1 ≤ Δ) :
    n ∈ unstableWindow Δ u ↔ ¬ ageFarFrom Δ u n := by
  unfold unstableWindow ageFarFrom natDist
  simp only [Finset.mem_Ico, not_le]
  omega

theorem card_unstableWindow_le (Δ u : ℕ) :
    (unstableWindow Δ u).card ≤ 2 * Δ := by
  unfold unstableWindow
  rw [Nat.card_Ico]
  omega

/-- **Remark after Definition 13.1 (p. 122):** Every age `n` unstable for some locally maintained
field lies in the union of `n_{l-m}` intervals of size `≤ 2Δ` each. -/
theorem unstable_ages_covered {Δ : ℕ} (hΔ : 1 ≤ Δ) (spec : LocMaintSpec F) {n : ℕ}
    (hu : ∃ f : F, ¬ spec.isStableFor Δ f n) :
    n ∈ spec.allUpdateAges.biUnion (unstableWindow Δ) := by
  rcases hu with ⟨f, hf⟩
  unfold isStableFor at hf
  push Not at hf
  rcases hf with ⟨u, hu_mem, hnear⟩
  refine Finset.mem_biUnion.mpr ⟨u, ?_, (mem_unstableWindow_iff hΔ).mpr hnear⟩
  exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hu_mem⟩

/-- Cardinality bound on all ages unstable for at least one locally maintained field:
at most `n_{l-m} * (2Δ)`. -/
theorem card_unstable_ages_le (Δ : ℕ) (spec : LocMaintSpec F) :
    (spec.allUpdateAges.biUnion (unstableWindow Δ)).card ≤ spec.nLM * (2 * Δ) := by
  calc (spec.allUpdateAges.biUnion (unstableWindow Δ)).card
      ≤ ∑ u ∈ spec.allUpdateAges, (unstableWindow Δ u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ spec.allUpdateAges, (2 * Δ) :=
        Finset.sum_le_sum fun u _ => card_unstableWindow_le Δ u
    _ = spec.nLM * (2 * Δ) := by simp [nLM]

/-- Every non-simply-stable age lies in the union of `allUpdateAges ∪ {0, computeStart, growEnd}`
windows of width `≤ 2Δ`. -/
theorem not_simplyStable_covered (c : ProgramConfig) (spec : LocMaintSpec F) {n : ℕ}
    (hn : ¬ spec.isSimplyStable c n) :
    n ∈ (spec.allUpdateAges ∪ {0, c.computeStart, c.growEnd}).biUnion (unstableWindow c.Delta) := by
  unfold isSimplyStable at hn
  by_cases h1 : ∀ f : F, spec.isStableFor c.Delta f n
  · by_cases h2 : ageFarFrom c.Delta 0 n
    · by_cases h3 : ageFarFrom c.Delta c.computeStart n
      · have h4 : ¬ ageFarFrom c.Delta c.growEnd n := fun h => hn ⟨h1, h2, h3, h⟩
        exact Finset.mem_biUnion.mpr
          ⟨c.growEnd, by simp, (mem_unstableWindow_iff c.hDelta).mpr h4⟩
      · exact Finset.mem_biUnion.mpr
          ⟨c.computeStart, by simp, (mem_unstableWindow_iff c.hDelta).mpr h3⟩
    · exact Finset.mem_biUnion.mpr
        ⟨0, by simp, (mem_unstableWindow_iff c.hDelta).mpr h2⟩
  · push Not at h1
    have hmem := unstable_ages_covered c.hDelta spec h1
    rcases Finset.mem_biUnion.mp hmem with ⟨u, hu, hwin⟩
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ hu, hwin⟩

end LocMaintSpec

/-- Default specification for the Example 13.2 locally maintained fields, satisfying
Condition 13.3 (`0` is an update age for every locally maintained field other than `Doomed`,
and `proc-payload-start` is the update age for `Doomed` and `Growing_j`). -/
def defaultLocMaintSpec (c : ProgramConfig) (plCmdAges : Finset ℕ) :
    LocMaintSpec LocMaintField where
  updateAges
    | .doomed     => {c.procPayloadStart}
    | .growing _  => {0, c.procPayloadStart}
    | .plCommands => insert 0 plCmdAges

/-- **Condition 13.3 (Locally maintained fields):**
(1) Age `0` is an update age for every locally maintained field other than `Doomed`.
(2) Whenever `Doomed = true`, `Growing_j = false` for both `j ∈ {-1, 1}`. -/
def SatisfiesCond13_3_Spec (spec : LocMaintSpec LocMaintField) : Prop :=
  ∀ f : LocMaintField, f ≠ .doomed → 0 ∈ spec.updateAges f

def SatisfiesCond13_3_Cell {P R U M W C : Type*} (s : CellState P R U M W C) : Prop :=
  s.doomed = true → ∀ j : Dir, s.growing j = false

theorem defaultLocMaintSpec_cond13_3 (c : ProgramConfig) (plCmdAges : Finset ℕ) :
    SatisfiesCond13_3_Spec (defaultLocMaintSpec c plCmdAges) := by
  intro f hf
  cases f with
  | doomed => exact absurd rfl hf
  | growing j => simp [defaultLocMaintSpec]
  | plCommands => simp [defaultLocMaintSpec]

/-! ### Section 13.2: Extended Cell State, Color Fitting, Time Consistency, Siblings -/

/-- Extended cell state combining Section 12's `CellState` with the Section 13 fields:
`Pl-commands` (Ex. 13.2), germ fields `G-size` and `Dominant` (Def. 13.6(4) / §14.4),
depth trackers `Depth_j` and `Depth_{j,F}` (Def. 13.8), and `Frozen` (Def. 13.9). -/
structure ExtCellState (P R U M W C PlCmd : Type*) where
  base       : CellState P R U M W C
  plCommands : PlCmd
  gSize      : ℕ
  dominant   : Bool
  depth      : Dir → ℕ
  depthField : Dir → LocMaintField → ℕ
  frozen     : ℤ

namespace ExtCellState

variable {P R U M W C PlCmd : Type*}

/-- Read the value of a locally maintained field (encoded as a sum type). -/
def locMaintVal (s : ExtCellState P R U M W C PlCmd) : LocMaintField → Bool ⊕ PlCmd
  | .doomed     => Sum.inl s.base.doomed
  | .growing j  => Sum.inl (s.base.growing j)
  | .plCommands => Sum.inr s.plCommands

/-- Write the value of a locally maintained field from another cell `s'`. -/
def copyLocMaintField (s s' : ExtCellState P R U M W C PlCmd) :
    LocMaintField → ExtCellState P R U M W C PlCmd
  | .doomed     => { s with base := { s.base with doomed := s'.base.doomed } }
  | .growing j  =>
      { s with base := { s.base with growing := fun d =>
          if d = j then s'.base.growing j else s.base.growing d } }
  | .plCommands => { s with plCommands := s'.plCommands }

theorem locMaintVal_copyLocMaintField_self (s s' : ExtCellState P R U M W C PlCmd)
    (f : LocMaintField) :
    (s.copyLocMaintField s' f).locMaintVal f = s'.locMaintVal f := by
  cases f <;> simp [copyLocMaintField, locMaintVal]

/-- **Definition 13.9:** A cell is *frozen* iff `Frozen ≠ 0`. -/
def isFrozen (s : ExtCellState P R U M W C PlCmd) : Prop :=
  s.frozen ≠ 0

instance (s : ExtCellState P R U M W C PlCmd) : Decidable s.isFrozen := by
  unfold isFrozen; infer_instance

/-- Validity of `Frozen ∈ [-Δ, Δ] ∩ ℤ` (Def. 13.9). -/
def validFrozen (c : ProgramConfig) (s : ExtCellState P R U M W C PlCmd) : Prop :=
  -(c.Delta : ℤ) ≤ s.frozen ∧ s.frozen ≤ (c.Delta : ℤ)

/-- Validity of tracked depth fields `Depth_j, Depth_{j,F} ∈ {1, ..., max-depth}` (Def. 13.8). -/
def validDepths (c : ProgramConfig) (s : ExtCellState P R U M W C PlCmd) : Prop :=
  (∀ j, 1 ≤ s.depth j ∧ s.depth j ≤ maxDepth c) ∧
  (∀ j f, 1 ≤ s.depthField j f ∧ s.depthField j f ≤ maxDepth c)

/-- Kill an extended cell (turning it `Latent` while preserving `Color`, Def. 12.4 / §13.2). -/
def kill (s : ExtCellState P R U M W C PlCmd) : ExtCellState P R U M W C PlCmd :=
  { s with base := s.base.kill }

@[simp] theorem kill_kind (s : ExtCellState P R U M W C PlCmd) : s.kill.base.kind = .latent := rfl
@[simp] theorem kill_color (s : ExtCellState P R U M W C PlCmd) : s.kill.base.color = s.base.color := rfl

end ExtCellState

/-! #### Color Fitting (Definition 13.4) -/

/-- **Definition 13.4:** Color fitting relation `Fit_1(c, d)` for adjacent cells `x < y`,
with `Fit_{-1}(c, d) = Fit_1(d, c)`. -/
structure ColorFit (C : Type*) where
  fit1 : C → C → Prop

namespace ColorFit

/-- Directional color fitting `Fit_j(c, d)`: `Fit_1(c, d)` for `j = right`, `Fit_1(d, c)` for `j = left`. -/
def fitDir {C : Type*} (cf : ColorFit C) : Dir → C → C → Prop
  | .right, c, d => cf.fit1 c d
  | .left,  c, d => cf.fit1 d c

/-- Symmetry of directional color fitting: `Fit_j(c, d) ↔ Fit_{-j}(d, c)`. -/
theorem fitDir_symm {C : Type*} (cf : ColorFit C) (j : Dir) (c d : C) :
    cf.fitDir j c d ↔ cf.fitDir j.neg d c := by
  cases j <;> rfl

/-- Variant 1 of Definition 13.4 (used in Theorems 3.1, 3.2, 7.4): `Fit_1(c, d) ↔ c = d`. -/
def eqFit (C : Type*) : ColorFit C where
  fit1 c d := c = d

theorem eqFit_fitDir_iff {C : Type*} (j : Dir) (c d : C) :
    (eqFit C).fitDir j c d ↔ c = d := by
  cases j <;> simp [fitDir, eqFit, eq_comm]

end ColorFit

/-- Three-color palette `{-1, 0, 1}` of Variant 2 in Definition 13.4 (used in Theorems 3.4, 7.6). -/
inductive Color3 : Type
  | neg  : Color3   -- -1 (left exterior)
  | zero : Color3   --  0 (payload computation area)
  | pos  : Color3   -- +1 (right exterior)
  deriving DecidableEq, Repr

namespace Color3

def toInt : Color3 → ℤ
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

theorem toInt_injective : Function.Injective toInt := by
  intro a b h; cases a <;> cases b <;> simp [toInt] at h ⊢

/-- Variant 2 of Definition 13.4: `Fit_1(c, d) ↔ c ≤ d ≤ c + 1`. -/
def fit : ColorFit Color3 where
  fit1 c d := c.toInt ≤ d.toInt ∧ d.toInt ≤ c.toInt + 1

/-- **Remark after Definition 13.7 (p. 124), part 1:** Along any fitting chain of `Color3`
values, colors are monotone non-decreasing from left to right. -/
theorem chain_monotone {m : ℕ} {cs : ℕ → Color3}
    (hfit : ∀ k, k + 1 < m → fit.fit1 (cs k) (cs (k + 1))) :
    ∀ i j, i ≤ j → j < m → (cs i).toInt ≤ (cs j).toInt := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ k ih =>
    by_cases hle : i ≤ k
    · exact le_trans (ih hle (by omega)) (hfit k hj).1
    · have hi : i = k + 1 := by omega
      rw [hi]

/-- **Remark after Definition 13.7 (p. 124), part 2:** If a fitting chain of `Color3` values
contains both `-1` and `+1`, then `0` must appear strictly between them (and `-1` precedes `+1`). -/
theorem chain_intermediate_zero {m : ℕ} {cs : ℕ → Color3}
    (hfit : ∀ k, k + 1 < m → fit.fit1 (cs k) (cs (k + 1)))
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (hneg : cs i = .neg) (hpos : cs j = .pos) :
    i < j ∧ ∃ k, i < k ∧ k < j ∧ cs k = .zero := by
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := by omega
    have hmono := chain_monotone hfit j i hji hi
    rw [hneg, hpos] at hmono
    norm_num [toInt] at hmono
  refine ⟨hij, ?_⟩
  -- Induct on j - i to find the first step leaving neg
  suffices ∀ d, ∀ a b, a < m → b < m → b = a + d → cs a = .neg → cs b = .pos →
      ∃ k, a < k ∧ k < b ∧ cs k = .zero by
    exact this (j - i) i j hi hj (by omega) hneg hpos
  intro d
  induction d with
  | zero =>
    intro a b _ _ hba ha hb
    subst hba; rw [ha] at hb; cases hb
  | succ d ih =>
    intro a b ha hb hba hca hcb
    have ha1 : a + 1 < m := by omega
    have hstep := hfit a ha1
    rw [hca] at hstep
    cases hnext : cs (a + 1) with
    | neg =>
      have hd : d ≠ 0 := by
        intro hd0; subst hd0; rw [hba] at hcb; rw [hnext] at hcb; cases hcb
      obtain ⟨k, hk1, hk2, hck⟩ := ih (a + 1) b ha1 hb (by omega) hnext hcb
      exact ⟨k, by omega, hk2, hck⟩
    | zero =>
      have hlt : a + 1 < b := by
        by_contra h
        have heq : a + 1 = b := by omega
        rw [heq, hcb] at hnext; cases hnext
      exact ⟨a + 1, by omega, hlt, hnext⟩
    | pos =>
      exfalso
      rw [hnext] at hstep
      simp [fit, toInt] at hstep

end Color3

/-! #### Addresses, Colony Endcells, Germ Endcells, and Center Distance -/

/-- Colony endcell address modulo `Q` (Definition 14.9, eq. (14.2)): `e_{-1} = 0`, `e_1 = Q - 1`. -/
def endAddr (Q : ℕ) : Dir → ℤ
  | .left  => 0
  | .right => (Q : ℤ) - 1

/-- Cell address `addr` is a colony endcell in direction `j` iff `addr ≡ e_j (mod Q)`. -/
def IsColonyEndcell (Q : ℕ) (j : Dir) (addr : ℤ) : Prop :=
  addr % (Q : ℤ) = endAddr Q j

instance (Q : ℕ) (j : Dir) (addr : ℤ) : Decidable (IsColonyEndcell Q j addr) := by
  unfold IsColonyEndcell; infer_instance

/-- Germ growth target endcell address (Section 14.4, eq. (14.3)):
`e'_{-1} = -2Q`, `e'_1 = 3Q - 1`. -/
def germEndAddr (Q : ℕ) : Dir → ℤ
  | .left  => -2 * (Q : ℤ)
  | .right => 3 * (Q : ℤ) - 1

theorem isColonyEndcell_germEndAddr {Q : ℕ} (hQ : 1 ≤ Q) (j : Dir) :
    IsColonyEndcell Q j (germEndAddr Q j) := by
  cases j with
  | left =>
    unfold IsColonyEndcell germEndAddr endAddr
    have : (-2 * (Q : ℤ)) = 0 + (-2) * (Q : ℤ) := by ring
    rw [this, Int.add_mul_emod_self_right]
    simp
  | right =>
    unfold IsColonyEndcell germEndAddr endAddr
    have : (3 * (Q : ℤ) - 1) = ((Q : ℤ) - 1) + 2 * (Q : ℤ) := by ring
    rw [this, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem isColonyEndcell_inner_iff {Q : ℕ} {addr : ℤ} (hin : IsInnerAddr Q addr) (j : Dir) :
    IsColonyEndcell Q j addr ↔ addr = endAddr Q j := by
  unfold IsColonyEndcell
  rw [Int.emod_eq_of_lt hin.1 hin.2]

theorem isColonyEndcell_leftGrowth_iff {Q : ℕ} {addr : ℤ} (h : IsGrowthAddr Q .left addr) :
    IsColonyEndcell Q .left addr ↔ addr = -(Q : ℤ) := by
  unfold IsColonyEndcell endAddr IsGrowthAddr at *
  constructor
  · intro hmod
    have h1 : (addr + (Q : ℤ)) % (Q : ℤ) = 0 := by
      rw [Int.add_emod_right]; exact hmod
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
    omega
  · intro heq; rw [heq]; simp

theorem isColonyEndcell_rightGrowth_iff {Q : ℕ} {addr : ℤ} (h : IsGrowthAddr Q .right addr) :
    IsColonyEndcell Q .right addr ↔ addr = 2 * (Q : ℤ) - 1 := by
  unfold IsColonyEndcell endAddr IsGrowthAddr at *
  constructor
  · intro hmod
    have h1 : (addr - (Q : ℤ)) % (Q : ℤ) = (Q : ℤ) - 1 := by
      have : addr - (Q : ℤ) = addr + (-1) * (Q : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]; exact hmod
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
    omega
  · intro heq
    rw [heq]
    have : 2 * (Q : ℤ) - 1 = ((Q : ℤ) - 1) + 1 * (Q : ℤ) := by ring
    rw [this, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem not_isColonyEndcell_channel {Q : ℕ} (_hQ : 2 ≤ Q) {j : Dir} {addr : ℤ}
    (h : IsChannelAddr Q j addr) : ¬ IsColonyEndcell Q j addr := by
  cases j with
  | left =>
    have hg := isGrowthAddr_of_isChannelAddr h
    rw [isColonyEndcell_leftGrowth_iff hg]
    unfold IsChannelAddr at h; omega
  | right =>
    have hg := isGrowthAddr_of_isChannelAddr h
    rw [isColonyEndcell_rightGrowth_iff hg]
    unfold IsChannelAddr at h; omega

/-- Center address `⌊Q/2⌋` of a colony (Definition 13.5). -/
def centerAddr (Q : ℕ) : ℤ := ((Q / 2 : ℕ) : ℤ)

/-- Distance `|addr - ⌊Q/2⌋|` from the colony center (Definition 13.5). -/
def distCenter (Q : ℕ) (addr : ℤ) : ℕ := Int.natAbs (addr - centerAddr Q)

/-- Two consecutive addresses never have the same distance to `⌊Q/2⌋`. -/
theorem distCenter_ne_of_step (Q : ℕ) (a : ℤ) (j : Dir) :
    distCenter Q a ≠ distCenter Q (a + j.sign) := by
  unfold distCenter
  cases j <;> simp [Dir.sign] <;> omega

theorem distCenter_lt_of_left_of_center {Q : ℕ} {a : ℤ} (h : a < centerAddr Q) :
    distCenter Q (a + 1) < distCenter Q a := by
  unfold distCenter; omega

theorem distCenter_lt_of_right_of_center {Q : ℕ} {a : ℤ} (h : centerAddr Q < a) :
    distCenter Q (a - 1) < distCenter Q a := by
  unfold distCenter; omega

theorem distCenter_inner_le (Q : ℕ) {a : ℤ} (hin : IsInnerAddr Q a) :
    distCenter Q a ≤ Q / 2 := by
  unfold distCenter centerAddr IsInnerAddr at *; omega

theorem distCenter_inner_lt_outer_of_mod_ne {Q : ℕ} {a₁ a₂ : ℤ}
    (hin : IsInnerAddr Q a₁) (hout : IsOuterAddr Q a₂) (hne : a₁ % (Q : ℤ) ≠ a₂ % (Q : ℤ)) :
    distCenter Q a₁ < distCenter Q a₂ := by
  unfold distCenter centerAddr IsInnerAddr IsOuterAddr at *
  rcases hout with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · omega
  · by_cases ha2 : a₂ = (Q : ℤ)
    · have ha1ne0 : a₁ ≠ 0 := by
        intro h0
        apply hne
        rw [h0, ha2]; simp
      omega
    · omega

/-- Adjacent cells `x` and `x + j*B` belong to the same colony iff `a₂ % Q = a₁ % Q + j.sign`
(with `0 ≤ a₁ % Q + j.sign < Q`). -/
theorem same_colonyBase_neighbor_iff {B Q : ℕ} (hB : 0 < B) (_hQ : 0 < Q)
    (x a₁ a₂ : ℤ) (j : Dir) :
    colonyBase B Q x a₁ = colonyBase B Q (x + j.sign * (B : ℤ)) a₂ ↔
    a₂ % (Q : ℤ) = a₁ % (Q : ℤ) + j.sign := by
  unfold colonyBase
  have hB' : (B : ℤ) ≠ 0 := by positivity
  constructor
  · intro h
    have hmul : (a₂ % (Q : ℤ) - (a₁ % (Q : ℤ) + j.sign)) * (B : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact absurd h0 hB'
  · intro h; rw [h]; ring

theorem same_colonyBase_not_endcell {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    {x a₁ a₂ : ℤ} {j : Dir}
    (hcol : colonyBase B Q x a₁ = colonyBase B Q (x + j.sign * (B : ℤ)) a₂) :
    ¬ IsColonyEndcell Q j a₁ := by
  have hstep := (same_colonyBase_neighbor_iff hB hQ x a₁ a₂ j).mp hcol
  have hQpos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hlo : 0 ≤ a₂ % (Q : ℤ) := Int.emod_nonneg a₂ hQpos.ne'
  have hhi : a₂ % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos a₂ hQpos
  unfold IsColonyEndcell endAddr
  cases j <;> simp [Dir.sign] at hstep ⊢ <;> omega

/-! #### Time Consistency (Definition 13.5, Eq. (13.2)) -/

/-- **Definition 13.5 (eq. (13.2)):** Two adjacent cells belong to the *same work period*
when the one closer to `⌊Q/2⌋` has age at least that of the farther one, exceeding it by at most `1`. -/
def SameWorkPeriod (Q : ℕ) (a₁ : ℤ) (age₁ : ℕ) (a₂ : ℤ) (age₂ : ℕ) : Prop :=
  (distCenter Q a₁ < distCenter Q a₂ ∧ age₂ ≤ age₁ ∧ age₁ ≤ age₂ + 1) ∨
  (distCenter Q a₂ < distCenter Q a₁ ∧ age₁ ≤ age₂ ∧ age₂ ≤ age₁ + 1)

/-- **Definition 13.5:** Two adjacent cells *straddle a work period boundary* when the one
closer to `⌊Q/2⌋` has `Age = 0` and the farther one has `Age = U - 1`. -/
def StraddlesWorkPeriod (c : ProgramConfig) (a₁ : ℤ) (age₁ : ℕ) (a₂ : ℤ) (age₂ : ℕ) : Prop :=
  (distCenter c.Q a₁ < distCenter c.Q a₂ ∧ age₁ = 0 ∧ age₂ + 1 = c.U) ∨
  (distCenter c.Q a₂ < distCenter c.Q a₁ ∧ age₂ = 0 ∧ age₁ + 1 = c.U)

/-- **Definition 13.5:** Two adjacent cells are *time-consistent*. -/
def TimeConsistent (c : ProgramConfig) (a₁ : ℤ) (age₁ : ℕ) (a₂ : ℤ) (age₂ : ℕ) : Prop :=
  SameWorkPeriod c.Q a₁ age₁ a₂ age₂ ∨ StraddlesWorkPeriod c a₁ age₁ a₂ age₂

theorem sameWorkPeriod_symm (Q : ℕ) (a₁ : ℤ) (age₁ : ℕ) (a₂ : ℤ) (age₂ : ℕ) :
    SameWorkPeriod Q a₁ age₁ a₂ age₂ ↔ SameWorkPeriod Q a₂ age₂ a₁ age₁ := by
  unfold SameWorkPeriod; tauto

theorem straddlesWorkPeriod_symm (c : ProgramConfig) (a₁ : ℤ) (age₁ : ℕ) (a₂ : ℤ) (age₂ : ℕ) :
    StraddlesWorkPeriod c a₁ age₁ a₂ age₂ ↔ StraddlesWorkPeriod c a₂ age₂ a₁ age₁ := by
  unfold StraddlesWorkPeriod; tauto

theorem timeConsistent_symm (c : ProgramConfig) (a₁ : ℤ) (age₁ : ℕ) (a₂ : ℤ) (age₂ : ℕ) :
    TimeConsistent c a₁ age₁ a₂ age₂ ↔ TimeConsistent c a₂ age₂ a₁ age₁ := by
  unfold TimeConsistent
  rw [sameWorkPeriod_symm, straddlesWorkPeriod_symm]

theorem sameWorkPeriod_of_dist_lt {Q : ℕ} {a₁ a₂ : ℤ} {age₁ age₂ : ℕ}
    (h : SameWorkPeriod Q a₁ age₁ a₂ age₂) (hlt : distCenter Q a₁ < distCenter Q a₂) :
    age₂ ≤ age₁ ∧ age₁ ≤ age₂ + 1 := by
  rcases h with ⟨_, h1, h2⟩ | ⟨hgt, _, _⟩
  · exact ⟨h1, h2⟩
  · omega

theorem sameWorkPeriod_age_diff_le_one {Q : ℕ} {a₁ a₂ : ℤ} {age₁ age₂ : ℕ}
    (h : SameWorkPeriod Q a₁ age₁ a₂ age₂) :
    LocMaintSpec.natDist age₁ age₂ ≤ 1 := by
  unfold LocMaintSpec.natDist
  rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega

theorem straddlesWorkPeriod_ages {c : ProgramConfig} {a₁ a₂ : ℤ} {age₁ age₂ : ℕ}
    (h : StraddlesWorkPeriod c a₁ age₁ a₂ age₂) :
    (age₁ = 0 ∧ age₂ + 1 = c.U) ∨ (age₂ = 0 ∧ age₁ + 1 = c.U) := by
  rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-! #### Siblings (Definition 13.6) -/

/-- Context bundling the Section 13 parameters shared by sibling, edge, and domain predicates:
the level configuration `c`, the color fitting relation `cf`, the locally maintained field
specification `lmSpec`, and the germ growing-stage predicate `gGrowing` (§14.4). -/
structure ConsistencyCtx (C : Type*) where
  cfg      : ProgramConfig
  colorFit : ColorFit C
  lmSpec   : LocMaintSpec LocMaintField
  gGrowing : ℕ → Bool

/-- Agreement on all locally maintained fields that are stable at both cells' ages
(introductory paragraph before Definition 13.6, p. 124). -/
def StableFieldsAgree {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (s₁ s₂ : ExtCellState P R U M W C PlCmd) : Prop :=
  ∀ f : LocMaintField,
    ctx.lmSpec.isStableFor ctx.cfg.Delta f s₁.base.age →
    ctx.lmSpec.isStableFor ctx.cfg.Delta f s₂.base.age →
    s₁.locMaintVal f = s₂.locMaintVal f

theorem stableFieldsAgree_symm {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (s₁ s₂ : ExtCellState P R U M W C PlCmd) :
    StableFieldsAgree ctx s₁ s₂ ↔ StableFieldsAgree ctx s₂ s₁ := by
  unfold StableFieldsAgree
  constructor <;> intro h f h1 h2 <;> exact (h f h2 h1).symm

/-- **Definition 13.6 (Siblings):** Adjacent live cells `(x, s₁)` and `(x + j*B, s₂)` are
siblings iff they satisfy:
- **Both live**,
- **(1) Same work period**: `SameWorkPeriod`, `SpaceConsistent` (same originating colony),
  same germ/non-germ status, `Growing` bit set when a `Member` borders a `Growth` cell,
  and agreement in stable locally maintained fields; **OR**
- **(2) Work-period straddling**: same colony (`colonyBase`), `StraddlesWorkPeriod`, and the
  `Age = 0` cell is a `Member` (having just executed `Finish`);
- **(3) Fitting colors**: `Fit_j(Color(s₁), Color(s₂))`;
- **(4) Germ stage fields**: if both are `Germ` with `G-growing(Age) = true`, then they agree
  in `G-size` and `Dominant`.

(Clarifies the manuscript's ambiguous "one of the following" phrasing on p. 124 so that
`(1) ∨ (2)` is combined conjunctively with `(3)`, `(4)`, liveness, and stable-field agreement.) -/
def AreSiblings {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (x : ℤ) (j : Dir) (s₁ s₂ : ExtCellState P R U M W C PlCmd) : Prop :=
  s₁.base.kind.isLive ∧ s₂.base.kind.isLive ∧
  (
    ( SameWorkPeriod ctx.cfg.Q s₁.base.addr s₁.base.age s₂.base.addr s₂.base.age ∧
      SpaceConsistent ctx.cfg.B x s₁.base.addr (x + j.sign * (ctx.cfg.B : ℤ)) s₂.base.addr ∧
      (s₁.base.kind = .germ ↔ s₂.base.kind = .germ) ∧
      (s₁.base.kind = .member → s₂.base.kind.isGrowth → s₁.base.growing j = true) ∧
      (s₂.base.kind = .member → s₁.base.kind.isGrowth → s₂.base.growing j.neg = true) ∧
      StableFieldsAgree ctx s₁ s₂ )
    ∨
    ( colonyBase ctx.cfg.B ctx.cfg.Q x s₁.base.addr =
        colonyBase ctx.cfg.B ctx.cfg.Q (x + j.sign * (ctx.cfg.B : ℤ)) s₂.base.addr ∧
      StraddlesWorkPeriod ctx.cfg s₁.base.addr s₁.base.age s₂.base.addr s₂.base.age ∧
      (s₁.base.age = 0 → s₁.base.kind = .member) ∧
      (s₂.base.age = 0 → s₂.base.kind = .member) )
  ) ∧
  ctx.colorFit.fitDir j s₁.base.color s₂.base.color ∧
  ( s₁.base.kind = .germ → s₂.base.kind = .germ →
    ctx.gGrowing s₁.base.age = true → ctx.gGrowing s₂.base.age = true →
    s₁.gSize = s₂.gSize ∧ s₁.dominant = s₂.dominant )

/-- The sibling relation is symmetric: `(x, s₁)` is a sibling of `(x + j*B, s₂)` in direction `j`
iff `(x + j*B, s₂)` is a sibling of `(x, s₁)` in direction `-j`. -/
theorem areSiblings_symm {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (x : ℤ) (j : Dir) (s₁ s₂ : ExtCellState P R U M W C PlCmd) :
    AreSiblings ctx x j s₁ s₂ ↔
    AreSiblings ctx (x + j.sign * (ctx.cfg.B : ℤ)) j.neg s₂ s₁ := by
  have hback : x + j.sign * (ctx.cfg.B : ℤ) + j.neg.sign * (ctx.cfg.B : ℤ) = x := by
    rw [Dir.sign_neg]; ring
  unfold AreSiblings
  rw [hback, sameWorkPeriod_symm, straddlesWorkPeriod_symm, stableFieldsAgree_symm,
      ColorFit.fitDir_symm, Dir.neg_neg]
  unfold SpaceConsistent
  constructor
  · rintro ⟨hl1, hl2, h12, hcol, hgerm⟩
    refine ⟨hl2, hl1, ?_, hcol, fun g2 g1 gg2 gg1 => (hgerm g1 g2 gg1 gg2).imp Eq.symm Eq.symm⟩
    rcases h12 with ⟨hsw, hsp, hgi, hgr1, hgr2, hst⟩ | ⟨hcb, hstr, hm1, hm2⟩
    · exact Or.inl ⟨hsw, hsp.symm, hgi.symm, hgr2, hgr1, hst⟩
    · exact Or.inr ⟨hcb.symm, hstr, hm2, hm1⟩
  · rintro ⟨hl2, hl1, h12, hcol, hgerm⟩
    refine ⟨hl1, hl2, ?_, hcol, fun g1 g2 gg1 gg2 => (hgerm g2 g1 gg2 gg1).imp Eq.symm Eq.symm⟩
    rcases h12 with ⟨hsw, hsp, hgi, hgr2, hgr1, hst⟩ | ⟨hcb, hstr, hm2, hm1⟩
    · exact Or.inl ⟨hsw, hsp.symm, hgi.symm, hgr1, hgr2, hst⟩
    · exact Or.inr ⟨hcb.symm, hstr, hm1, hm2⟩

/-- Across any rightward sibling pair `(x, s₁)` and `(x + B, s₂)`, addresses step by `+1` mod `Q`. -/
theorem areSiblings_right_addr_mod {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {x : ℤ} {s₁ s₂ : ExtCellState P R U M W C PlCmd}
    (hsib : AreSiblings ctx x .right s₁ s₂) :
    s₂.base.addr % (ctx.cfg.Q : ℤ) = (s₁.base.addr + 1) % (ctx.cfg.Q : ℤ) := by
  have hQpos : 0 < ctx.cfg.Q := by have := ctx.cfg.hQ; omega
  rcases hsib.2.2.1 with ⟨_, hsp, _, _, _, _⟩ | ⟨hcb, _, _, _⟩
  · have hstep := (spaceConsistent_neighbor_iff ctx.cfg.hB x s₁.base.addr s₂.base.addr .right).mp hsp
    simp [Dir.sign] at hstep
    rw [hstep]
  · have hstep := (same_colonyBase_neighbor_iff ctx.cfg.hB hQpos x s₁.base.addr s₂.base.addr .right).mp hcb
    simp [Dir.sign] at hstep
    have hQ' : (0 : ℤ) < (ctx.cfg.Q : ℤ) := by exact_mod_cast hQpos
    have h1 : (s₁.base.addr + 1) % (ctx.cfg.Q : ℤ) =
        (s₁.base.addr % (ctx.cfg.Q : ℤ) + 1 % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) :=
      Int.add_emod _ _ _
    rw [h1, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by have := ctx.cfg.hQ; omega), ← hstep,
        Int.emod_emod]

/-- A lattice configuration assigns an extended cell state to each site `x ∈ ℤ`. -/
abbrev LatticeCfg (P R U M W C PlCmd : Type*) := ℤ → ExtCellState P R U M W C PlCmd

/-- Site `x` has a sibling in direction `j` in configuration `cfg`. -/
def HasSibling {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  AreSiblings ctx x j (cfg x) (cfg (x + j.sign * (ctx.cfg.B : ℤ)))

theorem hasSibling_symm {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) :
    HasSibling ctx cfg x j ↔ HasSibling ctx cfg (x + j.sign * (ctx.cfg.B : ℤ)) j.neg := by
  unfold HasSibling
  have hback : x + j.sign * (ctx.cfg.B : ℤ) + j.neg.sign * (ctx.cfg.B : ℤ) = x := by
    rw [Dir.sign_neg]; ring
  rw [hback]
  exact areSiblings_symm ctx x j (cfg x) (cfg (x + j.sign * (ctx.cfg.B : ℤ)))

/-- **Remark after Definition 13.6 (p. 124):** The sibling relation is not transitive
(e.g., three consecutive cells with `Color3` values `-1, 0, 1`: consecutive pairs fit,
while `-1` and `1` do not fit). -/
theorem color3_fit_not_transitive :
    Color3.fit.fit1 .neg .zero ∧ Color3.fit.fit1 .zero .pos ∧ ¬ Color3.fit.fit1 .neg .pos := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Color3.fit, Color3.toInt]

/-! #### Domains, Relatives, Full Colonies, and Depth (Definitions 13.7–13.8) -/

/-- Site `x₀ + k * B` at offset `k` from `x₀`. -/
def stepSite (B : ℕ) (x₀ : ℤ) (k : ℕ) : ℤ :=
  x₀ + (k : ℤ) * (B : ℤ)

theorem stepSite_succ (B : ℕ) (x₀ : ℤ) (k : ℕ) :
    stepSite B x₀ (k + 1) = stepSite B x₀ k + Dir.right.sign * (B : ℤ) := by
  unfold stepSite Dir.sign; push_cast; ring

/-- **Definition 13.7 (Domains):** An interval `{x₀, x₀ + B, ..., x₀ + (m - 1)*B}` of `m ≥ 1`
live cells in which every adjacent pair consists of siblings. -/
def IsDomain {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x₀ : ℤ) (m : ℕ) : Prop :=
  0 < m ∧
  (∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.kind.isLive) ∧
  (∀ k, k + 1 < m → HasSibling ctx cfg (stepSite ctx.cfg.B x₀ k) .right)

/-- A domain of size `n` containing `x` is an *`n`-support* of `x` (Def. 13.7). -/
def IsNSupport {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (n : ℕ) : Prop :=
  ∃ x₀ k, k < n ∧ x = stepSite ctx.cfg.B x₀ k ∧ IsDomain ctx cfg x₀ n

/-- **Definition 13.7 (Relatives):** For `k > 0`, `x` and `x + k*B` are *relatives* iff the
intermediate sites `x + B, ..., x + (k - 1)*B` can be overwritten so that
`{x, x + B, ..., x + k*B}` becomes a domain. -/
def AreRelatives {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ cfg' : LatticeCfg P R U M W C PlCmd,
    cfg' x = cfg x ∧
    cfg' (stepSite ctx.cfg.B x k) = cfg (stepSite ctx.cfg.B x k) ∧
    IsDomain ctx cfg' x (k + 1)

/-- **Definition 13.7 (Full colony):** A colony with starting cell `x` is *full* iff it is
covered by a domain `{x, x + B, ..., x + (Q - 1)*B}` with `Addr(x + i*B) ≡ i (mod Q)`. -/
def IsFullColony {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) : Prop :=
  IsDomain ctx cfg x ctx.cfg.Q ∧
  ∀ i < ctx.cfg.Q, (cfg (stepSite ctx.cfg.B x i)).base.addr % (ctx.cfg.Q : ℤ) = (i : ℤ)

/-- Every domain has address stepping by `+1` mod `Q` across all its cells. -/
theorem isDomain_addr_mod {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hd : IsDomain ctx cfg x₀ m) :
    ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr % (ctx.cfg.Q : ℤ) =
      ((cfg x₀).base.addr + (k : ℤ)) % (ctx.cfg.Q : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro _; simp [stepSite]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hsib := hd.2.2 k hk
    have hstep := areSiblings_right_addr_mod hsib
    rw [← stepSite_succ] at hstep
    rw [hstep, Int.add_emod, hprev, ← Int.add_emod]
    congr 1; push_cast; ring

/-- Any two adjacent siblings are relatives at distance `1`. -/
theorem areRelatives_one_of_hasSibling {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ}
    (hsib : HasSibling ctx cfg x .right) :
    AreRelatives ctx cfg x 1 := by
  refine ⟨by omega, cfg, rfl, rfl, by omega, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 ∨ k = 1 := by omega
    rcases hk0 with rfl | rfl
    · simpa [stepSite] using hsib.1
    · simpa [stepSite, Dir.sign] using hsib.2.1
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simpa [stepSite] using hsib

/-- Predicate that the `n` cells `{x, x + j*B, ..., x + (n - 1)*j*B}` form a sibling chain
contained within a single colony (Definition 13.8). -/
def HasColonyDomainChain {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) (n : ℕ) : Prop :=
  0 < n ∧
  (∀ i < n, (cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).base.kind.isLive) ∧
  (∀ i, i + 1 < n →
    HasSibling ctx cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ)) j ∧
    colonyBase ctx.cfg.B ctx.cfg.Q (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))
      (cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).base.addr =
    colonyBase ctx.cfg.B ctx.cfg.Q x (cfg x).base.addr) ∧
  (∀ i < n,
    colonyBase ctx.cfg.B ctx.cfg.Q (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))
      (cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).base.addr =
    colonyBase ctx.cfg.B ctx.cfg.Q x (cfg x).base.addr)

/-- Predicate that the `n` cells `{x, x + j*B, ..., x + (n - 1)*j*B}` lie in a single colony
and all share the same value of locally maintained field `f` (Definition 13.8). -/
def HasColonyFieldChain {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) (f : LocMaintField) (n : ℕ) : Prop :=
  0 < n ∧
  (∀ i < n,
    (cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).base.kind.isLive ∧
    colonyBase ctx.cfg.B ctx.cfg.Q (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))
      (cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).base.addr =
      colonyBase ctx.cfg.B ctx.cfg.Q x (cfg x).base.addr ∧
    (cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).locMaintVal f = (cfg x).locMaintVal f)

theorem hasColonyDomainChain_le_Q {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir} {n : ℕ}
    (hc : HasColonyDomainChain ctx cfg x j n) : n ≤ ctx.cfg.Q := by
  by_contra hgt
  push Not at hgt
  have hQpos : (0 : ℤ) < (ctx.cfg.Q : ℤ) := by have := ctx.cfg.hQ; omega
  have hBpos : (0 : ℤ) < (ctx.cfg.B : ℤ) := by exact_mod_cast ctx.cfg.hB
  have hbound : ∀ i < n, ∃ r : ℤ, 0 ≤ r ∧ r < (ctx.cfg.Q : ℤ) ∧
      (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ)) - colonyBase ctx.cfg.B ctx.cfg.Q x (cfg x).base.addr =
      r * (ctx.cfg.B : ℤ) := by
    intro i hi
    have hcb := hc.2.2.2 i hi
    refine ⟨(cfg (x + (i : ℤ) * j.sign * (ctx.cfg.B : ℤ))).base.addr % (ctx.cfg.Q : ℤ),
      Int.emod_nonneg _ hQpos.ne', Int.emod_lt_of_pos _ hQpos, ?_⟩
    rw [← hcb]; unfold colonyBase; ring
  obtain ⟨r0, hr0lo, hr0hi, h0⟩ := hbound 0 (by omega)
  obtain ⟨rQ, hrQlo, hrQhi, hQ⟩ := hbound ctx.cfg.Q hgt
  have hdiff : (rQ - r0 - (ctx.cfg.Q : ℤ) * j.sign) * (ctx.cfg.B : ℤ) = 0 := by
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    linarith
  have hzero : rQ - r0 = (ctx.cfg.Q : ℤ) * j.sign := by
    rcases mul_eq_zero.mp hdiff with h | h <;> linarith
  cases j <;> simp [Dir.sign] at hzero <;> omega

/-- **Definition 13.8 (Depth):** `depth_j(x)` is the size of the largest single-colony domain
starting at `x` in direction `j` (0 if `x` is dead, `1..Q` if live). -/
noncomputable def dirDepth {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : ℕ :=
  sSup { n : ℕ | HasColonyDomainChain ctx cfg x j n }

/-- **Definition 13.8 (Field depth):** `depth_{j,F}(x)` is the size of the largest single-colony
interval starting at `x` in direction `j` with constant value of `F`. -/
noncomputable def dirDepthField {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) (f : LocMaintField) : ℕ :=
  sSup { n : ℕ | HasColonyFieldChain ctx cfg x j f n }

theorem dirDepth_ge_one_of_live {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (hlive : (cfg x).base.kind.isLive) :
    1 ≤ dirDepth ctx cfg x j := by
  unfold dirDepth
  have hbdd : BddAbove { n : ℕ | HasColonyDomainChain ctx cfg x j n } :=
    ⟨ctx.cfg.Q, fun n hn => hasColonyDomainChain_le_Q hn⟩
  have h1 : HasColonyDomainChain ctx cfg x j 1 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi; have hi0 : i = 0 := by omega
      rw [hi0]; simpa using hlive
    · intro i hi; omega
    · intro i hi; have hi0 : i = 0 := by omega
      rw [hi0]; simp
  exact le_csSup hbdd h1

/-- `depth_j(x) > 1` iff `x` has a sibling in direction `j` lying in the same colony. -/
theorem one_lt_dirDepth_iff {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir} :
    1 < dirDepth ctx cfg x j ↔
    HasSibling ctx cfg x j ∧
    colonyBase ctx.cfg.B ctx.cfg.Q (x + j.sign * (ctx.cfg.B : ℤ))
      (cfg (x + j.sign * (ctx.cfg.B : ℤ))).base.addr =
      colonyBase ctx.cfg.B ctx.cfg.Q x (cfg x).base.addr := by
  have hbdd : BddAbove { n : ℕ | HasColonyDomainChain ctx cfg x j n } :=
    ⟨ctx.cfg.Q, fun n hn => hasColonyDomainChain_le_Q hn⟩
  constructor
  · intro hgt
    have hne : { n : ℕ | HasColonyDomainChain ctx cfg x j n }.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [dirDepth, hempty] at hgt
    have hmem : dirDepth ctx cfg x j ∈ { n : ℕ | HasColonyDomainChain ctx cfg x j n } :=
      Nat.sSup_mem hne hbdd
    have hs0 := (hmem.2.2.1 0 hgt).1
    have hcb1 := hmem.2.2.2 1 hgt
    simpa using And.intro hs0 hcb1
  · rintro ⟨hsib, hcb⟩
    have h2 : HasColonyDomainChain ctx cfg x j 2 := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using hsib.1
        · simpa using hsib.2.1
      · intro i hi
        have : i = 0 := by omega
        subst this
        simpa using hsib
      · intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simp
        · simpa using hcb
    exact lt_of_lt_of_le (by omega) (le_csSup hbdd h2)

/-- Within a single colony, `depth_j(x) = 1` for a live cell iff either `x` has no sibling in
direction `j` or `x` is a colony endcell in direction `j`. -/
theorem dirDepth_eq_one_iff {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (hlive : (cfg x).base.kind.isLive) :
    dirDepth ctx cfg x j = 1 ↔
    (¬ HasSibling ctx cfg x j) ∨ IsColonyEndcell ctx.cfg.Q j (cfg x).base.addr := by
  have hge := dirDepth_ge_one_of_live (ctx := ctx) (cfg := cfg) (x := x) (j := j) hlive
  have hQpos : 0 < ctx.cfg.Q := by have := ctx.cfg.hQ; omega
  constructor
  · intro heq
    by_contra h
    push Not at h
    rcases h with ⟨hsib, hnotend⟩
    -- Since x and x + j*B are siblings and x is not an endcell towards j, they share colonyBase
    have hcb : colonyBase ctx.cfg.B ctx.cfg.Q (x + j.sign * (ctx.cfg.B : ℤ))
        (cfg (x + j.sign * (ctx.cfg.B : ℤ))).base.addr =
        colonyBase ctx.cfg.B ctx.cfg.Q x (cfg x).base.addr := by
      rcases hsib.2.2.1 with ⟨_, hsp, _, _, _, _⟩ | ⟨hcol, _, _, _⟩
      · have hstep := (spaceConsistent_neighbor_iff ctx.cfg.hB x _ _ j).mp hsp
        symm
        rw [same_colonyBase_neighbor_iff ctx.cfg.hB hQpos, hstep]
        have hQ' : (0 : ℤ) < (ctx.cfg.Q : ℤ) := by exact_mod_cast hQpos
        have hlo : 0 ≤ (cfg x).base.addr % (ctx.cfg.Q : ℤ) := Int.emod_nonneg _ hQ'.ne'
        have hhi : (cfg x).base.addr % (ctx.cfg.Q : ℤ) < (ctx.cfg.Q : ℤ) := Int.emod_lt_of_pos _ hQ'
        unfold IsColonyEndcell endAddr at hnotend
        cases j with
        | left =>
          simp only [Dir.sign] at hnotend ⊢
          have hpos : 0 < (cfg x).base.addr % (ctx.cfg.Q : ℤ) := by omega
          have h1 : ((cfg x).base.addr + -1) % (ctx.cfg.Q : ℤ) =
              ((cfg x).base.addr % (ctx.cfg.Q : ℤ) + (-1)) % (ctx.cfg.Q : ℤ) := by
            calc ((cfg x).base.addr + -1) % (ctx.cfg.Q : ℤ)
                = ((cfg x).base.addr % (ctx.cfg.Q : ℤ) + (-1) % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) :=
                  Int.add_emod _ _ _
              _ = (((cfg x).base.addr % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) + (-1) % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) := by
                  rw [Int.emod_emod]
              _ = ((cfg x).base.addr % (ctx.cfg.Q : ℤ) + (-1)) % (ctx.cfg.Q : ℤ) :=
                  (Int.add_emod _ _ _).symm
          rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
        | right =>
          simp only [Dir.sign] at hnotend ⊢
          have hlt : (cfg x).base.addr % (ctx.cfg.Q : ℤ) < (ctx.cfg.Q : ℤ) - 1 := by omega
          have h1 : ((cfg x).base.addr + 1) % (ctx.cfg.Q : ℤ) =
              ((cfg x).base.addr % (ctx.cfg.Q : ℤ) + 1) % (ctx.cfg.Q : ℤ) := by
            calc ((cfg x).base.addr + 1) % (ctx.cfg.Q : ℤ)
                = ((cfg x).base.addr % (ctx.cfg.Q : ℤ) + 1 % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) :=
                  Int.add_emod _ _ _
              _ = (((cfg x).base.addr % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) + 1 % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) := by
                  rw [Int.emod_emod]
              _ = ((cfg x).base.addr % (ctx.cfg.Q : ℤ) + 1) % (ctx.cfg.Q : ℤ) :=
                  (Int.add_emod _ _ _).symm
          rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      · exact hcol.symm
    have hgt := (one_lt_dirDepth_iff).mpr ⟨hsib, hcb⟩
    omega
  · intro hor
    have hnotgt : ¬ 1 < dirDepth ctx cfg x j := by
      intro hgt
      obtain ⟨hsib, hcb⟩ := (one_lt_dirDepth_iff).mp hgt
      rcases hor with hnsib | hend
      · exact hnsib hsib
      · exact same_colonyBase_not_endcell ctx.cfg.hB hQpos hcb.symm hend
    omega

/-! #### Rules `Watch-depth`, `Loc-maintain`, `March`, and Condition 13.10 -/

/-- **Algorithm 13.1 (`Watch-depth`):** Updates `Depth_j` and `Depth_{j,F}` at site `x`
using neighbor depths capped at `max-depth`. (Uses `IsColonyEndcell` i.e. `Addr mod Q = e_j`
for colony boundaries, repairing the manuscript's `Addr = e_j` typo on p. 125.) -/
noncomputable def watchDepthStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) : ExtCellState P R U M W C PlCmd :=
  { cfg x with
    depth := fun j =>
      if dirDepth ctx cfg x j ≤ 1 ∨ IsColonyEndcell ctx.cfg.Q j (cfg x).base.addr then 1
      else min (maxDepth ctx.cfg) ((cfg (x + j.sign * (ctx.cfg.B : ℤ))).depth j + 1)
    depthField := fun j f =>
      if dirDepthField ctx cfg x j f ≤ 1 ∨ IsColonyEndcell ctx.cfg.Q j (cfg x).base.addr then 1
      else min (maxDepth ctx.cfg) ((cfg (x + j.sign * (ctx.cfg.B : ℤ))).depthField j f + 1) }

/-- `Watch-depth` always produces tracked depth values in `{1, ..., max-depth}`. -/
theorem watchDepthStep_validDepths {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) :
    (watchDepthStep ctx cfg x).validDepths ctx.cfg := by
  have hmd : 1 ≤ maxDepth ctx.cfg := le_trans (by omega) (maxDepth_ge_three ctx.cfg)
  unfold ExtCellState.validDepths watchDepthStep
  dsimp only
  constructor
  · intro j; split_ifs <;> omega
  · intro j f; split_ifs <;> omega

/-- **Algorithm 13.2 (`Loc-maintain`):** Locally maintains field `f` in direction `j` when
`Age` is stable for `f`, `Depth_{j,f} = max-depth`, and `Depth_{-j,f} < max-depth`. -/
def locMaintainFieldStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) (f : LocMaintField) :
    ExtCellState P R U M W C PlCmd :=
  let s := cfg x
  let nb := cfg (x + j.sign * (ctx.cfg.B : ℤ))
  if ctx.lmSpec.isStableFor ctx.cfg.Delta f s.base.age ∧
     s.depthField j f = maxDepth ctx.cfg ∧
     s.depthField j.neg f < maxDepth ctx.cfg then
    s.copyLocMaintField nb f
  else
    s

theorem locMaintainFieldStep_copies {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) (f : LocMaintField)
    (hstab : ctx.lmSpec.isStableFor ctx.cfg.Delta f (cfg x).base.age)
    (hfull : (cfg x).depthField j f = maxDepth ctx.cfg)
    (hshort : (cfg x).depthField j.neg f < maxDepth ctx.cfg) :
    (locMaintainFieldStep ctx cfg x j f).locMaintVal f =
      (cfg (x + j.sign * (ctx.cfg.B : ℤ))).locMaintVal f := by
  unfold locMaintainFieldStep
  simp only [hstab, hfull, hshort, and_self, ↓reduceIte]
  exact ExtCellState.locMaintVal_copyLocMaintField_self _ _ f

theorem locMaintainFieldStep_noop_of_both_full {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) (f : LocMaintField)
    (hboth : (cfg x).depthField j.neg f = maxDepth ctx.cfg) :
    locMaintainFieldStep ctx cfg x j f = cfg x := by
  unfold locMaintainFieldStep
  have hnot : ¬ ((cfg x).depthField j.neg f < maxDepth ctx.cfg) := by omega
  simp [hnot]

/-- Candidate state after incrementing `Age` by 1. -/
def incAge {P R U M W C PlCmd : Type*} (s : ExtCellState P R U M W C PlCmd) :
    ExtCellState P R U M W C PlCmd :=
  { s with base := { s.base with age := s.base.age + 1 } }

/-- **Algorithm 13.3 (sub-rule `March`, delay `p₁`):** Increments `Age` by 1 if the cell is
unfrozen (`Frozen = 0`), `Age < U - 1`, and the age increase does not break the sibling
relation with any neighbor. -/
noncomputable def marchStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) : ExtCellState P R U M W C PlCmd := by
  classical
  exact
    if (cfg x).frozen = 0 ∧ (cfg x).base.age + 1 < ctx.cfg.U ∧
       (∀ j : Dir, AreSiblings ctx x j (cfg x) (cfg (x + j.sign * (ctx.cfg.B : ℤ))) →
                   AreSiblings ctx x j (incAge (cfg x)) (cfg (x + j.sign * (ctx.cfg.B : ℤ)))) then
      incAge (cfg x)
    else
      cfg x

theorem marchStep_frozen_noop {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (hf : (cfg x).isFrozen) :
    marchStep ctx cfg x = cfg x := by
  unfold marchStep ExtCellState.isFrozen at *
  split_ifs with h
  · exact absurd h.1 hf
  · rfl

theorem marchStep_preserves_siblings {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir)
    (hsib : HasSibling ctx cfg x j) :
    AreSiblings ctx x j (marchStep ctx cfg x) (cfg (x + j.sign * (ctx.cfg.B : ℤ))) := by
  unfold marchStep
  split_ifs with h
  · exact h.2.2 j hsib
  · exact hsib

theorem marchStep_age_lt_U {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (hage : (cfg x).base.age < ctx.cfg.U) :
    (marchStep ctx cfg x).base.age < ctx.cfg.U := by
  unfold marchStep incAge
  split_ifs with h
  · exact h.2.1
  · exact hage

/-- Rules that may appear in Condition 13.10. -/
inductive AgeAddrRule : Type
  | march    : AgeAddrRule
  | healSync : AgeAddrRule
  | finish   : AgeAddrRule
  | other    : AgeAddrRule
  deriving DecidableEq, Repr

/-- **Condition 13.10 (Address and Age):**
(a) Only `Finish` can change `Addr` of a live cell.
(b) Only `March`, `Heal-sync`, and `Finish` can change `Age` of a live cell; of these,
`Heal-sync` can do so only when the cell is frozen, and `March`/`Finish` only when unfrozen. -/
structure SatisfiesCond13_10 {P R U M W C PlCmd : Type*}
    (step : AgeAddrRule → ExtCellState P R U M W C PlCmd → ExtCellState P R U M W C PlCmd → Prop) :
    Prop where
  addr_change :
    ∀ r s s', s.base.kind.isLive → step r s s' → s'.base.addr ≠ s.base.addr → r = .finish
  age_change :
    ∀ r s s', s.base.kind.isLive → step r s s' → s'.base.age ≠ s.base.age →
      (r = .healSync ∧ s.isFrozen) ∨ ((r = .march ∨ r = .finish) ∧ ¬ s.isFrozen)

/-! ### Section 13.3: Edges, Multi-domains, Lemma 13.12, and Lemma 13.14 -/

/-- **Definition 13.11 (Edges) + §14.4 germ edge rules:** Structural protection predicate
for a live cell at `x` in direction `j` (given configuration `cfg`).

- `Member`: colony endcell towards `j` (`Addr mod Q = e_j`).
- `Channel_d`: `j = d` and in its expansion period `(0, compute-start] ∪ (grow-start, grow-end]`.
- `Growth_d`: `j = d` and either in its expansion period or a colony endcell towards `d`.
  (Note: requires `j = d`, i.e., protection is only in the direction of growth, never on the
  side connecting the arm back to its originating colony.)
- `Germ`: `j` points strictly away from `⌊Q/2⌋` (`j.sign * (Addr - ⌊Q/2⌋) > 0`), either in
  its expansion period `(0, grow-end]` or at germ target endcell `e'_j`, and if it is at
  distance `1` from `⌊Q/2⌋` with no sibling two steps further towards `-j` (size-3 germ),
  then the adjacent outside neighbor `x + j*B` is not live. -/
def IsProtectedEdgeType {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  match (cfg x).base.kind with
  | .vac | .latent => False
  | .member => IsColonyEndcell ctx.cfg.Q j (cfg x).base.addr
  | .channelL => j = .left ∧ ctx.cfg.inExpansionPeriod .channelL (cfg x).base.age
  | .channelR => j = .right ∧ ctx.cfg.inExpansionPeriod .channelR (cfg x).base.age
  | .growthL =>
      j = .left ∧
      (ctx.cfg.inExpansionPeriod .growthL (cfg x).base.age ∨
       IsColonyEndcell ctx.cfg.Q .left (cfg x).base.addr)
  | .growthR =>
      j = .right ∧
      (ctx.cfg.inExpansionPeriod .growthR (cfg x).base.age ∨
       IsColonyEndcell ctx.cfg.Q .right (cfg x).base.addr)
  | .germ =>
      0 < j.sign * ((cfg x).base.addr - centerAddr ctx.cfg.Q) ∧
      (ctx.cfg.inExpansionPeriod .germ (cfg x).base.age ∨
       (cfg x).base.addr = germEndAddr ctx.cfg.Q j) ∧
      (((cfg x).base.addr = centerAddr ctx.cfg.Q + j.sign ∧
        ¬ HasSibling ctx cfg (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg) →
        ¬ (cfg (x + j.sign * (ctx.cfg.B : ℤ))).base.kind.isLive)

/-- A live cell at `x` is an *edge* in direction `j` iff it has no sibling in direction `j`. -/
def IsEdge {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  (cfg x).base.kind.isLive ∧ ¬ HasSibling ctx cfg x j

/-- **Definition 13.11:** A *protected edge* in direction `j`. -/
def IsProtectedEdge {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  IsEdge ctx cfg x j ∧ IsProtectedEdgeType ctx cfg x j

/-- **Definition 13.11 (`Xposed_j`):** An *exposed edge* in direction `j`. -/
def IsExposedEdge {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  IsEdge ctx cfg x j ∧ ¬ IsProtectedEdgeType ctx cfg x j

/-- A live cell that would be an exposed edge in direction `j` if it had no sibling in
direction `j` (used in §15 for weak exposed edges). -/
def IsWeakExposedEdge {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  (cfg x).base.kind.isLive ∧ ¬ IsProtectedEdgeType ctx cfg x j

/-- Every edge is either protected or exposed. -/
theorem isEdge_iff_protected_or_exposed {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) :
    IsEdge ctx cfg x j ↔ IsProtectedEdge ctx cfg x j ∨ IsExposedEdge ctx cfg x j := by
  unfold IsProtectedEdge IsExposedEdge
  tauto

/-- Configuration obtained from `cfg` when the cell at site `x` dies (becomes `Latent`). -/
def killAt {P R U M W C PlCmd : Type*}
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) : LatticeCfg P R U M W C PlCmd :=
  fun z => if z = x then (cfg x).kill else cfg z

theorem killAt_ne {P R U M W C PlCmd : Type*}
    (cfg : LatticeCfg P R U M W C PlCmd) {x z : ℤ} (h : z ≠ x) :
    killAt cfg x z = cfg z := by
  simp [killAt, h]

theorem killAt_self_not_live {P R U M W C PlCmd : Type*}
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) :
    ¬ (killAt cfg x x).base.kind.isLive := by
  simp [killAt, ExtCellState.kill, CellState.kill, CellKind.isLive, CellKind.isDead]

/-- Every live cell in `cfg` satisfies `ValidCell`. -/
def AllValidCells {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (cfg : LatticeCfg P R U M W C PlCmd) : Prop :=
  ∀ z, ValidCell c (cfg z).base

/-! #### Lemma 13.12 (Propagation of Exposed Edges) -/

/-- Helper: if `age_x ∉ inExpansionPeriod k` (for `k.isExt`) and `age_x ≤ age_y ≤ age_x + 1`
with `age_x ≠ 0` and `age_x ≠ grow-start`, then `age_y ∉ inExpansionPeriod k'`. -/
private theorem not_inExpansionPeriod_ext_step {c : ProgramConfig} {kx ky : CellKind}
    (hkx : kx.isExt) (hky : ky.isExt) {ax ay : ℕ}
    (hnot : ¬ c.inExpansionPeriod kx ax)
    (hle : ax ≤ ay) (hstep : ay ≤ ax + 1)
    (hne0 : ax ≠ 0) (hnegs : ax ≠ c.growStart) :
    ¬ c.inExpansionPeriod ky ay := by
  have hgx : kx ≠ .germ := by intro h; subst h; simp [CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hkx
  have hgy : ky ≠ .germ := by intro h; subst h; simp [CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hky
  unfold ProgramConfig.inExpansionPeriod at hnot ⊢
  simp only [hgx, hgy, hkx, hky, ↓reduceIte] at hnot ⊢
  omega

/-- Helper: if `age_x ∉ inExpansionPeriod .germ` and `age_x ≤ age_y ≤ age_x + 1`
with `age_x ≠ 0`, then `age_y ∉ inExpansionPeriod .germ`. -/
private theorem not_inExpansionPeriod_germ_step {c : ProgramConfig} {ax ay : ℕ}
    (hnot : ¬ c.inExpansionPeriod .germ ax)
    (hle : ax ≤ ay) (hstep : ay ≤ ax + 1) (hne0 : ax ≠ 0) :
    ¬ c.inExpansionPeriod .germ ay := by
  unfold ProgramConfig.inExpansionPeriod at hnot ⊢
  simp only [↓reduceIte] at hnot ⊢
  omega

/-- **Lemma 13.12 (Propagation of exposed edges, both left and right):**
Suppose `x` is an exposed edge in direction `j`, its sibling `y = x - j*B` in direction `-j`
is not a colony endcell in direction `j`, and `Age(x) ≠ 0 ∧ Age(x) ≠ grow-start` (the exact
minimal boundary condition ensuring `x` is not one step *before* an expansion period begins;
see `erratum_13_12_counterexample_growStart` below).
When `x` dies, `y` becomes an exposed edge in direction `j`. -/
theorem lemma_13_12 {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (hvalid : AllValidCells ctx.cfg cfg)
    (hexp : IsExposedEdge ctx cfg x j)
    (hsib : HasSibling ctx cfg x j.neg)
    (hnotEnd : ¬ IsColonyEndcell ctx.cfg.Q j (cfg (x + j.neg.sign * (ctx.cfg.B : ℤ))).base.addr)
    (hage0 : (cfg x).base.age ≠ 0)
    (hageGS : (cfg x).base.age ≠ ctx.cfg.growStart) :
    IsExposedEdge ctx (killAt cfg x) (x + j.neg.sign * (ctx.cfg.B : ℤ)) j := by
  have hBpos : (0 : ℤ) < (ctx.cfg.B : ℤ) := by exact_mod_cast ctx.cfg.hB
  set B : ℤ := (ctx.cfg.B : ℤ)
  set y : ℤ := x + j.neg.sign * B
  have hQge : 2 ≤ ctx.cfg.Q := ctx.cfg.hQ
  have hyx : y + j.sign * B = x := by
    show x + j.neg.sign * B + j.sign * B = x
    rw [Dir.sign_neg]; ring
  have hy_ne_x : y ≠ x := by
    intro heq
    have : j.neg.sign * B = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact Dir.sign_ne_zero j.neg h0
    · linarith
  have hy_state : killAt cfg x y = cfg y := killAt_ne cfg hy_ne_x
  have hylive : (cfg y).base.kind.isLive := hsib.2.1
  have hxlive : (cfg x).base.kind.isLive := hsib.1
  -- First show y is an edge in direction j after x dies
  have hy_edge : IsEdge ctx (killAt cfg x) y j := by
    refine ⟨by rw [hy_state]; exact hylive, ?_⟩
    intro hsib'
    have hlive_x' : (killAt cfg x (y + j.sign * B)).base.kind.isLive := hsib'.2.1
    rw [hyx] at hlive_x'
    exact killAt_self_not_live cfg x hlive_x'
  refine ⟨hy_edge, ?_⟩
  -- Now show y is NOT a protected edge type in direction j in (killAt cfg x)
  intro hprot_y
  unfold IsProtectedEdgeType at hprot_y
  rw [hy_state] at hprot_y
  have hvx := hvalid x
  have hvy := hvalid y
  have hUgt : ctx.cfg.growEnd < ctx.cfg.U - 1 := by
    unfold ProgramConfig.U; omega
  -- Case split on the kind of y
  cases hky : (cfg y).base.kind with
  | vac | latent =>
    rw [hky] at hprot_y; exact hprot_y
  | member =>
    rw [hky] at hprot_y
    exact hnotEnd hprot_y
  | channelL =>
    rw [hky] at hprot_y
    obtain ⟨rfl, hexpy⟩ := hprot_y
    have hay : IsChannelAddr ctx.cfg.Q .left (cfg y).base.addr := hvy.addr_channel .left hky
    have hay_neg : (cfg y).base.addr < 0 := hay.2
    rcases hsib.2.2.1 with ⟨hsw, hsp, hgi, _, _, _⟩ | ⟨_, hstr, hm1, hm2⟩
    · -- Same work period: x is at addr(y) - 1 < addr(y) < 0 ≤ centerAddr
      have haddr : (cfg y).base.addr = (cfg x).base.addr + 1 := by
        have h := (spaceConsistent_neighbor_iff ctx.cfg.hB x _ _ Dir.left.neg).mp hsp
        simpa [y, B, Dir.neg, Dir.sign] using h
      have hax_neg : (cfg x).base.addr < 0 := by omega
      have hdist : distCenter ctx.cfg.Q (cfg y).base.addr < distCenter ctx.cfg.Q (cfg x).base.addr := by
        have hlt : (cfg x).base.addr < centerAddr ctx.cfg.Q := by
          unfold centerAddr; omega
        rw [haddr]; exact distCenter_lt_of_left_of_center hlt
      obtain ⟨hle, hst⟩ := sameWorkPeriod_of_dist_lt ((sameWorkPeriod_symm _ _ _ _ _).mp hsw) hdist
      -- x is non-germ live with addr < 0, hence channelL or growthL
      have hnotg_x : (cfg x).base.kind ≠ .germ := fun hg => by
        have := hgi.mp hg; rw [hky] at this; cases this
      have hkx_ext : (cfg x).base.kind = .channelL ∨ (cfg x).base.kind = .growthL := by
        cases hkx : (cfg x).base.kind with
        | vac | latent => rw [hkx] at hxlive; exact absurd hxlive (by decide)
        | germ => exact absurd hkx hnotg_x
        | member => have := hvx.addr_member hkx; unfold IsInnerAddr at this; omega
        | channelR => have := hvx.addr_channel .right hkx; unfold IsChannelAddr at this; omega
        | growthR => have := hvx.addr_growth .right hkx; unfold IsGrowthAddr at this; omega
        | channelL => exact Or.inl rfl
        | growthL => exact Or.inr rfl
      have hnot_expx : ¬ ctx.cfg.inExpansionPeriod (cfg x).base.kind (cfg x).base.age := by
        intro hexpx
        apply hexp.2
        unfold IsProtectedEdgeType
        rcases hkx_ext with hkx | hkx <;> rw [hkx] at hexpx ⊢
        · exact ⟨rfl, hexpx⟩
        · exact ⟨rfl, Or.inl hexpx⟩
      have hkx_isExt : (cfg x).base.kind.isExt := by
        rcases hkx_ext with h | h <;> rw [h] <;> decide
      exact not_inExpansionPeriod_ext_step hkx_isExt (by decide) hnot_expx hle hst hage0 hageGS hexpy
    · -- Straddling: age(y) is either 0 or U - 1, neither in expansion period
      rcases straddlesWorkPeriod_ages hstr with ⟨h0x, hU⟩ | ⟨h0y, _⟩
      · exact hage0 h0x
      · have hpos := (ctx.cfg.inExpansionPeriod_bounds hexpy).1
        change (cfg y).base.age = 0 at h0y; omega
  | channelR =>
    rw [hky] at hprot_y
    obtain ⟨rfl, hexpy⟩ := hprot_y
    have hay : IsChannelAddr ctx.cfg.Q .right (cfg y).base.addr := hvy.addr_channel .right hky
    rcases hsib.2.2.1 with ⟨hsw, hsp, hgi, _, _, _⟩ | ⟨_, hstr, _, _⟩
    · have haddr : (cfg y).base.addr = (cfg x).base.addr - 1 := by
        have h := (spaceConsistent_neighbor_iff ctx.cfg.hB x _ _ Dir.right.neg).mp hsp
        change (cfg y).base.addr = (cfg x).base.addr + Dir.right.neg.sign at h
        simp [Dir.neg, Dir.sign] at h; omega
      have hdist : distCenter ctx.cfg.Q (cfg y).base.addr < distCenter ctx.cfg.Q (cfg x).base.addr := by
        have hgt : centerAddr ctx.cfg.Q < (cfg x).base.addr := by
          unfold centerAddr IsChannelAddr at *; omega
        rw [haddr]; exact distCenter_lt_of_right_of_center hgt
      obtain ⟨hle, hst⟩ := sameWorkPeriod_of_dist_lt ((sameWorkPeriod_symm _ _ _ _ _).mp hsw) hdist
      have hnotg_x : (cfg x).base.kind ≠ .germ := fun hg => by
        have := hgi.mp hg; rw [hky] at this; cases this
      have hkx_ext : (cfg x).base.kind = .channelR ∨ (cfg x).base.kind = .growthR := by
        cases hkx : (cfg x).base.kind with
        | vac | latent => rw [hkx] at hxlive; exact absurd hxlive (by decide)
        | germ => exact absurd hkx hnotg_x
        | member => have := hvx.addr_member hkx; unfold IsInnerAddr IsChannelAddr at *; omega
        | channelL => have := hvx.addr_channel .left hkx; unfold IsChannelAddr at *; omega
        | growthL => have := hvx.addr_growth .left hkx; unfold IsGrowthAddr IsChannelAddr at *; omega
        | channelR => exact Or.inl rfl
        | growthR => exact Or.inr rfl
      have hnot_expx : ¬ ctx.cfg.inExpansionPeriod (cfg x).base.kind (cfg x).base.age := by
        intro hexpx
        apply hexp.2
        unfold IsProtectedEdgeType
        rcases hkx_ext with hkx | hkx <;> rw [hkx] at hexpx ⊢
        · exact ⟨rfl, hexpx⟩
        · exact ⟨rfl, Or.inl hexpx⟩
      have hkx_isExt : (cfg x).base.kind.isExt := by
        rcases hkx_ext with h | h <;> rw [h] <;> decide
      exact not_inExpansionPeriod_ext_step hkx_isExt (by decide) hnot_expx hle hst hage0 hageGS hexpy
    · rcases straddlesWorkPeriod_ages hstr with ⟨h0x, _⟩ | ⟨h0y, _⟩
      · exact hage0 h0x
      · have hpos := (ctx.cfg.inExpansionPeriod_bounds hexpy).1
        change (cfg y).base.age = 0 at h0y; omega
  | growthL =>
    rw [hky] at hprot_y
    obtain ⟨rfl, hexpy | hendy⟩ := hprot_y
    · have hay : IsGrowthAddr ctx.cfg.Q .left (cfg y).base.addr := hvy.addr_growth .left hky
      rcases hsib.2.2.1 with ⟨hsw, hsp, hgi, _, _, _⟩ | ⟨_, hstr, _, _⟩
      · have haddr : (cfg y).base.addr = (cfg x).base.addr + 1 := by
          have h := (spaceConsistent_neighbor_iff ctx.cfg.hB x _ _ Dir.left.neg).mp hsp
          simpa [y, B, Dir.neg, Dir.sign] using h
        have hdist : distCenter ctx.cfg.Q (cfg y).base.addr < distCenter ctx.cfg.Q (cfg x).base.addr := by
          have hlt : (cfg x).base.addr < centerAddr ctx.cfg.Q := by
            unfold centerAddr IsGrowthAddr at *; omega
          rw [haddr]; exact distCenter_lt_of_left_of_center hlt
        obtain ⟨hle, hst⟩ := sameWorkPeriod_of_dist_lt ((sameWorkPeriod_symm _ _ _ _ _).mp hsw) hdist
        have hnotg_x : (cfg x).base.kind ≠ .germ := fun hg => by
          have := hgi.mp hg; rw [hky] at this; cases this
        have hkx_ext : (cfg x).base.kind = .channelL ∨ (cfg x).base.kind = .growthL := by
          cases hkx : (cfg x).base.kind with
          | vac | latent => rw [hkx] at hxlive; exact absurd hxlive (by decide)
          | germ => exact absurd hkx hnotg_x
          | member => have := hvx.addr_member hkx; unfold IsInnerAddr IsGrowthAddr at *; omega
          | channelR => have := hvx.addr_channel .right hkx; unfold IsChannelAddr IsGrowthAddr at *; omega
          | growthR => have := hvx.addr_growth .right hkx; unfold IsGrowthAddr at *; omega
          | channelL => exact Or.inl rfl
          | growthL => exact Or.inr rfl
        have hnot_expx : ¬ ctx.cfg.inExpansionPeriod (cfg x).base.kind (cfg x).base.age := by
          intro hexpx
          apply hexp.2
          unfold IsProtectedEdgeType
          rcases hkx_ext with hkx | hkx <;> rw [hkx] at hexpx ⊢
          · exact ⟨rfl, hexpx⟩
          · exact ⟨rfl, Or.inl hexpx⟩
        have hkx_isExt : (cfg x).base.kind.isExt := by
          rcases hkx_ext with h | h <;> rw [h] <;> decide
        exact not_inExpansionPeriod_ext_step hkx_isExt (by decide) hnot_expx hle hst hage0 hageGS hexpy
      · rcases straddlesWorkPeriod_ages hstr with ⟨h0x, _⟩ | ⟨h0y, _⟩
        · exact hage0 h0x
        · have hpos := (ctx.cfg.inExpansionPeriod_bounds hexpy).1
          change (cfg y).base.age = 0 at h0y; omega
    · exact hnotEnd hendy
  | growthR =>
    rw [hky] at hprot_y
    obtain ⟨rfl, hexpy | hendy⟩ := hprot_y
    · have hay : IsGrowthAddr ctx.cfg.Q .right (cfg y).base.addr := hvy.addr_growth .right hky
      rcases hsib.2.2.1 with ⟨hsw, hsp, hgi, _, _, _⟩ | ⟨_, hstr, _, _⟩
      · have haddr : (cfg y).base.addr = (cfg x).base.addr - 1 := by
          have h := (spaceConsistent_neighbor_iff ctx.cfg.hB x _ _ Dir.right.neg).mp hsp
          change (cfg y).base.addr = (cfg x).base.addr + Dir.right.neg.sign at h
          simp [Dir.neg, Dir.sign] at h; omega
        have hdist : distCenter ctx.cfg.Q (cfg y).base.addr < distCenter ctx.cfg.Q (cfg x).base.addr := by
          have hgt : centerAddr ctx.cfg.Q < (cfg x).base.addr := by
            unfold centerAddr IsGrowthAddr at *; omega
          rw [haddr]; exact distCenter_lt_of_right_of_center hgt
        obtain ⟨hle, hst⟩ := sameWorkPeriod_of_dist_lt ((sameWorkPeriod_symm _ _ _ _ _).mp hsw) hdist
        have hnotg_x : (cfg x).base.kind ≠ .germ := fun hg => by
          have := hgi.mp hg; rw [hky] at this; cases this
        have hkx_ext : (cfg x).base.kind = .channelR ∨ (cfg x).base.kind = .growthR := by
          cases hkx : (cfg x).base.kind with
          | vac | latent => rw [hkx] at hxlive; exact absurd hxlive (by decide)
          | germ => exact absurd hkx hnotg_x
          | member => have := hvx.addr_member hkx; unfold IsInnerAddr IsGrowthAddr at *; omega
          | channelL => have := hvx.addr_channel .left hkx; unfold IsChannelAddr IsGrowthAddr at *; omega
          | growthL => have := hvx.addr_growth .left hkx; unfold IsGrowthAddr at *; omega
          | channelR => exact Or.inl rfl
          | growthR => exact Or.inr rfl
        have hnot_expx : ¬ ctx.cfg.inExpansionPeriod (cfg x).base.kind (cfg x).base.age := by
          intro hexpx
          apply hexp.2
          unfold IsProtectedEdgeType
          rcases hkx_ext with hkx | hkx <;> rw [hkx] at hexpx ⊢
          · exact ⟨rfl, hexpx⟩
          · exact ⟨rfl, Or.inl hexpx⟩
        have hkx_isExt : (cfg x).base.kind.isExt := by
          rcases hkx_ext with h | h <;> rw [h] <;> decide
        exact not_inExpansionPeriod_ext_step hkx_isExt (by decide) hnot_expx hle hst hage0 hageGS hexpy
      · rcases straddlesWorkPeriod_ages hstr with ⟨h0x, _⟩ | ⟨h0y, _⟩
        · exact hage0 h0x
        · have hpos := (ctx.cfg.inExpansionPeriod_bounds hexpy).1
          change (cfg y).base.age = 0 at h0y; omega
    · exact hnotEnd hendy
  | germ =>
    rw [hky] at hprot_y
    obtain ⟨hdir, hexpy | hendy, _⟩ := hprot_y
    · rcases hsib.2.2.1 with ⟨hsw, hsp, hgi, _, _, _⟩ | ⟨_, hstr, _, hm2⟩
      · have hkx : (cfg x).base.kind = .germ := hgi.mpr hky
        have haddr : (cfg y).base.addr = (cfg x).base.addr + j.neg.sign :=
          (spaceConsistent_neighbor_iff ctx.cfg.hB x _ _ j.neg).mp hsp
        -- Since y points strictly away from centerAddr in direction j, x is 1 step further away
        have haway_x : 0 < j.sign * ((cfg x).base.addr - centerAddr ctx.cfg.Q) := by
          cases j <;> simp [Dir.sign, Dir.neg] at hdir haddr ⊢ <;> omega
        have hfar_x : (cfg x).base.addr ≠ centerAddr ctx.cfg.Q + j.sign := by
          cases j <;> simp [Dir.sign, Dir.neg] at hdir haddr ⊢ <;> omega
        have hdist : distCenter ctx.cfg.Q (cfg y).base.addr < distCenter ctx.cfg.Q (cfg x).base.addr := by
          unfold distCenter
          cases j <;> simp [Dir.sign, Dir.neg] at hdir haddr ⊢ <;> omega
        obtain ⟨hle, hst⟩ := sameWorkPeriod_of_dist_lt ((sameWorkPeriod_symm _ _ _ _ _).mp hsw) hdist
        have hnot_expx : ¬ ctx.cfg.inExpansionPeriod .germ (cfg x).base.age := by
          intro hexpx
          apply hexp.2
          unfold IsProtectedEdgeType
          rw [hkx]
          exact ⟨haway_x, Or.inl hexpx, fun ⟨heq, _⟩ => absurd heq hfar_x⟩
        exact not_inExpansionPeriod_germ_step hnot_expx hle hst hage0 hexpy
      · rcases straddlesWorkPeriod_ages hstr with ⟨_, hU⟩ | ⟨h0, _⟩
        · exact ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .germ (by omega) hexpy
        · have := hm2 h0; rw [hky] at this; cases this
    · -- y reached germEndAddr Q j, which is a colony endcell in direction j
      have : IsColonyEndcell ctx.cfg.Q j (cfg y).base.addr := by
        rw [hendy]; exact isColonyEndcell_germEndAddr (by omega) j
      exact hnotEnd this

/-- **Corollary of Lemma 13.12 (past expansion period):** When `x` is past `grow-end`,
no extra age exclusion is needed. -/
theorem lemma_13_12_past_growEnd {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (hvalid : AllValidCells ctx.cfg cfg)
    (hexp : IsExposedEdge ctx cfg x j)
    (hsib : HasSibling ctx cfg x j.neg)
    (hnotEnd : ¬ IsColonyEndcell ctx.cfg.Q j (cfg (x + j.neg.sign * (ctx.cfg.B : ℤ))).base.addr)
    (hpast : ctx.cfg.growEnd < (cfg x).base.age) :
    IsExposedEdge ctx (killAt cfg x) (x + j.neg.sign * (ctx.cfg.B : ℤ)) j := by
  have hb := ctx.cfg.phase_boundaries_strict_mono
  exact lemma_13_12 hvalid hexp hsib hnotEnd (by omega) (by omega)

/-- **Erratum / Counterexample to unconditional Lemma 13.12 (p. 127):**
Without excluding `Age(x) = grow-start` (or `Age(x) = 0`), Lemma 13.12 fails literally as stated:
let `x` be a `Channel_{-1}` cell at `Addr = -2`, `Age = grow-start` (left exposed edge, not in
`(0, compute-start] ∪ (grow-start, grow-end]`), and `y = x + B` be its right sibling `Growth_{-1}`
at `Addr = -1`, `Age = grow-start + 1` (not a left colony endcell). When `x` dies, `y` lies in
`(grow-start, grow-end]` and becomes a **protected** left edge, not an exposed one. -/
theorem erratum_13_12_counterexample_growStart (c : ProgramConfig) (hQ3 : 3 ≤ c.Q) :
    ∃ (ctx : ConsistencyCtx Unit) (cfg : LatticeCfg Unit Unit Unit Unit Unit Unit Unit),
      ctx.cfg = c ∧
      AllValidCells c cfg ∧
      IsExposedEdge ctx cfg 0 .left ∧
      HasSibling ctx cfg 0 .right ∧
      ¬ IsColonyEndcell c.Q .left (cfg (0 + Dir.right.sign * (c.B : ℤ))).base.addr ∧
      IsProtectedEdge ctx (killAt cfg 0) (0 + Dir.right.sign * (c.B : ℤ)) .left := by
  let ctx : ConsistencyCtx Unit :=
    { cfg := c
      colorFit := ColorFit.eqFit Unit
      lmSpec := defaultLocMaintSpec c ∅
      gGrowing := fun _ => false }
  let mkState (k : CellKind) (a : ℤ) (age : ℕ) : ExtCellState Unit Unit Unit Unit Unit Unit Unit :=
    { base :=
        { kind := k
          addr := a
          age := age
          info := ⟨(), (), ()⟩
          hold := ⟨(), (), ()⟩
          mail := fun _ => ()
          work := ()
          color := ()
          doomed := false
          growing := fun _ => false
          creating := fun _ => false
          wait := fun _ => 0 }
      plCommands := ()
      gSize := 0
      dominant := false
      depth := fun _ => 1
      depthField := fun _ _ => 1
      frozen := 0 }
  let sX := mkState .channelL (-2) c.growStart
  let sY := mkState .growthL (-1) (c.growStart + 1)
  let sDead := mkState .latent 0 0
  let cfg : LatticeCfg Unit Unit Unit Unit Unit Unit Unit := fun z =>
    if z = 0 then sX else if z = (c.B : ℤ) then sY else sDead
  have hBpos : (0 : ℤ) < (c.B : ℤ) := by exact_mod_cast c.hB
  have hb := c.phase_boundaries_strict_mono
  have hgl : 6 * c.Q ≤ c.growLen := c.growLen_bounds.1
  have hge_eq : c.growEnd = c.growStart + c.growLen := rfl
  have hgs1_le_ge : c.growStart + 1 ≤ c.growEnd := by omega
  have hgs_lt_U : c.growStart < c.U := by omega
  have hgs1_lt_U : c.growStart + 1 < c.U := by omega
  refine ⟨ctx, cfg, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- AllValidCells
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨fun _ => hgs_lt_U, ?_, ?_, ?_, ?_⟩
      · simp [cfg, sX, mkState]
      · intro j hj; cases j with
        | left => unfold IsChannelAddr; simp [cfg, sX, mkState]; omega
        | right => simp [cfg, sX, mkState, CellKind.channel] at hj
      · intro j hj; cases j <;> simp [cfg, sX, mkState, CellKind.growth] at hj
      · simp [cfg, sX, mkState]
    · by_cases hzB : z = (c.B : ℤ)
      · subst hzB
        have hcfgY : cfg (c.B : ℤ) = sY := by simp only [cfg, hz0, ↓reduceIte]
        rw [hcfgY]
        refine ⟨fun _ => hgs1_lt_U, by simp [sY, mkState],
                fun j => by cases j <;> simp [sY, mkState, CellKind.channel],
                fun j => by cases j with
                  | left => intro _; unfold IsGrowthAddr; simp [sY, mkState]; omega
                  | right => simp [sY, mkState, CellKind.growth],
                by simp [sY, mkState]⟩
      · have hcfgD : cfg z = sDead := by simp only [cfg, hz0, hzB, ↓reduceIte]
        rw [hcfgD]
        refine ⟨fun hl => by simp [sDead, mkState, CellKind.isLive, CellKind.isDead] at hl,
                by simp [sDead, mkState],
                fun j => by cases j <;> simp [sDead, mkState, CellKind.channel],
                fun j => by cases j <;> simp [sDead, mkState, CellKind.growth],
                by simp [sDead, mkState]⟩
  · -- IsExposedEdge ctx cfg 0 .left
    refine ⟨⟨by simp [cfg, sX, mkState]; decide, ?_⟩, ?_⟩
    · intro hsib
      have hdead : (cfg (0 + Dir.left.sign * (c.B : ℤ))).base.kind.isLive := hsib.2.1
      have hne1 : 0 + Dir.left.sign * (c.B : ℤ) ≠ 0 := by simp [Dir.sign]; omega
      have hne2 : 0 + Dir.left.sign * (c.B : ℤ) ≠ (c.B : ℤ) := by simp [Dir.sign]; omega
      have hcfgD : cfg (0 + Dir.left.sign * (c.B : ℤ)) = sDead := by
        simp only [cfg, hne1, hne2, ↓reduceIte]
      rw [hcfgD] at hdead
      exact hdead trivial
    · intro hprot
      unfold IsProtectedEdgeType at hprot
      simp only [cfg, ↓reduceIte, sX, mkState] at hprot
      have hexp : c.inExpansionPeriod .channelL c.growStart := hprot.2
      unfold ProgramConfig.inExpansionPeriod at hexp
      have h1 : CellKind.channelL ≠ .germ := by decide
      have h2 : CellKind.channelL.isExt := by decide
      simp only [h1, h2, ↓reduceIte] at hexp
      obtain ⟨_, h1', h2', _, _⟩ := hb
      omega
  · -- HasSibling ctx cfg 0 .right
    have hne : (c.B : ℤ) ≠ 0 := by omega
    unfold HasSibling AreSiblings
    simp only [Dir.sign, one_mul, zero_add, cfg, ↓reduceIte, hne, sX, sY, mkState, ctx]
    refine ⟨by decide, by decide, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun h => by cases h⟩
    · right
      refine ⟨?_, by omega, by omega⟩
      unfold distCenter centerAddr; omega
    · unfold SpaceConsistent originBase; ring
    · simp
    · intro h; cases h
    · intro h; cases h
    · intro f _ _; cases f <;> rfl
  · -- ¬ IsColonyEndcell c.Q .left (cfg (0 + 1 * B)).addr
    have hne : (c.B : ℤ) ≠ 0 := by omega
    simp only [Dir.sign, one_mul, zero_add, cfg, hne, ↓reduceIte, sY, mkState]
    unfold IsColonyEndcell endAddr
    have hmod : (-1 : ℤ) % (c.Q : ℤ) = (c.Q : ℤ) - 1 := by
      have : (-1 : ℤ) = ((c.Q : ℤ) - 1) + (-1) * (c.Q : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    intro h
    dsimp only at h
    rw [hmod] at h
    omega
  · -- IsProtectedEdge ctx (killAt cfg 0) (0 + 1 * B) .left
    have hne : (c.B : ℤ) ≠ 0 := by omega
    simp only [Dir.sign, one_mul, zero_add]
    have hcfgY : cfg (c.B : ℤ) = sY := by simp only [cfg, hne, ↓reduceIte]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [killAt_ne cfg hne, hcfgY]; exact (by decide : CellKind.growthL.isLive)
    · intro hsib
      have hlive := hsib.2.1
      have h0 : (c.B : ℤ) + Dir.left.sign * (c.B : ℤ) = 0 := by simp [Dir.sign]
      rw [h0] at hlive
      exact killAt_self_not_live cfg 0 hlive
    · unfold IsProtectedEdgeType
      rw [killAt_ne cfg hne, hcfgY]
      change Dir.left = Dir.left ∧
        (c.inExpansionPeriod .growthL (c.growStart + 1) ∨ IsColonyEndcell c.Q .left (-1))
      refine ⟨rfl, Or.inl ?_⟩
      unfold ProgramConfig.inExpansionPeriod
      have h1 : CellKind.growthL ≠ .germ := by decide
      have h2 : CellKind.growthL.isExt := by decide
      simp only [h1, h2, ↓reduceIte]
      right; omega

/-! #### Multi-domains (Definition 13.13) and Lemma 13.14 -/

/-- A live cell at `x` is a *protected colony endcell* in direction `j` iff it is a colony
endcell towards `j` and has a protected edge type in direction `j`. -/
def IsProtectedColonyEndcell {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  (cfg x).base.kind.isLive ∧
  IsColonyEndcell ctx.cfg.Q j (cfg x).base.addr ∧
  IsProtectedEdgeType ctx cfg x j

/-- **Definition 13.13 (Multi-domain):** An interval `{x₀, x₀ + B, ..., x₀ + (m - 1)*B}` (`m ≥ 1`)
of live cells where every adjacent pair `(x_k, x_{k+1})` is either a sibling pair or a junction
of protected colony endcells (`x_k` right-protected colony endcell, `x_{k+1}` left-protected
colony endcell). -/
def IsMultiDomain {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x₀ : ℤ) (m : ℕ) : Prop :=
  0 < m ∧
  (∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.kind.isLive) ∧
  (∀ k, k + 1 < m →
    HasSibling ctx cfg (stepSite ctx.cfg.B x₀ k) .right ∨
    (IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ k) .right ∧
     IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ (k + 1)) .left))

/-- Every domain is a multi-domain (Definition 13.13(1)). -/
theorem isMultiDomain_of_isDomain {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hd : IsDomain ctx cfg x₀ m) : IsMultiDomain ctx cfg x₀ m :=
  ⟨hd.1, hd.2.1, fun k hk => Or.inl (hd.2.2 k hk)⟩

/-- Union of two adjacent multi-domains meeting in protected colony endcells is a multi-domain
(Definition 13.13(2)). -/
theorem isMultiDomain_append {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m₁ m₂ : ℕ}
    (h₁ : IsMultiDomain ctx cfg x₀ m₁)
    (h₂ : IsMultiDomain ctx cfg (stepSite ctx.cfg.B x₀ m₁) m₂)
    (hjunc : IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ (m₁ - 1)) .right ∧
             IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ m₁) .left) :
    IsMultiDomain ctx cfg x₀ (m₁ + m₂) := by
  have hshift : ∀ r, stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ m₁) r =
      stepSite ctx.cfg.B x₀ (m₁ + r) := by
    intro r; unfold stepSite; push_cast; ring
  have h1pos : 0 < m₁ := h₁.1
  have h2pos : 0 < m₂ := h₂.1
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk
    by_cases hkm : k < m₁
    · exact h₁.2.1 k hkm
    · have h := h₂.2.1 (k - m₁) (by omega)
      rw [hshift, show m₁ + (k - m₁) = k by omega] at h
      exact h
  · intro k hk
    by_cases hlt : k + 1 < m₁
    · exact h₁.2.2 k hlt
    · by_cases heq : k + 1 = m₁
      · right
        have hk' : k = m₁ - 1 := by omega
        rw [heq, hk']; exact hjunc
      · have h := h₂.2.2 (k - m₁) (by omega)
        rw [hshift, hshift, show m₁ + (k - m₁) = k by omega,
            show m₁ + (k - m₁ + 1) = k + 1 by omega] at h
        exact h

/-- A maximal multi-domain cannot be extended on the left or on the right. -/
def IsMaximalMultiDomain {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x₀ : ℤ) (m : ℕ) : Prop :=
  IsMultiDomain ctx cfg x₀ m ∧
  ¬ HasSibling ctx cfg x₀ .left ∧
  ¬ HasSibling ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right

/-- Across any multi-domain `{x₀, ..., x₀ + (m - 1)*B}`, addresses step by `+1` modulo `Q`. -/
theorem isMultiDomain_addr_mod {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hm : IsMultiDomain ctx cfg x₀ m) :
    ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr % (ctx.cfg.Q : ℤ) =
      ((cfg x₀).base.addr + (k : ℤ)) % (ctx.cfg.Q : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp [stepSite]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rcases hm.2.2 k hk with hsib | ⟨hr, hl⟩
    · have hstep := areSiblings_right_addr_mod hsib
      rw [← stepSite_succ] at hstep
      rw [hstep, Int.add_emod, hprev, ← Int.add_emod]
      congr 1; push_cast; ring
    · have hmodr : (cfg (stepSite ctx.cfg.B x₀ k)).base.addr % (ctx.cfg.Q : ℤ) = (ctx.cfg.Q : ℤ) - 1 :=
        hr.2.1
      have hmodl : (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr % (ctx.cfg.Q : ℤ) = 0 :=
        hl.2.1
      rw [hmodl]
      have : ((cfg x₀).base.addr + ((k + 1 : ℕ) : ℤ)) % (ctx.cfg.Q : ℤ) =
          ((((cfg x₀).base.addr + (k : ℤ)) % (ctx.cfg.Q : ℤ)) + 1) % (ctx.cfg.Q : ℤ) := by
        have hrew : (cfg x₀).base.addr + ((k + 1 : ℕ) : ℤ) = ((cfg x₀).base.addr + (k : ℤ)) + 1 := by
          push_cast; ring
        rw [hrew]
        calc (((cfg x₀).base.addr + (k : ℤ)) + 1) % (ctx.cfg.Q : ℤ)
            = (((cfg x₀).base.addr + (k : ℤ)) % (ctx.cfg.Q : ℤ) + 1 % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) :=
              Int.add_emod _ _ _
          _ = ((((cfg x₀).base.addr + (k : ℤ)) % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) + 1 % (ctx.cfg.Q : ℤ)) % (ctx.cfg.Q : ℤ) := by
              rw [Int.emod_emod]
          _ = (((cfg x₀).base.addr + (k : ℤ)) % (ctx.cfg.Q : ℤ) + 1) % (ctx.cfg.Q : ℤ) :=
              (Int.add_emod _ _ _).symm
      rw [this, ← hprev, hmodr]
      have : (ctx.cfg.Q : ℤ) - 1 + 1 = (ctx.cfg.Q : ℤ) := by ring
      rw [this, Int.emod_self]

/-- **Sub-lemma:** No multi-domain of size `< Q` can have a left colony endcell at its left
endpoint and a right colony endcell at its right endpoint. -/
theorem not_both_colonyEndcell_of_lt_Q {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hm : IsMultiDomain ctx cfg x₀ m) (hlt : m < ctx.cfg.Q)
    (hl : IsColonyEndcell ctx.cfg.Q .left (cfg x₀).base.addr)
    (hr : IsColonyEndcell ctx.cfg.Q .right (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr) :
    False := by
  have hm_pos : 0 < m := hm.1
  have hstep := isMultiDomain_addr_mod hm (m - 1) (by omega)
  unfold IsColonyEndcell at hl hr
  simp only [endAddr] at hl hr
  rw [hr] at hstep
  have hsum : ((cfg x₀).base.addr + ((m - 1 : ℕ) : ℤ)) % (ctx.cfg.Q : ℤ) = ((m - 1 : ℕ) : ℤ) := by
    rw [Int.add_emod, hl, zero_add, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hsum] at hstep
  omega

/-- Helper: extract a single domain from a multi-domain by restricting to a contiguous subinterval
with no internal junctions. -/
private theorem isMultiDomain_sub {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m a b : ℕ}
    (hm : IsMultiDomain ctx cfg x₀ m) (hab : a < b) (hbm : b ≤ m) :
    IsMultiDomain ctx cfg (stepSite ctx.cfg.B x₀ a) (b - a) := by
  have hshift : ∀ r, stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ a) r =
      stepSite ctx.cfg.B x₀ (a + r) := by
    intro r; unfold stepSite; push_cast; ring
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk; rw [hshift]; exact hm.2.1 (a + k) (by omega)
  · intro k hk; rw [hshift, hshift, show a + (k + 1) = (a + k) + 1 by omega]
    exact hm.2.2 (a + k) (by omega)

/-- Helper: along a single domain `{x₀, ..., x_{m-1}}` with `m < Q`, if every step is in the
same work period, then `Addr(x_k) = Addr(x₀) + k` and `Age` changes by at most `1` per step. -/
private theorem domain_all_sameWorkPeriod_addr {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hswp : ∀ k, k + 1 < m →
      SpaceConsistent ctx.cfg.B (stepSite ctx.cfg.B x₀ k) (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (stepSite ctx.cfg.B x₀ (k + 1)) (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr) :
    ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr = (cfg x₀).base.addr + (k : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp [stepSite]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hsp := hswp k hk
    have hstep := (spaceConsistent_neighbor_iff ctx.cfg.hB (stepSite ctx.cfg.B x₀ k)
      (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
      (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr .right).mp
      (by rwa [← stepSite_succ])
    simp only [Dir.sign] at hstep
    rw [hstep, hprev]; push_cast; ring

/-- Helper: along a chain where every step is in the same work period, `Age` changes by at most
`1` per step, so `|Age(x_k) - Age(x_i)| ≤ |k - i|`. -/
private theorem age_diff_le_steps {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hswp : ∀ k, k + 1 < m →
      SameWorkPeriod ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (cfg (stepSite ctx.cfg.B x₀ k)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age) :
    ∀ i j, i ≤ j → j < m →
      LocMaintSpec.natDist (cfg (stepSite ctx.cfg.B x₀ i)).base.age
        (cfg (stepSite ctx.cfg.B x₀ j)).base.age ≤ j - i := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; simp [LocMaintSpec.natDist_self]
  | succ k ih =>
    by_cases hle : i ≤ k
    · have h1 := ih hle (by omega)
      have h2 := sameWorkPeriod_age_diff_le_one (hswp k hj)
      have htri := LocMaintSpec.natDist_triangle
        (cfg (stepSite ctx.cfg.B x₀ i)).base.age
        (cfg (stepSite ctx.cfg.B x₀ k)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age
      omega
    · have hi : i = k + 1 := by omega
      subst hi; simp [LocMaintSpec.natDist_self]

/-- Helper: if `x` is left-protected and past `grow-end` (for a valid cell), then `x` is a
left colony endcell (`Addr(x) % Q = 0`). -/
private theorem left_protected_past_growEnd_isEndcell {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ}
    (hL : IsProtectedEdgeType ctx cfg x .left)
    (hpast : ctx.cfg.growEnd < (cfg x).base.age) :
    IsColonyEndcell ctx.cfg.Q .left (cfg x).base.addr := by
  have hQpos : 1 ≤ ctx.cfg.Q := by have := ctx.cfg.hQ; omega
  unfold IsProtectedEdgeType at hL
  cases hk : (cfg x).base.kind with
  | vac | latent => rw [hk] at hL; exact absurd hL id
  | member => rw [hk] at hL; exact hL
  | channelL =>
    rw [hk] at hL
    exact absurd hL.2 (ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .channelL hpast)
  | channelR => rw [hk] at hL; cases hL.1
  | growthL =>
    rw [hk] at hL
    rcases hL.2 with hexp | hend
    · exact absurd hexp (ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .growthL hpast)
    · exact hend
  | growthR => rw [hk] at hL; cases hL.1
  | germ =>
    rw [hk] at hL
    rcases hL.2.1 with hexp | hend
    · exact absurd hexp (ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .germ hpast)
    · rw [hend]; exact isColonyEndcell_germEndAddr hQpos .left

/-- Helper: if `x` is right-protected and past `grow-end`, then `x` is a right colony endcell
(`Addr(x) % Q = Q - 1`). -/
private theorem right_protected_past_growEnd_isEndcell {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ}
    (hR : IsProtectedEdgeType ctx cfg x .right)
    (hpast : ctx.cfg.growEnd < (cfg x).base.age) :
    IsColonyEndcell ctx.cfg.Q .right (cfg x).base.addr := by
  have hQpos : 1 ≤ ctx.cfg.Q := by have := ctx.cfg.hQ; omega
  unfold IsProtectedEdgeType at hR
  cases hk : (cfg x).base.kind with
  | vac | latent => rw [hk] at hR; exact absurd hR id
  | member => rw [hk] at hR; exact hR
  | channelL => rw [hk] at hR; cases hR.1
  | channelR =>
    rw [hk] at hR
    exact absurd hR.2 (ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .channelR hpast)
  | growthL => rw [hk] at hR; cases hR.1
  | growthR =>
    rw [hk] at hR
    rcases hR.2 with hexp | hend
    · exact absurd hexp (ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .growthR hpast)
    · exact hend
  | germ =>
    rw [hk] at hR
    rcases hR.2.1 with hexp | hend
    · exact absurd hexp (ctx.cfg.not_inExpansionPeriod_of_gt_growEnd .germ hpast)
    · rw [hend]; exact isColonyEndcell_germEndAddr hQpos .right

/-- Helper: a single domain `{x₀, ..., x_{m-1}}` of size `1 ≤ m < Q` with both endpoints
protected cannot contain any work-period-straddling step. -/
private theorem domain_no_straddle_of_both_protected {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hvalid : AllValidCells ctx.cfg cfg)
    (hd : IsDomain ctx cfg x₀ m) (hlt : m < ctx.cfg.Q)
    (hL : IsProtectedEdgeType ctx cfg x₀ .left)
    (hR : IsProtectedEdgeType ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right) :
    ∀ k, k + 1 < m →
      SameWorkPeriod ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (cfg (stepSite ctx.cfg.B x₀ k)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age ∧
      SpaceConsistent ctx.cfg.B (stepSite ctx.cfg.B x₀ k) (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (stepSite ctx.cfg.B x₀ (k + 1)) (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr ∧
      ((cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .germ ↔
       (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.kind = .germ) := by
  -- Define predicate for a straddling step at index k
  let isStraddle (k : ℕ) : Prop :=
    k + 1 < m ∧ ¬ (SameWorkPeriod ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (cfg (stepSite ctx.cfg.B x₀ k)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age ∧
      SpaceConsistent ctx.cfg.B (stepSite ctx.cfg.B x₀ k) (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (stepSite ctx.cfg.B x₀ (k + 1)) (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr ∧
      ((cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .germ ↔
       (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.kind = .germ))
  by_contra hnot
  rw [not_forall] at hnot
  rcases hnot with ⟨k0, hnot⟩
  rw [not_imp] at hnot
  have hex : ∃ k, isStraddle k := ⟨k0, hnot.1, hnot.2⟩
  -- Every straddling index k satisfies the straddling disjunct of AreSiblings
  have hstr_of : ∀ k, isStraddle k →
      StraddlesWorkPeriod ctx.cfg (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (cfg (stepSite ctx.cfg.B x₀ k)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age ∧
      ((cfg (stepSite ctx.cfg.B x₀ k)).base.age = 0 →
        (cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .member) ∧
      ((cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age = 0 →
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.kind = .member) := by
    intro k ⟨hk, hfail⟩
    have hsib := hd.2.2 k hk
    unfold HasSibling at hsib
    rw [← stepSite_succ] at hsib
    rcases hsib.2.2.1 with ⟨hsw, hsp, hgi, _, _, _⟩ | ⟨_, hstr, hm1, hm2⟩
    · rw [← stepSite_succ] at hsp
      exact absurd ⟨hsw, hsp, hgi⟩ hfail
    · exact ⟨hstr, hm1, hm2⟩
  -- Pick the leftmost straddling index kL and rightmost straddling index kR
  classical
  let kL : ℕ := Nat.find hex
  have hkL : isStraddle kL := Nat.find_spec hex
  have hkL_min : ∀ i < kL, ¬ isStraddle i := fun i hi => Nat.find_min hex hi
  have hbddR : BddAbove { k | isStraddle k } := ⟨m, fun k hk => le_of_lt (by have := hk.1; omega)⟩
  let kR : ℕ := sSup { k | isStraddle k }
  have hkR : isStraddle kR := Nat.sSup_mem ⟨kL, hkL⟩ hbddR
  have hkL_le_kR : kL ≤ kR := le_csSup hbddR hkL
  have hkR_max : ∀ i, kR < i → ¬ isStraddle i := fun i hi hsi =>
    not_lt_of_ge (le_csSup hbddR hsi) hi
  have hQge : 2 ≤ ctx.cfg.Q := ctx.cfg.hQ
  have hUeq : ctx.cfg.U = ctx.cfg.growEnd + 4 * ctx.cfg.Q := rfl
  -- Step 1: On the left prefix {0, ..., kL}, all steps are same-work-period
  have hleft_swp : ∀ i, i + 1 < kL + 1 →
      SameWorkPeriod ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ i)).base.addr
        (cfg (stepSite ctx.cfg.B x₀ i)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (i + 1))).base.addr
        (cfg (stepSite ctx.cfg.B x₀ (i + 1))).base.age ∧
      SpaceConsistent ctx.cfg.B (stepSite ctx.cfg.B x₀ i) (cfg (stepSite ctx.cfg.B x₀ i)).base.addr
        (stepSite ctx.cfg.B x₀ (i + 1)) (cfg (stepSite ctx.cfg.B x₀ (i + 1))).base.addr ∧
      ((cfg (stepSite ctx.cfg.B x₀ i)).base.kind = .germ ↔
       (cfg (stepSite ctx.cfg.B x₀ (i + 1))).base.kind = .germ) := by
    intro i hi
    have hnot_s := hkL_min i (by omega)
    by_contra hc
    exact hnot_s ⟨by omega, hc⟩
  -- Deduce from the left prefix that for every j with kL ≤ j < m,
  -- (Addr(x_j) % Q) ≤ j AND (Addr(x_{m-1}) % Q) < Q - 1
  have hleft_bound :
      (∀ j, kL ≤ j → j < m → (cfg (stepSite ctx.cfg.B x₀ j)).base.addr % (ctx.cfg.Q : ℤ) ≤ (j : ℤ)) ∧
      (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr % (ctx.cfg.Q : ℤ) < (ctx.cfg.Q : ℤ) - 1 := by
    -- Helper: if Addr(x₀) % Q = 0, then Addr(x_j) % Q = j for all j < m
    have h_of_end0 : IsColonyEndcell ctx.cfg.Q .left (cfg x₀).base.addr →
        (∀ j, kL ≤ j → j < m → (cfg (stepSite ctx.cfg.B x₀ j)).base.addr % (ctx.cfg.Q : ℤ) ≤ (j : ℤ)) ∧
        (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr % (ctx.cfg.Q : ℤ) < (ctx.cfg.Q : ℤ) - 1 := by
      intro h0
      unfold IsColonyEndcell endAddr at h0
      have hmod : ∀ j < m, (cfg (stepSite ctx.cfg.B x₀ j)).base.addr % (ctx.cfg.Q : ℤ) = (j : ℤ) := by
        intro j hj
        rw [isDomain_addr_mod hd j hj, Int.add_emod, h0, zero_add, Int.emod_emod,
            Int.emod_eq_of_lt (by omega) (by omega)]
      exact ⟨fun j _ hj => le_of_eq (hmod j hj), by rw [hmod (m - 1) (by omega)]; omega⟩
    obtain ⟨hstrL, hmL0, _⟩ := hstr_of kL hkL
    rcases straddlesWorkPeriod_ages hstrL with ⟨hage0, _⟩ | ⟨_, hageU⟩
    · -- Age(x_{kL}) = 0 => x_{kL} is Member, and all {0..kL} are non-germ with Addr(x_i) = Addr(x₀) + i
      have hmemL : (cfg (stepSite ctx.cfg.B x₀ kL)).base.kind = .member := hmL0 hage0
      have haddrL_in : IsInnerAddr ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ kL)).base.addr :=
        (hvalid _).addr_member hmemL
      have haddr_eq : (cfg (stepSite ctx.cfg.B x₀ kL)).base.addr = (cfg x₀).base.addr + (kL : ℤ) :=
        domain_all_sameWorkPeriod_addr (fun i hi => (hleft_swp i hi).2.1) kL (by omega)
      -- Also x₀ is non-germ (by induction from kL)
      have hnotg0 : (cfg x₀).base.kind ≠ .germ := by
        suffices ∀ i ≤ kL, (cfg (stepSite ctx.cfg.B x₀ i)).base.kind ≠ .germ by
          simpa [stepSite] using this 0 (Nat.zero_le _)
        intro i hi
        have : ∀ d, ∀ r, r + d = kL → (cfg (stepSite ctx.cfg.B x₀ r)).base.kind ≠ .germ := by
          intro d
          induction d with
          | zero =>
            intro r hr hg; have hrk : r = kL := by omega
            rw [hrk, hmemL] at hg; cases hg
          | succ d ih =>
            intro r hr hg
            have hnext := (hleft_swp r (by omega)).2.2.mp hg
            exact ih (r + 1) (by omega) hnext
        exact this (kL - i) i (by omega)
      by_cases ha0 : 0 ≤ (cfg x₀).base.addr
      · -- x₀ has 0 ≤ Addr(x₀) ≤ Addr(x_{kL}) < Q, so x₀ is Member (non-germ inner)
        have hin0 : IsInnerAddr ctx.cfg.Q (cfg x₀).base.addr := ⟨ha0, by unfold IsInnerAddr at haddrL_in; omega⟩
        have hng0 : (cfg x₀).base.kind.isNonGermLive := by
          have hl0 : (cfg x₀).base.kind.isLive := by simpa [stepSite] using hd.2.1 0 hd.1
          cases hk0 : (cfg x₀).base.kind with
          | vac | latent => rw [hk0] at hl0; exact absurd hl0 (by decide)
          | germ => exact absurd hk0 hnotg0
          | channelL | channelR | growthL | growthR | member => decide
        have hmem0 : (cfg x₀).base.kind = .member := ((hvalid x₀).isInner_iff_member hng0).mp hin0
        unfold IsProtectedEdgeType at hL
        rw [hmem0] at hL
        exact h_of_end0 hL
      · -- Addr(x₀) < 0 and Addr(x₀) + kL = Addr(x_{kL}) ≥ 0, so -kL ≤ Addr(x₀) ≤ -1
        have ha0_neg : (cfg x₀).base.addr ≤ -1 := by omega
        have ha0_lo : -(kL : ℤ) ≤ (cfg x₀).base.addr := by unfold IsInnerAddr at haddrL_in; omega
        have hmod : ∀ j, kL ≤ j → j < m →
            (cfg (stepSite ctx.cfg.B x₀ j)).base.addr % (ctx.cfg.Q : ℤ) = (cfg x₀).base.addr + (j : ℤ) := by
          intro j hkj hjm
          rw [isDomain_addr_mod hd j hjm, Int.emod_eq_of_lt (by omega) (by omega)]
        refine ⟨fun j hkj hjm => by rw [hmod j hkj hjm]; omega, ?_⟩
        rw [hmod (m - 1) (by omega) (by omega)]; omega
    · -- Age(x_{kL}) = U - 1 => Age(x₀) ≥ U - 1 - kL > growEnd => x₀ is left colony endcell
      have hdiff := age_diff_le_steps (fun i hi => (hleft_swp i hi).1) 0 kL (Nat.zero_le _) (by omega)
      have hst0 : stepSite ctx.cfg.B x₀ 0 = x₀ := by unfold stepSite; ring
      rw [hst0] at hdiff
      unfold LocMaintSpec.natDist at hdiff
      have hpast : ctx.cfg.growEnd < (cfg x₀).base.age := by have := hkL.1; omega
      exact h_of_end0 (left_protected_past_growEnd_isEndcell hL hpast)
  -- Step 2: On the right suffix {kR + 1, ..., m - 1}, all steps are same-work-period
  have hright_swp : ∀ r, r + 1 < m - (kR + 1) →
      SameWorkPeriod ctx.cfg.Q
        (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r)).base.addr
        (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r)).base.age
        (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (r + 1))).base.addr
        (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (r + 1))).base.age ∧
      SpaceConsistent ctx.cfg.B
        (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r)
        (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r)).base.addr
        (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (r + 1))
        (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (r + 1))).base.addr ∧
      ((cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r)).base.kind = .germ ↔
       (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (r + 1))).base.kind = .germ) := by
    intro r hr
    have hshift1 : stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r =
        stepSite ctx.cfg.B x₀ (kR + 1 + r) := by unfold stepSite; push_cast; ring
    have hshift2 : stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (r + 1) =
        stepSite ctx.cfg.B x₀ (kR + 1 + r + 1) := by unfold stepSite; push_cast; ring
    rw [hshift1, hshift2]
    have hnot_s := hkR_max (kR + 1 + r) (by omega)
    by_contra hc
    exact hnot_s ⟨by omega, hc⟩
  -- Deduce contradiction on the right suffix!
  obtain ⟨hstrR, _, hmR0⟩ := hstr_of kR hkR
  have hshift_end : stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) (m - 1 - (kR + 1)) =
      stepSite ctx.cfg.B x₀ (m - 1) := by
    unfold stepSite
    have h1 : ((kR + 1 : ℕ) : ℤ) + ((m - 1 - (kR + 1) : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) := by
      have := hkR.1; omega
    nlinarith
  rcases straddlesWorkPeriod_ages hstrR with ⟨_, hageU⟩ | ⟨hage0, _⟩
  · -- Age(x_{kR + 1}) = U - 1 => Age(x_{m-1}) > growEnd => right colony endcell, contradicting hleft_bound.2
    have hdiff := age_diff_le_steps (fun r hr => (hright_swp r hr).1)
      0 (m - 1 - (kR + 1)) (Nat.zero_le _) (by have := hkR.1; omega)
    have hst0' : stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) 0 =
        stepSite ctx.cfg.B x₀ (kR + 1) := by unfold stepSite; ring
    rw [hst0', hshift_end] at hdiff
    unfold LocMaintSpec.natDist at hdiff
    have hpast : ctx.cfg.growEnd < (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.age := by
      have := hkR.1; have := hd.1; omega
    have hendR := right_protected_past_growEnd_isEndcell hR hpast
    unfold IsColonyEndcell at hendR
    simp only [endAddr] at hendR
    have := hleft_bound.2
    omega
  · -- Age(x_{kR + 1}) = 0 => x_{kR + 1} is Member, and Addr(x_{kR+1}) = Addr(x_{kR+1}) % Q ≤ kR + 1
    have hmemR : (cfg (stepSite ctx.cfg.B x₀ (kR + 1))).base.kind = .member := hmR0 hage0
    have hinR : IsInnerAddr ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ (kR + 1))).base.addr :=
      (hvalid _).addr_member hmemR
    have hmod_le : (cfg (stepSite ctx.cfg.B x₀ (kR + 1))).base.addr % (ctx.cfg.Q : ℤ) ≤ ((kR + 1 : ℕ) : ℤ) :=
      hleft_bound.1 (kR + 1) (by omega) hkR.1
    rw [Int.emod_eq_of_lt hinR.1 hinR.2] at hmod_le
    -- Addr(x_{m-1}) = Addr(x_{kR+1}) + (m - 1 - (kR + 1)) ≤ m - 1 < Q - 1
    have haddr_end := domain_all_sameWorkPeriod_addr (fun r hr => (hright_swp r hr).2.1)
      (m - 1 - (kR + 1)) (by have := hkR.1; omega)
    rw [hshift_end] at haddr_end
    have haddr_lt : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr < (ctx.cfg.Q : ℤ) - 1 := by
      have := hkR.1; omega
    have haddr_nn : 0 ≤ (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr := by
      have := hinR.1; omega
    -- Also x_{m-1} is non-germ (by induction from kR + 1)
    have hnotg_end : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind ≠ .germ := by
      suffices ∀ r < m - (kR + 1),
          (cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) r)).base.kind ≠ .germ by
        have h := this (m - 1 - (kR + 1)) (by have := hkR.1; omega)
        rwa [hshift_end] at h
      intro r
      induction r with
      | zero =>
        intro _ hg
        have hst0' : stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (kR + 1)) 0 =
            stepSite ctx.cfg.B x₀ (kR + 1) := by unfold stepSite; ring
        rw [hst0', hmemR] at hg; cases hg
      | succ r ih =>
        intro hr hg
        have hprev := (hright_swp r hr).2.2.mpr hg
        exact ih (by omega) hprev
    have hng_end : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind.isNonGermLive := by
      have hl := hd.2.1 (m - 1) (by have := hd.1; omega)
      cases hk : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind with
      | vac | latent => rw [hk] at hl; exact absurd hl (by decide)
      | germ => exact absurd hk hnotg_end
      | channelL | channelR | growthL | growthR | member => decide
    have hmem_end : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind = .member :=
      ((hvalid _).isInner_iff_member hng_end).mp ⟨haddr_nn, by omega⟩
    unfold IsProtectedEdgeType at hR
    rw [hmem_end] at hR
    rw [isColonyEndcell_inner_iff ⟨haddr_nn, by omega⟩ .right] at hR
    simp only [endAddr] at hR
    omega

/-- **Single-domain core of Lemma 13.14(a):**
Let `D = {x₀, ..., x_{m-1}}` be a single domain of size `1 ≤ m < Q` in a valid configuration
whose endpoints `x₀` and `x_{m-1}` are both edges (`¬ HasSibling` outward) AND both have
protected edge types. Then `D` consists entirely of `Germ` cells in the same work period,
both edge cells are in their expansion period, `D` contains a cell with address `⌊Q/2⌋`,
and either `3 < m` or `m = 3` with both outside neighbors `x₀ - B` and `x₀ + 3B` not live. -/
theorem single_domain_both_protected_implies_germ {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hvalid : AllValidCells ctx.cfg cfg)
    (hd : IsDomain ctx cfg x₀ m) (hlt : m < ctx.cfg.Q)
    (hL : IsProtectedEdgeType ctx cfg x₀ .left)
    (hR : IsProtectedEdgeType ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right)
    (hnoL : ¬ HasSibling ctx cfg x₀ .left)
    (hnoR : ¬ HasSibling ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right) :
    (∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .germ) ∧
    (∀ k, k + 1 < m →
      SameWorkPeriod ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
        (cfg (stepSite ctx.cfg.B x₀ k)).base.age
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr
        (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age) ∧
    ctx.cfg.inExpansionPeriod .germ (cfg x₀).base.age ∧
    ctx.cfg.inExpansionPeriod .germ (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.age ∧
    (∃ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr = centerAddr ctx.cfg.Q) ∧
    (3 < m ∨ (m = 3 ∧
      ¬ (cfg (x₀ + Dir.left.sign * (ctx.cfg.B : ℤ))).base.kind.isLive ∧
      ¬ (cfg (stepSite ctx.cfg.B x₀ 3)).base.kind.isLive)) := by
  have hm_pos : 0 < m := hd.1
  have hall := domain_no_straddle_of_both_protected hvalid hd hlt hL hR
  have haddr : ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr = (cfg x₀).base.addr + (k : ℤ) :=
    domain_all_sameWorkPeriod_addr (fun k hk => (hall k hk).2.1)
  have hgerm_iff : ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .germ ↔ (cfg x₀).base.kind = .germ := by
    intro k
    induction k with
    | zero => intro _; simp [stepSite]
    | succ k ih =>
      intro hk
      rw [← (hall k hk).2.2, ih (by omega)]
  have haddr_end := haddr (m - 1) (by omega)
  -- Check whether x₀ is germ or non-germ
  by_cases hg0 : (cfg x₀).base.kind = .germ
  · -- Germ case
    have hall_g : ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .germ := fun k hk =>
      (hgerm_iff k hk).mpr hg0
    have hgm : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind = .germ := hall_g (m - 1) (by omega)
    unfold IsProtectedEdgeType at hL hR
    rw [hg0] at hL
    rw [hgm] at hR
    obtain ⟨hdirL, hexpL | hendL, hguardL⟩ := hL
    · obtain ⟨hdirR, hexpR | hendR, hguardR⟩ := hR
      · simp only [Dir.sign] at hdirL hdirR
        have haL_lt : (cfg x₀).base.addr < centerAddr ctx.cfg.Q := by omega
        have haR_gt : centerAddr ctx.cfg.Q < (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr := by omega
        -- Center cell index k_c
        let kc : ℕ := (centerAddr ctx.cfg.Q - (cfg x₀).base.addr).toNat
        have hkc_lt : kc < m := by omega
        have hkc_addr : (cfg (stepSite ctx.cfg.B x₀ kc)).base.addr = centerAddr ctx.cfg.Q := by
          rw [haddr kc hkc_lt]
          have : (kc : ℤ) = centerAddr ctx.cfg.Q - (cfg x₀).base.addr := Int.toNat_of_nonneg (by omega)
          omega
        have hm3 : 3 ≤ m := by omega
        refine ⟨hall_g, fun k hk => (hall k hk).1, hexpL, hexpR, ⟨kc, hkc_lt, hkc_addr⟩, ?_⟩
        by_cases hgt3 : 3 < m
        · exact Or.inl hgt3
        · right
          have hm_eq : m = 3 := by omega
          have ha0_eq : (cfg x₀).base.addr = centerAddr ctx.cfg.Q + Dir.left.sign := by
            simp only [Dir.sign]; omega
          have ha2_eq : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr =
              centerAddr ctx.cfg.Q + Dir.right.sign := by
            simp only [Dir.sign]; omega
          have hx0_plus2 : x₀ + 2 * Dir.left.neg.sign * (ctx.cfg.B : ℤ) =
              stepSite ctx.cfg.B x₀ (m - 1) := by
            rw [hm_eq]; unfold stepSite Dir.neg Dir.sign; norm_num
          have hx2_minus2 : stepSite ctx.cfg.B x₀ (m - 1) + 2 * Dir.right.neg.sign * (ctx.cfg.B : ℤ) = x₀ := by
            rw [hm_eq]; unfold stepSite Dir.neg Dir.sign; norm_num
          have hx2_plus1 : stepSite ctx.cfg.B x₀ (m - 1) + Dir.right.sign * (ctx.cfg.B : ℤ) =
              stepSite ctx.cfg.B x₀ 3 := by
            rw [hm_eq]; unfold stepSite Dir.sign; norm_num; ring
          have hdeadL : ¬ (cfg (x₀ + Dir.left.sign * (ctx.cfg.B : ℤ))).base.kind.isLive := by
            apply hguardL
            refine ⟨ha0_eq, ?_⟩
            rw [hx0_plus2]; exact hnoR
          have hdeadR : ¬ (cfg (stepSite ctx.cfg.B x₀ 3)).base.kind.isLive := by
            rw [← hx2_plus1]
            apply hguardR
            refine ⟨ha2_eq, ?_⟩
            rw [hx2_minus2]; exact hnoL
          exact ⟨hm_eq, hdeadL, hdeadR⟩
      · -- Addr(x_{m-1}) = 3Q - 1 contradicts Addr(x₀) < ⌊Q/2⌋ and m < Q
        simp only [Dir.sign, centerAddr] at hdirL
        simp only [germEndAddr] at hendR
        omega
    · -- Addr(x₀) = -2Q contradicts Addr(x_{m-1}) > ⌊Q/2⌋ and m < Q
      have hdirR := hR.1
      simp only [Dir.sign, centerAddr] at hdirR
      simp only [germEndAddr] at hendL
      omega
  · -- Non-germ case: Addr(x₀) ≤ 0 and Addr(x_{m-1}) ≥ Q - 1, contradicting m < Q!
    exfalso
    have hQge := ctx.cfg.hQ
    have hnotg_end : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind ≠ .germ := fun h =>
      hg0 ((hgerm_iff (m - 1) (by omega)).mp h)
    have ha0_le : (cfg x₀).base.addr ≤ 0 := by
      unfold IsProtectedEdgeType at hL
      cases hk : (cfg x₀).base.kind with
      | vac | latent => rw [hk] at hL; exact absurd hL id
      | germ => exact absurd hk hg0
      | member =>
        rw [hk] at hL
        have hin := (hvalid x₀).addr_member hk
        rw [isColonyEndcell_inner_iff hin .left] at hL
        simp only [endAddr] at hL; omega
      | channelL =>
        have hc := (hvalid x₀).addr_channel .left hk
        unfold IsChannelAddr at hc; omega
      | channelR => rw [hk] at hL; cases hL.1
      | growthL =>
        have hg := (hvalid x₀).addr_growth .left hk
        unfold IsGrowthAddr at hg; omega
      | growthR => rw [hk] at hL; cases hL.1
    have haR_ge : (ctx.cfg.Q : ℤ) - 1 ≤ (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr := by
      unfold IsProtectedEdgeType at hR
      cases hk : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind with
      | vac | latent => rw [hk] at hR; exact absurd hR id
      | germ => exact absurd hk hnotg_end
      | member =>
        rw [hk] at hR
        have hin := (hvalid _).addr_member hk
        rw [isColonyEndcell_inner_iff hin .right] at hR
        simp only [endAddr] at hR; omega
      | channelL => rw [hk] at hR; cases hR.1
      | channelR =>
        have hc := (hvalid _).addr_channel .right hk
        unfold IsChannelAddr at hc; omega
      | growthL => rw [hk] at hR; cases hR.1
      | growthR =>
        have hg := (hvalid _).addr_growth .right hk
        unfold IsGrowthAddr at hg; omega
    omega

/-- Predicate capturing the germ exception in Lemma 13.14(a): a single domain of `Germ` cells
in the same work period, with both endpoints in their expansion period, containing a cell at
address `⌊Q/2⌋`, of size either `> 3`, or `= 3` with both adjacent outside neighbors not live. -/
def IsProtectedGermException {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (x₀ : ℤ) (m : ℕ) : Prop :=
  IsDomain ctx cfg x₀ m ∧
  (∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.kind = .germ) ∧
  (∀ k, k + 1 < m →
    SameWorkPeriod ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ k)).base.addr
      (cfg (stepSite ctx.cfg.B x₀ k)).base.age
      (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.addr
      (cfg (stepSite ctx.cfg.B x₀ (k + 1))).base.age) ∧
  ctx.cfg.inExpansionPeriod .germ (cfg x₀).base.age ∧
  ctx.cfg.inExpansionPeriod .germ (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.age ∧
  (∃ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr = centerAddr ctx.cfg.Q) ∧
  (3 < m ∨ (m = 3 ∧
    ¬ (cfg (x₀ + Dir.left.sign * (ctx.cfg.B : ℤ))).base.kind.isLive ∧
    ¬ (cfg (stepSite ctx.cfg.B x₀ 3)).base.kind.isLive))

/-- **Lemma 13.14(a):** If a maximal multi-domain `{x₀, ..., x₀ + (m - 1)*B}` has size `m < Q`,
then either at least one of its outer edges is exposed, OR it is a single expanding germ domain
containing `⌊Q/2⌋` of size `> 3`, or of size `3` with non-live adjacent outside neighbors. -/
theorem lemma_13_14_a {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hvalid : AllValidCells ctx.cfg cfg)
    (hmax : IsMaximalMultiDomain ctx cfg x₀ m) (hlt : m < ctx.cfg.Q) :
    (IsExposedEdge ctx cfg x₀ .left ∨
     IsExposedEdge ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right) ∨
    IsProtectedGermException ctx cfg x₀ m := by
  obtain ⟨hm, hnoL, hnoR⟩ := hmax
  have hm_pos : 0 < m := hm.1
  have hlive0 : (cfg x₀).base.kind.isLive := by simpa [stepSite] using hm.2.1 0 hm.1
  have hliveEnd : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind.isLive := hm.2.1 (m - 1) (by omega)
  by_cases hL : IsProtectedEdgeType ctx cfg x₀ .left
  · by_cases hR : IsProtectedEdgeType ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right
    · -- Both outer edges are protected! Show there can be NO internal junction.
      let isJunc (k : ℕ) : Prop :=
        k + 1 < m ∧ ¬ HasSibling ctx cfg (stepSite ctx.cfg.B x₀ k) .right
      by_cases hexJ : ∃ k, isJunc k
      · exfalso
        classical
        let jL : ℕ := Nat.find hexJ
        have hjL : isJunc jL := Nat.find_spec hexJ
        have hjL_min : ∀ i < jL, ¬ isJunc i := fun i hi => Nat.find_min hexJ hi
        have hbddR : BddAbove { k | isJunc k } := ⟨m, fun k hk => le_of_lt (by have := hk.1; omega)⟩
        let jR : ℕ := sSup { k | isJunc k }
        have hjR : isJunc jR := Nat.sSup_mem ⟨jL, hjL⟩ hbddR
        have hjL_le_jR : jL ≤ jR := le_csSup hbddR hjL
        have hjR_max : ∀ i, jR < i → ¬ isJunc i := fun i hi hji =>
          not_lt_of_ge (le_csSup hbddR hji) hi
        -- First component domain D1 = {x₀, ..., x_{jL}}
        have hD1 : IsDomain ctx cfg x₀ (jL + 1) := by
          refine ⟨by omega, fun k hk => hm.2.1 k (by omega), fun k hk => ?_⟩
          have hnotj := hjL_min k (by omega)
          by_contra hns
          exact hnotj ⟨by omega, hns⟩
        have hjL_junc : IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ jL) .right ∧
            IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ (jL + 1)) .left := by
          rcases hm.2.2 jL hjL.1 with hsib | hj
          · exact absurd hsib hjL.2
          · exact hj
        have hcore1 := single_domain_both_protected_implies_germ hvalid hD1 (by omega)
          hL hjL_junc.1.2.2 hnoL hjL.2
        have hD1_all := domain_no_straddle_of_both_protected hvalid hD1 (by omega) hL hjL_junc.1.2.2
        have hD1_addr := domain_all_sameWorkPeriod_addr (fun k hk => (hD1_all k hk).2.1) jL (by omega)
        -- D1 has Addr(x₀) < ⌊Q/2⌋ < Addr(x_{jL}) and Addr(x_{jL}) % Q = Q - 1
        have hL_germ : (cfg x₀).base.kind = .germ := by simpa [stepSite] using hcore1.1 0 (by omega)
        have hR1_germ : (cfg (stepSite ctx.cfg.B x₀ jL)).base.kind = .germ := hcore1.1 jL (by omega)
        have ha0_lt : (cfg x₀).base.addr < centerAddr ctx.cfg.Q := by
          have h := hL; unfold IsProtectedEdgeType at h; rw [hL_germ] at h
          have h1 := h.1; simp [Dir.sign] at h1; omega
        have hajL_gt : centerAddr ctx.cfg.Q < (cfg (stepSite ctx.cfg.B x₀ jL)).base.addr := by
          have h := hjL_junc.1.2.2; unfold IsProtectedEdgeType at h; rw [hR1_germ] at h
          have h1 := h.1; simp [Dir.sign] at h1; omega
        have hajL_mod : (cfg (stepSite ctx.cfg.B x₀ jL)).base.addr % (ctx.cfg.Q : ℤ) = (ctx.cfg.Q : ℤ) - 1 :=
          hjL_junc.1.2.1
        have hajL_ge : (ctx.cfg.Q : ℤ) - 1 ≤ (cfg (stepSite ctx.cfg.B x₀ jL)).base.addr := by
          by_contra hlt'
          push Not at hlt'
          have hQpos : (0 : ℤ) < (ctx.cfg.Q : ℤ) := by have := ctx.cfg.hQ; omega
          have h0 : 0 ≤ (cfg (stepSite ctx.cfg.B x₀ jL)).base.addr := by
            unfold centerAddr at hajL_gt; omega
          rw [Int.emod_eq_of_lt h0 (by omega)] at hajL_mod
          omega
        have hjL_size : (ctx.cfg.Q : ℤ) - centerAddr ctx.cfg.Q ≤ (jL : ℤ) := by omega
        -- Last component domain D2 = {x_{jR + 1}, ..., x_{m - 1}}
        have hshift2 : ∀ r, stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (jR + 1)) r =
            stepSite ctx.cfg.B x₀ (jR + 1 + r) := by
          intro r; unfold stepSite; push_cast; ring
        have hD2 : IsDomain ctx cfg (stepSite ctx.cfg.B x₀ (jR + 1)) (m - (jR + 1)) := by
          refine ⟨by omega, fun r hr => ?_, fun r hr => ?_⟩
          · rw [hshift2]; exact hm.2.1 (jR + 1 + r) (by omega)
          · rw [hshift2]
            have hnotj := hjR_max (jR + 1 + r) (by omega)
            by_contra hns
            exact hnotj ⟨by omega, hns⟩
        have hjR_junc : IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ jR) .right ∧
            IsProtectedColonyEndcell ctx cfg (stepSite ctx.cfg.B x₀ (jR + 1)) .left := by
          rcases hm.2.2 jR hjR.1 with hsib | hj
          · exact absurd hsib hjR.2
          · exact hj
        have hnoL2 : ¬ HasSibling ctx cfg (stepSite ctx.cfg.B x₀ (jR + 1)) .left := by
          intro hsib
          have hsym := (hasSibling_symm ctx cfg (stepSite ctx.cfg.B x₀ jR) .right).mpr
          rw [← stepSite_succ] at hsym
          exact hjR.2 (hsym hsib)
        have hshift2_end : stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (jR + 1)) (m - (jR + 1) - 1) =
            stepSite ctx.cfg.B x₀ (m - 1) := by
          rw [hshift2]; congr 1; have := hjR.1; omega
        have hR2 : IsProtectedEdgeType ctx cfg
            (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (jR + 1)) (m - (jR + 1) - 1)) .right := by
          rw [hshift2_end]; exact hR
        have hnoR2 : ¬ HasSibling ctx cfg
            (stepSite ctx.cfg.B (stepSite ctx.cfg.B x₀ (jR + 1)) (m - (jR + 1) - 1)) .right := by
          rw [hshift2_end]; exact hnoR
        have hcore2 := single_domain_both_protected_implies_germ hvalid hD2 (by omega)
          hjR_junc.2.2.2 hR2 hnoL2 hnoR2
        have hD2_all := domain_no_straddle_of_both_protected hvalid hD2 (by omega)
          hjR_junc.2.2.2 hR2
        have hD2_addr := domain_all_sameWorkPeriod_addr (fun r hr => (hD2_all r hr).2.1)
          (m - (jR + 1) - 1) (by have := hjR.1; omega)
        rw [hshift2_end] at hD2_addr
        have hL2_germ : (cfg (stepSite ctx.cfg.B x₀ (jR + 1))).base.kind = .germ := by
          simpa [stepSite] using hcore2.1 0 (by omega)
        have hR2_germ : (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.kind = .germ := by
          have := hcore2.1 (m - (jR + 1) - 1) (by have := hjR.1; omega)
          rwa [hshift2_end] at this
        have hajR_lt : (cfg (stepSite ctx.cfg.B x₀ (jR + 1))).base.addr < centerAddr ctx.cfg.Q := by
          have h := hjR_junc.2.2.2; unfold IsProtectedEdgeType at h; rw [hL2_germ] at h
          have h1 := h.1; simp [Dir.sign] at h1; omega
        have ham_gt : centerAddr ctx.cfg.Q < (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.addr := by
          have h := hR; unfold IsProtectedEdgeType at h; rw [hR2_germ] at h
          have h1 := h.1; simp [Dir.sign] at h1; omega
        have hajR_mod : (cfg (stepSite ctx.cfg.B x₀ (jR + 1))).base.addr % (ctx.cfg.Q : ℤ) = 0 :=
          hjR_junc.2.2.1
        have hajR_le : (cfg (stepSite ctx.cfg.B x₀ (jR + 1))).base.addr ≤ 0 := by
          by_contra hgt0
          push Not at hgt0
          have hltQ : (cfg (stepSite ctx.cfg.B x₀ (jR + 1))).base.addr < (ctx.cfg.Q : ℤ) := by
            unfold centerAddr at hajR_lt; omega
          rw [Int.emod_eq_of_lt (by omega) hltQ] at hajR_mod
          omega
        have hjR_size : centerAddr ctx.cfg.Q + 1 ≤ ((m - (jR + 1) - 1 : ℕ) : ℤ) := by omega
        -- Combine sizes: m ≥ (jL + 1) + (m - (jR + 1)) ≥ Q + 3 > Q!
        have := hjR.1
        omega
      · -- No internal junction => M is a single domain!
        have hD : IsDomain ctx cfg x₀ m := by
          refine ⟨hm.1, hm.2.1, fun k hk => ?_⟩
          by_contra hns
          exact hexJ ⟨k, hk, hns⟩
        have hcore := single_domain_both_protected_implies_germ hvalid hD hlt hL hR hnoL hnoR
        exact Or.inr ⟨hD, hcore⟩
    · exact Or.inl (Or.inr ⟨⟨hliveEnd, hnoR⟩, hR⟩)
  · exact Or.inl (Or.inl ⟨⟨hlive0, hnoL⟩, hL⟩)

/-- **Corollary of Lemma 13.14(a):** In a germ exception of Lemma 13.14(a), every cell has
`Age > 0`; and if the center cell at `⌊Q/2⌋` has `Age ≤ grow-end`, then *every* cell in the
germ domain is in its expansion period `(0, grow-end]`. -/
theorem lemma_13_14_a_all_in_expansion {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m : ℕ}
    (hexc : IsProtectedGermException ctx cfg x₀ m)
    (hcenter_le : ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr = centerAddr ctx.cfg.Q →
      (cfg (stepSite ctx.cfg.B x₀ k)).base.age ≤ ctx.cfg.growEnd) :
    ∀ k < m, ctx.cfg.inExpansionPeriod .germ (cfg (stepSite ctx.cfg.B x₀ k)).base.age := by
  obtain ⟨hD, hall_g, hswp, hexp0, hexpEnd, ⟨kc, hkc_lt, hkc_addr⟩, _⟩ := hexc
  have haddr : ∀ k < m, (cfg (stepSite ctx.cfg.B x₀ k)).base.addr = (cfg x₀).base.addr + (k : ℤ) := by
    refine domain_all_sameWorkPeriod_addr fun k hk => ?_
    have hsib := hD.2.2 k hk
    unfold HasSibling at hsib
    rw [← stepSite_succ] at hsib
    rcases hsib.2.2.1 with ⟨_, hsp, _, _, _, _⟩ | ⟨_, hstr, hm1, hm2⟩
    · rwa [← stepSite_succ] at hsp
    · exfalso
      rcases straddlesWorkPeriod_ages hstr with ⟨h0, _⟩ | ⟨h0, _⟩
      · have h1 := hm1 h0; rw [hall_g k (by omega)] at h1; cases h1
      · have h1 := hm2 h0; rw [hall_g (k + 1) hk] at h1; cases h1
  -- Age is non-decreasing from 0 to kc and non-increasing from kc to m - 1
  have hmono_left : ∀ i j, i ≤ j → j ≤ kc →
      (cfg (stepSite ctx.cfg.B x₀ i)).base.age ≤ (cfg (stepSite ctx.cfg.B x₀ j)).base.age := by
    intro i j hij hjkc
    induction j with
    | zero => have hi0 : i = 0 := by omega
              rw [hi0]
    | succ r ih =>
      by_cases hir : i ≤ r
      · have hprev := ih hir (by omega)
        have hlt_c : (cfg (stepSite ctx.cfg.B x₀ r)).base.addr < centerAddr ctx.cfg.Q := by
          rw [haddr r (by omega), ← hkc_addr, haddr kc hkc_lt]; omega
        have hdist : distCenter ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ (r + 1))).base.addr <
            distCenter ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ r)).base.addr := by
          have ha1 : (cfg (stepSite ctx.cfg.B x₀ (r + 1))).base.addr =
              (cfg (stepSite ctx.cfg.B x₀ r)).base.addr + 1 := by
            rw [haddr (r + 1) (by omega), haddr r (by omega)]; push_cast; ring
          rw [ha1]; exact distCenter_lt_of_left_of_center hlt_c
        have hstep := (sameWorkPeriod_of_dist_lt
          ((sameWorkPeriod_symm _ _ _ _ _).mp (hswp r (by omega))) hdist).1
        omega
      · have hir1 : i = r + 1 := by omega
        rw [hir1]
  have hmono_right : ∀ i j, kc ≤ i → i ≤ j → j < m →
      (cfg (stepSite ctx.cfg.B x₀ j)).base.age ≤ (cfg (stepSite ctx.cfg.B x₀ i)).base.age := by
    intro i j hkci hij hjm
    induction j with
    | zero => have hi0 : i = 0 := by omega
              rw [hi0]
    | succ r ih =>
      by_cases hir : i ≤ r
      · have hprev := ih hir (by omega)
        have hgt_c : centerAddr ctx.cfg.Q < (cfg (stepSite ctx.cfg.B x₀ (r + 1))).base.addr := by
          rw [haddr (r + 1) hjm, ← hkc_addr, haddr kc hkc_lt]; omega
        have hdist : distCenter ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ r)).base.addr <
            distCenter ctx.cfg.Q (cfg (stepSite ctx.cfg.B x₀ (r + 1))).base.addr := by
          have ha1 : (cfg (stepSite ctx.cfg.B x₀ r)).base.addr =
              (cfg (stepSite ctx.cfg.B x₀ (r + 1))).base.addr - 1 := by
            rw [haddr (r + 1) hjm, haddr r (by omega)]; push_cast; ring
          rw [ha1]; exact distCenter_lt_of_right_of_center hgt_c
        have hstep := (sameWorkPeriod_of_dist_lt (hswp r hjm) hdist).1
        omega
      · have hir1 : i = r + 1 := by omega
        rw [hir1]
  have hage0_pos : 0 < (cfg x₀).base.age := (ctx.cfg.inExpansionPeriod_bounds hexp0).1
  have hageEnd_pos : 0 < (cfg (stepSite ctx.cfg.B x₀ (m - 1))).base.age :=
    (ctx.cfg.inExpansionPeriod_bounds hexpEnd).1
  have hageC_le : (cfg (stepSite ctx.cfg.B x₀ kc)).base.age ≤ ctx.cfg.growEnd :=
    hcenter_le kc hkc_lt hkc_addr
  intro k hk
  unfold ProgramConfig.inExpansionPeriod
  simp only [↓reduceIte]
  by_cases hle : k ≤ kc
  · have h1 := hmono_left 0 k (Nat.zero_le _) hle
    have h2 := hmono_left k kc hle (le_refl _)
    have hst0 : stepSite ctx.cfg.B x₀ 0 = x₀ := by unfold stepSite; ring
    rw [hst0] at h1
    omega
  · have h1 := hmono_right k (m - 1) (by omega) (by omega) (by omega)
    have h2 := hmono_right kc k (le_refl _) (by omega) hk
    omega

/-- **Lemma 13.14(b) (General form for size `m ≤ Q - d`):**
If a maximal multi-domain has size `m ≤ Q - d` (`d > 0`), then *any* maximal multi-domain `M'`
in a valid configuration `cfg'` whose size satisfies `m' < m + d` (covering death of outside
neighbors `m' = m`, shrinking `m' ≤ m`, and total growth by `< d` steps `m' < m + d`) still
has size `m' < Q` and therefore still has at least one exposed edge unless `M'` is the
protected germ exception of Lemma 13.14(a). -/
theorem lemma_13_14_b_general {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg' : LatticeCfg P R U M W C PlCmd} {x₀' : ℤ} {m m' d : ℕ}
    (hm_le : m + d ≤ ctx.cfg.Q) (hm'_lt : m' < m + d)
    (hvalid' : AllValidCells ctx.cfg cfg')
    (hmax' : IsMaximalMultiDomain ctx cfg' x₀' m') :
    (IsExposedEdge ctx cfg' x₀' .left ∨
     IsExposedEdge ctx cfg' (stepSite ctx.cfg.B x₀' (m' - 1)) .right) ∨
    IsProtectedGermException ctx cfg' x₀' m' :=
  lemma_13_14_a hvalid' hmax' (by omega)

/-- **Lemma 13.14(b) (Non-germ corollary — unconditional):**
For any non-germ maximal multi-domain of size `m ≤ Q - d` (`d > 0`), any resulting non-germ
maximal multi-domain `M'` of size `m' < m + d` (obtained by death of outside neighbors,
shrinking, or growing by fewer than `d` total steps) ALWAYS has at least one exposed edge. -/
theorem lemma_13_14_b_nonGerm {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg' : LatticeCfg P R U M W C PlCmd} {x₀' : ℤ} {m m' d : ℕ}
    (hm_le : m + d ≤ ctx.cfg.Q) (hm'_lt : m' < m + d)
    (hvalid' : AllValidCells ctx.cfg cfg')
    (hmax' : IsMaximalMultiDomain ctx cfg' x₀' m')
    (hnonGerm : ∃ k < m', (cfg' (stepSite ctx.cfg.B x₀' k)).base.kind ≠ .germ) :
    IsExposedEdge ctx cfg' x₀' .left ∨
    IsExposedEdge ctx cfg' (stepSite ctx.cfg.B x₀' (m' - 1)) .right := by
  rcases lemma_13_14_b_general hm_le hm'_lt hvalid' hmax' with hexp | hexc
  · exact hexp
  · exfalso
    rcases hnonGerm with ⟨k, hk, hng⟩
    exact hng (hexc.2.1 k hk)

/-- **Lemma 13.14(b) (Single-edge protection distance for a domain anchored at a colony endcell):**
If a multi-domain of size `m ≤ Q - d` (`d > 0`) has its left edge at a left colony endcell
(`Addr(x₀) % Q = 0`), then neither shrinking (moving right edge left to any `k < m`) nor
growing right by fewer than `d` steps (`s < d`) can place the right edge at a right colony endcell
(`Addr % Q = Q - 1`). Symmetrically for a right colony endcell. -/
theorem lemma_13_14_b_anchored_left_no_right_endcell {Q m d : ℕ} {a₀ : ℤ}
    (hm_pos : 0 < m) (hd_pos : 0 < d) (hm_le : m + d ≤ Q)
    (hleft : IsColonyEndcell Q .left a₀) :
    (∀ k < m, ¬ IsColonyEndcell Q .right (a₀ + (k : ℤ))) ∧
    (∀ s < d, ¬ IsColonyEndcell Q .right (a₀ + ((m - 1 + s : ℕ) : ℤ))) := by
  unfold IsColonyEndcell at hleft ⊢
  simp only [endAddr] at hleft ⊢
  constructor
  · intro k hk heq
    rw [Int.add_emod, hleft, zero_add, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)] at heq
    omega
  · intro s hs heq
    rw [Int.add_emod, hleft, zero_add, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)] at heq
    omega

/-- **Erratum / Subtlety in Lemma 13.14(a) (p. 128):**
In a doubly protected germ domain of size `3` (`{⌊Q/2⌋ - 1, ⌊Q/2⌋, ⌊Q/2⌋ + 1}`) with dead
outside neighbors, both edge cells can be in their expansion period `(0, grow-end]` (at
`Age = grow-end`) while the center cell at `⌊Q/2⌋` has `Age = grow-end + 1 > grow-end`
(hence NOT in its expansion period). -/
theorem erratum_13_14_center_age_exceeds_growEnd (c : ProgramConfig) (hQ4 : 4 ≤ c.Q) :
    ∃ (ctx : ConsistencyCtx Unit) (cfg : LatticeCfg Unit Unit Unit Unit Unit Unit Unit),
      ctx.cfg = c ∧
      AllValidCells c cfg ∧
      IsMaximalMultiDomain ctx cfg 0 3 ∧
      IsProtectedEdge ctx cfg 0 .left ∧
      IsProtectedEdge ctx cfg (stepSite c.B 0 2) .right ∧
      ¬ c.inExpansionPeriod .germ (cfg (stepSite c.B 0 1)).base.age := by
  let ctx : ConsistencyCtx Unit :=
    { cfg := c
      colorFit := ColorFit.eqFit Unit
      lmSpec := defaultLocMaintSpec c ∅
      gGrowing := fun _ => false }
  let mkGerm (a : ℤ) (age : ℕ) : ExtCellState Unit Unit Unit Unit Unit Unit Unit :=
    { base :=
        { kind := .germ
          addr := a
          age := age
          info := ⟨(), (), ()⟩
          hold := ⟨(), (), ()⟩
          mail := fun _ => ()
          work := ()
          color := ()
          doomed := false
          growing := fun _ => false
          creating := fun _ => false
          wait := fun _ => 0 }
      plCommands := ()
      gSize := 3
      dominant := false
      depth := fun _ => 1
      depthField := fun _ _ => 1
      frozen := 0 }
  let sDead : ExtCellState Unit Unit Unit Unit Unit Unit Unit :=
    { (mkGerm 0 0) with base := { (mkGerm 0 0).base with kind := .latent } }
  let s0 := mkGerm (centerAddr c.Q - 1) c.growEnd
  let s1 := mkGerm (centerAddr c.Q) (c.growEnd + 1)
  let s2 := mkGerm (centerAddr c.Q + 1) c.growEnd
  let cfg : LatticeCfg Unit Unit Unit Unit Unit Unit Unit := fun z =>
    if z = 0 then s0
    else if z = (c.B : ℤ) then s1
    else if z = 2 * (c.B : ℤ) then s2
    else sDead
  have hBpos : (0 : ℤ) < (c.B : ℤ) := by exact_mod_cast c.hB
  have hb := c.phase_boundaries_strict_mono
  have hge_pos : 0 < c.growEnd := by omega
  have hge1_lt_U : c.growEnd + 1 < c.U := by unfold ProgramConfig.U; omega
  have hge_lt_U : c.growEnd < c.U := by omega
  have hneB0 : (c.B : ℤ) ≠ 0 := by omega
  have hne2B0 : 2 * (c.B : ℤ) ≠ 0 := by omega
  have hne2BB : 2 * (c.B : ℤ) ≠ (c.B : ℤ) := by omega
  have hst0 : stepSite c.B 0 0 = 0 := by unfold stepSite; ring
  have hst1 : stepSite c.B 0 1 = (c.B : ℤ) := by unfold stepSite; ring
  have hst2 : stepSite c.B 0 2 = 2 * (c.B : ℤ) := by unfold stepSite; ring
  have hst3 : stepSite c.B 0 3 = 3 * (c.B : ℤ) := by unfold stepSite; ring
  have hdead_neg : cfg (0 + Dir.left.sign * (c.B : ℤ)) = sDead := by
    have h1 : 0 + Dir.left.sign * (c.B : ℤ) ≠ 0 := by simp [Dir.sign]; omega
    have h2 : 0 + Dir.left.sign * (c.B : ℤ) ≠ (c.B : ℤ) := by simp [Dir.sign]; omega
    have h3 : 0 + Dir.left.sign * (c.B : ℤ) ≠ 2 * (c.B : ℤ) := by simp [Dir.sign]; omega
    simp only [cfg, h1, h2, h3, ↓reduceIte]
  have hdead_3 : cfg (2 * (c.B : ℤ) + Dir.right.sign * (c.B : ℤ)) = sDead := by
    have h1 : 2 * (c.B : ℤ) + Dir.right.sign * (c.B : ℤ) ≠ 0 := by simp [Dir.sign]; omega
    have h2 : 2 * (c.B : ℤ) + Dir.right.sign * (c.B : ℤ) ≠ (c.B : ℤ) := by simp [Dir.sign]; omega
    have h3 : 2 * (c.B : ℤ) + Dir.right.sign * (c.B : ℤ) ≠ 2 * (c.B : ℤ) := by simp [Dir.sign]; omega
    simp only [cfg, h1, h2, h3, ↓reduceIte]
  have hcfg0 : cfg 0 = s0 := by simp only [cfg, ↓reduceIte]
  have hcfg1 : cfg (c.B : ℤ) = s1 := by simp only [cfg, hneB0, ↓reduceIte]
  have hcfg2 : cfg (2 * (c.B : ℤ)) = s2 := by simp only [cfg, hne2B0, hne2BB, ↓reduceIte]
  have hnoL : ¬ HasSibling ctx cfg 0 .left := by
    intro hsib
    have hl := hsib.2.1
    rw [hdead_neg] at hl
    exact hl trivial
  have hnoR : ¬ HasSibling ctx cfg (stepSite c.B 0 2) .right := by
    intro hsib
    have hl := hsib.2.1
    rw [hst2, hdead_3] at hl
    exact hl trivial
  have hsib01 : HasSibling ctx cfg 0 .right := by
    unfold HasSibling AreSiblings
    have h01 : (0 : ℤ) + Dir.right.sign * (c.B : ℤ) = (c.B : ℤ) := by simp [Dir.sign]
    rw [h01, hcfg0, hcfg1]
    refine ⟨(by decide : CellKind.germ.isLive), (by decide : CellKind.germ.isLive),
            Or.inl ⟨?_, ?_, by simp [s0, s1, mkGerm],
              fun h => by simp [s0, mkGerm] at h, fun h => by simp [s1, mkGerm] at h, ?_⟩,
            rfl, fun _ _ h => by simp [ctx] at h⟩
    · right
      simp only [s0, s1, mkGerm, ctx]
      refine ⟨?_, by omega, by omega⟩
      unfold distCenter; omega
    · unfold SpaceConsistent originBase; simp [s0, s1, mkGerm, ctx]; ring
    · intro f _ _; cases f <;> rfl
  have hsib12 : HasSibling ctx cfg (c.B : ℤ) .right := by
    unfold HasSibling AreSiblings
    have h2B : (c.B : ℤ) + Dir.right.sign * (c.B : ℤ) = 2 * (c.B : ℤ) := by simp [Dir.sign]; ring
    rw [h2B, hcfg1, hcfg2]
    refine ⟨(by decide : CellKind.germ.isLive), (by decide : CellKind.germ.isLive),
            Or.inl ⟨?_, ?_, by simp [s1, s2, mkGerm],
              fun h => by simp [s1, mkGerm] at h, fun h => by simp [s2, mkGerm] at h, ?_⟩,
            rfl, fun _ _ h => by simp [ctx] at h⟩
    · left
      simp only [s1, s2, mkGerm, ctx]
      refine ⟨?_, by omega, by omega⟩
      unfold distCenter; omega
    · unfold SpaceConsistent originBase; simp [s1, s2, mkGerm, ctx]; ring
    · intro f _ _; cases f <;> rfl
  refine ⟨ctx, cfg, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- AllValidCells
    intro z
    by_cases h0 : z = 0
    · subst h0; rw [hcfg0]
      refine ⟨fun _ => hge_lt_U, by simp [s0, mkGerm],
              fun j => by cases j <;> simp [s0, mkGerm, CellKind.channel],
              fun j => by cases j <;> simp [s0, mkGerm, CellKind.growth],
              fun _ => by unfold IsGermAddr; simp [s0, mkGerm, centerAddr]; omega⟩
    · by_cases h1 : z = (c.B : ℤ)
      · subst h1; rw [hcfg1]
        refine ⟨fun _ => hge1_lt_U, by simp [s1, mkGerm],
                fun j => by cases j <;> simp [s1, mkGerm, CellKind.channel],
                fun j => by cases j <;> simp [s1, mkGerm, CellKind.growth],
                fun _ => by unfold IsGermAddr; simp [s1, mkGerm, centerAddr]; omega⟩
      · by_cases h2 : z = 2 * (c.B : ℤ)
        · subst h2; rw [hcfg2]
          refine ⟨fun _ => hge_lt_U, by simp [s2, mkGerm],
                  fun j => by cases j <;> simp [s2, mkGerm, CellKind.channel],
                  fun j => by cases j <;> simp [s2, mkGerm, CellKind.growth],
                  fun _ => by unfold IsGermAddr; simp [s2, mkGerm, centerAddr]; omega⟩
        · have hcfgD : cfg z = sDead := by simp only [cfg, h0, h1, h2, ↓reduceIte]
          rw [hcfgD]
          refine ⟨fun hl => absurd hl (by simp [sDead, CellKind.isLive, CellKind.isDead]),
                  by simp [sDead, mkGerm],
                  fun j => by cases j <;> simp [sDead, mkGerm, CellKind.channel],
                  fun j => by cases j <;> simp [sDead, mkGerm, CellKind.growth],
                  by simp [sDead, mkGerm]⟩
  · -- IsMaximalMultiDomain ctx cfg 0 3
    refine ⟨⟨by omega, ?_, ?_⟩, hnoL, hnoR⟩
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hst0, hcfg0]; exact (by decide : CellKind.germ.isLive)
      · rw [hst1, hcfg1]; exact (by decide : CellKind.germ.isLive)
      · rw [hst2, hcfg2]; exact (by decide : CellKind.germ.isLive)
    · intro k hk
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · left; rw [hst0]; exact hsib01
      · left; rw [hst1]; exact hsib12
  · -- IsProtectedEdge ctx cfg 0 .left
    refine ⟨⟨by rw [hcfg0]; exact (by decide : CellKind.germ.isLive), hnoL⟩, ?_⟩
    unfold IsProtectedEdgeType
    rw [hcfg0]
    refine ⟨by simp [s0, mkGerm, Dir.sign, ctx], Or.inl ?_, ?_⟩
    · unfold ProgramConfig.inExpansionPeriod; simp [s0, mkGerm, ctx]; exact hge_pos
    · intro _
      rw [hdead_neg]
      exact fun h => h trivial
  · -- IsProtectedEdge ctx cfg (stepSite c.B 0 2) .right
    refine ⟨⟨by rw [hst2, hcfg2]; exact (by decide : CellKind.germ.isLive), hnoR⟩, ?_⟩
    unfold IsProtectedEdgeType
    rw [hst2, hcfg2]
    refine ⟨by simp [s2, mkGerm, Dir.sign, ctx], Or.inl ?_, ?_⟩
    · unfold ProgramConfig.inExpansionPeriod; simp [s2, mkGerm, ctx]; exact hge_pos
    · intro _
      rw [hdead_3]
      exact fun h => h trivial
  · -- ¬ c.inExpansionPeriod .germ (cfg (stepSite c.B 0 1)).base.age
    rw [hst1, hcfg1]
    simp only [s1, mkGerm]
    exact c.not_inExpansionPeriod_of_gt_growEnd .germ (by omega)

end Gacs.Sec13
