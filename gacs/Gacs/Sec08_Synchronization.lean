import Gacs.Sec02_Automata
import Gacs.Sec04_Codes
import Mathlib.Tactic

/-!
# Section 8: Synchronization, Commutative Simulation, and Variable-Period Simulation

Faithful Lean 4 formalization of Section 8 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Definitions 8.1–8.8:** Totally asynchronous cellular automata `ACA(Tr)`, free sites `L(ξ)`,
  partial updates `Tr(ξ, E)`, update sets `U(t, η)`, indicator `χ`, effective age `τ(x, t, η)`,
  invariant histories, and commutative transition functions `Tr(ξ, {x}, {y}) = Tr(ξ, {y}, {x})`.
- **Notation 8.9 & Definition 8.10:** Smallest absolute-value remainder `a amod U` and the
  **Marching Soldiers** scheme `marchTr U Tr₂` over `(Cur, Prev, Age)`.
- **Theorem 8.1 (Commutative Simulation):**
  For every odd `U ≥ 3` (in particular `U = 3`) and every deterministic transition function
  `Tr₂ : DetTr S₂`, `marchTr U Tr₂` is commutative (`marchTr_isCommutative`), simulates
  `CA(Tr₂)` synchronously in `Cur` with every site changing state at every step
  (`marchTr_sync_evolve`, `theorem_8_1_commutative_simulation`), and satisfies the Figure 6
  1-Lipschitz effective-age bound and invariant-histories property for `ACA`
  (`marchTr_aca_invariant`, `marchTr_hasInvariantHistories`).
- **Corollary 8.11 (Variable-Period Simulation):**
  Augmenting Marching Soldiers with a 1-bit `tick` toggle (`marchTickTr`) enforces the
  time-marking requirement eq. (7.24) of `Prim-var(Tr₁, 1, T_•, T^•, 0)` even when a cell is
  blocked by a lagging neighbor. Using a light-cone induction on multiples of `T_• / 2`
  (matching p. 72: delayed observations `t' ≤ σ₂ - T_• / 2` bound information propagation),
  we prove global 1-Lipschitz effective age, liveness `τ(x, 2 s T^•) ≥ s`, exact evaluation of
  `σ(x, s) = inf { t ≥ 0 | τ(x, t) = s }`, and that `η₂(x, s) = η₁(x, σ(x, s)).Cur` is a
  trajectory of `CA(Tr₂)` (`corollary_8_11_variable_period_simulation`,
  `corollary_8_11_random`) on both finite rings `ℤ/mℤ` and the infinite line `ℤ`.
- **Machine-verified errata in Section 8 (`0003117v2`):**
  1. `erratum_8_1_even_U_not_commutative`: Theorem 8.1 requires only `U > 2`, but for every
     even `U ≥ 4`, `marchTr U Tr₂` is **not** commutative: when `Age(x) = 0` and
     `Age(x + 1) = U / 2`, both `(±U/2) amod U = U/2 > 0`, so both neighbors are free yet
     updating either one blocks the other. Restricting to odd `U ≥ 3` (e.g. `U = 3`) fixes this.
  2. Time marking in Corollary 8.11: raw `marchTr` returns `s₀` unchanged when blocked,
     violating `Prim-var`'s time-marking assumption eq. (7.24); toggling a 1-bit `tick` field
     (`marchTickTr_timeMarking`) restores eq. (7.24) unconditionally.
-/

namespace Gacs.Sec08

open Gacs

/-! ### 1. Totally Asynchronous Cellular Automata and Commutativity (Defs 8.1–8.8) -/

/-- **Definition 8.1 (Totally asynchronous cellular automaton `ACA(Tr)`):**
At each discrete step `t → t + 1`, every site `x` either keeps its state `η(x, t)` or
updates according to `Tr(η(x - 1, t), η(x, t), η(x + 1, t))`. -/
def IsACATrajectory {m : ℕ} {S : Type*} (Tr : DetTr S) (η : DiscreteHistory m S) : Prop :=
  ∀ (x : Site m) (t : ℕ), η x (t + 1) = η x t ∨ η x (t + 1) = Tr.intended η x t

/-- **Definition 8.2:** A site `x` is *free* in configuration `ξ` if `Tr` changes it. -/
def IsFree {m : ℕ} {S : Type*} (Tr : DetTr S) (ξ : Config m S) (x : Site m) : Prop :=
  Tr (ξ (x - 1), ξ x, ξ (x + 1)) ≠ ξ x

/-- Set `L(ξ)` of free sites in configuration `ξ` (Definition 8.2). -/
def freeSites {m : ℕ} {S : Type*} (Tr : DetTr S) (ξ : Config m S) : Set (Site m) :=
  { x | IsFree Tr ξ x }

open Classical in
/-- Partial update `Tr(ξ, E)` updating sites in `E` and keeping all other sites fixed
(Definition 8.2). -/
noncomputable def applyOn {m : ℕ} {S : Type*} (Tr : DetTr S)
    (ξ : Config m S) (E : Set (Site m)) : Config m S :=
  fun x => if x ∈ E then Tr (ξ (x - 1), ξ x, ξ (x + 1)) else ξ x

/-- **Notation 8.7:** Sequential partial update `Tr(ξ, E, F) = Tr(Tr(ξ, E), F)`. -/
noncomputable def applyOn₂ {m : ℕ} {S : Type*} (Tr : DetTr S)
    (ξ : Config m S) (E F : Set (Site m)) : Config m S :=
  applyOn Tr (applyOn Tr ξ E) F

/-- **Definition 8.3 (Update set):** `U(t, η) = { x | η(x, t + 1) ≠ η(x, t) }` (eq. (8.2)). -/
def updateSet {m : ℕ} {S : Type*} (η : DiscreteHistory m S) (t : ℕ) : Set (Site m) :=
  { x | η x (t + 1) ≠ η x t }

theorem updateSet_subset_freeSites {m : ℕ} {S : Type*} {Tr : DetTr S}
    {η : DiscreteHistory m S} (hACA : IsACATrajectory Tr η) (t : ℕ) :
    updateSet η t ⊆ freeSites Tr (fun x => η x t) := by
  intro x hx
  rcases hACA x t with hsame | hupd
  · exact absurd hsame hx
  · change Tr.intended η x t ≠ η x t
    rw [← hupd]
    exact hx

theorem aca_step_eq_applyOn_updateSet {m : ℕ} {S : Type*} {Tr : DetTr S}
    {η : DiscreteHistory m S} (hACA : IsACATrajectory Tr η) (t : ℕ) :
    (fun x => η x (t + 1)) = applyOn Tr (fun x => η x t) (updateSet η t) := by
  funext x
  unfold applyOn updateSet
  split_ifs with hx
  · rcases hACA x t with hsame | hupd
    · exact absurd hsame hx
    · exact hupd
  · exact Classical.byContradiction fun hne => hx hne

/-- Equation (8.1): `η` is a trajectory of `ACA(Tr)` iff every step is `applyOn Tr _ U`
for some set `U`. -/
theorem isACATrajectory_iff {m : ℕ} {S : Type*} (Tr : DetTr S) (η : DiscreteHistory m S) :
    IsACATrajectory Tr η ↔
      ∀ t : ℕ, ∃ U : Set (Site m), (fun x => η x (t + 1)) = applyOn Tr (fun x => η x t) U := by
  constructor
  · intro h t
    exact ⟨updateSet η t, aca_step_eq_applyOn_updateSet h t⟩
  · intro h x t
    rcases h t with ⟨U, hU⟩
    have hx := congrFun hU x
    dsimp [applyOn] at hx
    by_cases hmem : x ∈ U
    · right
      simp only [hmem, ite_true] at hx
      exact hx
    · left
      simp only [hmem, ite_false] at hx
      exact hx

/-- The initial configuration and the sequence of update sets uniquely determine an `ACA`
trajectory (Section 8, p. 76). -/
theorem aca_unique_of_updateSet {m : ℕ} {S : Type*} {Tr : DetTr S}
    {η₁ η₂ : DiscreteHistory m S}
    (h1 : IsACATrajectory Tr η₁) (h2 : IsACATrajectory Tr η₂)
    (h0 : ∀ x, η₁ x 0 = η₂ x 0) (hU : ∀ t, updateSet η₁ t = updateSet η₂ t) :
    η₁ = η₂ := by
  funext x t
  induction t generalizing x with
  | zero => exact h0 x
  | succ t ih =>
    have hstep1 := congrFun (aca_step_eq_applyOn_updateSet h1 t) x
    have hstep2 := congrFun (aca_step_eq_applyOn_updateSet h2 t) x
    have hcfg : (fun z => η₁ z t) = (fun z => η₂ z t) := funext ih
    rw [hstep1, hstep2, hcfg, hU t]

open Classical in
/-- **Notation 8.4 (Indicator function):** `χ(x, A) = 1` if `x ∈ A` else `0`. -/
noncomputable def chi {α : Type*} (x : α) (A : Set α) : ℕ :=
  if x ∈ A then 1 else 0

/-- **Definition 8.5 (Effective age `τ(x, t, η)`):** Number of effective updates undergone
by site `x` up to time `t` (eq. (8.3)). -/
noncomputable def effAge {m : ℕ} {S : Type*} (η : DiscreteHistory m S) (x : Site m) : ℕ → ℕ
  | 0     => 0
  | t + 1 => effAge η x t + chi x (updateSet η t)

theorem effAge_zero {m : ℕ} {S : Type*} (η : DiscreteHistory m S) (x : Site m) :
    effAge η x 0 = 0 := rfl

theorem effAge_succ {m : ℕ} {S : Type*} (η : DiscreteHistory m S) (x : Site m) (t : ℕ) :
    effAge η x (t + 1) = effAge η x t + chi x (updateSet η t) := rfl

theorem effAge_mono {m : ℕ} {S : Type*} (η : DiscreteHistory m S) (x : Site m) :
    Monotone (effAge η x) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [effAge_succ]
  exact Nat.le_add_right _ _

theorem effAge_le_time {m : ℕ} {S : Type*} (η : DiscreteHistory m S) (x : Site m) (t : ℕ) :
    effAge η x t ≤ t := by
  induction t with
  | zero => simp [effAge]
  | succ t ih =>
    rw [effAge_succ]
    have hchi : chi x (updateSet η t) ≤ 1 := by unfold chi; split_ifs <;> omega
    omega

/-- **Definition 8.6 (Invariant histories):** Every `ACA(Tr)` trajectory starting from `ξ`
traverses the exact same state sequence `ζ(x, u)` indexed by effective age `τ(x, t, η)`
(eq. (8.4)). -/
def HasInvariantHistories {m : ℕ} {S : Type*} (Tr : DetTr S) (ξ : Config m S) : Prop :=
  ∃ ζ : Site m → ℕ → S,
    ∀ η : DiscreteHistory m S,
      IsACATrajectory Tr η → (∀ x, η x 0 = ξ x) →
      ∀ (x : Site m) (t : ℕ), η x t = ζ x (effAge η x t)

/-- **Definition 8.8 (Commutative transition):** For every site space `Site m`, every
configuration `ξ`, and all distinct free sites `x, y ∈ L(ξ)`,
`Tr(ξ, {x}, {y}) = Tr(ξ, {y}, {x})`. -/
def IsCommutative {S : Type*} (Tr : DetTr S) : Prop :=
  ∀ (m : ℕ) (ξ : Config m S) (x y : Site m),
    x ∈ freeSites Tr ξ → y ∈ freeSites Tr ξ → x ≠ y →
    applyOn₂ Tr ξ {x} {y} = applyOn₂ Tr ξ {y} {x}

/-- Non-adjacent distinct sites automatically commute for any radius-1 transition function. -/
theorem applyOn₂_comm_of_nonadjacent {m : ℕ} {S : Type*} (Tr : DetTr S) (ξ : Config m S)
    {x y : Site m} (hne : x ≠ y) (hL : y ≠ x - 1) (hR : y ≠ x + 1) :
    applyOn₂ Tr ξ {x} {y} = applyOn₂ Tr ξ {y} {x} := by
  have hxL : x ≠ y - 1 := fun h => hR (by rw [h]; ring)
  have hxR : x ≠ y + 1 := fun h => hL (by rw [h]; ring)
  funext z
  simp only [applyOn₂, applyOn, Set.mem_singleton_iff]
  by_cases hzx : z = x
  · subst hzx
    simp [hne, hL.symm, hR.symm]
  · by_cases hzy : z = y
    · subst hzy
      simp [hne.symm, hxL.symm, hxR.symm]
    · simp [hzx, hzy]

/-! ### 2. Smallest Absolute-Value Remainder `amod` and Marching Soldiers (Not 8.9, Def 8.10) -/

/-- **Notation 8.9 (eq. (8.5)):** Smallest absolute-value remainder `a amod U` satisfying
`-U / 2 < (a amod U) ≤ U / 2`. -/
def amod (U : ℕ) (a : ZMod U) : ℤ :=
  if 2 * a.val ≤ U then (a.val : ℤ) else (a.val : ℤ) - (U : ℤ)

theorem amod_bounds {U : ℕ} [NeZero U] (a : ZMod U) :
    -(U : ℝ) / 2 < (amod U a : ℝ) ∧ (amod U a : ℝ) ≤ (U : ℝ) / 2 := by
  unfold amod
  have hlt : a.val < U := ZMod.val_lt a
  have hpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (NeZero.pos U)
  split_ifs with h
  · have h' : (2 : ℝ) * (a.val : ℝ) ≤ (U : ℝ) := by exact_mod_cast h
    have hv0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    push_cast
    exact ⟨by linarith, by linarith⟩
  · push Not at h
    have h' : (U : ℝ) < (2 : ℝ) * (a.val : ℝ) := by exact_mod_cast h
    have hlt' : (a.val : ℝ) < (U : ℝ) := by exact_mod_cast hlt
    push_cast
    exact ⟨by linarith, by linarith⟩

@[simp]
theorem amod_zero (U : ℕ) : amod U 0 = 0 := by
  simp [amod]

theorem amod_one {U : ℕ} (hU : 3 ≤ U) : amod U 1 = 1 := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  unfold amod
  rw [ZMod.val_one]
  split_ifs with h <;> omega

theorem amod_neg_one {U : ℕ} (hU : 3 ≤ U) : amod U (-1) = -1 := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  unfold amod
  have hval : (-1 : ZMod U).val = U - 1 := by
    rw [ZMod.neg_val]
    have h1 : (1 : ZMod U) ≠ 0 := one_ne_zero
    simp [h1, ZMod.val_one]
  rw [hval]
  split_ifs with h <;> omega

/-- For **odd** `U`, `amod U d ≥ 0` and `amod U (-d) ≥ 0` forces `d = 0`. -/
theorem eq_zero_of_amod_nonneg_both {U : ℕ} (hU : 3 ≤ U) (hOdd : Odd U)
    {d : ZMod U} (h1 : 0 ≤ amod U d) (h2 : 0 ≤ amod U (-d)) : d = 0 := by
  have : NeZero U := ⟨by omega⟩
  by_contra hne
  have hv_lt : d.val < U := ZMod.val_lt d
  have hle1 : 2 * d.val ≤ U := by
    unfold amod at h1
    split_ifs at h1 with h
    · exact h
    · omega
  have hval_neg : (-d).val = U - d.val := by
    rw [ZMod.neg_val]
    simp [hne]
  have hle2 : 2 * (U - d.val) ≤ U := by
    unfold amod at h2
    rw [hval_neg] at h2
    split_ifs at h2 with h
    · exact h
    · have : 0 < d.val := Nat.pos_of_ne_zero fun hz => hne (by
        rw [← ZMod.natCast_zmod_val d, hz]; simp)
      omega
  have heq : 2 * d.val = U := by omega
  rcases hOdd with ⟨k, hk⟩
  omega

/-- For **even** `U = 2k`, the half-period element `k : ZMod U` satisfies both
`amod U k = k ≥ 0` and `amod U (-k) = k ≥ 0`, despite `k ≠ 0`! -/
theorem amod_even_half {k : ℕ} (hk : 2 ≤ k) :
    amod (2 * k) (k : ZMod (2 * k)) = (k : ℤ) ∧
    amod (2 * k) (-(k : ZMod (2 * k))) = (k : ℤ) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hval : ((k : ZMod (2 * k))).val = k := ZMod.val_natCast_of_lt (by omega)
  have hneg : -(k : ZMod (2 * k)) = (k : ZMod (2 * k)) := by
    apply ZMod.val_injective (2 * k)
    have hne : (k : ZMod (2 * k)) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [hval, ZMod.val_zero] at hv
      omega
    rw [ZMod.neg_val]
    simp only [hne, ite_false, hval]
    omega
  rw [hneg]
  have hamod : amod (2 * k) (k : ZMod (2 * k)) = (k : ℤ) := by
    unfold amod
    rw [hval]
    split_ifs with h <;> omega
  exact ⟨hamod, hamod⟩

/-- Local state of the **Marching Soldiers** scheme (Theorem 8.1 / Definition 8.10):
`Cur` stores the simulated state in `S₂`, `Prev` stores its previous value, and `Age`
tracks simulated time modulo `U`. -/
structure MarchState (S₂ : Type*) (U : ℕ) where
  cur  : S₂
  prev : S₂
  age  : ZMod U
  deriving DecidableEq

instance {S₂ : Type*} [Fintype S₂] {U : ℕ} [NeZero U] : Fintype (MarchState S₂ U) :=
  Fintype.ofEquiv (S₂ × S₂ × ZMod U)
    { toFun := fun ⟨c, p, a⟩ => ⟨c, p, a⟩
      invFun := fun s => (s.cur, s.prev, s.age)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Readiness predicate of Marching Soldiers: neither neighbor lags behind modulo `U`
(Theorem 8.1 & Algorithm 9.1). -/
def marchReady {S₂ : Type*} {U : ℕ} (sL s0 sR : MarchState S₂ U) : Bool :=
  decide (0 ≤ amod U (sL.age - s0.age) ∧ 0 ≤ amod U (sR.age - s0.age))

/-- **Definition 8.10 (Marching Soldiers transition function `Tr₁`):**
If either neighbor lags behind (`(s_j.age - s_0.age) amod U < 0`), leaves `s_0` unchanged;
otherwise reads `s_j.cur` if `s_j.age = s_0.age` and `s_j.prev` otherwise, applies `Tr₂`,
saves `s_0.cur` into `prev`, and increments `age` modulo `U`. -/
def marchTr (U : ℕ) {S₂ : Type*} (Tr₂ : DetTr S₂) : DetTr (MarchState S₂ U) :=
  fun ⟨sL, s0, sR⟩ =>
    if marchReady sL s0 sR then
      let rL := if sL.age = s0.age then sL.cur else sL.prev
      let rR := if sR.age = s0.age then sR.cur else sR.prev
      ⟨Tr₂ (rL, s0.cur, rR), s0.cur, s0.age + 1⟩
    else
      s0

/-- Initial configuration encoding `ξ₁(x) = (ξ₂(x), s₀, 0)` for Theorem 8.1. -/
def marchInit {m : ℕ} {S₂ : Type*} (U : ℕ) (s₀ : S₂) (ξ₂ : Config m S₂) :
    Config m (MarchState S₂ U) :=
  fun x => ⟨ξ₂ x, s₀, 0⟩

/-! ### 3. Machine-Verified Erratum in Theorem 8.1 (Even `U ≥ 4`) -/

/-- **Erratum (Section 8, Theorem 8.1, pp. 77–78):**
Theorem 8.1 states "Let `U > 2` be a positive integer", claiming that two adjacent free sites
must have equal `Age` modulo `U`. For EVERY **even** `U = 2k ≥ 4`, this is false:
when `x ≤ 0` has `Age = 0` and `x ≥ 1` has `Age = k`, both `0` and `1` are free because
`(±k) amod (2k) = k > 0`, yet updating `0` blocks `1` while updating `1` blocks `0`, so
`marchTr (2k) Tr₂` is **not** commutative! -/
theorem erratum_8_1_even_U_not_commutative {k : ℕ} (hk : 2 ≤ k)
    {S₂ : Type*} [Nonempty S₂] (Tr₂ : DetTr S₂) :
    ¬ IsCommutative (marchTr (2 * k) Tr₂) := by
  intro hComm
  have : NeZero (2 * k) := ⟨by omega⟩
  have : Fact (1 < 2 * k) := ⟨by omega⟩
  obtain ⟨s₀⟩ := ‹Nonempty S₂›
  let U := 2 * k
  let ξ : Config 0 (MarchState S₂ U) := fun (x : ℤ) =>
    if x ≤ 0 then ⟨s₀, s₀, 0⟩ else ⟨s₀, s₀, (k : ZMod U)⟩
  have ⟨hamod_pos, hamod_neg⟩ := amod_even_half hk
  have h1ne0 : (1 : ZMod U) ≠ 0 := one_ne_zero
  have hξm1 : ξ (-1) = ⟨s₀, s₀, 0⟩ := by simp [ξ]
  have hξ0 : ξ 0 = ⟨s₀, s₀, 0⟩ := by simp [ξ]
  have hξ1 : ξ 1 = ⟨s₀, s₀, (k : ZMod U)⟩ := by simp [ξ]
  have hξ2 : ξ 2 = ⟨s₀, s₀, (k : ZMod U)⟩ := by simp [ξ]
  have hready0 : marchReady (ξ (-1)) (ξ 0) (ξ 1) = true := by
    rw [hξm1, hξ0, hξ1]
    simp only [marchReady, sub_self, sub_zero, amod_zero, decide_eq_true_eq]
    exact ⟨le_rfl, by rw [hamod_pos]; omega⟩
  have hready1 : marchReady (ξ 0) (ξ 1) (ξ 2) = true := by
    rw [hξ0, hξ1, hξ2]
    simp only [marchReady, zero_sub, sub_self, amod_zero, decide_eq_true_eq]
    exact ⟨by rw [hamod_neg]; omega, le_rfl⟩
  have hfree0 : (0 : Site 0) ∈ freeSites (marchTr U Tr₂) ξ := by
    show marchTr U Tr₂ (ξ (-1), ξ 0, ξ 1) ≠ ξ 0
    intro heq
    have hage := congrArg MarchState.age heq
    simp only [marchTr, hready0, ite_true] at hage
    simp only [hξ0, zero_add] at hage
    exact h1ne0 hage
  have hfree1 : (1 : Site 0) ∈ freeSites (marchTr U Tr₂) ξ := by
    show marchTr U Tr₂ (ξ 0, ξ 1, ξ 2) ≠ ξ 1
    intro heq
    have hage := congrArg MarchState.age heq
    simp only [marchTr, hready1, ite_true] at hage
    simp only [hξ1] at hage
    exact h1ne0 (by linear_combination hage)
  have hEq := congrFun (hComm 0 ξ 0 1 hfree0 hfree1 (by decide)) 0
  have hLHS_age : (applyOn₂ (marchTr U Tr₂) ξ {0} {1} 0).age = 1 := by
    have hstep : applyOn₂ (marchTr U Tr₂) ξ {0} {1} 0 = marchTr U Tr₂ (ξ (-1), ξ 0, ξ 1) := by
      simp [applyOn₂, applyOn]
    rw [hstep]
    simp only [marchTr, hready0, ite_true]
    simp [hξ0]
  have hRHS_age : (applyOn₂ (marchTr U Tr₂) ξ {1} {0} 0).age = 0 := by
    have hblock : amod U ((k : ZMod U) + 1) < 0 := by
      have hcast : (k : ZMod U) + 1 = ((k + 1 : ℕ) : ZMod U) := by push_cast; rfl
      rw [hcast]
      unfold amod
      have hval : (((k + 1 : ℕ) : ZMod U)).val = k + 1 := ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      split_ifs with h <;> omega
    have hupd1_age : (applyOn (marchTr U Tr₂) ξ {1} 1).age = (k : ZMod U) + 1 := by
      have hstep1 : applyOn (marchTr U Tr₂) ξ {1} 1 = marchTr U Tr₂ (ξ 0, ξ 1, ξ 2) := by
        simp [applyOn]; rfl
      rw [hstep1]
      simp only [marchTr, hready1, ite_true]
      simp [hξ1]
    have hnotready0 : marchReady (ξ (-1)) (ξ 0) (applyOn (marchTr U Tr₂) ξ {1} 1) = false := by
      rw [marchReady, decide_eq_false_iff_not, hξm1, hξ0, hupd1_age]
      simp only [sub_self, sub_zero, amod_zero, le_refl, true_and]
      omega
    have hstep0 : applyOn₂ (marchTr U Tr₂) ξ {1} {0} 0 =
        marchTr U Tr₂ (ξ (-1), ξ 0, applyOn (marchTr U Tr₂) ξ {1} 1) := by
      have hm1 : applyOn (marchTr U Tr₂) ξ {1} (0 - 1) = ξ (-1) := by simp [applyOn]
      have h0' : applyOn (marchTr U Tr₂) ξ {1} 0 = ξ 0 := by simp [applyOn]
      have h1' : applyOn (marchTr U Tr₂) ξ {1} (0 + 1) = applyOn (marchTr U Tr₂) ξ {1} 1 := by
        simp
      have houter : applyOn (marchTr U Tr₂) (applyOn (marchTr U Tr₂) ξ {1}) {0} 0 =
          marchTr U Tr₂
            (applyOn (marchTr U Tr₂) ξ {1} (0 - 1),
             applyOn (marchTr U Tr₂) ξ {1} 0,
             applyOn (marchTr U Tr₂) ξ {1} (0 + 1)) := by
        unfold applyOn
        simp only [Set.mem_singleton_iff, ite_true]
      change applyOn (marchTr U Tr₂) (applyOn (marchTr U Tr₂) ξ {1}) {0} 0 = _
      rw [houter, hm1, h0', h1']
    rw [hstep0]
    simp only [marchTr, hnotready0, Bool.false_eq_true, ite_false]
    simp [hξ0]
  have hage_eq := congrArg MarchState.age hEq
  rw [hLHS_age, hRHS_age] at hage_eq
  exact h1ne0 hage_eq

/-! ### 4. Proof of Theorem 8.1 (Commutative Simulation & Invariant Histories) -/

/-- Helper: if `x` is free in `ξ` under `marchTr U Tr₂`, then `marchReady` holds at `x`. -/
theorem marchReady_of_isFree {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂}
    {ξ : Config m (MarchState S₂ U)} {x : Site m}
    (hx : x ∈ freeSites (marchTr U Tr₂) ξ) :
    marchReady (ξ (x - 1)) (ξ x) (ξ (x + 1)) = true := by
  by_contra hfalse
  have hf : marchReady (ξ (x - 1)) (ξ x) (ξ (x + 1)) = false := by
    cases h : marchReady (ξ (x - 1)) (ξ x) (ξ (x + 1))
    · rfl
    · exact absurd h hfalse
  apply hx
  simp [marchTr, hf]

/-- Adjacent-site commutativity helper (`y = x - 1`), covering both standard lattices and
the `m = 2` ring where `x - 1 = x + 1`. -/
theorem marchTr_comm_left_adj {m U : ℕ} (hU : 3 ≤ U) (hOdd : Odd U)
    {S₂ : Type*} (Tr₂ : DetTr S₂) (ξ : Config m (MarchState S₂ U))
    {x y : Site m} (hx : x ∈ freeSites (marchTr U Tr₂) ξ)
    (hy : y ∈ freeSites (marchTr U Tr₂) ξ) (hne : x ≠ y) (hL : y = x - 1) :
    applyOn₂ (marchTr U Tr₂) ξ {x} {y} = applyOn₂ (marchTr U Tr₂) ξ {y} {x} := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  have hrx := marchReady_of_isFree hx
  have hry := marchReady_of_isFree hy
  have hrx' := of_decide_eq_true hrx
  have hry' := of_decide_eq_true hry
  have hx_eq_yp1 : x = y + 1 := by rw [hL]; ring
  have hage_eq : (ξ y).age = (ξ x).age := by
    have h1 : 0 ≤ amod U ((ξ y).age - (ξ x).age) := by rw [hL]; exact hrx'.1
    have h2 : 0 ≤ amod U (-((ξ y).age - (ξ x).age)) := by
      rw [neg_sub, hx_eq_yp1]; exact hry'.2
    exact sub_eq_zero.mp (eq_zero_of_amod_nonneg_both hU hOdd h1 h2)
  have h1_pos : (0 : ℤ) ≤ amod U 1 := by rw [amod_one hU]; omega
  have hage_ne : (ξ x).age + 1 ≠ (ξ x).age := fun h => one_ne_zero (by linear_combination h)
  funext z
  by_cases hzx : z = x
  · subst z
    have hL_eval : applyOn₂ (marchTr U Tr₂) ξ {x} {y} x =
        marchTr U Tr₂ (ξ (x - 1), ξ x, ξ (x + 1)) := by
      simp [applyOn₂, applyOn, hne]
    have hR_eval : applyOn₂ (marchTr U Tr₂) ξ {y} {x} x =
        marchTr U Tr₂ (applyOn (marchTr U Tr₂) ξ {y} (x - 1), ξ x,
          applyOn (marchTr U Tr₂) ξ {y} (x + 1)) := by
      have hx_untouched : applyOn (marchTr U Tr₂) ξ {y} x = ξ x := by simp [applyOn, hne]
      change applyOn (marchTr U Tr₂) (applyOn (marchTr U Tr₂) ξ {y}) {x} x = _
      have houter : applyOn (marchTr U Tr₂) (applyOn (marchTr U Tr₂) ξ {y}) {x} x =
          marchTr U Tr₂
            (applyOn (marchTr U Tr₂) ξ {y} (x - 1),
             applyOn (marchTr U Tr₂) ξ {y} x,
             applyOn (marchTr U Tr₂) ξ {y} (x + 1)) := by
        unfold applyOn; simp only [Set.mem_singleton_iff, ite_true]
      rw [houter, hx_untouched]
    rw [hL_eval, hR_eval]
    have hLHS : marchTr U Tr₂ (ξ (x - 1), ξ x, ξ (x + 1)) =
        ⟨Tr₂ ((ξ (x - 1)).cur, (ξ x).cur,
              if (ξ (x + 1)).age = (ξ x).age then (ξ (x + 1)).cur else (ξ (x + 1)).prev),
         (ξ x).cur, (ξ x).age + 1⟩ := by
      rw [marchTr, hrx]; simp only [ite_true]; rw [← hL]; simp [hage_eq]
    rw [hLHS]
    have hξy_upd : applyOn (marchTr U Tr₂) ξ {y} y =
        ⟨Tr₂ (if (ξ (y - 1)).age = (ξ y).age then (ξ (y - 1)).cur else (ξ (y - 1)).prev,
              (ξ y).cur, (ξ x).cur),
         (ξ y).cur, (ξ x).age + 1⟩ := by
      rw [applyOn]; simp only [Set.mem_singleton_iff, ite_true]
      rw [marchTr, hry]; simp only [ite_true]; rw [← hx_eq_yp1]; simp [hage_eq]
    by_cases hR : y = x + 1
    · have hready_rhs : marchReady (applyOn (marchTr U Tr₂) ξ {y} (x - 1)) (ξ x)
          (applyOn (marchTr U Tr₂) ξ {y} (x + 1)) = true := by
        rw [← hL, ← hR, hξy_upd]
        simp [marchReady, h1_pos]
      rw [marchTr, hready_rhs]; simp only [ite_true]
      rw [← hL, ← hR, hξy_upd]; simp [hage_ne, hage_eq]
    · have hxp1 : applyOn (marchTr U Tr₂) ξ {y} (x + 1) = ξ (x + 1) := by
        simp [applyOn, Ne.symm hR]
      have hready_rhs : marchReady (applyOn (marchTr U Tr₂) ξ {y} (x - 1)) (ξ x)
          (applyOn (marchTr U Tr₂) ξ {y} (x + 1)) = true := by
        rw [← hL, hξy_upd, hxp1]
        simp [marchReady, h1_pos, hrx'.2]
      rw [marchTr, hready_rhs]; simp only [ite_true]
      rw [← hL, hξy_upd, hxp1]; simp [hage_ne]
  · by_cases hzy : z = y
    · subst z
      have hR_eval : applyOn₂ (marchTr U Tr₂) ξ {y} {x} y =
          marchTr U Tr₂ (ξ (y - 1), ξ y, ξ (y + 1)) := by
        simp [applyOn₂, applyOn, hne.symm]
      have hL_eval : applyOn₂ (marchTr U Tr₂) ξ {x} {y} y =
          marchTr U Tr₂ (applyOn (marchTr U Tr₂) ξ {x} (y - 1), ξ y,
            applyOn (marchTr U Tr₂) ξ {x} (y + 1)) := by
        have hy_untouched : applyOn (marchTr U Tr₂) ξ {x} y = ξ y := by simp [applyOn, hne.symm]
        change applyOn (marchTr U Tr₂) (applyOn (marchTr U Tr₂) ξ {x}) {y} y = _
        have houter : applyOn (marchTr U Tr₂) (applyOn (marchTr U Tr₂) ξ {x}) {y} y =
            marchTr U Tr₂
              (applyOn (marchTr U Tr₂) ξ {x} (y - 1),
               applyOn (marchTr U Tr₂) ξ {x} y,
               applyOn (marchTr U Tr₂) ξ {x} (y + 1)) := by
          unfold applyOn; simp only [Set.mem_singleton_iff, ite_true]
        rw [houter, hy_untouched]
      rw [hL_eval, hR_eval]
      have hRHS : marchTr U Tr₂ (ξ (y - 1), ξ y, ξ (y + 1)) =
          ⟨Tr₂ (if (ξ (y - 1)).age = (ξ y).age then (ξ (y - 1)).cur else (ξ (y - 1)).prev,
                (ξ y).cur, (ξ (y + 1)).cur),
           (ξ y).cur, (ξ y).age + 1⟩ := by
        rw [marchTr, hry]; simp only [ite_true]; rw [← hx_eq_yp1]; simp [hage_eq]
      rw [hRHS]
      have hξx_upd : applyOn (marchTr U Tr₂) ξ {x} x =
          ⟨Tr₂ ((ξ y).cur, (ξ x).cur,
                if (ξ (x + 1)).age = (ξ x).age then (ξ (x + 1)).cur else (ξ (x + 1)).prev),
           (ξ x).cur, (ξ y).age + 1⟩ := by
        rw [applyOn]; simp only [Set.mem_singleton_iff, ite_true]
        rw [marchTr, hrx]; simp only [ite_true]; rw [← hL]; simp [hage_eq]
      by_cases hR : x = y - 1
      · have hready_lhs : marchReady (applyOn (marchTr U Tr₂) ξ {x} (y - 1)) (ξ y)
            (applyOn (marchTr U Tr₂) ξ {x} (y + 1)) = true := by
          rw [← hR, ← hx_eq_yp1, hξx_upd]
          simp [marchReady, h1_pos]
        rw [marchTr, hready_lhs]; simp only [ite_true]
        rw [← hR, ← hx_eq_yp1, hξx_upd]; simp [hage_eq, hage_ne]
      · have hym1 : applyOn (marchTr U Tr₂) ξ {x} (y - 1) = ξ (y - 1) := by
          simp [applyOn, Ne.symm hR]
        have hready_lhs : marchReady (applyOn (marchTr U Tr₂) ξ {x} (y - 1)) (ξ y)
            (applyOn (marchTr U Tr₂) ξ {x} (y + 1)) = true := by
          rw [hym1, ← hx_eq_yp1, hξx_upd]
          simp [marchReady, h1_pos, hry'.1]
        rw [marchTr, hready_lhs]; simp only [ite_true]
        rw [hym1, ← hx_eq_yp1, hξx_upd]; simp [hage_eq, hage_ne]
    · simp [applyOn₂, applyOn, hzx, hzy]

/-- **Theorem 8.1 (Commutativity of Marching Soldiers):**
For every **odd** `U ≥ 3` and every deterministic transition function `Tr₂ : DetTr S₂`,
the Marching Soldiers transition function `marchTr U Tr₂` is commutative on `Site m` for
every `m : ℕ` (both `ℤ` and every periodic ring `ℤ/mℤ`). -/
theorem marchTr_isCommutative {U : ℕ} (hU : 3 ≤ U) (hOdd : Odd U)
    {S₂ : Type*} (Tr₂ : DetTr S₂) :
    IsCommutative (marchTr U Tr₂) := by
  intro m ξ x y hx hy hne
  by_cases hL : y = x - 1
  · exact marchTr_comm_left_adj hU hOdd Tr₂ ξ hx hy hne hL
  · by_cases hR : y = x + 1
    · exact (marchTr_comm_left_adj hU hOdd Tr₂ ξ hy hx hne.symm (by rw [hR]; ring)).symm
    · exact applyOn₂_comm_of_nonadjacent (marchTr U Tr₂) ξ hne hL hR

/-- Synchronous evolution of Marching Soldiers `CA(marchTr U Tr₂)` starting from
`marchInit U s₀ ξ₂` simulates `CA(Tr₂)` identically in `.cur` and advances `.age` by `1`
at every site and every step. -/
theorem marchTr_sync_evolve {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂) :
    let η₁ := (marchTr U Tr₂).evolve (marchInit U s₀ ξ₂)
    (∀ (x : Site m) (t : ℕ), (η₁ x t).cur = Tr₂.evolve ξ₂ x t ∧ (η₁ x t).age = (t : ZMod U)) ∧
    (∀ (x : Site m) (t : ℕ), η₁ x (t + 1) ≠ η₁ x t) := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  intro η₁
  have hmain : ∀ (t : ℕ) (x : Site m),
      (η₁ x t).cur = Tr₂.evolve ξ₂ x t ∧ (η₁ x t).age = (t : ZMod U) := by
    intro t
    induction t with
    | zero =>
      intro x
      simp [η₁, DetTr.evolve_zero, marchInit]
    | succ t ih =>
      intro x
      rw [show η₁ x (t + 1) = marchTr U Tr₂ (η₁ (x - 1) t, η₁ x t, η₁ (x + 1) t) from
        DetTr.evolve_succ (marchTr U Tr₂) (marchInit U s₀ ξ₂) x t]
      have hL := ih (x - 1)
      have h0 := ih x
      have hR := ih (x + 1)
      have hready : marchReady (η₁ (x - 1) t) (η₁ x t) (η₁ (x + 1) t) = true := by
        simp [marchReady, hL.2, h0.2, hR.2]
      simp only [marchTr, hready, ite_true, hL.2, h0.2, hR.2, hL.1, h0.1, hR.1,
        DetTr.evolve_succ, DetTr.intended, Nat.cast_add, Nat.cast_one, and_self]
  refine ⟨fun x t => hmain t x, fun x t heq => ?_⟩
  have hage := congrArg MarchState.age heq
  rw [(hmain (t + 1) x).2, (hmain t x).2, Nat.cast_add, Nat.cast_one] at hage
  exact one_ne_zero (by linear_combination hage : (1 : ZMod U) = 0)

/-- **Theorem 8.1 (Commutative Simulation):**
For any deterministic transition function `Tr₂` over a nonempty state space `S₂ : Type u`,
there exists an auxiliary state space `R : Type u` (`= S₂ × ULift (ZMod 3)`) and a commutative
transition function `Tr₁` on `S₁ = S₂ × R` with distinguished initial element `g₀ ∈ R` such
that for any initial configuration `ξ₂` on `Site m`, the synchronous trajectory `η₁` of
`CA(Tr₁)` starting from `x ↦ (ξ₂ x, g₀)` projects to a trajectory of `CA(Tr₂)` in its first
component and changes every cell's state at every step. -/
theorem theorem_8_1_commutative_simulation {S₂ : Type u} [Nonempty S₂] (Tr₂ : DetTr S₂) :
    ∃ (R : Type u) (Tr₁ : DetTr (S₂ × R)) (g₀ : R),
      IsCommutative Tr₁ ∧
      ∀ (m : ℕ) (ξ₂ : Config m S₂),
        let η₁ := Tr₁.evolve (fun x => (ξ₂ x, g₀))
        Tr₂.IsTrajectory (fun x t => (η₁ x t).1) ∧
        (∀ x, (η₁ x 0).1 = ξ₂ x) ∧
        (∀ x t, η₁ x (t + 1) ≠ η₁ x t) := by
  obtain ⟨s₀⟩ := ‹Nonempty S₂›
  let e : MarchState S₂ 3 ≃ S₂ × (S₂ × ULift.{u} (ZMod 3)) :=
    { toFun := fun s => (s.cur, (s.prev, ULift.up s.age))
      invFun := fun ⟨c, p, a⟩ => ⟨c, p, a.down⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let Tr₁ : DetTr (S₂ × (S₂ × ULift.{u} (ZMod 3))) :=
    fun ⟨a, b, c⟩ => e (marchTr 3 Tr₂ (e.symm a, e.symm b, e.symm c))
  refine ⟨S₂ × ULift.{u} (ZMod 3), Tr₁, (s₀, ULift.up 0), ?_, ?_⟩
  · intro m ξ x y hx hy hne
    have hcomm := marchTr_isCommutative (U := 3) (by omega) ⟨1, by omega⟩ Tr₂
    let ξ' : Config m (MarchState S₂ 3) := fun z => e.symm (ξ z)
    have happly : ∀ (ζ : Config m (S₂ × (S₂ × ULift.{u} (ZMod 3)))) (E : Set (Site m)),
        applyOn Tr₁ ζ E = fun z => e (applyOn (marchTr 3 Tr₂) (fun w => e.symm (ζ w)) E z) := by
      intro ζ E
      funext z
      unfold applyOn
      split_ifs <;> simp [Tr₁]
    have hfree : ∀ z, z ∈ freeSites Tr₁ ξ → z ∈ freeSites (marchTr 3 Tr₂) ξ' := by
      intro z hz heq
      apply hz
      change e (marchTr 3 Tr₂ (ξ' (z - 1), ξ' z, ξ' (z + 1))) = ξ z
      rw [heq]; simp [ξ']
    have hstep := hcomm m ξ' x y (hfree x hx) (hfree y hy) hne
    unfold applyOn₂
    rw [happly, happly, happly, happly]
    simp only [Equiv.symm_apply_apply]
    funext z
    exact congrArg e (congrFun hstep z)
  · intro m ξ₂
    have hsync := marchTr_sync_evolve (U := 3) (by omega) Tr₂ s₀ ξ₂
    have hev : ∀ (t : ℕ) (x : Site m),
        Tr₁.evolve (fun z => (ξ₂ z, (s₀, ULift.up 0))) x t =
          e ((marchTr 3 Tr₂).evolve (marchInit 3 s₀ ξ₂) x t) := by
      intro t
      induction t with
      | zero => intro x; rfl
      | succ t ih =>
        intro x
        rw [DetTr.evolve_succ, DetTr.evolve_succ]
        simp only [DetTr.intended, Tr₁, ih, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro x t
      change (Tr₁.evolve (fun z => (ξ₂ z, (s₀, ULift.up 0))) x (t + 1)).1 =
        Tr₂ ((Tr₁.evolve (fun z => (ξ₂ z, (s₀, ULift.up 0))) (x - 1) t).1,
             (Tr₁.evolve (fun z => (ξ₂ z, (s₀, ULift.up 0))) x t).1,
             (Tr₁.evolve (fun z => (ξ₂ z, (s₀, ULift.up 0))) (x + 1) t).1)
      rw [hev (t + 1) x, hev t (x - 1), hev t x, hev t (x + 1)]
      change ((marchTr 3 Tr₂).evolve (marchInit 3 s₀ ξ₂) x (t + 1)).cur =
        Tr₂ (((marchTr 3 Tr₂).evolve (marchInit 3 s₀ ξ₂) (x - 1) t).cur,
             ((marchTr 3 Tr₂).evolve (marchInit 3 s₀ ξ₂) x t).cur,
             ((marchTr 3 Tr₂).evolve (marchInit 3 s₀ ξ₂) (x + 1) t).cur)
      rw [(hsync.1 x (t + 1)).1, (hsync.1 (x - 1) t).1, (hsync.1 x t).1, (hsync.1 (x + 1) t).1,
        DetTr.evolve_succ, DetTr.intended]
    · intro x; rfl
    · intro x t heq
      rw [hev, hev] at heq
      exact hsync.2 x t (e.injective heq)

/-! #### Invariant Histories & Figure 6 (1-Lipschitz Effective Age) for `ACA(marchTr)` -/

/-- Exact target state sequence `ζ(x, u)` of Marching Soldiers at effective age `u : ℕ`. -/
def marchTarget {m : ℕ} {S₂ : Type*} (Tr₂ : DetTr S₂) (ξ₂ : Config m S₂) (s₀ : S₂)
    (U : ℕ) (x : Site m) : ℕ → MarchState S₂ U
  | 0     => ⟨ξ₂ x, s₀, 0⟩
  | u + 1 => ⟨Tr₂.evolve ξ₂ x (u + 1), Tr₂.evolve ξ₂ x u, ((u + 1 : ℕ) : ZMod U)⟩

@[simp]
theorem marchTarget_cur {m : ℕ} {S₂ : Type*} (Tr₂ : DetTr S₂) (ξ₂ : Config m S₂) (s₀ : S₂)
    (U : ℕ) (x : Site m) (u : ℕ) :
    (marchTarget Tr₂ ξ₂ s₀ U x u).cur = Tr₂.evolve ξ₂ x u := by
  cases u <;> rfl

@[simp]
theorem marchTarget_age {m : ℕ} {S₂ : Type*} (Tr₂ : DetTr S₂) (ξ₂ : Config m S₂) (s₀ : S₂)
    (U : ℕ) (x : Site m) (u : ℕ) :
    (marchTarget Tr₂ ξ₂ s₀ U x u).age = (u : ZMod U) := by
  cases u <;> simp [marchTarget]

/-- Core one-step evaluation lemma for `marchTr` on states matching `marchTarget` with
neighbor effective ages within `1`. -/
theorem marchTr_eval_target {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (ξ₂ : Config m S₂) (s₀ : S₂) (x : Site m)
    {aL a0 aR : ℕ}
    (hL : |(aL : ℤ) - (a0 : ℤ)| ≤ 1) (hR : |(aR : ℤ) - (a0 : ℤ)| ≤ 1) :
    marchTr U Tr₂
      (marchTarget Tr₂ ξ₂ s₀ U (x - 1) aL,
       marchTarget Tr₂ ξ₂ s₀ U x a0,
       marchTarget Tr₂ ξ₂ s₀ U (x + 1) aR) =
    if a0 ≤ aL ∧ a0 ≤ aR then
      marchTarget Tr₂ ξ₂ s₀ U x (a0 + 1)
    else
      marchTarget Tr₂ ξ₂ s₀ U x a0 := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod U) ≠ 0 := one_ne_zero
  have hamod_step : ∀ {a b : ℕ}, |(b : ℤ) - (a : ℤ)| ≤ 1 →
      (0 ≤ amod U ((b : ZMod U) - (a : ZMod U)) ↔ a ≤ b) := by
    intro a b hab
    rw [abs_le] at hab
    have hcases : b = a ∨ b = a + 1 ∨ a = b + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, amod_one hU]; omega
    · rw [Nat.cast_add, Nat.cast_one, sub_add_cancel_left, amod_neg_one hU]; omega
  have hread : ∀ {y : Site m} {a b : ℕ}, a ≤ b → b ≤ a + 1 →
      (if (marchTarget Tr₂ ξ₂ s₀ U y b).age = (marchTarget Tr₂ ξ₂ s₀ U x a).age
       then (marchTarget Tr₂ ξ₂ s₀ U y b).cur
       else (marchTarget Tr₂ ξ₂ s₀ U y b).prev) = Tr₂.evolve ξ₂ y a := by
    intro y a b hab1 hab2
    have hcases : b = a ∨ b = a + 1 := by omega
    rcases hcases with rfl | rfl
    · simp
    · simp only [marchTarget_age, Nat.cast_add, Nat.cast_one]
      have hne : (a : ZMod U) + 1 ≠ (a : ZMod U) := fun h => h1ne0 (by linear_combination h)
      simp [hne, marchTarget]
  have hready_iff : marchReady (marchTarget Tr₂ ξ₂ s₀ U (x - 1) aL)
      (marchTarget Tr₂ ξ₂ s₀ U x a0)
      (marchTarget Tr₂ ξ₂ s₀ U (x + 1) aR) = true ↔ a0 ≤ aL ∧ a0 ≤ aR := by
    simp only [marchReady, marchTarget_age, decide_eq_true_eq, hamod_step hL, hamod_step hR]
  by_cases hok : a0 ≤ aL ∧ a0 ≤ aR
  · have hr : marchReady (marchTarget Tr₂ ξ₂ s₀ U (x - 1) aL)
        (marchTarget Tr₂ ξ₂ s₀ U x a0)
        (marchTarget Tr₂ ξ₂ s₀ U (x + 1) aR) = true := hready_iff.mpr hok
    have hL2 : aL ≤ a0 + 1 := by rw [abs_le] at hL; omega
    have hR2 : aR ≤ a0 + 1 := by rw [abs_le] at hR; omega
    simp only [hok, and_self, ite_true, marchTr, hr]
    rw [hread hok.1 hL2, hread hok.2 hR2, marchTarget_cur, marchTarget_age]
    simp only [marchTarget, DetTr.evolve_succ, DetTr.intended, Nat.cast_add, Nat.cast_one]
  · have hr : marchReady (marchTarget Tr₂ ξ₂ s₀ U (x - 1) aL)
        (marchTarget Tr₂ ξ₂ s₀ U x a0)
        (marchTarget Tr₂ ξ₂ s₀ U (x + 1) aR) = false := by
      cases h : marchReady (marchTarget Tr₂ ξ₂ s₀ U (x - 1) aL)
          (marchTarget Tr₂ ξ₂ s₀ U x a0)
          (marchTarget Tr₂ ξ₂ s₀ U (x + 1) aR)
      · rfl
      · exact absurd (hready_iff.mp h) hok
    simp only [hok, ite_false, marchTr, hr, Bool.false_eq_true]

/-- **Invariant of Marching Soldiers in `ACA` (Figure 6 & Invariant Histories):**
For any `U ≥ 3` and any trajectory `η` of `ACA(marchTr U Tr₂)` starting from
`marchInit U s₀ ξ₂`, at every time `t : ℕ`:
1. Every site `x` has `η(x, t) = marchTarget Tr₂ ξ₂ s₀ U x (effAge η x t)`, and
2. Adjacent sites have effective ages differing by at most `1` (`|τ(x+1, t) - τ(x, t)| ≤ 1`). -/
theorem marchTr_aca_invariant {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂)
    {η : DiscreteHistory m (MarchState S₂ U)}
    (hACA : IsACATrajectory (marchTr U Tr₂) η)
    (h0 : ∀ x, η x 0 = marchInit U s₀ ξ₂ x) :
    ∀ t : ℕ,
      (∀ x : Site m, η x t = marchTarget Tr₂ ξ₂ s₀ U x (effAge η x t)) ∧
      (∀ x : Site m, |(effAge η (x + 1) t : ℤ) - (effAge η x t : ℤ)| ≤ 1) := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod U) ≠ 0 := one_ne_zero
  intro t
  induction t with
  | zero =>
    exact ⟨fun x => by rw [h0 x]; rfl, fun x => by simp [effAge]⟩
  | succ t ih =>
    rcases ih with ⟨hState, hLip⟩
    have hLipL : ∀ x : Site m, |(effAge η (x - 1) t : ℤ) - (effAge η x t : ℤ)| ≤ 1 := by
      intro x
      have h := hLip (x - 1)
      rw [sub_add_cancel] at h
      rwa [abs_sub_comm] at h
    have hSite : ∀ x : Site m,
        η x (t + 1) = marchTarget Tr₂ ξ₂ s₀ U x (effAge η x (t + 1)) ∧
        (effAge η x (t + 1) = effAge η x t ∨
          (effAge η x (t + 1) = effAge η x t + 1 ∧
           effAge η x t ≤ effAge η (x - 1) t ∧
           effAge η x t ≤ effAge η (x + 1) t)) := by
      intro x
      have hint : (marchTr U Tr₂).intended η x t =
          if effAge η x t ≤ effAge η (x - 1) t ∧ effAge η x t ≤ effAge η (x + 1) t
          then marchTarget Tr₂ ξ₂ s₀ U x (effAge η x t + 1)
          else marchTarget Tr₂ ξ₂ s₀ U x (effAge η x t) := by
        unfold DetTr.intended
        rw [hState (x - 1), hState x, hState (x + 1)]
        exact marchTr_eval_target hU Tr₂ ξ₂ s₀ x (hLipL x) (hLip x)
      rcases hACA x t with hsame | hupd
      · have hchi : chi x (updateSet η t) = 0 := by
          unfold chi updateSet; simp [hsame]
        rw [effAge_succ, hchi, add_zero, hsame]
        exact ⟨hState x, Or.inl rfl⟩
      · by_cases hok : effAge η x t ≤ effAge η (x - 1) t ∧ effAge η x t ≤ effAge η (x + 1) t
        · have hupd' : η x (t + 1) = marchTarget Tr₂ ξ₂ s₀ U x (effAge η x t + 1) := by
            rw [hupd, hint]; simp only [hok, and_self, ite_true]
          have hne : η x (t + 1) ≠ η x t := by
            rw [hupd', hState x]
            intro heq
            have hage := congrArg MarchState.age heq
            simp only [marchTarget_age, Nat.cast_add, Nat.cast_one] at hage
            exact h1ne0 (by linear_combination hage)
          have hchi : chi x (updateSet η t) = 1 := by
            unfold chi updateSet
            split_ifs with h
            · rfl
            · exact absurd hne h
          rw [effAge_succ, hchi]
          exact ⟨hupd', Or.inr ⟨rfl, hok.1, hok.2⟩⟩
        · have hupd' : η x (t + 1) = η x t := by
            rw [hupd, hint]; simp only [hok, ite_false, ← hState x]
          have hchi : chi x (updateSet η t) = 0 := by
            unfold chi updateSet; simp [hupd']
          rw [effAge_succ, hchi, add_zero, hupd']
          exact ⟨hState x, Or.inl rfl⟩
    refine ⟨fun x => (hSite x).1, fun x => ?_⟩
    have hx := (hSite x).2
    have hxp := (hSite (x + 1)).2
    have hsub : x + 1 - 1 = x := by ring
    rw [hsub] at hxp
    have hL0 := hLip x
    rw [abs_le] at hL0 ⊢
    rcases hx with hx0 | ⟨hx1, _, hxR⟩ <;> rcases hxp with hxp0 | ⟨hxp1, hxpL, _⟩ <;> omega

/-- **Invariant histories for Marching Soldiers (Definition 8.6 & Section 8, p. 77):** -/
theorem marchTr_hasInvariantHistories {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂) :
    HasInvariantHistories (marchTr U Tr₂) (marchInit U s₀ ξ₂) :=
  ⟨marchTarget Tr₂ ξ₂ s₀ U, fun _ hACA h0 x t => (marchTr_aca_invariant hU Tr₂ s₀ ξ₂ hACA h0 t).1 x⟩

/-! ### 5. Corollary 8.11: Variable-Period Simulation (`Prim-var` Simulates `CA(Tr₂)`) -/

/-- State of the **time-marked** Marching Soldiers scheme for `Prim-var`:
extends `MarchState S₂ U` with a 1-bit `tick : Bool` toggle (so Time Marking eq. (7.24)
holds even when a neighbor lags behind) and the standard `rand : Bool` field of
Definition 7.19 (`Det` = `(cur, prev, age, tick)`). -/
structure MarchTickState (S₂ : Type*) (U : ℕ) where
  march : MarchState S₂ U
  tick  : Bool
  rand  : Bool
  deriving DecidableEq

/-- Deterministic part `Det = All \ Rand` of `MarchTickState` (Definition 7.19). -/
def MarchTickState.detPart {S₂ : Type*} {U : ℕ} (s : MarchTickState S₂ U) :
    MarchState S₂ U × Bool :=
  (s.march, s.tick)

/-- Time-marked Marching Soldiers transition function for `Prim-var` (Corollary 8.11):
applies `marchTr U Tr₂` to `.march` and flips `.tick` on every transition. -/
def marchTickTr (U : ℕ) {S₂ : Type*} (Tr₂ : DetTr S₂) : DetTr (MarchTickState S₂ U) :=
  fun ⟨sL, s0, sR⟩ =>
    ⟨marchTr U Tr₂ (sL.march, s0.march, sR.march), !s0.tick, false⟩

/-- `marchTickTr` unconditionally satisfies **Time Marking** eq. (7.24) of Definition 7.19! -/
theorem marchTickTr_timeMarking (U : ℕ) {S₂ : Type*} (Tr₂ : DetTr S₂)
    (r : MarchTickState S₂ U × MarchTickState S₂ U × MarchTickState S₂ U) :
    (marchTickTr U Tr₂ r).detPart ≠ r.2.1.detPart := by
  intro heq
  have ht := congrArg Prod.snd heq
  simp [marchTickTr, MarchTickState.detPart] at ht

/-- Initial configuration encoding for Corollary 8.11. -/
def marchTickInit {m : ℕ} {S₂ : Type*} (U : ℕ) (s₀ : S₂) (ξ₂ : Config m S₂) :
    Config m (MarchTickState S₂ U) :=
  fun x => ⟨⟨ξ₂ x, s₀, 0⟩, false, false⟩

/-- A zero-error trajectory of `Prim-var(Tr, 1, T_lo, T_hi, 0)` (Definition 7.19, `ε = 0`):
each site `x` has a strictly increasing sequence of switching times `0 = sw x 0 < sw x 1 < ...`
with dwell periods in `[T_lo, T_hi]`, constant state on each dwell period `[sw x k, sw x (k+1))`,
and each transition at `sw x (k+1)` matching `Tr.Det` evaluated at some observation time
`t' ∈ (sw x k, sw x (k+1) - T_lo / 2]`. -/
structure PrimVarTraj {m : ℕ} {S Det : Type*} (detPart : S → Det)
    (Tr : DetTr S) (T_lo T_hi : ℝ) (η : History m S) where
  hT_lo : 0 < T_lo
  hT : T_lo ≤ T_hi
  sw : Site m → ℕ → ℝ
  sw_zero : ∀ x, sw x 0 = 0
  dwell_lb : ∀ x k, T_lo ≤ sw x (k + 1) - sw x k
  dwell_ub : ∀ x k, sw x (k + 1) - sw x k ≤ T_hi
  const_on_dwell : ∀ x k t, sw x k ≤ t → t < sw x (k + 1) → η x t = η x (sw x k)
  obs_trans : ∀ x k, ∃ t' : ℝ,
    sw x k < t' ∧ t' ≤ sw x (k + 1) - T_lo / 2 ∧
    detPart (η x (sw x (k + 1))) = detPart (Tr (η (x - 1) t', η x t', η (x + 1) t'))

namespace PrimVarTraj

variable {m : ℕ} {S Det : Type*} {detPart : S → Det} {Tr : DetTr S} {T_lo T_hi : ℝ}
  {η : History m S}

theorem sw_strictMono (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) :
    StrictMono (P.sw x) := by
  apply strictMono_nat_of_lt_succ
  intro k
  linarith [P.dwell_lb x k, P.hT_lo]

theorem sw_nonneg (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) (k : ℕ) :
    0 ≤ P.sw x k := by
  induction k with
  | zero => rw [P.sw_zero]
  | succ k ih => linarith [P.dwell_lb x k, P.hT_lo]

theorem sw_ge (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) (k : ℕ) :
    (k : ℝ) * T_lo ≤ P.sw x k := by
  induction k with
  | zero => simp [P.sw_zero]
  | succ k ih =>
    push_cast
    linarith [P.dwell_lb x k]

theorem sw_le (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) (k : ℕ) :
    P.sw x k ≤ (k : ℝ) * T_hi := by
  induction k with
  | zero => simp [P.sw_zero]
  | succ k ih =>
    push_cast
    linarith [P.dwell_ub x k]

theorem exists_sw_gt (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) (t : ℝ) :
    ∃ k : ℕ, t < P.sw x k := by
  obtain ⟨k, hk⟩ := exists_nat_gt (t / T_lo)
  refine ⟨k, ?_⟩
  have h1 : t < (k : ℝ) * T_lo := (div_lt_iff₀ P.hT_lo).mp hk
  exact lt_of_lt_of_le h1 (P.sw_ge x k)

open Classical in
/-- Unique dwell-period index `k` such that `sw x k ≤ t < sw x (k + 1)` (for `t ≥ 0`). -/
noncomputable def dwellIdx (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) (t : ℝ) : ℕ :=
  Nat.find (P.exists_sw_gt x t) - 1

theorem dwellIdx_spec (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m)
    {t : ℝ} (ht : 0 ≤ t) :
    P.sw x (P.dwellIdx x t) ≤ t ∧ t < P.sw x (P.dwellIdx x t + 1) := by
  classical
  unfold dwellIdx
  set k := Nat.find (P.exists_sw_gt x t)
  have hk_gt : t < P.sw x k := Nat.find_spec (P.exists_sw_gt x t)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, P.sw_zero] at hk_gt
    linarith
  have hk_sub : k - 1 + 1 = k := by omega
  rw [hk_sub]
  refine ⟨?_, hk_gt⟩
  by_contra hlt
  push Not at hlt
  have hmin := Nat.find_min (P.exists_sw_gt x t) (show k - 1 < k by omega)
  exact hmin hlt

theorem dwellIdx_eq_of_mem (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m)
    {t : ℝ} {k : ℕ} (h1 : P.sw x k ≤ t) (h2 : t < P.sw x (k + 1)) :
    P.dwellIdx x t = k := by
  have ht : 0 ≤ t := le_trans (P.sw_nonneg x k) h1
  have ⟨hs1, hs2⟩ := P.dwellIdx_spec x ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : P.dwellIdx x t + 1 ≤ k := hlt
    have hsw := (P.sw_strictMono x).monotone hle
    linarith
  · have hle : k + 1 ≤ P.dwellIdx x t := hgt
    have hsw := (P.sw_strictMono x).monotone hle
    linarith

theorem dwellIdx_at_sw (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) (k : ℕ) :
    P.dwellIdx x (P.sw x k) = k :=
  P.dwellIdx_eq_of_mem x le_rfl (P.sw_strictMono x (Nat.lt_succ_self k))

theorem dwellIdx_zero (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m) :
    P.dwellIdx x 0 = 0 := by
  rw [← P.sw_zero x]; exact P.dwellIdx_at_sw x 0

theorem dwellIdx_mono (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    P.dwellIdx x t₁ ≤ P.dwellIdx x t₂ := by
  have ⟨h1lo, _⟩ := P.dwellIdx_spec x ht₁
  have ⟨_, h2hi⟩ := P.dwellIdx_spec x (ht₁.trans hle)
  by_contra hgt
  push Not at hgt
  have hle' : P.dwellIdx x t₂ + 1 ≤ P.dwellIdx x t₁ := hgt
  have hsw := (P.sw_strictMono x).monotone hle'
  linarith

theorem eval_eq_sw_dwellIdx (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m)
    {t : ℝ} (ht : 0 ≤ t) :
    η x t = η x (P.sw x (P.dwellIdx x t)) := by
  have ⟨h1, h2⟩ := P.dwellIdx_spec x ht
  exact P.const_on_dwell x (P.dwellIdx x t) t h1 h2

/-- In any interval `(T_0, T_0 + T_lo / 2]` of length `T_lo / 2`, each site can advance its
dwell index by **at most 1**. -/
theorem dwellIdx_le_succ_in_half_Tlo (P : PrimVarTraj detPart Tr T_lo T_hi η) (x : Site m)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ ≤ t) (ht2 : t ≤ t₀ + T_lo / 2) :
    P.dwellIdx x t ≤ P.dwellIdx x t₀ + 1 := by
  have ⟨_, h0hi⟩ := P.dwellIdx_spec x ht₀
  have ⟨h1lo, _⟩ := P.dwellIdx_spec x (ht₀.trans ht1)
  by_contra hgt
  push Not at hgt
  have hle : P.dwellIdx x t₀ + 2 ≤ P.dwellIdx x t := hgt
  have hsw1 := (P.sw_strictMono x).monotone hle
  have hlb := P.dwell_lb x (P.dwellIdx x t₀ + 1)
  linarith [P.hT_lo]

end PrimVarTraj

/-- Continuous-time effective age at dwell step `k` for a `MarchTickState` trajectory:
counts switches where `.march.age` actually advances (Corollary 8.11, p. 79). -/
def effAgeAtStep {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) : ℕ → ℕ
  | 0     => 0
  | k + 1 =>
    effAgeAtStep P x k +
      if (η x (P.sw x (k + 1))).march.age ≠ (η x (P.sw x k)).march.age then 1 else 0

/-- Continuous-time effective age `τ(x, t, η₁)` for `t ≥ 0` (Corollary 8.11, p. 79). -/
noncomputable def effAgeCT {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) (t : ℝ) : ℕ :=
  effAgeAtStep P x (P.dwellIdx x t)

theorem effAgeAtStep_mono {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) : Monotone (effAgeAtStep P x) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [effAgeAtStep]
  exact Nat.le_add_right _ _

theorem effAgeCT_zero {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) : effAgeCT P x 0 = 0 := by
  simp [effAgeCT, P.dwellIdx_zero, effAgeAtStep]

theorem effAgeCT_at_sw {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) (k : ℕ) : effAgeCT P x (P.sw x k) = effAgeAtStep P x k := by
  simp [effAgeCT, P.dwellIdx_at_sw]

theorem effAgeCT_mono {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    effAgeCT P x t₁ ≤ effAgeCT P x t₂ :=
  effAgeAtStep_mono P x (P.dwellIdx_mono x ht₁ hle)

/-- **Core Light-Cone Invariant for Continuous-Time `Prim-var` (Corollary 8.11):**
By induction on `N : ℕ` over `[0, N * (T_lo / 2)]` (using that each observation time satisfies
`t' ≤ σ₂ - T_lo / 2`, so every switch in `(N·T_lo/2, (N+1)·T_lo/2]` depends only on times
`≤ N·T_lo/2` and each site switches at most once per `T_lo / 2` slice):
for ALL `t ≥ 0` and ALL `x : Site m` (finite or infinite `ℤ`),
1. `(η x t).march = marchTarget Tr₂ ξ₂ s₀ U x (effAgeCT P x t)`, and
2. `|(effAgeCT P (x + 1) t : ℤ) - (effAgeCT P x t : ℤ)| ≤ 1`. -/
theorem primVar_march_invariant {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂)
    {T_lo T_hi : ℝ} {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (h0 : ∀ x, η x 0 = marchTickInit U s₀ ξ₂ x) :
    ∀ (t : ℝ), 0 ≤ t →
      (∀ x : Site m, (η x t).march = marchTarget Tr₂ ξ₂ s₀ U x (effAgeCT P x t)) ∧
      (∀ x : Site m, |(effAgeCT P (x + 1) t : ℤ) - (effAgeCT P x t : ℤ)| ≤ 1) := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod U) ≠ 0 := one_ne_zero
  have hSlice : ∀ N : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ (N : ℝ) * (T_lo / 2) →
      (∀ x : Site m, (η x t).march = marchTarget Tr₂ ξ₂ s₀ U x (effAgeCT P x t)) ∧
      (∀ x : Site m, |(effAgeCT P (x + 1) t : ℤ) - (effAgeCT P x t : ℤ)| ≤ 1) := by
    intro N
    induction N with
    | zero =>
      intro t ht0 ht1
      have htz : t = 0 := by linarith
      subst htz
      exact ⟨fun x => by rw [h0 x, effAgeCT_zero]; rfl,
             fun x => by simp [effAgeCT_zero]⟩
    | succ N ih =>
      intro t ht0 ht_hi
      set T_N : ℝ := (N : ℝ) * (T_lo / 2)
      have hTN_nonneg : 0 ≤ T_N := mul_nonneg (Nat.cast_nonneg N) (by linarith [P.hT_lo])
      by_cases hle : t ≤ T_N
      · exact ih t ht0 hle
      · push Not at hle
        have ht_bound : t ≤ T_N + T_lo / 2 := by
          have : ((N + 1 : ℕ) : ℝ) * (T_lo / 2) = T_N + T_lo / 2 := by push_cast; ring
          linarith
        have hSite : ∀ x : Site m,
            (η x t).march = marchTarget Tr₂ ξ₂ s₀ U x (effAgeCT P x t) ∧
            (effAgeCT P x t = effAgeCT P x T_N ∨
              (effAgeCT P x t = effAgeCT P x T_N + 1 ∧
               ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ T_N ∧
                 effAgeCT P x T_N ≤ effAgeCT P (x - 1) t' ∧
                 effAgeCT P x T_N ≤ effAgeCT P (x + 1) t')) := by
          intro x
          set k₀ := P.dwellIdx x T_N
          set k₁ := P.dwellIdx x t
          have hk_ge : k₀ ≤ k₁ := P.dwellIdx_mono x hTN_nonneg hle.le
          have hk_le : k₁ ≤ k₀ + 1 := P.dwellIdx_le_succ_in_half_Tlo x hTN_nonneg hle.le ht_bound
          have hcases : k₁ = k₀ ∨ k₁ = k₀ + 1 := by omega
          rcases hcases with hk_eq | hk_succ
          · have hηeq : η x t = η x T_N := by
              rw [P.eval_eq_sw_dwellIdx x ht0, P.eval_eq_sw_dwellIdx x hTN_nonneg]
              change η x (P.sw x k₁) = η x (P.sw x k₀)
              rw [hk_eq]
            have hτeq : effAgeCT P x t = effAgeCT P x T_N := by
              change effAgeAtStep P x k₁ = effAgeAtStep P x k₀
              rw [hk_eq]
            rw [hηeq, hτeq]
            exact ⟨(ih T_N hTN_nonneg le_rfl).1 x, Or.inl rfl⟩
          · obtain ⟨t', ht'_lo, ht'_hi, hobs⟩ := P.obs_trans x k₀
            have hsw_le_t : P.sw x (k₀ + 1) ≤ t := by
              have h := (P.dwellIdx_spec x ht0).1
              change P.sw x k₁ ≤ t at h
              rwa [hk_succ] at h
            have ht'_nonneg : 0 ≤ t' := le_trans (P.sw_nonneg x k₀) ht'_lo.le
            have ht'_le_TN : t' ≤ T_N := by linarith [P.hT_lo]
            have ht'_lt_sw : t' < P.sw x (k₀ + 1) := by linarith [P.hT_lo]
            have hidx_t' : P.dwellIdx x t' = k₀ := P.dwellIdx_eq_of_mem x ht'_lo.le ht'_lt_sw
            have hτ_t' : effAgeCT P x t' = effAgeCT P x T_N := by
              change effAgeAtStep P x (P.dwellIdx x t') = effAgeAtStep P x k₀
              rw [hidx_t']
            have hIH_t' := ih t' ht'_nonneg ht'_le_TN
            have hLipL_t' : |(effAgeCT P (x - 1) t' : ℤ) - (effAgeCT P x t' : ℤ)| ≤ 1 := by
              have h := hIH_t'.2 (x - 1)
              rw [sub_add_cancel] at h
              rwa [abs_sub_comm] at h
            have hmarch_eq : (η x (P.sw x (k₀ + 1))).march =
                marchTr U Tr₂ ((η (x - 1) t').march, (η x t').march, (η (x + 1) t').march) :=
              congrArg Prod.fst hobs
            rw [hIH_t'.1 (x - 1), hIH_t'.1 x, hIH_t'.1 (x + 1),
                marchTr_eval_target hU Tr₂ ξ₂ s₀ x hLipL_t' (hIH_t'.2 x)] at hmarch_eq
            have hη_t : η x t = η x (P.sw x (k₀ + 1)) := by
              rw [P.eval_eq_sw_dwellIdx x ht0]
              change η x (P.sw x k₁) = η x (P.sw x (k₀ + 1))
              rw [hk_succ]
            have hη_k0 : (η x (P.sw x k₀)).march = marchTarget Tr₂ ξ₂ s₀ U x (effAgeCT P x t') := by
              have h1 := P.const_on_dwell x k₀ t' ht'_lo.le ht'_lt_sw
              rw [← h1]
              exact hIH_t'.1 x
            have hτ_t : effAgeCT P x t = effAgeAtStep P x (k₀ + 1) := by
              change effAgeAtStep P x k₁ = effAgeAtStep P x (k₀ + 1)
              rw [hk_succ]
            by_cases hok : effAgeCT P x t' ≤ effAgeCT P (x - 1) t' ∧
                effAgeCT P x t' ≤ effAgeCT P (x + 1) t'
            · simp only [hok, and_self, ite_true] at hmarch_eq
              have hage_ne : (η x (P.sw x (k₀ + 1))).march.age ≠ (η x (P.sw x k₀)).march.age := by
                rw [hmarch_eq, hη_k0, marchTarget_age, marchTarget_age, Nat.cast_add, Nat.cast_one]
                intro heq; exact h1ne0 (by linear_combination heq)
              have hstep_eq : effAgeAtStep P x (k₀ + 1) = effAgeAtStep P x k₀ + 1 := by
                simp [effAgeAtStep, hage_ne]
              have hτ_succ : effAgeCT P x t = effAgeCT P x T_N + 1 := by
                rw [hτ_t, hstep_eq]; rfl
              refine ⟨?_, Or.inr ⟨hτ_succ, t', ht'_nonneg, ht'_le_TN, ?_, ?_⟩⟩
              · rw [hη_t, hmarch_eq, hτ_succ, hτ_t']
              · rw [← hτ_t']; exact hok.1
              · rw [← hτ_t']; exact hok.2
            · simp only [hok, ite_false] at hmarch_eq
              have hage_same : (η x (P.sw x (k₀ + 1))).march.age = (η x (P.sw x k₀)).march.age := by
                rw [hmarch_eq, hη_k0]
              have hstep_eq : effAgeAtStep P x (k₀ + 1) = effAgeAtStep P x k₀ := by
                simp [effAgeAtStep, hage_same]
              have hτ_same : effAgeCT P x t = effAgeCT P x T_N := by
                rw [hτ_t, hstep_eq]; rfl
              refine ⟨?_, Or.inl hτ_same⟩
              rw [hη_t, hmarch_eq, hτ_same, hτ_t']
        refine ⟨fun x => (hSite x).1, fun x => ?_⟩
        have hx := (hSite x).2
        have hxp := (hSite (x + 1)).2
        have hLipN := (ih T_N hTN_nonneg le_rfl).2 x
        rw [abs_le] at hLipN ⊢
        rcases hx with hx0 | ⟨hx1, t₁, ht₁0, ht₁N, _, hxR⟩ <;>
        rcases hxp with hxp0 | ⟨hxp1, t₂, ht₂0, ht₂N, hxpL, _⟩
        · omega
        · have hmono : effAgeCT P x t₂ ≤ effAgeCT P x T_N := effAgeCT_mono P x ht₂0 ht₂N
          rw [show x + 1 - 1 = x by ring] at hxpL
          omega
        · have hmono : effAgeCT P (x + 1) t₁ ≤ effAgeCT P (x + 1) T_N :=
            effAgeCT_mono P (x + 1) ht₁0 ht₁N
          omega
        · omega
  intro t ht0
  obtain ⟨N, hN⟩ := exists_nat_gt (t / (T_lo / 2))
  have hle : t ≤ (N : ℝ) * (T_lo / 2) :=
    ((div_lt_iff₀ (by linarith [P.hT_lo])).mp hN).le
  exact hSlice N t ht0 hle

/-- **Liveness of Continuous-Time Marching Soldiers (Corollary 8.11):**
Every site `x` reaches effective age at least `s` by time `2 * s * T_hi`. -/
theorem primVar_march_liveness {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂)
    {T_lo T_hi : ℝ} {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (h0 : ∀ x, η x 0 = marchTickInit U s₀ ξ₂ x) :
    ∀ (s : ℕ) (x : Site m), s ≤ effAgeCT P x (2 * (s : ℝ) * T_hi) := by
  have : NeZero U := ⟨by omega⟩
  have : Fact (1 < U) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod U) ≠ 0 := one_ne_zero
  have hInv := primVar_march_invariant hU Tr₂ s₀ ξ₂ P h0
  intro s
  induction s with
  | zero => intro x; exact Nat.zero_le _
  | succ s ih =>
    intro x
    set T_s : ℝ := 2 * (s : ℝ) * T_hi
    have hThi_nonneg : 0 ≤ T_hi := le_trans P.hT_lo.le P.hT
    have hTs_nonneg : 0 ≤ T_s := by positivity
    have hTsucc : 2 * ((s + 1 : ℕ) : ℝ) * T_hi = T_s + 2 * T_hi := by push_cast; ring
    rw [hTsucc]
    set k := P.dwellIdx x T_s
    have hks : s ≤ effAgeAtStep P x k := ih x
    by_cases hge0 : s + 1 ≤ effAgeAtStep P x k
    · exact hge0.trans (effAgeCT_mono P x hTs_nonneg (by linarith))
    · have hk_eq : effAgeAtStep P x k = s := by omega
      have hsw1_le : P.sw x (k + 1) ≤ T_s + T_hi := by
        have h1 := (P.dwellIdx_spec x hTs_nonneg).1
        have h2 := P.dwell_ub x k
        linarith
      by_cases hge1 : s + 1 ≤ effAgeAtStep P x (k + 1)
      · have hle2 : P.sw x (k + 1) ≤ T_s + 2 * T_hi := by linarith
        have hmono := effAgeCT_mono P x (P.sw_nonneg x (k + 1)) hle2
        rw [effAgeCT_at_sw] at hmono
        exact hge1.trans hmono
      · have hk1_eq : effAgeAtStep P x (k + 1) = s := by
          have hmono : effAgeAtStep P x k ≤ effAgeAtStep P x (k + 1) :=
            effAgeAtStep_mono P x (Nat.le_succ k)
          omega
        obtain ⟨t', ht'_lo, ht'_hi, hobs⟩ := P.obs_trans x (k + 1)
        have hTs_lt_sw1 : T_s < P.sw x (k + 1) := (P.dwellIdx_spec x hTs_nonneg).2
        have hTs_lt_t' : T_s < t' := lt_trans hTs_lt_sw1 ht'_lo
        have ht'_nonneg : 0 ≤ t' := le_trans hTs_nonneg hTs_lt_t'.le
        have ht'_lt_sw2 : t' < P.sw x (k + 2) := by linarith [P.hT_lo]
        have hidx_t' : P.dwellIdx x t' = k + 1 := P.dwellIdx_eq_of_mem x ht'_lo.le ht'_lt_sw2
        have hτx_t' : effAgeCT P x t' = s := by
          change effAgeAtStep P x (P.dwellIdx x t') = s
          rw [hidx_t', hk1_eq]
        have hτL_t' : s ≤ effAgeCT P (x - 1) t' :=
          (ih (x - 1)).trans (effAgeCT_mono P (x - 1) hTs_nonneg hTs_lt_t'.le)
        have hτR_t' : s ≤ effAgeCT P (x + 1) t' :=
          (ih (x + 1)).trans (effAgeCT_mono P (x + 1) hTs_nonneg hTs_lt_t'.le)
        have hInv_t' := hInv t' ht'_nonneg
        have hLipL_t' : |(effAgeCT P (x - 1) t' : ℤ) - (effAgeCT P x t' : ℤ)| ≤ 1 := by
          have h := hInv_t'.2 (x - 1)
          rw [sub_add_cancel] at h
          rwa [abs_sub_comm] at h
        have hmarch_eq : (η x (P.sw x (k + 2))).march =
            marchTr U Tr₂ ((η (x - 1) t').march, (η x t').march, (η (x + 1) t').march) :=
          congrArg Prod.fst hobs
        rw [hInv_t'.1 (x - 1), hInv_t'.1 x, hInv_t'.1 (x + 1),
            marchTr_eval_target hU Tr₂ ξ₂ s₀ x hLipL_t' (hInv_t'.2 x)] at hmarch_eq
        have hok : effAgeCT P x t' ≤ effAgeCT P (x - 1) t' ∧
            effAgeCT P x t' ≤ effAgeCT P (x + 1) t' := by omega
        simp only [hok, and_self, ite_true] at hmarch_eq
        have hη_k1 : (η x (P.sw x (k + 1))).march = marchTarget Tr₂ ξ₂ s₀ U x (effAgeCT P x t') := by
          have h1 := P.const_on_dwell x (k + 1) t' ht'_lo.le ht'_lt_sw2
          rw [← h1]
          exact hInv_t'.1 x
        have hage_ne : (η x (P.sw x (k + 2))).march.age ≠ (η x (P.sw x (k + 1))).march.age := by
          rw [hmarch_eq, hη_k1, marchTarget_age, marchTarget_age, Nat.cast_add, Nat.cast_one]
          intro heq; exact h1ne0 (by linear_combination heq)
        have hstep2 : effAgeAtStep P x (k + 2) = s + 1 := by
          change effAgeAtStep P x (k + 1) +
            (if (η x (P.sw x (k + 2))).march.age ≠ (η x (P.sw x (k + 1))).march.age then 1 else 0) =
            s + 1
          simp only [hk1_eq, hage_ne, ne_eq, not_false_eq_true, ite_true]
        have hsw2_le : P.sw x (k + 2) ≤ T_s + 2 * T_hi := by
          linarith [P.dwell_ub x (k + 1)]
        have hmono := effAgeCT_mono P x (P.sw_nonneg x (k + 2)) hsw2_le
        rw [effAgeCT_at_sw, hstep2] at hmono
        exact hmono

/-- Discrete intermediate value property: `effAgeAtStep` hits every `s : ℕ` with a least
step `k`. -/
theorem exists_least_step_effAge {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂)
    {T_lo T_hi : ℝ} {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (h0 : ∀ x, η x 0 = marchTickInit U s₀ ξ₂ x)
    (x : Site m) (s : ℕ) :
    ∃ k : ℕ, effAgeAtStep P x k = s ∧ ∀ j : ℕ, effAgeAtStep P x j = s → k ≤ j := by
  have hlive : ∃ k : ℕ, s ≤ effAgeAtStep P x k :=
    ⟨P.dwellIdx x (2 * (s : ℝ) * T_hi), primVar_march_liveness hU Tr₂ s₀ ξ₂ P h0 s x⟩
  classical
  let k := Nat.find hlive
  have hk_ge : s ≤ effAgeAtStep P x k := Nat.find_spec hlive
  have hk_eq : effAgeAtStep P x k = s := by
    cases hk0 : k with
    | zero =>
      rw [hk0] at hk_ge
      simp only [effAgeAtStep] at hk_ge ⊢
      omega
    | succ k' =>
      have hlt : effAgeAtStep P x k' < s := by
        have hmin := Nat.find_min hlive (show k' < k by omega)
        omega
      have hstep : effAgeAtStep P x (k' + 1) ≤ effAgeAtStep P x k' + 1 := by
        simp only [effAgeAtStep]; split_ifs <;> omega
      rw [hk0] at hk_ge
      omega
  refine ⟨k, hk_eq, fun j hj => ?_⟩
  exact Nat.find_min' hlive (le_of_eq hj.symm)

/-- First hitting time `σ(x, s) = inf { t ≥ 0 | τ(x, t, η₁) = s }` (Corollary 8.11, p. 79). -/
noncomputable def sigmaTime {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (x : Site m) (s : ℕ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ effAgeCT P x t = s }

/-- Decoded discrete-time trajectory `η₂(x, s) = η₁(x, σ(x, s)).Cur` (Corollary 8.11, p. 79). -/
noncomputable def decodePrimVar {m U : ℕ} {S₂ : Type*} {Tr₂ : DetTr S₂} {T_lo T_hi : ℝ}
    {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η) :
    DiscreteHistory m S₂ :=
  fun x s => (η x (sigmaTime P x s)).march.cur

theorem sigmaTime_eq_sw {m U : ℕ} (hU : 3 ≤ U) {S₂ : Type*}
    (Tr₂ : DetTr S₂) (s₀ : S₂) (ξ₂ : Config m S₂)
    {T_lo T_hi : ℝ} {η : History m (MarchTickState S₂ U)}
    (P : PrimVarTraj MarchTickState.detPart (marchTickTr U Tr₂) T_lo T_hi η)
    (h0 : ∀ x, η x 0 = marchTickInit U s₀ ξ₂ x)
    (x : Site m) (s : ℕ) :
    ∃ k : ℕ, effAgeAtStep P x k = s ∧ sigmaTime P x s = P.sw x k := by
  obtain ⟨k, hk_eq, hk_min⟩ := exists_least_step_effAge hU Tr₂ s₀ ξ₂ P h0 x s
  refine ⟨k, hk_eq, ?_⟩
  unfold sigmaTime
  have hmem : P.sw x k ∈ { t : ℝ | 0 ≤ t ∧ effAgeCT P x t = s } :=
    ⟨P.sw_nonneg x k, by rw [effAgeCT_at_sw, hk_eq]⟩
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ ht => ht.1⟩ hmem
  · apply le_csInf ⟨P.sw x k, hmem⟩
    rintro t ⟨ht0, hτt⟩
    have hkle : k ≤ P.dwellIdx x t := hk_min (P.dwellIdx x t) hτt
    exact le_trans ((P.sw_strictMono x).monotone hkle) (P.dwellIdx_spec x ht0).1

/-- **Corollary 8.11 (Variable-Period Simulation — Deterministic / Pathwise Form):**
For every deterministic transition function `Tr₂` over a nonempty state space `S₂ : Type u`,
there exist a state space `S₁ : Type u` (`= MarchTickState S₂ 3`), a time-marking transition
function `Tr₁ = marchTickTr 3 Tr₂`, and an initial-configuration encoding `marchTickInit 3 s₀`
such that for ANY dwell bounds `0 < T_lo ≤ T_hi`, ANY space `Site m` (`ℤ` or `ℤ/mℤ`),
and ANY trajectory `η₁` of `Prim-var(Tr₁, 1, T_lo, T_hi, 0)` starting from `marchTickInit 3 s₀ ξ₂`,
the decoded history `η₂(x, s) = η₁(x, σ(x, s)).Cur` equals `Tr₂.evolve ξ₂` and is therefore
a trajectory of `CA(Tr₂)` starting from `ξ₂`. -/
theorem corollary_8_11_variable_period_simulation {S₂ : Type u} [Nonempty S₂] (Tr₂ : DetTr S₂) :
    ∃ (S₁ Det : Type u) (detPart : S₁ → Det) (Tr₁ : DetTr S₁)
      (enc : ∀ {m : ℕ}, Config m S₂ → Config m S₁)
      (readCur : S₁ → S₂),
      (∀ r : S₁ × S₁ × S₁, detPart (Tr₁ r) ≠ detPart r.2.1) ∧
      ∀ (m : ℕ) (T_lo T_hi : ℝ) (ξ₂ : Config m S₂) (η₁ : History m S₁),
        PrimVarTraj detPart Tr₁ T_lo T_hi η₁ →
        (∀ x, η₁ x 0 = enc ξ₂ x) →
        ∃ η₂ : DiscreteHistory m S₂,
          Tr₂.IsTrajectory η₂ ∧ (∀ x, η₂ x 0 = ξ₂ x) ∧
          ∀ x s, ∃ t ≥ 0, η₂ x s = readCur (η₁ x t) := by
  obtain ⟨s₀⟩ := ‹Nonempty S₂›
  refine ⟨MarchTickState S₂ 3, MarchState S₂ 3 × ULift.{u} Bool,
    fun s => (s.march, ULift.up s.tick),
    marchTickTr 3 Tr₂, fun ξ₂ => marchTickInit 3 s₀ ξ₂, fun s => s.march.cur,
    ?_, ?_⟩
  · intro r heq
    have ht := congrArg (fun p => p.2.down) heq
    simp [marchTickTr] at ht
  · intro m T_lo T_hi ξ₂ η₁ P h0
    let P' : PrimVarTraj MarchTickState.detPart (marchTickTr 3 Tr₂) T_lo T_hi η₁ :=
      { hT_lo := P.hT_lo
        hT := P.hT
        sw := P.sw
        sw_zero := P.sw_zero
        dwell_lb := P.dwell_lb
        dwell_ub := P.dwell_ub
        const_on_dwell := P.const_on_dwell
        obs_trans := fun x k => by
          obtain ⟨t', h1, h2, hobs⟩ := P.obs_trans x k
          refine ⟨t', h1, h2, ?_⟩
          change ((η₁ x (P.sw x (k + 1))).march, (η₁ x (P.sw x (k + 1))).tick) =
            ((marchTickTr 3 Tr₂ (η₁ (x - 1) t', η₁ x t', η₁ (x + 1) t')).march,
             (marchTickTr 3 Tr₂ (η₁ (x - 1) t', η₁ x t', η₁ (x + 1) t')).tick)
          exact Prod.ext
            (congrArg (fun p : MarchState S₂ 3 × ULift.{u} Bool => p.1) hobs)
            (congrArg (fun p : MarchState S₂ 3 × ULift.{u} Bool => p.2.down) hobs) }
    refine ⟨decodePrimVar P', ?_, ?_, ?_⟩
    · have hdecode : ∀ x s, decodePrimVar P' x s = Tr₂.evolve ξ₂ x s := by
        intro x s
        obtain ⟨k, hk_eq, hσ⟩ := sigmaTime_eq_sw (U := 3) (by omega) Tr₂ s₀ ξ₂ P' h0 x s
        unfold decodePrimVar
        rw [hσ]
        have hinv := (primVar_march_invariant (U := 3) (by omega) Tr₂ s₀ ξ₂ P' h0
          (P'.sw x k) (P'.sw_nonneg x k)).1 x
        rw [hinv, effAgeCT_at_sw, hk_eq, marchTarget_cur]
      intro x s
      rw [hdecode x (s + 1), DetTr.evolve_succ]
      simp [DetTr.intended, hdecode]
    · intro x
      obtain ⟨k, hk_eq, hσ⟩ := sigmaTime_eq_sw (U := 3) (by omega) Tr₂ s₀ ξ₂ P' h0 x 0
      unfold decodePrimVar
      rw [hσ]
      have hinv := (primVar_march_invariant (U := 3) (by omega) Tr₂ s₀ ξ₂ P' h0
        (P'.sw x k) (P'.sw_nonneg x k)).1 x
      rw [hinv, effAgeCT_at_sw, hk_eq, marchTarget_cur, DetTr.evolve_zero]
    · intro x s
      obtain ⟨k, _, hσ⟩ := sigmaTime_eq_sw (U := 3) (by omega) Tr₂ s₀ ξ₂ P' h0 x s
      exact ⟨sigmaTime P' x s, by rw [hσ]; exact P'.sw_nonneg x k, rfl⟩

/-- **Corollary 8.11 (Random-History Form):**
For any random history `H` of `Prim-var(marchTickTr 3 Tr₂, 1, T_lo, T_hi, 0)` starting from
`marchTickInit 3 s₀ ξ₂`, decoding each sample path `ω ↦ decodePrimVar (P ω)` produces a
random discrete-time history every sample path of which is the exact trajectory
`Tr₂.evolve ξ₂` of `CA(Tr₂)`. -/
theorem corollary_8_11_random {m : ℕ} {S₂ : Type*} (Tr₂ : DetTr S₂) (s₀ : S₂)
    {T_lo T_hi : ℝ} (ξ₂ : Config m S₂)
    (H : RandomHistory m (MarchTickState S₂ 3))
    (P : ∀ ω, PrimVarTraj MarchTickState.detPart (marchTickTr 3 Tr₂) T_lo T_hi (H.η ω))
    (h0 : ∀ ω x, H.η ω x 0 = marchTickInit 3 s₀ ξ₂ x) :
    let H₂ : RandomDiscreteHistory m S₂ := ⟨H.Ω, H.μ, fun ω => decodePrimVar (P ω)⟩
    ∀ ω, Tr₂.IsTrajectory (H₂.η ω) ∧ (∀ x, H₂.η ω x 0 = ξ₂ x) ∧ H₂.η ω = Tr₂.evolve ξ₂ := by
  intro H₂ ω
  have hEq : decodePrimVar (P ω) = Tr₂.evolve ξ₂ := by
    funext x s
    obtain ⟨k, hk_eq, hσ⟩ := sigmaTime_eq_sw (U := 3) (by omega) Tr₂ s₀ ξ₂ (P ω) (h0 ω) x s
    unfold decodePrimVar
    rw [hσ]
    have hinv := (primVar_march_invariant (U := 3) (by omega) Tr₂ s₀ ξ₂ (P ω) (h0 ω)
      ((P ω).sw x k) ((P ω).sw_nonneg x k)).1 x
    rw [hinv, effAgeCT_at_sw, hk_eq, marchTarget_cur]
  exact ⟨by change Tr₂.IsTrajectory (decodePrimVar (P ω)); rw [hEq]; exact Tr₂.evolve_isTrajectory ξ₂,
         fun x => by change decodePrimVar (P ω) x 0 = ξ₂ x; rw [hEq]; rfl,
         hEq⟩

end Gacs.Sec08
