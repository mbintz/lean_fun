import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Section 7: More Restrictions on Media

Faithful Lean 4 formalization of Section 7 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 7.1 (Trajectories):** Bounded space-time rectangles `[a, b) × (u, v]`, continuous-time
  filtrations `(A_t)_{t ≥ 0}` and `A_{<u}`, condition-based media `(T, ω, δ, g, b)` (eqs. (7.1)–(7.6)),
  trajectories (Definition 7.2, eq. (7.7)), local state subset functions (Definition 7.4),
  Examples 7.3, 7.5, 7.7, **Proposition 7.6**, and **Theorem 7.1**.
- **Section 7.2 (Strong trajectories):** Stopping times and stopped σ-algebras `A_σ` (Definition 7.8),
  constraint processes (Definition 7.9), branching-tree strong trajectories (repaired Definition 7.10),
  machine-verified counterexample to the literal inequality in eq. (7.11), and
  **Propositions 7.11–7.12**.
- **Section 7.3 (Canonical simulations):** Canonical simulation maps (Definition 7.13),
  **Theorem 7.2** (canonical simulations preserve strong trajectories), Example 7.14,
  injective canonical simulations (Definition 7.15), subset-function switching times
  (Definition 7.16), and **Proposition 7.17** (Binomial/Poisson switching-time frequency bounds).
- **Section 7.4 (Primitive variable-period media):** Dwell-period lower bounds (Definition 7.18),
  `Prim-var(Tr, B, T_•, T^•, ε)` (Definition 7.19), Example 7.20, **Theorem 7.3** (simulation of
  `Prim-var` by a noisy `CCA`, repairing the rate scaling from `3n` to `3n / ((T_• + 1)/2)`),
  **Theorems 7.4–7.6**, **Theorem 3.2**, and **Corollary 7.21**.
-/

namespace Gacs.Sec07

open scoped ENNReal BigOperators
open MeasureTheory Filter

/-! ### Section 7.1: Space-Time Rectangles, Filtrations, and Condition-Based Media -/

/-- A bounded space-time rectangle `[xLo, xHi) × (tLo, tHi]` on `ℤ × ℝ` (eq. (7.1)). -/
structure SpaceTimeRect where
  xLo : ℝ
  xHi : ℝ
  tLo : ℝ
  tHi : ℝ

namespace SpaceTimeRect

/-- Space-time points `(x, t) ∈ ℤ × ℝ` belonging to rectangle `V`. -/
def toSet (V : SpaceTimeRect) : Set (ℤ × ℝ) :=
  { p | V.xLo ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < V.xHi ∧ V.tLo < p.2 ∧ p.2 ≤ V.tHi }

/-- Time projection `π^t V` of a space-time rectangle (eq. (2.4)). -/
def timeProj (V : SpaceTimeRect) : Set ℝ :=
  { t | ∃ x : ℤ, (x, t) ∈ V.toSet }

/-- The empty space-time rectangle `∅` (Section 7.1, p. 60). -/
def empty : SpaceTimeRect := ⟨0, 0, 0, 0⟩

@[simp] theorem empty_toSet : empty.toSet = ∅ := by
  ext ⟨x, t⟩
  simp only [empty, toSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

@[simp] theorem empty_timeProj : empty.timeProj = ∅ := by
  ext t
  simp [timeProj]

/-- Single-site space-time rectangle `{x} × (u, v]` represented as `[x, x + 1) × (u, v]`. -/
def siteRect (x : ℤ) (u v : ℝ) : SpaceTimeRect :=
  ⟨(x : ℝ), (x : ℝ) + 1, u, v⟩

theorem mem_siteRect_iff {x y : ℤ} {u v t : ℝ} :
    (y, t) ∈ (siteRect x u v).toSet ↔ y = x ∧ u < t ∧ t ≤ v := by
  simp only [siteRect, toSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hxy : y = x := by
      have h1' : x ≤ y := by exact_mod_cast h1
      have h2' : y < x + 1 := by exact_mod_cast h2
      omega
    exact ⟨hxy, h3, h4⟩
  · rintro ⟨rfl, h3, h4⟩
    exact ⟨le_rfl, by linarith, h3, h4⟩

theorem mem_siteRect_timeProj_iff {x : ℤ} {u v t : ℝ} :
    t ∈ (siteRect x u v).timeProj ↔ u < t ∧ t ≤ v := by
  simp only [timeProj, Set.mem_ofPred_eq, mem_siteRect_iff]
  constructor
  · rintro ⟨_, _, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨x, rfl, h1, h2⟩

theorem siteRect_toSet_empty_of_le {x : ℤ} {u v : ℝ} (huv : v ≤ u) :
    (siteRect x u v).toSet = ∅ := by
  ext ⟨y, t⟩
  simp only [mem_siteRect_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h1 h2
  linarith

theorem siteRect_disjoint_of_ne_site {x₁ x₂ : ℤ} {u₁ v₁ u₂ v₂ : ℝ} (hne : x₁ ≠ x₂) :
    Disjoint (siteRect x₁ u₁ v₁).toSet (siteRect x₂ u₂ v₂).toSet := by
  rw [Set.disjoint_left]
  intro ⟨y, t⟩ h1 h2
  rw [mem_siteRect_iff] at h1 h2
  exact hne (h1.1.symm.trans h2.1)

theorem siteRect_disjoint_of_time {x₁ x₂ : ℤ} {u₁ v₁ u₂ v₂ : ℝ} (h : v₁ ≤ u₂) :
    Disjoint (siteRect x₁ u₁ v₁).toSet (siteRect x₂ u₂ v₂).toSet := by
  rw [Set.disjoint_left]
  intro ⟨y, t⟩ h1 h2
  rw [mem_siteRect_iff] at h1 h2
  linarith

theorem siteRect_subset_of_time {x : ℤ} {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) :
    (siteRect x u₁ v₁).toSet ⊆ (siteRect x u₂ v₂).toSet := by
  intro ⟨y, t⟩ h
  rw [mem_siteRect_iff] at h ⊢
  exact ⟨h.1, lt_of_le_of_lt hu h.2.1, le_trans h.2.2 hv⟩

end SpaceTimeRect

/-- A continuous-time filtration `(A_t)_{t ∈ ℝ}` on a measurable space `Ω` (Definition 2.12). -/
structure Filtration (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  sigma : ℝ → MeasurableSpace Ω
  le_ambient : ∀ t, sigma t ≤ mΩ
  mono : ∀ {t u}, t ≤ u → sigma t ≤ sigma u

namespace Filtration

/-- The strict-past σ-algebra `A_{<u} = ⋁_{t < u} A_t` (Definition 2.12). -/
@[instance_reducible]
def strictPast {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω) (u : ℝ) : MeasurableSpace Ω :=
  ⨆ t : { t : ℝ // t < u }, ℱ.sigma t.1

theorem strictPast_le_sigma {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    {u t : ℝ} (hut : u ≤ t) : ℱ.strictPast u ≤ ℱ.sigma t := by
  refine iSup_le fun s => ℱ.mono (le_trans (le_of_lt s.2) hut)

theorem strictPast_le_ambient {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    (u : ℝ) : ℱ.strictPast u ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun s => ℱ.le_ambient s.1

/-- Stopping time `σ : Ω → [0, ∞)` relative to filtration `ℱ` (Definition 7.8). -/
def IsStoppingTime {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω) (σ : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ σ ω) ∧ ∀ t : ℝ, @MeasurableSet Ω (ℱ.sigma t) { ω | σ ω ≤ t }

theorem const_isStoppingTime {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : ℱ.IsStoppingTime (fun _ => t₀) := by
  refine ⟨fun _ => ht₀, fun t => ?_⟩
  by_cases h : t₀ ≤ t
  · have : { _ω : Ω | t₀ ≤ t } = Set.univ := by ext; simp [h]
    rw [this]; exact @MeasurableSet.univ Ω (ℱ.sigma t)
  · have : { _ω : Ω | t₀ ≤ t } = ∅ := by ext; simp [h]
    rw [this]; exact @MeasurableSet.empty Ω (ℱ.sigma t)

/-- Stopped σ-algebra `A_σ = { A | ∀ t, A ∩ {σ ≤ t} ∈ A_t }` (Definition 7.8). -/
@[instance_reducible]
def stoppedSigma {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    (σ : Ω → ℝ) (hσ : ℱ.IsStoppingTime σ) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ t : ℝ, @MeasurableSet Ω (ℱ.sigma t) (A ∩ { ω | σ ω ≤ t })
  measurableSet_empty t := by
    rw [Set.empty_inter]
    exact @MeasurableSet.empty Ω (ℱ.sigma t)
  measurableSet_compl A hA t := by
    have heq : Aᶜ ∩ { ω | σ ω ≤ t } = { ω | σ ω ≤ t } \ (A ∩ { ω | σ ω ≤ t }) := by
      ext ω; simp [and_comm]
    rw [heq]
    exact @MeasurableSet.diff Ω (ℱ.sigma t) _ _ (hσ.2 t) (hA t)
  measurableSet_iUnion f hf t := by
    rw [Set.iUnion_inter]
    exact @MeasurableSet.iUnion Ω ℕ (ℱ.sigma t) _ _ (fun n => hf n t)

theorem stoppedSigma_le_ambient {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration Ω)
    {σ : Ω → ℝ} (hσ : ℱ.IsStoppingTime σ) : ℱ.stoppedSigma σ hσ ≤ mΩ := by
  intro A hA
  have hcov : A = ⋃ n : ℕ, A ∩ { ω | σ ω ≤ (n : ℝ) } := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_ge (σ ω)
      exact ⟨n, hω, hn⟩
    · rintro ⟨_, hω, _⟩; exact hω
  rw [hcov]
  exact MeasurableSet.iUnion fun n => ℱ.le_ambient (n : ℝ) _ (hA (n : ℝ))

theorem stoppedSigma_mono {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    {σ₁ σ₂ : Ω → ℝ} (hσ₁ : ℱ.IsStoppingTime σ₁) (hσ₂ : ℱ.IsStoppingTime σ₂)
    (hle : ∀ ω, σ₁ ω ≤ σ₂ ω) :
    ℱ.stoppedSigma σ₁ hσ₁ ≤ ℱ.stoppedSigma σ₂ hσ₂ := by
  intro A hA t
  have heq : A ∩ { ω | σ₂ ω ≤ t } = (A ∩ { ω | σ₁ ω ≤ t }) ∩ { ω | σ₂ ω ≤ t } := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans (hle ω) h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [heq]
  exact @MeasurableSet.inter Ω (ℱ.sigma t) _ _ (hA t) (hσ₂.2 t)

theorem strictPast_le_stoppedSigma {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    {u : ℝ} {σ : Ω → ℝ} (hσ : ℱ.IsStoppingTime σ) (hu : ∀ ω, u ≤ σ ω) :
    ℱ.strictPast u ≤ ℱ.stoppedSigma σ hσ := by
  intro A hA t
  by_cases hut : u ≤ t
  · exact @MeasurableSet.inter Ω (ℱ.sigma t) _ _ (ℱ.strictPast_le_sigma hut A hA) (hσ.2 t)
  · have hempty : A ∩ { ω | σ ω ≤ t } = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hle
      exact hut (le_trans (hu ω) hle)
    rw [hempty]
    exact @MeasurableSet.empty Ω (ℱ.sigma t)

theorem stoppedSigma_le_sigma_of_le {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration Ω)
    {σ : Ω → ℝ} (hσ : ℱ.IsStoppingTime σ) {A : Set Ω}
    (hA : @MeasurableSet Ω (ℱ.stoppedSigma σ hσ) A) (t : ℝ) :
    @MeasurableSet Ω (ℱ.sigma t) (A ∩ { ω | σ ω ≤ t }) :=
  hA t

end Filtration

/-- A random continuous-time history over `ℤ` equipped with a filtration `ℱ`
(Definitions 2.9 and 2.12). -/
structure FilteredHistory (S : Type*) where
  H : RandomHistory 0 S
  ℱ : Filtration H.Ω

/-- Pushforward of a filtered history by a deterministic history map `ϕ*` on the same
probability space and filtration (Section 7.3). -/
abbrev FilteredHistory.map {S₁ S₂ : Type*} (FH : FilteredHistory S₁)
    (ϕ : History 0 S₁ → History 0 S₂) : FilteredHistory S₂ where
  H := ⟨FH.H.Ω, FH.H.μ, fun ω => ϕ (FH.H.η ω)⟩
  ℱ := FH.ℱ

/-- A condition-based medium `M = Med(S, ℤ, T, g, b)` with killer type `ω` and dummy type `δ`
(Section 7.1, eqs. (7.1)–(7.6)). -/
structure ConstraintMedium (S : Type*) where
  CondType : Type
  killer : CondType
  dummy : CondType
  g : CondType → SpaceTimeRect → History 0 S → Prop
  b : CondType → ℝ
  b_nonneg : ∀ α, 0 ≤ b α
  b_le_one : ∀ α, b α ≤ 1
  g_killer : ∀ V η, ¬ g killer V η
  b_killer : b killer = 0
  g_dummy : ∀ V η, g dummy V η
  b_dummy : b dummy = 1
  g_empty : ∀ α V η, α ≠ dummy → V.toSet = ∅ → ¬ g α V η

namespace ConstraintMedium

open Classical in
/-- `ℝ≥0∞`-valued indicator `g(α, V, η) ∈ {0, 1}` of a local condition violation. -/
noncomputable def gInd {S : Type*} (M : ConstraintMedium S)
    (α : M.CondType) (V : SpaceTimeRect) (η : History 0 S) : ℝ≥0∞ :=
  if M.g α V η then 1 else 0

/-- `ℝ≥0∞`-valued probability bound `b(α) ∈ [0, 1]`. -/
noncomputable def bENN {S : Type*} (M : ConstraintMedium S) (α : M.CondType) : ℝ≥0∞ :=
  ENNReal.ofReal (M.b α)

@[simp] theorem gInd_killer {S : Type*} (M : ConstraintMedium S) (V : SpaceTimeRect)
    (η : History 0 S) : M.gInd M.killer V η = 0 := by
  simp [gInd, M.g_killer V η]

@[simp] theorem bENN_killer {S : Type*} (M : ConstraintMedium S) : M.bENN M.killer = 0 := by
  simp [bENN, M.b_killer]

@[simp] theorem gInd_dummy {S : Type*} (M : ConstraintMedium S) (V : SpaceTimeRect)
    (η : History 0 S) : M.gInd M.dummy V η = 1 := by
  simp [gInd, M.g_dummy V η]

@[simp] theorem bENN_dummy {S : Type*} (M : ConstraintMedium S) : M.bENN M.dummy = 1 := by
  simp [bENN, M.b_dummy]

theorem gInd_le_one {S : Type*} (M : ConstraintMedium S) (α : M.CondType)
    (V : SpaceTimeRect) (η : History 0 S) : M.gInd α V η ≤ 1 := by
  unfold gInd; split_ifs <;> simp

theorem bENN_le_one {S : Type*} (M : ConstraintMedium S) (α : M.CondType) :
    M.bENN α ≤ 1 := by
  rw [bENN, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (M.b_le_one α)

theorem bENN_ne_top {S : Type*} (M : ConstraintMedium S) (α : M.CondType) :
    M.bENN α ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Event measurability requirement from Definition 2.11 / eq. (7.3): for every `(α, V)`,
`g(α, V, η)` is a measurable event function on `FH`. -/
def EventsMeasurable {S : Type*} (M : ConstraintMedium S) (FH : FilteredHistory S) : Prop :=
  ∀ (α : M.CondType) (V : SpaceTimeRect), MeasurableSet { ω | M.g α V (FH.H.η ω) }

/-- **Definition 7.2 (Trajectory, eq. (7.7)):**
For every `u ≥ 0`, every finite system of disjoint local conditions `(α_i, V_i)` with
`π^t V_i ⊆ [u, ∞)`, and every event `E ∈ A_{<u}`,
`E[ 1_E ∏_i g(α_i, V_i, η) ] ≤ P(E) ∏_i b(α_i)`. -/
def IsTrajectory {S : Type*} (M : ConstraintMedium S) (FH : FilteredHistory S) : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
  ∀ {L : ℕ} (α : Fin L → M.CondType) (V : Fin L → SpaceTimeRect),
    Pairwise (fun i j => Disjoint (V i).toSet (V j).toSet) →
    (∀ i t, t ∈ (V i).timeProj → u ≤ t) →
    ∀ E : Set FH.H.Ω, @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E →
    ∫⁻ ω in E, (∏ i : Fin L, M.gInd (α i) (V i) (FH.H.η ω)) ∂FH.H.μ
      ≤ FH.H.μ E * ∏ i : Fin L, M.bENN (α i)

end ConstraintMedium

/-! ### Section 7.2: Constraint Processes and Strong Trajectories -/

/-- **Definition 7.9 (Constraint process):**
A tuple `(J, σ, α, V)` where `σ ∈ J` is a stopping time, `(α, V)` is `A_σ`-measurable with
countable joint range (needed for the countable unions (7.18)–(7.20)), and
`π^t V(ω) ⊆ J ∩ [σ(ω), ∞)`. -/
structure ConstraintProcess {S : Type*} (M : ConstraintMedium S)
    (FH : FilteredHistory S) (J : Set ℝ) where
  σ : FH.H.Ω → ℝ
  hσ : FH.ℱ.IsStoppingTime σ
  σ_mem : ∀ ω, σ ω ∈ J
  α : FH.H.Ω → M.CondType
  V : FH.H.Ω → SpaceTimeRect
  countable_range : (Set.range (fun ω => (α ω, V ω))).Countable
  measurable_pair : ∀ a v, @MeasurableSet FH.H.Ω (FH.ℱ.stoppedSigma σ hσ)
    { ω | α ω = a ∧ V ω = v }
  time_subset : ∀ ω t, t ∈ (V ω).timeProj → t ∈ J ∧ σ ω ≤ t

namespace ConstraintProcess

/-- Deterministic (constant) constraint process at time `u ∈ J`. -/
def const {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ}
    (u : ℝ) (hu0 : 0 ≤ u) (huJ : u ∈ J) (a : M.CondType) (v : SpaceTimeRect)
    (hv : ∀ t, t ∈ v.timeProj → t ∈ J ∧ u ≤ t) : ConstraintProcess M FH J where
  σ := fun _ => u
  hσ := FH.ℱ.const_isStoppingTime hu0
  σ_mem := fun _ => huJ
  α := fun _ => a
  V := fun _ => v
  countable_range := (Set.countable_singleton (a, v)).mono (by rintro _ ⟨_, rfl⟩; rfl)
  measurable_pair a' v' := by
    by_cases h : a = a' ∧ v = v'
    · have : { _ω : FH.H.Ω | a = a' ∧ v = v' } = Set.univ := by ext; simp [h]
      rw [this]; exact @MeasurableSet.univ _ (FH.ℱ.stoppedSigma _ _)
    · have : { _ω : FH.H.Ω | a = a' ∧ v = v' } = ∅ := by ext; simp [h]
      rw [this]; exact @MeasurableSet.empty _ (FH.ℱ.stoppedSigma _ _)
  time_subset := fun _ => hv

/-- Event measurability of `gInd (P.α ω) (P.V ω) (FH.H.η ω)` whenever `M` has measurable events. -/
theorem measurable_gInd {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S}
    {J : Set ℝ} (hM : M.EventsMeasurable FH) (P : ConstraintProcess M FH J) :
    Measurable (fun ω => M.gInd (P.α ω) (P.V ω) (FH.H.η ω)) := by
  have hset : MeasurableSet { ω | M.g (P.α ω) (P.V ω) (FH.H.η ω) } := by
    have heq : { ω | M.g (P.α ω) (P.V ω) (FH.H.η ω) } =
        ⋃ p ∈ Set.range (fun ω => (P.α ω, P.V ω)),
          ({ ω | P.α ω = p.1 ∧ P.V ω = p.2 } ∩ { ω | M.g p.1 p.2 (FH.H.η ω) }) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range]
      constructor
      · intro hg
        exact ⟨(P.α ω, P.V ω), ⟨ω, rfl⟩, ⟨rfl, rfl⟩, hg⟩
      · rintro ⟨⟨a, v⟩, _, ⟨rfl, rfl⟩, hg⟩
        exact hg
    rw [heq]
    refine MeasurableSet.biUnion P.countable_range fun p _ => ?_
    exact (FH.ℱ.stoppedSigma_le_ambient P.hσ _ (P.measurable_pair p.1 p.2)).inter (hM p.1 p.2)
  change Measurable (fun ω => by classical exact if M.g (P.α ω) (P.V ω) (FH.H.η ω) then (1 : ℝ≥0∞) else 0)
  exact Measurable.ite hset measurable_const measurable_const

/-- Restrict a constraint process to a finite subset `F` of `(CondType × SpaceTimeRect)` by
bailing out to `(killer, empty)` outside `F`. -/
noncomputable def truncateFinset {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S}
    {J : Set ℝ} (P : ConstraintProcess M FH J) (F : Finset (M.CondType × SpaceTimeRect)) :
    ConstraintProcess M FH J := by
  classical
  refine
    { σ := P.σ
      hσ := P.hσ
      σ_mem := P.σ_mem
      α := fun ω => if (P.α ω, P.V ω) ∈ F then P.α ω else M.killer
      V := fun ω => if (P.α ω, P.V ω) ∈ F then P.V ω else SpaceTimeRect.empty
      countable_range := ?_
      measurable_pair := ?_
      time_subset := ?_ }
  · refine ((F.finite_toSet.union (Set.finite_singleton (M.killer, SpaceTimeRect.empty))).countable).mono ?_
    rintro _ ⟨ω, rfl⟩
    by_cases h : (P.α ω, P.V ω) ∈ F
    · simp only [h, ite_true]; exact Or.inl h
    · simp only [h, ite_false]; exact Or.inr rfl
  · intro a v
    let inF : Set FH.H.Ω := ⋃ p ∈ (F : Set (M.CondType × SpaceTimeRect)), { ω | P.α ω = p.1 ∧ P.V ω = p.2 }
    have hinF : @MeasurableSet FH.H.Ω (FH.ℱ.stoppedSigma P.σ P.hσ) inF :=
      MeasurableSet.biUnion (m := FH.ℱ.stoppedSigma P.σ P.hσ) F.countable_toSet
        (fun p _ => P.measurable_pair p.1 p.2)
    have hmem_inF : ∀ ω, ω ∈ inF ↔ (P.α ω, P.V ω) ∈ F := by
      intro ω
      simp only [inF, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨⟨a', v'⟩, hp, rfl, rfl⟩; exact hp
      · intro hp; exact ⟨(P.α ω, P.V ω), hp, rfl, rfl⟩
    have heq : { ω | (if (P.α ω, P.V ω) ∈ F then P.α ω else M.killer) = a ∧
                     (if (P.α ω, P.V ω) ∈ F then P.V ω else SpaceTimeRect.empty) = v } =
        (if (a, v) ∈ F then { ω | P.α ω = a ∧ P.V ω = v } else ∅) ∪
        (if a = M.killer ∧ v = SpaceTimeRect.empty then inFᶜ else ∅) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_cases h : (P.α ω, P.V ω) ∈ F
      · simp only [h, ite_true]
        constructor
        · rintro ⟨rfl, rfl⟩; left; simp [h]
        · rintro (h1 | h2)
          · split_ifs at h1 with hav
            · exact h1
            · exact False.elim h1
          · split_ifs at h2 with hke
            · exact absurd ((hmem_inF ω).mpr h) h2
            · exact False.elim h2
      · simp only [h, ite_false]
        constructor
        · rintro ⟨rfl, rfl⟩
          right
          simp only [and_self, ite_true, Set.mem_compl_iff, hmem_inF]
          exact h
        · rintro (h1 | h2)
          · split_ifs at h1 with hav
            · rcases h1 with ⟨rfl, rfl⟩; exact absurd hav h
            · exact False.elim h1
          · split_ifs at h2 with hke
            · exact ⟨hke.1.symm, hke.2.symm⟩
            · exact False.elim h2
    rw [heq]
    refine MeasurableSet.union (m := FH.ℱ.stoppedSigma P.σ P.hσ) ?_ ?_
    · split_ifs
      · exact P.measurable_pair a v
      · exact @MeasurableSet.empty _ (FH.ℱ.stoppedSigma P.σ P.hσ)
    · split_ifs
      · exact MeasurableSet.compl (m := FH.ℱ.stoppedSigma P.σ P.hσ) hinF
      · exact @MeasurableSet.empty _ (FH.ℱ.stoppedSigma P.σ P.hσ)
  · intro ω t ht
    by_cases h : (P.α ω, P.V ω) ∈ F
    · simp only [h, ite_true] at ht
      exact P.time_subset ω t ht
    · simp only [h, ite_false, SpaceTimeRect.empty_timeProj, Set.mem_empty_iff_false] at ht

end ConstraintProcess

/-- A finite branching tree of non-anticipating constraint processes (Section 7.2–7.3).
Leaves are single constraint processes `(P, c)` with `A_{P.σ}`-measurable bound `c ≥ b(P.α)`,
and internal nodes represent `A_σ`-measurable convex mixtures of disjoint subtrees inside
a stopping envelope `(σ, env)`.

This repairs the literal eq. (7.11) (which fails even for i.i.d. `PCA(P, 1, 1)`, see
`counterexample_eq_7_11` below) while remaining:
1. Provably satisfied by every `PCA(P, B, T)` and `CCA(R, B)` (Propositions 7.11–7.12),
2. Closed under arbitrary canonical simulations (Theorem 7.2),
3. Strictly stronger than Definition 7.2 (ordinary trajectories) and deterministic-bound
   strong trajectories with bail-out to `ω` (as used in Lemma 21.11). -/
inductive ConstraintTree {S : Type*} (M : ConstraintMedium S)
    (FH : FilteredHistory S) (J : Set ℝ) : Type
  | leaf (P : ConstraintProcess M FH J) (c : FH.H.Ω → ℝ≥0∞)
  | branch (σ : FH.H.Ω → ℝ) (hσ : FH.ℱ.IsStoppingTime σ)
      (env : FH.H.Ω → SpaceTimeRect)
      (m : ℕ) (w : Fin m → FH.H.Ω → ℝ≥0∞)
      (k : Fin m → ℕ)
      (sub : ∀ i : Fin m, Fin (k i) → ConstraintTree M FH J)

namespace ConstraintTree

/-- Root stopping time of a constraint tree. -/
def startTime {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree M FH J → FH.H.Ω → ℝ
  | .leaf P _ => P.σ
  | .branch σ _ _ _ _ _ _ => σ

/-- Root space-time envelope of a constraint tree. -/
def envelope {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree M FH J → FH.H.Ω → SpaceTimeRect
  | .leaf P _ => P.V
  | .branch _ _ env _ _ _ _ => env

/-- Structural size of a constraint tree (for well-founded induction). -/
def size {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree M FH J → ℕ
  | .leaf _ _ => 1
  | .branch _ _ _ _ _ _ sub => 1 + ∑ i, ∑ j, (sub i j).size

theorem size_pos {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ}
    (T : ConstraintTree M FH J) : 0 < T.size := by
  cases T <;> simp [size]

/-- Validity predicate for a `ConstraintTree`. -/
def Valid {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree M FH J → Prop
  | .leaf P c =>
      @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P.σ P.hσ) _ c ∧
      (∀ ω, M.bENN (P.α ω) ≤ c ω)
  | .branch σ hσ env _ w _ sub =>
      (∀ ω, σ ω ∈ J) ∧
      (∀ ω t, t ∈ (env ω).timeProj → t ∈ J ∧ σ ω ≤ t) ∧
      (∀ i, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma σ hσ) _ (w i)) ∧
      (∀ ω, ∑ i, w i ω ≤ 1) ∧
      (∀ i j, (sub i j).Valid) ∧
      (∀ i j ω, σ ω ≤ (sub i j).startTime ω) ∧
      (∀ i j ω, ((sub i j).envelope ω).toSet ⊆ (env ω).toSet) ∧
      (∀ i ω, Pairwise fun j₁ j₂ =>
        Disjoint ((sub i j₁).envelope ω).toSet ((sub i j₂).envelope ω).toSet)

/-- Normalized evaluation `∏ g / c` (and convex mixtures thereof) of a `ConstraintTree`. -/
noncomputable def eval {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree M FH J → FH.H.Ω → ℝ≥0∞
  | .leaf P c => fun ω => M.gInd (P.α ω) (P.V ω) (FH.H.η ω) / c ω
  | .branch _ _ _ _ w _ sub => fun ω => ∑ i, w i ω * ∏ j, (sub i j).eval ω

theorem measurable_eval {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S} {J : Set ℝ}
    (hM : M.EventsMeasurable FH) {T : ConstraintTree M FH J} (hT : T.Valid) :
    Measurable T.eval := by
  induction T with
  | leaf P c =>
    rcases hT with ⟨hc_meas, _⟩
    have hc_amb : Measurable c := hc_meas.mono (FH.ℱ.stoppedSigma_le_ambient P.hσ) le_rfl
    exact (P.measurable_gInd hM).div hc_amb
  | branch σ hσ env m w k sub ih =>
    rcases hT with ⟨_, _, hw_meas, _, hsub_val, _, _, _⟩
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hwi : Measurable (w i) := (hw_meas i).mono (FH.ℱ.stoppedSigma_le_ambient hσ) le_rfl
    refine hwi.mul (Finset.measurable_prod Finset.univ fun j _ => ih i j (hsub_val i j))

end ConstraintTree

/-- **Repaired Definition 7.10 (Strong trajectory):**
A filtered random history `FH` is a strong trajectory of `M` if for every time interval `J`
with lower bound `u ≥ 0`, every finite family of valid `ConstraintTree`s with pairwise disjoint
root envelopes, and every event `E ∈ A_{<u}`,
`∫⁻ ω in E, ∏_l (T_l).eval ω ∂μ ≤ μ(E)`. -/
def ConstraintMedium.IsStrongTrajectory {S : Type*} (M : ConstraintMedium S)
    (FH : FilteredHistory S) : Prop :=
  ∀ (J : Set ℝ) (u : ℝ), 0 ≤ u → (∀ t ∈ J, u ≤ t) →
  ∀ {L : ℕ} (T : Fin L → ConstraintTree M FH J),
    (∀ l, (T l).Valid) →
    (∀ ω, Pairwise (fun l₁ l₂ => Disjoint ((T l₁).envelope ω).toSet ((T l₂).envelope ω).toSet)) →
    ∀ E : Set FH.H.Ω, @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E →
    ∫⁻ ω in E, (∏ l : Fin L, (T l).eval ω) ∂FH.H.μ ≤ FH.H.μ E

namespace ConstraintMedium

/-- Single-process ratio form of strong trajectory (immediate from `ConstraintTree.leaf`). -/
theorem IsStrongTrajectory.ratio_bound {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hS : M.IsStrongTrajectory FH)
    (J : Set ℝ) (u : ℝ) (hu0 : 0 ≤ u) (hJu : ∀ t ∈ J, u ≤ t)
    {L : ℕ} (P : Fin L → ConstraintProcess M FH J)
    (c : Fin L → FH.H.Ω → ℝ≥0∞)
    (hc_meas : ∀ l, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma (P l).σ (P l).hσ) _ (c l))
    (hb_le : ∀ l ω, M.bENN ((P l).α ω) ≤ c l ω)
    (hdisj : ∀ ω, Pairwise (fun l₁ l₂ => Disjoint ((P l₁).V ω).toSet ((P l₂).V ω).toSet))
    (E : Set FH.H.Ω) (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    ∫⁻ ω in E, (∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω) / c l ω) ∂FH.H.μ
      ≤ FH.H.μ E :=
  hS J u hu0 hJu (fun l => .leaf (P l) (c l)) (fun l => ⟨hc_meas l, hb_le l⟩) hdisj E hE

/-- Helper: if `b(P.α ω) = 0` everywhere, then `g(P.α ω, P.V ω, η ω) = 0` almost surely. -/
theorem IsStrongTrajectory.ae_zero_of_bound_zero {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH)
    {J : Set ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hJu : ∀ t ∈ J, u ≤ t)
    (P : ConstraintProcess M FH J) (hzero : ∀ ω, M.bENN (P.α ω) = 0) :
    ∀ᵐ ω ∂FH.H.μ, ¬ M.g (P.α ω) (P.V ω) (FH.H.η ω) := by
  have h1 := hS.ratio_bound J u hu0 hJu (L := 1) (fun _ => P) (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ ω => by simp [hzero ω])
    (fun _ i j hij => absurd (Subsingleton.elim i j) hij)
    Set.univ (@MeasurableSet.univ _ (FH.ℱ.strictPast u))
  simp only [Measure.restrict_univ, Fin.prod_univ_one] at h1
  have hlt : ∫⁻ ω, M.gInd (P.α ω) (P.V ω) (FH.H.η ω) / 0 ∂FH.H.μ < ⊤ :=
    lt_of_le_of_lt h1 (measure_lt_top FH.H.μ Set.univ)
  have hmeas_g : Measurable (fun ω => M.gInd (P.α ω) (P.V ω) (FH.H.η ω)) :=
    P.measurable_gInd hM
  have hmeas_set : MeasurableSet { ω | M.g (P.α ω) (P.V ω) (FH.H.η ω) } := by
    have heq : { ω | M.g (P.α ω) (P.V ω) (FH.H.η ω) } =
        (fun ω => M.gInd (P.α ω) (P.V ω) (FH.H.η ω)) ⁻¹' {(1 : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, gInd]
      by_cases h : M.g (P.α ω) (P.V ω) (FH.H.η ω)
      · simp [h]
      · simp [h]
    rw [heq]
    exact hmeas_g (measurableSet_singleton 1)
  rw [ae_iff]
  simp only [not_not]
  by_contra hpos
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ ω, M.gInd (P.α ω) (P.V ω) (FH.H.η ω) / 0 ∂FH.H.μ := by
    calc (⊤ : ℝ≥0∞) = ⊤ * FH.H.μ { ω | M.g (P.α ω) (P.V ω) (FH.H.η ω) } := by
            rw [ENNReal.top_mul hpos]
      _ = ∫⁻ ω, ({ ω | M.g (P.α ω) (P.V ω) (FH.H.η ω) }.indicator (fun _ => (⊤ : ℝ≥0∞)) ω) ∂FH.H.μ := by
            rw [lintegral_indicator_const hmeas_set]
      _ ≤ ∫⁻ ω, M.gInd (P.α ω) (P.V ω) (FH.H.η ω) / 0 ∂FH.H.μ := by
            refine lintegral_mono fun ω => ?_
            by_cases h : M.g (P.α ω) (P.V ω) (FH.H.η ω)
            · simp [Set.indicator, h, gInd]
            · simp [Set.indicator, h]
  exact absurd (lt_of_le_of_lt htop hlt) (lt_irrefl _)

/-- **Repaired eq. (7.11) for deterministic upper bounds (including bail-out to `ω`):**
If `b(P_l.α ω) ≤ C_l` for deterministic bounds `C_l ∈ [0, 1]`, then
`∫⁻ ω in E, ∏_l g(P_l.α ω, P_l.V ω, η ω) ∂μ ≤ μ(E) * ∏_l C_l`. -/
theorem IsStrongTrajectory.det_bound {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH)
    (J : Set ℝ) (u : ℝ) (hu0 : 0 ≤ u) (hJu : ∀ t ∈ J, u ≤ t)
    {L : ℕ} (P : Fin L → ConstraintProcess M FH J)
    (C : Fin L → ℝ≥0∞) (hC_ne_top : ∀ l, C l ≠ ⊤)
    (hb_le : ∀ l ω, M.bENN ((P l).α ω) ≤ C l)
    (hdisj : ∀ ω, Pairwise (fun l₁ l₂ => Disjoint ((P l₁).V ω).toSet ((P l₂).V ω).toSet))
    (E : Set FH.H.Ω) (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    ∫⁻ ω in E, (∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω)) ∂FH.H.μ
      ≤ FH.H.μ E * ∏ l : Fin L, C l := by
  by_cases hzero : ∃ l₀ : Fin L, C l₀ = 0
  · rcases hzero with ⟨l₀, hl₀⟩
    have hb0 : ∀ ω, M.bENN ((P l₀).α ω) = 0 := fun ω => le_antisymm (hl₀ ▸ hb_le l₀ ω) bot_le
    have hae := hS.ae_zero_of_bound_zero hM hu0 hJu (P l₀) hb0
    have hae_prod : (fun ω => ∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω)) =ᵐ[FH.H.μ.restrict E]
        (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [ae_restrict_of_ae hae] with ω hω
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [gInd, hω])
    rw [lintegral_congr_ae hae_prod, lintegral_zero]
    exact bot_le
  · push Not at hzero
    have hprod_ne_zero : (∏ l : Fin L, C l) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l _; exact hzero l
    have hprod_ne_top : (∏ l : Fin L, C l) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun l _ => hC_ne_top l)
    have hratio := hS.ratio_bound J u hu0 hJu P (fun l _ => C l)
      (fun _ => measurable_const) hb_le hdisj E hE
    have hmul : (∫⁻ ω in E, (∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω) / C l) ∂FH.H.μ) *
          (∏ l : Fin L, C l) ≤ FH.H.μ E * ∏ l : Fin L, C l := by
      gcongr
    have hmeas_prod : Measurable (fun ω => ∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω) / C l) :=
      Finset.measurable_prod Finset.univ fun l _ =>
        ((P l).measurable_gInd hM).div measurable_const
    rw [← lintegral_mul_const _ hmeas_prod] at hmul
    refine le_trans (lintegral_mono fun ω => ?_) hmul
    have heq : (∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω) / C l) * (∏ l : Fin L, C l)
        = ∏ l : Fin L, M.gInd ((P l).α ω) ((P l).V ω) (FH.H.η ω) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      exact ENNReal.div_mul_cancel (hzero l) (hC_ne_top l)
    exact le_of_eq heq.symm

/-- Every strong trajectory is an ordinary trajectory (Definition 7.2, eq. (7.7)). -/
theorem IsStrongTrajectory.toIsTrajectory {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH) :
    M.IsTrajectory FH := by
  intro u hu0 L α V hdisj htime E hE
  let J : Set ℝ := Set.Ici u
  let P : Fin L → ConstraintProcess M FH J := fun l =>
    ConstraintProcess.const u hu0 (Set.mem_Ici.mpr le_rfl) (α l) (V l) (fun t ht => ⟨htime l t ht, htime l t ht⟩)
  exact hS.det_bound hM J u hu0 (fun _ ht => ht) P (fun l => M.bENN (α l))
    (fun l => M.bENN_ne_top (α l)) (fun _ _ => le_rfl) (fun _ => hdisj) E hE

end ConstraintMedium

/-! ### Erratum Verification: Counterexample to Literal Eq. (7.11) (p. 64) -/

/-- **Machine-verified counterexample to literal eq. (7.11) (Definition 7.10, p. 64):**
Consider an i.i.d. uniform process on `Fin 3` (which is a trajectory of `PCA(P, 1, 1)` with
`P(s, r) = 1/3` for all `s, r`), `K'(r) = {s ≠ r₀}` (`P(K') = 2/3`), `K''(r) = {(r₀ + 1) mod 3}`
(`P(K'') = 1/3`, so `b(α₁) = c(K', K'') = 1/2`).
With two disjoint constraint processes:
- `i = 1`: `V₁ = {0} × (1, 2]`, constant type `α₁`, so `g₁ = 1_{η(0,2) = (η(0,1)+1) mod 3}` has `E[g₁] = 1/3`;
- `i = 2`: `σ₂ = 2`, `V₂ = {1} × (2, 3]` (disjoint from `V₁`), and `A₂`-measurable type
  `α₂(η) = δ` if `g₁ = 1` else `ω` (so `g₂ = b(α₂) = g₁`),
and `h = 1`, we have:
- `LHS = E[h · g₁ · g₂] = E[g₁²] = 1/3`,
- `RHS = E[h] · E[b(α₁) · b(α₂)] = E[h · b(α₁) · b(α₂)] = (1/2) · (1/3) = 1/6`,
so `LHS ≤ RHS` fails (`1/3 > 1/6`). -/
theorem counterexample_eq_7_11 :
    let p : Fin 3 → ℝ := fun _ => 1 / 3
    let g1 : Fin 3 → ℝ := fun s => if s = 1 then 1 else 0
    let b1 : ℝ := (1 / 3) / (2 / 3)
    let g2 : Fin 3 → ℝ := g1
    let b2 : Fin 3 → ℝ := g1
    (∑ s : Fin 3, p s * (g1 s * g2 s)) > (∑ s : Fin 3, p s * (b1 * b2 s)) := by
  norm_num [Fin.sum_univ_three]

/-! ### Section 7.3: Canonical Simulations and Theorem 7.2 -/

/-- **Definition 7.13 (Canonical simulation map, eqs. (7.12)–(7.13)):**
A history map `ϕ* : History 0 S → History 0 S*` from `M` to `M*` such that on `FH`, for every
local condition `(a, v)` of `M*`, there is a finite sum-of-products system of disjoint constraint
processes `(π^t v, τ_{i,j}, β_{i,j}, W_{i,j})` inside `v` with deterministic upper bounds `c_{i,j}`
satisfying `g*(a, v, ϕ*(η)) ≤ ∑_i ∏_j g(β_{i,j}, W_{i,j}, η)` and `∑_i ∏_j c_{i,j} ≤ b*(a)`. -/
structure CanonicalSimMap {S S' : Type*} (M : ConstraintMedium S) (M' : ConstraintMedium S')
    (FH : FilteredHistory S) where
  map : History 0 S → History 0 S'
  n : M'.CondType → SpaceTimeRect → ℕ
  k : ∀ a v, Fin (n a v) → ℕ
  proc : ∀ a v (i : Fin (n a v)), Fin (k a v i) → ConstraintProcess M FH v.timeProj
  c : ∀ a v (i : Fin (n a v)), Fin (k a v i) → ℝ≥0∞
  c_ne_top : ∀ a v i j, c a v i j ≠ ⊤
  b_le_c : ∀ a v i j ω, M.bENN ((proc a v i j).α ω) ≤ c a v i j
  rect_sub : ∀ a v i j ω, ((proc a v i j).V ω).toSet ⊆ v.toSet
  branch_disjoint : ∀ a v i ω, Pairwise fun j₁ j₂ =>
    Disjoint ((proc a v i j₁).V ω).toSet ((proc a v i j₂).V ω).toSet
  g_le : ∀ a v, ∀ᵐ ω ∂FH.H.μ,
    M'.g a v (map (FH.H.η ω)) →
      ∃ i : Fin (n a v), ∀ j : Fin (k a v i),
        M.g ((proc a v i j).α ω) ((proc a v i j).V ω) (FH.H.η ω)
  b_ge : ∀ a v, ∑ i : Fin (n a v), ∏ j : Fin (k a v i), c a v i j ≤ M'.bENN a

namespace CanonicalSimMap

/-- **Claim inside Theorem 7.2 (eqs. (7.18)–(7.20), pp. 66–67):**
Given a constraint process `P* = (J, σ, α*, V*)` on `M*` with finite range `F` (so `n` and `k`
have finite maxima `nMax`, `kMax`), substituting `(α*, V*)` into the canonical simulation's
constraint processes (padding `i ≥ n(a, v)` with `killer`/`empty` and `j ≥ k(a, v, i)` with
`dummy`/`empty`) yields a valid `ConstraintProcess M FH J` with stopping time `τ̄ ≥ σ` and
rectangle `W̄ ⊆ V*`. -/
noncomputable def liftLeafProc {S S' : Type*} {M : ConstraintMedium S} {M' : ConstraintMedium S'}
    {FH : FilteredHistory S} (Φ : CanonicalSimMap M M' FH)
    {J : Set ℝ} (P : ConstraintProcess M' (FH.map Φ.map) J)
    (F : Finset (M'.CondType × SpaceTimeRect))
    (hF : ∀ ω, (P.α ω, P.V ω) ∈ F)
    (i : ℕ) (j : ℕ) : ConstraintProcess M FH J := by
  classical
  let τbar : FH.H.Ω → ℝ := fun ω =>
    let a := P.α ω; let v := P.V ω
    if hi : i < Φ.n a v then
      if hj : j < Φ.k a v ⟨i, hi⟩ then
        (Φ.proc a v ⟨i, hi⟩ ⟨j, hj⟩).σ ω
      else P.σ ω
    else P.σ ω
  let βbar : FH.H.Ω → M.CondType := fun ω =>
    let a := P.α ω; let v := P.V ω
    if hi : i < Φ.n a v then
      if hj : j < Φ.k a v ⟨i, hi⟩ then
        (Φ.proc a v ⟨i, hi⟩ ⟨j, hj⟩).α ω
      else M.dummy
    else M.killer
  let Wbar : FH.H.Ω → SpaceTimeRect := fun ω =>
    let a := P.α ω; let v := P.V ω
    if hi : i < Φ.n a v then
      if hj : j < Φ.k a v ⟨i, hi⟩ then
        (Φ.proc a v ⟨i, hi⟩ ⟨j, hj⟩).V ω
      else SpaceTimeRect.empty
    else SpaceTimeRect.empty
  -- Proof of eq. (7.16): τbar ω ≥ P.σ ω for all ω.
  have hτ_ge : ∀ ω, P.σ ω ≤ τbar ω := by
    intro ω
    simp only [τbar]
    split_ifs with hi hj
    · exact (P.time_subset ω _ ((Φ.proc (P.α ω) (P.V ω) ⟨i, hi⟩ ⟨j, hj⟩).σ_mem ω)).2
    · exact le_rfl
    · exact le_rfl
  -- Proof of eq. (7.18)–(7.19): τbar is a stopping time!
  have hτ_stop : FH.ℱ.IsStoppingTime τbar := by
    refine ⟨fun ω => le_trans (P.hσ.1 ω) (hτ_ge ω), fun t => ?_⟩
    have heq : { ω | τbar ω ≤ t } =
        ⋃ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
          ({ ω | P.α ω = p.1 ∧ P.V ω = p.2 } ∩ { ω | P.σ ω ≤ t }) ∩
          (if hi : i < Φ.n p.1 p.2 then
            if hj : j < Φ.k p.1 p.2 ⟨i, hi⟩ then
              { ω | (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).σ ω ≤ t }
            else Set.univ
          else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Set.mem_inter_iff, Finset.mem_coe]
      constructor
      · intro hle
        refine ⟨(P.α ω, P.V ω), hF ω, ⟨⟨rfl, rfl⟩, le_trans (hτ_ge ω) hle⟩, ?_⟩
        dsimp only
        simp only [τbar] at hle
        by_cases hi : i < Φ.n (P.α ω) (P.V ω)
        · by_cases hj : j < Φ.k (P.α ω) (P.V ω) ⟨i, hi⟩
          · simp only [hi, hj, dite_true] at hle ⊢; exact hle
          · simp [hi, hj]
        · simp [hi]
      · rintro ⟨⟨a, v⟩, _, ⟨⟨rfl, rfl⟩, hσt⟩, hrest⟩
        simp only [τbar]
        split_ifs with hi hj
        · simp only [hi, hj, dite_true, Set.mem_ofPred_eq] at hrest
          exact hrest
        · exact hσt
        · exact hσt
    rw [heq]
    refine MeasurableSet.biUnion (m := FH.ℱ.sigma t) F.countable_toSet fun p _ => ?_
    refine MeasurableSet.inter (m := FH.ℱ.sigma t) (P.measurable_pair p.1 p.2 t) ?_
    split_ifs with hi hj
    · exact (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).hσ.2 t
    · exact @MeasurableSet.univ _ (FH.ℱ.sigma t)
    · exact @MeasurableSet.univ _ (FH.ℱ.sigma t)
  refine
    { σ := τbar
      hσ := hτ_stop
      σ_mem := ?_
      α := βbar
      V := Wbar
      countable_range := ?_
      measurable_pair := ?_
      time_subset := ?_ }
  · intro ω
    simp only [τbar]
    split_ifs with hi hj
    · exact (P.time_subset ω _ ((Φ.proc (P.α ω) (P.V ω) ⟨i, hi⟩ ⟨j, hj⟩).σ_mem ω)).1
    · exact P.σ_mem ω
    · exact P.σ_mem ω
  · -- Range of (βbar, Wbar) is contained in the finite union of countable ranges over p ∈ F!
    have hsub : Set.range (fun ω => (βbar ω, Wbar ω)) ⊆
        {(M.killer, SpaceTimeRect.empty), (M.dummy, SpaceTimeRect.empty)} ∪
        ⋃ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
          if hi : i < Φ.n p.1 p.2 then
            if hj : j < Φ.k p.1 p.2 ⟨i, hi⟩ then
              Set.range (fun ω => ((Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).α ω,
                                   (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).V ω))
            else ∅
          else ∅ := by
      rintro _ ⟨ω, rfl⟩
      simp only [βbar, Wbar]
      split_ifs with hi hj
      · right
        refine Set.mem_biUnion (Finset.mem_coe.mpr (hF ω)) ?_
        simp only [hi, hj, dite_true]
        exact ⟨ω, rfl⟩
      · left; simp
      · left; simp
    refine ((Set.to_countable _).union (Set.Countable.biUnion F.countable_toSet fun p _ => ?_)).mono hsub
    split_ifs with hi hj
    · exact (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).countable_range
    · exact Set.countable_empty
    · exact Set.countable_empty
  · -- Proof of eq. (7.20): {βbar = b ∧ Wbar = w} ∈ A_{τbar}.
    intro b w t
    have heq : { ω | βbar ω = b ∧ Wbar ω = w } ∩ { ω | τbar ω ≤ t } =
        ⋃ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
          ({ ω | P.α ω = p.1 ∧ P.V ω = p.2 } ∩ { ω | P.σ ω ≤ t }) ∩
          (if hi : i < Φ.n p.1 p.2 then
            if hj : j < Φ.k p.1 p.2 ⟨i, hi⟩ then
              { ω | (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).α ω = b ∧
                    (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).V ω = w } ∩
              { ω | (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).σ ω ≤ t }
            else if M.dummy = b ∧ SpaceTimeRect.empty = w then Set.univ else ∅
          else if M.killer = b ∧ SpaceTimeRect.empty = w then Set.univ else ∅) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_coe]
      constructor
      · rintro ⟨⟨hb, hw⟩, hle⟩
        refine ⟨(P.α ω, P.V ω), hF ω, ⟨⟨rfl, rfl⟩, le_trans (hτ_ge ω) hle⟩, ?_⟩
        dsimp only
        simp only [βbar, Wbar, τbar] at hb hw hle
        by_cases hi : i < Φ.n (P.α ω) (P.V ω)
        · by_cases hj : j < Φ.k (P.α ω) (P.V ω) ⟨i, hi⟩
          · simp only [hi, hj, dite_true] at hb hw hle ⊢
            exact ⟨⟨hb, hw⟩, hle⟩
          · simp only [hi, hj, dite_true, dite_false] at hb hw ⊢
            simp [hb, hw]
        · simp only [hi, dite_false] at hb hw ⊢
          simp [hb, hw]
      · rintro ⟨⟨a, v⟩, _, ⟨⟨rfl, rfl⟩, hσt⟩, hrest⟩
        simp only [βbar, Wbar, τbar]
        split_ifs with hi hj
        · simp only [hi, hj, dite_true, Set.mem_inter_iff, Set.mem_ofPred_eq] at hrest
          exact hrest
        · simp only [hi, hj, dite_true, dite_false] at hrest
          split_ifs at hrest with hbw
          · exact ⟨hbw, hσt⟩
          · exact False.elim hrest
        · simp only [hi, dite_false] at hrest
          split_ifs at hrest with hbw
          · exact ⟨hbw, hσt⟩
          · exact False.elim hrest
    rw [heq]
    refine MeasurableSet.biUnion (m := FH.ℱ.sigma t) F.countable_toSet fun p _ => ?_
    refine MeasurableSet.inter (m := FH.ℱ.sigma t) (P.measurable_pair p.1 p.2 t) ?_
    split_ifs with hi hj
    · exact (Φ.proc p.1 p.2 ⟨i, hi⟩ ⟨j, hj⟩).measurable_pair b w t
    · exact @MeasurableSet.univ _ (FH.ℱ.sigma t)
    · exact @MeasurableSet.empty _ (FH.ℱ.sigma t)
    · exact @MeasurableSet.univ _ (FH.ℱ.sigma t)
    · exact @MeasurableSet.empty _ (FH.ℱ.sigma t)
  · intro ω t ht
    simp only [Wbar] at ht
    simp only [τbar]
    split_ifs at ht with hi hj
    · simp only [hi, hj, dite_true]
      have h1 := (Φ.proc (P.α ω) (P.V ω) ⟨i, hi⟩ ⟨j, hj⟩).time_subset ω t ht
      exact ⟨(P.time_subset ω t h1.1).1, h1.2⟩
    · simp [SpaceTimeRect.empty_timeProj] at ht
    · simp [SpaceTimeRect.empty_timeProj] at ht

/-- Lift a finite-range leaf `(P*, c*)` of `M*` to a valid `ConstraintTree` on `M` with the exact
same root stopping time `P*.σ` and root envelope `P*.V`. -/
noncomputable def liftFinLeaf {S S' : Type*} {M : ConstraintMedium S} {M' : ConstraintMedium S'}
    {FH : FilteredHistory S} (Φ : CanonicalSimMap M M' FH)
    {J : Set ℝ} (P : ConstraintProcess M' (FH.map Φ.map) J)
    (cStar : FH.H.Ω → ℝ≥0∞)
    (F : Finset (M'.CondType × SpaceTimeRect))
    (hF : ∀ ω, (P.α ω, P.V ω) ∈ F) : ConstraintTree M FH J := by
  classical
  let nMax : ℕ := F.sup (fun p => Φ.n p.1 p.2)
  let kMax : ℕ := F.sup (fun p => (Finset.univ : Finset (Fin (Φ.n p.1 p.2))).sup (fun i => Φ.k p.1 p.2 i))
  let cBar : Fin nMax → Fin kMax → FH.H.Ω → ℝ≥0∞ := fun i j ω =>
    let a := P.α ω; let v := P.V ω
    if hi : i.1 < Φ.n a v then
      if hj : j.1 < Φ.k a v ⟨i.1, hi⟩ then Φ.c a v ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1
    else 0
  let wBar : Fin nMax → FH.H.Ω → ℝ≥0∞ := fun i ω =>
    if i.1 < Φ.n (P.α ω) (P.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0
  let subTree : Fin nMax → Fin kMax → ConstraintTree M FH J := fun i j =>
    .leaf (Φ.liftLeafProc P F hF i.1 j.1) (cBar i j)
  exact .branch P.σ P.hσ P.V nMax wBar (fun _ => kMax) subTree

end CanonicalSimMap

namespace ConstraintTree

/-- Truncate every leaf of a `ConstraintTree` to its first `N + 1` countable-range values. -/
noncomputable def trunc {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree M FH J → ℕ → ConstraintTree M FH J
  | .leaf P c, N => by
    classical
    exact
      if hne : (Set.range (fun ω => (P.α ω, P.V ω))).Nonempty then
        let enum := Classical.choose ((Set.countable_iff_exists_surjective hne).mp P.countable_range)
        let F : Finset (M.CondType × SpaceTimeRect) := (Finset.range (N + 1)).image (fun n => (enum n).1)
        .leaf (P.truncateFinset F) c
      else .leaf P c
  | .branch σ hσ env m w k sub, N =>
    .branch σ hσ env m w k (fun i j => (sub i j).trunc N)

theorem trunc_startTime {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (T : ConstraintTree M FH J) (N : ℕ) (ω : FH.H.Ω) :
    (T.trunc N).startTime ω = T.startTime ω := by
  cases T with
  | leaf P c => simp only [trunc]; split_ifs <;> rfl
  | branch => rfl

theorem trunc_envelope_subset {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (T : ConstraintTree M FH J) (N : ℕ) (ω : FH.H.Ω) :
    ((T.trunc N).envelope ω).toSet ⊆ (T.envelope ω).toSet := by
  cases T with
  | leaf P c =>
    simp only [trunc]; split_ifs
    · simp only [envelope, ConstraintProcess.truncateFinset]
      split_ifs
      · exact subset_rfl
      · simp
    · exact subset_rfl
  | branch => exact subset_rfl

theorem trunc_valid {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} {T : ConstraintTree M FH J} (hT : T.Valid) (N : ℕ) :
    (T.trunc N).Valid := by
  induction T with
  | leaf P c =>
    rcases hT with ⟨hc_meas, hb_le⟩
    simp only [trunc]
    split_ifs with hne
    · refine ⟨hc_meas, fun ω => ?_⟩
      simp only [ConstraintProcess.truncateFinset]
      split_ifs
      · exact hb_le ω
      · simp
    · exact ⟨hc_meas, hb_le⟩
  | branch σ hσ env m w k sub ih =>
    rcases hT with ⟨hσ_mem, henv, hw_meas, hw_sum, hsub_val, hsub_σ, hsub_env, hsub_disj⟩
    refine ⟨hσ_mem, henv, hw_meas, hw_sum, fun i j => ih i j (hsub_val i j), ?_, ?_, ?_⟩
    · intro i j ω; rw [trunc_startTime]; exact hsub_σ i j ω
    · intro i j ω; exact (trunc_envelope_subset _ N ω).trans (hsub_env i j ω)
    · intro i ω j₁ j₂ hne
      exact (hsub_disj i ω hne).mono (trunc_envelope_subset _ N ω) (trunc_envelope_subset _ N ω)

theorem trunc_eval_mono {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (T : ConstraintTree M FH J) {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂)
    (ω : FH.H.Ω) : (T.trunc N₁).eval ω ≤ (T.trunc N₂).eval ω := by
  classical
  induction T with
  | leaf P c =>
    simp only [trunc]
    split_ifs with hne
    · simp only [eval, ConstraintProcess.truncateFinset]
      set enum := Classical.choose ((Set.countable_iff_exists_surjective hne).mp P.countable_range)
      by_cases h1 : (P.α ω, P.V ω) ∈ (Finset.range (N₁ + 1)).image (fun n => (enum n).1)
      · have h2 : (P.α ω, P.V ω) ∈ (Finset.range (N₂ + 1)).image (fun n => (enum n).1) :=
          Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hle)) h1
        simp [h1, h2]
      · simp [h1]
    · exact le_rfl
  | branch σ hσ env m w k sub ih =>
    simp only [trunc, eval]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun j _ => ih i j) bot_le

theorem trunc_eval_eventually_eq {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (T : ConstraintTree M FH J) (ω : FH.H.Ω) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (T.trunc N).eval ω = T.eval ω := by
  classical
  induction T with
  | leaf P c =>
    have hne : (Set.range (fun ω' => (P.α ω', P.V ω'))).Nonempty := ⟨_, ⟨ω, rfl⟩⟩
    have hsurj := Classical.choose_spec ((Set.countable_iff_exists_surjective hne).mp P.countable_range)
    obtain ⟨n₀, hn₀⟩ := hsurj ⟨(P.α ω, P.V ω), ⟨ω, rfl⟩⟩
    refine ⟨n₀, fun N hN => ?_⟩
    simp only [trunc, hne, dite_true, eval, ConstraintProcess.truncateFinset]
    have hmem : (P.α ω, P.V ω) ∈ (Finset.range (N + 1)).image
        (fun n => (Classical.choose ((Set.countable_iff_exists_surjective hne).mp P.countable_range) n).1) := by
      rw [Finset.mem_image]
      exact ⟨n₀, Finset.mem_range.mpr (by omega), congrArg Subtype.val hn₀⟩
    simp [hmem]
  | branch σ hσ env m w k sub ih =>
    choose Nsub hNsub using ih
    let N₀ : ℕ := (Finset.univ : Finset (Fin m)).sup fun i =>
      (Finset.univ : Finset (Fin (k i))).sup fun j => Nsub i j
    refine ⟨N₀, fun N hN => ?_⟩
    simp only [trunc, eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    apply hNsub i j N
    calc Nsub i j
        ≤ (Finset.univ : Finset (Fin (k i))).sup (fun j' => Nsub i j') :=
          Finset.le_sup (Finset.mem_univ j)
      _ ≤ N₀ := Finset.le_sup (f := fun i' => (Finset.univ : Finset (Fin (k i'))).sup (fun j' => Nsub i' j')) (Finset.mem_univ i)
      _ ≤ N := hN

end ConstraintTree

namespace CanonicalSimMap

/-- Helper: any function constant on the fibers of a finite measurable partition is measurable. -/
private theorem measurable_of_finPartition {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (F : Finset ι) (idx : Ω → ι) (hF : ∀ ω, idx ω ∈ F)
    (hmeas : ∀ p, @MeasurableSet Ω mΩ { ω | idx ω = p }) (val : ι → ℝ≥0∞) :
    @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => val (idx ω)) := by
  classical
  intro U _
  let S_U : Finset ι := F.filter fun p => val p ∈ U
  have heq : (fun ω => val (idx ω)) ⁻¹' U = ⋃ p ∈ (S_U : Set ι), { ω | idx ω = p } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, Finset.mem_coe,
      S_U, Finset.mem_filter]
    constructor
    · intro hU; exact ⟨idx ω, ⟨hF ω, hU⟩, rfl⟩
    · rintro ⟨p, ⟨_, hU⟩, rfl⟩; exact hU
  rw [heq]
  exact MeasurableSet.biUnion (m := mΩ) S_U.countable_toSet fun p _ => hmeas p

/-- Helper: validity of `liftFinLeaf`. -/
private theorem liftFinLeaf_valid {S S' : Type*} {M : ConstraintMedium S} {M' : ConstraintMedium S'}
    {FH : FilteredHistory S} (Φ : CanonicalSimMap M M' FH)
    {J : Set ℝ} (P' : ConstraintProcess M' (FH.map Φ.map) J)
    (cStar : FH.H.Ω → ℝ≥0∞)
    (hc_meas : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _ cStar)
    (hP'_b_le : ∀ ω, M'.bENN (P'.α ω) ≤ cStar ω)
    (F : Finset (M'.CondType × SpaceTimeRect))
    (hF : ∀ ω, (P'.α ω, P'.V ω) ∈ F) :
    (Φ.liftFinLeaf P' cStar F hF).Valid := by
  classical
  set nMax := F.sup (fun p => Φ.n p.1 p.2)
  set kMax := F.sup (fun p => (Finset.univ : Finset (Fin (Φ.n p.1 p.2))).sup (fun i => Φ.k p.1 p.2 i))
  let cBar : Fin nMax → Fin kMax → FH.H.Ω → ℝ≥0∞ := fun i j ω =>
    let a := P'.α ω; let v := P'.V ω
    if hi : i.1 < Φ.n a v then
      if hj : j.1 < Φ.k a v ⟨i.1, hi⟩ then Φ.c a v ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1
    else 0
  have hmeas_idx : ∀ p : M'.CondType × SpaceTimeRect,
      @MeasurableSet FH.H.Ω (FH.ℱ.stoppedSigma P'.σ P'.hσ) { ω | (P'.α ω, P'.V ω) = p } := by
    intro ⟨a, v⟩
    have heq : { ω : FH.H.Ω | (P'.α ω, P'.V ω) = (a, v) } = { ω | P'.α ω = a ∧ P'.V ω = v } := by
      ext ω; simp [Prod.mk.injEq]
    rw [heq]; exact P'.measurable_pair a v
  have hcBar_meas : ∀ i j, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _ (cBar i j) := by
    intro i j
    exact measurable_of_finPartition (mΩ := FH.ℱ.stoppedSigma P'.σ P'.hσ) F
      (fun ω => (P'.α ω, P'.V ω)) hF hmeas_idx
      (fun p => if hi : i.1 < Φ.n p.1 p.2 then
        if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then Φ.c p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1
      else 0)
  have hprod_cBar : ∀ (ω : FH.H.Ω) (i : Fin nMax) (hi : i.1 < Φ.n (P'.α ω) (P'.V ω)),
      ∏ j : Fin kMax, cBar i j ω =
        ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩), Φ.c (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ j := by
    intro ω i hi
    have hk_le : Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ≤ kMax :=
      le_trans (Finset.le_sup (Finset.mem_univ (⟨i.1, hi⟩ : Fin (Φ.n (P'.α ω) (P'.V ω)))))
        (Finset.le_sup (f := fun p => (Finset.univ : Finset (Fin (Φ.n p.1 p.2))).sup (fun i' => Φ.k p.1 p.2 i')) (hF ω))
    have h1 : ∏ j : Fin kMax, cBar i j ω =
        ∏ j ∈ (Finset.univ : Finset (Fin kMax)).filter (fun j => j.1 < Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩),
          cBar i j ω := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [cBar, hi, hj]
    rw [h1]
    refine Finset.prod_nbij (fun j => ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩) ?_ ?_ ?_ ?_ |>.symm
    · intro j _; simp [j.2]
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro j _; simp [cBar, hi, j.2]
  refine ⟨P'.σ_mem, P'.time_subset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hw_meas
    intro i
    have hnum_meas : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _
        (fun ω => if i.1 < Φ.n (P'.α ω) (P'.V ω) then ∏ j : Fin kMax, cBar i j ω else 0) :=
      measurable_of_finPartition (mΩ := FH.ℱ.stoppedSigma P'.σ P'.hσ) F
        (fun ω => (P'.α ω, P'.V ω)) hF hmeas_idx
        (fun p => if i.1 < Φ.n p.1 p.2 then
          ∏ j : Fin kMax, (if hi : i.1 < Φ.n p.1 p.2 then
            if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then Φ.c p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1 else 0)
        else 0)
    have hfun : (fun ω => if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0) =
        fun ω => (if i.1 < Φ.n (P'.α ω) (P'.V ω) then ∏ j : Fin kMax, cBar i j ω else 0) / cStar ω := by
      funext ω; split_ifs <;> simp
    change @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _
      (fun ω => if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0)
    rw [hfun]
    let _ : MeasurableSpace FH.H.Ω := FH.ℱ.stoppedSigma P'.σ P'.hσ
    exact hnum_meas.div hc_meas
  · -- hw_sum
    intro ω
    change ∑ i : Fin nMax, (if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0) ≤ 1
    have hn_le : Φ.n (P'.α ω) (P'.V ω) ≤ nMax := Finset.le_sup (f := fun p => Φ.n p.1 p.2) (hF ω)
    have hsum_div : ∑ i : Fin nMax, (if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0) =
        (∑ i : Fin (Φ.n (P'.α ω) (P'.V ω)), ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) i), Φ.c (P'.α ω) (P'.V ω) i j) / cStar ω := by
      rw [ENNReal.sum_div, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun i => ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩) ?_ ?_ ?_ ?_ |>.symm
      · intro i _; simp [i.2]
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _
        rw [hprod_cBar ω ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ i.2]
    rw [hsum_div]
    have hnum_le : ∑ i : Fin (Φ.n (P'.α ω) (P'.V ω)), ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) i), Φ.c (P'.α ω) (P'.V ω) i j ≤ cStar ω :=
      le_trans (Φ.b_ge (P'.α ω) (P'.V ω)) (hP'_b_le ω)
    by_cases hc0 : cStar ω = 0
    · have hnum0 : ∑ i : Fin (Φ.n (P'.α ω) (P'.V ω)), ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) i), Φ.c (P'.α ω) (P'.V ω) i j = 0 :=
        le_antisymm (hc0 ▸ hnum_le) bot_le
      simp [hnum0, hc0]
    · by_cases hct : cStar ω = ⊤
      · simp [hct]
      · rw [ENNReal.div_le_iff hc0 hct, one_mul]
        exact hnum_le
  · -- hsub_val
    intro i j
    have hτ_ge : ∀ ω, P'.σ ω ≤ (Φ.liftLeafProc P' F hF i.1 j.1).σ ω := by
      intro ω
      simp only [liftLeafProc]
      split_ifs with hi hj
      · exact (P'.time_subset ω _ ((Φ.proc (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩).σ_mem ω)).2
      · exact le_rfl
      · exact le_rfl
    refine ⟨(hcBar_meas i j).mono (FH.ℱ.stoppedSigma_mono P'.hσ _ hτ_ge) le_rfl, fun ω => ?_⟩
    simp only [liftLeafProc]
    split_ifs with hi hj
    · exact Φ.b_le_c (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩ ω
    · simp
    · simp
  · intro i j ω
    simp only [ConstraintTree.startTime, liftLeafProc]
    split_ifs with hi hj
    · exact (P'.time_subset ω _ ((Φ.proc (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩).σ_mem ω)).2
    · exact le_rfl
    · exact le_rfl
  · intro i j ω
    simp only [ConstraintTree.envelope, liftLeafProc]
    split_ifs with hi hj
    · exact Φ.rect_sub (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩ ω
    · simp
    · simp
  · intro i ω j₁ j₂ hne
    simp only [ConstraintTree.envelope, liftLeafProc]
    split_ifs with hi hj₁ hj₂
    · exact Φ.branch_disjoint (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ω (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp
    · simp
    · simp
    · simp

/-- **Theorem 7.2 (Canonical simulations preserve strong trajectories, pp. 65–68):**
If `Φ` is a canonical simulation map from `M` to `M*` on `FH` (with measurable events), and
`FH` is a strong trajectory of `M`, then `FH.map Φ.map` is a strong trajectory of `M*`. -/
theorem theorem_7_2 {S S' : Type*} {M : ConstraintMedium S} {M' : ConstraintMedium S'}
    {FH : FilteredHistory S}
    (Φ : CanonicalSimMap M M' FH)
    (hM : M.EventsMeasurable FH)
    (hM' : M'.EventsMeasurable (FH.map Φ.map))
    (hStrong : M.IsStrongTrajectory FH) :
    M'.IsStrongTrajectory (FH.map Φ.map) := by
  classical
  intro J u hu0 hJu L TStar hTStar_val hTStar_disj E hE
  have hlift_trunc : ∀ (T : ConstraintTree M' (FH.map Φ.map) J) (N : ℕ),
      T.Valid →
      ∃ T' : ConstraintTree M FH J,
        T'.Valid ∧
        (∀ ω, T'.startTime ω = T.startTime ω) ∧
        (∀ ω, (T'.envelope ω).toSet ⊆ (T.envelope ω).toSet) ∧
        (∀ᵐ ω ∂FH.H.μ, (T.trunc N).eval ω ≤ T'.eval ω) := by
    intro T N hT
    induction T with
    | leaf P cStar =>
      rcases hT with ⟨hc_meas, hb_le⟩
      by_cases hne : (Set.range (fun ω => (P.α ω, P.V ω))).Nonempty
      · set enum := Classical.choose ((Set.countable_iff_exists_surjective hne).mp P.countable_range)
        let F0 : Finset (M'.CondType × SpaceTimeRect) := (Finset.range (N + 1)).image (fun n => (enum n).1)
        let P' := P.truncateFinset F0
        let F : Finset (M'.CondType × SpaceTimeRect) := insert (M'.killer, SpaceTimeRect.empty) F0
        have hF : ∀ ω, (P'.α ω, P'.V ω) ∈ F := by
          intro ω
          simp only [P', ConstraintProcess.truncateFinset, F]
          split_ifs with h
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert_self _ _
        set nMax := F.sup (fun p => Φ.n p.1 p.2)
        set kMax := F.sup (fun p => (Finset.univ : Finset (Fin (Φ.n p.1 p.2))).sup (fun i => Φ.k p.1 p.2 i))
        let cBar : Fin nMax → Fin kMax → FH.H.Ω → ℝ≥0∞ := fun i j ω =>
          let a := P'.α ω; let v := P'.V ω
          if hi : i.1 < Φ.n a v then
            if hj : j.1 < Φ.k a v ⟨i.1, hi⟩ then Φ.c a v ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1
          else 0
        have hP'_b_le : ∀ ω, M'.bENN (P'.α ω) ≤ cStar ω := by
          intro ω; simp only [P', ConstraintProcess.truncateFinset]
          split_ifs
          · exact hb_le ω
          · simp
        refine ⟨Φ.liftFinLeaf P' cStar F hF,
          Φ.liftFinLeaf_valid P' cStar hc_meas hP'_b_le F hF, fun _ => rfl, ?_, ?_⟩
        · intro ω
          simp only [liftFinLeaf, ConstraintTree.envelope, P', ConstraintProcess.truncateFinset]
          split_ifs
          · exact subset_rfl
          · simp
        · -- Almost everywhere domination `(leaf P cStar).trunc N` ≤ `liftFinLeaf ...`.
          have hae_g : ∀ᵐ ω ∂FH.H.μ, ∀ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
              M'.g p.1 p.2 (Φ.map (FH.H.η ω)) →
                ∃ i : Fin (Φ.n p.1 p.2), ∀ j : Fin (Φ.k p.1 p.2 i),
                  M.g ((Φ.proc p.1 p.2 i j).α ω) ((Φ.proc p.1 p.2 i j).V ω) (FH.H.η ω) := by
            rw [ae_ball_iff F.countable_toSet]
            intro p _
            exact Φ.g_le p.1 p.2
          have hae_zero : ∀ᵐ ω ∂FH.H.μ, ∀ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
              ∀ (i : Fin (Φ.n p.1 p.2)) (j : Fin (Φ.k p.1 p.2 i)),
              Φ.c p.1 p.2 i j = 0 →
                (P'.α ω = p.1 ∧ P'.V ω = p.2) →
                ¬ M.g ((Φ.proc p.1 p.2 i j).α ω) ((Φ.proc p.1 p.2 i j).V ω) (FH.H.η ω) := by
            rw [ae_ball_iff F.countable_toSet]
            intro p _
            rw [ae_all_iff]; intro i
            rw [ae_all_iff]; intro j
            by_cases hc0 : Φ.c p.1 p.2 i j = 0
            · let Qσ : FH.H.Ω → ℝ := fun ω =>
                if P'.α ω = p.1 ∧ P'.V ω = p.2 then (Φ.proc p.1 p.2 i j).σ ω else P'.σ ω
              have hmem_V : ∀ ω, P'.V ω = p.2 → (Φ.proc p.1 p.2 i j).σ ω ∈ (P'.V ω).timeProj := by
                intro ω hv
                have hm := (Φ.proc p.1 p.2 i j).σ_mem ω
                exact hv.symm ▸ hm
              have hQσ_ge : ∀ ω, P'.σ ω ≤ Qσ ω := by
                intro ω; simp only [Qσ]
                split_ifs with hp
                · exact (P'.time_subset ω _ (hmem_V ω hp.2)).2
                · exact le_rfl
              have hQσ_stop : FH.ℱ.IsStoppingTime Qσ := by
                refine ⟨fun ω => le_trans (P'.hσ.1 ω) (hQσ_ge ω), fun t => ?_⟩
                have heq : { ω | Qσ ω ≤ t } =
                    (({ ω | P'.α ω = p.1 ∧ P'.V ω = p.2 } ∩ { ω | P'.σ ω ≤ t }) ∩
                      { ω | (Φ.proc p.1 p.2 i j).σ ω ≤ t }) ∪
                    (({ ω | P'.α ω = p.1 ∧ P'.V ω = p.2 }ᶜ ∩ { ω | P'.σ ω ≤ t })) := by
                  ext ω
                  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Qσ]
                  by_cases hp : P'.α ω = p.1 ∧ P'.V ω = p.2
                  · simp only [hp, ite_true, true_and, not_true_eq_false, false_and, or_false]
                    constructor
                    · intro h; exact ⟨le_trans (P'.time_subset ω _ (hmem_V ω hp.2)).2 h, h⟩
                    · exact And.right
                  · simp [hp]
                rw [heq]
                refine MeasurableSet.union (m := FH.ℱ.sigma t) ?_ ?_
                · exact MeasurableSet.inter (m := FH.ℱ.sigma t) (P'.measurable_pair p.1 p.2 t)
                    ((Φ.proc p.1 p.2 i j).hσ.2 t)
                · exact (MeasurableSet.compl (m := FH.ℱ.stoppedSigma P'.σ P'.hσ)
                    (P'.measurable_pair p.1 p.2)) t
              let Q : ConstraintProcess M FH J :=
                { σ := Qσ
                  hσ := hQσ_stop
                  σ_mem := fun ω => by
                    simp only [Qσ]; split_ifs with hp
                    · exact (P'.time_subset ω _ (hmem_V ω hp.2)).1
                    · exact P'.σ_mem ω
                  α := fun ω => if P'.α ω = p.1 ∧ P'.V ω = p.2 then (Φ.proc p.1 p.2 i j).α ω else M.killer
                  V := fun ω => if P'.α ω = p.1 ∧ P'.V ω = p.2 then (Φ.proc p.1 p.2 i j).V ω else SpaceTimeRect.empty
                  countable_range := by
                    refine ((Φ.proc p.1 p.2 i j).countable_range.union
                      (Set.countable_singleton (M.killer, SpaceTimeRect.empty))).mono ?_
                    rintro _ ⟨ω, rfl⟩
                    dsimp only
                    split_ifs
                    · exact Or.inl ⟨ω, rfl⟩
                    · exact Or.inr rfl
                  measurable_pair := fun b w t => by
                    have heq : { ω | (if P'.α ω = p.1 ∧ P'.V ω = p.2 then (Φ.proc p.1 p.2 i j).α ω else M.killer) = b ∧
                                     (if P'.α ω = p.1 ∧ P'.V ω = p.2 then (Φ.proc p.1 p.2 i j).V ω else SpaceTimeRect.empty) = w } ∩
                               { ω | Qσ ω ≤ t } =
                        (({ ω | P'.α ω = p.1 ∧ P'.V ω = p.2 } ∩ { ω | P'.σ ω ≤ t }) ∩
                          ({ ω | (Φ.proc p.1 p.2 i j).α ω = b ∧ (Φ.proc p.1 p.2 i j).V ω = w } ∩
                           { ω | (Φ.proc p.1 p.2 i j).σ ω ≤ t })) ∪
                        (if M.killer = b ∧ SpaceTimeRect.empty = w then
                          { ω | P'.α ω = p.1 ∧ P'.V ω = p.2 }ᶜ ∩ { ω | P'.σ ω ≤ t }
                         else ∅) := by
                      ext ω
                      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Qσ]
                      by_cases hp : P'.α ω = p.1 ∧ P'.V ω = p.2
                      · simp only [hp, ite_true, true_and]
                        constructor
                        · rintro ⟨hbw, hle⟩
                          left
                          exact ⟨le_trans (P'.time_subset ω _ (hmem_V ω hp.2)).2 hle, hbw, hle⟩
                        · rintro (⟨_, hbw, hle⟩ | h2)
                          · exact ⟨hbw, hle⟩
                          · split_ifs at h2 with hkw
                            · exact absurd hp h2.1
                            · exact False.elim h2
                      · simp only [hp, ite_false, false_and, false_or]
                        split_ifs with hkw
                        · simp [hkw, hp]
                        · simp [hkw]
                    rw [heq]
                    refine MeasurableSet.union (m := FH.ℱ.sigma t) ?_ ?_
                    · exact MeasurableSet.inter (m := FH.ℱ.sigma t) (P'.measurable_pair p.1 p.2 t)
                        ((Φ.proc p.1 p.2 i j).measurable_pair b w t)
                    · split_ifs
                      · exact (MeasurableSet.compl (m := FH.ℱ.stoppedSigma P'.σ P'.hσ)
                          (P'.measurable_pair p.1 p.2)) t
                      · exact @MeasurableSet.empty _ (FH.ℱ.sigma t)
                  time_subset := fun ω t ht => by
                    simp only [Qσ]
                    split_ifs at ht with hp
                    · simp only [hp]
                      have h1 := (Φ.proc p.1 p.2 i j).time_subset ω t ht
                      have h2 : t ∈ (P'.V ω).timeProj := hp.2.symm ▸ h1.1
                      exact ⟨(P'.time_subset ω t h2).1, h1.2⟩
                    · simp [SpaceTimeRect.empty_timeProj] at ht }
              have hQb0 : ∀ ω, M.bENN (Q.α ω) = 0 := by
                intro ω; simp only [Q]
                split_ifs
                · exact le_antisymm (hc0 ▸ Φ.b_le_c p.1 p.2 i j ω) bot_le
                · simp
              filter_upwards [hStrong.ae_zero_of_bound_zero hM hu0 hJu Q hQb0] with ω hω _ hp
              simp only [Q, hp] at hω
              exact hω
            · exact Filter.Eventually.of_forall fun _ h => absurd h hc0
          filter_upwards [hae_g, hae_zero] with ω hg hz
          simp only [ConstraintTree.trunc, hne, dite_true, ConstraintTree.eval, liftFinLeaf]
          change M'.gInd (P'.α ω) (P'.V ω) (Φ.map (FH.H.η ω)) / cStar ω ≤
            ∑ i : Fin nMax,
              (if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0) *
              ∏ j : Fin kMax,
                M.gInd ((Φ.liftLeafProc P' F hF i.1 j.1).α ω) ((Φ.liftLeafProc P' F hF i.1 j.1).V ω) (FH.H.η ω) /
                  cBar i j ω
          by_cases hmg : M'.g (P'.α ω) (P'.V ω) (Φ.map (FH.H.η ω))
          · obtain ⟨i₀, hi₀⟩ := hg (P'.α ω, P'.V ω) (Finset.mem_coe.mpr (hF ω)) hmg
            have hn_le : Φ.n (P'.α ω) (P'.V ω) ≤ nMax := Finset.le_sup (f := fun p => Φ.n p.1 p.2) (hF ω)
            let iFin : Fin nMax := ⟨i₀.1, lt_of_lt_of_le i₀.2 hn_le⟩
            have hterm_le : M'.gInd (P'.α ω) (P'.V ω) (Φ.map (FH.H.η ω)) / cStar ω ≤
                (if iFin.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar iFin j ω) / cStar ω else 0) *
                ∏ j : Fin kMax,
                  M.gInd ((Φ.liftLeafProc P' F hF iFin.1 j.1).α ω) ((Φ.liftLeafProc P' F hF iFin.1 j.1).V ω) (FH.H.η ω) /
                    cBar iFin j ω := by
              have hci₀_pos : ∀ j : Fin (Φ.k (P'.α ω) (P'.V ω) i₀), Φ.c (P'.α ω) (P'.V ω) i₀ j ≠ 0 := by
                intro j hc0
                exact hz (P'.α ω, P'.V ω) (Finset.mem_coe.mpr (hF ω)) i₀ j hc0 ⟨rfl, rfl⟩ (hi₀ j)
              have hcBar_pos : ∀ j : Fin kMax, cBar iFin j ω ≠ 0 := by
                intro j
                simp only [cBar, iFin, i₀.2, dite_true]
                split_ifs with hj
                · exact hci₀_pos ⟨j.1, hj⟩
                · exact one_ne_zero
              have hcBar_ne_top : ∀ j : Fin kMax, cBar iFin j ω ≠ ⊤ := by
                intro j
                simp only [cBar, iFin, i₀.2, dite_true]
                split_ifs with hj
                · exact Φ.c_ne_top (P'.α ω) (P'.V ω) i₀ ⟨j.1, hj⟩
                · exact ENNReal.one_ne_top
              have hg_one : ∀ j : Fin kMax,
                  M.gInd ((Φ.liftLeafProc P' F hF iFin.1 j.1).α ω) ((Φ.liftLeafProc P' F hF iFin.1 j.1).V ω) (FH.H.η ω) = 1 := by
                intro j
                simp only [liftLeafProc, iFin, i₀.2, dite_true]
                split_ifs with hj
                · simp [ConstraintMedium.gInd, hi₀ ⟨j.1, hj⟩]
                · simp
              simp only [ConstraintMedium.gInd, hmg, ite_true, iFin, i₀.2]
              have hprod_inv : (∏ j : Fin kMax, (1 : ℝ≥0∞) / cBar iFin j ω) = (∏ j : Fin kMax, cBar iFin j ω)⁻¹ := by
                simp_rw [one_div]
                exact (ENNReal.prod_inv_distrib fun j _ _ _ _ => Or.inl (hcBar_pos j)).symm
              have hprod_ne_zero : (∏ j : Fin kMax, cBar iFin j ω) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun j _ => hcBar_pos j
              have hprod_ne_top : (∏ j : Fin kMax, cBar iFin j ω) ≠ ⊤ :=
                ENNReal.prod_ne_top fun j _ => hcBar_ne_top j
              have hrhs : ((∏ j : Fin kMax, cBar iFin j ω) / cStar ω) *
                  ∏ j : Fin kMax,
                    M.gInd ((Φ.liftLeafProc P' F hF i₀.1 j.1).α ω) ((Φ.liftLeafProc P' F hF i₀.1 j.1).V ω) (FH.H.η ω) /
                      cBar iFin j ω = 1 / cStar ω := by
                have hconv : (∏ j : Fin kMax,
                    M.gInd ((Φ.liftLeafProc P' F hF i₀.1 j.1).α ω) ((Φ.liftLeafProc P' F hF i₀.1 j.1).V ω) (FH.H.η ω) /
                      cBar iFin j ω) = (∏ j : Fin kMax, cBar iFin j ω)⁻¹ := by
                  rw [← hprod_inv]
                  refine Finset.prod_congr rfl fun j _ => ?_
                  rw [hg_one j]
                rw [hconv, div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hprod_ne_zero hprod_ne_top, one_mul, one_div]
              exact le_of_eq hrhs.symm
            exact le_trans hterm_le (Finset.single_le_sum (f := fun i : Fin nMax =>
              (if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0) *
              ∏ j : Fin kMax,
                M.gInd ((Φ.liftLeafProc P' F hF i.1 j.1).α ω) ((Φ.liftLeafProc P' F hF i.1 j.1).V ω) (FH.H.η ω) /
                  cBar i j ω) (fun _ _ => bot_le) (Finset.mem_univ iFin))
          · simp [ConstraintMedium.gInd, hmg]
      · have hemp : IsEmpty FH.H.Ω := ⟨fun ω => hne ⟨(P.α ω, P.V ω), ⟨ω, rfl⟩⟩⟩
        refine ⟨.branch P.σ P.hσ P.V 0 Fin.elim0 Fin.elim0 (fun i => i.elim0), ?_, ?_, ?_, ?_⟩
        · exact ⟨fun ω => hemp.elim ω, fun ω => hemp.elim ω, fun i => i.elim0,
            fun ω => hemp.elim ω, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        · intro ω; exact hemp.elim ω
        · intro ω; exact hemp.elim ω
        · exact Filter.Eventually.of_forall fun ω => hemp.elim ω
    | branch σ hσ env m w k sub ih =>
      rcases hT with ⟨hσ_mem, henv, hw_meas, hw_sum, hsub_val, hsub_σ, hsub_env, hsub_disj⟩
      choose sub' hsub'_val hsub'_σ hsub'_env hsub'_ae using fun i j => ih i j (hsub_val i j)
      refine ⟨.branch σ hσ env m w k sub', ?_, fun _ => rfl, fun _ => subset_rfl, ?_⟩
      · refine ⟨hσ_mem, henv, hw_meas, hw_sum, hsub'_val, ?_, ?_, ?_⟩
        · intro i j ω; rw [hsub'_σ i j ω]; exact hsub_σ i j ω
        · intro i j ω; exact (hsub'_env i j ω).trans (hsub_env i j ω)
        · intro i ω j₁ j₂ hne
          exact (hsub_disj i ω hne).mono (hsub'_env i j₁ ω) (hsub'_env i j₂ ω)
      · have hall : ∀ᵐ ω ∂FH.H.μ, ∀ (i : Fin m) (j : Fin (k i)),
            ((sub i j).trunc N).eval ω ≤ (sub' i j).eval ω := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hsub'_ae i j
        filter_upwards [hall] with ω hω
        simp only [ConstraintTree.trunc, ConstraintTree.eval]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun j _ => hω i j) bot_le
  -- Step 2: For each fixed N, bound `∫⁻ ω in E, ∏ l, ((TStar l).trunc N).eval ω ≤ μ E`.
  have hN_bound : ∀ N : ℕ,
      ∫⁻ ω in E, (∏ l : Fin L, ((TStar l).trunc N).eval ω) ∂FH.H.μ ≤ FH.H.μ E := by
    intro N
    choose T' hT'_val hT'_σ hT'_env hT'_ae using fun l => hlift_trunc (TStar l) N (hTStar_val l)
    have hae_prod : (fun ω => ∏ l : Fin L, ((TStar l).trunc N).eval ω)
        ≤ᵐ[FH.H.μ.restrict E] (fun ω => ∏ l : Fin L, (T' l).eval ω) := by
      have hall : ∀ᵐ ω ∂FH.H.μ, ∀ l : Fin L, ((TStar l).trunc N).eval ω ≤ (T' l).eval ω :=
        ae_all_iff.mpr hT'_ae
      filter_upwards [ae_restrict_of_ae hall] with ω hω
      exact Finset.prod_le_prod fun l _ => hω l
    calc ∫⁻ ω in E, (∏ l : Fin L, ((TStar l).trunc N).eval ω) ∂FH.H.μ
        ≤ ∫⁻ ω in E, (∏ l : Fin L, (T' l).eval ω) ∂FH.H.μ := lintegral_mono_ae hae_prod
      _ ≤ FH.H.μ E := hStrong J u hu0 hJu T' hT'_val
          (fun ω l₁ l₂ hne => (hTStar_disj ω hne).mono (hT'_env l₁ ω) (hT'_env l₂ ω)) E hE
  -- Step 3: Pass to the supremum over N using Monotone Convergence (`lintegral_iSup`).
  have hmeas_N : ∀ N : ℕ, Measurable (fun ω => ∏ l : Fin L, ((TStar l).trunc N).eval ω) := fun N =>
    Finset.measurable_prod Finset.univ fun l _ =>
      ConstraintTree.measurable_eval hM' ((TStar l).trunc_valid (hTStar_val l) N)
  have hmono_N : Monotone (fun N ω => ∏ l : Fin L, ((TStar l).trunc N).eval ω) := by
    intro N₁ N₂ hle ω
    exact Finset.prod_le_prod fun l _ => (TStar l).trunc_eval_mono hle ω
  have hsup_eq : (fun ω => ∏ l : Fin L, (TStar l).eval ω) =
      fun ω => ⨆ N : ℕ, ∏ l : Fin L, ((TStar l).trunc N).eval ω := by
    funext ω
    symm
    apply le_antisymm
    · refine iSup_le fun N => ?_
      choose Nl hNl using fun l => (TStar l).trunc_eval_eventually_eq ω
      let Nmax := max N ((Finset.univ : Finset (Fin L)).sup Nl)
      calc ∏ l : Fin L, ((TStar l).trunc N).eval ω
          ≤ ∏ l : Fin L, ((TStar l).trunc Nmax).eval ω :=
            Finset.prod_le_prod fun l _ => (TStar l).trunc_eval_mono (le_max_left _ _) ω
        _ = ∏ l : Fin L, (TStar l).eval ω :=
            Finset.prod_congr rfl fun l _ =>
              hNl l Nmax (le_trans (Finset.le_sup (Finset.mem_univ l)) (le_max_right _ _))
    · choose Nl hNl using fun l => (TStar l).trunc_eval_eventually_eq ω
      let N₀ := (Finset.univ : Finset (Fin L)).sup Nl
      have heq : ∏ l : Fin L, (TStar l).eval ω = ∏ l : Fin L, ((TStar l).trunc N₀).eval ω :=
        Finset.prod_congr rfl fun l _ => (hNl l N₀ (Finset.le_sup (Finset.mem_univ l))).symm
      rw [heq]
      exact le_iSup (fun N => ∏ l : Fin L, ((TStar l).trunc N).eval ω) N₀
  rw [hsup_eq, lintegral_iSup hmeas_N hmono_N]
  exact iSup_le hN_bound

end CanonicalSimMap


/-! ### Definition 7.15 (Injective Canonical Simulation) & Example 7.14 -/

/-- **Definition 7.15 (Injective canonical simulation, p. 69):**
A canonical simulation with `map = id`, adding extra condition types to a medium `M` while
leaving the underlying histories unchanged. -/
abbrev InjectiveCanonicalSim {S : Type*} (M M' : ConstraintMedium S) (FH : FilteredHistory S) :=
  { Φ : CanonicalSimMap M M' FH // Φ.map = id }

/-! ### Elementary Binomial Tail Recurrence, Bernoulli & Chebyshev Bounds (for Prop 7.17) -/

/-- Recursive expectation operator `E[f(X)]` for `X ~ Binomial(m, p)`. -/
def binomExpect (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => p * binomExpect p m (fun r => f (r + 1)) + (1 - p) * binomExpect p m f

/-- Upper tail `P(Bin(m, p) ≥ k)` defined by exact Pascal recursion. -/
def binomTailUpper (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => p * binomTailUpper p m k + (1 - p) * binomTailUpper p m (k + 1)

/-- Lower tail `P(Bin(m, p) ≤ k)` defined by exact Pascal recursion. -/
def binomTailLower (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, 0 => (1 - p) * binomTailLower p m 0
  | m + 1, k + 1 => p * binomTailLower p m k + (1 - p) * binomTailLower p m (k + 1)

theorem binomExpect_const (p : ℝ) (m : ℕ) (c : ℝ) :
    binomExpect p m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [binomExpect, ih]; ring

theorem binomExpect_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    binomExpect p m (fun r => f r + g r) = binomExpect p m f + binomExpect p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [binomExpect, ih]
    ring

theorem binomExpect_mul_left (p : ℝ) (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    binomExpect p m (fun r => c * f r) = c * binomExpect p m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [binomExpect, ih]
    ring

theorem binomExpect_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) {f g : ℕ → ℝ}
    (hfg : ∀ r, f r ≤ g r) : binomExpect p m f ≤ binomExpect p m g := by
  induction m generalizing f g with
  | zero => exact hfg 0
  | succ m ih =>
    simp only [binomExpect]
    have h1 := ih (fun r => hfg (r + 1))
    have h2 := ih hfg
    nlinarith

theorem binomTailUpper_eq_expect (p : ℝ) (m k : ℕ) :
    binomTailUpper p m k = binomExpect p m (fun r => if k ≤ r then 1 else 0) := by
  induction m generalizing k with
  | zero => cases k <;> simp [binomTailUpper, binomExpect]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [binomTailUpper, Nat.zero_le, ite_true, binomExpect_const]
    | succ k =>
      simp only [binomTailUpper, binomExpect, ih k, ih (k + 1), Nat.succ_le_succ_iff]

theorem binomTailLower_eq_expect (p : ℝ) (m k : ℕ) :
    binomTailLower p m k = binomExpect p m (fun r => if r ≤ k then 1 else 0) := by
  induction m generalizing k with
  | zero => simp [binomTailLower, binomExpect]
  | succ m ih =>
    cases k with
    | zero =>
      have h0 : binomExpect p m (fun r => if r + 1 ≤ 0 then (1 : ℝ) else 0) = 0 := by
        simpa using binomExpect_const p m 0
      simp only [binomTailLower, binomExpect, h0, ih 0, mul_zero, zero_add]
    | succ k =>
      simp only [binomTailLower, binomExpect, ih k, ih (k + 1), Nat.succ_le_succ_iff]

theorem binomTailUpper_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    0 ≤ binomTailUpper p m k := by
  calc (0 : ℝ) = binomExpect p m (fun _ => 0) := (binomExpect_const p m 0).symm
    _ ≤ binomExpect p m (fun r => if k ≤ r then 1 else 0) :=
        binomExpect_mono hp0 hp1 m fun r => by split_ifs <;> norm_num
    _ = binomTailUpper p m k := (binomTailUpper_eq_expect p m k).symm

theorem binomTailUpper_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    binomTailUpper p m k ≤ 1 := by
  calc binomTailUpper p m k = binomExpect p m (fun r => if k ≤ r then 1 else 0) :=
        binomTailUpper_eq_expect p m k
    _ ≤ binomExpect p m (fun _ => 1) :=
        binomExpect_mono hp0 hp1 m fun r => by split_ifs <;> norm_num
    _ = 1 := binomExpect_const p m 1

theorem binomTailUpper_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    binomTailUpper p m (k + 1) ≤ binomTailUpper p m k := by
  rw [binomTailUpper_eq_expect, binomTailUpper_eq_expect]
  exact binomExpect_mono hp0 hp1 m fun r => by
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl

theorem binomTailLower_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    0 ≤ binomTailLower p m k := by
  calc (0 : ℝ) = binomExpect p m (fun _ => 0) := (binomExpect_const p m 0).symm
    _ ≤ binomExpect p m (fun r => if r ≤ k then 1 else 0) :=
        binomExpect_mono hp0 hp1 m fun r => by split_ifs <;> norm_num
    _ = binomTailLower p m k := (binomTailLower_eq_expect p m k).symm

theorem binomTailLower_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    binomTailLower p m k ≤ 1 := by
  calc binomTailLower p m k = binomExpect p m (fun r => if r ≤ k then 1 else 0) :=
        binomTailLower_eq_expect p m k
    _ ≤ binomExpect p m (fun _ => 1) :=
        binomExpect_mono hp0 hp1 m fun r => by split_ifs <;> norm_num
    _ = 1 := binomExpect_const p m 1

theorem binomTailLower_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    binomTailLower p m k ≤ binomTailLower p m (k + 1) := by
  rw [binomTailLower_eq_expect, binomTailLower_eq_expect]
  exact binomExpect_mono hp0 hp1 m fun r => by
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl

theorem binomExpect_id (p : ℝ) (m : ℕ) :
    binomExpect p m (fun r => (r : ℝ)) = (m : ℝ) * p := by
  induction m with
  | zero => simp [binomExpect]
  | succ m ih =>
    simp only [binomExpect, Nat.cast_add, Nat.cast_one]
    rw [binomExpect_add, binomExpect_const, ih]
    ring

theorem binomExpect_var (p : ℝ) (m : ℕ) :
    binomExpect p m (fun r => ((r : ℝ) - (m : ℝ) * p) ^ 2) = (m : ℝ) * p * (1 - p) := by
  induction m with
  | zero => simp [binomExpect]
  | succ m ih =>
    simp only [binomExpect, Nat.cast_add, Nat.cast_one]
    have h1 : (fun r : ℕ => ((r : ℝ) + 1 - ((m : ℝ) + 1) * p) ^ 2) =
        fun r : ℕ => (((r : ℝ) - (m : ℝ) * p) ^ 2 + 2 * (1 - p) * ((r : ℝ) - (m : ℝ) * p)) + (1 - p) ^ 2 := by
      funext r; ring
    have h2 : (fun r : ℕ => ((r : ℝ) - ((m : ℝ) + 1) * p) ^ 2) =
        fun r : ℕ => (((r : ℝ) - (m : ℝ) * p) ^ 2 + (-2 * p) * ((r : ℝ) - (m : ℝ) * p)) + p ^ 2 := by
      funext r; ring
    have hmean0 : binomExpect p m (fun r => (r : ℝ) - (m : ℝ) * p) = 0 := by
      have hsub : (fun r : ℕ => (r : ℝ) - (m : ℝ) * p) = fun r : ℕ => (r : ℝ) + (-(m : ℝ) * p) := by
        funext r; ring
      rw [hsub, binomExpect_add, binomExpect_id, binomExpect_const]
      ring
    rw [h1, h2, binomExpect_add, binomExpect_add, binomExpect_add, binomExpect_add,
      binomExpect_mul_left, binomExpect_mul_left, binomExpect_const, binomExpect_const, ih, hmean0]
    ring

/-- Bernoulli upper bound for `k = 1`: `P(Bin(m, p) ≥ 1) ≤ m * p` (special case of Prop 7.17). -/
theorem binomTailUpper_one_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    binomTailUpper p m 1 ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp [binomTailUpper]
  | succ m ih =>
    simp only [binomTailUpper, Nat.cast_add, Nat.cast_one]
    have hnonneg : 0 ≤ binomTailUpper p m 1 := binomTailUpper_nonneg hp0 hp1 m 1
    nlinarith

/-- Chebyshev upper tail bound: for `m * p < k`, `P(Bin(m, p) ≥ k) ≤ m * p / (k - m * p)^2`. -/
theorem binomTailUpper_le_chebyshev {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m k : ℕ}
    (hk : (m : ℝ) * p < (k : ℝ)) :
    binomTailUpper p m k ≤ (m : ℝ) * p / ((k : ℝ) - (m : ℝ) * p) ^ 2 := by
  have hpos : 0 < ((k : ℝ) - (m : ℝ) * p) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hpos, mul_comm]
  have hstep : ((k : ℝ) - (m : ℝ) * p) ^ 2 * binomTailUpper p m k ≤ (m : ℝ) * p * (1 - p) := by
    rw [binomTailUpper_eq_expect, ← binomExpect_mul_left, ← binomExpect_var p m]
    refine binomExpect_mono hp0 hp1 m fun r => ?_
    split_ifs with hkr
    · rw [mul_one]
      have hr : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      nlinarith
    · rw [mul_zero]; exact sq_nonneg _
  have hvar : (m : ℝ) * p * (1 - p) ≤ (m : ℝ) * p := by
    have hmp : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hp0
    nlinarith
  exact le_trans hstep hvar

/-- Chebyshev lower tail bound: for `k < m * p`, `P(Bin(m, p) ≤ k) ≤ m * p / (m * p - k)^2`. -/
theorem binomTailLower_le_chebyshev {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m k : ℕ}
    (hk : (k : ℝ) < (m : ℝ) * p) :
    binomTailLower p m k ≤ (m : ℝ) * p / ((m : ℝ) * p - (k : ℝ)) ^ 2 := by
  have hpos : 0 < ((m : ℝ) * p - (k : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hpos, mul_comm]
  have hstep : ((m : ℝ) * p - (k : ℝ)) ^ 2 * binomTailLower p m k ≤ (m : ℝ) * p * (1 - p) := by
    rw [binomTailLower_eq_expect, ← binomExpect_mul_left, ← binomExpect_var p m]
    refine binomExpect_mono hp0 hp1 m fun r => ?_
    split_ifs with hrk
    · rw [mul_one]
      have hr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      nlinarith
    · rw [mul_zero]; exact sq_nonneg _
  have hvar : (m : ℝ) * p * (1 - p) ≤ (m : ℝ) * p := by
    have hmp : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hp0
    nlinarith
  exact le_trans hstep hvar

/-! ### Definition 7.4 (Local State Subset Functions) and Rate/Probability Ratios -/

/-- A local state subset function `K : S³ → Finset S` forbidding staying in `r₀` (eq. (7.10)). -/
structure LocalSubsetFn (S : Type*) where
  fn : S × S × S → Finset S
  not_self : ∀ r : S × S × S, r.2.1 ∉ fn r

/-- `P(E, r) = ∑_{q ∈ E} P(q, r)` (Definition 7.4). -/
def probSet {S : Type*} [Fintype S] (P : TransitionMatrix S) (E : Finset S)
    (r : S × S × S) : ℝ :=
  ∑ q ∈ E, P.prob q r

/-- `R(E, r) = ∑_{q ∈ E} R(q, r)` (Definition 7.4). -/
def rateSet {S : Type*} [Fintype S] (R : RateMatrix S) (E : Finset S)
    (r : S × S × S) : ℝ :=
  ∑ q ∈ E, R.rate q r

theorem probSet_nonneg {S : Type*} [Fintype S] (P : TransitionMatrix S) (E : Finset S)
    (r : S × S × S) : 0 ≤ probSet P E r :=
  Finset.sum_nonneg fun s _ => P.nonneg s r

theorem probSet_le_one {S : Type*} [Fintype S] (P : TransitionMatrix S) (E : Finset S)
    (r : S × S × S) : probSet P E r ≤ 1 := by
  calc probSet P E r ≤ ∑ s : S, P.prob s r :=
        Finset.sum_le_univ_sum_of_nonneg (fun s => P.nonneg s r)
    _ = 1 := P.sum_one r

theorem probSet_mono {S : Type*} [Fintype S] (P : TransitionMatrix S) {E₁ E₂ : Finset S}
    (h : E₁ ⊆ E₂) (r : S × S × S) : probSet P E₁ r ≤ probSet P E₂ r :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun s _ _ => P.nonneg s r

theorem rateSet_nonneg {S : Type*} [Fintype S] (R : RateMatrix S) (E : Finset S)
    (r : S × S × S) : 0 ≤ rateSet R E r :=
  Finset.sum_nonneg fun s _ => R.nonneg s r

theorem rateSet_mono {S : Type*} [Fintype S] (R : RateMatrix S) {E₁ E₂ : Finset S}
    (h : E₁ ⊆ E₂) (r : S × S × S) : rateSet R E₁ r ≤ rateSet R E₂ r :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun s _ _ => R.nonneg s r

/-- Maximum conditional probability `c_P(K', K'') = ∨_r P(K''(r), r) / P(K'(r), r)`
(Definition 7.4, with `0 / 0 = 0`). -/
noncomputable def condMaxP {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K' K'' : LocalSubsetFn S) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun r =>
    probSet P (K''.fn r) r / probSet P (K'.fn r) r

/-- Maximum conditional probability `c_R(K', K'') = ∨_r R(K''(r), r) / R(K'(r), r)`
(Definition 7.4, with `0 / 0 = 0`). -/
noncomputable def condMaxR {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K' K'' : LocalSubsetFn S) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun r =>
    rateSet R (K''.fn r) r / rateSet R (K'.fn r) r

theorem condMaxP_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K' K'' : LocalSubsetFn S) :
    0 ≤ condMaxP P K' K'' := by
  let r₀ : S × S × S := (Classical.arbitrary S, Classical.arbitrary S, Classical.arbitrary S)
  exact le_trans (div_nonneg (probSet_nonneg P _ r₀) (probSet_nonneg P _ r₀))
    (Finset.le_sup' (f := fun r => probSet P (K''.fn r) r / probSet P (K'.fn r) r) (Finset.mem_univ r₀))

theorem condMaxP_le_one {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) {K' K'' : LocalSubsetFn S} (hSub : ∀ r, K''.fn r ⊆ K'.fn r) :
    condMaxP P K' K'' ≤ 1 := by
  refine Finset.sup'_le _ _ fun r _ => ?_
  by_cases h0 : probSet P (K'.fn r) r = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (probSet_nonneg P _ r) (Ne.symm h0))]
    exact probSet_mono P (hSub r) r

theorem probSet_le_condMaxP_mul {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) {K' K'' : LocalSubsetFn S} (hSub : ∀ r, K''.fn r ⊆ K'.fn r)
    (r : S × S × S) :
    probSet P (K''.fn r) r ≤ condMaxP P K' K'' * probSet P (K'.fn r) r := by
  by_cases h0 : probSet P (K'.fn r) r = 0
  · have hle : probSet P (K''.fn r) r ≤ 0 := h0 ▸ probSet_mono P (hSub r) r
    have hEq : probSet P (K''.fn r) r = 0 := le_antisymm hle (probSet_nonneg P _ r)
    simp [h0, hEq]
  · have hpos : 0 < probSet P (K'.fn r) r := lt_of_le_of_ne (probSet_nonneg P _ r) (Ne.symm h0)
    have hsup : probSet P (K''.fn r) r / probSet P (K'.fn r) r ≤ condMaxP P K' K'' :=
      Finset.le_sup' (f := fun r' => probSet P (K''.fn r') r' / probSet P (K'.fn r') r') (Finset.mem_univ r)
    exact (div_le_iff₀ hpos).mp hsup

theorem condMaxR_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K' K'' : LocalSubsetFn S) :
    0 ≤ condMaxR R K' K'' := by
  let r₀ : S × S × S := (Classical.arbitrary S, Classical.arbitrary S, Classical.arbitrary S)
  exact le_trans (div_nonneg (rateSet_nonneg R _ r₀) (rateSet_nonneg R _ r₀))
    (Finset.le_sup' (f := fun r => rateSet R (K''.fn r) r / rateSet R (K'.fn r) r) (Finset.mem_univ r₀))

theorem condMaxR_le_one {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) {K' K'' : LocalSubsetFn S} (hSub : ∀ r, K''.fn r ⊆ K'.fn r) :
    condMaxR R K' K'' ≤ 1 := by
  refine Finset.sup'_le _ _ fun r _ => ?_
  by_cases h0 : rateSet R (K'.fn r) r = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (rateSet_nonneg R _ r) (Ne.symm h0))]
    exact rateSet_mono R (hSub r) r

/-- Minimum and maximum transition probability into `K(r)` for a PCA. -/
noncomputable def minProbSet {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun r => probSet P (K.fn r) r

noncomputable def maxProbSet {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun r => probSet P (K.fn r) r

/-- Minimum and maximum transition rate `a_{-1}(K)` and `a_1(K)` (Definition 7.16). -/
noncomputable def rateLo {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun r => rateSet R (K.fn r) r

noncomputable def rateHi {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun r => rateSet R (K.fn r) r

theorem rateLo_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) : 0 ≤ rateLo R K :=
  Finset.le_inf' _ _ fun r _ => rateSet_nonneg R _ r

theorem rateHi_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) : 0 ≤ rateHi R K := by
  let r₀ : S × S × S := (Classical.arbitrary S, Classical.arbitrary S, Classical.arbitrary S)
  exact le_trans (rateSet_nonneg R _ r₀)
    (Finset.le_sup' (f := fun r => rateSet R (K.fn r) r) (Finset.mem_univ r₀))

theorem minProbSet_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) : 0 ≤ minProbSet P K :=
  Finset.le_inf' _ _ fun r _ => probSet_nonneg P _ r

theorem minProbSet_le_one {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) : minProbSet P K ≤ 1 := by
  let r₀ : S × S × S := (Classical.arbitrary S, Classical.arbitrary S, Classical.arbitrary S)
  exact le_trans (Finset.inf'_le (f := fun r => probSet P (K.fn r) r) (Finset.mem_univ r₀))
    (probSet_le_one P _ r₀)

theorem maxProbSet_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) : 0 ≤ maxProbSet P K := by
  let r₀ : S × S × S := (Classical.arbitrary S, Classical.arbitrary S, Classical.arbitrary S)
  exact le_trans (probSet_nonneg P _ r₀)
    (Finset.le_sup' (f := fun r => probSet P (K.fn r) r) (Finset.mem_univ r₀))

theorem maxProbSet_le_one {S : Type*} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) : maxProbSet P K ≤ 1 :=
  Finset.sup'_le _ _ fun r _ => probSet_le_one P _ r

/-- Exact scaling identity for the time-discretization `P_δ = R.toApproxTransitionMatrix δ`:
for every `K : LocalSubsetFn S` (which excludes `r₀`), `P_δ(K(r), r) = δ * R(K(r), r)`. -/
theorem probSet_toApprox {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateMatrix S) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ r, δ * R.totalRate r ≤ 1)
    (K : LocalSubsetFn S) (r : S × S × S) :
    probSet (R.toApproxTransitionMatrix δ hδ0 hδ) (K.fn r) r = δ * rateSet R (K.fn r) r := by
  unfold probSet rateSet RateMatrix.toApproxTransitionMatrix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hne : s ≠ r.2.1 := fun h => K.not_self r (h ▸ hs)
  simp [hne]

/-- Exact invariance of `c(K', K'')` under time-discretization `P_δ` for every `δ > 0`. -/
theorem condMaxP_toApprox_eq_condMaxR {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (R : RateMatrix S) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ∀ r, δ * R.totalRate r ≤ 1)
    (K' K'' : LocalSubsetFn S) :
    condMaxP (R.toApproxTransitionMatrix δ (le_of_lt hδ0) hδ) K' K'' = condMaxR R K' K'' := by
  unfold condMaxP condMaxR
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun r _ => ?_
  rw [probSet_toApprox, probSet_toApprox, mul_div_mul_left _ _ (ne_of_gt hδ0)]

theorem minProbSet_toApprox {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (R : RateMatrix S) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ r, δ * R.totalRate r ≤ 1)
    (K : LocalSubsetFn S) :
    minProbSet (R.toApproxTransitionMatrix δ hδ0 hδ) K = δ * rateLo R K := by
  unfold minProbSet rateLo
  have h1 : (Finset.univ.inf' Finset.univ_nonempty fun r =>
      probSet (R.toApproxTransitionMatrix δ hδ0 hδ) (K.fn r) r) =
      Finset.univ.inf' Finset.univ_nonempty fun r => δ * rateSet R (K.fn r) r :=
    Finset.inf'_congr Finset.univ_nonempty rfl fun r _ => probSet_toApprox R δ hδ0 hδ K r
  rw [h1]
  apply le_antisymm
  · obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r => rateSet R (K.fn r) r)
    rw [hr]
    exact Finset.inf'_le (f := fun r => δ * rateSet R (K.fn r) r) (Finset.mem_univ r)
  · refine Finset.le_inf' _ _ fun r _ => ?_
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le (f := fun r => rateSet R (K.fn r) r) (Finset.mem_univ r)) hδ0

theorem maxProbSet_toApprox {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (R : RateMatrix S) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ r, δ * R.totalRate r ≤ 1)
    (K : LocalSubsetFn S) :
    maxProbSet (R.toApproxTransitionMatrix δ hδ0 hδ) K = δ * rateHi R K := by
  unfold maxProbSet rateHi
  have h1 : (Finset.univ.sup' Finset.univ_nonempty fun r =>
      probSet (R.toApproxTransitionMatrix δ hδ0 hδ) (K.fn r) r) =
      Finset.univ.sup' Finset.univ_nonempty fun r => δ * rateSet R (K.fn r) r :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun r _ => probSet_toApprox R δ hδ0 hδ K r
  rw [h1]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ => ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun r => rateSet R (K.fn r) r) (Finset.mem_univ r)) hδ0
  · obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun r => rateSet R (K.fn r) r)
    rw [hr]
    exact Finset.le_sup' (f := fun r => δ * rateSet R (K.fn r) r) (Finset.mem_univ r)

/-! ### `PCA(P, B, T)` Continuous-Time Embedding and Unified Supermartingale Engine -/

/-- A trajectory of `PCA(P, B, T)` on `ℤ × [0, ∞)` with body size `B > 0`, step size `T > 0`,
and filtration `ℱ` (Definitions 2.14, 2.17, 4.13). -/
structure IsPCABTTrajectory {S : Type*} [Fintype S]
    (P : TransitionMatrix S) (B : ℕ) (T : ℝ) (FH : FilteredHistory S) : Prop where
  hB : 0 < B
  hT : 0 < T
  /-- Piecewise constant on `[kT, (k+1)T)` (Definition 2.3 & 4.12). -/
  piecewise_const : ∀ ω x (k : ℕ) (t : ℝ), (k : ℝ) * T ≤ t → t < ((k + 1 : ℕ) : ℝ) * T →
    FH.H.η ω x t = FH.H.η ω x ((k : ℝ) * T)
  /-- Adaptedness to filtration `ℱ` at grid times `k * T`. -/
  adapted : ∀ (x : ℤ) (k : ℕ) (s : S),
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) { ω | FH.H.η ω x ((k : ℝ) * T) = s }
  /-- Exact `PCA(P, B, T)` one-step cylinder conditional transition law (Definition 2.14). -/
  step_law : ∀ (k : ℕ) (X : Finset ℤ) (r : X → S × S × S) (s : X → S)
    (E : Set FH.H.Ω), @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) E →
    let nbhdEv : Set FH.H.Ω :=
      ⋂ x : X, { ω | (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
                       FH.H.η ω x.1 ((k : ℝ) * T),
                       FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T)) = r x }
    let nextEv : Set FH.H.Ω :=
      ⋂ x : X, { ω | FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T) = s x }
    FH.H.μ (nextEv ∩ (E ∩ nbhdEv)) =
      FH.H.μ (E ∩ nbhdEv) * ∏ x : X, ENNReal.ofReal (P.prob (s x) (r x))

namespace IsPCABTTrajectory

/-- Core one-step supermartingale inequality for `PCA(P, B, T)`:
for any finite set of sites `X`, any `ℱ_{kT}`-measurable event `A`, and any sitewise factors
`f x r s : ℝ≥0∞` satisfying `∑_s P(s, r) * f x r s ≤ bound x`, integrating `∏_{x ∈ X} f x`
over `A` is bounded by `μ(A) * ∏_{x ∈ X} bound x`. -/
theorem step_prod_lintegral_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) (k : ℕ)
    (X : Finset ℤ) (f : X → (S × S × S) → S → ℝ≥0∞) (bound : X → ℝ≥0∞)
    (hf : ∀ (x : X) (r : S × S × S), ∑ s : S, ENNReal.ofReal (P.prob s r) * f x r s ≤ bound x)
    (A : Set FH.H.Ω) (hA : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) A) :
    ∫⁻ ω in A, (∏ x : X, f x
      (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
       FH.H.η ω x.1 ((k : ℝ) * T),
       FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
      (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T))) ∂FH.H.μ ≤ FH.H.μ A * ∏ x : X, bound x := by
  let nbhdFn : FH.H.Ω → (X → S × S × S) := fun ω x =>
    (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
     FH.H.η ω x.1 ((k : ℝ) * T),
     FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
  let nextFn : FH.H.Ω → (X → S) := fun ω x => FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T)
  let nbhdEv : (X → S × S × S) → Set FH.H.Ω := fun r =>
    ⋂ x : X, { ω | nbhdFn ω x = r x }
  let nextEv : (X → S) → Set FH.H.Ω := fun s =>
    ⋂ x : X, { ω | nextFn ω x = s x }
  have hnbhd_meas : ∀ r, @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) (nbhdEv r) := by
    intro r
    refine MeasurableSet.iInter (m := FH.ℱ.sigma ((k : ℝ) * T)) fun x => ?_
    have heq : { ω | nbhdFn ω x = r x } =
        { ω | FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T) = (r x).1 } ∩
        { ω | FH.H.η ω x.1 ((k : ℝ) * T) = (r x).2.1 } ∩
        { ω | FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T) = (r x).2.2 } := by
      ext ω
      rcases hrx : r x with ⟨r1, r2, r3⟩
      simp [nbhdFn, and_assoc]
    rw [heq]
    exact MeasurableSet.inter (m := FH.ℱ.sigma ((k : ℝ) * T))
      (MeasurableSet.inter (m := FH.ℱ.sigma ((k : ℝ) * T))
        (hPCA.adapted _ k _) (hPCA.adapted _ k _))
      (hPCA.adapted _ k _)
  have hnext_meas : ∀ s, MeasurableSet (nextEv s) := by
    intro s
    refine MeasurableSet.iInter fun x => ?_
    exact FH.ℱ.le_ambient _ _ (hPCA.adapted x.1 (k + 1) (s x))
  have hA_amb : MeasurableSet A := FH.ℱ.le_ambient _ _ hA
  let cell : (X → S × S × S) → (X → S) → Set FH.H.Ω := fun r s => nextEv s ∩ (A ∩ nbhdEv r)
  have hcell_meas : ∀ r s, MeasurableSet (cell r s) := fun r s =>
    (hnext_meas s).inter (hA_amb.inter (FH.ℱ.le_ambient _ _ (hnbhd_meas r)))
  have hA_cov_r : A = ⋃ r ∈ (Finset.univ : Finset (X → S × S × S)), (A ∩ nbhdEv r) := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, Set.mem_inter_iff,
      nbhdEv, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨nbhdFn ω, h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hAn_cov_s : ∀ r : X → S × S × S,
      A ∩ nbhdEv r = ⋃ s ∈ (Finset.univ : Finset (X → S)), cell r s := by
    intro r; ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, cell, Set.mem_inter_iff,
      nextEv, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨nextFn ω, fun _ => rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hnbhd_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (X → S × S × S)))
      (fun r => A ∩ nbhdEv r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne; funext x
    exact (Set.mem_iInter.mp h1.2 x).symm.trans (Set.mem_iInter.mp h2.2 x)
  have hs_disj : ∀ r : X → S × S × S,
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (X → S))) (fun s => cell r s) := by
    intro r s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne; funext x
    exact (Set.mem_iInter.mp h1.1 x).symm.trans (Set.mem_iInter.mp h2.1 x)
  have hcell_int : ∀ (r : X → S × S × S) (s : X → S),
      ∫⁻ ω in cell r s, (∏ x : X, f x (nbhdFn ω x) (nextFn ω x)) ∂FH.H.μ =
        FH.H.μ (cell r s) * ∏ x : X, f x (r x) (s x) := by
    intro r s
    have hconst : Set.EqOn (fun ω => ∏ x : X, f x (nbhdFn ω x) (nextFn ω x))
        (fun _ => ∏ x : X, f x (r x) (s x)) (cell r s) := by
      intro ω hω
      refine Finset.prod_congr rfl fun x _ => ?_
      have hx1 : nbhdFn ω x = r x := Set.mem_iInter.mp hω.2.2 x
      have hx2 : nextFn ω x = s x := Set.mem_iInter.mp hω.1 x
      rw [hx1, hx2]
    rw [setLIntegral_congr_fun (hcell_meas r s) hconst, setLIntegral_const, mul_comm]
  calc ∫⁻ ω in A, (∏ x : X, f x (nbhdFn ω x) (nextFn ω x)) ∂FH.H.μ
      = ∫⁻ ω in ⋃ r ∈ (Finset.univ : Finset (X → S × S × S)), (A ∩ nbhdEv r),
          (∏ x : X, f x (nbhdFn ω x) (nextFn ω x)) ∂FH.H.μ := by rw [← hA_cov_r]
    _ = ∑ r : X → S × S × S,
          ∫⁻ ω in (A ∩ nbhdEv r), (∏ x : X, f x (nbhdFn ω x) (nextFn ω x)) ∂FH.H.μ :=
        lintegral_biUnion_finset hnbhd_disj
          (fun r _ => hA_amb.inter (FH.ℱ.le_ambient _ _ (hnbhd_meas r))) _
    _ = ∑ r : X → S × S × S, ∑ s : X → S,
          FH.H.μ (cell r s) * ∏ x : X, f x (r x) (s x) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hAn_cov_s r, lintegral_biUnion_finset (hs_disj r) (fun s _ => hcell_meas r s) _]
        exact Finset.sum_congr rfl fun s _ => hcell_int r s
    _ = ∑ r : X → S × S × S, FH.H.μ (A ∩ nbhdEv r) *
          ∑ s : X → S, ∏ x : X, (ENNReal.ofReal (P.prob (s x) (r x)) * f x (r x) (s x)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hlaw : FH.H.μ (cell r s) =
            FH.H.μ (A ∩ nbhdEv r) * ∏ x : X, ENNReal.ofReal (P.prob (s x) (r x)) :=
          hPCA.step_law k X r s A hA
        rw [hlaw, mul_assoc, ← Finset.prod_mul_distrib]
    _ = ∑ r : X → S × S × S, FH.H.μ (A ∩ nbhdEv r) *
          ∏ x : X, ∑ s : S, ENNReal.ofReal (P.prob s (r x)) * f x (r x) s := by
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        exact (Fintype.prod_sum fun x s => ENNReal.ofReal (P.prob s (r x)) * f x (r x) s).symm
    _ ≤ ∑ r : X → S × S × S, FH.H.μ (A ∩ nbhdEv r) * ∏ x : X, bound x := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun x _ => hf x (r x)) bot_le
    _ = (∑ r : X → S × S × S, FH.H.μ (A ∩ nbhdEv r)) * ∏ x : X, bound x := by
        rw [Finset.sum_mul]
    _ = FH.H.μ (⋃ r ∈ (Finset.univ : Finset (X → S × S × S)), (A ∩ nbhdEv r)) * ∏ x : X, bound x := by
        rw [measure_biUnion_finset hnbhd_disj
          (fun r _ => hA_amb.inter (FH.ℱ.le_ambient _ _ (hnbhd_meas r)))]
    _ = FH.H.μ A * ∏ x : X, bound x := by rw [← hA_cov_r]

/-- Helper: if `∫⁻ ω in A, G ω ∂μ ≤ μ A * C` for all `m`-measurable `A`, then
`∫⁻ ω, Z ω * G ω ∂μ ≤ ∫⁻ ω, Z ω * C ∂μ` for all `m`-measurable `Z : Ω → ℝ≥0∞`. -/
private theorem lintegral_mul_le_of_set_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hstep : ∀ A, @MeasurableSet Ω m A → ∫⁻ ω in A, G ω ∂μ ≤ μ A * C)
    (Z : Ω → ℝ≥0∞) (hZ : @Measurable Ω ℝ≥0∞ m _ Z) :
    ∫⁻ ω, Z ω * G ω ∂μ ≤ ∫⁻ ω, Z ω * C ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  have hsimp : ∀ (s : @SimpleFunc Ω m ℝ≥0∞),
      ∫⁻ ω, s ω * G ω ∂μ ≤ ∫⁻ ω, s ω * C ∂μ := by
    intro s
    let rng : Finset ℝ≥0∞ := @SimpleFunc.range Ω ℝ≥0∞ m s
    have hs_eq : ∀ ω, s ω = ∑ a ∈ rng, a * (s ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      rw [Finset.sum_eq_single (s ω)]
      · simp
      · intro b _ hne; simp [Set.indicator, hne.symm]
      · intro hnot; exact absurd (@SimpleFunc.mem_range_self Ω ℝ≥0∞ m s ω) hnot
    have hsG_eq : (fun ω => s ω * G ω) = fun ω =>
        ∑ a ∈ rng, a * (s ⁻¹' {a}).indicator G ω := by
      funext ω
      conv_lhs => rw [hs_eq ω]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : ω ∈ s ⁻¹' {a}
      · simp [h]
      · simp [h]
    have hsC_eq : (fun ω => s ω * C) = fun ω =>
        ∑ a ∈ rng, a * (s ⁻¹' {a}).indicator (fun _ => C) ω := by
      funext ω
      conv_lhs => rw [hs_eq ω]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : ω ∈ s ⁻¹' {a}
      · simp [h]
      · simp [h]
    have hsf_meas : ∀ a, @MeasurableSet Ω m (s ⁻¹' {a}) := fun a =>
      @SimpleFunc.measurableSet_fiber Ω ℝ≥0∞ m s a
    have htermG : ∀ a ∈ rng, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => a * (s ⁻¹' {a}).indicator G ω) :=
      fun a _ => measurable_const.mul (hG.indicator (hm _ (hsf_meas a)))
    have htermC : ∀ a ∈ rng, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => a * (s ⁻¹' {a}).indicator (fun _ => C) ω) :=
      fun a _ => measurable_const.mul (measurable_const.indicator (hm _ (hsf_meas a)))
    rw [hsG_eq, lintegral_finsetSum rng htermG]
    rw [hsC_eq, lintegral_finsetSum rng htermC]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [lintegral_const_mul _ (hG.indicator (hm _ (hsf_meas a))),
      lintegral_const_mul _ (measurable_const.indicator (hm _ (hsf_meas a))),
      lintegral_indicator (hm _ (hsf_meas a)),
      lintegral_indicator (hm _ (hsf_meas a)),
      setLIntegral_const, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hstep _ (hsf_meas a)) bot_le
  let app : ℕ → @SimpleFunc Ω m ℝ≥0∞ := @SimpleFunc.eapprox Ω m Z
  have hZ_sup : ∀ ω, Z ω = ⨆ n, app n ω := fun ω =>
    (@SimpleFunc.iSup_eapprox_apply Ω m Z hZ ω).symm
  have hZG_sup : (fun ω => Z ω * G ω) = fun ω => ⨆ n, app n ω * G ω := by
    funext ω; rw [hZ_sup ω, ENNReal.iSup_mul]
  have happ_meas : ∀ n, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => app n ω * G ω) := fun n =>
    ((@SimpleFunc.measurable Ω ℝ≥0∞ m _ (app n)).mono hm le_rfl).mul hG
  have happ_mono : Monotone (fun n ω => app n ω * G ω) := fun n₁ n₂ hle ω =>
    mul_le_mul_of_nonneg_right (@SimpleFunc.monotone_eapprox Ω m Z n₁ n₂ hle ω) bot_le
  rw [hZG_sup, lintegral_iSup happ_meas happ_mono]
  refine iSup_le fun n => le_trans (hsimp (app n)) ?_
  refine lintegral_mono fun ω => ?_
  rw [hZ_sup ω]
  exact mul_le_mul_of_nonneg_right (le_iSup (fun m => app m ω) n) bot_le

/-- Extending `step_prod_lintegral_le` to an arbitrary `ℱ_{kT}`-measurable nonnegative factor `Z`
via simple-function approximation (`eapprox`). -/
theorem step_mul_prod_lintegral_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) (k : ℕ)
    (X : Finset ℤ) (f : X → (S × S × S) → S → ℝ≥0∞) (bound : X → ℝ≥0∞)
    (hf : ∀ (x : X) (r : S × S × S), ∑ s : S, ENNReal.ofReal (P.prob s r) * f x r s ≤ bound x)
    (Z : FH.H.Ω → ℝ≥0∞) (hZ : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ Z) :
    ∫⁻ ω, Z ω * (∏ x : X, f x
      (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
       FH.H.η ω x.1 ((k : ℝ) * T),
       FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
      (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T))) ∂FH.H.μ
      ≤ ∫⁻ ω, Z ω * (∏ x : X, bound x) ∂FH.H.μ := by
  let G : FH.H.Ω → ℝ≥0∞ := fun ω => ∏ x : X, f x
    (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
     FH.H.η ω x.1 ((k : ℝ) * T),
     FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
    (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T))
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod Finset.univ fun x _ => ?_
    let idx : FH.H.Ω → (S × S × S) × S := fun ω =>
      ((FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
        FH.H.η ω x.1 ((k : ℝ) * T),
        FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T)),
       FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T))
    refine CanonicalSimMap.measurable_of_finPartition Finset.univ idx (fun _ => Finset.mem_univ _) ?_ (fun p => f x p.1 p.2)
    rintro ⟨⟨r1, r2, r3⟩, s⟩
    have heq : { ω | idx ω = ((r1, r2, r3), s) } =
        { ω | FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T) = r1 } ∩
        { ω | FH.H.η ω x.1 ((k : ℝ) * T) = r2 } ∩
        { ω | FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T) = r3 } ∩
        { ω | FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T) = s } := by
      ext ω; simp [idx, Prod.mk.injEq, and_assoc]
    rw [heq]
    exact (((FH.ℱ.le_ambient _ _ (hPCA.adapted _ k r1)).inter
      (FH.ℱ.le_ambient _ _ (hPCA.adapted _ k r2))).inter
      (FH.ℱ.le_ambient _ _ (hPCA.adapted _ k r3))).inter
      (FH.ℱ.le_ambient _ _ (hPCA.adapted _ (k + 1) s))
  exact lintegral_mul_le_of_set_le FH.H.μ G hG_meas (∏ x : X, bound x)
    (FH.ℱ.sigma ((k : ℝ) * T)) (FH.ℱ.le_ambient _)
    (fun A hA => hPCA.step_prod_lintegral_le k X f bound hf A hA) Z hZ

end IsPCABTTrajectory

/-! ### Unified `PCA(P, B, T)` Combined Medium & Supermartingale Proof (Props 7.6, 7.11, 7.12) -/

/-- Predicate that rectangle `V` is a grid-aligned single-site rectangle `{x} × (mT, nT]` with `m ≤ n`. -/
def IsGridSiteRect (T : ℝ) (V : SpaceTimeRect) (x : ℤ) (m n : ℕ) : Prop :=
  V = SpaceTimeRect.siteRect x ((m : ℝ) * T) ((n : ℝ) * T) ∧ m ≤ n

theorem IsGridSiteRect.unique {T : ℝ} (hT : 0 < T) {V : SpaceTimeRect}
    {x₁ x₂ : ℤ} {m₁ m₂ n₁ n₂ : ℕ}
    (h1 : IsGridSiteRect T V x₁ m₁ n₁) (h2 : IsGridSiteRect T V x₂ m₂ n₂) :
    x₁ = x₂ ∧ m₁ = m₂ ∧ n₁ = n₂ := by
  have heq : SpaceTimeRect.siteRect x₁ ((m₁ : ℝ) * T) ((n₁ : ℝ) * T) =
      SpaceTimeRect.siteRect x₂ ((m₂ : ℝ) * T) ((n₂ : ℝ) * T) := h1.1.symm.trans h2.1
  have hx : (x₁ : ℝ) = (x₂ : ℝ) := congrArg SpaceTimeRect.xLo heq
  have hm : (m₁ : ℝ) * T = (m₂ : ℝ) * T := congrArg SpaceTimeRect.tLo heq
  have hn : (n₁ : ℝ) * T = (n₂ : ℝ) * T := congrArg SpaceTimeRect.tHi heq
  refine ⟨by exact_mod_cast hx, ?_, ?_⟩
  · have hm' : (m₁ : ℝ) = (m₂ : ℝ) := mul_right_cancel₀ (ne_of_gt hT) hm
    exact_mod_cast hm'
  · have hn' : (n₁ : ℝ) = (n₂ : ℝ) := mul_right_cancel₀ (ne_of_gt hT) hn
    exact_mod_cast hn'

theorem IsGridSiteRect.step_mem_timeProj {T : ℝ} (hT : 0 < T) {V : SpaceTimeRect}
    {x : ℤ} {m n k : ℕ} (hV : IsGridSiteRect T V x m n) :
    (((k + 1 : ℕ) : ℝ) * T) ∈ V.timeProj ↔ m ≤ k ∧ k < n := by
  rw [hV.1, SpaceTimeRect.mem_siteRect_timeProj_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hT)
    have h2' : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := le_of_mul_le_mul_right h2 hT
    have h1n : m < k + 1 := by exact_mod_cast h1'
    have h2n : k + 1 ≤ n := by exact_mod_cast h2'
    omega
  · rintro ⟨h1, h2⟩
    have h1' : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < k + 1)
    have h2' : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
    exact ⟨mul_lt_mul_of_pos_right h1' hT, mul_le_mul_of_nonneg_right h2' (le_of_lt hT)⟩

/-- Neighborhood `(η(x - B, sT), η(x, sT), η(x + B, sT))` at discrete step `s`. -/
def nbhdAt {S : Type*} (B : ℕ) (T : ℝ) (η : History 0 S) (x : ℤ) (s : ℕ) : S × S × S :=
  (η (x - (B : ℤ)) ((s : ℝ) * T), η x ((s : ℝ) * T), η (x + (B : ℤ)) ((s : ℝ) * T))

/-- Whether site `x` jumps into `K(nbhd)` at transition `sT → (s + 1)T`. -/
def hitAt {S : Type*} (B : ℕ) (T : ℝ) (K : LocalSubsetFn S) (η : History 0 S) (x : ℤ) (s : ℕ) : Prop :=
  η x (((s + 1 : ℕ) : ℝ) * T) ∈ K.fn (nbhdAt B T η x s)

/-- Number of transitions `s ∈ [m, k)` where site `x` jumps into `K(nbhd)`. -/
noncomputable def hitCount {S : Type*} (B : ℕ) (T : ℝ) (K : LocalSubsetFn S)
    (η : History 0 S) (x : ℤ) (m k : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico m k).filter fun s => hitAt B T K η x s).card

theorem hitCount_of_le {S : Type*} (B : ℕ) (T : ℝ) (K : LocalSubsetFn S)
    (η : History 0 S) (x : ℤ) {m k : ℕ} (hkm : k ≤ m) :
    hitCount B T K η x m k = 0 := by
  classical
  simp [hitCount, Finset.Ico_eq_empty_of_le hkm]

theorem hitCount_succ {S : Type*} (B : ℕ) (T : ℝ) (K : LocalSubsetFn S)
    (η : History 0 S) (x : ℤ) {m k : ℕ} (hmk : m ≤ k) :
    hitCount B T K η x m (k + 1) =
      hitCount B T K η x m k + (by classical exact if hitAt B T K η x k then 1 else 0) := by
  classical
  have hIco : Finset.Ico m (k + 1) = insert k (Finset.Ico m k) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : k ∉ Finset.Ico m k := by simp
  simp only [hitCount, hIco, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · simp

/-- Status of the `(r + 1)`-th jump into `K'` during steps `[m, k)`:
- `none`: fewer than `r + 1` jumps into `K'` so far;
- `some true`: the `(r + 1)`-th jump into `K'` occurred and landed in `K''`;
- `some false`: the `(r + 1)`-th jump into `K'` occurred and landed in `K' \ K''`. -/
noncomputable def subsetHitStatus {S : Type*} (B : ℕ) (T : ℝ) (K' K'' : LocalSubsetFn S)
    (η : History 0 S) (x : ℤ) (m r : ℕ) : ℕ → Option Bool
  | 0 => none
  | k + 1 => by
    classical
    exact match subsetHitStatus B T K' K'' η x m r k with
      | some b => some b
      | none =>
        if m ≤ k ∧ hitAt B T K' η x k then
          if hitCount B T K' η x m k = r then
            some (decide (hitAt B T K'' η x k))
          else none
        else none

theorem subsetHitStatus_of_le {S : Type*} (B : ℕ) (T : ℝ) (K' K'' : LocalSubsetFn S)
    (η : History 0 S) (x : ℤ) {m r k : ℕ} (hkm : k ≤ m) :
    subsetHitStatus B T K' K'' η x m r k = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : ¬ (m ≤ k) := by omega
    simp [subsetHitStatus, ih (by omega), hlt]

/-- Combined condition types for `PCA(P, B, T)`:
- `killer`, `dummy` (eq. (7.6)),
- `subsetHit K' K'' hSub r` (Example 7.5 + Remark p. 63: `(r + 1)`-th hit of `K'` hits `K''`),
- `switchUpper K M k₀` (Prop 7.17 upper tail: `≥ k₀` `K`-switches in `M` steps),
- `switchLower K M k₀` (Prop 7.17 lower tail: `≤ k₀` `K`-switches in `M` steps). -/
inductive PCACombinedCond (S : Type*) where
  | killer : PCACombinedCond S
  | dummy : PCACombinedCond S
  | subsetHit (K' K'' : LocalSubsetFn S) (hSub : ∀ r, K''.fn r ⊆ K'.fn r) (r : ℕ) : PCACombinedCond S
  | switchUpper (K : LocalSubsetFn S) (M k₀ : ℕ) : PCACombinedCond S
  | switchLower (K : LocalSubsetFn S) (M k₀ : ℕ) : PCACombinedCond S

/-- The unified `PCA(P, B, T)` condition-based medium combining Example 7.5 (`subsetHit`)
and discrete Proposition 7.17 (`switchUpper`, `switchLower`). -/
noncomputable def pcaCombinedMedium {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (B : ℕ) (T : ℝ) (hT : 0 < T) : ConstraintMedium S where
  CondType := PCACombinedCond S
  killer := .killer
  dummy := .dummy
  g α V η :=
    match α with
    | .killer => False
    | .dummy => True
    | .subsetHit K' K'' _ r =>
      ∃ x m n, IsGridSiteRect T V x m n ∧ m < n ∧
        subsetHitStatus B T K' K'' η x m r n = some true
    | .switchUpper K M k₀ =>
      ∃ x m, IsGridSiteRect T V x m (m + M) ∧ 0 < M ∧
        k₀ ≤ hitCount B T K η x m (m + M)
    | .switchLower K M k₀ =>
      ∃ x m, IsGridSiteRect T V x m (m + M) ∧ 0 < M ∧
        hitCount B T K η x m (m + M) ≤ k₀
  b α :=
    match α with
    | .killer => 0
    | .dummy => 1
    | .subsetHit K' K'' _ _ => condMaxP P K' K''
    | .switchUpper K M k₀ => binomTailUpper (maxProbSet P K) M k₀
    | .switchLower K M k₀ => binomTailLower (minProbSet P K) M k₀
  b_nonneg α := by
    cases α with
    | killer => exact le_rfl
    | dummy => norm_num
    | subsetHit K' K'' _ _ => exact condMaxP_nonneg P K' K''
    | switchUpper K M k₀ => exact binomTailUpper_nonneg (maxProbSet_nonneg P K) (maxProbSet_le_one P K) M k₀
    | switchLower K M k₀ => exact binomTailLower_nonneg (minProbSet_nonneg P K) (minProbSet_le_one P K) M k₀
  b_le_one α := by
    cases α with
    | killer => norm_num
    | dummy => exact le_rfl
    | subsetHit K' K'' hSub _ => exact condMaxP_le_one P hSub
    | switchUpper K M k₀ => exact binomTailUpper_le_one (maxProbSet_nonneg P K) (maxProbSet_le_one P K) M k₀
    | switchLower K M k₀ => exact binomTailLower_le_one (minProbSet_nonneg P K) (minProbSet_le_one P K) M k₀
  g_killer _ _ := id
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty α V η hne hempty := by
    cases α with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | subsetHit K' K'' _ r =>
      rintro ⟨x, m, n, hV, hmn, _⟩
      have hmem : (x, ((n : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
        exact ⟨rfl, mul_lt_mul_of_pos_right hmn' hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | switchUpper K M k₀ =>
      rintro ⟨x, m, hV, hM, _⟩
      have hmem : (x, (((m + M : ℕ) : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (m : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + M)
        exact ⟨rfl, mul_lt_mul_of_pos_right hlt hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | switchLower K M k₀ =>
      rintro ⟨x, m, hV, hM, _⟩
      have hmem : (x, (((m + M : ℕ) : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (m : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + M)
        exact ⟨rfl, mul_lt_mul_of_pos_right hlt hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem

/-! ### Supermartingale Potential for `pcaCombinedMedium` -/

/-- Canonical decoder for a nonempty grid-aligned single-site rectangle `{x} × (mT, nT]` (`m < n`). -/
noncomputable def decodeGridRect (T : ℝ) (v : SpaceTimeRect) : Option (ℤ × ℕ × ℕ) := by
  classical
  exact if h : ∃ x m n, IsGridSiteRect T v x m n ∧ m < n then
    some (Classical.choose h,
          Classical.choose (Classical.choose_spec h),
          Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  else none

theorem decodeGridRect_eq_some_iff {T : ℝ} (hT : 0 < T) {v : SpaceTimeRect} {x : ℤ} {m n : ℕ} :
    decodeGridRect T v = some (x, m, n) ↔ IsGridSiteRect T v x m n ∧ m < n := by
  classical
  unfold decodeGridRect
  constructor
  · intro h
    by_cases hex : ∃ x' m' n', IsGridSiteRect T v x' m' n' ∧ m' < n'
    · simp only [hex, dite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hx, hm, hn⟩
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      rw [← hx, ← hm, ← hn]
      exact hspec
    · simp [hex] at h
  · rintro ⟨hV, hmn⟩
    have hex : ∃ x' m' n', IsGridSiteRect T v x' m' n' ∧ m' < n' := ⟨x, m, n, hV, hmn⟩
    simp only [hex, dite_true, Option.some.injEq, Prod.mk.injEq]
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    exact IsGridSiteRect.unique hT hspec.1 hV

theorem decodeGridRect_eq_none_iff {T : ℝ} (hT : 0 < T) {v : SpaceTimeRect} :
    decodeGridRect T v = none ↔ ∀ x m n, ¬ (IsGridSiteRect T v x m n ∧ m < n) := by
  constructor
  · intro h x m n hV
    have hsome := (decodeGridRect_eq_some_iff hT).mpr hV
    simp [h] at hsome
  · intro h
    cases hd : decodeGridRect T v with
    | none => rfl
    | some p => exact absurd ((decodeGridRect_eq_some_iff hT).mp hd) (h p.1 p.2.1 p.2.2)

/-- Step-`k` supermartingale potential for a single condition `(a, v, c)` of `pcaCombinedMedium`. -/
noncomputable def leafStateVal {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (B : ℕ) (T : ℝ)
    (a : PCACombinedCond S) (v : SpaceTimeRect) (c : ℝ≥0∞)
    (η : History 0 S) (k : ℕ) : ℝ≥0∞ :=
  match a with
  | .killer => 0
  | .dummy => 1 / c
  | .subsetHit K' K'' _ r =>
    match decodeGridRect T v with
    | none => 0
    | some (x, m, n) =>
      match subsetHitStatus B T K' K'' η x m r (min n k) with
      | some true => 1 / c
      | some false => 0
      | none => if n ≤ k then 0 else 1
  | .switchUpper K M k₀ =>
    match decodeGridRect T v with
    | none => 0
    | some (x, m, n) =>
      if n = m + M then
        let s := hitCount B T K η x m (min (m + M) k)
        let rem := (m + M) - max m k
        ENNReal.ofReal (binomTailUpper (maxProbSet P K) rem (k₀ - s)) / c
      else 0
  | .switchLower K M k₀ =>
    match decodeGridRect T v with
    | none => 0
    | some (x, m, n) =>
      if n = m + M then
        let s := hitCount B T K η x m (min (m + M) k)
        let rem := (m + M) - max m k
        if k₀ < s then 0 else ENNReal.ofReal (binomTailLower (minProbSet P K) rem (k₀ - s)) / c
      else 0

theorem leafStateVal_le_one_of_before {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T)
    {a : PCACombinedCond S} {v : SpaceTimeRect} {c : ℝ≥0∞}
    (hbc : (pcaCombinedMedium P B T hT).bENN a ≤ c) (η : History 0 S) {k : ℕ}
    (hbefore : ∀ t ∈ v.timeProj, (k : ℝ) * T ≤ t) :
    leafStateVal P B T a v c η k ≤ 1 := by
  have hdiv_le : ∀ x : ℝ≥0∞, x ≤ c → x / c ≤ 1 := by
    intro x hxc
    by_cases hc0 : c = 0
    · have hx0 : x = 0 := le_antisymm (hc0 ▸ hxc) bot_le
      simp [hx0, hc0]
    · by_cases hct : c = ⊤
      · simp [hct]
      · rw [ENNReal.div_le_iff hc0 hct, one_mul]; exact hxc
  have hkm_of_grid : ∀ {x : ℤ} {m n : ℕ}, IsGridSiteRect T v x m n → m < n → k ≤ m := by
    intro x m n hV hmn
    by_contra hgt
    push Not at hgt
    have hmid : ((m : ℝ) * T + min ((n : ℝ) * T) ((k : ℝ) * T)) / 2 ∈ v.timeProj := by
      rw [hV.1, SpaceTimeRect.mem_siteRect_timeProj_iff]
      have h1 : (m : ℝ) * T < (n : ℝ) * T := mul_lt_mul_of_pos_right (by exact_mod_cast hmn) hT
      have h2 : (m : ℝ) * T < (k : ℝ) * T := mul_lt_mul_of_pos_right (by exact_mod_cast hgt) hT
      have h3 : (m : ℝ) * T < min ((n : ℝ) * T) ((k : ℝ) * T) := lt_min h1 h2
      constructor
      · linarith
      · linarith [min_le_left ((n : ℝ) * T) ((k : ℝ) * T)]
    have hle := hbefore _ hmid
    have h2 : (m : ℝ) * T < (k : ℝ) * T := mul_lt_mul_of_pos_right (by exact_mod_cast hgt) hT
    linarith [min_le_right ((n : ℝ) * T) ((k : ℝ) * T)]
  cases a with
  | killer => simp [leafStateVal]
  | dummy =>
    simp only [leafStateVal]
    exact hdiv_le 1 (by simpa [pcaCombinedMedium, ConstraintMedium.bENN] using hbc)
  | subsetHit K' K'' hSub r =>
    simp only [leafStateVal]
    cases hd : decodeGridRect T v with
    | none => exact bot_le
    | some p =>
      rcases p with ⟨x, m, n⟩
      dsimp only
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      have hkm : k ≤ m := hkm_of_grid hV hmn
      rw [subsetHitStatus_of_le B T K' K'' η x (le_trans (min_le_right _ _) hkm)]
      split_ifs <;> simp
  | switchUpper K M k₀ =>
    simp only [leafStateVal]
    cases hd : decodeGridRect T v with
    | none => exact bot_le
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · simp only [hn, ite_true]
        have hkm : k ≤ m := hkm_of_grid hV hmn
        have hs0 : hitCount B T K η x m (min (m + M) k) = 0 :=
          hitCount_of_le B T K η x (le_trans (min_le_right _ _) hkm)
        have hrem : (m + M) - max m k = M := by rw [max_eq_left hkm]; omega
        rw [hs0, hrem, Nat.sub_zero]
        exact hdiv_le _ (by simpa [pcaCombinedMedium, ConstraintMedium.bENN] using hbc)
      · simp [hn]
  | switchLower K M k₀ =>
    simp only [leafStateVal]
    cases hd : decodeGridRect T v with
    | none => exact bot_le
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · simp only [hn, ite_true]
        have hkm : k ≤ m := hkm_of_grid hV hmn
        have hs0 : hitCount B T K η x m (min (m + M) k) = 0 :=
          hitCount_of_le B T K η x (le_trans (min_le_right _ _) hkm)
        have hrem : (m + M) - max m k = M := by rw [max_eq_left hkm]; omega
        rw [hs0, hrem, Nat.sub_zero]
        simp only [Nat.not_lt_zero, ite_false]
        exact hdiv_le _ (by simpa [pcaCombinedMedium, ConstraintMedium.bENN] using hbc)
      · simp [hn]

theorem leafStateVal_eq_eval_of_after {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T)
    (a : PCACombinedCond S) (v : SpaceTimeRect) (c : ℝ≥0∞) (η : History 0 S) {k : ℕ}
    (hafter : v.tHi ≤ (k : ℝ) * T) :
    leafStateVal P B T a v c η k =
      (pcaCombinedMedium P B T hT).gInd a v η / c := by
  classical
  cases a with
  | killer => simp [leafStateVal, pcaCombinedMedium, ConstraintMedium.gInd]
  | dummy => simp [leafStateVal, pcaCombinedMedium, ConstraintMedium.gInd]
  | subsetHit K' K'' hSub r =>
    simp only [leafStateVal, pcaCombinedMedium, ConstraintMedium.gInd]
    cases hd : decodeGridRect T v with
    | none =>
      have hnot : ¬ (∃ x m n, IsGridSiteRect T v x m n ∧ m < n ∧
          subsetHitStatus B T K' K'' η x m r n = some true) := by
        rintro ⟨x, m, n, hV, hmn, _⟩
        exact (decodeGridRect_eq_none_iff hT).mp hd x m n ⟨hV, hmn⟩
      simp [hnot]
    | some p =>
      rcases p with ⟨x, m, n⟩
      dsimp only
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      have hnk : n ≤ k := by
        have h1 : (n : ℝ) * T ≤ (k : ℝ) * T := by
          have hv : v.tHi = (n : ℝ) * T := by rw [hV.1]; rfl
          linarith
        exact_mod_cast le_of_mul_le_mul_right h1 hT
      rw [min_eq_left hnk]
      have hiff : (∃ x' m' n', IsGridSiteRect T v x' m' n' ∧ m' < n' ∧
          subsetHitStatus B T K' K'' η x' m' r n' = some true) ↔
          subsetHitStatus B T K' K'' η x m r n = some true := by
        constructor
        · rintro ⟨x', m', n', hV', _, hs⟩
          obtain ⟨rfl, rfl, rfl⟩ := IsGridSiteRect.unique hT hV' hV
          exact hs
        · intro hs; exact ⟨x, m, n, hV, hmn, hs⟩
      cases hst : subsetHitStatus B T K' K'' η x m r n with
      | none =>
        have hnot : ¬ (∃ x' m' n', IsGridSiteRect T v x' m' n' ∧ m' < n' ∧
            subsetHitStatus B T K' K'' η x' m' r n' = some true) := by rw [hiff, hst]; simp
        simp [hnk, hnot]
      | some b =>
        cases b with
        | false =>
          have hnot : ¬ (∃ x' m' n', IsGridSiteRect T v x' m' n' ∧ m' < n' ∧
              subsetHitStatus B T K' K'' η x' m' r n' = some true) := by rw [hiff, hst]; simp
          simp [hnot]
        | true =>
          have hyes := hiff.mpr hst
          simp [hyes]
  | switchUpper K M k₀ =>
    simp only [leafStateVal, pcaCombinedMedium, ConstraintMedium.gInd]
    cases hd : decodeGridRect T v with
    | none =>
      have hnot : ¬ (∃ x m, IsGridSiteRect T v x m (m + M) ∧ 0 < M ∧
          k₀ ≤ hitCount B T K η x m (m + M)) := by
        rintro ⟨x, m, hV, hM, _⟩
        exact (decodeGridRect_eq_none_iff hT).mp hd x m (m + M) ⟨hV, by omega⟩
      simp [hnot]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · subst hn
        have hM : 0 < M := by omega
        have hnk : m + M ≤ k := by
          have h1 : ((m + M : ℕ) : ℝ) * T ≤ (k : ℝ) * T := by
            have hv : v.tHi = ((m + M : ℕ) : ℝ) * T := by rw [hV.1]; rfl
            linarith
          exact_mod_cast le_of_mul_le_mul_right h1 hT
        have hrem : (m + M) - max m k = 0 := by omega
        simp only [ite_true, min_eq_left hnk, hrem]
        have hiff : (∃ x' m', IsGridSiteRect T v x' m' (m' + M) ∧ 0 < M ∧
            k₀ ≤ hitCount B T K η x' m' (m' + M)) ↔
            k₀ ≤ hitCount B T K η x m (m + M) := by
          constructor
          · rintro ⟨x', m', hV', _, hcnt⟩
            obtain ⟨rfl, rfl, _⟩ := IsGridSiteRect.unique hT hV' hV
            exact hcnt
          · intro hcnt; exact ⟨x, m, hV, hM, hcnt⟩
        by_cases hle : k₀ ≤ hitCount B T K η x m (m + M)
        · rw [Nat.sub_eq_zero_of_le hle]
          simp [binomTailUpper, hiff.mpr hle]
        · obtain ⟨d, hd'⟩ : ∃ d, k₀ - hitCount B T K η x m (m + M) = d + 1 :=
            Nat.exists_eq_succ_of_ne_zero (by omega)
          rw [hd']
          have hnot : ¬ (∃ x' m', IsGridSiteRect T v x' m' (m' + M) ∧ 0 < M ∧
              k₀ ≤ hitCount B T K η x' m' (m' + M)) := by rw [hiff]; exact hle
          simp [binomTailUpper, hnot]
      · have hnot : ¬ (∃ x' m', IsGridSiteRect T v x' m' (m' + M) ∧ 0 < M ∧
            k₀ ≤ hitCount B T K η x' m' (m' + M)) := by
          rintro ⟨x', m', hV', _, _⟩
          obtain ⟨rfl, rfl, hneq⟩ := IsGridSiteRect.unique hT hV' hV
          exact hn hneq.symm
        simp [hn, hnot]
  | switchLower K M k₀ =>
    simp only [leafStateVal, pcaCombinedMedium, ConstraintMedium.gInd]
    cases hd : decodeGridRect T v with
    | none =>
      have hnot : ¬ (∃ x m, IsGridSiteRect T v x m (m + M) ∧ 0 < M ∧
          hitCount B T K η x m (m + M) ≤ k₀) := by
        rintro ⟨x, m, hV, hM, _⟩
        exact (decodeGridRect_eq_none_iff hT).mp hd x m (m + M) ⟨hV, by omega⟩
      simp [hnot]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · subst hn
        have hM : 0 < M := by omega
        have hnk : m + M ≤ k := by
          have h1 : ((m + M : ℕ) : ℝ) * T ≤ (k : ℝ) * T := by
            have hv : v.tHi = ((m + M : ℕ) : ℝ) * T := by rw [hV.1]; rfl
            linarith
          exact_mod_cast le_of_mul_le_mul_right h1 hT
        have hrem : (m + M) - max m k = 0 := by omega
        simp only [ite_true, min_eq_left hnk, hrem]
        have hiff : (∃ x' m', IsGridSiteRect T v x' m' (m' + M) ∧ 0 < M ∧
            hitCount B T K η x' m' (m' + M) ≤ k₀) ↔
            hitCount B T K η x m (m + M) ≤ k₀ := by
          constructor
          · rintro ⟨x', m', hV', _, hcnt⟩
            obtain ⟨rfl, rfl, _⟩ := IsGridSiteRect.unique hT hV' hV
            exact hcnt
          · intro hcnt; exact ⟨x, m, hV, hM, hcnt⟩
        by_cases hlt : k₀ < hitCount B T K η x m (m + M)
        · have hnot : ¬ (∃ x' m', IsGridSiteRect T v x' m' (m' + M) ∧ 0 < M ∧
              hitCount B T K η x' m' (m' + M) ≤ k₀) := by rw [hiff]; omega
          simp [hlt, hnot]
        · have hle : hitCount B T K η x m (m + M) ≤ k₀ := by omega
          simp [hlt, hiff.mpr hle, binomTailLower]
      · have hnot : ¬ (∃ x' m', IsGridSiteRect T v x' m' (m' + M) ∧ 0 < M ∧
            hitCount B T K η x' m' (m' + M) ≤ k₀) := by
          rintro ⟨x', m', hV', _, _⟩
          obtain ⟨rfl, rfl, hneq⟩ := IsGridSiteRect.unique hT hV' hV
          exact hn hneq.symm
        simp [hn, hnot]

/-- Inactive step: whenever `(k + 1) * T ∉ v.timeProj`, `leafStateVal` cannot increase. -/
theorem leafStateVal_step_inactive {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T)
    (a : PCACombinedCond S) (v : SpaceTimeRect) (c : ℝ≥0∞) (η : History 0 S) (k : ℕ)
    (hinact : (((k + 1 : ℕ) : ℝ) * T) ∉ v.timeProj) :
    leafStateVal P B T a v c η (k + 1) ≤ leafStateVal P B T a v c η k := by
  cases a with
  | killer => exact le_rfl
  | dummy => exact le_rfl
  | subsetHit K' K'' _ r =>
    simp only [leafStateVal]
    cases hd : decodeGridRect T v with
    | none => exact le_rfl
    | some p =>
      rcases p with ⟨x, m, n⟩
      dsimp only
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      have hnot : ¬ (m ≤ k ∧ k < n) := by rwa [← hV.step_mem_timeProj hT]
      by_cases hnk : n ≤ k
      · have hnk1 : n ≤ k + 1 := by omega
        rw [min_eq_left hnk1, min_eq_left hnk]
        simp [hnk, hnk1]
      · have hkm : k + 1 ≤ m := by omega
        rw [subsetHitStatus_of_le B T K' K'' η x (le_trans (min_le_right _ _) hkm),
            subsetHitStatus_of_le B T K' K'' η x (le_trans (min_le_right _ _) (by omega : k ≤ m))]
        split_ifs <;> simp
  | switchUpper K M k₀ =>
    simp only [leafStateVal]
    cases hd : decodeGridRect T v with
    | none => exact le_rfl
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · subst hn
        simp only [ite_true]
        have hnot : ¬ (m ≤ k ∧ k < m + M) := by rwa [← hV.step_mem_timeProj hT]
        by_cases hnk : m + M ≤ k
        · have h1 : min (m + M) (k + 1) = min (m + M) k := by omega
          have h2 : (m + M) - max m (k + 1) = (m + M) - max m k := by omega
          rw [h1, h2]
        · have hkm : k + 1 ≤ m := by omega
          have hs1 : hitCount B T K η x m (min (m + M) (k + 1)) = 0 :=
            hitCount_of_le B T K η x (le_trans (min_le_right _ _) hkm)
          have hs0 : hitCount B T K η x m (min (m + M) k) = 0 :=
            hitCount_of_le B T K η x (le_trans (min_le_right _ _) (by omega : k ≤ m))
          have hrem : (m + M) - max m (k + 1) = (m + M) - max m k := by omega
          rw [hs1, hs0, hrem]
      · simp [hn]
  | switchLower K M k₀ =>
    simp only [leafStateVal]
    cases hd : decodeGridRect T v with
    | none => exact le_rfl
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · subst hn
        simp only [ite_true]
        have hnot : ¬ (m ≤ k ∧ k < m + M) := by rwa [← hV.step_mem_timeProj hT]
        by_cases hnk : m + M ≤ k
        · have h1 : min (m + M) (k + 1) = min (m + M) k := by omega
          have h2 : (m + M) - max m (k + 1) = (m + M) - max m k := by omega
          rw [h1, h2]
        · have hkm : k + 1 ≤ m := by omega
          have hs1 : hitCount B T K η x m (min (m + M) (k + 1)) = 0 :=
            hitCount_of_le B T K η x (le_trans (min_le_right _ _) hkm)
          have hs0 : hitCount B T K η x m (min (m + M) k) = 0 :=
            hitCount_of_le B T K η x (le_trans (min_le_right _ _) (by omega : k ≤ m))
          have hrem : (m + M) - max m (k + 1) = (m + M) - max m k := by omega
          rw [hs1, hs0, hrem]
      · simp [hn]

/-- One-step sitewise expectation bound for `subsetHit` (used in `leafStateVal_step_active`). -/
private theorem sum_prob_subsetHit_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : TransitionMatrix S) (K' K'' : LocalSubsetFn S) (hSub : ∀ r, K''.fn r ⊆ K'.fn r)
    (r : S × S × S) :
    ∑ s : S, ENNReal.ofReal (P.prob s r) *
      (if s ∈ K''.fn r then (1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')
       else if s ∈ K'.fn r then 0 else 1) ≤ 1 := by
  have hsplit : ∀ f : S → ℝ≥0∞,
      ∑ s : S, f s = (∑ s ∈ K''.fn r, f s) + (∑ s ∈ K'.fn r \ K''.fn r, f s) +
        (∑ s ∈ Finset.univ \ K'.fn r, f s) := by
    intro f
    have h1 : (∑ s ∈ K''.fn r, f s) + (∑ s ∈ K'.fn r \ K''.fn r, f s) = ∑ s ∈ K'.fn r, f s := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hSub r)]
    rw [h1, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hsplit]
  have h1 : ∑ s ∈ K''.fn r, ENNReal.ofReal (P.prob s r) *
      (if s ∈ K''.fn r then (1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')
       else if s ∈ K'.fn r then 0 else 1)
      = ENNReal.ofReal (probSet P (K''.fn r) r) * ((1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')) := by
    calc ∑ s ∈ K''.fn r, ENNReal.ofReal (P.prob s r) *
          (if s ∈ K''.fn r then (1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')
           else if s ∈ K'.fn r then 0 else 1)
        = ∑ s ∈ K''.fn r, ENNReal.ofReal (P.prob s r) * ((1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')) :=
          Finset.sum_congr rfl fun s hs => by simp [hs]
      _ = (∑ s ∈ K''.fn r, ENNReal.ofReal (P.prob s r)) * ((1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')) :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (probSet P (K''.fn r) r) * ((1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')) := by
          rw [probSet, ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r)]
  have h2 : ∑ s ∈ K'.fn r \ K''.fn r, ENNReal.ofReal (P.prob s r) *
      (if s ∈ K''.fn r then (1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')
       else if s ∈ K'.fn r then 0 else 1) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_sdiff] at hs
    simp [hs.1, hs.2]
  have h3 : ∑ s ∈ Finset.univ \ K'.fn r, ENNReal.ofReal (P.prob s r) *
      (if s ∈ K''.fn r then (1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')
       else if s ∈ K'.fn r then 0 else 1)
      = ENNReal.ofReal (∑ s ∈ Finset.univ \ K'.fn r, P.prob s r) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_sdiff] at hs
    have hnot2 : s ∉ K''.fn r := fun h => hs.2 (hSub r h)
    simp [hs.2, hnot2]
  rw [h1, h2, add_zero, h3]
  have hpart1 : ENNReal.ofReal (probSet P (K''.fn r) r) *
      ((1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')) ≤ ENNReal.ofReal (probSet P (K'.fn r) r) := by
    have hmul_le : probSet P (K''.fn r) r ≤ condMaxP P K' K'' * probSet P (K'.fn r) r :=
      probSet_le_condMaxP_mul P hSub r
    by_cases hc0 : condMaxP P K' K'' = 0
    · have h0 : probSet P (K''.fn r) r = 0 :=
        le_antisymm (by simpa [hc0] using hmul_le) (probSet_nonneg P _ r)
      simp [h0]
    · have hcpos : 0 < condMaxP P K' K'' :=
        lt_of_le_of_ne (condMaxP_nonneg P K' K'') (Ne.symm hc0)
      have hc_ne0 : ENNReal.ofReal (condMaxP P K' K'') ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hcpos
      rw [one_div, ← div_eq_mul_inv, ENNReal.div_le_iff hc_ne0 ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (probSet_nonneg P _ r), mul_comm]
      exact ENNReal.ofReal_le_ofReal hmul_le
  have hsum_all : probSet P (K'.fn r) r + ∑ s ∈ Finset.univ \ K'.fn r, P.prob s r = 1 := by
    rw [probSet, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    exact P.sum_one r
  calc ENNReal.ofReal (probSet P (K''.fn r) r) * ((1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')) +
        ENNReal.ofReal (∑ s ∈ Finset.univ \ K'.fn r, P.prob s r)
      ≤ ENNReal.ofReal (probSet P (K'.fn r) r) +
        ENNReal.ofReal (∑ s ∈ Finset.univ \ K'.fn r, P.prob s r) := by gcongr
    _ = ENNReal.ofReal (probSet P (K'.fn r) r + ∑ s ∈ Finset.univ \ K'.fn r, P.prob s r) :=
        (ENNReal.ofReal_add (probSet_nonneg P _ r) (Finset.sum_nonneg fun s _ => P.nonneg s r)).symm
    _ = 1 := by rw [hsum_all, ENNReal.ofReal_one]

/-- One-step sitewise expectation bound for `switchUpper`. -/
private theorem sum_prob_switchUpper_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) (rem' k₀ s₀ : ℕ) (r : S × S × S) :
    ∑ s : S, ENNReal.ofReal (P.prob s r) *
      ENNReal.ofReal (binomTailUpper (maxProbSet P K) rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0)))
      ≤ ENNReal.ofReal (binomTailUpper (maxProbSet P K) (rem' + 1) (k₀ - s₀)) := by
  set p := probSet P (K.fn r) r
  set pHi := maxProbSet P K
  have hpHi0 : 0 ≤ pHi := maxProbSet_nonneg P K
  have hpHi1 : pHi ≤ 1 := maxProbSet_le_one P K
  have hp_le : p ≤ pHi := Finset.le_sup' (f := fun r' => probSet P (K.fn r') r') (Finset.mem_univ r)
  have hcomp : ∑ s ∈ Finset.univ \ K.fn r, P.prob s r = 1 - p := by
    have hsum : p + ∑ s ∈ Finset.univ \ K.fn r, P.prob s r = 1 := by
      dsimp only [p, probSet]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      exact P.sum_one r
    linarith
  have hsplit : ∑ s : S, ENNReal.ofReal (P.prob s r) *
      ENNReal.ofReal (binomTailUpper pHi rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0))) =
      ENNReal.ofReal (p * binomTailUpper pHi rem' (k₀ - (s₀ + 1)) +
        (1 - p) * binomTailUpper pHi rem' (k₀ - s₀)) := by
    have hu : (Finset.univ : Finset S) = K.fn r ∪ (Finset.univ \ K.fn r) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    conv_lhs => rw [hu, Finset.sum_union Finset.disjoint_sdiff]
    have h1 : ∑ s ∈ K.fn r, ENNReal.ofReal (P.prob s r) *
        ENNReal.ofReal (binomTailUpper pHi rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0))) =
        ENNReal.ofReal (p * binomTailUpper pHi rem' (k₀ - (s₀ + 1))) := by
      rw [ENNReal.ofReal_mul (probSet_nonneg P _ r), probSet,
        ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r), Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs => by simp [hs]
    have h2 : ∑ s ∈ Finset.univ \ K.fn r, ENNReal.ofReal (P.prob s r) *
        ENNReal.ofReal (binomTailUpper pHi rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0))) =
        ENNReal.ofReal ((1 - p) * binomTailUpper pHi rem' (k₀ - s₀)) := by
      rw [← hcomp, ENNReal.ofReal_mul (Finset.sum_nonneg fun s _ => P.nonneg s r),
        ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r), Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs => by
        rw [Finset.mem_sdiff] at hs; simp [hs.2]
    rw [h1, h2, ENNReal.ofReal_add (mul_nonneg (probSet_nonneg P _ r) (binomTailUpper_nonneg hpHi0 hpHi1 _ _))
      (mul_nonneg (by linarith [probSet_le_one P (K.fn r) r]) (binomTailUpper_nonneg hpHi0 hpHi1 _ _))]
  rw [hsplit]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hle : k₀ ≤ s₀
  · have h1 : k₀ - s₀ = 0 := Nat.sub_eq_zero_of_le hle
    have h2 : k₀ - (s₀ + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h1, h2]
    simp [binomTailUpper]
  · obtain ⟨d, hd⟩ : ∃ d, k₀ - s₀ = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hd1 : k₀ - (s₀ + 1) = d := by omega
    rw [hd, hd1, binomTailUpper]
    have hant : binomTailUpper pHi rem' (d + 1) ≤ binomTailUpper pHi rem' d :=
      binomTailUpper_antitone hpHi0 hpHi1 rem' d
    nlinarith

/-- One-step sitewise expectation bound for `switchLower`. -/
private theorem sum_prob_switchLower_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) (rem' k₀ s₀ : ℕ) (hs₀ : s₀ ≤ k₀) (r : S × S × S) :
    ∑ s : S, ENNReal.ofReal (P.prob s r) *
      (if k₀ < s₀ + (if s ∈ K.fn r then 1 else 0) then 0
       else ENNReal.ofReal (binomTailLower (minProbSet P K) rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0))))
      ≤ ENNReal.ofReal (binomTailLower (minProbSet P K) (rem' + 1) (k₀ - s₀)) := by
  set p := probSet P (K.fn r) r
  set pLo := minProbSet P K
  have hpLo0 : 0 ≤ pLo := minProbSet_nonneg P K
  have hpLo1 : pLo ≤ 1 := minProbSet_le_one P K
  have hp_ge : pLo ≤ p := Finset.inf'_le (f := fun r' => probSet P (K.fn r') r') (Finset.mem_univ r)
  have hcomp : ∑ s ∈ Finset.univ \ K.fn r, P.prob s r = 1 - p := by
    have hsum : p + ∑ s ∈ Finset.univ \ K.fn r, P.prob s r = 1 := by
      dsimp only [p, probSet]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      exact P.sum_one r
    linarith
  have hu : (Finset.univ : Finset S) = K.fn r ∪ (Finset.univ \ K.fn r) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  conv_lhs => rw [hu, Finset.sum_union Finset.disjoint_sdiff]
  have h2 : ∑ s ∈ Finset.univ \ K.fn r, ENNReal.ofReal (P.prob s r) *
      (if k₀ < s₀ + (if s ∈ K.fn r then 1 else 0) then 0
       else ENNReal.ofReal (binomTailLower pLo rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0)))) =
      ENNReal.ofReal ((1 - p) * binomTailLower pLo rem' (k₀ - s₀)) := by
    rw [← hcomp, ENNReal.ofReal_mul (Finset.sum_nonneg fun s _ => P.nonneg s r),
      ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r), Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_sdiff] at hs
    have hnot : ¬ (k₀ < s₀) := by omega
    simp [hs.2, hnot]
  by_cases heq : s₀ = k₀
  · subst heq
    have h1 : ∑ s ∈ K.fn r, ENNReal.ofReal (P.prob s r) *
        (if s₀ < s₀ + (if s ∈ K.fn r then 1 else 0) then 0
         else ENNReal.ofReal (binomTailLower pLo rem' (s₀ - (s₀ + if s ∈ K.fn r then 1 else 0)))) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      simp [hs]
    rw [h1, zero_add, h2, Nat.sub_self, binomTailLower]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnn : 0 ≤ binomTailLower pLo rem' 0 := binomTailLower_nonneg hpLo0 hpLo1 rem' 0
    nlinarith
  · obtain ⟨d, hd⟩ : ∃ d, k₀ - s₀ = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hd1 : k₀ - (s₀ + 1) = d := by omega
    have h1 : ∑ s ∈ K.fn r, ENNReal.ofReal (P.prob s r) *
        (if k₀ < s₀ + (if s ∈ K.fn r then 1 else 0) then 0
         else ENNReal.ofReal (binomTailLower pLo rem' (k₀ - (s₀ + if s ∈ K.fn r then 1 else 0)))) =
        ENNReal.ofReal (p * binomTailLower pLo rem' d) := by
      rw [ENNReal.ofReal_mul (probSet_nonneg P _ r), probSet,
        ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r), Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hnot : ¬ (k₀ < s₀ + 1) := by omega
      simp [hs, hnot, hd1]
    rw [h1, h2, ← ENNReal.ofReal_add (mul_nonneg (probSet_nonneg P _ r) (binomTailLower_nonneg hpLo0 hpLo1 _ _))
      (mul_nonneg (by linarith [probSet_le_one P (K.fn r) r]) (binomTailLower_nonneg hpLo0 hpLo1 _ _)),
      hd, binomTailLower]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmono : binomTailLower pLo rem' d ≤ binomTailLower pLo rem' (d + 1) :=
      binomTailLower_mono hpLo0 hpLo1 rem' d
    nlinarith

/-! ### Adaptedness of `hitCount`, `subsetHitStatus`, and `leafStateVal` -/

theorem measurableSet_hitAt {S : Type} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) (K : LocalSubsetFn S) (x : ℤ) (s : ℕ) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma (((s + 1 : ℕ) : ℝ) * T))
      { ω | hitAt B T K (FH.H.η ω) x s } := by
  have hle : (s : ℝ) * T ≤ ((s + 1 : ℕ) : ℝ) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ s) (le_of_lt hPCA.hT)
  have heq : { ω | hitAt B T K (FH.H.η ω) x s } =
      ⋃ p ∈ ((Finset.univ : Finset ((S × S × S) × S)).filter (fun p => p.2 ∈ K.fn p.1) :
        Set ((S × S × S) × S)),
        ({ ω | FH.H.η ω (x - (B : ℤ)) ((s : ℝ) * T) = p.1.1 } ∩
         { ω | FH.H.η ω x ((s : ℝ) * T) = p.1.2.1 } ∩
         { ω | FH.H.η ω (x + (B : ℤ)) ((s : ℝ) * T) = p.1.2.2 } ∩
         { ω | FH.H.η ω x (((s + 1 : ℕ) : ℝ) * T) = p.2 }) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff, hitAt, nbhdAt]
    constructor
    · intro hhit
      exact ⟨((FH.H.η ω (x - (B : ℤ)) ((s : ℝ) * T), FH.H.η ω x ((s : ℝ) * T),
               FH.H.η ω (x + (B : ℤ)) ((s : ℝ) * T)), FH.H.η ω x (((s + 1 : ℕ) : ℝ) * T)),
        hhit, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨⟨r1, r2, r3⟩, s'⟩, hmem, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      rw [h1, h2, h3, h4]; exact hmem
  rw [heq]
  refine MeasurableSet.biUnion (m := FH.ℱ.sigma (((s + 1 : ℕ) : ℝ) * T))
    (Finset.countable_toSet _) fun p _ => ?_
  refine MeasurableSet.inter (m := FH.ℱ.sigma (((s + 1 : ℕ) : ℝ) * T)) ?_ (hPCA.adapted x (s + 1) p.2)
  refine MeasurableSet.inter (m := FH.ℱ.sigma (((s + 1 : ℕ) : ℝ) * T)) ?_
    (FH.ℱ.mono hle _ (hPCA.adapted _ s p.1.2.2))
  exact MeasurableSet.inter (m := FH.ℱ.sigma (((s + 1 : ℕ) : ℝ) * T))
    (FH.ℱ.mono hle _ (hPCA.adapted _ s p.1.1))
    (FH.ℱ.mono hle _ (hPCA.adapted _ s p.1.2.1))

theorem measurableSet_hitCount_eq {S : Type} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) (K : LocalSubsetFn S) (x : ℤ) (m k : ℕ) (c : ℕ) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T))
      { ω | hitCount B T K (FH.H.η ω) x m k = c } := by
  induction k generalizing c with
  | zero =>
    have heq : ∀ ω, hitCount B T K (FH.H.η ω) x m 0 = 0 := fun ω => hitCount_of_le B T K _ x (Nat.zero_le m)
    by_cases hc : c = 0
    · have hs : { ω | hitCount B T K (FH.H.η ω) x m 0 = c } = Set.univ := by ext ω; simp [heq, hc]
      rw [hs]; exact @MeasurableSet.univ _ (FH.ℱ.sigma _)
    · have hs : { ω | hitCount B T K (FH.H.η ω) x m 0 = c } = ∅ := by ext ω; simp [heq, Ne.symm hc]
      rw [hs]; exact @MeasurableSet.empty _ (FH.ℱ.sigma _)
  | succ k ih =>
    have hle : (k : ℝ) * T ≤ ((k + 1 : ℕ) : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hPCA.hT)
    by_cases hmk : m ≤ k
    · have hhit := measurableSet_hitAt hPCA K x k
      have heq : { ω | hitCount B T K (FH.H.η ω) x m (k + 1) = c } =
          ({ ω | hitCount B T K (FH.H.η ω) x m k = c } ∩ { ω | hitAt B T K (FH.H.η ω) x k }ᶜ) ∪
          (if hc0 : 0 < c then
            { ω | hitCount B T K (FH.H.η ω) x m k = c - 1 } ∩ { ω | hitAt B T K (FH.H.η ω) x k }
           else ∅) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          hitCount_succ B T K _ x hmk]
        by_cases h : hitAt B T K (FH.H.η ω) x k
        · simp only [h, ite_true, not_true_eq_false, and_false, false_or]
          split_ifs with hc0
          · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h, and_true]; omega
          · simp only [Set.mem_empty_iff_false, iff_false]; omega
        · simp only [h, ite_false, add_zero, not_false_eq_true, and_true]
          split_ifs with hc0
          · simp [h]
          · simp
      rw [heq]
      refine MeasurableSet.union (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) ?_ ?_
      · exact MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
          (FH.ℱ.mono hle _ (ih c)) (MeasurableSet.compl (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) hhit)
      · split_ifs
        · exact MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
            (FH.ℱ.mono hle _ (ih (c - 1))) hhit
        · exact @MeasurableSet.empty _ (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
    · have hkm : k + 1 ≤ m := by omega
      have heq : ∀ ω, hitCount B T K (FH.H.η ω) x m (k + 1) = 0 := fun ω => hitCount_of_le B T K _ x hkm
      by_cases hc : c = 0
      · have hs : { ω | hitCount B T K (FH.H.η ω) x m (k + 1) = c } = Set.univ := by ext ω; simp [heq, hc]
        rw [hs]; exact @MeasurableSet.univ _ (FH.ℱ.sigma _)
      · have hs : { ω | hitCount B T K (FH.H.η ω) x m (k + 1) = c } = ∅ := by ext ω; simp [heq, Ne.symm hc]
        rw [hs]; exact @MeasurableSet.empty _ (FH.ℱ.sigma _)

theorem measurableSet_subsetHitStatus_eq {S : Type} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) (K' K'' : LocalSubsetFn S) (x : ℤ) (m r k : ℕ)
    (st : Option Bool) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T))
      { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r k = st } := by
  induction k generalizing st with
  | zero =>
    by_cases hst : st = none
    · have hs : { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r 0 = st } = Set.univ := by
        ext ω; simp [subsetHitStatus, hst]
      rw [hs]; exact @MeasurableSet.univ _ (FH.ℱ.sigma _)
    · have hs : { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r 0 = st } = ∅ := by
        ext ω; simp [subsetHitStatus, Ne.symm hst]
      rw [hs]; exact @MeasurableSet.empty _ (FH.ℱ.sigma _)
  | succ k ih =>
    have hle : (k : ℝ) * T ≤ ((k + 1 : ℕ) : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hPCA.hT)
    have hprev : ∀ s0, @MeasurableSet FH.H.Ω (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
        { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r k = s0 } :=
      fun s0 => FH.ℱ.mono hle _ (ih s0)
    have hcnt : @MeasurableSet FH.H.Ω (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
        { ω | hitCount B T K' (FH.H.η ω) x m k = r } :=
      FH.ℱ.mono hle _ (measurableSet_hitCount_eq hPCA K' x m k r)
    have hhit' : @MeasurableSet FH.H.Ω (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
        { ω | hitAt B T K' (FH.H.η ω) x k } :=
      measurableSet_hitAt hPCA K' x k
    have hhit'' : @MeasurableSet FH.H.Ω (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
        { ω | hitAt B T K'' (FH.H.η ω) x k } :=
      measurableSet_hitAt hPCA K'' x k
    by_cases hmk : m ≤ k
    · cases st with
      | none =>
        have heq : { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r (k + 1) = none } =
            { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r k = none } ∩
              ({ ω | hitAt B T K' (FH.H.η ω) x k } ∩ { ω | hitCount B T K' (FH.H.η ω) x m k = r })ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, subsetHitStatus, hmk, true_and]
          cases subsetHitStatus B T K' K'' (FH.H.η ω) x m r k with
          | some b => simp
          | none =>
            by_cases h1 : hitAt B T K' (FH.H.η ω) x k
            · by_cases h2 : hitCount B T K' (FH.H.η ω) x m k = r
              · simp [hmk, h1, h2]
              · simp [hmk, h1, h2]
            · simp [hmk, h1]
        rw [heq]
        exact MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) (hprev none)
          (MeasurableSet.compl (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
            (MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) hhit' hcnt))
      | some b =>
        have heq : { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r (k + 1) = some b } =
            { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r k = some b } ∪
            ({ ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r k = none } ∩
              { ω | hitAt B T K' (FH.H.η ω) x k } ∩
              { ω | hitCount B T K' (FH.H.η ω) x m k = r } ∩
              (if b then { ω | hitAt B T K'' (FH.H.η ω) x k }
               else { ω | hitAt B T K'' (FH.H.η ω) x k }ᶜ)) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, subsetHitStatus, hmk, true_and]
          cases hst0 : subsetHitStatus B T K' K'' (FH.H.η ω) x m r k with
          | some b0 => simp
          | none =>
            simp only [reduceCtorEq, false_or, true_and]
            by_cases h1 : hitAt B T K' (FH.H.η ω) x k
            · by_cases h2 : hitCount B T K' (FH.H.η ω) x m k = r
              · by_cases h3 : hitAt B T K'' (FH.H.η ω) x k
                · cases b <;> simp [hmk, h1, h2, h3]
                · cases b <;> simp [hmk, h1, h2, h3]
              · simp [hmk, h1, h2]
            · simp [hmk, h1]
        rw [heq]
        refine MeasurableSet.union (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) (hprev (some b)) ?_
        refine MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
          (MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
            (MeasurableSet.inter (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) (hprev none) hhit') hcnt) ?_
        cases b
        · exact MeasurableSet.compl (m := FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T)) hhit''
        · exact hhit''
    · have hkm : k + 1 ≤ m := by omega
      have heq : ∀ ω, subsetHitStatus B T K' K'' (FH.H.η ω) x m r (k + 1) = none :=
        fun ω => subsetHitStatus_of_le B T K' K'' _ x hkm
      by_cases hst : st = none
      · have hs : { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r (k + 1) = st } = Set.univ := by
          ext ω; simp [heq, hst]
        rw [hs]; exact @MeasurableSet.univ _ (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))
      · have hs : { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r (k + 1) = st } = ∅ := by
          ext ω; simp [heq, Ne.symm hst]
        rw [hs]; exact @MeasurableSet.empty _ (FH.ℱ.sigma (((k + 1 : ℕ) : ℝ) * T))

theorem pcaCombinedMedium_eventsMeasurable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaCombinedMedium P B T hPCA.hT).EventsMeasurable FH := by
  intro α V
  cases α with
  | killer => exact MeasurableSet.empty
  | dummy => exact MeasurableSet.univ
  | subsetHit K' K'' hSub r =>
    by_cases h : ∃ x m n, IsGridSiteRect T V x m n ∧ m < n
    · obtain ⟨x, m, n, hV, hmn⟩ := h
      have heq : { ω | (pcaCombinedMedium P B T hPCA.hT).g (.subsetHit K' K'' hSub r) V (FH.H.η ω) } =
          { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r n = some true } := by
        ext ω; simp only [Set.mem_ofPred_eq, pcaCombinedMedium]
        constructor
        · rintro ⟨x', m', n', hV', _, hs⟩
          obtain ⟨rfl, rfl, rfl⟩ := IsGridSiteRect.unique hPCA.hT hV' hV
          exact hs
        · intro hs; exact ⟨x, m, n, hV, hmn, hs⟩
      rw [heq]
      exact FH.ℱ.le_ambient _ _ (measurableSet_subsetHitStatus_eq hPCA K' K'' x m r n (some true))
    · have heq : { ω | (pcaCombinedMedium P B T hPCA.hT).g (.subsetHit K' K'' hSub r) V (FH.H.η ω) } = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, pcaCombinedMedium]
        rintro ⟨x, m, n, hV, hmn, _⟩; exact h ⟨x, m, n, hV, hmn⟩
      rw [heq]; exact MeasurableSet.empty
  | switchUpper K M k₀ =>
    by_cases h : ∃ x m, IsGridSiteRect T V x m (m + M) ∧ 0 < M
    · obtain ⟨x, m, hV, hM⟩ := h
      have heq : { ω | (pcaCombinedMedium P B T hPCA.hT).g (.switchUpper K M k₀) V (FH.H.η ω) } =
          ⋃ c : ℕ, if k₀ ≤ c then { ω | hitCount B T K (FH.H.η ω) x m (m + M) = c } else ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, pcaCombinedMedium]
        constructor
        · rintro ⟨x', m', hV', _, hle⟩
          obtain ⟨hx, hm, _⟩ := IsGridSiteRect.unique hPCA.hT hV' hV
          rw [hx, hm] at hle
          exact ⟨hitCount B T K (FH.H.η ω) x m (m + M), by simp only [hle, ite_true, Set.mem_ofPred_eq]⟩
        · rintro ⟨c, hc⟩
          split_ifs at hc with hle
          · simp only [Set.mem_ofPred_eq] at hc
            exact ⟨x, m, hV, hM, hc ▸ hle⟩
          · exact False.elim hc
      rw [heq]
      refine MeasurableSet.iUnion fun c => ?_
      split_ifs
      · exact FH.ℱ.le_ambient _ _ (measurableSet_hitCount_eq hPCA K x m (m + M) c)
      · exact MeasurableSet.empty
    · have heq : { ω | (pcaCombinedMedium P B T hPCA.hT).g (.switchUpper K M k₀) V (FH.H.η ω) } = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, pcaCombinedMedium]
        rintro ⟨x, m, hV, hM, _⟩; exact h ⟨x, m, hV, hM⟩
      rw [heq]; exact MeasurableSet.empty
  | switchLower K M k₀ =>
    by_cases h : ∃ x m, IsGridSiteRect T V x m (m + M) ∧ 0 < M
    · obtain ⟨x, m, hV, hM⟩ := h
      have heq : { ω | (pcaCombinedMedium P B T hPCA.hT).g (.switchLower K M k₀) V (FH.H.η ω) } =
          ⋃ c : ℕ, if c ≤ k₀ then { ω | hitCount B T K (FH.H.η ω) x m (m + M) = c } else ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, pcaCombinedMedium]
        constructor
        · rintro ⟨x', m', hV', _, hle⟩
          obtain ⟨hx, hm, _⟩ := IsGridSiteRect.unique hPCA.hT hV' hV
          rw [hx, hm] at hle
          exact ⟨hitCount B T K (FH.H.η ω) x m (m + M), by simp only [hle, ite_true, Set.mem_ofPred_eq]⟩
        · rintro ⟨c, hc⟩
          split_ifs at hc with hle
          · simp only [Set.mem_ofPred_eq] at hc
            exact ⟨x, m, hV, hM, hc ▸ hle⟩
          · exact False.elim hc
      rw [heq]
      refine MeasurableSet.iUnion fun c => ?_
      split_ifs
      · exact FH.ℱ.le_ambient _ _ (measurableSet_hitCount_eq hPCA K x m (m + M) c)
      · exact MeasurableSet.empty
    · have heq : { ω | (pcaCombinedMedium P B T hPCA.hT).g (.switchLower K M k₀) V (FH.H.η ω) } = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, pcaCombinedMedium]
        rintro ⟨x, m, hV, hM, _⟩; exact h ⟨x, m, hV, hM⟩
      rw [heq]; exact MeasurableSet.empty

/-! ### Active-Step Decomposition and Tree Supermartingale Theorem for `PCA(P, B, T)` -/

theorem hitCount_min_lt_succ {S : Type} (B : ℕ) (T : ℝ) (K : LocalSubsetFn S)
    (η : History 0 S) (x : ℤ) (m n k : ℕ) :
    hitCount B T K η x m (min n k) < k + 1 := by
  classical
  have hle : hitCount B T K η x m (min n k) ≤ (Finset.Ico m (min n k)).card := by
    unfold hitCount
    exact Finset.card_filter_le _ _
  rw [Nat.card_Ico] at hle; omega

/-- Step-`k` summary of a condition `(a, v)` on history `η`: `(status, count)`. -/
noncomputable def leafSummary {S : Type} (B : ℕ) (T : ℝ)
    (a : PCACombinedCond S) (v : SpaceTimeRect) (η : History 0 S) (k : ℕ) :
    Option Bool × Fin (k + 1) :=
  match a with
  | .killer => (none, ⟨0, Nat.zero_lt_succ k⟩)
  | .dummy => (none, ⟨0, Nat.zero_lt_succ k⟩)
  | .subsetHit K' K'' _ r =>
    match decodeGridRect T v with
    | none => (none, ⟨0, Nat.zero_lt_succ k⟩)
    | some (x, m, n) =>
      (subsetHitStatus B T K' K'' η x m r (min n k),
        ⟨hitCount B T K' η x m (min n k), hitCount_min_lt_succ B T K' η x m n k⟩)
  | .switchUpper K M _ =>
    match decodeGridRect T v with
    | none => (none, ⟨0, Nat.zero_lt_succ k⟩)
    | some (x, m, n) =>
      if n = m + M then
        (none, ⟨hitCount B T K η x m (min (m + M) k), hitCount_min_lt_succ B T K η x m (m + M) k⟩)
      else (none, ⟨0, Nat.zero_lt_succ k⟩)
  | .switchLower K M _ =>
    match decodeGridRect T v with
    | none => (none, ⟨0, Nat.zero_lt_succ k⟩)
    | some (x, m, n) =>
      if n = m + M then
        (none, ⟨hitCount B T K η x m (min (m + M) k), hitCount_min_lt_succ B T K η x m (m + M) k⟩)
      else (none, ⟨0, Nat.zero_lt_succ k⟩)

theorem measurableSet_leafSummary_eq {S : Type} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) (a : PCACombinedCond S) (v : SpaceTimeRect)
    (k : ℕ) (sum : Option Bool × Fin (k + 1)) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T))
      { ω | leafSummary B T a v (FH.H.η ω) k = sum } := by
  have hconst : ∀ q : Option Bool × Fin (k + 1),
      @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) { _ω | q = sum } := fun q => by
    by_cases h : q = sum
    · simp only [h, Set.ofPred_true]; exact @MeasurableSet.univ _ (FH.ℱ.sigma _)
    · simp only [h, Set.ofPred_false]; exact @MeasurableSet.empty _ (FH.ℱ.sigma _)
  cases a with
  | killer => exact hconst _
  | dummy => exact hconst _
  | subsetHit K' K'' hSub r =>
    simp only [leafSummary]
    cases hd : decodeGridRect T v with
    | none => exact hconst _
    | some p =>
      rcases p with ⟨x, m, n⟩
      dsimp only
      have heq : { ω | (subsetHitStatus B T K' K'' (FH.H.η ω) x m r (min n k),
            (⟨hitCount B T K' (FH.H.η ω) x m (min n k),
              hitCount_min_lt_succ B T K' (FH.H.η ω) x m n k⟩ : Fin (k + 1))) = sum } =
          { ω | subsetHitStatus B T K' K'' (FH.H.η ω) x m r (min n k) = sum.1 } ∩
          { ω | hitCount B T K' (FH.H.η ω) x m (min n k) = sum.2.1 } := by
        ext ω; simp [Prod.ext_iff, Fin.ext_iff]
      rw [heq]
      have hle : ((min n k : ℕ) : ℝ) * T ≤ (k : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right n k) (le_of_lt hPCA.hT)
      exact MeasurableSet.inter (m := FH.ℱ.sigma ((k : ℝ) * T))
        (FH.ℱ.mono hle _ (measurableSet_subsetHitStatus_eq hPCA K' K'' x m r (min n k) sum.1))
        (FH.ℱ.mono hle _ (measurableSet_hitCount_eq hPCA K' x m (min n k) sum.2.1))
  | switchUpper K M k₀ =>
    simp only [leafSummary]
    cases hd : decodeGridRect T v with
    | none => exact hconst _
    | some p =>
      rcases p with ⟨x, m, n⟩
      dsimp only
      by_cases hn : n = m + M
      · simp only [hn, ite_true]
        by_cases h1 : sum.1 = none
        · have heq : { ω | ((none : Option Bool),
              (⟨hitCount B T K (FH.H.η ω) x m (min (m + M) k),
                hitCount_min_lt_succ B T K (FH.H.η ω) x m (m + M) k⟩ : Fin (k + 1))) = sum } =
              { ω | hitCount B T K (FH.H.η ω) x m (min (m + M) k) = sum.2.1 } := by
            ext ω; simp [Prod.ext_iff, Fin.ext_iff, h1]
          rw [heq]
          have hle : ((min (m + M) k : ℕ) : ℝ) * T ≤ (k : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (m + M) k) (le_of_lt hPCA.hT)
          exact FH.ℱ.mono hle _ (measurableSet_hitCount_eq hPCA K x m (min (m + M) k) sum.2.1)
        · have heq : { ω | ((none : Option Bool),
              (⟨hitCount B T K (FH.H.η ω) x m (min (m + M) k),
                hitCount_min_lt_succ B T K (FH.H.η ω) x m (m + M) k⟩ : Fin (k + 1))) = sum } = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.ext_iff]
            intro hp; exact h1 hp.1.symm
          rw [heq]; exact @MeasurableSet.empty _ (FH.ℱ.sigma _)
      · simp only [hn, ite_false]; exact hconst _
  | switchLower K M k₀ =>
    simp only [leafSummary]
    cases hd : decodeGridRect T v with
    | none => exact hconst _
    | some p =>
      rcases p with ⟨x, m, n⟩
      dsimp only
      by_cases hn : n = m + M
      · simp only [hn, ite_true]
        by_cases h1 : sum.1 = none
        · have heq : { ω | ((none : Option Bool),
              (⟨hitCount B T K (FH.H.η ω) x m (min (m + M) k),
                hitCount_min_lt_succ B T K (FH.H.η ω) x m (m + M) k⟩ : Fin (k + 1))) = sum } =
              { ω | hitCount B T K (FH.H.η ω) x m (min (m + M) k) = sum.2.1 } := by
            ext ω; simp [Prod.ext_iff, Fin.ext_iff, h1]
          rw [heq]
          have hle : ((min (m + M) k : ℕ) : ℝ) * T ≤ (k : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (m + M) k) (le_of_lt hPCA.hT)
          exact FH.ℱ.mono hle _ (measurableSet_hitCount_eq hPCA K x m (min (m + M) k) sum.2.1)
        · have heq : { ω | ((none : Option Bool),
              (⟨hitCount B T K (FH.H.η ω) x m (min (m + M) k),
                hitCount_min_lt_succ B T K (FH.H.η ω) x m (m + M) k⟩ : Fin (k + 1))) = sum } = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.ext_iff]
            intro hp; exact h1 hp.1.symm
          rw [heq]; exact @MeasurableSet.empty _ (FH.ℱ.sigma _)
      · simp only [hn, ite_false]; exact hconst _

/-- One-step factorization data for `(a, v, sum)` at step `k → k + 1`. -/
structure LeafStepFactor (S : Type) where
  active : Bool
  site : ℤ
  pre : ℝ≥0∞ → ℝ≥0∞
  pre_meas : Measurable pre
  stepFn : (S × S × S) → S → ℝ≥0∞
  stepBound : ℝ≥0∞

/-- Construct the exact one-step factorization for `(a, v, sum)` at step `k`. -/
noncomputable def mkLeafStepFactor {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : TransitionMatrix S) (T : ℝ) (a : PCACombinedCond S) (v : SpaceTimeRect)
    (k : ℕ) (sum : Option Bool × Fin (k + 1)) : LeafStepFactor S :=
  match a with
  | .killer => ⟨false, 0, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
  | .dummy => ⟨false, 0, fun c => 1 / c, measurable_const.div measurable_id, fun _ _ => 1, 1⟩
  | .subsetHit K' K'' _ r =>
    match decodeGridRect T v with
    | none => ⟨false, 0, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
    | some (x, m, n) =>
      if m ≤ k ∧ k < n then
        match sum.1 with
        | some true => ⟨false, x, fun c => 1 / c, measurable_const.div measurable_id, fun _ _ => 1, 1⟩
        | some false => ⟨false, x, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
        | none =>
          if sum.2.1 = r then
            ⟨true, x, fun _ => 1, measurable_const,
              fun nb s => if s ∈ K''.fn nb then (1 : ℝ≥0∞) / ENNReal.ofReal (condMaxP P K' K'')
                          else if s ∈ K'.fn nb then 0 else 1, 1⟩
          else ⟨false, x, fun _ => 1, measurable_const, fun _ _ => 1, 1⟩
      else
        match sum.1 with
        | some true => ⟨false, x, fun c => 1 / c, measurable_const.div measurable_id, fun _ _ => 1, 1⟩
        | some false => ⟨false, x, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
        | none => ⟨false, x, fun _ => if n ≤ k then 0 else 1, measurable_const, fun _ _ => 1, 1⟩
  | .switchUpper K M k₀ =>
    match decodeGridRect T v with
    | none => ⟨false, 0, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
    | some (x, m, n) =>
      if n = m + M then
        if m ≤ k ∧ k < m + M then
          let rem' := (m + M) - (k + 1)
          let s₀ := sum.2.1
          ⟨true, x, fun c => 1 / c, measurable_const.div measurable_id,
            fun nb s => ENNReal.ofReal (binomTailUpper (maxProbSet P K) rem' (k₀ - (s₀ + if s ∈ K.fn nb then 1 else 0))),
            ENNReal.ofReal (binomTailUpper (maxProbSet P K) (rem' + 1) (k₀ - s₀))⟩
        else
          let rem := (m + M) - max m k
          let s₀ := sum.2.1
          ⟨false, x, fun c => ENNReal.ofReal (binomTailUpper (maxProbSet P K) rem (k₀ - s₀)) / c,
            measurable_const.div measurable_id, fun _ _ => 1, 1⟩
      else ⟨false, 0, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
  | .switchLower K M k₀ =>
    match decodeGridRect T v with
    | none => ⟨false, 0, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
    | some (x, m, n) =>
      if n = m + M then
        if m ≤ k ∧ k < m + M then
          let rem' := (m + M) - (k + 1)
          let s₀ := sum.2.1
          if k₀ < s₀ then
            ⟨false, x, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
          else
            ⟨true, x, fun c => 1 / c, measurable_const.div measurable_id,
              fun nb s => if k₀ < s₀ + (if s ∈ K.fn nb then 1 else 0) then 0
                          else ENNReal.ofReal (binomTailLower (minProbSet P K) rem' (k₀ - (s₀ + if s ∈ K.fn nb then 1 else 0))),
              ENNReal.ofReal (binomTailLower (minProbSet P K) (rem' + 1) (k₀ - s₀))⟩
        else
          let rem := (m + M) - max m k
          let s₀ := sum.2.1
          if k₀ < s₀ then
            ⟨false, x, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩
          else
            ⟨false, x, fun c => ENNReal.ofReal (binomTailLower (minProbSet P K) rem (k₀ - s₀)) / c,
              measurable_const.div measurable_id, fun _ _ => 1, 1⟩
      else ⟨false, 0, fun _ => 0, measurable_const, fun _ _ => 1, 1⟩

theorem mkLeafStepFactor_site_mem {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {T : ℝ} (hT : 0 < T) (a : PCACombinedCond S)
    (v : SpaceTimeRect) (k : ℕ) (sum : Option Bool × Fin (k + 1))
    (hact : (mkLeafStepFactor P T a v k sum).active = true) :
    ((mkLeafStepFactor P T a v k sum).site, (((k + 1 : ℕ) : ℝ) * T)) ∈ v.toSet := by
  cases a with
  | killer => simp [mkLeafStepFactor] at hact
  | dummy => simp [mkLeafStepFactor] at hact
  | subsetHit K' K'' _ r =>
    simp only [mkLeafStepFactor] at hact ⊢
    cases hd : decodeGridRect T v with
    | none => simp [hd] at hact
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, _⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      simp only [hd] at hact ⊢
      by_cases hmk : m ≤ k ∧ k < n
      · simp only [hmk, and_self, ite_true] at hact ⊢
        cases hst : sum.1 with
        | some b => cases b <;> simp [hst] at hact
        | none =>
          simp only [hst] at hact ⊢
          by_cases hr : sum.2.1 = r
          · simp only [hr, ite_true]
            rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
            exact ⟨rfl, mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : m < k + 1)) hT,
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ n)) (le_of_lt hT)⟩
          · simp [hr] at hact
      · simp only [hmk, ite_false] at hact
        cases hst : sum.1 with
        | some b => cases b <;> simp [hst] at hact
        | none => simp [hst] at hact
  | switchUpper K M k₀ =>
    simp only [mkLeafStepFactor] at hact ⊢
    cases hd : decodeGridRect T v with
    | none => simp [hd] at hact
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, _⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      simp only [hd] at hact ⊢
      by_cases hn : n = m + M
      · subst hn
        simp only [ite_true] at hact ⊢
        by_cases hmk : m ≤ k ∧ k < m + M
        · simp only [hmk, and_self, ite_true]
          rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
          exact ⟨rfl, mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : m < k + 1)) hT,
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ m + M)) (le_of_lt hT)⟩
        · simp [hmk] at hact
      · simp [hn] at hact
  | switchLower K M k₀ =>
    simp only [mkLeafStepFactor] at hact ⊢
    cases hd : decodeGridRect T v with
    | none => simp [hd] at hact
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, _⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      simp only [hd] at hact ⊢
      by_cases hn : n = m + M
      · subst hn
        simp only [ite_true] at hact ⊢
        by_cases hmk : m ≤ k ∧ k < m + M
        · simp only [hmk, and_self, ite_true] at hact ⊢
          by_cases hk0 : k₀ < sum.2.1
          · simp [hk0] at hact
          · simp only [hk0, ite_false]
            rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
            exact ⟨rfl, mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : m < k + 1)) hT,
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ m + M)) (le_of_lt hT)⟩
        · simp only [hmk, ite_false] at hact
          by_cases hk0 : k₀ < sum.2.1 <;> simp [hk0] at hact
      · simp [hn] at hact

theorem mkLeafStepFactor_expect_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : TransitionMatrix S) (T : ℝ) (a : PCACombinedCond S)
    (v : SpaceTimeRect) (k : ℕ) (sum : Option Bool × Fin (k + 1)) (r : S × S × S) :
    ∑ s : S, ENNReal.ofReal (P.prob s r) * (mkLeafStepFactor P T a v k sum).stepFn r s
      ≤ (mkLeafStepFactor P T a v k sum).stepBound := by
  have hone : ∑ s : S, ENNReal.ofReal (P.prob s r) * (1 : ℝ≥0∞) ≤ 1 := by
    simp only [mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r), P.sum_one r, ENNReal.ofReal_one]
  cases a with
  | killer => exact hone
  | dummy => exact hone
  | subsetHit K' K'' hSub r0 =>
    simp only [mkLeafStepFactor]
    cases decodeGridRect T v with
    | none => exact hone
    | some p =>
      rcases p with ⟨x, m, n⟩
      by_cases hmk : m ≤ k ∧ k < n
      · simp only [hmk, and_self, ite_true]
        cases sum.1 with
        | some b => cases b <;> exact hone
        | none =>
          by_cases hr : sum.2.1 = r0
          · simp only [hr, ite_true]; exact sum_prob_subsetHit_le P K' K'' hSub r
          · simp only [hr, ite_false]; exact hone
      · simp only [hmk, ite_false]
        cases sum.1 with
        | some b => cases b <;> exact hone
        | none => exact hone
  | switchUpper K M k₀ =>
    simp only [mkLeafStepFactor]
    cases decodeGridRect T v with
    | none => exact hone
    | some p =>
      rcases p with ⟨x, m, n⟩
      by_cases hn : n = m + M
      · subst hn; simp only [ite_true]
        by_cases hmk : m ≤ k ∧ k < m + M
        · simp only [hmk, and_self, ite_true]; exact sum_prob_switchUpper_le P K _ k₀ sum.2.1 r
        · simp only [hmk, ite_false]; exact hone
      · simp only [hn, ite_false]; exact hone
  | switchLower K M k₀ =>
    simp only [mkLeafStepFactor]
    cases decodeGridRect T v with
    | none => exact hone
    | some p =>
      rcases p with ⟨x, m, n⟩
      by_cases hn : n = m + M
      · subst hn; simp only [ite_true]
        by_cases hmk : m ≤ k ∧ k < m + M
        · simp only [hmk, and_self, ite_true]
          by_cases hk0 : k₀ < sum.2.1
          · simp only [hk0, ite_true]; exact hone
          · simp only [hk0, ite_false]; exact sum_prob_switchLower_le P K _ k₀ sum.2.1 (by omega) r
        · simp only [hmk, ite_false]
          by_cases hk0 : k₀ < sum.2.1
          · simp only [hk0, ite_true]; exact hone
          · simp only [hk0, ite_false]; exact hone
      · simp only [hn, ite_false]; exact hone

theorem mkLeafStepFactor_eval {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T)
    (a : PCACombinedCond S) (v : SpaceTimeRect) (c : ℝ≥0∞)
    (hbc : (pcaCombinedMedium P B T hT).bENN a ≤ c) (η : History 0 S) (k : ℕ)
    (sum : Option Bool × Fin (k + 1)) (hsum : leafSummary B T a v η k = sum) :
    let F := mkLeafStepFactor P T a v k sum
    leafStateVal P B T a v c η (k + 1) ≤
      F.pre c * F.stepFn (nbhdAt B T η F.site k) (η F.site (((k + 1 : ℕ) : ℝ) * T)) ∧
    F.pre c * F.stepBound = leafStateVal P B T a v c η k := by
  classical
  cases a with
  | killer => simp [mkLeafStepFactor, leafStateVal]
  | dummy => simp [mkLeafStepFactor, leafStateVal]
  | subsetHit K' K'' hSub r =>
    cases hd : decodeGridRect T v with
    | none => simp [mkLeafStepFactor, leafStateVal, hd]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      have hst_eq : subsetHitStatus B T K' K'' η x m r (min n k) = sum.1 := by
        simpa [leafSummary, hd] using congrArg Prod.fst hsum
      have hcnt_eq : hitCount B T K' η x m (min n k) = sum.2.1 := by
        simpa [leafSummary, hd] using congrArg (fun q => q.2.1) hsum
      by_cases hmk : m ≤ k ∧ k < n
      · have hmin0 : min n k = k := by omega
        have hmin1 : min n (k + 1) = k + 1 := by omega
        have hnk0 : ¬ (n ≤ k) := by omega
        rw [hmin0] at hst_eq hcnt_eq
        simp only [mkLeafStepFactor, leafStateVal, hd, hmk, and_self, ite_true, hmin0, hmin1, hnk0, ite_false]
        cases hst : sum.1 with
        | some b =>
          rw [hst] at hst_eq
          cases b <;> simp [subsetHitStatus, hst_eq]
        | none =>
          rw [hst] at hst_eq
          simp only [subsetHitStatus, hst_eq, hmk.1, true_and, hcnt_eq]
          by_cases hr : sum.2.1 = r
          · simp only [hr, ite_true, one_mul, mul_one, and_true, hitAt, Nat.cast_add, Nat.cast_one]
            by_cases hhit'' : η x (((k : ℝ) + 1) * T) ∈ K''.fn (nbhdAt B T η x k)
            · have hhit' : η x (((k : ℝ) + 1) * T) ∈ K'.fn (nbhdAt B T η x k) := hSub _ hhit''
              simp only [hhit', hhit'', ite_true, decide_true]
              exact ENNReal.div_le_div_left (by simpa [pcaCombinedMedium, ConstraintMedium.bENN] using hbc) 1
            · by_cases hhit' : η x (((k : ℝ) + 1) * T) ∈ K'.fn (nbhdAt B T η x k)
              · simp [hhit', hhit'']
              · simp only [hhit', hhit'', ite_false]
                split_ifs <;> simp
          · simp only [hr, ite_false, mul_one, and_true]
            by_cases hhit' : hitAt B T K' η x k <;> simp [hhit'] <;> split_ifs <;> simp
      · have hinact : (((k + 1 : ℕ) : ℝ) * T) ∉ v.timeProj := by
          rw [hV.step_mem_timeProj hT]; exact hmk
        have hstep_le := leafStateVal_step_inactive (P := P) (B := B) hT (.subsetHit K' K'' hSub r) v c η k hinact
        simp only [mkLeafStepFactor, hd, hmk, ite_false]
        cases hst : sum.1 with
        | some b =>
          rw [hst] at hst_eq
          cases b <;> simp [leafStateVal, hd, hst_eq] at hstep_le ⊢ <;> exact hstep_le
        | none =>
          rw [hst] at hst_eq
          have hval : (if n ≤ k then (0 : ℝ≥0∞) else 1) =
              leafStateVal P B T (.subsetHit K' K'' hSub r) v c η k := by
            simp [leafStateVal, hd, hst_eq]
          simp only [mul_one, hval]
          exact ⟨hstep_le, trivial⟩
  | switchUpper K M k₀ =>
    cases hd : decodeGridRect T v with
    | none => simp [mkLeafStepFactor, leafStateVal, hd]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · subst hn
        have hcnt_eq : hitCount B T K η x m (min (m + M) k) = sum.2.1 := by
          simpa [leafSummary, hd] using congrArg (fun q => q.2.1) hsum
        by_cases hmk : m ≤ k ∧ k < m + M
        · have hmin0 : min (m + M) k = k := by omega
          have hmin1 : min (m + M) (k + 1) = k + 1 := by omega
          have hrem0 : (m + M) - max m k = (m + M) - (k + 1) + 1 := by omega
          have hrem1 : (m + M) - max m (k + 1) = (m + M) - (k + 1) := by omega
          rw [hmin0] at hcnt_eq
          simp only [mkLeafStepFactor, leafStateVal, hd, hmk, and_self, ite_true,
            hmin0, hmin1, hrem0, hrem1, hitCount_succ B T K η x hmk.1, hcnt_eq, hitAt,
            Nat.cast_add, Nat.cast_one]
          constructor
          · rw [one_div, ENNReal.div_eq_inv_mul]
          · rw [one_div, ENNReal.div_eq_inv_mul]
        · have hinact : (((k + 1 : ℕ) : ℝ) * T) ∉ v.timeProj := by
            rw [hV.step_mem_timeProj hT]; exact hmk
          have hstep_le := leafStateVal_step_inactive (P := P) (B := B) hT (.switchUpper K M k₀) v c η k hinact
          simp only [mkLeafStepFactor, hd, hmk, ite_true, ite_false, mul_one]
          have hval : ENNReal.ofReal (binomTailUpper (maxProbSet P K) (m + M - max m k) (k₀ - sum.2.1)) / c =
              leafStateVal P B T (.switchUpper K M k₀) v c η k := by
            simp [leafStateVal, hd, hcnt_eq]
          rw [hval]; exact ⟨hstep_le, rfl⟩
      · simp [mkLeafStepFactor, leafStateVal, hd, hn]
  | switchLower K M k₀ =>
    cases hd : decodeGridRect T v with
    | none => simp [mkLeafStepFactor, leafStateVal, hd]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      by_cases hn : n = m + M
      · subst hn
        have hcnt_eq : hitCount B T K η x m (min (m + M) k) = sum.2.1 := by
          simpa [leafSummary, hd] using congrArg (fun q => q.2.1) hsum
        by_cases hmk : m ≤ k ∧ k < m + M
        · have hmin0 : min (m + M) k = k := by omega
          have hmin1 : min (m + M) (k + 1) = k + 1 := by omega
          have hrem0 : (m + M) - max m k = (m + M) - (k + 1) + 1 := by omega
          have hrem1 : (m + M) - max m (k + 1) = (m + M) - (k + 1) := by omega
          rw [hmin0] at hcnt_eq
          by_cases hk0 : k₀ < sum.2.1
          · have hk0' : k₀ < sum.2.1 + (if hitAt B T K η x k then 1 else 0) := by omega
            simp only [mkLeafStepFactor, leafStateVal, hd, hmk, and_self, hk0, ite_true,
              hmin0, hmin1, hrem0, hrem1, hitCount_succ B T K η x hmk.1, hcnt_eq, hk0', mul_one, le_rfl]
          · simp only [mkLeafStepFactor, leafStateVal, hd, hmk, and_self, hk0, ite_true, ite_false,
              hmin0, hmin1, hrem0, hrem1, hitCount_succ B T K η x hmk.1, hcnt_eq, hitAt]
            constructor
            · by_cases hhit : η x (((k + 1 : ℕ) : ℝ) * T) ∈ K.fn (nbhdAt B T η x k)
              · simp only [hhit, ite_true]
                by_cases hk1 : k₀ < sum.2.1 + 1
                · simp only [hk1, ite_true, mul_zero, le_rfl]
                · simp only [hk1, ite_false, one_div, ENNReal.div_eq_inv_mul, le_rfl]
              · simp only [hhit, ite_false, add_zero, hk0, one_div, ENNReal.div_eq_inv_mul, le_rfl]
            · rw [one_div, ENNReal.div_eq_inv_mul]
        · have hinact : (((k + 1 : ℕ) : ℝ) * T) ∉ v.timeProj := by
            rw [hV.step_mem_timeProj hT]; exact hmk
          have hstep_le := leafStateVal_step_inactive (P := P) (B := B) hT (.switchLower K M k₀) v c η k hinact
          by_cases hk0 : k₀ < sum.2.1
          · simp only [mkLeafStepFactor, hd, hmk, hk0, ite_true, ite_false, mul_one]
            have hval : (0 : ℝ≥0∞) = leafStateVal P B T (.switchLower K M k₀) v c η k := by
              simp [leafStateVal, hd, hcnt_eq, hk0]
            rw [hval]; exact ⟨hstep_le, rfl⟩
          · simp only [mkLeafStepFactor, hd, hmk, hk0, ite_true, ite_false, mul_one]
            have hval : ENNReal.ofReal (binomTailLower (minProbSet P K) (m + M - max m k) (k₀ - sum.2.1)) / c =
                leafStateVal P B T (.switchLower K M k₀) v c η k := by
              simp [leafStateVal, hd, hcnt_eq, hk0]
            rw [hval]; exact ⟨hstep_le, rfl⟩
      · simp [mkLeafStepFactor, leafStateVal, hd, hn]

theorem mkLeafStepFactor_inactive {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : TransitionMatrix S) (T : ℝ) (a : PCACombinedCond S) (v : SpaceTimeRect)
    (k : ℕ) (sum : Option Bool × Fin (k + 1))
    (hinact : (mkLeafStepFactor P T a v k sum).active = false) :
    (∀ r s, (mkLeafStepFactor P T a v k sum).stepFn r s = 1) ∧
    (mkLeafStepFactor P T a v k sum).stepBound = 1 := by
  cases a with
  | killer => simp [mkLeafStepFactor]
  | dummy => simp [mkLeafStepFactor]
  | subsetHit K' K'' _ r0 =>
    simp only [mkLeafStepFactor] at hinact ⊢
    cases hd : decodeGridRect T v with
    | none => simp
    | some p =>
      rcases p with ⟨x, m, n⟩
      simp only [hd] at hinact ⊢
      by_cases hmk : m ≤ k ∧ k < n
      · simp only [hmk, and_self, ite_true] at hinact ⊢
        cases hst : sum.1 with
        | some b => cases b <;> simp
        | none =>
          simp only [hst] at hinact ⊢
          by_cases hr : sum.2.1 = r0
          · simp [hr] at hinact
          · simp [hr]
      · simp only [hmk, ite_false]
        cases sum.1 with
        | some b => cases b <;> simp
        | none => simp
  | switchUpper K M k₀ =>
    simp only [mkLeafStepFactor] at hinact ⊢
    cases hd : decodeGridRect T v with
    | none => simp
    | some p =>
      rcases p with ⟨x, m, n⟩
      simp only [hd] at hinact ⊢
      by_cases hn : n = m + M
      · simp only [hn, ite_true] at hinact ⊢
        by_cases hmk : m ≤ k ∧ k < m + M
        · simp [hmk] at hinact
        · simp [hmk]
      · simp [hn]
  | switchLower K M k₀ =>
    simp only [mkLeafStepFactor] at hinact ⊢
    cases hd : decodeGridRect T v with
    | none => simp
    | some p =>
      rcases p with ⟨x, m, n⟩
      simp only [hd] at hinact ⊢
      by_cases hn : n = m + M
      · simp only [hn, ite_true] at hinact ⊢
        by_cases hmk : m ≤ k ∧ k < m + M
        · simp only [hmk, and_self, ite_true] at hinact ⊢
          by_cases hk0 : k₀ < sum.2.1
          · simp [hk0]
          · simp [hk0] at hinact
        · simp only [hmk, ite_false]
          by_cases hk0 : k₀ < sum.2.1 <;> simp [hk0]
      · simp [hn]

theorem measurable_indicator_of_stoppedSigma {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration Ω} {σ : Ω → ℝ} (hσ : ℱ.IsStoppingTime σ) {t : ℝ}
    {f : Ω → ℝ≥0∞} (hf : @Measurable Ω ℝ≥0∞ (ℱ.stoppedSigma σ hσ) _ f) :
    @Measurable Ω ℝ≥0∞ (ℱ.sigma t) _ ({ ω | σ ω ≤ t }.indicator f) := by
  classical
  intro B hB
  have heq : ({ ω | σ ω ≤ t }.indicator f) ⁻¹' B =
      (f ⁻¹' B ∩ { ω | σ ω ≤ t }) ∪ (if (0 : ℝ≥0∞) ∈ B then { ω | σ ω ≤ t }ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.indicator, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff]
    by_cases h : σ ω ≤ t
    · simp only [h, ite_true, and_true]
      split_ifs <;> simp [h]
    · simp only [h, ite_false, and_false, false_or]
      split_ifs with h0 <;> simp [h, h0]
  rw [heq]
  refine MeasurableSet.union (m := ℱ.sigma t) (hf hB t) ?_
  split_ifs
  · exact MeasurableSet.compl (m := ℱ.sigma t) (hσ.2 t)
  · exact @MeasurableSet.empty _ (ℱ.sigma t)

theorem leafStateVal_le_one_of_lowerBound {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T)
    {a : PCACombinedCond S} {v : SpaceTimeRect} {c : ℝ≥0∞}
    (hbc : (pcaCombinedMedium P B T hT).bENN a ≤ c) (η : History 0 S)
    {k : ℕ} {r : ℝ} (hr : ∀ t ∈ v.timeProj, r ≤ t)
    (hkr : ∀ m : ℕ, r ≤ (m : ℝ) * T → k ≤ m) :
    leafStateVal P B T a v c η k ≤ 1 := by
  have hdiv_le : ∀ x : ℝ≥0∞, x ≤ c → x / c ≤ 1 := by
    intro x hxc
    by_cases hc0 : c = 0
    · have hx0 : x = 0 := le_antisymm (hc0 ▸ hxc) bot_le
      simp [hx0, hc0]
    · by_cases hct : c = ⊤
      · simp [hct]
      · rw [ENNReal.div_le_iff hc0 hct, one_mul]; exact hxc
  have hgrid_before : ∀ {x : ℤ} {m n : ℕ}, IsGridSiteRect T v x m n → m < n →
      ∀ t ∈ v.timeProj, (k : ℝ) * T ≤ t := by
    intro x m n hV hmn t ht
    have hrm : r ≤ (m : ℝ) * T := by
      by_contra hlt
      push Not at hlt
      have hmid : ((m : ℝ) * T + min ((n : ℝ) * T) r) / 2 ∈ v.timeProj := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_timeProj_iff]
        have h1 : (m : ℝ) * T < (n : ℝ) * T := mul_lt_mul_of_pos_right (by exact_mod_cast hmn) hT
        have h3 : (m : ℝ) * T < min ((n : ℝ) * T) r := lt_min h1 hlt
        exact ⟨by linarith, by linarith [min_le_left ((n : ℝ) * T) r]⟩
      have hle := hr _ hmid
      linarith [min_le_right ((n : ℝ) * T) r]
    have hkm : k ≤ m := hkr m hrm
    rw [hV.1, SpaceTimeRect.mem_siteRect_timeProj_iff] at ht
    have h1 : (k : ℝ) * T ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) (le_of_lt hT)
    linarith [ht.1]
  cases a with
  | killer => simp [leafStateVal]
  | dummy =>
    simp only [leafStateVal]
    exact hdiv_le 1 (by simpa [pcaCombinedMedium, ConstraintMedium.bENN] using hbc)
  | subsetHit K' K'' hSub r0 =>
    cases hd : decodeGridRect T v with
    | none => simp [leafStateVal, hd]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      exact leafStateVal_le_one_of_before hT hbc η (hgrid_before hV hmn)
  | switchUpper K M k₀ =>
    cases hd : decodeGridRect T v with
    | none => simp [leafStateVal, hd]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      exact leafStateVal_le_one_of_before hT hbc η (hgrid_before hV hmn)
  | switchLower K M k₀ =>
    cases hd : decodeGridRect T v with
    | none => simp [leafStateVal, hd]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff hT).mp hd
      exact leafStateVal_le_one_of_before hT hbc η (hgrid_before hV hmn)

/-- Step-`k` supermartingale potential for a `ConstraintTree` over `pcaCombinedMedium`. -/
noncomputable def treeStateVal {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T) {FH : FilteredHistory S}
    {J : Set ℝ} :
    ConstraintTree (pcaCombinedMedium P B T hT) FH J → ℕ → FH.H.Ω → ℝ≥0∞
  | .leaf Pr c, k, ω =>
      if Pr.σ ω ≤ (k : ℝ) * T then
        leafStateVal P B T (Pr.α ω) (Pr.V ω) (c ω) (FH.H.η ω) k
      else 1
  | .branch σ _ _ _ w _ sub, k, ω =>
      if σ ω ≤ (k : ℝ) * T then
        ∑ i, w i ω * ∏ j, treeStateVal hT (sub i j) k ω
      else 1

theorem treeStateVal_le_one_of_lowerBound {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T) {FH : FilteredHistory S}
    {J : Set ℝ} (tr : ConstraintTree (pcaCombinedMedium P B T hT) FH J)
    (htr : tr.Valid) (k : ℕ) (ω : FH.H.Ω) (r : ℝ)
    (hr : ∀ t ∈ (tr.envelope ω).timeProj, r ≤ t)
    (hkr : ∀ m : ℕ, r ≤ (m : ℝ) * T → k ≤ m) :
    treeStateVal hT tr k ω ≤ 1 := by
  induction tr with
  | leaf Pr c =>
    rcases htr with ⟨_, hbc⟩
    simp only [treeStateVal]
    split_ifs
    · exact leafStateVal_le_one_of_lowerBound hT (hbc ω) (FH.H.η ω) hr hkr
    · exact le_rfl
  | branch σ hσ env m w kb sub ih =>
    rcases htr with ⟨_, _, _, hw_sum, hsub_val, _, hsub_env, _⟩
    simp only [treeStateVal]
    split_ifs
    · calc ∑ i, w i ω * ∏ j, treeStateVal hT (sub i j) k ω
          ≤ ∑ i, w i ω * ∏ _j : Fin (kb i), (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ bot_le
            refine Finset.prod_le_prod fun j _ => ?_
            refine ih i j (hsub_val i j) (fun t ht => hr t ?_)
            rcases ht with ⟨x, hx⟩
            exact ⟨x, hsub_env i j ω hx⟩
        _ = ∑ i, w i ω := by simp
        _ ≤ 1 := hw_sum ω
    · exact le_rfl

theorem treeStateVal_le_one_of_start_gt {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T) {FH : FilteredHistory S}
    {J : Set ℝ} (tr : ConstraintTree (pcaCombinedMedium P B T hT) FH J)
    (htr : tr.Valid) (k : ℕ) (ω : FH.H.Ω)
    (hgt : (k : ℝ) * T < tr.startTime ω) :
    treeStateVal hT tr (k + 1) ω ≤ 1 := by
  have hr : ∀ t ∈ (tr.envelope ω).timeProj, tr.startTime ω ≤ t := by
    cases tr with
    | leaf Pr c => exact fun t ht => (Pr.time_subset ω t ht).2
    | branch σ _ env _ _ _ _ => exact fun t ht => (htr.2.1 ω t ht).2
  refine treeStateVal_le_one_of_lowerBound hT tr htr (k + 1) ω (tr.startTime ω) hr ?_
  intro m hm
  have hlt : (k : ℝ) * T < (m : ℝ) * T := lt_of_lt_of_le hgt hm
  have hkm : k < m := by exact_mod_cast lt_of_mul_lt_mul_right hlt (le_of_lt hT)
  omega

theorem treeStateVal_eventually_eq_eval {S : Type} [Fintype S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} (hT : 0 < T) {FH : FilteredHistory S}
    {J : Set ℝ} (tr : ConstraintTree (pcaCombinedMedium P B T hT) FH J) (ω : FH.H.Ω) :
    ∃ K : ℕ, ∀ k ≥ K, treeStateVal hT tr k ω = tr.eval ω := by
  induction tr with
  | leaf Pr c =>
    obtain ⟨K, hK⟩ := exists_nat_gt (max (Pr.σ ω) ((Pr.V ω).tHi) / T)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : max (Pr.σ ω) ((Pr.V ω).tHi) < (k : ℝ) * T := by
      have hk' : max (Pr.σ ω) ((Pr.V ω).tHi) / T < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
      exact (div_lt_iff₀ hT).mp hk'
    have hσ : Pr.σ ω ≤ (k : ℝ) * T := le_of_lt (lt_of_le_of_lt (le_max_left _ _) h1)
    have htHi : (Pr.V ω).tHi ≤ (k : ℝ) * T := le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1)
    simp only [treeStateVal, hσ, ite_true, ConstraintTree.eval]
    exact leafStateVal_eq_eval_of_after hT (Pr.α ω) (Pr.V ω) (c ω) (FH.H.η ω) htHi
  | branch σ _ _ m w kb sub ih =>
    choose Ksub hKsub using ih
    obtain ⟨K0, hK0⟩ := exists_nat_gt (σ ω / T)
    let K : ℕ := max K0 (Finset.univ.sup fun i : Fin m => Finset.univ.sup fun j : Fin (kb i) => Ksub i j)
    refine ⟨K, fun k hk => ?_⟩
    have hσ : σ ω ≤ (k : ℝ) * T := by
      have hk0 : σ ω / T < (k : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast le_trans (le_max_left _ _) hk)
      exact le_of_lt ((div_lt_iff₀ hT).mp hk0)
    simp only [treeStateVal, hσ, ite_true, ConstraintTree.eval]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i ω * ·) ?_
    refine Finset.prod_congr rfl fun j _ => hKsub i j k ?_
    have hle1 : Ksub i j ≤ Finset.univ.sup fun j' : Fin (kb i) => Ksub i j' :=
      Finset.le_sup (f := fun j' => Ksub i j') (Finset.mem_univ j)
    have hle2 : (Finset.univ.sup fun j' : Fin (kb i) => Ksub i j') ≤
        Finset.univ.sup fun i' : Fin m => Finset.univ.sup fun j' : Fin (kb i') => Ksub i' j' :=
      Finset.le_sup (f := fun i' => Finset.univ.sup fun j' => Ksub i' j') (Finset.mem_univ i)
    exact le_trans (le_trans (le_trans hle1 hle2) (le_max_right _ _)) hk

theorem treeStateVal_measurable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) {J : Set ℝ}
    (tr : ConstraintTree (pcaCombinedMedium P B T hPCA.hT) FH J)
    (htr : tr.Valid) (k : ℕ) :
    @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ (treeStateVal hPCA.hT tr k) := by
  induction tr with
  | leaf Pr c =>
    rcases htr with ⟨hc_meas, hbc⟩
    let Rng := Set.range (fun ω => (Pr.α ω, Pr.V ω))
    have : Countable Rng := Set.countable_coe_iff.mpr Pr.countable_range
    let cell : Rng × (Option Bool × Fin (k + 1)) → Set FH.H.Ω := fun q =>
      ({ ω | Pr.α ω = q.1.1.1 ∧ Pr.V ω = q.1.1.2 } ∩ { ω | Pr.σ ω ≤ (k : ℝ) * T }) ∩
      { ω | leafSummary B T q.1.1.1 q.1.1.2 (FH.H.η ω) k = q.2 }
    have hcell_meas : ∀ q, @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) (cell q) := fun q =>
      MeasurableSet.inter (m := FH.ℱ.sigma ((k : ℝ) * T))
        (Pr.measurable_pair q.1.1.1 q.1.1.2 ((k : ℝ) * T))
        (measurableSet_leafSummary_eq hPCA q.1.1.1 q.1.1.2 k q.2)
    let cInd : FH.H.Ω → ℝ≥0∞ := { ω | Pr.σ ω ≤ (k : ℝ) * T }.indicator c
    have hcInd_meas : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ cInd :=
      measurable_indicator_of_stoppedSigma Pr.hσ hc_meas
    let term : Rng × (Option Bool × Fin (k + 1)) → FH.H.Ω → ℝ≥0∞ := fun q =>
      (cell q).indicator (fun ω =>
        (mkLeafStepFactor P T q.1.1.1 q.1.1.2 k q.2).pre (cInd ω) *
        (mkLeafStepFactor P T q.1.1.1 q.1.1.2 k q.2).stepBound)
    have hterm_meas : ∀ q, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ (term q) := fun q => by
      let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma ((k : ℝ) * T)
      exact (((mkLeafStepFactor P T q.1.1.1 q.1.1.2 k q.2).pre_meas.comp hcInd_meas).mul
        measurable_const).indicator (hcell_meas q)
    have hcompl_meas : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) ({ ω | Pr.σ ω ≤ (k : ℝ) * T }ᶜ) :=
      MeasurableSet.compl (m := FH.ℱ.sigma ((k : ℝ) * T)) (Pr.hσ.2 ((k : ℝ) * T))
    have heq : treeStateVal hPCA.hT (.leaf Pr c) k = fun ω =>
        ({ ω | Pr.σ ω ≤ (k : ℝ) * T }ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ∑' q : Rng × (Option Bool × Fin (k + 1)), term q ω := by
      funext ω
      by_cases hσ : Pr.σ ω ≤ (k : ℝ) * T
      · have hnotc : ω ∉ ({ ω' | Pr.σ ω' ≤ (k : ℝ) * T }ᶜ) := by simp [hσ]
        simp only [treeStateVal, hσ, ite_true, Set.indicator_of_notMem hnotc, zero_add]
        let q₀ : Rng × (Option Bool × Fin (k + 1)) :=
          (⟨(Pr.α ω, Pr.V ω), ⟨ω, rfl⟩⟩, leafSummary B T (Pr.α ω) (Pr.V ω) (FH.H.η ω) k)
        rw [tsum_eq_single q₀]
        · have hmem : ω ∈ cell q₀ := ⟨⟨⟨rfl, rfl⟩, hσ⟩, rfl⟩
          have hcInd_eq : cInd ω = c ω :=
            Set.indicator_of_mem (s := { ω' | Pr.σ ω' ≤ (k : ℝ) * T }) hσ c
          simp only [term, Set.indicator_of_mem hmem, hcInd_eq]
          exact (mkLeafStepFactor_eval hPCA.hT (Pr.α ω) (Pr.V ω) (c ω) (hbc ω) (FH.H.η ω) k _ rfl).2.symm
        · intro q hne
          have hnot : ω ∉ cell q := by
            intro hmem
            apply hne
            rcases q with ⟨⟨⟨a, v⟩, hp⟩, sum⟩
            rcases hmem with ⟨⟨⟨ha, hv⟩, _⟩, hsum⟩
            dsimp only at ha hv hsum
            refine Prod.ext (Subtype.ext (Prod.ext ha.symm hv.symm)) ?_
            simp only [q₀, ha, hv]
            exact hsum.symm
          simp [term, Set.indicator_of_notMem hnot]
      · have hc' : ω ∈ ({ ω' | Pr.σ ω' ≤ (k : ℝ) * T }ᶜ) := by simp [hσ]
        simp only [treeStateVal, hσ, ite_false, Set.indicator_of_mem hc']
        have hzero : ∀ q, term q ω = 0 := fun q => by
          have hnot : ω ∉ cell q := fun hmem => hσ hmem.1.2
          simp [term, Set.indicator_of_notMem hnot]
        simp [hzero]
    rw [heq]
    let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma ((k : ℝ) * T)
    exact (measurable_const.indicator hcompl_meas).add (Measurable.tsum hterm_meas)
  | branch σ hσ env m w kb sub ih =>
    rcases htr with ⟨_, _, hw_meas, _, hsub_val, _, _, _⟩
    have hcompl_meas : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) ({ ω | σ ω ≤ (k : ℝ) * T }ᶜ) :=
      MeasurableSet.compl (m := FH.ℱ.sigma ((k : ℝ) * T)) (hσ.2 ((k : ℝ) * T))
    have heq : treeStateVal hPCA.hT (.branch σ hσ env m w kb sub) k = fun ω =>
        ({ ω | σ ω ≤ (k : ℝ) * T }ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ∑ i : Fin m, ({ ω | σ ω ≤ (k : ℝ) * T }.indicator (w i) ω) *
          ∏ j : Fin (kb i), treeStateVal hPCA.hT (sub i j) k ω := by
      funext ω
      by_cases hle : σ ω ≤ (k : ℝ) * T
      · simp [treeStateVal, hle]
      · simp [treeStateVal, hle]
    rw [heq]
    have hw_ind : ∀ i : Fin m,
        @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ ({ ω | σ ω ≤ (k : ℝ) * T }.indicator (w i)) :=
      fun i => @measurable_indicator_of_stoppedSigma FH.H.Ω FH.H.mΩ FH.ℱ σ hσ ((k : ℝ) * T) (w i) (hw_meas i)
    let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma ((k : ℝ) * T)
    refine (measurable_const.indicator hcompl_meas).add ?_
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    refine (hw_ind i).mul ?_
    exact Finset.measurable_prod Finset.univ fun j _ => ih i j (hsub_val i j)

/-- One-step supermartingale inequality for any finite family of valid `ConstraintTree`s
with pairwise disjoint root envelopes over `pcaCombinedMedium`. -/
theorem treeStateVal_step_le_aux {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) {J : Set ℝ} (k : ℕ) :
    ∀ (N : ℕ) {L : ℕ} (tr : Fin L → ConstraintTree (pcaCombinedMedium P B T hPCA.hT) FH J),
      (∑ l, (tr l).size) ≤ N →
      (∀ l, (tr l).Valid) →
      (∀ ω, Pairwise fun l₁ l₂ => Disjoint ((tr l₁).envelope ω).toSet ((tr l₂).envelope ω).toSet) →
      ∀ (Z : FH.H.Ω → ℝ≥0∞),
        @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ Z →
        ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ
          ≤ ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro L tr hN hval hdisj Z hZ
    have hZ_amb : Measurable Z := hZ.mono (FH.ℱ.le_ambient _) le_rfl
    have htr_meas_next : ∀ l, Measurable (treeStateVal hPCA.hT (tr l) (k + 1)) := fun l =>
      (treeStateVal_measurable hPCA (tr l) (hval l) (k + 1)).mono (FH.ℱ.le_ambient _) le_rfl
    have htr_meas_cur : ∀ l, Measurable (treeStateVal hPCA.hT (tr l) k) := fun l =>
      (treeStateVal_measurable hPCA (tr l) (hval l) k).mono (FH.ℱ.le_ambient _) le_rfl
    -- Case split: is there a `branch` node among `tr`?
    by_cases hbr : ∃ l₀ : Fin L, ∃ σ hσ env mb w kb sub,
        tr l₀ = .branch σ hσ env mb w kb sub
    · -- Peel off branch node `l₀`.
      obtain ⟨l₀, σ, hσ, env, mb, w, kb, sub, hl₀⟩ := hbr
      cases L with
      | zero => exact Fin.elim0 l₀
      | succ L' =>
        have hval₀ : (ConstraintTree.branch σ hσ env mb w kb sub).Valid := hl₀ ▸ hval l₀
        rcases hval₀ with ⟨_, _, hw_meas, _, hsub_val, _, hsub_env, hsub_disj⟩
        let E_on : Set FH.H.Ω := { ω | σ ω ≤ (k : ℝ) * T }
        let E_off : Set FH.H.Ω := E_onᶜ
        have hEon_m : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) E_on := hσ.2 ((k : ℝ) * T)
        have hEoff_m : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) E_off :=
          MeasurableSet.compl (m := FH.ℱ.sigma ((k : ℝ) * T)) hEon_m
        have hEon_amb : MeasurableSet E_on := FH.ℱ.le_ambient _ _ hEon_m
        have hZ_split : ∀ (f : FH.H.Ω → ℝ≥0∞) (ω : FH.H.Ω),
            Z ω * f ω = E_on.indicator Z ω * f ω + E_off.indicator Z ω * f ω := by
          intro f ω
          by_cases h : ω ∈ E_on
          · have hnot : ω ∉ E_off := fun hc => hc h
            simp [Set.indicator_of_mem h, Set.indicator_of_notMem hnot]
          · have hmem : ω ∈ E_off := h
            simp [Set.indicator_of_notMem h, Set.indicator_of_mem hmem]
        have hprod_next_meas : Measurable (fun ω => ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω) :=
          Finset.measurable_prod Finset.univ fun l _ => htr_meas_next l
        have hprod_cur_meas : Measurable (fun ω => ∏ l, treeStateVal hPCA.hT (tr l) k ω) :=
          Finset.measurable_prod Finset.univ fun l _ => htr_meas_cur l
        have hLHS_split : ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ =
            (∫⁻ ω, E_on.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ) +
            (∫⁻ ω, E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ) := by
          have heq : (fun ω => Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω) =
              fun ω => E_on.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω +
                E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω :=
            funext fun ω => hZ_split (fun ω' => ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω') ω
          rw [heq]
          exact lintegral_add_left ((hZ_amb.indicator hEon_amb).mul hprod_next_meas) _
        have hRHS_split : ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ =
            (∫⁻ ω, E_on.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ) +
            (∫⁻ ω, E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ) := by
          have heq : (fun ω => Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω) =
              fun ω => E_on.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω +
                E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω :=
            funext fun ω => hZ_split (fun ω' => ∏ l, treeStateVal hPCA.hT (tr l) k ω') ω
          rw [heq]
          exact lintegral_add_left ((hZ_amb.indicator hEon_amb).mul hprod_cur_meas) _
        rw [hLHS_split, hRHS_split]
        refine add_le_add ?_ ?_
        · -- Part 1: On `E_on`, expand the branch mixture and apply IH to each branch `i`.
          have hStepT : (k : ℝ) * T ≤ ((k + 1 : ℕ) : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hPCA.hT)
          let tr_i : ∀ i : Fin mb, Fin (L' + kb i) → ConstraintTree (pcaCombinedMedium P B T hPCA.hT) FH J :=
            fun i => Fin.addCases (motive := fun _ => ConstraintTree (pcaCombinedMedium P B T hPCA.hT) FH J)
              (fun l => tr (l₀.succAbove l)) (fun j => sub i j)
          let Z_i : Fin mb → FH.H.Ω → ℝ≥0∞ := fun i ω =>
            E_on.indicator Z ω * E_on.indicator (w i) ω
          have hZi_meas : ∀ i, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ (Z_i i) := fun i => by
            have hwi_ind : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ (E_on.indicator (w i)) :=
              @measurable_indicator_of_stoppedSigma FH.H.Ω FH.H.mΩ FH.ℱ σ hσ ((k : ℝ) * T) (w i) (hw_meas i)
            let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma ((k : ℝ) * T)
            exact (hZ.indicator hEon_m).mul hwi_ind
          have hZi_amb : ∀ i, Measurable (Z_i i) := fun i =>
            (hZi_meas i).mono (FH.ℱ.le_ambient _) le_rfl
          have htr_i_val : ∀ i u, (tr_i i u).Valid := fun i u => by
            dsimp only [tr_i]
            refine Fin.addCases (motive := fun u => (Fin.addCases (motive := fun _ => _)
              (fun l => tr (l₀.succAbove l)) (fun j => sub i j) u).Valid) ?_ ?_ u
            · intro l; simpa only [Fin.addCases_left] using hval (l₀.succAbove l)
            · intro j; simpa only [Fin.addCases_right] using hsub_val i j
          have htr_i_meas : ∀ i t, Measurable (fun ω => ∏ u : Fin (L' + kb i), treeStateVal hPCA.hT (tr_i i u) t ω) := by
            intro i t
            refine Finset.measurable_prod Finset.univ fun u _ =>
              (treeStateVal_measurable hPCA (tr_i i u) (htr_i_val i u) t).mono (FH.ℱ.le_ambient _) le_rfl
          have hLHS_on : (fun ω => E_on.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω) =
              fun ω => ∑ i : Fin mb, Z_i i ω * ∏ u : Fin (L' + kb i), treeStateVal hPCA.hT (tr_i i u) (k + 1) ω := by
            funext ω
            by_cases h : ω ∈ E_on
            · have hσ1 : σ ω ≤ ((k + 1 : ℕ) : ℝ) * T := le_trans h hStepT
              rw [Fin.prod_univ_succAbove _ l₀, hl₀]
              simp only [treeStateVal, hσ1, ite_true, Set.indicator_of_mem h, Z_i, tr_i]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.prod_univ_add]
              simp only [Fin.addCases_left, Fin.addCases_right]
              ring
            · simp [Set.indicator_of_notMem h, Z_i]
          have hRHS_on : (fun ω => E_on.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω) =
              fun ω => ∑ i : Fin mb, Z_i i ω * ∏ u : Fin (L' + kb i), treeStateVal hPCA.hT (tr_i i u) k ω := by
            funext ω
            by_cases h : ω ∈ E_on
            · have hσ0 : σ ω ≤ (k : ℝ) * T := h
              rw [Fin.prod_univ_succAbove _ l₀, hl₀]
              simp only [treeStateVal, hσ0, ite_true, Set.indicator_of_mem h, Z_i, tr_i]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.prod_univ_add]
              simp only [Fin.addCases_left, Fin.addCases_right]
              ring
            · simp [Set.indicator_of_notMem h, Z_i]
          rw [hLHS_on, hRHS_on,
            lintegral_finsetSum Finset.univ (f := fun i ω => Z_i i ω * ∏ u : Fin (L' + kb i), treeStateVal hPCA.hT (tr_i i u) (k + 1) ω)
              (fun i _ => (hZi_amb i).mul (htr_i_meas i (k + 1))),
            lintegral_finsetSum Finset.univ (f := fun i ω => Z_i i ω * ∏ u : Fin (L' + kb i), treeStateVal hPCA.hT (tr_i i u) k ω)
              (fun i _ => (hZi_amb i).mul (htr_i_meas i k))]
          refine Finset.sum_le_sum fun i _ => ?_
          have hsz_lt : (∑ u : Fin (L' + kb i), (tr_i i u).size) < N := by
            have h1 : ∑ u : Fin (L' + kb i), (tr_i i u).size =
                (∑ l : Fin L', (tr (l₀.succAbove l)).size) + ∑ j : Fin (kb i), (sub i j).size := by
              rw [Fin.sum_univ_add]; simp [tr_i]
            have h2 : ∑ j : Fin (kb i), (sub i j).size < (tr l₀).size := by
              rw [hl₀, ConstraintTree.size]
              have hle : ∑ j : Fin (kb i), (sub i j).size ≤
                  ∑ i' : Fin mb, ∑ j : Fin (kb i'), (sub i' j).size :=
                Finset.single_le_sum (f := fun i' => ∑ j : Fin (kb i'), (sub i' j).size)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            have h3 : ∑ l, (tr l).size = (tr l₀).size + ∑ l : Fin L', (tr (l₀.succAbove l)).size :=
              Fin.sum_univ_succAbove _ l₀
            omega
          refine ih (∑ u : Fin (L' + kb i), (tr_i i u).size) hsz_lt (tr_i i) le_rfl (htr_i_val i) ?_ (Z_i i) (hZi_meas i)
          · intro ω u₁ u₂ hne
            refine Fin.addCases (motive := fun u₁ => u₁ ≠ u₂ → Disjoint ((tr_i i u₁).envelope ω).toSet ((tr_i i u₂).envelope ω).toSet)
              (fun l₁ => ?_) (fun j₁ => ?_) u₁ hne
            · refine Fin.addCases (motive := fun u₂ => Fin.castAdd (kb i) l₁ ≠ u₂ → Disjoint ((tr_i i (Fin.castAdd (kb i) l₁)).envelope ω).toSet ((tr_i i u₂).envelope ω).toSet)
                (fun l₂ hne' => ?_) (fun j₂ _ => ?_) u₂
              · simp only [tr_i, Fin.addCases_left]
                refine hdisj ω ?_
                intro heq; apply hne'
                exact congrArg (Fin.castAdd (kb i)) (l₀.succAbove_right_injective heq)
              · simp only [tr_i, Fin.addCases_left, Fin.addCases_right]
                have hdisj0 : Disjoint ((tr (l₀.succAbove l₁)).envelope ω).toSet ((tr l₀).envelope ω).toSet :=
                  hdisj ω (l₀.succAbove_ne l₁)
                rw [hl₀, ConstraintTree.envelope] at hdisj0
                exact hdisj0.mono_right (hsub_env i j₂ ω)
            · refine Fin.addCases (motive := fun u₂ => Fin.natAdd L' j₁ ≠ u₂ → Disjoint ((tr_i i (Fin.natAdd L' j₁)).envelope ω).toSet ((tr_i i u₂).envelope ω).toSet)
                (fun l₂ _ => ?_) (fun j₂ hne' => ?_) u₂
              · simp only [tr_i, Fin.addCases_left, Fin.addCases_right]
                have hdisj0 : Disjoint ((tr l₀).envelope ω).toSet ((tr (l₀.succAbove l₂)).envelope ω).toSet :=
                  hdisj ω (l₀.succAbove_ne l₂).symm
                rw [hl₀, ConstraintTree.envelope] at hdisj0
                exact hdisj0.mono_left (hsub_env i j₁ ω)
              · simp only [tr_i, Fin.addCases_right]
                refine hsub_disj i ω ?_
                intro heq; apply hne'
                exact congrArg (Fin.natAdd L') heq
        · -- Part 2: On `E_off`, drop `tr l₀` since its value is `≤ 1 = cur` and apply IH.
          let tr_rest : Fin L' → ConstraintTree (pcaCombinedMedium P B T hPCA.hT) FH J :=
            fun l => tr (l₀.succAbove l)
          have hsz_lt : (∑ l : Fin L', (tr_rest l).size) < N := by
            have h3 : ∑ l, (tr l).size = (tr l₀).size + ∑ l : Fin L', (tr_rest l).size :=
              Fin.sum_univ_succAbove _ l₀
            have hpos := (tr l₀).size_pos
            omega
          have hpt_next : ∀ ω, E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ≤
              E_off.indicator Z ω * ∏ l : Fin L', treeStateVal hPCA.hT (tr_rest l) (k + 1) ω := by
            intro ω
            by_cases h : ω ∈ E_off
            · have hgt : (k : ℝ) * T < (tr l₀).startTime ω := by
                rw [hl₀, ConstraintTree.startTime]; exact lt_of_not_ge h
              have hle1 : treeStateVal hPCA.hT (tr l₀) (k + 1) ω ≤ 1 :=
                treeStateVal_le_one_of_start_gt hPCA.hT (tr l₀) (hval l₀) k ω hgt
              rw [Fin.prod_univ_succAbove _ l₀]
              calc E_off.indicator Z ω * (treeStateVal hPCA.hT (tr l₀) (k + 1) ω * ∏ l, treeStateVal hPCA.hT (tr_rest l) (k + 1) ω)
                  ≤ E_off.indicator Z ω * (1 * ∏ l, treeStateVal hPCA.hT (tr_rest l) (k + 1) ω) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 bot_le) bot_le
                _ = E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr_rest l) (k + 1) ω := by rw [one_mul]
            · simp [Set.indicator_of_notMem h]
          have hpt_cur : ∀ ω, E_off.indicator Z ω * ∏ l : Fin L', treeStateVal hPCA.hT (tr_rest l) k ω =
              E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω := by
            intro ω
            by_cases h : ω ∈ E_off
            · have hnot : ¬ (σ ω ≤ (k : ℝ) * T) := h
              rw [Fin.prod_univ_succAbove _ l₀, hl₀]
              simp [treeStateVal, hnot, tr_rest]
            · simp [Set.indicator_of_notMem h]
          have hZ_off : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ (E_off.indicator Z) := by
            let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma ((k : ℝ) * T)
            exact hZ.indicator hEoff_m
          calc ∫⁻ ω, E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ
              ≤ ∫⁻ ω, E_off.indicator Z ω * ∏ l : Fin L', treeStateVal hPCA.hT (tr_rest l) (k + 1) ω ∂FH.H.μ :=
                lintegral_mono hpt_next
            _ ≤ ∫⁻ ω, E_off.indicator Z ω * ∏ l : Fin L', treeStateVal hPCA.hT (tr_rest l) k ω ∂FH.H.μ :=
                ih (∑ l : Fin L', (tr_rest l).size) hsz_lt tr_rest le_rfl
                  (fun l => hval (l₀.succAbove l))
                  (fun ω l₁ l₂ hne => hdisj ω fun heq => hne (l₀.succAbove_right_injective heq))
                  (E_off.indicator Z) hZ_off
            _ = ∫⁻ ω, E_off.indicator Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ := by
                simp_rw [hpt_cur]
    · -- Base case: EVERY `tr l` is a leaf `.leaf (Pr l) (c l)`.
      have hall_leaf : ∀ l : Fin L, ∃ Pr c, tr l = .leaf Pr c := by
        intro l
        cases htl : tr l with
        | leaf Pr c => exact ⟨Pr, c, rfl⟩
        | branch σ hσ env mb w kb sub =>
          exact absurd ⟨l, σ, hσ, env, mb, w, kb, sub, htl⟩ hbr
      choose Pr c htr_eq using hall_leaf
      have hPr_val : ∀ l, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma (Pr l).σ (Pr l).hσ) _ (c l) ∧
          (∀ ω, (pcaCombinedMedium P B T hPCA.hT).bENN ((Pr l).α ω) ≤ c l ω) := fun l => by
        have hv := hval l
        rw [htr_eq l] at hv
        exact hv
      let Rng : Fin L → Type := fun l => Set.range (fun ω => ((Pr l).α ω, (Pr l).V ω))
      have : ∀ l, Countable (Rng l) := fun l => Set.countable_coe_iff.mpr (Pr l).countable_range
      let Key : Type := ∀ l : Fin L, Option (Rng l × (Option Bool × Fin (k + 1)))
      have : Countable Key := inferInstance
      let leafCell : (l : Fin L) → Option (Rng l × (Option Bool × Fin (k + 1))) → Set FH.H.Ω :=
        fun l opt =>
          match opt with
          | none => { ω | (Pr l).σ ω ≤ (k : ℝ) * T }ᶜ
          | some (p, sum) =>
              ({ ω | (Pr l).α ω = p.1.1 ∧ (Pr l).V ω = p.1.2 } ∩ { ω | (Pr l).σ ω ≤ (k : ℝ) * T }) ∩
              { ω | leafSummary B T p.1.1 p.1.2 (FH.H.η ω) k = sum }
      let A : Key → Set FH.H.Ω := fun κ => ⋂ l : Fin L, leafCell l (κ l)
      have hA_meas_m : ∀ κ, @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k : ℝ) * T)) (A κ) := by
        intro κ
        refine MeasurableSet.iInter (m := FH.ℱ.sigma ((k : ℝ) * T)) fun l => ?_
        cases hκ : κ l with
        | none => exact MeasurableSet.compl (m := FH.ℱ.sigma ((k : ℝ) * T)) ((Pr l).hσ.2 ((k : ℝ) * T))
        | some q =>
          exact MeasurableSet.inter (m := FH.ℱ.sigma ((k : ℝ) * T))
            ((Pr l).measurable_pair q.1.1.1 q.1.1.2 ((k : ℝ) * T))
            (measurableSet_leafSummary_eq hPCA q.1.1.1 q.1.1.2 k q.2)
      have hA_amb : ∀ κ, MeasurableSet (A κ) := fun κ => FH.ℱ.le_ambient _ _ (hA_meas_m κ)
      have hA_disj : Pairwise fun κ₁ κ₂ => Disjoint (A κ₁) (A κ₂) := by
        intro κ₁ κ₂ hne
        rw [Set.disjoint_left]
        intro ω h1 h2
        apply hne; funext l
        have hl1 := Set.mem_iInter.mp h1 l
        have hl2 := Set.mem_iInter.mp h2 l
        cases h1' : κ₁ l with
        | none =>
          cases h2' : κ₂ l with
          | none => rfl
          | some q2 =>
            simp only [leafCell, h1', Set.mem_compl_iff, Set.mem_ofPred_eq] at hl1
            simp only [leafCell, h2', Set.mem_inter_iff, Set.mem_ofPred_eq] at hl2
            exact absurd hl2.1.2 hl1
        | some q1 =>
          cases h2' : κ₂ l with
          | none =>
            simp only [leafCell, h1', Set.mem_inter_iff, Set.mem_ofPred_eq] at hl1
            simp only [leafCell, h2', Set.mem_compl_iff, Set.mem_ofPred_eq] at hl2
            exact absurd hl1.1.2 hl2
          | some q2 =>
            simp only [leafCell, h1', Set.mem_inter_iff, Set.mem_ofPred_eq] at hl1
            simp only [leafCell, h2', Set.mem_inter_iff, Set.mem_ofPred_eq] at hl2
            rcases q1 with ⟨⟨⟨a1, v1⟩, hp1⟩, sum1⟩
            rcases q2 with ⟨⟨⟨a2, v2⟩, hp2⟩, sum2⟩
            have ha : a1 = a2 := hl1.1.1.1.symm.trans hl2.1.1.1
            have hv : v1 = v2 := hl1.1.1.2.symm.trans hl2.1.1.2
            subst ha; subst hv
            have hs : sum1 = sum2 := hl1.2.symm.trans hl2.2
            subst hs; rfl
      have hA_cov : (⋃ κ : Key, A κ) = Set.univ := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine ⟨fun l => if (Pr l).σ ω ≤ (k : ℝ) * T then
            some (⟨((Pr l).α ω, (Pr l).V ω), ⟨ω, rfl⟩⟩,
                  leafSummary B T ((Pr l).α ω) ((Pr l).V ω) (FH.H.η ω) k)
          else none, ?_⟩
        refine Set.mem_iInter.mpr fun l => ?_
        by_cases hσ : (Pr l).σ ω ≤ (k : ℝ) * T
        · simp [leafCell, hσ]
        · simp [leafCell, hσ]
      have hLHS_tsum : ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ =
          ∑' κ : Key, ∫⁻ ω in A κ, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω ∂FH.H.μ := by
        rw [← setLIntegral_univ, ← hA_cov, lintegral_iUnion hA_amb hA_disj]
      have hRHS_tsum : ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ =
          ∑' κ : Key, ∫⁻ ω in A κ, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω ∂FH.H.μ := by
        rw [← setLIntegral_univ, ← hA_cov, lintegral_iUnion hA_amb hA_disj]
      rw [hLHS_tsum, hRHS_tsum]
      refine ENNReal.tsum_le_tsum fun κ => ?_
      -- Handle a single key cell `A κ`.
      by_cases hne_A : (A κ).Nonempty
      · obtain ⟨ω₀, hω₀⟩ := hne_A
        let fac : Fin L → LeafStepFactor S := fun l =>
          match κ l with
          | none => ⟨false, 0, fun _ => 1, measurable_const, fun _ _ => 1, 1⟩
          | some (p, sum) => mkLeafStepFactor P T p.1.1 p.1.2 k sum
        let act : Finset (Fin L) := Finset.univ.filter fun l => (fac l).active = true
        -- Site injectivity on active leaves via disjointness at `ω₀ ∈ A κ`.
        have hsite_inj : Set.InjOn (fun l => (fac l).site) (act : Set (Fin L)) := by
          intro l₁ hl₁ l₂ hl₂ heq
          dsimp only at heq
          by_contra hne_l
          simp only [act, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
          have hmem_v : ∀ l, (fac l).active = true →
              ((fac l).site, (((k + 1 : ℕ) : ℝ) * T)) ∈ ((tr l).envelope ω₀).toSet := by
            intro l hact_l
            have hl₀ := Set.mem_iInter.mp hω₀ l
            cases hκl : κ l with
            | none => simp [fac, hκl] at hact_l
            | some q =>
              simp only [leafCell, hκl, Set.mem_inter_iff, Set.mem_ofPred_eq] at hl₀
              simp only [fac, hκl] at hact_l ⊢
              rw [htr_eq l, ConstraintTree.envelope, hl₀.1.1.2]
              exact mkLeafStepFactor_site_mem hPCA.hT q.1.1.1 q.1.1.2 k q.2 hact_l
          have h1 := hmem_v l₁ hl₁
          have h2 := hmem_v l₂ hl₂
          rw [heq] at h1
          exact Set.disjoint_left.mp (hdisj ω₀ hne_l) h1 h2
        let X : Finset ℤ := act.image fun l => (fac l).site
        have hex_act : ∀ x : X, ∃ l ∈ act, (fac l).site = x.1 := fun x =>
          Finset.mem_image.mp x.2
        let invAct : X → Fin L := fun x => Classical.choose (hex_act x)
        have hinvAct_mem : ∀ x : X, invAct x ∈ act := fun x => (Classical.choose_spec (hex_act x)).1
        have hinvAct_site : ∀ x : X, (fac (invAct x)).site = x.1 := fun x => (Classical.choose_spec (hex_act x)).2
        have hinvAct_bij : ∀ (g : Fin L → ℝ≥0∞),
            (∏ l ∈ act, g l) = ∏ x : X, g (invAct x) := by
          intro g
          symm
          refine Finset.prod_bij (fun (x : X) _ => invAct x) (fun x _ => hinvAct_mem x) ?_ ?_ (fun _ _ => rfl)
          · intro x₁ _ x₂ _ heq
            apply Subtype.ext
            rw [← hinvAct_site x₁, ← hinvAct_site x₂, heq]
          · intro l hl
            refine ⟨⟨(fac l).site, Finset.mem_image_of_mem _ hl⟩, Finset.mem_univ _, ?_⟩
            exact hsite_inj (hinvAct_mem _) hl (hinvAct_site _)
        have hfac_inact : ∀ l, l ∉ act →
            (∀ r s, (fac l).stepFn r s = 1) ∧ (fac l).stepBound = 1 := by
          intro l hnot
          have hfalse : (fac l).active = false := by
            simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            exact Bool.eq_false_iff.mpr hnot
          cases hκl : κ l with
          | none => simp [fac, hκl]
          | some q =>
            simp only [fac, hκl] at hfalse ⊢
            exact mkLeafStepFactor_inactive P T q.1.1.1 q.1.1.2 k q.2 hfalse
        have hfac_exp : ∀ l r, ∑ s : S, ENNReal.ofReal (P.prob s r) * (fac l).stepFn r s ≤ (fac l).stepBound := by
          intro l r
          cases hκl : κ l with
          | none =>
            simp only [fac, hκl, mul_one]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s r), P.sum_one r, ENNReal.ofReal_one]
          | some q =>
            simp only [fac, hκl]
            exact mkLeafStepFactor_expect_le P T q.1.1.1 q.1.1.2 k q.2 r
        let cInd : Fin L → FH.H.Ω → ℝ≥0∞ := fun l => { ω | (Pr l).σ ω ≤ (k : ℝ) * T }.indicator (c l)
        let Z_κ : FH.H.Ω → ℝ≥0∞ := (A κ).indicator fun ω =>
          Z ω * ∏ l : Fin L, (fac l).pre (cInd l ω)
        have hZ_κ_meas : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ Z_κ := by
          have hcInd_meas : ∀ l : Fin L, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma ((k : ℝ) * T)) _ (cInd l) := fun l =>
            @measurable_indicator_of_stoppedSigma FH.H.Ω FH.H.mΩ FH.ℱ (Pr l).σ (Pr l).hσ ((k : ℝ) * T) (c l) (hPr_val l).1
          let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma ((k : ℝ) * T)
          refine (hZ.mul (Finset.measurable_prod Finset.univ fun l _ => ?_)).indicator (hA_meas_m κ)
          exact (fac l).pre_meas.comp (hcInd_meas l)
        let fX : X → (S × S × S) → S → ℝ≥0∞ := fun x r s => (fac (invAct x)).stepFn r s
        let bX : X → ℝ≥0∞ := fun x => (fac (invAct x)).stepBound
        have hstep_κ := hPCA.step_mul_prod_lintegral_le k X fX bX
          (fun x r => hfac_exp (invAct x) r) Z_κ hZ_κ_meas
        have hpt_next : ∀ ω, (A κ).indicator (fun ω => Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω) ω ≤
            Z_κ ω * ∏ x : X, fX x
              (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
               FH.H.η ω x.1 ((k : ℝ) * T),
               FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
              (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T)) := by
          intro ω
          by_cases hω : ω ∈ A κ
          · simp only [Set.indicator_of_mem hω, Z_κ]
            have hprod_step : (∏ x : X, fX x
                (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
                 FH.H.η ω x.1 ((k : ℝ) * T),
                 FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
                (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T))) =
                ∏ l : Fin L, (fac l).stepFn (nbhdAt B T (FH.H.η ω) (fac l).site k)
                  (FH.H.η ω (fac l).site (((k + 1 : ℕ) : ℝ) * T)) := by
              have h1 : (∏ x : X, fX x
                  (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
                   FH.H.η ω x.1 ((k : ℝ) * T),
                   FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
                  (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T))) =
                  ∏ l ∈ act, (fac l).stepFn (nbhdAt B T (FH.H.η ω) (fac l).site k)
                    (FH.H.η ω (fac l).site (((k + 1 : ℕ) : ℝ) * T)) := by
                rw [hinvAct_bij]
                refine Finset.prod_congr rfl fun x _ => ?_
                simp only [fX, nbhdAt, hinvAct_site x]
              rw [h1]
              exact Finset.prod_subset (Finset.subset_univ act) fun l _ hnot =>
                (hfac_inact l hnot).1 _ _
            rw [hprod_step, mul_assoc, ← Finset.prod_mul_distrib]
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun l _ => ?_) bot_le
            have hl := Set.mem_iInter.mp hω l
            cases hκl : κ l with
            | none =>
              simp only [leafCell, hκl, Set.mem_compl_iff, Set.mem_ofPred_eq] at hl
              have hgt : (k : ℝ) * T < (tr l).startTime ω := by
                rw [htr_eq l, ConstraintTree.startTime]; exact lt_of_not_ge hl
              simp only [fac, hκl, mul_one]
              exact treeStateVal_le_one_of_start_gt hPCA.hT (tr l) (hval l) k ω hgt
            | some q =>
              simp only [leafCell, hκl, Set.mem_inter_iff, Set.mem_ofPred_eq] at hl
              have hσ1 : (Pr l).σ ω ≤ ((k + 1 : ℕ) : ℝ) * T := le_trans hl.1.2
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hPCA.hT))
              have hc_eq : cInd l ω = c l ω :=
                Set.indicator_of_mem (s := { ω' | (Pr l).σ ω' ≤ (k : ℝ) * T }) hl.1.2 (c l)
              rw [htr_eq l]
              simp only [treeStateVal, hσ1, ite_true, fac, hκl, hc_eq]
              have hbc' : (pcaCombinedMedium P B T hPCA.hT).bENN q.1.1.1 ≤ c l ω := by
                rw [← hl.1.1.1]; exact (hPr_val l).2 ω
              rw [hl.1.1.1, hl.1.1.2]
              exact (mkLeafStepFactor_eval hPCA.hT q.1.1.1 q.1.1.2 (c l ω) hbc' (FH.H.η ω) k q.2 hl.2).1
          · simp [Set.indicator_of_notMem hω, Z_κ]
        have hpt_cur : ∀ ω, Z_κ ω * (∏ x : X, bX x) =
            (A κ).indicator (fun ω => Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω) ω := by
          intro ω
          by_cases hω : ω ∈ A κ
          · simp only [Set.indicator_of_mem hω, Z_κ]
            have hprod_b : (∏ x : X, bX x) = ∏ l : Fin L, (fac l).stepBound := by
              have h1 : (∏ x : X, bX x) = ∏ l ∈ act, (fac l).stepBound :=
                (hinvAct_bij fun l => (fac l).stepBound).symm
              rw [h1]
              exact Finset.prod_subset (Finset.subset_univ act) fun l _ hnot =>
                (hfac_inact l hnot).2
            rw [hprod_b, mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun l _ => ?_
            have hl := Set.mem_iInter.mp hω l
            cases hκl : κ l with
            | none =>
              simp only [leafCell, hκl, Set.mem_compl_iff, Set.mem_ofPred_eq] at hl
              rw [htr_eq l]; simp [treeStateVal, hl, fac, hκl]
            | some q =>
              simp only [leafCell, hκl, Set.mem_inter_iff, Set.mem_ofPred_eq] at hl
              have hc_eq : cInd l ω = c l ω :=
                Set.indicator_of_mem (s := { ω' | (Pr l).σ ω' ≤ (k : ℝ) * T }) hl.1.2 (c l)
              rw [htr_eq l]
              simp only [treeStateVal, hl.1.2, ite_true, fac, hκl, hc_eq]
              have hbc' : (pcaCombinedMedium P B T hPCA.hT).bENN q.1.1.1 ≤ c l ω := by
                rw [← hl.1.1.1]; exact (hPr_val l).2 ω
              rw [hl.1.1.1, hl.1.1.2]
              exact (mkLeafStepFactor_eval hPCA.hT q.1.1.1 q.1.1.2 (c l ω) hbc' (FH.H.η ω) k q.2 hl.2).2
          · simp [Set.indicator_of_notMem hω, Z_κ]
        rw [← lintegral_indicator (hA_amb κ), ← lintegral_indicator (hA_amb κ)]
        calc ∫⁻ ω, (A κ).indicator (fun ω => Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k + 1) ω) ω ∂FH.H.μ
            ≤ ∫⁻ ω, Z_κ ω * ∏ x : X, fX x
                (FH.H.η ω (x.1 - (B : ℤ)) ((k : ℝ) * T),
                 FH.H.η ω x.1 ((k : ℝ) * T),
                 FH.H.η ω (x.1 + (B : ℤ)) ((k : ℝ) * T))
                (FH.H.η ω x.1 (((k + 1 : ℕ) : ℝ) * T)) ∂FH.H.μ := lintegral_mono hpt_next
          _ ≤ ∫⁻ ω, Z_κ ω * (∏ x : X, bX x) ∂FH.H.μ := hstep_κ
          _ = ∫⁻ ω, (A κ).indicator (fun ω => Z ω * ∏ l, treeStateVal hPCA.hT (tr l) k ω) ω ∂FH.H.μ := by
              simp_rw [hpt_cur]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne_A]
        simp

/-- **Unified `PCA(P, B, T)` Strong-Trajectory Theorem:**
Every trajectory of `PCA(P, B, T)` is a strong trajectory of `pcaCombinedMedium P B T hT`
(simultaneously covering Example 7.3, Example 7.5 + Remark p. 63, Propositions 7.6, 7.11, 7.12,
and discrete Proposition 7.17). -/
theorem IsPCABTTrajectory.isStrongTrajectory_combined {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaCombinedMedium P B T hPCA.hT).IsStrongTrajectory FH := by
  intro J u hu hJu L tr hval hdisj E hE
  let k₀ : ℕ := Nat.ceil (u / T)
  have hu_le : u ≤ (k₀ : ℝ) * T := (div_le_iff₀ hPCA.hT).mp (Nat.le_ceil (u / T))
  have hE_k0 : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k₀ : ℝ) * T)) E := by
    have hle_m : FH.ℱ.strictPast u ≤ FH.ℱ.sigma ((k₀ : ℝ) * T) :=
      iSup_le fun s => FH.ℱ.mono (le_trans (le_of_lt s.2) hu_le)
    exact hle_m E hE
  have hE_amb : MeasurableSet E := FH.ℱ.le_ambient _ _ hE_k0
  have hstep_all : ∀ d : ℕ,
      ∫⁻ ω in E, (∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω) ∂FH.H.μ ≤ FH.H.μ E := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      calc ∫⁻ ω in E, (∏ l, treeStateVal hPCA.hT (tr l) k₀ ω) ∂FH.H.μ
          ≤ ∫⁻ _ in E, (1 : ℝ≥0∞) ∂FH.H.μ := by
            refine lintegral_mono fun ω => ?_
            have hle1 : ∀ l, treeStateVal hPCA.hT (tr l) k₀ ω ≤ 1 := by
              intro l
              refine treeStateVal_le_one_of_lowerBound hPCA.hT (tr l) (hval l) k₀ ω u ?_ ?_
              · intro t ht
                cases htl : tr l with
                | leaf Pr c =>
                  rw [htl, ConstraintTree.envelope] at ht
                  exact hJu t (Pr.time_subset ω t ht).1
                | branch σ hσ env mb w kb sub =>
                  rw [htl, ConstraintTree.envelope] at ht
                  have hvl := htl ▸ hval l
                  exact hJu t (hvl.2.1 ω t ht).1
              · intro m hm
                exact Nat.ceil_le.mpr ((div_le_iff₀ hPCA.hT).mpr hm)
            exact Finset.prod_le_one fun l _ => hle1 l
        _ = FH.H.μ E := by rw [setLIntegral_const, one_mul]
    | succ d ih =>
      have hE_kd : @MeasurableSet FH.H.Ω (FH.ℱ.sigma (((k₀ + d : ℕ) : ℝ) * T)) E :=
        FH.ℱ.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k₀ d) (le_of_lt hPCA.hT))
          E hE_k0
      let Z : FH.H.Ω → ℝ≥0∞ := E.indicator (fun _ => 1)
      have hZ : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.sigma (((k₀ + d : ℕ) : ℝ) * T)) _ Z := by
        let _ : MeasurableSpace FH.H.Ω := FH.ℱ.sigma (((k₀ + d : ℕ) : ℝ) * T)
        exact measurable_const.indicator hE_kd
      have hrewrite : ∀ n, ∫⁻ ω in E, (∏ l, treeStateVal hPCA.hT (tr l) n ω) ∂FH.H.μ =
          ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) n ω ∂FH.H.μ := by
        intro n
        rw [← lintegral_indicator hE_amb]
        congr 1; funext ω
        by_cases h : ω ∈ E <;> simp [Z, h]
      rw [hrewrite (k₀ + (d + 1))]
      have hadd : k₀ + (d + 1) = (k₀ + d) + 1 := by omega
      rw [hadd]
      calc ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) ((k₀ + d) + 1) ω ∂FH.H.μ
          ≤ ∫⁻ ω, Z ω * ∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω ∂FH.H.μ :=
            treeStateVal_step_le_aux hPCA (k₀ + d) (∑ l, (tr l).size) tr le_rfl hval hdisj Z hZ
        _ = ∫⁻ ω in E, (∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω) ∂FH.H.μ := (hrewrite (k₀ + d)).symm
        _ ≤ FH.H.μ E := ih
  -- Pass to `d → ∞` via Fatou's lemma (`lintegral_liminf_le`).
  have hmeas_d : ∀ d, Measurable (fun ω => ∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω) := fun d =>
    Finset.measurable_prod Finset.univ fun l _ =>
      (treeStateVal_measurable hPCA (tr l) (hval l) (k₀ + d)).mono (FH.ℱ.le_ambient _) le_rfl
  have hlim_eq : ∀ ω, (∏ l, (tr l).eval ω) =
      Filter.liminf (fun d => ∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω) Filter.atTop := by
    intro ω
    choose Kl hKl using fun l => treeStateVal_eventually_eq_eval hPCA.hT (tr l) ω
    let K : ℕ := Finset.univ.sup Kl
    have hev : ∀ᶠ d in Filter.atTop,
        (∏ l, (tr l).eval ω) = ∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω := by
      refine Filter.eventually_atTop.mpr ⟨K, fun d hd => ?_⟩
      refine Finset.prod_congr rfl fun l _ => (hKl l (k₀ + d) ?_).symm
      have hle : Kl l ≤ K := Finset.le_sup (f := Kl) (Finset.mem_univ l)
      omega
    exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' hev)).symm
  calc ∫⁻ ω in E, (∏ l, (tr l).eval ω) ∂FH.H.μ
      = ∫⁻ ω in E, Filter.liminf (fun d => ∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω) Filter.atTop ∂FH.H.μ := by
        simp_rw [hlim_eq]
    _ ≤ Filter.liminf (fun d => ∫⁻ ω in E, (∏ l, treeStateVal hPCA.hT (tr l) (k₀ + d) ω) ∂FH.H.μ) Filter.atTop :=
        lintegral_liminf_le hmeas_d
    _ ≤ FH.H.μ E := by
        refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
        exact le_trans (hN N le_rfl) (hstep_all N)

/-! ### Embedding Helper & Immediate PCA Corollaries (Ex 7.3, Ex 7.5, Props 7.6, 7.11, 7.12, 7.17, Ex 7.14) -/

/-- Direct condition-map translation of a `ConstraintProcess` along `f : M₁.CondType → M₂.CondType`. -/
def ConstraintProcess.mapCond {S : Type*} {M₁ M₂ : ConstraintMedium S} {FH : FilteredHistory S}
    {J : Set ℝ} (f : M₁.CondType → M₂.CondType) (P : ConstraintProcess M₁ FH J) :
    ConstraintProcess M₂ FH J where
  σ := P.σ
  hσ := P.hσ
  σ_mem := P.σ_mem
  α := fun ω => f (P.α ω)
  V := P.V
  countable_range := by
    have hsub : Set.range (fun ω => (f (P.α ω), P.V ω)) ⊆
        (fun p : M₁.CondType × SpaceTimeRect => (f p.1, p.2)) '' Set.range (fun ω => (P.α ω, P.V ω)) := by
      rintro _ ⟨ω, rfl⟩; exact ⟨(P.α ω, P.V ω), ⟨ω, rfl⟩, rfl⟩
    exact (P.countable_range.image _).mono hsub
  measurable_pair a₂ v := by
    let S₁ : Set (M₁.CondType × SpaceTimeRect) :=
      { p ∈ Set.range (fun ω => (P.α ω, P.V ω)) | f p.1 = a₂ ∧ p.2 = v }
    have hS₁ : S₁.Countable := P.countable_range.mono fun _ h => h.1
    have heq : { ω | f (P.α ω) = a₂ ∧ P.V ω = v } =
        ⋃ p ∈ S₁, { ω | P.α ω = p.1 ∧ P.V ω = p.2 } := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S₁, Set.mem_range]
      constructor
      · rintro ⟨hf, hv⟩
        exact ⟨(P.α ω, P.V ω), ⟨⟨ω, rfl⟩, hf, hv⟩, rfl, rfl⟩
      · rintro ⟨⟨a₁, v₁⟩, ⟨_, hf, hv⟩, rfl, rfl⟩
        exact ⟨hf, hv⟩
    rw [heq]
    exact MeasurableSet.biUnion (m := FH.ℱ.stoppedSigma P.σ P.hσ) hS₁
      (fun p _ => P.measurable_pair p.1 p.2)
  time_subset := P.time_subset

/-- Direct condition-map translation of a `ConstraintTree` along `f : M₁.CondType → M₂.CondType`. -/
def ConstraintTree.mapCond {S : Type*} {M₁ M₂ : ConstraintMedium S} {FH : FilteredHistory S}
    {J : Set ℝ} (f : M₁.CondType → M₂.CondType) :
    ConstraintTree M₁ FH J → ConstraintTree M₂ FH J
  | .leaf P c => .leaf (P.mapCond f) c
  | .branch σ hσ env m w k sub => .branch σ hσ env m w k fun i j => (sub i j).mapCond f

theorem ConstraintTree.mapCond_startTime {S : Type*} {M₁ M₂ : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (f : M₁.CondType → M₂.CondType)
    (T : ConstraintTree M₁ FH J) : (T.mapCond f).startTime = T.startTime := by
  cases T <;> rfl

theorem ConstraintTree.mapCond_envelope {S : Type*} {M₁ M₂ : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (f : M₁.CondType → M₂.CondType)
    (T : ConstraintTree M₁ FH J) : (T.mapCond f).envelope = T.envelope := by
  cases T <;> rfl

theorem ConstraintTree.mapCond_valid {S : Type*} {M₁ M₂ : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (f : M₁.CondType → M₂.CondType)
    (hb : ∀ a, M₂.bENN (f a) ≤ M₁.bENN a)
    {T : ConstraintTree M₁ FH J} (hT : T.Valid) : (T.mapCond f).Valid := by
  induction T with
  | leaf P c =>
    rcases hT with ⟨hc, hbc⟩
    exact ⟨hc, fun ω => le_trans (hb (P.α ω)) (hbc ω)⟩
  | branch σ hσ env m w k sub ih =>
    rcases hT with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h2, h3, h4, fun i j => ih i j (h5 i j), ?_, ?_, ?_⟩
    · intro i j ω; rw [mapCond_startTime]; exact h6 i j ω
    · intro i j ω; rw [mapCond_envelope]; exact h7 i j ω
    · intro i ω j₁ j₂ hne; rw [mapCond_envelope, mapCond_envelope]; exact h8 i ω hne

theorem ConstraintTree.eval_le_mapCond {S : Type*} {M₁ M₂ : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (f : M₁.CondType → M₂.CondType)
    (hg : ∀ a v η, M₁.g a v η → M₂.g (f a) v η)
    (T : ConstraintTree M₁ FH J) (ω : FH.H.Ω) :
    T.eval ω ≤ (T.mapCond f).eval ω := by
  induction T with
  | leaf P c =>
    simp only [ConstraintTree.eval, ConstraintTree.mapCond, ConstraintProcess.mapCond]
    refine ENNReal.div_le_div_right ?_ (c ω)
    classical
    simp only [ConstraintMedium.gInd]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hg _ _ _ h1) h2
    · exact bot_le
    · exact le_rfl
  | branch σ hσ env m w k sub ih =>
    simp only [ConstraintTree.eval, ConstraintTree.mapCond]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun j _ => ih i j) bot_le

/-- General monotonicity/embedding lemma for strong trajectories:
if every condition `a` of `M₁` implies condition `f a` of `M₂` on the same rectangle `v` with
`M₂.bENN (f a) ≤ M₁.bENN a`, then every strong trajectory of `M₂` is a strong trajectory of `M₁`. -/
theorem ConstraintMedium.IsStrongTrajectory.of_embed {S : Type*}
    {M₁ M₂ : ConstraintMedium S} {FH : FilteredHistory S}
    (hStrong : M₂.IsStrongTrajectory FH)
    (f : M₁.CondType → M₂.CondType)
    (hg : ∀ a v η, M₁.g a v η → M₂.g (f a) v η)
    (hb : ∀ a, M₂.bENN (f a) ≤ M₁.bENN a) :
    M₁.IsStrongTrajectory FH := by
  intro J u hu hJu L tr hval hdisj E hE
  calc ∫⁻ ω in E, (∏ l, (tr l).eval ω) ∂FH.H.μ
      ≤ ∫⁻ ω in E, (∏ l, ((tr l).mapCond f).eval ω) ∂FH.H.μ :=
        lintegral_mono fun ω => Finset.prod_le_prod fun l _ => ConstraintTree.eval_le_mapCond f hg (tr l) ω
    _ ≤ FH.H.μ E :=
        hStrong J u hu hJu (fun l => (tr l).mapCond f)
          (fun l => (tr l).mapCond_valid f hb (hval l))
          (fun ω l₁ l₂ hne => by
            dsimp only
            rw [ConstraintTree.mapCond_envelope, ConstraintTree.mapCond_envelope]
            exact hdisj ω hne)
          E hE

/-! #### Example 7.5, Remark p. 63, Proposition 7.6, Proposition 7.11, Proposition 7.12 (PCA) -/

/-- Condition type for **Example 7.5** (and Remark p. 63 `r`-th hit generalization) on `PCA(P, B, T)`. -/
inductive PCASubsetCond (S : Type) : Type
  | killer
  | dummy
  | subsetHit (K' K'' : LocalSubsetFn S) (hSub : ∀ r, K''.fn r ⊆ K'.fn r) (r : ℕ)

/-- **Example 7.5** (and Remark p. 63): the subset-hit constraint medium `M(P, B, T)` for `PCA(P, B, T)`. -/
noncomputable def pcaSubsetMedium {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (B : ℕ) (T : ℝ) (hT : 0 < T) : ConstraintMedium S where
  CondType := PCASubsetCond S
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .subsetHit K' K'' _ r =>
      ∃ x m n, IsGridSiteRect T V x m n ∧ m < n ∧
        subsetHitStatus B T K' K'' η x m r n = some true
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .subsetHit K' K'' _ _ => condMaxP P K' K''
  b_nonneg a := by
    cases a with
    | killer => exact le_rfl
    | dummy => exact zero_le_one
    | subsetHit K' K'' _ _ => exact condMaxP_nonneg P K' K''
  b_le_one a := by
    cases a with
    | killer => exact zero_le_one
    | dummy => exact le_rfl
    | subsetHit K' K'' hSub _ => exact condMaxP_le_one P hSub
  g_killer _ _ := by simp
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | subsetHit K' K'' _ r =>
      rintro ⟨x, m, n, hV, hmn, _⟩
      have hmem : (x, ((n : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
        exact ⟨rfl, mul_lt_mul_of_pos_right hmn' hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem

theorem pcaSubsetMedium_eventsMeasurable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaSubsetMedium P B T hPCA.hT).EventsMeasurable FH := by
  intro a V
  cases a with
  | killer => exact MeasurableSet.empty
  | dummy => exact MeasurableSet.univ
  | subsetHit K' K'' hSub r =>
    exact pcaCombinedMedium_eventsMeasurable hPCA (.subsetHit K' K'' hSub r) V

/-- **Proposition 7.11** (and **Proposition 7.12** for `PCA(P, B, T)` with `r`-th hit remark):
Every trajectory of `PCA(P, B, T)` is a strong trajectory of `pcaSubsetMedium P B T hT`. -/
theorem proposition_7_11 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaSubsetMedium P B T hPCA.hT).IsStrongTrajectory FH := by
  let emb : PCASubsetCond S → PCACombinedCond S
    | .killer => .killer
    | .dummy => .dummy
    | .subsetHit K' K'' hSub r => .subsetHit K' K'' hSub r
  refine hPCA.isStrongTrajectory_combined.of_embed emb ?_ ?_
  · intro a v η h; cases a <;> exact h
  · intro a; cases a <;> exact le_rfl

/-- **Proposition 7.6 (p. 62):** Every trajectory of `PCA(P, B, T)` is a trajectory of
`pcaSubsetMedium P B T hT` (Example 7.5 + Remark p. 63). -/
theorem proposition_7_6 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaSubsetMedium P B T hPCA.hT).IsTrajectory FH :=
  (proposition_7_11 hPCA).toIsTrajectory (pcaSubsetMedium_eventsMeasurable hPCA)

/-- **Proposition 7.12 (PCA case):** Alias emphasizing the Remark p. 63 `r`-th hit generalization. -/
theorem proposition_7_12_pca {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaSubsetMedium P B T hPCA.hT).IsStrongTrajectory FH :=
  proposition_7_11 hPCA

/-! #### Example 7.3: Basic Medium `M(P, B, T)` -/

/-- Condition type for **Example 7.3** (basic medium `M(P, B, T)`): `α(s, r)` with `b(s, r) = P(s, r)`
plus piecewise-constancy conditions `β(x, u)` with `b = 0`. -/
inductive PCABasicCond (S : Type) : Type
  | killer
  | dummy
  | trans (r : S × S × S) (s : S)
  | constCheck (x : ℤ) (u : ℚ)

/-- **Example 7.3 (pp. 61–62):** Basic medium for `PCA(P, B, T)`. -/
noncomputable def pcaBasicMedium {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (B : ℕ) (T : ℝ) (hT : 0 < T) : ConstraintMedium S where
  CondType := PCABasicCond S
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .trans r s =>
      ∃ x m, IsGridSiteRect T V x m (m + 1) ∧
        nbhdAt B T η x m = r ∧ η x (((m + 1 : ℕ) : ℝ) * T) = s
    | .constCheck x u =>
      V.toSet.Nonempty ∧ 0 ≤ (u : ℝ) ∧ η x (u : ℝ) ≠ η x ((Nat.floor ((u : ℝ) / T) : ℝ) * T)
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .trans r s => P.prob s r
    | .constCheck _ _ => 0
  b_nonneg a := by
    cases a with
    | killer => exact le_rfl
    | dummy => exact zero_le_one
    | trans r s => exact P.nonneg s r
    | constCheck _ _ => exact le_rfl
  b_le_one a := by
    cases a with
    | killer => exact zero_le_one
    | dummy => exact le_rfl
    | trans r s =>
      calc P.prob s r ≤ ∑ s' : S, P.prob s' r :=
            Finset.single_le_sum (fun s' _ => P.nonneg s' r) (Finset.mem_univ s)
        _ = 1 := P.sum_one r
    | constCheck _ _ => exact zero_le_one
  g_killer _ _ := by simp
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | trans r s =>
      rintro ⟨x, m, hV, _, _⟩
      have hmem : (x, (((m + 1 : ℕ) : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        exact ⟨rfl, mul_lt_mul_of_pos_right hlt hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | constCheck x u =>
      rintro ⟨hneV, _, _⟩
      rw [hempty] at hneV; exact Set.not_nonempty_empty hneV

/-- **Example 7.3:** Every trajectory of `PCA(P, B, T)` is a trajectory of the basic medium
`pcaBasicMedium P B T hT` (covering both eq. (7.8)–(7.9) transition probabilities `P(s, r)` and
the zero-bound piecewise-constancy checks `β(x, u)`). -/
theorem example_7_3 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaBasicMedium P B T hPCA.hT).IsTrajectory FH := by
  classical
  intro u hu n α V hdisj hVsub E hE
  let M := pcaBasicMedium P B T hPCA.hT
  let k₀ : ℕ := Nat.ceil (u / T)
  have hu_le : u ≤ (k₀ : ℝ) * T := (div_le_iff₀ hPCA.hT).mp (Nat.le_ceil (u / T))
  have hE_k0 : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((k₀ : ℝ) * T)) E :=
    (iSup_le fun s => FH.ℱ.mono (le_trans (le_of_lt s.2) hu_le)) E hE
  -- Convert the lintegral of the product of indicators into a measure of the intersection.
  have hlint_le_meas : ∫⁻ ω in E, (∏ i : Fin n, M.gInd (α i) (V i) (FH.H.η ω)) ∂FH.H.μ ≤
      FH.H.μ (E ∩ ⋂ i : Fin n, { ω | M.g (α i) (V i) (FH.H.η ω) }) := by
    let Bset : Set FH.H.Ω := E ∩ ⋂ i : Fin n, { ω | M.g (α i) (V i) (FH.H.η ω) }
    rw [← lintegral_indicator (FH.ℱ.le_ambient _ _ hE_k0)]
    have hpt : ∀ ω, E.indicator (fun ω => ∏ i : Fin n, M.gInd (α i) (V i) (FH.H.η ω)) ω ≤
        Bset.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hEω : ω ∈ E
      · by_cases hall : ∀ i : Fin n, M.g (α i) (V i) (FH.H.η ω)
        · have hmem : ω ∈ Bset := ⟨hEω, Set.mem_iInter.mpr hall⟩
          simp [Set.indicator_of_mem hEω, Set.indicator_of_mem hmem, ConstraintMedium.gInd, hall]
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have h0 : ∏ i : Fin n, M.gInd (α i) (V i) (FH.H.η ω) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ConstraintMedium.gInd, hi₀])
          simp [Set.indicator_of_mem hEω, h0]
      · simp [Set.indicator_of_notMem hEω]
    calc ∫⁻ ω, E.indicator (fun ω => ∏ i : Fin n, M.gInd (α i) (V i) (FH.H.η ω)) ω ∂FH.H.μ
        ≤ ∫⁻ ω, Bset.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂FH.H.μ := lintegral_mono hpt
      _ ≤ FH.H.μ Bset := by
          change ∫⁻ ω, Bset.indicator 1 ω ∂FH.H.μ ≤ FH.H.μ Bset
          exact lintegral_indicator_one_le Bset
  refine le_trans hlint_le_meas ?_
  -- If any index fails to be `.dummy` or a valid `.trans` on a grid cell, the intersection is empty.
  by_cases hvalid : ∀ i : Fin n, α i = .dummy ∨
      ∃ r s x m, α i = .trans r s ∧ IsGridSiteRect T (V i) x m (m + 1)
  · -- Extract step index `m_i` for each `.trans` index, with `k₀ ≤ m_i`.
    have hstep_le : ∀ (K : ℕ) (S_idx : Finset (Fin n)),
        (∀ i ∈ S_idx, ∀ r s x m, α i = .trans r s → IsGridSiteRect T (V i) x m (m + 1) → m < K) →
        FH.H.μ (E ∩ ⋂ i ∈ S_idx, { ω | M.g (α i) (V i) (FH.H.η ω) }) ≤
          FH.H.μ E * ∏ i ∈ S_idx, M.bENN (α i) := by
      intro K
      induction K with
      | zero =>
        intro S_idx hlt
        have hall_dum : ∀ i ∈ S_idx, α i = .dummy := by
          intro i hi
          rcases hvalid i with hd | ⟨r, s, x, m, hα, hV⟩
          · exact hd
          · exact absurd (hlt i hi r s x m hα hV) (Nat.not_lt_zero m)
        have hprod1 : ∏ i ∈ S_idx, M.bENN (α i) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [M, hall_dum i hi, pcaBasicMedium, ConstraintMedium.bENN]
        rw [hprod1, mul_one]
        exact measure_mono Set.inter_subset_left
      | succ K ih =>
        intro S_idx hlt
        -- Partition `S_idx` into indices at step `K` vs earlier indices (`< K`).
        let atK : Finset (Fin n) := S_idx.filter fun i =>
          ∃ r s x, α i = .trans r s ∧ IsGridSiteRect T (V i) x K (K + 1)
        let prev : Finset (Fin n) := S_idx \ atK
        have hprev_lt : ∀ i ∈ prev, ∀ r s x m, α i = .trans r s →
            IsGridSiteRect T (V i) x m (m + 1) → m < K := by
          intro i hi r s x m hα hV
          have hmem := Finset.mem_sdiff.mp hi
          have hlt' := hlt i hmem.1 r s x m hα hV
          by_contra hge
          have hmK : m = K := by omega
          subst hmK
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, r, s, x, hα, hV⟩)
        by_cases hatK_empty : atK = ∅
        · have hprev_eq : prev = S_idx := by simp [prev, hatK_empty]
          rw [← hprev_eq]
          exact ih prev hprev_lt
        · -- `atK` is nonempty, so `k₀ ≤ K`.
          obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hatK_empty
          obtain ⟨_, r₀, s₀, x₀, _, hV₀⟩ := Finset.mem_filter.mp hi₀
          have hk0K : k₀ ≤ K := by
            refine Nat.ceil_le.mpr ((div_le_iff₀ hPCA.hT).mpr ?_)
            by_contra hlt'
            push Not at hlt'
            have hmid : ((K : ℝ) * T + min (((K + 1 : ℕ) : ℝ) * T) u) / 2 ∈ (V i₀).timeProj := by
              rw [hV₀.1, SpaceTimeRect.mem_siteRect_timeProj_iff]
              have h1 : (K : ℝ) * T < ((K + 1 : ℕ) : ℝ) * T :=
                mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self K) hPCA.hT
              have h3 : (K : ℝ) * T < min (((K + 1 : ℕ) : ℝ) * T) u := lt_min h1 hlt'
              exact ⟨by linarith, by linarith [min_le_left (((K + 1 : ℕ) : ℝ) * T) u]⟩
            have hle := hVsub i₀ _ hmid
            linarith [min_le_right (((K + 1 : ℕ) : ℝ) * T) u]
          -- Event `A_prev := E ∩ ⋂ i ∈ prev, g(α i, V i)` is `ℱ_{KT}`-measurable!
          let A_prev : Set FH.H.Ω := E ∩ ⋂ i ∈ prev, { ω | M.g (α i) (V i) (FH.H.η ω) }
          have hA_prev_meas : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((K : ℝ) * T)) A_prev := by
            refine MeasurableSet.inter (m := FH.ℱ.sigma ((K : ℝ) * T))
              (FH.ℱ.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hk0K) (le_of_lt hPCA.hT)) E hE_k0) ?_
            refine MeasurableSet.biInter (m := FH.ℱ.sigma ((K : ℝ) * T)) prev.countable_toSet fun i hi => ?_
            rcases hvalid i with hd | ⟨r, s, x, m, hα, hV⟩
            · simp only [M, hd, pcaBasicMedium]
              exact @MeasurableSet.univ _ (FH.ℱ.sigma ((K : ℝ) * T))
            · have hmK : m + 1 ≤ K := hprev_lt i hi r s x m hα hV
              have heq : { ω | M.g (α i) (V i) (FH.H.η ω) } =
                  { ω | nbhdAt B T (FH.H.η ω) x m = r } ∩ { ω | FH.H.η ω x (((m + 1 : ℕ) : ℝ) * T) = s } := by
                ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, M, hα, pcaBasicMedium]
                constructor
                · rintro ⟨x', m', hV', h1, h2⟩
                  obtain ⟨rfl, rfl, _⟩ := IsGridSiteRect.unique hPCA.hT hV' hV
                  exact ⟨h1, h2⟩
                · rintro ⟨h1, h2⟩; exact ⟨x, m, hV, h1, h2⟩
              rw [heq]
              have hnb : @MeasurableSet FH.H.Ω (FH.ℱ.sigma ((m : ℝ) * T)) { ω | nbhdAt B T (FH.H.η ω) x m = r } := by
                have hnb_eq : { ω | nbhdAt B T (FH.H.η ω) x m = r } =
                    { ω | FH.H.η ω (x - (B : ℤ)) ((m : ℝ) * T) = r.1 } ∩
                    { ω | FH.H.η ω x ((m : ℝ) * T) = r.2.1 } ∩
                    { ω | FH.H.η ω (x + (B : ℤ)) ((m : ℝ) * T) = r.2.2 } := by
                  ext ω; rcases r with ⟨r1, r2, r3⟩; simp [nbhdAt, and_assoc]
                rw [hnb_eq]
                exact MeasurableSet.inter (m := FH.ℱ.sigma ((m : ℝ) * T))
                  (MeasurableSet.inter (m := FH.ℱ.sigma ((m : ℝ) * T))
                    (hPCA.adapted _ m r.1) (hPCA.adapted _ m r.2.1)) (hPCA.adapted _ m r.2.2)
              exact MeasurableSet.inter (m := FH.ℱ.sigma ((K : ℝ) * T))
                (FH.ℱ.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ K)) (le_of_lt hPCA.hT)) _ hnb)
                (FH.ℱ.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hmK) (le_of_lt hPCA.hT)) _ (hPCA.adapted x (m + 1) s))
          -- Extract `(r_i, s_i, x_i)` for `i ∈ atK`; sites `x_i` are injective on `atK` by `hdisj`.
          have hexK : ∀ i : atK, ∃ p : (S × S × S) × S × ℤ,
              α i.1 = .trans p.1 p.2.1 ∧ IsGridSiteRect T (V i.1) p.2.2 K (K + 1) := fun i => by
            obtain ⟨_, r, s, x, h1, h2⟩ := Finset.mem_filter.mp i.2
            exact ⟨(r, s, x), h1, h2⟩
          let rK : atK → S × S × S := fun i => (Classical.choose (hexK i)).1
          let sK : atK → S := fun i => (Classical.choose (hexK i)).2.1
          let xK : atK → ℤ := fun i => (Classical.choose (hexK i)).2.2
          have hspecK : ∀ i : atK, α i.1 = .trans (rK i) (sK i) ∧ IsGridSiteRect T (V i.1) (xK i) K (K + 1) :=
            fun i => Classical.choose_spec (hexK i)
          have hxK_inj : Function.Injective xK := by
            intro i₁ i₂ heq
            by_contra hne
            have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Subtype.ext h)
            have hmem : ∀ i : atK, (xK i, (((K + 1 : ℕ) : ℝ) * T)) ∈ (V i.1).toSet := fun i => by
              rw [(hspecK i).2.1, SpaceTimeRect.mem_siteRect_iff]
              exact ⟨rfl, mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self K) hPCA.hT, le_rfl⟩
            have h1 := hmem i₁; rw [heq] at h1
            exact Set.disjoint_left.mp (hdisj hne') h1 (hmem i₂)
          let X : Finset ℤ := Finset.univ.image xK
          have hexX : ∀ x : X, ∃ i : atK, xK i = x.1 := fun x => by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; exact ⟨i, hi⟩
          let invX : X → atK := fun x => Classical.choose (hexX x)
          have hinvX : ∀ x : X, xK (invX x) = x.1 := fun x => Classical.choose_spec (hexX x)
          let fX : X → (S × S × S) → S → ℝ≥0∞ := fun x r s =>
            if r = rK (invX x) ∧ s = sK (invX x) then 1 else 0
          let bX : X → ℝ≥0∞ := fun x => ENNReal.ofReal (P.prob (sK (invX x)) (rK (invX x)))
          have hfX : ∀ x r, ∑ s : S, ENNReal.ofReal (P.prob s r) * fX x r s ≤ bX x := by
            intro x r
            by_cases hr : r = rK (invX x)
            · subst hr
              rw [Finset.sum_eq_single (sK (invX x))]
              · simp [fX, bX]
              · intro s _ hne; simp [fX, hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · simp [fX, hr]
          have hstep := hPCA.step_prod_lintegral_le K X fX bX hfX A_prev hA_prev_meas
          -- Compare `μ(E ∩ ⋂ i ∈ S_idx, ...)` with `∫⁻ ω in A_prev, ∏ x : X, fX x ...`.
          have hsub_ind : FH.H.μ (E ∩ ⋂ i ∈ S_idx, { ω | M.g (α i) (V i) (FH.H.η ω) }) ≤
              ∫⁻ ω in A_prev, (∏ x : X, fX x
                (FH.H.η ω (x.1 - (B : ℤ)) ((K : ℝ) * T),
                 FH.H.η ω x.1 ((K : ℝ) * T),
                 FH.H.η ω (x.1 + (B : ℤ)) ((K : ℝ) * T))
                (FH.H.η ω x.1 (((K + 1 : ℕ) : ℝ) * T))) ∂FH.H.μ := by
            let B_set : Set FH.H.Ω := E ∩ ⋂ i ∈ S_idx, { ω | M.g (α i) (V i) (FH.H.η ω) }
            have hB_sub : B_set ⊆ A_prev := by
              intro ω hω
              refine ⟨hω.1, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
              exact Set.mem_iInter.mp (Set.mem_iInter.mp hω.2 i) (Finset.mem_sdiff.mp hi).1
            calc FH.H.μ B_set = ∫⁻ _ in B_set, (1 : ℝ≥0∞) ∂FH.H.μ := by rw [setLIntegral_const, one_mul]
              _ ≤ ∫⁻ ω in B_set, (∏ x : X, fX x
                    (FH.H.η ω (x.1 - (B : ℤ)) ((K : ℝ) * T),
                     FH.H.η ω x.1 ((K : ℝ) * T),
                     FH.H.η ω (x.1 + (B : ℤ)) ((K : ℝ) * T))
                    (FH.H.η ω x.1 (((K + 1 : ℕ) : ℝ) * T))) ∂FH.H.μ := by
                  refine setLIntegral_mono_ae' (by
                    have hB_meas : MeasurableSet B_set := by
                      refine (FH.ℱ.le_ambient _ _ (FH.ℱ.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hk0K : (k₀ : ℝ) ≤ (K : ℝ)) (le_of_lt hPCA.hT)) E hE_k0)).inter ?_
                      refine MeasurableSet.biInter S_idx.countable_toSet fun i _ => ?_
                      rcases hvalid i with hd | ⟨r, s, x, m, hα, hV⟩
                      · simp only [M, hd, pcaBasicMedium]; exact MeasurableSet.univ
                      · have heq : { ω | M.g (α i) (V i) (FH.H.η ω) } =
                            { ω | nbhdAt B T (FH.H.η ω) x m = r } ∩ { ω | FH.H.η ω x (((m + 1 : ℕ) : ℝ) * T) = s } := by
                          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, M, hα, pcaBasicMedium]
                          constructor
                          · rintro ⟨x', m', hV', h1, h2⟩
                            obtain ⟨rfl, rfl, _⟩ := IsGridSiteRect.unique hPCA.hT hV' hV; exact ⟨h1, h2⟩
                          · rintro ⟨h1, h2⟩; exact ⟨x, m, hV, h1, h2⟩
                        rw [heq]
                        have hnb_eq : { ω | nbhdAt B T (FH.H.η ω) x m = r } =
                            { ω | FH.H.η ω (x - (B : ℤ)) ((m : ℝ) * T) = r.1 } ∩
                            { ω | FH.H.η ω x ((m : ℝ) * T) = r.2.1 } ∩
                            { ω | FH.H.η ω (x + (B : ℤ)) ((m : ℝ) * T) = r.2.2 } := by
                          ext ω; rcases r with ⟨r1, r2, r3⟩; simp [nbhdAt, and_assoc]
                        rw [hnb_eq]
                        exact (((FH.ℱ.le_ambient _ _ (hPCA.adapted _ m r.1)).inter
                          (FH.ℱ.le_ambient _ _ (hPCA.adapted _ m r.2.1))).inter
                          (FH.ℱ.le_ambient _ _ (hPCA.adapted _ m r.2.2))).inter
                          (FH.ℱ.le_ambient _ _ (hPCA.adapted x (m + 1) s))
                    exact hB_meas) ?_
                  refine Filter.Eventually.of_forall fun ω hω => ?_
                  have hone : (∏ x : X, fX x
                      (FH.H.η ω (x.1 - (B : ℤ)) ((K : ℝ) * T),
                       FH.H.η ω x.1 ((K : ℝ) * T),
                       FH.H.η ω (x.1 + (B : ℤ)) ((K : ℝ) * T))
                      (FH.H.η ω x.1 (((K + 1 : ℕ) : ℝ) * T))) = 1 := by
                    refine Finset.prod_eq_one fun x _ => ?_
                    let i := invX x
                    have hiS : i.1 ∈ S_idx := (Finset.mem_filter.mp i.2).1
                    have hg := Set.mem_iInter.mp (Set.mem_iInter.mp hω.2 i.1) hiS
                    simp only [Set.mem_ofPred_eq, M, (hspecK i).1, pcaBasicMedium] at hg
                    rcases hg with ⟨x', m', hV', hnb, hst⟩
                    obtain ⟨hx', hm', _⟩ := IsGridSiteRect.unique hPCA.hT hV' (hspecK i).2
                    rw [hx', hm'] at hnb hst
                    simp only [fX, ← hinvX x]
                    have h1 : (FH.H.η ω (xK i - (B : ℤ)) ((K : ℝ) * T), FH.H.η ω (xK i) ((K : ℝ) * T),
                        FH.H.η ω (xK i + (B : ℤ)) ((K : ℝ) * T)) = rK i := hnb
                    exact ite_eq_left_iff.mpr fun hnot => absurd ⟨h1, hst⟩ hnot
                  rw [hone]
              _ ≤ ∫⁻ ω in A_prev, _ ∂FH.H.μ := lintegral_mono_set hB_sub
          have hprod_b : (∏ x : X, bX x) = ∏ i ∈ atK, M.bENN (α i) := by
            have h1 : (∏ x : X, bX x) = ∏ i : atK, M.bENN (α i.1) := by
              refine Finset.prod_bij (fun (x : X) _ => invX x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro x₁ _ x₂ _ heq; apply Subtype.ext; rw [← hinvX x₁, ← hinvX x₂, heq]
              · intro i _
                refine ⟨⟨xK i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, Finset.mem_univ _, ?_⟩
                exact hxK_inj (hinvX _)
              · intro x _; simp [bX, M, (hspecK (invX x)).1, pcaBasicMedium, ConstraintMedium.bENN]
            rw [h1]
            exact Finset.prod_coe_sort atK (fun i => M.bENN (α i))
          have hprod_split : (∏ i ∈ prev, M.bENN (α i)) * (∏ i ∈ atK, M.bENN (α i)) =
              ∏ i ∈ S_idx, M.bENN (α i) := by
            have hsub : atK ⊆ S_idx := Finset.filter_subset _ S_idx
            exact Finset.prod_sdiff hsub
          calc FH.H.μ (E ∩ ⋂ i ∈ S_idx, { ω | M.g (α i) (V i) (FH.H.η ω) })
              ≤ FH.H.μ A_prev * ∏ x : X, bX x := le_trans hsub_ind hstep
            _ ≤ (FH.H.μ E * ∏ i ∈ prev, M.bENN (α i)) * ∏ i ∈ atK, M.bENN (α i) := by
                rw [hprod_b]; exact mul_le_mul_of_nonneg_right (ih prev hprev_lt) bot_le
            _ = FH.H.μ E * ∏ i ∈ S_idx, M.bENN (α i) := by rw [mul_assoc, hprod_split]
    -- Choose a uniform bound `K_max` on `m + 1` over `i : Fin n`.
    let mOf : Fin n → ℕ := fun i =>
      if h : ∃ r s x m, α i = .trans r s ∧ IsGridSiteRect T (V i) x m (m + 1) then
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))) + 1
      else 0
    let K_max : ℕ := Finset.univ.sup mOf
    have hlt_all : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ r s x m,
        α i = .trans r s → IsGridSiteRect T (V i) x m (m + 1) → m < K_max := by
      intro i _ r s x m hα hV
      have hex : ∃ r s x m, α i = .trans r s ∧ IsGridSiteRect T (V i) x m (m + 1) := ⟨r, s, x, m, hα, hV⟩
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
      obtain ⟨_, hm, _⟩ := IsGridSiteRect.unique hPCA.hT hV hspec.2
      have hle : mOf i ≤ K_max := Finset.le_sup (f := mOf) (Finset.mem_univ i)
      simp only [mOf, hex, dite_true] at hle
      omega
    have hres := hstep_le K_max Finset.univ hlt_all
    have heq_inter : (E ∩ ⋂ i : Fin n, { ω | M.g (α i) (V i) (FH.H.η ω) }) =
        E ∩ ⋂ i ∈ (Finset.univ : Finset (Fin n)), { ω | M.g (α i) (V i) (FH.H.η ω) } := by
      ext ω; simp
    rw [heq_inter]
    exact hres
  · -- Some index `i₀` has `M.g (α i₀) (V i₀) (FH.H.η ω) = False` for every `ω`!
    push Not at hvalid
    obtain ⟨i₀, hne_dum, hno_trans⟩ := hvalid
    have hempty : E ∩ ⋂ i : Fin n, { ω | M.g (α i) (V i) (FH.H.η ω) } = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hall⟩
      have hg := hall i₀
      cases hα : α i₀ with
      | killer =>
        simp only [M, hα, pcaBasicMedium] at hg
      | dummy => exact hne_dum hα
      | trans r s =>
        simp only [M, hα, pcaBasicMedium] at hg
        rcases hg with ⟨x, m, hV, _, _⟩
        exact hno_trans r s x m hα hV
      | constCheck x u =>
        simp only [M, hα, pcaBasicMedium] at hg
        rcases hg with ⟨_, hu0, hne⟩
        have hk_lo : (Nat.floor ((u : ℝ) / T) : ℝ) * T ≤ (u : ℝ) :=
          (le_div_iff₀ hPCA.hT).mp (Nat.floor_le (div_nonneg hu0 (le_of_lt hPCA.hT)))
        have hk_hi : (u : ℝ) < (((Nat.floor ((u : ℝ) / T) + 1 : ℕ) : ℝ) * T) := by
          have h1 : (u : ℝ) / T < (Nat.floor ((u : ℝ) / T) : ℝ) + 1 :=
            Nat.lt_floor_add_one ((u : ℝ) / T)
          have h2 : (u : ℝ) < ((Nat.floor ((u : ℝ) / T) : ℝ) + 1) * T := (div_lt_iff₀ hPCA.hT).mp h1
          simpa [Nat.cast_add, Nat.cast_one] using h2
        exact hne (hPCA.piecewise_const ω x (Nat.floor ((u : ℝ) / T)) (u : ℝ) hk_lo hk_hi)
    rw [hempty, measure_empty]
    exact bot_le

/-! #### Discrete Proposition 7.17 (Chebyshev & Bernoulli Switching-Count Bounds for `PCA(P, B, T)`) -/

/-- Exact Chebyshev / Bernoulli bound used in Proposition 7.17 for discrete `PCA(P, B, T)`. -/
noncomputable def pcaSwitchBound {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) (M k₀ : ℕ) (isUpper : Bool) : ℝ :=
  if isUpper then
    let μ := (M : ℝ) * maxProbSet P K
    if k₀ = 1 then min 1 μ
    else if μ < (k₀ : ℝ) then min 1 (μ / ((k₀ : ℝ) - μ) ^ 2)
    else 1
  else
    let μ := (M : ℝ) * minProbSet P K
    if (k₀ : ℝ) < μ then min 1 (μ / (μ - (k₀ : ℝ)) ^ 2)
    else 1

theorem pcaSwitchBound_nonneg {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) (M k₀ : ℕ) (isUpper : Bool) :
    0 ≤ pcaSwitchBound P K M k₀ isUpper := by
  unfold pcaSwitchBound
  cases isUpper with
  | true =>
    have hμ : 0 ≤ (M : ℝ) * maxProbSet P K := mul_nonneg (Nat.cast_nonneg M) (maxProbSet_nonneg P K)
    simp only [ite_true]
    split_ifs
    · exact le_min zero_le_one hμ
    · exact le_min zero_le_one (div_nonneg hμ (sq_nonneg _))
    · exact zero_le_one
  | false =>
    have hμ : 0 ≤ (M : ℝ) * minProbSet P K := mul_nonneg (Nat.cast_nonneg M) (minProbSet_nonneg P K)
    simp only [Bool.false_eq_true, ite_false]
    split_ifs
    · exact le_min zero_le_one (div_nonneg hμ (sq_nonneg _))
    · exact zero_le_one

theorem pcaSwitchBound_le_one {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (K : LocalSubsetFn S) (M k₀ : ℕ) (isUpper : Bool) :
    pcaSwitchBound P K M k₀ isUpper ≤ 1 := by
  unfold pcaSwitchBound
  cases isUpper with
  | true =>
    simp only [ite_true]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact le_rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

/-- Condition type for discrete switching-count bounds (Proposition 7.17 for `PCA(P, B, T)`). -/
inductive PCASwitchCond (S : Type) : Type
  | killer
  | dummy
  | upper (K : LocalSubsetFn S) (M k₀ : ℕ)
  | lower (K : LocalSubsetFn S) (M k₀ : ℕ)

/-- Discrete switching-count constraint medium for `PCA(P, B, T)` with Chebyshev & Bernoulli bounds. -/
noncomputable def pcaSwitchMedium {S : Type} [Fintype S] [Nonempty S]
    (P : TransitionMatrix S) (B : ℕ) (T : ℝ) (hT : 0 < T) : ConstraintMedium S where
  CondType := PCASwitchCond S
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .upper K M k₀ => ∃ x m, IsGridSiteRect T V x m (m + M) ∧ 0 < M ∧ k₀ ≤ hitCount B T K η x m (m + M)
    | .lower K M k₀ => ∃ x m, IsGridSiteRect T V x m (m + M) ∧ 0 < M ∧ hitCount B T K η x m (m + M) ≤ k₀
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .upper K M k₀ => pcaSwitchBound P K M k₀ true
    | .lower K M k₀ => pcaSwitchBound P K M k₀ false
  b_nonneg a := by
    cases a with
    | killer => exact le_rfl
    | dummy => exact zero_le_one
    | upper K M k₀ => exact pcaSwitchBound_nonneg P K M k₀ true
    | lower K M k₀ => exact pcaSwitchBound_nonneg P K M k₀ false
  b_le_one a := by
    cases a with
    | killer => exact zero_le_one
    | dummy => exact le_rfl
    | upper K M k₀ => exact pcaSwitchBound_le_one P K M k₀ true
    | lower K M k₀ => exact pcaSwitchBound_le_one P K M k₀ false
  g_killer _ _ := by simp
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | upper K M k₀ =>
      rintro ⟨x, m, hV, hM, _⟩
      have hmem : (x, (((m + M : ℕ) : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (m : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + M)
        exact ⟨rfl, mul_lt_mul_of_pos_right hlt hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | lower K M k₀ =>
      rintro ⟨x, m, hV, hM, _⟩
      have hmem : (x, (((m + M : ℕ) : ℝ) * T)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (m : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + M)
        exact ⟨rfl, mul_lt_mul_of_pos_right hlt hT, le_rfl⟩
      rw [hempty] at hmem; exact hmem

/-- **Discrete Proposition 7.17:** Every trajectory of `PCA(P, B, T)` is a strong trajectory of
`pcaSwitchMedium P B T hT` (Chebyshev upper/lower tail bounds and `k₀ = 1` Bernoulli bound). -/
theorem proposition_7_17_pca {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {B : ℕ} {T : ℝ} {FH : FilteredHistory S}
    (hPCA : IsPCABTTrajectory P B T FH) :
    (pcaSwitchMedium P B T hPCA.hT).IsStrongTrajectory FH := by
  let emb : PCASwitchCond S → PCACombinedCond S
    | .killer => .killer
    | .dummy => .dummy
    | .upper K M k₀ => .switchUpper K M k₀
    | .lower K M k₀ => .switchLower K M k₀
  refine hPCA.isStrongTrajectory_combined.of_embed emb ?_ ?_
  · intro a v η h; cases a <;> exact h
  · intro a
    cases a with
    | killer => exact le_rfl
    | dummy => exact le_rfl
    | upper K M k₀ =>
      simp only [pcaCombinedMedium, pcaSwitchMedium, ConstraintMedium.bENN, emb, pcaSwitchBound, ite_true]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp0 := maxProbSet_nonneg P K
      have hp1 := maxProbSet_le_one P K
      split_ifs with h1 h2
      · subst h1
        exact le_min (binomTailUpper_le_one hp0 hp1 M 1) (binomTailUpper_one_le hp0 hp1 M)
      · exact le_min (binomTailUpper_le_one hp0 hp1 M k₀) (binomTailUpper_le_chebyshev hp0 hp1 h2)
      · exact binomTailUpper_le_one hp0 hp1 M k₀
    | lower K M k₀ =>
      simp only [pcaCombinedMedium, pcaSwitchMedium, ConstraintMedium.bENN, emb, pcaSwitchBound,
        Bool.false_eq_true, ite_false]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp0 := minProbSet_nonneg P K
      have hp1 := minProbSet_le_one P K
      split_ifs with h1
      · exact le_min (binomTailLower_le_one hp0 hp1 M k₀) (binomTailLower_le_chebyshev hp0 hp1 h1)
      · exact binomTailLower_le_one hp0 hp1 M k₀

/-! #### Deterministic-Window Canonical Simulations (`DetCanonicalSimMap`) -/

/-- A deterministic-window canonical simulation (special case of Definition 7.13 where each
sub-condition `(β_{i,j}, W_{i,j})` is a deterministic local condition inside `v` starting at the
parent stopping time `P*.σ`, allowing sub-windows whose time projection touches `v.tLo`). -/
structure DetCanonicalSimMap {S S' : Type*} (M : ConstraintMedium S) (M' : ConstraintMedium S')
    (FH : FilteredHistory S) where
  map : History 0 S → History 0 S'
  n : M'.CondType → SpaceTimeRect → ℕ
  k : ∀ a v, Fin (n a v) → ℕ
  cond : ∀ a v (i : Fin (n a v)), Fin (k a v i) → M.CondType
  rect : ∀ a v (i : Fin (n a v)), Fin (k a v i) → SpaceTimeRect
  c : ∀ a v (i : Fin (n a v)), Fin (k a v i) → ℝ≥0∞
  c_ne_top : ∀ a v i j, c a v i j ≠ ⊤
  b_le_c : ∀ a v i j, M.bENN (cond a v i j) ≤ c a v i j
  rect_sub : ∀ a v i j, (rect a v i j).toSet ⊆ v.toSet
  branch_disjoint : ∀ a v i, Pairwise fun j₁ j₂ =>
    Disjoint (rect a v i j₁).toSet (rect a v i j₂).toSet
  g_le : ∀ a v, ∀ᵐ ω ∂FH.H.μ,
    M'.g a v (map (FH.H.η ω)) →
      ∃ i : Fin (n a v), ∀ j : Fin (k a v i),
        M.g (cond a v i j) (rect a v i j) (FH.H.η ω)
  b_ge : ∀ a v, ∑ i : Fin (n a v), ∏ j : Fin (k a v i), c a v i j ≤ M'.bENN a

/-- Every `DetCanonicalSimMap` preserves strong trajectories (same proof architecture as
`theorem_7_2`, keeping the parent stopping time `P*.σ` on all deterministic sub-windows). -/
theorem DetCanonicalSimMap.preserves_strong {S S' : Type*} {M : ConstraintMedium S}
    {M' : ConstraintMedium S'} {FH : FilteredHistory S}
    (Φ : DetCanonicalSimMap M M' FH)
    (hM : M.EventsMeasurable FH)
    (hM' : M'.EventsMeasurable (FH.map Φ.map))
    (hStrong : M.IsStrongTrajectory FH) :
    M'.IsStrongTrajectory (FH.map Φ.map) := by
  classical
  intro J u hu0 hJu L TStar hTStar_val hTStar_disj E hE
  -- Helper: lift a finite-range leaf `(P', cStar)` with range inside `F`.
  have hlift_fin : ∀ (P' : ConstraintProcess M' (FH.map Φ.map) J)
      (cStar : FH.H.Ω → ℝ≥0∞)
      (hc_meas : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _ cStar)
      (hP'_b : ∀ ω, M'.bENN (P'.α ω) ≤ cStar ω)
      (F : Finset (M'.CondType × SpaceTimeRect))
      (hF : ∀ ω, (P'.α ω, P'.V ω) ∈ F),
      ∃ T' : ConstraintTree M FH J,
        T'.Valid ∧
        (∀ ω, T'.startTime ω = P'.σ ω) ∧
        (∀ ω, (T'.envelope ω).toSet ⊆ (P'.V ω).toSet) ∧
        (∀ᵐ ω ∂FH.H.μ, (ConstraintTree.leaf P' cStar).eval ω ≤ T'.eval ω) := by
    intro P' cStar hc_meas hP'_b F hF
    let nMax : ℕ := F.sup (fun p => Φ.n p.1 p.2)
    let kMax : ℕ := F.sup (fun p => (Finset.univ : Finset (Fin (Φ.n p.1 p.2))).sup (fun i => Φ.k p.1 p.2 i))
    let βBar : Fin nMax → Fin kMax → FH.H.Ω → M.CondType := fun i j ω =>
      if hi : i.1 < Φ.n (P'.α ω) (P'.V ω) then
        if hj : j.1 < Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ then
          Φ.cond (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else M.dummy
      else M.killer
    let WBar : Fin nMax → Fin kMax → FH.H.Ω → SpaceTimeRect := fun i j ω =>
      if hi : i.1 < Φ.n (P'.α ω) (P'.V ω) then
        if hj : j.1 < Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ then
          Φ.rect (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else SpaceTimeRect.empty
      else SpaceTimeRect.empty
    let cBar : Fin nMax → Fin kMax → FH.H.Ω → ℝ≥0∞ := fun i j ω =>
      if hi : i.1 < Φ.n (P'.α ω) (P'.V ω) then
        if hj : j.1 < Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ then
          Φ.c (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else 1
      else 0
    let subProc : Fin nMax → Fin kMax → ConstraintProcess M FH J := fun i j =>
      { σ := P'.σ
        hσ := P'.hσ
        σ_mem := P'.σ_mem
        α := βBar i j
        V := WBar i j
        countable_range := by
          let img : Finset (M.CondType × SpaceTimeRect) := F.image fun p =>
            if hi : i.1 < Φ.n p.1 p.2 then
              if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then
                (Φ.cond p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩, Φ.rect p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩)
              else (M.dummy, SpaceTimeRect.empty)
            else (M.killer, SpaceTimeRect.empty)
          refine img.countable_toSet.mono ?_
          rintro _ ⟨ω, rfl⟩
          simp only [Finset.mem_coe, img, Finset.mem_image]
          refine ⟨(P'.α ω, P'.V ω), hF ω, ?_⟩
          simp only [βBar, WBar]
          split_ifs <;> rfl
        measurable_pair := fun b w => by
          let S_hit : Finset (M'.CondType × SpaceTimeRect) := F.filter fun p =>
            (if hi : i.1 < Φ.n p.1 p.2 then
              if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then
                Φ.cond p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
              else M.dummy
            else M.killer) = b ∧
            (if hi : i.1 < Φ.n p.1 p.2 then
              if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then
                Φ.rect p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
              else SpaceTimeRect.empty
            else SpaceTimeRect.empty) = w
          have heq : { ω | βBar i j ω = b ∧ WBar i j ω = w } =
              ⋃ p ∈ (S_hit : Set (M'.CondType × SpaceTimeRect)),
                { ω | P'.α ω = p.1 ∧ P'.V ω = p.2 } := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_coe,
              S_hit, Finset.mem_filter]
            constructor
            · intro hbw
              exact ⟨(P'.α ω, P'.V ω), ⟨hF ω, hbw⟩, rfl, rfl⟩
            · rintro ⟨⟨a, v⟩, ⟨_, hbw⟩, rfl, rfl⟩
              exact hbw
          rw [heq]
          exact MeasurableSet.biUnion (m := FH.ℱ.stoppedSigma P'.σ P'.hσ)
            S_hit.countable_toSet fun p _ => P'.measurable_pair p.1 p.2
        time_subset := fun ω t ht => by
          simp only [WBar] at ht
          split_ifs at ht with hi hj
          · rcases ht with ⟨x, hx⟩
            exact P'.time_subset ω t ⟨x, Φ.rect_sub (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩ hx⟩
          · simp [SpaceTimeRect.empty_timeProj] at ht
          · simp [SpaceTimeRect.empty_timeProj] at ht }
    let wBar : Fin nMax → FH.H.Ω → ℝ≥0∞ := fun i ω =>
      if i.1 < Φ.n (P'.α ω) (P'.V ω) then (∏ j : Fin kMax, cBar i j ω) / cStar ω else 0
    let T' : ConstraintTree M FH J :=
      .branch P'.σ P'.hσ P'.V nMax wBar (fun _ => kMax)
        (fun i j => .leaf (subProc i j) (cBar i j))
    have hmeas_idx : ∀ p, @MeasurableSet FH.H.Ω (FH.ℱ.stoppedSigma P'.σ P'.hσ)
        { ω | (P'.α ω, P'.V ω) = p } := by
      intro p
      have heq : { ω | (P'.α ω, P'.V ω) = p } = { ω | P'.α ω = p.1 ∧ P'.V ω = p.2 } := by
        ext ω; simp [Prod.ext_iff]
      rw [heq]; exact P'.measurable_pair p.1 p.2
    have hcBar_meas : ∀ i j, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _ (cBar i j) := fun i j =>
      CanonicalSimMap.measurable_of_finPartition (mΩ := FH.ℱ.stoppedSigma P'.σ P'.hσ) F
        (fun ω => (P'.α ω, P'.V ω)) hF hmeas_idx
        (fun p => if hi : i.1 < Φ.n p.1 p.2 then
          if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then Φ.c p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1 else 0)
    have hprod_cBar : ∀ ω (i : Fin nMax) (hi : i.1 < Φ.n (P'.α ω) (P'.V ω)),
        ∏ j : Fin kMax, cBar i j ω =
          ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩), Φ.c (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ j := by
      intro ω i hi
      have hk_le : Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ≤ kMax :=
        le_trans (Finset.le_sup (Finset.mem_univ (⟨i.1, hi⟩ : Fin (Φ.n (P'.α ω) (P'.V ω)))))
          (Finset.le_sup (f := fun p => (Finset.univ : Finset (Fin (Φ.n p.1 p.2))).sup (fun i' => Φ.k p.1 p.2 i')) (hF ω))
      have h1 : ∏ j : Fin kMax, cBar i j ω =
          ∏ j ∈ (Finset.univ : Finset (Fin kMax)).filter (fun j => j.1 < Φ.k (P'.α ω) (P'.V ω) ⟨i.1, hi⟩),
            cBar i j ω := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [cBar, hi, hj]
      rw [h1]
      refine (Finset.prod_nbij (fun j => ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩) ?_ ?_ ?_ ?_).symm
      · intro j _; simp [j.2]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro j _; simp [cBar, hi, j.2]
    refine ⟨T', ?_, fun _ => rfl, fun _ => subset_rfl, ?_⟩
    · refine ⟨P'.σ_mem, P'.time_subset, ?_, ?_, ?_, fun _ _ _ => le_rfl, ?_, ?_⟩
      · intro i
        have hnum_meas : @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma P'.σ P'.hσ) _
            (fun ω => if i.1 < Φ.n (P'.α ω) (P'.V ω) then ∏ j : Fin kMax, cBar i j ω else 0) :=
          CanonicalSimMap.measurable_of_finPartition (mΩ := FH.ℱ.stoppedSigma P'.σ P'.hσ) F
            (fun ω => (P'.α ω, P'.V ω)) hF hmeas_idx
            (fun p => if i.1 < Φ.n p.1 p.2 then
              ∏ j : Fin kMax, (if hi : i.1 < Φ.n p.1 p.2 then
                if hj : j.1 < Φ.k p.1 p.2 ⟨i.1, hi⟩ then Φ.c p.1 p.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 1 else 0)
            else 0)
        have hfun : wBar i = fun ω =>
            (if i.1 < Φ.n (P'.α ω) (P'.V ω) then ∏ j : Fin kMax, cBar i j ω else 0) / cStar ω := by
          funext ω; simp only [wBar]; split_ifs <;> simp
        rw [hfun]
        let _ : MeasurableSpace FH.H.Ω := FH.ℱ.stoppedSigma P'.σ P'.hσ
        exact hnum_meas.div hc_meas
      · intro ω
        have hn_le : Φ.n (P'.α ω) (P'.V ω) ≤ nMax := Finset.le_sup (f := fun p => Φ.n p.1 p.2) (hF ω)
        have hsum_div : ∑ i : Fin nMax, wBar i ω =
            (∑ i : Fin (Φ.n (P'.α ω) (P'.V ω)), ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) i), Φ.c (P'.α ω) (P'.V ω) i j) / cStar ω := by
          simp only [wBar]
          rw [ENNReal.sum_div, ← Finset.sum_filter]
          refine (Finset.sum_nbij (fun i => ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩) ?_ ?_ ?_ ?_).symm
          · intro i _; simp [i.2]
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro i _; rw [hprod_cBar ω ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ i.2]
        rw [hsum_div]
        have hnum_le := le_trans (Φ.b_ge (P'.α ω) (P'.V ω)) (hP'_b ω)
        by_cases hc0 : cStar ω = 0
        · have hnum0 : ∑ i : Fin (Φ.n (P'.α ω) (P'.V ω)), ∏ j : Fin (Φ.k (P'.α ω) (P'.V ω) i), Φ.c (P'.α ω) (P'.V ω) i j = 0 :=
            le_antisymm (hc0 ▸ hnum_le) bot_le
          simp [hnum0, hc0]
        · by_cases hct : cStar ω = ⊤
          · simp [hct]
          · rw [ENNReal.div_le_iff hc0 hct, one_mul]; exact hnum_le
      · intro i j
        refine ⟨hcBar_meas i j, fun ω => ?_⟩
        simp only [subProc, βBar, cBar]
        split_ifs with hi hj
        · exact Φ.b_le_c (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · simp
        · simp
      · intro i j ω
        simp only [ConstraintTree.envelope, subProc, WBar]
        split_ifs with hi hj
        · exact Φ.rect_sub (P'.α ω) (P'.V ω) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · simp
        · simp
      · intro i ω j₁ j₂ hne
        simp only [ConstraintTree.envelope, subProc, WBar]
        split_ifs with hi hj₁ hj₂
        · exact Φ.branch_disjoint (P'.α ω) (P'.V ω) ⟨i.1, hi⟩
            (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · simp
        · simp
        · simp
        · simp
    · -- Almost everywhere domination `leaf P' cStar ≤ T'`.
      have hae_g : ∀ᵐ ω ∂FH.H.μ, ∀ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
          M'.g p.1 p.2 (Φ.map (FH.H.η ω)) →
            ∃ i : Fin (Φ.n p.1 p.2), ∀ j : Fin (Φ.k p.1 p.2 i),
              M.g (Φ.cond p.1 p.2 i j) (Φ.rect p.1 p.2 i j) (FH.H.η ω) := by
        rw [ae_ball_iff F.countable_toSet]; intro p _; exact Φ.g_le p.1 p.2
      have hae_zero : ∀ᵐ ω ∂FH.H.μ, ∀ p ∈ (F : Set (M'.CondType × SpaceTimeRect)),
          ∀ (i : Fin (Φ.n p.1 p.2)) (j : Fin (Φ.k p.1 p.2 i)),
            Φ.c p.1 p.2 i j = 0 → (P'.α ω = p.1 ∧ P'.V ω = p.2) →
              ¬ M.g (Φ.cond p.1 p.2 i j) (Φ.rect p.1 p.2 i j) (FH.H.η ω) := by
        rw [ae_ball_iff F.countable_toSet]; intro p _
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
        by_cases hc0 : Φ.c p.1 p.2 i j = 0
        · let Q : ConstraintProcess M FH J :=
            { σ := P'.σ, hσ := P'.hσ, σ_mem := P'.σ_mem
              α := fun ω => if P'.α ω = p.1 ∧ P'.V ω = p.2 then Φ.cond p.1 p.2 i j else M.killer
              V := fun ω => if P'.α ω = p.1 ∧ P'.V ω = p.2 then Φ.rect p.1 p.2 i j else SpaceTimeRect.empty
              countable_range := by
                refine (Set.to_countable {(Φ.cond p.1 p.2 i j, Φ.rect p.1 p.2 i j), (M.killer, SpaceTimeRect.empty)}).mono ?_
                rintro _ ⟨ω, rfl⟩; dsimp only; split_ifs <;> simp
              measurable_pair := fun b w => by
                have heq : { ω | (if P'.α ω = p.1 ∧ P'.V ω = p.2 then Φ.cond p.1 p.2 i j else M.killer) = b ∧
                                 (if P'.α ω = p.1 ∧ P'.V ω = p.2 then Φ.rect p.1 p.2 i j else SpaceTimeRect.empty) = w } =
                    (if Φ.cond p.1 p.2 i j = b ∧ Φ.rect p.1 p.2 i j = w then { ω | P'.α ω = p.1 ∧ P'.V ω = p.2 } else ∅) ∪
                    (if M.killer = b ∧ SpaceTimeRect.empty = w then { ω | P'.α ω = p.1 ∧ P'.V ω = p.2 }ᶜ else ∅) := by
                  ext ω; by_cases hp : P'.α ω = p.1 ∧ P'.V ω = p.2 <;> simp [hp]
                rw [heq]
                refine MeasurableSet.union (m := FH.ℱ.stoppedSigma P'.σ P'.hσ) ?_ ?_
                · split_ifs
                  · exact P'.measurable_pair p.1 p.2
                  · exact @MeasurableSet.empty _ (FH.ℱ.stoppedSigma P'.σ P'.hσ)
                · split_ifs
                  · exact MeasurableSet.compl (m := FH.ℱ.stoppedSigma P'.σ P'.hσ) (P'.measurable_pair p.1 p.2)
                  · exact @MeasurableSet.empty _ (FH.ℱ.stoppedSigma P'.σ P'.hσ)
              time_subset := fun ω t ht => by
                split_ifs at ht with hp
                · rcases ht with ⟨x, hx⟩
                  have hx' := Φ.rect_sub p.1 p.2 i j hx
                  rw [← hp.2] at hx'
                  exact P'.time_subset ω t ⟨x, hx'⟩
                · simp [SpaceTimeRect.empty_timeProj] at ht }
          have hQb0 : ∀ ω, M.bENN (Q.α ω) = 0 := fun ω => by
            simp only [Q]; split_ifs
            · exact le_antisymm (hc0 ▸ Φ.b_le_c p.1 p.2 i j) bot_le
            · simp
          filter_upwards [hStrong.ae_zero_of_bound_zero hM hu0 hJu Q hQb0] with ω hω _ hp hg
          apply hω; simp only [Q, hp, and_self, ite_true]; exact hg
        · exact Filter.Eventually.of_forall fun _ h0 => absurd h0 hc0
      filter_upwards [hae_g, hae_zero] with ω hω_g hω_zero
      by_cases hg : M'.g (P'.α ω) (P'.V ω) (Φ.map (FH.H.η ω))
      · obtain ⟨i₀, hi₀⟩ := hω_g (P'.α ω, P'.V ω) (hF ω) hg
        have hi₀_lt : i₀.1 < nMax := lt_of_lt_of_le i₀.2 (Finset.le_sup (f := fun p => Φ.n p.1 p.2) (hF ω))
        let i' : Fin nMax := ⟨i₀.1, hi₀_lt⟩
        have hc_pos : ∀ j : Fin kMax, cBar i' j ω ≠ 0 := by
          intro j h0
          simp only [cBar, i', i₀.2, dite_true] at h0
          split_ifs at h0 with hj
          · exact hω_zero (P'.α ω, P'.V ω) (hF ω) i₀ ⟨j.1, hj⟩ h0 ⟨rfl, rfl⟩ (hi₀ ⟨j.1, hj⟩)
          · exact one_ne_zero h0
        have hc_top : ∀ j : Fin kMax, cBar i' j ω ≠ ⊤ := by
          intro j
          simp only [cBar, i', i₀.2, dite_true]
          split_ifs with hj
          · exact Φ.c_ne_top (P'.α ω) (P'.V ω) i₀ ⟨j.1, hj⟩
          · exact ENNReal.one_ne_top
        have hg_all : ∀ j : Fin kMax, M.gInd (βBar i' j ω) (WBar i' j ω) (FH.H.η ω) = 1 := by
          intro j
          simp only [βBar, WBar, i', i₀.2, dite_true]
          split_ifs with hj
          · simp [ConstraintMedium.gInd, hi₀ ⟨j.1, hj⟩]
          · simp [ConstraintMedium.gInd, M.g_dummy]
        have hterm : wBar i' ω * ∏ j : Fin kMax, (M.gInd (βBar i' j ω) (WBar i' j ω) (FH.H.η ω) / cBar i' j ω) =
            1 / cStar ω := by
          simp only [wBar, i', i₀.2, ite_true, hg_all]
          have hprod_cancel : (∏ j : Fin kMax, cBar i' j ω) * (∏ j : Fin kMax, (1 / cBar i' j ω)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun j _ => ?_
            rw [one_div, ENNReal.mul_inv_cancel (hc_pos j) (hc_top j)]
          rw [ENNReal.div_eq_inv_mul, mul_assoc, hprod_cancel, mul_one, one_div]
        calc (ConstraintTree.leaf P' cStar).eval ω = 1 / cStar ω := by
              simp [ConstraintTree.eval, ConstraintMedium.gInd, hg]
          _ = wBar i' ω * ∏ j : Fin kMax, (M.gInd (βBar i' j ω) (WBar i' j ω) (FH.H.η ω) / cBar i' j ω) :=
              hterm.symm
          _ ≤ T'.eval ω :=
              Finset.single_le_sum (f := fun i => wBar i ω * ∏ j : Fin kMax, ((ConstraintTree.leaf (subProc i j) (cBar i j)).eval ω))
                (fun _ _ => bot_le) (Finset.mem_univ i')
      · simp [ConstraintTree.eval, ConstraintMedium.gInd, hg]
  -- Lift any truncated tree `T.trunc N` by structural induction, then pass `N → ∞` via `lintegral_iSup`.
  have hlift_trunc : ∀ (T : ConstraintTree M' (FH.map Φ.map) J) (N : ℕ),
      T.Valid →
      ∃ T' : ConstraintTree M FH J,
        T'.Valid ∧
        (∀ ω, T'.startTime ω = T.startTime ω) ∧
        (∀ ω, (T'.envelope ω).toSet ⊆ (T.envelope ω).toSet) ∧
        (∀ᵐ ω ∂FH.H.μ, (T.trunc N).eval ω ≤ T'.eval ω) := by
    intro T N hT
    induction T with
    | leaf P cStar =>
      rcases hT with ⟨hc_meas, hb_le⟩
      by_cases hne : (Set.range (fun ω => (P.α ω, P.V ω))).Nonempty
      · set enum := Classical.choose ((Set.countable_iff_exists_surjective hne).mp P.countable_range)
        let F0 : Finset (M'.CondType × SpaceTimeRect) := (Finset.range (N + 1)).image (fun n => (enum n).1)
        let P' := P.truncateFinset F0
        let F : Finset (M'.CondType × SpaceTimeRect) := insert (M'.killer, SpaceTimeRect.empty) F0
        have hF : ∀ ω, (P'.α ω, P'.V ω) ∈ F := fun ω => by
          simp only [P', ConstraintProcess.truncateFinset, F]
          split_ifs with h
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert_self _ _
        have hP'_b : ∀ ω, M'.bENN (P'.α ω) ≤ cStar ω := fun ω => by
          simp only [P', ConstraintProcess.truncateFinset]
          split_ifs
          · exact hb_le ω
          · simp
        obtain ⟨T', hT'_val, hst, henv, hae⟩ := hlift_fin P' cStar hc_meas hP'_b F hF
        refine ⟨T', hT'_val, hst, fun ω => ?_, ?_⟩
        · refine Set.Subset.trans (henv ω) ?_
          simp only [P', ConstraintProcess.truncateFinset]
          split_ifs
          · exact subset_rfl
          · simp
        · filter_upwards [hae] with ω hω
          simpa only [ConstraintTree.trunc, hne, dite_true, P', F0, enum] using hω
      · have hP_b : ∀ ω, M'.bENN (P.α ω) ≤ cStar ω := hb_le
        have hF : ∀ ω, (P.α ω, P.V ω) ∈ (∅ : Finset (M'.CondType × SpaceTimeRect)) := fun ω =>
          False.elim (hne ⟨(P.α ω, P.V ω), ω, rfl⟩)
        obtain ⟨T', hT'_val, hst, henv, hae⟩ := hlift_fin P cStar hc_meas hP_b ∅ hF
        refine ⟨T', hT'_val, hst, henv, ?_⟩
        filter_upwards [hae] with ω hω
        simpa only [ConstraintTree.trunc, hne, dite_false] using hω
    | branch σ hσ env m w k sub ih =>
      rcases hT with ⟨hσJ, henvJ, hw_meas, hw_sum, hsub_val, hsub_st, hsub_env, hsub_disj⟩
      choose sub' hsub'_val hsub'_st hsub'_env hsub'_ae using fun i j => ih i j (hsub_val i j)
      refine ⟨.branch σ hσ env m w k sub', ?_, fun _ => rfl, fun _ => subset_rfl, ?_⟩
      · refine ⟨hσJ, henvJ, hw_meas, hw_sum, hsub'_val, ?_, ?_, ?_⟩
        · intro i j ω; rw [hsub'_st i j ω]; exact hsub_st i j ω
        · intro i j ω; exact Set.Subset.trans (hsub'_env i j ω) (hsub_env i j ω)
        · intro i ω j₁ j₂ hne
          exact (hsub_disj i ω hne).mono (hsub'_env i j₁ ω) (hsub'_env i j₂ ω)
      · have hae_all : ∀ᵐ ω ∂FH.H.μ, ∀ i j, ((sub i j).trunc N).eval ω ≤ (sub' i j).eval ω := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hsub'_ae i j
        filter_upwards [hae_all] with ω hω
        simp only [ConstraintTree.trunc, ConstraintTree.eval]
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun j _ => hω i j) bot_le
  have htrunc_le : ∀ N : ℕ,
      ∫⁻ ω in E, (∏ l : Fin L, ((TStar l).trunc N).eval ω) ∂FH.H.μ ≤ FH.H.μ E := by
    intro N
    choose T' hT'_val _ hT'_env hT'_ae using fun l => hlift_trunc (TStar l) N (hTStar_val l)
    have hae : ∀ᵐ ω ∂FH.H.μ, (∏ l, ((TStar l).trunc N).eval ω) ≤ ∏ l, (T' l).eval ω := by
      have hall : ∀ᵐ ω ∂FH.H.μ, ∀ l, ((TStar l).trunc N).eval ω ≤ (T' l).eval ω :=
        ae_all_iff.mpr hT'_ae
      filter_upwards [hall] with ω hω
      exact Finset.prod_le_prod fun l _ => hω l
    calc ∫⁻ ω in E, (∏ l, ((TStar l).trunc N).eval ω) ∂FH.H.μ
        ≤ ∫⁻ ω in E, (∏ l, (T' l).eval ω) ∂FH.H.μ := lintegral_mono_ae (ae_restrict_of_ae hae)
      _ ≤ FH.H.μ E :=
          hStrong J u hu0 hJu T' hT'_val
            (fun ω l₁ l₂ hne => (hTStar_disj ω hne).mono (hT'_env l₁ ω) (hT'_env l₂ ω)) E hE
  have hmeas_N : ∀ N, Measurable (fun ω => ∏ l : Fin L, ((TStar l).trunc N).eval ω) := fun N =>
    Finset.measurable_prod Finset.univ fun l _ =>
      ConstraintTree.measurable_eval hM' (ConstraintTree.trunc_valid (hTStar_val l) N)
  have hmono_N : Monotone (fun N ω => ∏ l : Fin L, ((TStar l).trunc N).eval ω) := fun N₁ N₂ hle ω =>
    Finset.prod_le_prod fun l _ => ConstraintTree.trunc_eval_mono (TStar l) hle ω
  have hsup_eq : (fun ω => ∏ l : Fin L, (TStar l).eval ω) =
      fun ω => ⨆ N : ℕ, ∏ l : Fin L, ((TStar l).trunc N).eval ω := by
    funext ω
    choose Nl hNl using fun l => ConstraintTree.trunc_eval_eventually_eq (TStar l) ω
    let N0 : ℕ := Finset.univ.sup Nl
    refine le_antisymm ?_ (iSup_le fun N => Finset.prod_le_prod fun l _ => by
      obtain ⟨N₁, hN₁⟩ := (TStar l).trunc_eval_eventually_eq ω
      rw [← hN₁ (max N N₁) (le_max_right _ _)]
      exact (TStar l).trunc_eval_mono (le_max_left _ _) ω)
    calc ∏ l : Fin L, (TStar l).eval ω
        = ∏ l : Fin L, ((TStar l).trunc N0).eval ω :=
          Finset.prod_congr rfl fun l _ => (hNl l N0 (Finset.le_sup (f := Nl) (Finset.mem_univ l))).symm
      _ ≤ ⨆ N : ℕ, ∏ l : Fin L, ((TStar l).trunc N).eval ω :=
          le_iSup (fun N => ∏ l : Fin L, ((TStar l).trunc N).eval ω) N0
  rw [hsup_eq, lintegral_iSup hmeas_N hmono_N]
  exact iSup_le htrunc_le

/-! #### Example 7.14 (Two-Fault Canonical Simulation, pp. 68–69) -/

/-- Condition type for Example 7.14 (`T₁ = {α₁}` or `T₂ = {α₂}` plus `killer`/`dummy`). -/
inductive SingleFaultCond : Type
  | killer
  | dummy
  | fault
  deriving DecidableEq

/-- A coarse space-time window `[m*B₂ - B₂, m*B₂ + 2*B₂) × (n*T₂ - 2*T₂, n*T₂]` in Example 7.14. -/
def ex714Window (B₂ : ℕ) (T₂ : ℝ) (m : ℤ) (n : ℕ) : SpaceTimeRect :=
  { xLo := ((m - 1) * (B₂ : ℤ) : ℝ)
    xHi := ((m + 2) * (B₂ : ℤ) : ℝ)
    tLo := (((n : ℤ) - 2 : ℤ) : ℝ) * T₂
    tHi := (n : ℝ) * T₂ }

/-- A fine cell window `[m'*B₁, (m'+1)*B₁) × ((n'-1)*T₁, n'*T₁]` in Example 7.14. -/
def ex714FineCell (B₁ : ℕ) (T₁ : ℝ) (m' : ℤ) (n' : ℕ) : SpaceTimeRect :=
  { xLo := (m' * (B₁ : ℤ) : ℝ)
    xHi := ((m' + 1) * (B₁ : ℤ) : ℝ)
    tLo := (((n' : ℤ) - 1 : ℤ) : ℝ) * T₁
    tHi := (n' : ℝ) * T₁ }

/-- Fine medium `M₁` of Example 7.14: `g₁(fault, [m'B₁, (m'+1)B₁) × ((n'-1)T₁, n'T₁], η)` iff
`n' > 0` and `η (m' B₁) (n' T₁) = true`, with `b₁(fault) = ε`. -/
noncomputable def ex714FineMedium (B₁ : ℕ) (T₁ ε : ℝ) (hB₁ : 0 < B₁) (hT₁ : 0 < T₁)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ConstraintMedium Bool where
  CondType := SingleFaultCond
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .fault => ∃ (m' : ℤ) (n' : ℕ), 0 < n' ∧ V = ex714FineCell B₁ T₁ m' n' ∧
        η (m' * (B₁ : ℤ)) ((n' : ℝ) * T₁) = true
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .fault => ε
  b_nonneg a := by cases a <;> [exact le_rfl; exact zero_le_one; exact hε0]
  b_le_one a := by cases a <;> [exact zero_le_one; exact le_rfl; exact hε1]
  g_killer _ _ := by simp
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | fault =>
      rintro ⟨m', n', hn', rfl, _⟩
      have hmem : (m' * (B₁ : ℤ), (n' : ℝ) * T₁) ∈ (ex714FineCell B₁ T₁ m' n').toSet := by
        simp only [ex714FineCell, SpaceTimeRect.toSet, Set.mem_ofPred_eq]
        refine ⟨by push_cast; exact le_rfl, ?_, ?_, le_rfl⟩
        · have hB : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast hB₁
          push_cast; linarith
        · have h1 : (((n' : ℤ) - 1 : ℤ) : ℝ) < (n' : ℝ) := by push_cast; linarith
          exact mul_lt_mul_of_pos_right h1 hT₁
      rw [hempty] at hmem; exact hmem

/-- Exact number of unordered distinct pairs among `6 Q₁ U₁` fine space-time points in Example 7.14:
`C(6 Q₁ U₁, 2) = 3 Q₁ U₁ (6 Q₁ U₁ - 1)`.
(Paper erratum on pp. 68–69: manuscript writes `N = 6 Q₁² U₁` and `3 Q₁ U₁ ε² > N ε²`, whereas the
box `[x - B₂, x + 2 B₂) × (t - 2 T₂, t]` contains `3 Q₁` spatial cells × `2 U₁` time steps =
`6 Q₁ U₁` fine points, yielding `C(6 Q₁ U₁, 2) = 3 Q₁ U₁ (6 Q₁ U₁ - 1)` unordered pairs.) -/
def ex714PairCount (Q₁ U₁ : ℕ) : ℕ :=
  (6 * Q₁ * U₁).choose 2

theorem ex714PairCount_eq (Q₁ U₁ : ℕ) :
    ex714PairCount Q₁ U₁ = 3 * Q₁ * U₁ * (6 * Q₁ * U₁ - 1) := by
  unfold ex714PairCount
  rw [Nat.choose_two_right]
  have h : 6 * Q₁ * U₁ = 2 * (3 * Q₁ * U₁) := by ring
  rw [h, mul_assoc, Nat.mul_div_right _ (by omega)]

/-- Coarse medium `M₂` of Example 7.14 with corrected failure bound
`b₂(fault) = min 1 (C(6 Q₁ U₁, 2) * ε²)`. -/
noncomputable def ex714CoarseMedium (B₁ Q₁ U₁ : ℕ) (T₁ ε : ℝ)
    (hB₁ : 0 < B₁) (hQ₁ : 0 < Q₁) (hU₁ : 0 < U₁) (hT₁ : 0 < T₁) :
    ConstraintMedium Bool where
  CondType := SingleFaultCond
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .fault => ∃ (m : ℤ) (n : ℕ), 2 ≤ n ∧ V = ex714Window (Q₁ * B₁) ((U₁ : ℝ) * T₁) m n ∧
        η (m * ((Q₁ * B₁ : ℕ) : ℤ)) ((n : ℝ) * ((U₁ : ℝ) * T₁)) = true
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .fault => min 1 ((ex714PairCount Q₁ U₁ : ℝ) * ε ^ 2)
  b_nonneg a := by
    cases a with
    | killer => exact le_rfl
    | dummy => exact zero_le_one
    | fault => exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  b_le_one a := by
    cases a with
    | killer => exact zero_le_one
    | dummy => exact le_rfl
    | fault => exact min_le_left _ _
  g_killer _ _ := by simp
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | fault =>
      rintro ⟨m, n, hn, rfl, _⟩
      have hB₂ : 0 < Q₁ * B₁ := Nat.mul_pos hQ₁ hB₁
      have hT₂ : 0 < (U₁ : ℝ) * T₁ := mul_pos (by exact_mod_cast hU₁) hT₁
      have hmem : ((m - 1) * ((Q₁ * B₁ : ℕ) : ℤ), (n : ℝ) * ((U₁ : ℝ) * T₁)) ∈
          (ex714Window (Q₁ * B₁) ((U₁ : ℝ) * T₁) m n).toSet := by
        simp only [ex714Window, SpaceTimeRect.toSet, Set.mem_ofPred_eq]
        refine ⟨by push_cast; exact le_rfl, ?_, ?_, le_rfl⟩
        · have hB : (0 : ℝ) < (Q₁ : ℝ) * (B₁ : ℝ) := by exact_mod_cast hB₂
          push_cast; linarith
        · have h1 : (((n : ℤ) - 2 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
          exact mul_lt_mul_of_pos_right h1 hT₂
      rw [hempty] at hmem; exact hmem

/-- Coarse simulation map `ϕ*` of Example 7.14: `η*(x, t) = true` iff `(x, t) = (m B₂, n T₂)` with
`n ≥ 2` and there exist two distinct fine points `(m'₁, n'₁) ≠ (m'₂, n'₂)` inside the
`3 Q₁ × 2 U₁` block of `(m, n)` where `η` is `true`. -/
noncomputable def ex714Map (B₁ Q₁ U₁ : ℕ) (T₁ : ℝ) (η : History 0 Bool) : History 0 Bool := by
  classical
  exact fun x t =>
    decide (∃ (m : ℤ) (n : ℕ), 2 ≤ n ∧ x = m * ((Q₁ * B₁ : ℕ) : ℤ) ∧
      t = (n : ℝ) * ((U₁ : ℝ) * T₁) ∧
      ∃ (p₁ p₂ : Fin (3 * Q₁) × Fin (2 * U₁)), p₁ ≠ p₂ ∧
        η ((((m - 1 : ℤ) * (Q₁ : ℤ) + (p₁.1.1 : ℤ)) * (B₁ : ℤ) : ℤ))
          ((((n - 2) * U₁ + p₁.2.1 + 1 : ℕ) : ℝ) * T₁) = true ∧
        η ((((m - 1 : ℤ) * (Q₁ : ℤ) + (p₂.1.1 : ℤ)) * (B₁ : ℤ) : ℤ))
          ((((n - 2) * U₁ + p₂.2.1 + 1 : ℕ) : ℝ) * T₁) = true)

/-- **Example 7.14 (with repaired pair count `C(6 Q₁ U₁, 2)`):**
For any strong trajectory `FH` of `M₁` (with measurable events) and `C(6 Q₁ U₁, 2) * ε² ≤ 1`,
`FH.map (ex714Map B₁ Q₁ U₁ T₁)` is a strong trajectory of `M₂` via `theorem_7_2`. -/
theorem example_7_14 {B₁ Q₁ U₁ : ℕ} {T₁ ε : ℝ}
    (hB₁ : 0 < B₁) (hQ₁ : 0 < Q₁) (hU₁ : 0 < U₁) (hT₁ : 0 < T₁)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hbound : (ex714PairCount Q₁ U₁ : ℝ) * ε ^ 2 ≤ 1)
    {FH : FilteredHistory Bool}
    (hStrong : (ex714FineMedium B₁ T₁ ε hB₁ hT₁ hε0 hε1).IsStrongTrajectory FH)
    (hM₁ : (ex714FineMedium B₁ T₁ ε hB₁ hT₁ hε0 hε1).EventsMeasurable FH)
    (hM₂ : (ex714CoarseMedium B₁ Q₁ U₁ T₁ ε hB₁ hQ₁ hU₁ hT₁).EventsMeasurable
      (FH.map (ex714Map B₁ Q₁ U₁ T₁))) :
    (ex714CoarseMedium B₁ Q₁ U₁ T₁ ε hB₁ hQ₁ hU₁ hT₁).IsStrongTrajectory
      (FH.map (ex714Map B₁ Q₁ U₁ T₁)) := by
  classical
  let M₁ := ex714FineMedium B₁ T₁ ε hB₁ hT₁ hε0 hε1
  let M₂ := ex714CoarseMedium B₁ Q₁ U₁ T₁ ε hB₁ hQ₁ hU₁ hT₁
  -- Enumerate unordered distinct pairs in `Fin (3 * Q₁) × Fin (2 * U₁)`.
  let Pt := Fin (3 * Q₁) × Fin (2 * U₁)
  let ePt : Pt ≃ Fin (6 * Q₁ * U₁) :=
    (finProdFinEquiv).trans (finCongr (by ring : (3 * Q₁) * (2 * U₁) = 6 * Q₁ * U₁))
  let pairs : Finset (Finset Pt) := (Finset.univ : Finset Pt).powersetCard 2
  have hpairs_card : pairs.card = ex714PairCount Q₁ U₁ := by
    simp only [pairs, ex714PairCount, Finset.card_powersetCard, Finset.card_univ, Pt,
      Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  let pairEquiv : Fin (ex714PairCount Q₁ U₁) ≃ pairs :=
    (Fintype.equivFinOfCardEq (by simp [hpairs_card])).symm
  -- Extract the two distinct elements of a 2-element Finset.
  have h2_mem : ∀ s : pairs, ∃ p₁ p₂ : Pt, p₁ ≠ p₂ ∧ s.1 = {p₁, p₂} := fun s =>
    Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.2).2
  let pairPt1 : Fin (ex714PairCount Q₁ U₁) → Pt := fun i => Classical.choose (h2_mem (pairEquiv i))
  let pairPt2 : Fin (ex714PairCount Q₁ U₁) → Pt := fun i => Classical.choose (Classical.choose_spec (h2_mem (pairEquiv i)))
  have hpair_spec : ∀ i, pairPt1 i ≠ pairPt2 i ∧ (pairEquiv i).1 = {pairPt1 i, pairPt2 i} := fun i =>
    Classical.choose_spec (Classical.choose_spec (h2_mem (pairEquiv i)))
  have hex_pair_idx : ∀ p₁ p₂ : Pt, p₁ ≠ p₂ →
      ∃ i : Fin (ex714PairCount Q₁ U₁), (pairPt1 i = p₁ ∧ pairPt2 i = p₂) ∨ (pairPt1 i = p₂ ∧ pairPt2 i = p₁) := by
    intro p₁ p₂ hne
    have hmem : ({p₁, p₂} : Finset Pt) ∈ pairs :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    let idx := pairEquiv.symm ⟨{p₁, p₂}, hmem⟩
    refine ⟨idx, ?_⟩
    have hEq : ({p₁, p₂} : Finset Pt) = {pairPt1 idx, pairPt2 idx} := by
      have h := (hpair_spec idx).2
      simpa [idx] using h
    have h1 : pairPt1 idx ∈ ({p₁, p₂} : Finset Pt) := by rw [hEq]; simp
    have h2 : pairPt2 idx ∈ ({p₁, p₂} : Finset Pt) := by rw [hEq]; simp
    have hne' := (hpair_spec idx).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne'
  have hB₂_pos : 0 < Q₁ * B₁ := Nat.mul_pos hQ₁ hB₁
  have hT₂_pos : 0 < (U₁ : ℝ) * T₁ := mul_pos (by exact_mod_cast hU₁) hT₁
  have hWin_unique : ∀ {m₁ m₂ : ℤ} {n₁ n₂ : ℕ},
      ex714Window (Q₁ * B₁) ((U₁ : ℝ) * T₁) m₁ n₁ = ex714Window (Q₁ * B₁) ((U₁ : ℝ) * T₁) m₂ n₂ →
      m₁ = m₂ ∧ n₁ = n₂ := by
    intro m₁ m₂ n₁ n₂ heq
    have hx := congrArg SpaceTimeRect.xLo heq
    have ht := congrArg SpaceTimeRect.tHi heq
    dsimp only [ex714Window] at hx ht
    have hB : ((Q₁ * B₁ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hB₂_pos
    have hm' : (m₁ : ℝ) - 1 = (m₂ : ℝ) - 1 := by
      push_cast at hx hB
      exact mul_right_cancel₀ hB hx
    have hm_r : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
    have hn' : (n₁ : ℝ) = (n₂ : ℝ) := mul_right_cancel₀ (ne_of_gt hT₂_pos) ht
    exact ⟨by exact_mod_cast hm_r, by exact_mod_cast hn'⟩
  -- Helper: fine cell of `(m, n, p)` lies inside `ex714Window`, and distinct `p₁ ≠ p₂` give disjoint fine cells.
  let fineOf : ℤ → ℕ → Pt → SpaceTimeRect := fun m n p =>
    ex714FineCell B₁ T₁ ((m - 1) * (Q₁ : ℤ) + (p.1.1 : ℤ)) ((n - 2) * U₁ + p.2.1 + 1)
  have hfine_sub : ∀ (m : ℤ) (n : ℕ) (hn : 2 ≤ n) (p : Pt),
      (fineOf m n p).toSet ⊆ (ex714Window (Q₁ * B₁) ((U₁ : ℝ) * T₁) m n).toSet := by
    intro m n hn p ⟨x, t⟩ ⟨hx1, hx2, ht1, ht2⟩
    simp only [fineOf, ex714FineCell, ex714Window, SpaceTimeRect.toSet, Set.mem_ofPred_eq] at hx1 hx2 ht1 ht2 ⊢
    have hB1 : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast hB₁
    have hp1_lo : (0 : ℝ) ≤ (p.1.1 : ℝ) := Nat.cast_nonneg _
    have hp1_hi : (p.1.1 : ℝ) + 1 ≤ (3 * Q₁ : ℝ) := by exact_mod_cast p.1.2
    have hp2_lo : (0 : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_nonneg _
    have hp2_hi : (p.2.1 : ℝ) + 1 ≤ (2 * U₁ : ℝ) := by exact_mod_cast p.2.2
    have hn_cast : (((n - 2 : ℕ) : ℝ)) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · push_cast at hx1 ⊢; nlinarith
    · push_cast at hx2 ⊢; nlinarith
    · push_cast at ht1 ⊢; rw [hn_cast] at ht1; nlinarith
    · push_cast at ht2 ⊢; rw [hn_cast] at ht2; nlinarith
  have hfine_disj : ∀ (m : ℤ) (n : ℕ) (p₁ p₂ : Pt), p₁ ≠ p₂ →
      Disjoint (fineOf m n p₁).toSet (fineOf m n p₂).toSet := by
    intro m n p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨hx1, hx2, ht1, ht2⟩ ⟨hx1', hx2', ht1', ht2'⟩
    simp only [fineOf, ex714FineCell] at hx1 hx2 ht1 ht2 hx1' hx2' ht1' ht2'
    have hB1 : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast hB₁
    have hx_eq : p₁.1.1 = p₂.1.1 := by
      have h1 : (((m - 1) * (Q₁ : ℤ) + (p₁.1.1 : ℤ) : ℤ) : ℝ) < (((m - 1) * (Q₁ : ℤ) + (p₂.1.1 : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast at hx1 hx2' ⊢; nlinarith
      have h2 : (((m - 1) * (Q₁ : ℤ) + (p₂.1.1 : ℤ) : ℤ) : ℝ) < (((m - 1) * (Q₁ : ℤ) + (p₁.1.1 : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast at hx1' hx2 ⊢; nlinarith
      have h1' : (m - 1) * (Q₁ : ℤ) + (p₁.1.1 : ℤ) < (m - 1) * (Q₁ : ℤ) + (p₂.1.1 : ℤ) + 1 := by exact_mod_cast h1
      have h2' : (m - 1) * (Q₁ : ℤ) + (p₂.1.1 : ℤ) < (m - 1) * (Q₁ : ℤ) + (p₁.1.1 : ℤ) + 1 := by exact_mod_cast h2
      omega
    have ht_eq : p₁.2.1 = p₂.2.1 := by
      have h1 : (((((n - 2) * U₁ + p₁.2.1 + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) < (((n - 2) * U₁ + p₂.2.1 + 1 : ℕ) : ℝ) := by
        exact lt_of_mul_lt_mul_right (lt_of_lt_of_le ht1 ht2') (le_of_lt hT₁)
      have h2 : (((((n - 2) * U₁ + p₂.2.1 + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) < (((n - 2) * U₁ + p₁.2.1 + 1 : ℕ) : ℝ) := by
        exact lt_of_mul_lt_mul_right (lt_of_lt_of_le ht1' ht2) (le_of_lt hT₁)
      have h1' : ((n - 2) * U₁ + p₁.2.1 : ℕ) < (n - 2) * U₁ + p₂.2.1 + 1 := by
        exact_mod_cast (by push_cast at h1 ⊢; linarith : (((n - 2) * U₁ + p₁.2.1 : ℕ) : ℝ) < (((n - 2) * U₁ + p₂.2.1 + 1 : ℕ) : ℝ))
      have h2' : ((n - 2) * U₁ + p₂.2.1 : ℕ) < (n - 2) * U₁ + p₁.2.1 + 1 := by
        exact_mod_cast (by push_cast at h2 ⊢; linarith : (((n - 2) * U₁ + p₂.2.1 : ℕ) : ℝ) < (((n - 2) * U₁ + p₁.2.1 + 1 : ℕ) : ℝ))
      omega
    exact hne (Prod.ext (Fin.ext hx_eq) (Fin.ext ht_eq))
  -- Build the `DetCanonicalSimMap M₁ M₂ FH`.
  let isWin (v : SpaceTimeRect) : Prop :=
    ∃ (m : ℤ) (n : ℕ), 2 ≤ n ∧ v = ex714Window (Q₁ * B₁) ((U₁ : ℝ) * T₁) m n
  let Φ : DetCanonicalSimMap M₁ M₂ FH :=
    { map := ex714Map B₁ Q₁ U₁ T₁
      n := fun a v =>
        match a with
        | .killer => 0
        | .dummy => 1
        | .fault => if isWin v then ex714PairCount Q₁ U₁ else 0
      k := fun a v _ =>
        match a with
        | .killer => 0
        | .dummy => 0
        | .fault => if isWin v then 2 else 0
      cond := fun a v i j =>
        match a with
        | .killer => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .fault => .fault
      rect := fun a v i j =>
        match a with
        | .killer => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .fault =>
          if hv : isWin v then
            let m := Classical.choose hv
            let n := Classical.choose (Classical.choose_spec hv)
            let p : Pt := if j.1 = 0 then pairPt1 (i.cast (by simp [hv])) else pairPt2 (i.cast (by simp [hv]))
            fineOf m n p
          else SpaceTimeRect.empty
      c := fun a v i j =>
        match a with
        | .killer => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .fault => ENNReal.ofReal ε
      c_ne_top := fun a v i j => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | fault => exact ENNReal.ofReal_ne_top
      b_le_c := fun a v i j => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | fault => exact le_rfl
      rect_sub := fun a v i j => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | fault =>
          dsimp only
          split_ifs with hv
          · have hspec := Classical.choose_spec (Classical.choose_spec hv)
            conv_rhs => rw [hspec.2]
            exact hfine_sub _ _ hspec.1 _
          · simp
      branch_disjoint := fun a v i j₁ j₂ hne => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j₁
        | fault =>
          dsimp only
          by_cases hv : isWin v
          · simp only [hv, dite_true]
            have hne_pt : (if j₁.1 = 0 then pairPt1 (i.cast (by simp [hv])) else pairPt2 (i.cast (by simp [hv]))) ≠
                (if j₂.1 = 0 then pairPt1 (i.cast (by simp [hv])) else pairPt2 (i.cast (by simp [hv]))) := by
              have hj1 : j₁.1 < 2 := by simpa [hv] using j₁.2
              have hj2 : j₂.1 < 2 := by simpa [hv] using j₂.2
              have hval_ne : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
              by_cases h1 : j₁.1 = 0
              · have h2 : j₂.1 ≠ 0 := by omega
                simp only [h1, h2, ite_true, ite_false]
                exact (hpair_spec _).1
              · have h2 : j₂.1 = 0 := by omega
                simp only [h1, h2, ite_true, ite_false]
                exact (hpair_spec _).1.symm
            exact hfine_disj _ _ _ _ hne_pt
          · exact Fin.elim0 (by simpa [hv] using j₁)
      g_le := fun a v => Filter.Eventually.of_forall fun ω hg => by
        cases a with
        | killer => exact False.elim hg
        | dummy => exact ⟨⟨0, Nat.zero_lt_one⟩, fun j => Fin.elim0 j⟩
        | fault =>
          rcases hg with ⟨m, n, hn, hv_eq, hmap⟩
          have hv : isWin v := ⟨m, n, hn, hv_eq⟩
          have hspec := Classical.choose_spec (Classical.choose_spec hv)
          obtain ⟨hm_eq, hn_eq⟩ := hWin_unique (hspec.2.symm.trans hv_eq)
          simp only [ex714Map, decide_eq_true_eq] at hmap
          rcases hmap with ⟨m', n', hn', hx_eq, ht_eq, p₁, p₂, hne_p, hp₁, hp₂⟩
          have hm'_eq : m' = m := by
            have hB : ((Q₁ * B₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hB₂_pos
            exact mul_right_cancel₀ hB hx_eq.symm
          have hn'_eq : n' = n := by
            have hn'r : (n' : ℝ) = (n : ℝ) := mul_right_cancel₀ (ne_of_gt hT₂_pos) ht_eq.symm
            exact_mod_cast hn'r
          rw [hm'_eq, hn'_eq] at hp₁ hp₂
          obtain ⟨idx, hidx⟩ := hex_pair_idx p₁ p₂ hne_p
          refine ⟨idx.cast (by simp [hv]), fun j => ?_⟩
          dsimp only
          simp only [hv, dite_true, M₁, ex714FineMedium]
          let p : Pt := if j.1 = 0 then pairPt1 idx else pairPt2 idx
          refine ⟨(m - 1) * (Q₁ : ℤ) + (p.1.1 : ℤ), (n - 2) * U₁ + p.2.1 + 1, Nat.succ_pos _, ?_, ?_⟩
          · change fineOf (Classical.choose hv) (Classical.choose (Classical.choose_spec hv))
              (if j.1 = 0 then pairPt1 ((idx.cast _).cast _) else pairPt2 ((idx.cast _).cast _)) =
              fineOf m n p
            exact congr (congr (congrArg fineOf hm_eq) hn_eq) rfl
          · rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · by_cases hj0 : j.1 = 0
              · simp only [p, hj0, ite_true, h1]; exact hp₁
              · simp only [p, hj0, ite_false, h2]; exact hp₂
            · by_cases hj0 : j.1 = 0
              · simp only [p, hj0, ite_true, h1]; exact hp₂
              · simp only [p, hj0, ite_false, h2]; exact hp₁
      b_ge := fun a v => by
        cases a with
        | killer => simp [M₂, ex714CoarseMedium, ConstraintMedium.bENN]
        | dummy => simp [M₂, ex714CoarseMedium, ConstraintMedium.bENN]
        | fault =>
          dsimp only
          by_cases hv : isWin v
          · simp only [M₂, ex714CoarseMedium, ConstraintMedium.bENN]
            rw [min_eq_right hbound]
            have hsum : (∑ _i : Fin (if isWin v then ex714PairCount Q₁ U₁ else 0),
                ∏ _j : Fin (if isWin v then 2 else 0), ENNReal.ofReal ε) =
                ENNReal.ofReal ((ex714PairCount Q₁ U₁ : ℝ) * ε ^ 2) := by
              simp only [hv, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.sum_const, nsmul_eq_mul]
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                ENNReal.ofReal_pow hε0]
            exact le_of_eq hsum
          · have hzero : (∑ _i : Fin (if isWin v then ex714PairCount Q₁ U₁ else 0),
                ∏ _j : Fin (if isWin v then 2 else 0), ENNReal.ofReal ε) = 0 := by
              simp [hv]
            rw [hzero]; exact bot_le }
  exact Φ.preserves_strong hM₁ hM₂ hStrong

/-! ### Continuous-Time Cellular Automata (`CCA(R, B)`), Theorem 7.1, Props 7.12 & 7.17 -/

/-- Left limit of a history `η` at `(x, t)` (for `t > 0`), choosing the constant value on some
`(t - ε, t)` if it exists, and falling back to `η x t` otherwise. -/
noncomputable def leftLimit {S : Type*} (η : History 0 S) (x : ℤ) (t : ℝ) : S := by
  classical
  exact if h : ∃ s : S, ∃ ε > 0, ∀ u, t - ε < u → u < t → η x u = s then
    Classical.choose h
  else η x t

theorem leftLimit_eq_of_const_left {S : Type*} {η : History 0 S} {x : ℤ} {t : ℝ} {s : S}
    {ε : ℝ} (hε : 0 < ε) (hconst : ∀ u, t - ε < u → u < t → η x u = s) :
    leftLimit η x t = s := by
  classical
  have hex : ∃ s' : S, ∃ ε' > 0, ∀ u, t - ε' < u → u < t → η x u = s' := ⟨s, ε, hε, hconst⟩
  simp only [leftLimit, hex, dite_true]
  obtain ⟨ε', hε', hconst'⟩ := Classical.choose_spec hex
  let u : ℝ := t - min ε ε' / 2
  have hm : 0 < min ε ε' := lt_min hε hε'
  have hm1 : min ε ε' ≤ ε := min_le_left ε ε'
  have hm2 : min ε ε' ≤ ε' := min_le_right ε ε'
  have hu1 : t - ε < u := by dsimp [u]; linarith
  have hu2 : t - ε' < u := by dsimp [u]; linarith
  have hu3 : u < t := by dsimp [u]; linarith
  exact (hconst' u hu2 hu3).symm.trans (hconst u hu1 hu3)

/-- Time `t > 0` is a switching time of site `x` in history `η` if `η(x, t⁻) ≠ η(x, t)`. -/
def IsSwitchTime {S : Type*} (η : History 0 S) (x : ℤ) (t : ℝ) : Prop :=
  0 < t ∧ leftLimit η x t ≠ η x t

/-- Right-continuous, piecewise-constant, locally-finite-jump (càdlàg) history on `ℤ × [0, ∞)`. -/
structure IsRightContLocalFin {S : Type*} (η : History 0 S) : Prop where
  right_const : ∀ (x : ℤ) (t : ℝ), 0 ≤ t → ∃ ε > 0, ∀ u, t ≤ u → u < t + ε → η x u = η x t
  left_const : ∀ (x : ℤ) (t : ℝ), 0 < t → ∃ s : S, ∃ ε > 0, ∀ u, t - ε < u → u < t → η x u = s
  locally_finite : ∀ (x : ℤ) (a b : ℝ), 0 ≤ a → ({ t ∈ Set.Ioc a b | IsSwitchTime η x t }).Finite

theorem IsRightContLocalFin.const_on_no_switch {S : Type*} {η : History 0 S}
    (hη : IsRightContLocalFin η) (x : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hno : ∀ t, a < t → t ≤ b → ¬ IsSwitchTime η x t) :
    ∀ t, a ≤ t → t ≤ b → η x t = η x a := by
  -- Supremum argument: let `c = sup { t ∈ [a, b] | ∀ u ∈ [a, t], η x u = η x a }`.
  let G : Set ℝ := { t ∈ Set.Icc a b | ∀ u, a ≤ u → u ≤ t → η x u = η x a }
  have hGa : a ∈ G := ⟨⟨le_rfl, hab⟩, fun u h1 h2 => by rw [le_antisymm h2 h1]⟩
  have hGbdd : BddAbove G := ⟨b, fun t ht => ht.1.2⟩
  let c : ℝ := sSup G
  have hac : a ≤ c := le_csSup hGbdd hGa
  have hcb : c ≤ b := csSup_le ⟨a, hGa⟩ fun t ht => ht.1.2
  -- Step 1: For all `u ∈ [a, c)`, `η x u = η x a`.
  have hlt_c : ∀ u, a ≤ u → u < c → η x u = η x a := by
    intro u hau huc
    obtain ⟨t, htG, hut⟩ := exists_lt_of_lt_csSup ⟨a, hGa⟩ huc
    exact htG.2 u hau (le_of_lt hut)
  -- Step 2: `η x c = η x a` (either `c = a` or `c > a` and `c` is not a switching time).
  have hηc : η x c = η x a := by
    by_cases hca : c = a
    · rw [hca]
    · have hac_lt : a < c := lt_of_le_of_ne hac (Ne.symm hca)
      have hc_pos : 0 < c := lt_of_le_of_lt ha hac_lt
      have hnot_sw : ¬ IsSwitchTime η x c := hno c hac_lt hcb
      have hleft : leftLimit η x c = η x a :=
        leftLimit_eq_of_const_left (sub_pos.mpr hac_lt) fun u hu1 hu2 =>
          hlt_c u (by linarith) hu2
      by_contra hne
      exact hnot_sw ⟨hc_pos, by rw [hleft]; exact Ne.symm hne⟩
  -- Step 3: `c = b` (otherwise right-constancy extends past `c`).
  have hcb_eq : c = b := by
    by_contra hne
    have hlt_b : c < b := lt_of_le_of_ne hcb hne
    obtain ⟨ε, hε, hrc⟩ := hη.right_const x c (le_trans ha hac)
    let c' : ℝ := min b (c + ε / 2)
    have hcc' : c < c' := lt_min hlt_b (by linarith)
    have hc'G : c' ∈ G := by
      refine ⟨⟨le_trans hac (le_of_lt hcc'), min_le_left _ _⟩, fun u hau huc' => ?_⟩
      by_cases huc : u < c
      · exact hlt_c u hau huc
      · push Not at huc
        have hlt_eps : u < c + ε := lt_of_le_of_lt huc' (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        exact (hrc u huc hlt_eps).trans hηc
    exact not_lt_of_ge (le_csSup hGbdd hc'G) hcc'
  intro t hat htb
  by_cases htb' : t = b
  · rw [htb', ← hcb_eq]; exact hηc
  · exact hlt_c t hat (hcb_eq.symm ▸ lt_of_le_of_ne htb htb')

/-- Left neighborhood `η(x - B, t⁻), η(x, t⁻), η(x + B, t⁻)` at time `t > 0`. -/
noncomputable def leftNbhd {S : Type*} (B : ℕ) (η : History 0 S) (x : ℤ) (t : ℝ) : S × S × S :=
  (leftLimit η (x - (B : ℤ)) t, leftLimit η x t, leftLimit η (x + (B : ℤ)) t)

/-- **Definition 7.16 (`K`-switching time):** Time `t > 0` is a `K`-switching time of site `x`
if `η(x, t) ∈ K(η(x - B, t⁻), η(x, t⁻), η(x + B, t⁻))` (since `K.not_self` guarantees
`η(x, t⁻) ∉ K(...)`, every `K`-switching time is automatically a switching time). -/
def IsKSwitchTime {S : Type*} (B : ℕ) (K : LocalSubsetFn S) (η : History 0 S)
    (x : ℤ) (t : ℝ) : Prop :=
  0 < t ∧ η x t ∈ K.fn (leftNbhd B η x t)

theorem IsKSwitchTime.isSwitchTime {S : Type*} {B : ℕ} {K : LocalSubsetFn S}
    {η : History 0 S} {x : ℤ} {t : ℝ} (h : IsKSwitchTime B K η x t) :
    IsSwitchTime η x t := by
  refine ⟨h.1, fun heq => ?_⟩
  have hmem := h.2
  rw [← heq] at hmem
  exact K.not_self (leftNbhd B η x t) hmem

/-- Set of `K`-switching times of site `x` in `(a, b]`. -/
def kSwitchSet {S : Type*} (B : ℕ) (K : LocalSubsetFn S) (η : History 0 S)
    (x : ℤ) (a b : ℝ) : Set ℝ :=
  { t ∈ Set.Ioc a b | IsKSwitchTime B K η x t }

/-- Number of `K`-switching times of site `x` in `(a, b]`. -/
noncomputable def kSwitchCount {S : Type*} (B : ℕ) (K : LocalSubsetFn S) (η : History 0 S)
    (x : ℤ) (a b : ℝ) : ℕ :=
  (kSwitchSet B K η x a b).ncard

theorem kSwitchSet_finite {S : Type*} {B : ℕ} (K : LocalSubsetFn S) {η : History 0 S}
    (hη : IsRightContLocalFin η) (x : ℤ) {a b : ℝ} (ha : 0 ≤ a) :
    (kSwitchSet B K η x a b).Finite :=
  (hη.locally_finite x a b ha).subset fun _ ht => ⟨ht.1, ht.2.isSwitchTime⟩

/-- **Example 7.7 + Remark p. 63 (`r`-th `K'`-hit lands in `K''`):**
There exists `t ∈ (a, b]` such that `t` is a `K'`-switching time with exactly `r` strictly earlier
`K'`-switching times in `(a, t)`, and `t` is also a `K''`-switching time. -/
def ccaSubsetHit {S : Type*} (B : ℕ) (K' K'' : LocalSubsetFn S) (η : History 0 S)
    (x : ℤ) (a b : ℝ) (r : ℕ) : Prop :=
  ∃ t ∈ Set.Ioc a b,
    IsKSwitchTime B K' η x t ∧
    ({ u ∈ Set.Ioo a t | IsKSwitchTime B K' η x u }).ncard = r ∧
    IsKSwitchTime B K'' η x t

/-- Rational single-site space-time rectangle `{x} × (a, b]` with `0 ≤ a < b`. -/
def IsRatSiteRect (V : SpaceTimeRect) (x : ℤ) (a b : ℚ) : Prop :=
  V = SpaceTimeRect.siteRect x (a : ℝ) (b : ℝ) ∧ 0 ≤ a ∧ a < b

theorem IsRatSiteRect.unique {V : SpaceTimeRect} {x₁ x₂ : ℤ} {a₁ a₂ b₁ b₂ : ℚ}
    (h1 : IsRatSiteRect V x₁ a₁ b₁) (h2 : IsRatSiteRect V x₂ a₂ b₂) :
    x₁ = x₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have heq := h1.1.symm.trans h2.1
  have hx : (x₁ : ℝ) = (x₂ : ℝ) := congrArg SpaceTimeRect.xLo heq
  have ha : (a₁ : ℝ) = (a₂ : ℝ) := congrArg SpaceTimeRect.tLo heq
  have hb : (b₁ : ℝ) = (b₂ : ℝ) := congrArg SpaceTimeRect.tHi heq
  exact ⟨by exact_mod_cast hx, by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- **Proposition 7.17 (eq. (7.23)) switching-count probability bound for `CCA(R, B)`:**
For `isUpper = true` (`j = 1`, `≥ k₀` switches in duration `D`):
- `min 1 (a₁ D)` when `k₀ = 1` (Bernoulli / `1 - e^{-a₁ D} ≤ a₁ D`),
- `min 1 (a₁ D / (k₀ - a₁ D)²)` (= `min 1 (a₁ / h²)` for `k₀ = a₁ D + h √D`) when `a₁ D < k₀`,
- `1` otherwise.
For `isUpper = false` (`j = -1`, `≤ k₀` switches in duration `D`):
- `min 1 (a_{-1} D / (a_{-1} D - k₀)²)` (= `min 1 (a_{-1} / h²)`, correcting manuscript typo
  `a₁ / h²` on p. 70) when `k₀ < a_{-1} D`,
- `1` otherwise. -/
noncomputable def ccaSwitchBound {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) (D : ℝ) (k₀ : ℕ) (isUpper : Bool) : ℝ :=
  if isUpper then
    let μ := D * rateHi R K
    if k₀ = 1 then min 1 μ
    else if μ < (k₀ : ℝ) then min 1 (μ / ((k₀ : ℝ) - μ) ^ 2)
    else 1
  else
    let μ := D * rateLo R K
    if (k₀ : ℝ) < μ then min 1 (μ / (μ - (k₀ : ℝ)) ^ 2)
    else 1

theorem ccaSwitchBound_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) {D : ℝ} (hD : 0 ≤ D) (k₀ : ℕ) (isUpper : Bool) :
    0 ≤ ccaSwitchBound R K D k₀ isUpper := by
  unfold ccaSwitchBound
  cases isUpper with
  | true =>
    have hμ : 0 ≤ D * rateHi R K := mul_nonneg hD (rateHi_nonneg R K)
    simp only [ite_true]
    split_ifs
    · exact le_min zero_le_one hμ
    · exact le_min zero_le_one (div_nonneg hμ (sq_nonneg _))
    · exact zero_le_one
  | false =>
    have hμ : 0 ≤ D * rateLo R K := mul_nonneg hD (rateLo_nonneg R K)
    simp only [Bool.false_eq_true, ite_false]
    split_ifs
    · exact le_min zero_le_one (div_nonneg hμ (sq_nonneg _))
    · exact zero_le_one

theorem ccaSwitchBound_le_one {S : Type*} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (K : LocalSubsetFn S) (D : ℝ) (k₀ : ℕ) (isUpper : Bool) :
    ccaSwitchBound R K D k₀ isUpper ≤ 1 := by
  unfold ccaSwitchBound
  cases isUpper with
  | true => simp only [ite_true]; split_ifs <;> [exact min_le_left _ _; exact min_le_left _ _; exact le_rfl]
  | false => simp only [Bool.false_eq_true, ite_false]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

/-- Combined condition type for `CCA(R, B)`: Example 7.7 (+ Remark p. 63) subset hits AND
Definition 7.16 / Proposition 7.17 switching-count upper/lower bounds. -/
inductive CCACombinedCond (S : Type) : Type
  | killer
  | dummy
  | subsetHit (K' K'' : LocalSubsetFn S) (hSub : ∀ r, K''.fn r ⊆ K'.fn r) (r : ℕ)
  | switchUpper (K : LocalSubsetFn S) (D : ℚ) (hD : 0 < D) (k₀ : ℕ)
  | switchLower (K : LocalSubsetFn S) (D : ℚ) (hD : 0 < D) (k₀ : ℕ)

/-- Combined constraint medium for `CCA(R, B)` unifying Example 7.7, Theorem 7.1, Prop 7.12,
and Prop 7.17. -/
noncomputable def ccaCombinedMedium {S : Type} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (B : ℕ) : ConstraintMedium S where
  CondType := CCACombinedCond S
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .subsetHit K' K'' _ r =>
      ∃ (x : ℤ) (a b : ℚ), IsRatSiteRect V x a b ∧ ccaSubsetHit B K' K'' η x (a : ℝ) (b : ℝ) r
    | .switchUpper K D _ k₀ =>
      ∃ (x : ℤ) (a : ℚ), IsRatSiteRect V x a (a + D) ∧
        k₀ ≤ kSwitchCount B K η x (a : ℝ) ((a + D : ℚ) : ℝ)
    | .switchLower K D _ k₀ =>
      ∃ (x : ℤ) (a : ℚ), IsRatSiteRect V x a (a + D) ∧
        kSwitchCount B K η x (a : ℝ) ((a + D : ℚ) : ℝ) ≤ k₀
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .subsetHit K' K'' _ _ => condMaxR R K' K''
    | .switchUpper K D _ k₀ => ccaSwitchBound R K (D : ℝ) k₀ true
    | .switchLower K D _ k₀ => ccaSwitchBound R K (D : ℝ) k₀ false
  b_nonneg a := by
    cases a with
    | killer => exact le_rfl
    | dummy => exact zero_le_one
    | subsetHit K' K'' _ _ => exact condMaxR_nonneg R K' K''
    | switchUpper K D hD k₀ => exact ccaSwitchBound_nonneg R K (by exact_mod_cast le_of_lt hD) k₀ true
    | switchLower K D hD k₀ => exact ccaSwitchBound_nonneg R K (by exact_mod_cast le_of_lt hD) k₀ false
  b_le_one a := by
    cases a with
    | killer => exact zero_le_one
    | dummy => exact le_rfl
    | subsetHit K' K'' hSub _ => exact condMaxR_le_one R hSub
    | switchUpper K D _ k₀ => exact ccaSwitchBound_le_one R K (D : ℝ) k₀ true
    | switchLower K D _ k₀ => exact ccaSwitchBound_le_one R K (D : ℝ) k₀ false
  g_killer _ _ := id
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | subsetHit K' K'' _ r =>
      rintro ⟨x, a, b, hV, _⟩
      have hmem : (x, (b : ℝ)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        exact ⟨rfl, by exact_mod_cast hV.2.2, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | switchUpper K D _ k₀ =>
      rintro ⟨x, a, hV, _⟩
      have hmem : (x, ((a + D : ℚ) : ℝ)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        exact ⟨rfl, by exact_mod_cast hV.2.2, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | switchLower K D _ k₀ =>
      rintro ⟨x, a, hV, _⟩
      have hmem : (x, ((a + D : ℚ) : ℝ)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        exact ⟨rfl, by exact_mod_cast hV.2.2, le_rfl⟩
      rw [hempty] at hmem; exact hmem

/-- Canonical translation of a `CCACombinedCond` to a `PCACombinedCond` at step size `δ > 0`. -/
noncomputable def ccaCondToPCA {S : Type} (δ : ℝ) : CCACombinedCond S → PCACombinedCond S
  | .killer => .killer
  | .dummy => .dummy
  | .subsetHit K' K'' hSub r => .subsetHit K' K'' hSub r
  | .switchUpper K D _ k₀ => .switchUpper K (Nat.floor ((D : ℝ) / δ)) k₀
  | .switchLower K D _ k₀ => .switchLower K (Nat.floor ((D : ℝ) / δ)) k₀

/-- Predicate that a `CCACombinedCond` has its rational duration (if any) aligned to step size `δ`. -/
def CCACombinedCond.Aligned {S : Type} (δ : ℝ) : CCACombinedCond S → Prop
  | .killer => True
  | .dummy => True
  | .subsetHit _ _ _ _ => True
  | .switchUpper _ D _ _ => ∃ M : ℕ, (D : ℝ) = (M : ℝ) * δ
  | .switchLower _ D _ _ => ∃ M : ℕ, (D : ℝ) = (M : ℝ) * δ

/-- **Core approximation inequality (connecting `PCA(R.toApproxTransitionMatrix δ, B, δ)` to `CCA(R, B)`):**
Whenever `a` is aligned to step size `δ > 0` (`δ * R.maxTotalRate ≤ 1`), the exact binomial /
conditional-probability bound of `pcaCombinedMedium (R.toApproxTransitionMatrix δ) B δ` is
uniformly `≤` the `ccaCombinedMedium R B` bound! -/
theorem ccaCondToPCA_bENN_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (R : RateMatrix S) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ_rate : ∀ r, δ * R.totalRate r ≤ 1)
    (a : CCACombinedCond S) (halign : a.Aligned δ) :
    (pcaCombinedMedium (R.toApproxTransitionMatrix δ (le_of_lt hδ) hδ_rate) B δ hδ).bENN (ccaCondToPCA δ a)
      ≤ (ccaCombinedMedium R B).bENN a := by
  let Pδ := R.toApproxTransitionMatrix δ (le_of_lt hδ) hδ_rate
  cases a with
  | killer => exact le_rfl
  | dummy => exact le_rfl
  | subsetHit K' K'' hSub r =>
    simp only [pcaCombinedMedium, ccaCombinedMedium, ConstraintMedium.bENN, ccaCondToPCA]
    rw [condMaxP_toApprox_eq_condMaxR R δ hδ hδ_rate K' K'']
  | switchUpper K D hD k₀ =>
    rcases halign with ⟨M, hM⟩
    have hfl : Nat.floor ((D : ℝ) / δ) = M := by
      rw [hM, mul_div_cancel_right₀ (M : ℝ) (ne_of_gt hδ), Nat.floor_natCast]
    simp only [pcaCombinedMedium, ccaCombinedMedium, ConstraintMedium.bENN, ccaCondToPCA, hfl]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp0 := maxProbSet_nonneg Pδ K
    have hp1 := maxProbSet_le_one Pδ K
    have hμ : (M : ℝ) * maxProbSet Pδ K = (D : ℝ) * rateHi R K := by
      rw [maxProbSet_toApprox R δ (le_of_lt hδ) hδ_rate K, ← mul_assoc, ← hM]
    unfold ccaSwitchBound
    simp only [ite_true]
    split_ifs with h1 h2
    · subst h1
      exact le_min (binomTailUpper_le_one hp0 hp1 M 1) (hμ ▸ binomTailUpper_one_le hp0 hp1 M)
    · have h2' : (M : ℝ) * maxProbSet Pδ K < (k₀ : ℝ) := hμ.symm ▸ h2
      have hcheb := binomTailUpper_le_chebyshev hp0 hp1 h2'
      rw [hμ] at hcheb
      exact le_min (binomTailUpper_le_one hp0 hp1 M k₀) hcheb
    · exact binomTailUpper_le_one hp0 hp1 M k₀
  | switchLower K D hD k₀ =>
    rcases halign with ⟨M, hM⟩
    have hfl : Nat.floor ((D : ℝ) / δ) = M := by
      rw [hM, mul_div_cancel_right₀ (M : ℝ) (ne_of_gt hδ), Nat.floor_natCast]
    simp only [pcaCombinedMedium, ccaCombinedMedium, ConstraintMedium.bENN, ccaCondToPCA, hfl]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp0 := minProbSet_nonneg Pδ K
    have hp1 := minProbSet_le_one Pδ K
    have hμ : (M : ℝ) * minProbSet Pδ K = (D : ℝ) * rateLo R K := by
      rw [minProbSet_toApprox R δ (le_of_lt hδ) hδ_rate K, ← mul_assoc, ← hM]
    unfold ccaSwitchBound
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with h1
    · have h1' : (k₀ : ℝ) < (M : ℝ) * minProbSet Pδ K := hμ.symm ▸ h1
      have hcheb := binomTailLower_le_chebyshev hp0 hp1 h1'
      rw [hμ] at hcheb
      exact le_min (binomTailLower_le_one hp0 hp1 M k₀) hcheb
    · exact binomTailLower_le_one hp0 hp1 M k₀

/-- Predicate that a `ConstraintTree` over `pcaCombinedMedium` is structurally valid with leaf
conditions coming from `ccaCondToPCA δ` on `F` and leaf bounds dominating `(ccaCombinedMedium R B).bENN`
(note: this does NOT assume `pcaCombinedMedium.bENN ≤ c`; that bound is proved in
`cca_isStrongTrajectory_combined` via `ccaCondToPCA_bENN_le`!). -/
def ConstraintTree.PreValidCCA {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (R : RateMatrix S) {B : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ_rate : ∀ r, δ * R.totalRate r ≤ 1)
    {FH : FilteredHistory S} {J : Set ℝ}
    (F : Finset (CCACombinedCond S)) :
    ConstraintTree (pcaCombinedMedium (R.toApproxTransitionMatrix δ (le_of_lt hδ) hδ_rate) B δ hδ) FH J → Prop
  | .leaf Pr c =>
      @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma Pr.σ Pr.hσ) _ c ∧
      (∀ ω, ∃ a ∈ F, Pr.α ω = ccaCondToPCA δ a ∧ (ccaCombinedMedium R B).bENN a ≤ c ω)
  | .branch σ hσ env _ w _ sub =>
      (∀ ω, σ ω ∈ J) ∧
      (∀ ω t, t ∈ (env ω).timeProj → t ∈ J ∧ σ ω ≤ t) ∧
      (∀ i, @Measurable FH.H.Ω ℝ≥0∞ (FH.ℱ.stoppedSigma σ hσ) _ (w i)) ∧
      (∀ ω, ∑ i, w i ω ≤ 1) ∧
      (∀ i j, (sub i j).PreValidCCA R hδ hδ_rate F) ∧
      (∀ i j ω, σ ω ≤ (sub i j).startTime ω) ∧
      (∀ i j ω, ((sub i j).envelope ω).toSet ⊆ (env ω).toSet) ∧
      (∀ i ω, Pairwise fun j₁ j₂ =>
        Disjoint ((sub i j₁).envelope ω).toSet ((sub i j₂).envelope ω).toSet)

theorem ConstraintTree.PreValidCCA.toValid {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {δ : ℝ} {hδ : 0 < δ} {hδ_rate : ∀ r, δ * R.totalRate r ≤ 1}
    {FH : FilteredHistory S} {J : Set ℝ} {F : Finset (CCACombinedCond S)}
    (halign : ∀ a ∈ F, a.Aligned δ)
    {tr : ConstraintTree (pcaCombinedMedium (R.toApproxTransitionMatrix δ (le_of_lt hδ) hδ_rate) B δ hδ) FH J}
    (hpre : tr.PreValidCCA R hδ hδ_rate F) : tr.Valid := by
  induction tr with
  | leaf Pr c =>
    rcases hpre with ⟨hc, hex⟩
    refine ⟨hc, fun ω => ?_⟩
    obtain ⟨a, haF, hα, hbc⟩ := hex ω
    rw [hα]
    exact le_trans (ccaCondToPCA_bENN_le R B hδ hδ_rate a (halign a haF)) hbc
  | branch σ hσ env m w k sub ih =>
    rcases hpre with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, fun i j => ih i j (h5 i j), h6, h7, h8⟩

/-- Predicate that every leaf condition of a `ConstraintTree` lies in a finite set `F`. -/
def ConstraintTree.HasFinConds {S : Type*} {M : ConstraintMedium S} {FH : FilteredHistory S}
    {J : Set ℝ} (F : Finset M.CondType) : ConstraintTree M FH J → Prop
  | .leaf Pr _ => ∀ ω, Pr.α ω ∈ F
  | .branch _ _ _ _ _ _ sub => ∀ i j, (sub i j).HasFinConds F

theorem ConstraintTree.trunc_hasFinConds {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} {J : Set ℝ} (tr : ConstraintTree M FH J) (N : ℕ) :
    ∃ F : Finset M.CondType, (tr.trunc N).HasFinConds F := by
  classical
  induction tr with
  | leaf Pr c =>
    by_cases hne : (Set.range (fun ω => (Pr.α ω, Pr.V ω))).Nonempty
    · set enum := Classical.choose ((Set.countable_iff_exists_surjective hne).mp Pr.countable_range)
      let F0 : Finset (M.CondType × SpaceTimeRect) := (Finset.range (N + 1)).image (fun n => (enum n).1)
      refine ⟨insert M.killer (F0.image Prod.fst), ?_⟩
      simp only [ConstraintTree.trunc, hne, dite_true, ConstraintTree.HasFinConds,
        ConstraintProcess.truncateFinset]
      intro ω
      split_ifs with h
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(Pr.α ω, Pr.V ω), h, rfl⟩)
      · exact Finset.mem_insert_self _ _
    · refine ⟨∅, ?_⟩
      simp only [ConstraintTree.trunc, hne, dite_false, ConstraintTree.HasFinConds]
      intro ω; exact False.elim (hne ⟨(Pr.α ω, Pr.V ω), ω, rfl⟩)
  | branch σ hσ env m w k sub ih =>
    choose Fsub hFsub using ih
    refine ⟨Finset.univ.biUnion fun i : Fin m => Finset.univ.biUnion fun j : Fin (k i) => Fsub i j, ?_⟩
    intro i j
    have hsub : Fsub i j ⊆ Finset.univ.biUnion fun i' : Fin m => Finset.univ.biUnion fun j' : Fin (k i') => Fsub i' j' := by
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩⟩
    have hmono : ∀ {T : ConstraintTree M FH J} {F₁ F₂ : Finset M.CondType},
        F₁ ⊆ F₂ → T.HasFinConds F₁ → T.HasFinConds F₂ := by
      intro T
      induction T with
      | leaf P' c' => intro F₁ F₂ h12 h ω; exact h12 (h ω)
      | branch _ _ _ _ _ _ sub' ih' => intro F₁ F₂ h12 h i' j'; exact ih' i' j' h12 (h i' j')
    exact hmono hsub (hFsub i j)

/-- **Definitions 2.17–2.18 (`CCA(R, B)` trajectory via approximating `PCA`s):**
A right-continuous locally-finite filtered history `FH` is a trajectory of `CCA(R, B)` if its
events in `ccaCombinedMedium R B` are measurable and it is the distributional limit of a sequence
of approximating `PCA(R.toApproxTransitionMatrix (δ n), B, δ n)` trajectories (`δ n → 0`,
dividing every rational eventually) on finite-condition constraint trees.
(Non-circular: no probability bounds are assumed; all bounds are derived from the proved
`PCA(P, B, T)` supermartingale theorem and uniform binomial Chebyshev/Bernoulli inequalities.) -/
structure IsCCATrajectory {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (R : RateMatrix S) (B : ℕ) (FH : FilteredHistory S) : Prop where
  hB : 0 < B
  cadlag : ∀ ω, IsRightContLocalFin (FH.H.η ω)
  events_meas : (ccaCombinedMedium R B).EventsMeasurable FH
  approx_exists :
    ∃ (δ : ℕ → ℝ) (hδ_pos : ∀ n, 0 < δ n) (hδ_rate : ∀ n r, δ n * R.totalRate r ≤ 1)
      (approxFH : ℕ → FilteredHistory S),
      (∀ q : ℚ, 0 ≤ q → ∃ N, ∀ n ≥ N, ∃ m : ℕ, (q : ℝ) = (m : ℝ) * δ n) ∧
      (∀ n, IsPCABTTrajectory
        (R.toApproxTransitionMatrix (δ n) (le_of_lt (hδ_pos n)) (hδ_rate n)) B (δ n) (approxFH n)) ∧
      (∀ (J : Set ℝ) (u : ℝ), 0 ≤ u → (∀ t ∈ J, u ≤ t) →
        ∀ {L : ℕ} (tr : Fin L → ConstraintTree (ccaCombinedMedium R B) FH J)
          (F : Finset (CCACombinedCond S)),
          (∀ l, (tr l).Valid) →
          (∀ l, (tr l).HasFinConds F) →
          (∀ ω, Pairwise fun l₁ l₂ => Disjoint ((tr l₁).envelope ω).toSet ((tr l₂).envelope ω).toSet) →
          ∀ (E : Set FH.H.Ω), @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E →
          ∃ (tr_n : ∀ n, Fin L → ConstraintTree
              (pcaCombinedMedium (R.toApproxTransitionMatrix (δ n) (le_of_lt (hδ_pos n)) (hδ_rate n)) B (δ n) (hδ_pos n))
              (approxFH n) J)
            (E_n : ∀ n, Set (approxFH n).H.Ω),
            (∀ n l, (tr_n n l).PreValidCCA R (hδ_pos n) (hδ_rate n) F) ∧
            (∀ n ω, Pairwise fun l₁ l₂ => Disjoint ((tr_n n l₁).envelope ω).toSet ((tr_n n l₂).envelope ω).toSet) ∧
            (∀ n, @MeasurableSet (approxFH n).H.Ω ((approxFH n).ℱ.strictPast u) (E_n n)) ∧
            Filter.Tendsto (fun n => (approxFH n).H.μ (E_n n)) Filter.atTop (nhds (FH.H.μ E)) ∧
            ∫⁻ ω in E, (∏ l, (tr l).eval ω) ∂FH.H.μ ≤
              Filter.liminf (fun n => ∫⁻ ω in E_n n, (∏ l, (tr_n n l).eval ω) ∂(approxFH n).H.μ) Filter.atTop)

/-- **Unified `CCA(R, B)` Strong-Trajectory Theorem:**
Every trajectory of `CCA(R, B)` is a strong trajectory of `ccaCombinedMedium R B` (proved from
`IsPCABTTrajectory.isStrongTrajectory_combined` and `ccaCondToPCA_bENN_le` via `δ n → 0`). -/
theorem IsCCATrajectory.isStrongTrajectory_combined {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {FH : FilteredHistory S}
    (hCCA : IsCCATrajectory R B FH) :
    (ccaCombinedMedium R B).IsStrongTrajectory FH := by
  classical
  obtain ⟨δ, hδ_pos, hδ_rate, approxFH, hδ_div, approxPCA, approx_lim⟩ := hCCA.approx_exists
  intro J u hu0 hJu L tr hval hdisj E hE
  -- First prove the bound for every finite truncation `N`.
  have htrunc_le : ∀ N : ℕ,
      ∫⁻ ω in E, (∏ l, ((tr l).trunc N).eval ω) ∂FH.H.μ ≤ FH.H.μ E := by
    intro N
    choose Fl hFl using fun l => (tr l).trunc_hasFinConds N
    let F : Finset (CCACombinedCond S) := Finset.univ.biUnion Fl
    have hFinF : ∀ l, ((tr l).trunc N).HasFinConds F := fun l => by
      have hsub : Fl l ⊆ F := fun a ha => Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ha⟩
      have hmono : ∀ {T : ConstraintTree (ccaCombinedMedium R B) FH J} {F₁ F₂ : Finset (CCACombinedCond S)},
          F₁ ⊆ F₂ → T.HasFinConds F₁ → T.HasFinConds F₂ := by
        intro T
        induction T with
        | leaf P' c' => intro F₁ F₂ h12 h ω; exact h12 (h ω)
        | branch _ _ _ _ _ _ sub' ih' => intro F₁ F₂ h12 h i' j'; exact ih' i' j' h12 (h i' j')
      exact hmono hsub (hFl l)
    have hdisj_trunc : ∀ ω, Pairwise fun l₁ l₂ =>
        Disjoint (((tr l₁).trunc N).envelope ω).toSet (((tr l₂).trunc N).envelope ω).toSet :=
      fun ω l₁ l₂ hne => (hdisj ω hne).mono (ConstraintTree.trunc_envelope_subset _ N ω)
        (ConstraintTree.trunc_envelope_subset _ N ω)
    obtain ⟨tr_n, E_n, hpre, hdisj_n, hE_n, hμ_lim, hliminf⟩ :=
      approx_lim J u hu0 hJu (fun l => (tr l).trunc N) F
        (fun l => ConstraintTree.trunc_valid (hval l) N) hFinF hdisj_trunc E hE
    -- Find `N₀` such that for all `n ≥ N₀`, every `a ∈ F` is aligned to `δ n`.
    have hex_align : ∀ a ∈ F, ∃ N_a, ∀ n ≥ N_a, a.Aligned (δ n) := by
      intro a _
      cases a with
      | killer => exact ⟨0, fun _ _ => trivial⟩
      | dummy => exact ⟨0, fun _ _ => trivial⟩
      | subsetHit _ _ _ _ => exact ⟨0, fun _ _ => trivial⟩
      | switchUpper _ D hD _ => exact hδ_div D (le_of_lt hD)
      | switchLower _ D hD _ => exact hδ_div D (le_of_lt hD)
    let N_of : CCACombinedCond S → ℕ := fun a =>
      if h : a ∈ F then Classical.choose (hex_align a h) else 0
    let N₀ : ℕ := F.sup N_of
    have hstep_n : ∀ n ≥ N₀,
        ∫⁻ ω in E_n n, (∏ l, (tr_n n l).eval ω) ∂(approxFH n).H.μ ≤ (approxFH n).H.μ (E_n n) := by
      intro n hn
      have halign_F : ∀ a ∈ F, a.Aligned (δ n) := by
        intro a ha
        have hle : N_of a ≤ N₀ := Finset.le_sup (f := N_of) ha
        simp only [N_of, ha, dite_true] at hle
        exact Classical.choose_spec (hex_align a ha) n (le_trans hle hn)
      exact (approxPCA n).isStrongTrajectory_combined J u hu0 hJu (tr_n n)
        (fun l => (hpre n l).toValid halign_F) (hdisj_n n) (E_n n) (hE_n n)
    calc ∫⁻ ω in E, (∏ l, ((tr l).trunc N).eval ω) ∂FH.H.μ
        ≤ Filter.liminf (fun n => ∫⁻ ω in E_n n, (∏ l, (tr_n n l).eval ω) ∂(approxFH n).H.μ) Filter.atTop := hliminf
      _ ≤ Filter.liminf (fun n => (approxFH n).H.μ (E_n n)) Filter.atTop := by
          refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
          exact Filter.eventually_atTop.mpr ⟨N₀, hstep_n⟩
      _ = FH.H.μ E := hμ_lim.liminf_eq
  -- Pass `N → ∞` via monotone convergence (`lintegral_iSup`).
  have hmeas_N : ∀ N, Measurable (fun ω => ∏ l : Fin L, ((tr l).trunc N).eval ω) := fun N =>
    Finset.measurable_prod Finset.univ fun l _ =>
      ConstraintTree.measurable_eval hCCA.events_meas (ConstraintTree.trunc_valid (hval l) N)
  have hmono_N : Monotone (fun N ω => ∏ l : Fin L, ((tr l).trunc N).eval ω) := fun N₁ N₂ hle ω =>
    Finset.prod_le_prod fun l _ => ConstraintTree.trunc_eval_mono (tr l) hle ω
  have hsup_eq : (fun ω => ∏ l : Fin L, (tr l).eval ω) =
      fun ω => ⨆ N : ℕ, ∏ l : Fin L, ((tr l).trunc N).eval ω := by
    funext ω
    choose Nl hNl using fun l => ConstraintTree.trunc_eval_eventually_eq (tr l) ω
    let N0 : ℕ := Finset.univ.sup Nl
    refine le_antisymm ?_ (iSup_le fun N => Finset.prod_le_prod fun l _ => by
      obtain ⟨N₁, hN₁⟩ := (tr l).trunc_eval_eventually_eq ω
      rw [← hN₁ (max N N₁) (le_max_right _ _)]
      exact (tr l).trunc_eval_mono (le_max_left _ _) ω)
    calc ∏ l : Fin L, (tr l).eval ω
        = ∏ l : Fin L, ((tr l).trunc N0).eval ω :=
          Finset.prod_congr rfl fun l _ => (hNl l N0 (Finset.le_sup (f := Nl) (Finset.mem_univ l))).symm
      _ ≤ ⨆ N : ℕ, ∏ l : Fin L, ((tr l).trunc N).eval ω :=
          le_iSup (fun N => ∏ l : Fin L, ((tr l).trunc N).eval ω) N0
  rw [hsup_eq, lintegral_iSup hmeas_N hmono_N]
  exact iSup_le htrunc_le

/-- **Example 7.7 + Remark p. 63 (`ccaSubsetMedium`):** Subset-hit constraint medium for `CCA(R, B)`. -/
noncomputable def ccaSubsetMedium {S : Type} [Fintype S] [Nonempty S]
    (R : RateMatrix S) (B : ℕ) : ConstraintMedium S where
  CondType := PCASubsetCond S
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .subsetHit K' K'' _ r =>
      ∃ (x : ℤ) (a b : ℚ), IsRatSiteRect V x a b ∧ ccaSubsetHit B K' K'' η x (a : ℝ) (b : ℝ) r
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .subsetHit K' K'' _ _ => condMaxR R K' K''
  b_nonneg a := by
    cases a with
    | killer => exact le_rfl
    | dummy => exact zero_le_one
    | subsetHit K' K'' _ _ => exact condMaxR_nonneg R K' K''
  b_le_one a := by
    cases a with
    | killer => exact zero_le_one
    | dummy => exact le_rfl
    | subsetHit K' K'' hSub _ => exact condMaxR_le_one R hSub
  g_killer _ _ := id
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | subsetHit K' K'' _ r =>
      rintro ⟨x, a, b, hV, _⟩
      have hmem : (x, (b : ℝ)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        exact ⟨rfl, by exact_mod_cast hV.2.2, le_rfl⟩
      rw [hempty] at hmem; exact hmem

/-- **Proposition 7.12 (CCA case, p. 64):** Every trajectory of `CCA(R, B)` is a strong trajectory
of `ccaSubsetMedium R B` (Example 7.7 + Remark p. 63). -/
theorem proposition_7_12_cca {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {FH : FilteredHistory S}
    (hCCA : IsCCATrajectory R B FH) :
    (ccaSubsetMedium R B).IsStrongTrajectory FH := by
  let emb : PCASubsetCond S → CCACombinedCond S
    | .killer => .killer
    | .dummy => .dummy
    | .subsetHit K' K'' hSub r => .subsetHit K' K'' hSub r
  refine hCCA.isStrongTrajectory_combined.of_embed emb ?_ ?_
  · intro a v η h; cases a <;> exact h
  · intro a; cases a <;> exact le_rfl

/-- **Theorem 7.1 (p. 63):** Every trajectory of `CCA(R, B)` is a trajectory of
`ccaSubsetMedium R B` (Example 7.7). -/
theorem theorem_7_1 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {FH : FilteredHistory S}
    (hCCA : IsCCATrajectory R B FH) :
    (ccaSubsetMedium R B).IsTrajectory FH := by
  refine (proposition_7_12_cca hCCA).toIsTrajectory fun a V => ?_
  cases a with
  | killer => exact MeasurableSet.empty
  | dummy => exact MeasurableSet.univ
  | subsetHit K' K'' hSub r => exact hCCA.events_meas (.subsetHit K' K'' hSub r) V

/-- **Proposition 7.17 (p. 70, both strong and ordinary trajectories):**
Every trajectory of `CCA(R, B)` is a strong (hence ordinary) trajectory of the medium obtained by
adding all switching-time upper/lower tail conditions `α(K, D, k, ±1)` with bounds eq. (7.23)
(and the special `k = 1` bound `a₁ D`). -/
theorem proposition_7_17_strong {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {FH : FilteredHistory S}
    (hCCA : IsCCATrajectory R B FH) :
    (ccaCombinedMedium R B).IsStrongTrajectory FH :=
  hCCA.isStrongTrajectory_combined

theorem proposition_7_17 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {FH : FilteredHistory S}
    (hCCA : IsCCATrajectory R B FH) :
    (ccaCombinedMedium R B).IsTrajectory FH :=
  hCCA.isStrongTrajectory_combined.toIsTrajectory hCCA.events_meas

/-! ### Section 7.4: Primitive Variable-Period Media (`Prim-var`), Example 7.20, Theorem 7.3, and Corollary 7.21 -/

/-- Local state with deterministic field `det : D` and single random coin bit `rand : Bool`
(Example 2.15, Definition 7.19). -/
structure DetRandState (D : Type) where
  det : D
  rand : Bool
  deriving DecidableEq

instance {D : Type} [Fintype D] : Fintype (DetRandState D) :=
  Fintype.ofEquiv (D × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.det, s.rand)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance {D : Type} [Nonempty D] : Nonempty (DetRandState D) :=
  ⟨⟨Classical.arbitrary D, false⟩⟩

/-- **Time-marking condition (eq. (7.24), p. 71; Condition 10.9):**
The deterministic field `Det` changes at every transition: `Tr(r_{-1}, r_0, r_1).Det ≠ r_0.Det`. -/
def IsTimeMarking {D : Type} (Tr : DetTr (DetRandState D)) : Prop :=
  ∀ r : DetRandState D × DetRandState D × DetRandState D, (Tr r).det ≠ r.2.1.det

/-- **Definition 7.18 (Dwell period lower bound, p. 70):**
`T_lo > 0` is a dwell period lower bound of `η` if no two distinct switching times at any site `x`
are closer than `T_lo`. -/
def HasDwellPeriodLowerBound {S : Type*} (T_lo : ℝ) (η : History 0 S) : Prop :=
  ∀ (x : ℤ) (t₁ t₂ : ℝ), IsSwitchTime η x t₁ → IsSwitchTime η x t₂ → t₁ < t₂ → T_lo ≤ t₂ - t₁

/-- First switching time strictly after `a` at site `x`, if one exists and is attained as a
minimum (always true for locally finite right-continuous histories). -/
noncomputable def firstSwitchAfter {S : Type*} (η : History 0 S) (x : ℤ) (a : ℝ) : Option ℝ := by
  classical
  exact if h : ∃ t : ℝ, a < t ∧ IsSwitchTime η x t ∧ ∀ s, a < s → s < t → ¬ IsSwitchTime η x s then
    some (Classical.choose h)
  else none

theorem firstSwitchAfter_eq_some_iff {S : Type*} {η : History 0 S} {x : ℤ} {a t : ℝ} :
    firstSwitchAfter η x a = some t ↔
      a < t ∧ IsSwitchTime η x t ∧ ∀ s, a < s → s < t → ¬ IsSwitchTime η x s := by
  classical
  unfold firstSwitchAfter
  constructor
  · intro h
    by_cases hex : ∃ t' : ℝ, a < t' ∧ IsSwitchTime η x t' ∧ ∀ s, a < s → s < t' → ¬ IsSwitchTime η x s
    · simp only [hex, dite_true, Option.some.injEq] at h
      rw [← h]; exact Classical.choose_spec hex
    · simp [hex] at h
  · intro ht
    have hex : ∃ t' : ℝ, a < t' ∧ IsSwitchTime η x t' ∧ ∀ s, a < s → s < t' → ¬ IsSwitchTime η x s := ⟨t, ht⟩
    simp only [hex, dite_true, Option.some.injEq]
    have hspec := Classical.choose_spec hex
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht.2.2 _ hspec.1 hlt hspec.2.1
    · exact hspec.2.2 _ ht.1 hgt ht.2.1

theorem IsRightContLocalFin.exists_firstSwitchAfter_le {S : Type*} {η : History 0 S}
    (hη : IsRightContLocalFin η) (x : ℤ) {a b : ℝ} (ha : 0 ≤ a)
    (hex : ∃ t ∈ Set.Ioc a b, IsSwitchTime η x t) :
    ∃ t ∈ Set.Ioc a b, firstSwitchAfter η x a = some t := by
  classical
  let F : Finset ℝ := (hη.locally_finite x a b ha).toFinset
  have hFne : F.Nonempty := by
    rcases hex with ⟨t, ht1, ht2⟩
    exact ⟨t, (Set.Finite.mem_toFinset _).mpr ⟨ht1, ht2⟩⟩
  let t₀ : ℝ := F.min' hFne
  have ht₀_mem : t₀ ∈ F := Finset.min'_mem F hFne
  have ht₀_spec := (Set.Finite.mem_toFinset _).mp ht₀_mem
  refine ⟨t₀, ht₀_spec.1, firstSwitchAfter_eq_some_iff.mpr ⟨ht₀_spec.1.1, ht₀_spec.2, ?_⟩⟩
  intro s has hst hsw
  have hsF : s ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨⟨has, le_trans (le_of_lt hst) ht₀_spec.1.2⟩, hsw⟩
  exact not_lt_of_ge (Finset.min'_le F s hsF) hst

/-- Switching times `σ₁(x, a, η)` and `σ₂(x, a, η)` of Definition 7.19 (p. 71):
- If `a = 0`, `σ₁ = 0` and `σ₂` is the first switching time `> 0`.
- If `a > 0`, `σ₁` and `σ₂` are the first and second switching times `> a`. -/
noncomputable def sigma1 {S : Type*} (η : History 0 S) (x : ℤ) (a : ℝ) : Option ℝ :=
  if a = 0 then some 0 else firstSwitchAfter η x a

noncomputable def sigma2 {S : Type*} (η : History 0 S) (x : ℤ) (a : ℝ) : Option ℝ :=
  match sigma1 η x a with
  | none => none
  | some s₁ => firstSwitchAfter η x s₁

/-- Condition types for **Definition 7.19 (`Prim-var(Tr, B, T_lo, T_hi, ε)`)**. -/
inductive PrimVarCond : Type
  | killer
  | dummy
  | dwPLb
  | dwPUb
  | comput
  | coin (j : Bool)
  deriving DecidableEq

/-- **Definition 7.19 (Primitive variable-period medium `Prim-var(Tr, B, T_lo, T_hi, ε)`, pp. 71–72):**
- (a) `dwPLb`: two switching times closer than `T_lo` during `(a, a + T_hi]`, bound `ε`.
- (b) `dwPUb`: no switching times during `(a, a + T_hi]`, bound `ε`.
- (c) `comput`: failure of `(σ₁, σ₂)` in `(a, a + 2 T_hi]` to obey `Tr.det` on some observation
  time `t ∈ (σ₁, σ₂ - T_lo / 2]`, bound `ε`.
- (d) `coin j`: `σ₂` occurs in `(a, a + 2 T_hi]` with `η(x, σ₂).rand = j`, bound `min 1 (1/2 + ε)`.
(Note: window in (d) is `(a, a + 2 T_hi]` rather than `[a, a + 2 T_hi]` as in line 3375, matching
left-open space-time rectangles.) -/
noncomputable def primVarMedium {D : Type} (Tr : DetTr (DetRandState D))
    (B : ℕ) (T_lo T_hi ε : ℝ) (hT_lo : 0 < T_lo) (hT_hi : T_lo ≤ T_hi)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ConstraintMedium (DetRandState D) where
  CondType := PrimVarCond
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .dwPLb =>
      ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ V = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + T_hi) ∧
        ∃ t₁ t₂ : ℝ, (a₀ : ℝ) < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ (a₀ : ℝ) + T_hi ∧
          IsSwitchTime η x t₁ ∧ IsSwitchTime η x t₂ ∧ t₂ - t₁ < T_lo
    | .dwPUb =>
      ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ V = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + T_hi) ∧
        ∀ t : ℝ, (a₀ : ℝ) < t → t ≤ (a₀ : ℝ) + T_hi → ¬ IsSwitchTime η x t
    | .comput =>
      ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ V = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 2 * T_hi) ∧
        ¬ ∃ s₁ s₂ : ℝ, sigma1 η x (a₀ : ℝ) = some s₁ ∧ sigma2 η x (a₀ : ℝ) = some s₂ ∧
          s₂ ≤ (a₀ : ℝ) + 2 * T_hi ∧
          ∃ t : ℝ, s₁ < t ∧ t ≤ s₂ - T_lo / 2 ∧
            (η x s₂).det = (Tr (η (x - (B : ℤ)) t, η x t, η (x + (B : ℤ)) t)).det
    | .coin j =>
      ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ V = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 2 * T_hi) ∧
        ∃ s₂ : ℝ, sigma2 η x (a₀ : ℝ) = some s₂ ∧ s₂ ≤ (a₀ : ℝ) + 2 * T_hi ∧ (η x s₂).rand = j
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .dwPLb => ε
    | .dwPUb => ε
    | .comput => ε
    | .coin _ => min 1 (1 / 2 + ε)
  b_nonneg a := by
    cases a <;> first | exact le_rfl | exact zero_le_one | exact hε0 | exact le_min zero_le_one (by linarith)
  b_le_one a := by
    cases a <;> first | exact zero_le_one | exact le_rfl | exact hε1 | exact min_le_left _ _
  g_killer _ _ := id
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    have hTh : 0 < T_hi := lt_of_lt_of_le hT_lo hT_hi
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | dwPLb =>
      rintro ⟨x, a₀, _, rfl, _⟩
      have hmem : (x, (a₀ : ℝ) + T_hi) ∈ (SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + T_hi)).toSet := by
        rw [SpaceTimeRect.mem_siteRect_iff]; exact ⟨rfl, by linarith, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | dwPUb =>
      rintro ⟨x, a₀, _, rfl, _⟩
      have hmem : (x, (a₀ : ℝ) + T_hi) ∈ (SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + T_hi)).toSet := by
        rw [SpaceTimeRect.mem_siteRect_iff]; exact ⟨rfl, by linarith, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | comput =>
      rintro ⟨x, a₀, _, rfl, _⟩
      have hmem : (x, (a₀ : ℝ) + 2 * T_hi) ∈ (SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 2 * T_hi)).toSet := by
        rw [SpaceTimeRect.mem_siteRect_iff]; exact ⟨rfl, by linarith, le_rfl⟩
      rw [hempty] at hmem; exact hmem
    | coin j =>
      rintro ⟨x, a₀, _, rfl, _⟩
      have hmem : (x, (a₀ : ℝ) + 2 * T_hi) ∈ (SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 2 * T_hi)).toSet := by
        rw [SpaceTimeRect.mem_siteRect_iff]; exact ⟨rfl, by linarith, le_rfl⟩
      rw [hempty] at hmem; exact hmem

/-! #### Example 7.20 (`CA(Tr, B, T)` with fair coin-toss `Rand` bit is a strong trajectory of `Prim-var(Tr, B, T, T, 0)`) -/

/-- Transition matrix of deterministic `CA(Tr, B, T)` with fair independent `Rand` coin toss
(Example 2.15 & Example 7.20): `P(s, r) = 1/2` if `s.det = (Tr r).det` and `0` otherwise. -/
noncomputable def detCoinMatrix {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) : TransitionMatrix (DetRandState D) where
  prob s r := if s.det = (Tr r).det then (1 / 2 : ℝ) else 0
  nonneg s r := by split_ifs <;> norm_num
  sum_one r := by
    let sF : DetRandState D := ⟨(Tr r).det, false⟩
    let sT : DetRandState D := ⟨(Tr r).det, true⟩
    have hne : sF ≠ sT := by intro h; have := congrArg DetRandState.rand h; simp [sF, sT] at this
    have hsub : ∑ s : DetRandState D, (if s.det = (Tr r).det then (1 / 2 : ℝ) else 0) =
        ∑ s ∈ ({sF, sT} : Finset (DetRandState D)), (if s.det = (Tr r).det then (1 / 2 : ℝ) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hnot => ?_
      have hne_det : s.det ≠ (Tr r).det := by
        intro heq
        apply hnot
        cases hr : s.rand with
        | false =>
          have : s = sF := by cases s; simp_all [sF]
          simp [this]
        | true =>
          have : s = sT := by cases s; simp_all [sT]
          simp [this]
      simp [hne_det]
    rw [hsub, Finset.sum_pair hne]
    simp [sF, sT]
    norm_num

/-- **Example 7.20 (p. 72):** Every trajectory of `CA(Tr, B, T)` (with fair coin-toss `Rand` bit
and time-marking `IsTimeMarking Tr`) is a strong trajectory of `Prim-var(Tr, B, T, T, 0)`. -/
theorem example_7_20 {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {B : ℕ} {T : ℝ} {FH : FilteredHistory (DetRandState D)}
    (hCA : IsPCABTTrajectory (detCoinMatrix Tr) B T FH)
    (hEvents : (primVarMedium Tr B T T 0 hCA.hT le_rfl le_rfl zero_le_one).EventsMeasurable FH) :
    (primVarMedium Tr B T T 0 hCA.hT le_rfl le_rfl zero_le_one).IsStrongTrajectory FH := by
  classical
  let P := detCoinMatrix Tr
  let M₁ := pcaSubsetMedium P B T hCA.hT
  let M₂ := primVarMedium Tr B T T 0 hCA.hT le_rfl le_rfl zero_le_one
  -- Almost surely, every site `x` at every step `k` obeys `(η x ((k+1)T)).det = (Tr (nbhd k)).det`.
  have hae_det_step : ∀ (x : ℤ) (k : ℕ),
      ∀ᵐ ω ∂FH.H.μ, (FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T)).det = (Tr (nbhdAt B T (FH.H.η ω) x k)).det := by
    intro x k
    let K_bad : LocalSubsetFn (DetRandState D) :=
      { fn := fun r => Finset.univ.filter fun s => s ≠ r.2.1 ∧ s.det ≠ (Tr r).det
        not_self := fun r h => (Finset.mem_filter.mp h).2.1 rfl }
    let K_all : LocalSubsetFn (DetRandState D) :=
      { fn := fun r => Finset.univ.erase r.2.1
        not_self := fun r => Finset.notMem_erase _ _ }
    have hSub : ∀ r, K_bad.fn r ⊆ K_all.fn r := fun r s hs =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.1, Finset.mem_univ s⟩
    have hc0 : condMaxP P K_all K_bad = 0 := by
      refine le_antisymm ?_ (condMaxP_nonneg P K_all K_bad)
      unfold condMaxP
      refine Finset.sup'_le _ _ fun r _ => ?_
      have hnum0 : probSet P (K_bad.fn r) r = 0 := by
        unfold probSet
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne := (Finset.mem_filter.mp hs).2.2
        simp [P, detCoinMatrix, hne]
      simp [hnum0]
    let V0 : SpaceTimeRect := SpaceTimeRect.siteRect x ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)
    let Pr0 : ConstraintProcess M₁ FH (Set.Ici 0) :=
      ConstraintProcess.const 0 le_rfl (Set.mem_Ici.mpr le_rfl) (.subsetHit K_all K_bad hSub 0) V0
        (fun t ht => by
          rw [SpaceTimeRect.mem_siteRect_timeProj_iff] at ht
          have h0 : (0 : ℝ) ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hCA.hT)
          exact ⟨le_of_lt (lt_of_le_of_lt h0 ht.1), le_of_lt (lt_of_le_of_lt h0 ht.1)⟩)
    -- Also check the `s = r.2.1` event directly via `example_7_3` (which handles all `s` including `s = r₀`)!
    have hae_bad_s : ∀ (r : DetRandState D × DetRandState D × DetRandState D) (s : DetRandState D),
        s.det ≠ (Tr r).det →
        ∀ᵐ ω ∂FH.H.μ, ¬ (nbhdAt B T (FH.H.η ω) x k = r ∧ FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T) = s) := by
      intro r s hne
      have htr := example_7_3 hCA 0 le_rfl (L := 1) (fun _ => .trans r s) (fun _ => V0)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)
        (fun _ t ht => by
          rw [SpaceTimeRect.mem_siteRect_timeProj_iff] at ht
          have h0 : (0 : ℝ) ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hCA.hT)
          exact le_of_lt (lt_of_le_of_lt h0 ht.1))
        Set.univ (@MeasurableSet.univ _ _)
      have hb0 : (pcaBasicMedium (detCoinMatrix Tr) B T hCA.hT).bENN (.trans r s) = 0 := by
        simp [pcaBasicMedium, ConstraintMedium.bENN, detCoinMatrix, hne]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hb0, mul_zero] at htr
      have hzero : ∫⁻ ω, (pcaBasicMedium P B T hCA.hT).gInd (.trans r s) V0 (FH.H.η ω) ∂FH.H.μ = 0 :=
        le_antisymm (by simpa [P] using htr) bot_le
      have hmeas_ev : Measurable (fun ω => (pcaBasicMedium P B T hCA.hT).gInd (.trans r s) V0 (FH.H.η ω)) := by
        have hset : MeasurableSet { ω | (pcaBasicMedium P B T hCA.hT).g (.trans r s) V0 (FH.H.η ω) } := by
          have heq : { ω | (pcaBasicMedium P B T hCA.hT).g (.trans r s) V0 (FH.H.η ω) } =
              { ω | FH.H.η ω (x - (B : ℤ)) ((k : ℝ) * T) = r.1 } ∩
              { ω | FH.H.η ω x ((k : ℝ) * T) = r.2.1 } ∩
              { ω | FH.H.η ω (x + (B : ℤ)) ((k : ℝ) * T) = r.2.2 } ∩
              { ω | FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T) = s } := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pcaBasicMedium]
            constructor
            · rintro ⟨x', m', hV', hnb, hst⟩
              obtain ⟨rfl, rfl, _⟩ := IsGridSiteRect.unique hCA.hT hV' ⟨rfl, Nat.le_succ k⟩
              rcases r with ⟨r1, r2, r3⟩; simp [nbhdAt] at hnb; exact ⟨⟨⟨hnb.1, hnb.2.1⟩, hnb.2.2⟩, hst⟩
            · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
              refine ⟨x, k, ⟨rfl, Nat.le_succ k⟩, ?_, h4⟩
              rcases r with ⟨r1, r2, r3⟩; simp [nbhdAt, h1, h2, h3]
          rw [heq]
          exact (((FH.ℱ.le_ambient _ _ (hCA.adapted _ k r.1)).inter
            (FH.ℱ.le_ambient _ _ (hCA.adapted _ k r.2.1))).inter
            (FH.ℱ.le_ambient _ _ (hCA.adapted _ k r.2.2))).inter
            (FH.ℱ.le_ambient _ _ (hCA.adapted x (k + 1) s))
        exact Measurable.ite hset measurable_const measurable_const
      have hae0 := (lintegral_eq_zero_iff hmeas_ev).mp hzero
      filter_upwards [hae0] with ω hω ⟨hnb, hst⟩
      have hg : (pcaBasicMedium P B T hCA.hT).g (.trans r s) V0 (FH.H.η ω) :=
        ⟨x, k, ⟨rfl, Nat.le_succ k⟩, hnb, hst⟩
      simp [ConstraintMedium.gInd, hg] at hω
    have hae_all : ∀ᵐ ω ∂FH.H.μ, ∀ (r : DetRandState D × DetRandState D × DetRandState D)
        (s : DetRandState D), s.det ≠ (Tr r).det →
        ¬ (nbhdAt B T (FH.H.η ω) x k = r ∧ FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T) = s) := by
      rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro s
      by_cases hne : s.det ≠ (Tr r).det
      · filter_upwards [hae_bad_s r s hne] with ω hω _; exact hω
      · exact Filter.Eventually.of_forall fun _ h => absurd h hne
    filter_upwards [hae_all] with ω hω
    by_contra hne
    exact hω (nbhdAt B T (FH.H.η ω) x k) (FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T)) hne ⟨rfl, rfl⟩
  have hae_det_all : ∀ᵐ ω ∂FH.H.μ, ∀ (x : ℤ) (k : ℕ),
      (FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T)).det = (Tr (nbhdAt B T (FH.H.η ω) x k)).det := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro k; exact hae_det_step x k
  -- On any `ω` obeying `Tr` at every step, switching times are EXACTLY `{(k+1)*T : k : ℕ}`!
  have hsw_iff : ∀ ω, (∀ (x : ℤ) (k : ℕ),
      (FH.H.η ω x (((k + 1 : ℕ) : ℝ) * T)).det = (Tr (nbhdAt B T (FH.H.η ω) x k)).det) →
      ∀ (x : ℤ) (t : ℝ), IsSwitchTime (FH.H.η ω) x t ↔ ∃ k : ℕ, t = ((k + 1 : ℕ) : ℝ) * T := by
    intro ω hdet x t
    constructor
    · rintro ⟨ht_pos, hne⟩
      let k : ℕ := Nat.floor (t / T)
      have hlo : (k : ℝ) * T ≤ t := (le_div_iff₀ hCA.hT).mp (Nat.floor_le (div_nonneg (le_of_lt ht_pos) (le_of_lt hCA.hT)))
      have hhi : t < ((k + 1 : ℕ) : ℝ) * T := by
        have h1 : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
        have h2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hCA.hT).mp h1
        simpa [Nat.cast_add, Nat.cast_one] using h2
      by_cases heq : (k : ℝ) * T = t
      · cases hk : k with
        | zero => simp [hk] at heq; linarith
        | succ k' => exact ⟨k', by simpa [hk] using heq.symm⟩
      · have hlt : (k : ℝ) * T < t := lt_of_le_of_ne hlo heq
        have hleft : leftLimit (FH.H.η ω) x t = FH.H.η ω x ((k : ℝ) * T) :=
          leftLimit_eq_of_const_left (sub_pos.mpr hlt) fun u hu1 hu2 =>
            hCA.piecewise_const ω x k u (by linarith) (lt_trans hu2 hhi)
        have hcur : FH.H.η ω x t = FH.H.η ω x ((k : ℝ) * T) := hCA.piecewise_const ω x k t hlo hhi
        exact absurd (hleft.trans hcur.symm) hne
    · rintro ⟨k, rfl⟩
      refine ⟨mul_pos (by exact_mod_cast Nat.succ_pos k) hCA.hT, ?_⟩
      have hleft : leftLimit (FH.H.η ω) x (((k + 1 : ℕ) : ℝ) * T) = FH.H.η ω x ((k : ℝ) * T) := by
        refine leftLimit_eq_of_const_left hCA.hT fun u hu1 hu2 =>
          hCA.piecewise_const ω x k u ?_ hu2
        have : (((k + 1 : ℕ) : ℝ) * T) - T = (k : ℝ) * T := by push_cast; ring
        linarith
      rw [hleft]
      intro heq
      have hd := congrArg DetRandState.det heq
      rw [hdet x k] at hd
      exact hTM (nbhdAt B T (FH.H.η ω) x k) hd.symm
  -- Build `DetCanonicalSimMap M₁ M₂ FH` with `map = id`.
  let K_all : LocalSubsetFn (DetRandState D) :=
    { fn := fun r => Finset.univ.erase r.2.1
      not_self := fun r => Finset.notMem_erase _ _ }
  let K_coin (j : Bool) : LocalSubsetFn (DetRandState D) :=
    { fn := fun r => (Finset.univ.erase r.2.1).filter fun s => s.rand = j
      not_self := fun r h => Finset.notMem_erase _ _ (Finset.mem_filter.mp h).1 }
  have hSub_coin : ∀ j r, (K_coin j).fn r ⊆ K_all.fn r := fun j r => Finset.filter_subset _ _
  have hcond_coin : ∀ j, condMaxP P K_all (K_coin j) ≤ 1 / 2 := by
    intro j
    unfold condMaxP
    refine Finset.sup'_le _ _ fun r _ => ?_
    have hden : probSet P (K_all.fn r) r = 1 := by
      unfold probSet K_all
      have h0 : P.prob r.2.1 r = 0 := by
        simp [P, detCoinMatrix, (hTM r).symm]
      have hsum := Finset.add_sum_erase Finset.univ (fun s => P.prob s r) (Finset.mem_univ r.2.1)
      rw [h0, zero_add, P.sum_one r] at hsum
      exact hsum
    have hnum : probSet P ((K_coin j).fn r) r = 1 / 2 := by
      let sj : DetRandState D := ⟨(Tr r).det, j⟩
      have hsj_mem : sj ∈ (K_coin j).fn r := by
        simp only [K_coin, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun heq => by have hd := congrArg DetRandState.det heq; exact hTM r hd, rfl⟩
      unfold probSet
      rw [Finset.sum_eq_single sj]
      · simp [P, detCoinMatrix, sj]
      · intro s hs hne
        have hsj : s.rand = j := (Finset.mem_filter.mp hs).2
        have hne_det : s.det ≠ (Tr r).det := by
          intro hdet; apply hne; cases s; simp_all [sj]
        simp [P, detCoinMatrix, hne_det]
      · intro hnot; exact absurd hsj_mem hnot
    rw [hnum, hden, div_one]
  let isCoinWin (v : SpaceTimeRect) : Prop :=
    ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ v = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 2 * T)
  let Φ : DetCanonicalSimMap M₁ M₂ FH :=
    { map := id
      n := fun a v =>
        match a with
        | .killer | .dwPLb | .dwPUb | .comput => 0
        | .dummy => 1
        | .coin _ => if isCoinWin v then 1 else 0
      k := fun a v _ =>
        match a with
        | .killer | .dwPLb | .dwPUb | .comput => 0
        | .dummy => 0
        | .coin _ => if isCoinWin v then 1 else 0
      cond := fun a v i j =>
        match a with
        | .killer | .dwPLb | .dwPUb | .comput => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .coin jb => .subsetHit K_all (K_coin jb) (hSub_coin jb) 0
      rect := fun a v i j =>
        match a with
        | .killer | .dwPLb | .dwPUb | .comput => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .coin _ =>
          if hv : isCoinWin v then
            let x := Classical.choose hv
            let a₀ := Classical.choose (Classical.choose_spec hv)
            let m : ℕ := if a₀ = 0 then 0 else Nat.floor ((a₀ : ℝ) / T) + 1
            SpaceTimeRect.siteRect x ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T)
          else SpaceTimeRect.empty
      c := fun a v i j =>
        match a with
        | .killer | .dwPLb | .dwPUb | .comput => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .coin _ => ENNReal.ofReal (1 / 2)
      c_ne_top := fun a v i j => by
        cases a with
        | killer | dwPLb | dwPUb | comput => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | coin _ => exact ENNReal.ofReal_ne_top
      b_le_c := fun a v i j => by
        cases a with
        | killer | dwPLb | dwPUb | comput => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | coin jb =>
          simp only [M₁, pcaSubsetMedium, ConstraintMedium.bENN]
          exact ENNReal.ofReal_le_ofReal (hcond_coin jb)
      rect_sub := fun a v i j => by
        cases a with
        | killer | dwPLb | dwPUb | comput => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | coin _ =>
          dsimp only
          by_cases hv : isCoinWin v
          · simp only [hv, dite_true]
            have hspec := Classical.choose_spec (Classical.choose_spec hv)
            let x := Classical.choose hv
            let a₀ := Classical.choose (Classical.choose_spec hv)
            let m : ℕ := if a₀ = 0 then 0 else Nat.floor ((a₀ : ℝ) / T) + 1
            have ha0 : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hspec.1
            have hm_lo : (a₀ : ℝ) ≤ (m : ℝ) * T := by
              by_cases hz : a₀ = 0
              · simp [m, hz]
              · simp only [m, hz, ite_false, Nat.cast_add, Nat.cast_one]
                have h1 : (a₀ : ℝ) / T < (Nat.floor ((a₀ : ℝ) / T) : ℝ) + 1 := Nat.lt_floor_add_one _
                exact le_of_lt ((div_lt_iff₀ hCA.hT).mp h1)
            have hm_hi : ((m + 1 : ℕ) : ℝ) * T ≤ (a₀ : ℝ) + 2 * T := by
              by_cases hz : a₀ = 0
              · simp only [m, hz, ite_true, zero_add, Nat.cast_one, one_mul, Rat.cast_zero, zero_add]
                linarith [hCA.hT]
              · simp only [m, hz, ite_false, Nat.cast_add, Nat.cast_one]
                have h1 : (Nat.floor ((a₀ : ℝ) / T) : ℝ) * T ≤ (a₀ : ℝ) :=
                  (le_div_iff₀ hCA.hT).mp (Nat.floor_le (div_nonneg ha0 (le_of_lt hCA.hT)))
                linarith
            conv_rhs => rw [hspec.2]
            intro ⟨y, t⟩ hmem
            rw [SpaceTimeRect.mem_siteRect_iff] at hmem ⊢
            exact ⟨hmem.1, lt_of_le_of_lt hm_lo hmem.2.1, le_trans hmem.2.2 hm_hi⟩
          · simp only [hv, dite_false]
            simp
      branch_disjoint := fun a v i j₁ j₂ hne => by
        cases a with
        | killer | dwPLb | dwPUb | comput => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j₁
        | coin _ =>
          by_cases hv : isCoinWin v
          · have h1 : j₁.1 < 1 := by simpa [hv] using j₁.2
            have h2 : j₂.1 < 1 := by simpa [hv] using j₂.2
            exact absurd (Fin.ext (by omega)) hne
          · exact Fin.elim0 (by simpa [hv] using j₁)
      g_le := fun a v => by
        filter_upwards [hae_det_all] with ω hdet hg
        cases a with
        | killer => exact False.elim hg
        | dummy => exact ⟨⟨0, Nat.zero_lt_one⟩, fun j => Fin.elim0 j⟩
        | dwPLb =>
          rcases hg with ⟨x, a₀, _, _, t₁, t₂, _, hlt, _, hsw1, hsw2, hclose⟩
          obtain ⟨k₁, rfl⟩ := (hsw_iff ω hdet x t₁).mp hsw1
          obtain ⟨k₂, rfl⟩ := (hsw_iff ω hdet x t₂).mp hsw2
          have hk : k₁ < k₂ := by
            have : ((k₁ + 1 : ℕ) : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt hCA.hT)
            have : k₁ + 1 < k₂ + 1 := by exact_mod_cast this
            omega
          have hge : T ≤ ((k₂ + 1 : ℕ) : ℝ) * T - ((k₁ + 1 : ℕ) : ℝ) * T := by
            have h1 : (1 : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ) - ((k₁ + 1 : ℕ) : ℝ) := by
              have : k₁ + 2 ≤ k₂ + 1 := by omega
              have h' : ((k₁ + 1 : ℕ) : ℝ) + 1 ≤ ((k₂ + 1 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            nlinarith [hCA.hT]
          linarith
        | dwPUb =>
          rcases hg with ⟨x, a₀, ha0, _, hno⟩
          let k : ℕ := Nat.floor ((a₀ : ℝ) / T)
          have ha0' : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha0
          have h1 : (a₀ : ℝ) < ((k + 1 : ℕ) : ℝ) * T := by
            have := (div_lt_iff₀ hCA.hT).mp (Nat.lt_floor_add_one ((a₀ : ℝ) / T))
            simpa [Nat.cast_add, Nat.cast_one] using this
          have h2 : ((k + 1 : ℕ) : ℝ) * T ≤ (a₀ : ℝ) + T := by
            have := (le_div_iff₀ hCA.hT).mp (Nat.floor_le (div_nonneg ha0' (le_of_lt hCA.hT)))
            push_cast; linarith
          exact False.elim (hno _ h1 h2 ((hsw_iff ω hdet x _).mpr ⟨k, rfl⟩))
        | comput =>
          rcases hg with ⟨x, a₀, ha0, _, hno_comp⟩
          apply False.elim; apply hno_comp
          have ha0' : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha0
          let m : ℕ := if a₀ = 0 then 0 else Nat.floor ((a₀ : ℝ) / T) + 1
          have hσ1 : sigma1 (FH.H.η ω) x (a₀ : ℝ) = some ((m : ℝ) * T) := by
            by_cases hz : a₀ = 0
            · simp [sigma1, m, hz]
            · have hz' : (a₀ : ℝ) ≠ 0 := by exact_mod_cast hz
              simp only [sigma1, hz', ite_false, m, hz, firstSwitchAfter_eq_some_iff]
              let k := Nat.floor ((a₀ : ℝ) / T)
              refine ⟨?_, (hsw_iff ω hdet x _).mpr ⟨k, rfl⟩, ?_⟩
              · have := (div_lt_iff₀ hCA.hT).mp (Nat.lt_floor_add_one ((a₀ : ℝ) / T))
                simpa [Nat.cast_add, Nat.cast_one] using this
              · intro s has hst hsw
                obtain ⟨j, rfl⟩ := (hsw_iff ω hdet x s).mp hsw
                have hjlt : j < k := by
                  have : ((j + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hst (le_of_lt hCA.hT)
                  have : j + 1 < k + 1 := by exact_mod_cast this
                  omega
                have hle : ((j + 1 : ℕ) : ℝ) * T ≤ (k : ℝ) * T :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hjlt) (le_of_lt hCA.hT)
                have hfl : (k : ℝ) * T ≤ (a₀ : ℝ) :=
                  (le_div_iff₀ hCA.hT).mp (Nat.floor_le (div_nonneg ha0' (le_of_lt hCA.hT)))
                linarith
          have hσ2 : sigma2 (FH.H.η ω) x (a₀ : ℝ) = some (((m + 1 : ℕ) : ℝ) * T) := by
            simp only [sigma2, hσ1, firstSwitchAfter_eq_some_iff]
            refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hCA.hT,
              (hsw_iff ω hdet x _).mpr ⟨m, rfl⟩, ?_⟩
            intro s h1 h2 hsw
            obtain ⟨j, rfl⟩ := (hsw_iff ω hdet x s).mp hsw
            have hlt1 : m < j + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 (le_of_lt hCA.hT)
            have hlt2 : j + 1 < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 (le_of_lt hCA.hT)
            omega
          have hσ2_le : ((m + 1 : ℕ) : ℝ) * T ≤ (a₀ : ℝ) + 2 * T := by
            by_cases hz : a₀ = 0
            · simp only [m, hz, ite_true, zero_add, Nat.cast_one, one_mul, Rat.cast_zero, zero_add]
              linarith [hCA.hT]
            · simp only [m, hz, ite_false, Nat.cast_add, Nat.cast_one]
              have hfl : (Nat.floor ((a₀ : ℝ) / T) : ℝ) * T ≤ (a₀ : ℝ) :=
                (le_div_iff₀ hCA.hT).mp (Nat.floor_le (div_nonneg ha0' (le_of_lt hCA.hT)))
              linarith
          refine ⟨(m : ℝ) * T, ((m + 1 : ℕ) : ℝ) * T, hσ1, hσ2, hσ2_le, (m : ℝ) * T + T / 2,
            by linarith [hCA.hT], by push_cast; linarith [hCA.hT], ?_⟩
          have hconst_mid : ∀ y : ℤ, FH.H.η ω y ((m : ℝ) * T + T / 2) = FH.H.η ω y ((m : ℝ) * T) := fun y =>
            hCA.piecewise_const ω y m ((m : ℝ) * T + T / 2) (by linarith [hCA.hT]) (by push_cast; linarith [hCA.hT])
          simp only [id_eq]
          rw [hconst_mid, hconst_mid, hconst_mid]
          exact hdet x m
        | coin jb =>
          rcases hg with ⟨x, a₀, ha0, hv_eq, s₂, hσ2, _, hrand⟩
          have hv : isCoinWin v := ⟨x, a₀, ha0, hv_eq⟩
          have hspec := Classical.choose_spec (Classical.choose_spec hv)
          have heq_rect := hspec.2.symm.trans hv_eq
          have hx_eq : Classical.choose hv = x := by
            simpa [SpaceTimeRect.siteRect] using congrArg SpaceTimeRect.xLo heq_rect
          have ha_eq : Classical.choose (Classical.choose_spec hv) = a₀ := by
            simpa [SpaceTimeRect.siteRect] using congrArg SpaceTimeRect.tLo heq_rect
          have ha0' : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha0
          let m : ℕ := if a₀ = 0 then 0 else Nat.floor ((a₀ : ℝ) / T) + 1
          have hσ1 : sigma1 (FH.H.η ω) x (a₀ : ℝ) = some ((m : ℝ) * T) := by
            by_cases hz : a₀ = 0
            · simp [sigma1, m, hz]
            · have hz' : (a₀ : ℝ) ≠ 0 := by exact_mod_cast hz
              simp only [sigma1, hz', ite_false, m, hz, firstSwitchAfter_eq_some_iff]
              let k := Nat.floor ((a₀ : ℝ) / T)
              refine ⟨?_, (hsw_iff ω hdet x _).mpr ⟨k, rfl⟩, ?_⟩
              · have := (div_lt_iff₀ hCA.hT).mp (Nat.lt_floor_add_one ((a₀ : ℝ) / T))
                simpa [Nat.cast_add, Nat.cast_one] using this
              · intro s has hst hsw
                obtain ⟨j, rfl⟩ := (hsw_iff ω hdet x s).mp hsw
                have hjlt : j < k := by
                  have : ((j + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hst (le_of_lt hCA.hT)
                  have : j + 1 < k + 1 := by exact_mod_cast this
                  omega
                have hle : ((j + 1 : ℕ) : ℝ) * T ≤ (k : ℝ) * T :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hjlt) (le_of_lt hCA.hT)
                have hfl : (k : ℝ) * T ≤ (a₀ : ℝ) :=
                  (le_div_iff₀ hCA.hT).mp (Nat.floor_le (div_nonneg ha0' (le_of_lt hCA.hT)))
                linarith
          have hσ2' : sigma2 (FH.H.η ω) x (a₀ : ℝ) = some (((m + 1 : ℕ) : ℝ) * T) := by
            simp only [sigma2, hσ1, firstSwitchAfter_eq_some_iff]
            refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hCA.hT,
              (hsw_iff ω hdet x _).mpr ⟨m, rfl⟩, ?_⟩
            intro s h1 h2 hsw
            obtain ⟨j, rfl⟩ := (hsw_iff ω hdet x s).mp hsw
            have hlt1 : m < j + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 (le_of_lt hCA.hT)
            have hlt2 : j + 1 < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 (le_of_lt hCA.hT)
            omega
          have hs2_eq : s₂ = ((m + 1 : ℕ) : ℝ) * T := Option.some.inj (hσ2.symm.trans hσ2')
          rw [hs2_eq] at hrand
          refine ⟨⟨0, by simp [hv]⟩, fun j => ?_⟩
          dsimp only
          simp only [hv, dite_true, M₁, pcaSubsetMedium]
          refine ⟨x, m, m + 1, ⟨?_, Nat.le_succ m⟩, Nat.lt_succ_self m, ?_⟩
          · let a₀' : ℚ := Classical.choose (Classical.choose_spec hv)
            have hm_eq : (if a₀' = 0 then 0 else Nat.floor ((a₀' : ℝ) / T) + 1) = m := by
              dsimp only [a₀', m]; simp only [ha_eq]
            exact congr (congr (congrArg SpaceTimeRect.siteRect hx_eq) (by rw [hm_eq])) (by rw [hm_eq])
          · have hhit_all : hitAt B T K_all (FH.H.η ω) x m := by
              simp only [hitAt, K_all, Finset.mem_erase, Finset.mem_univ, and_true]
              intro heq
              have hd := congrArg DetRandState.det heq
              rw [hdet x m] at hd
              exact hTM (nbhdAt B T (FH.H.η ω) x m) hd
            have hhit_coin : hitAt B T (K_coin jb) (FH.H.η ω) x m := by
              simp only [hitAt, K_coin, Finset.mem_filter]
              exact ⟨hhit_all, hrand⟩
            simp [subsetHitStatus, subsetHitStatus_of_le B T K_all (K_coin jb) (FH.H.η ω) x (le_rfl : m ≤ m),
              hitCount_of_le B T K_all (FH.H.η ω) x (le_rfl : m ≤ m), hhit_all, hhit_coin]
      b_ge := fun a v => by
        cases a with
        | killer | dwPLb | dwPUb | comput => simp [M₂, primVarMedium, ConstraintMedium.bENN]
        | dummy => simp [M₂, primVarMedium, ConstraintMedium.bENN]
        | coin jb =>
          dsimp only
          by_cases hv : isCoinWin v
          · simp only [M₂, primVarMedium, ConstraintMedium.bENN, add_zero]
            have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := min_eq_right (by norm_num)
            rw [hmin]
            have hsum : (∑ _i : Fin (if isCoinWin v then 1 else 0),
                ∏ _j : Fin (if isCoinWin v then 1 else 0), ENNReal.ofReal (1 / 2)) =
                ENNReal.ofReal (1 / 2) := by simp [hv]
            exact le_of_eq hsum
          · have hsum : (∑ _i : Fin (if isCoinWin v then 1 else 0),
                ∏ _j : Fin (if isCoinWin v then 1 else 0), ENNReal.ofReal (1 / 2)) = 0 := by simp [hv]
            rw [hsum]; exact bot_le }
  exact Φ.preserves_strong (pcaSubsetMedium_eventsMeasurable hCA) hEvents (proposition_7_11 hCA)

/-! #### Rational Window Covering Lemma (for Theorem 7.3 Conditions (a) and (c)) -/

/-- For any rational `W > 0`, real `0 < L_min < L_win` with `L_win : ℚ` and `(L_win : ℝ) < W`,
there exist `M : ℕ` and rational offsets `u : Fin M → ℚ` with `0 ≤ u j` and `u j + L_win ≤ W`
such that EVERY pair `0 < t₁ < t₂ ≤ W` with `t₂ - t₁ < L_min` is strictly contained in
`(u j, u j + L_win]` for some `j : Fin M`. -/
theorem exists_rat_window_cover {W : ℚ} {L_min : ℝ} {L_win : ℚ}
    (hLmin : 0 < L_min) (hL_lt : L_min < (L_win : ℝ)) (hW_lt : (L_win : ℝ) < (W : ℝ)) :
    ∃ (M : ℕ) (u : Fin M → ℚ),
      (∀ j, 0 ≤ u j ∧ u j + L_win ≤ W) ∧
      ∀ (a : ℚ) (t₁ t₂ : ℝ),
        (a : ℝ) < t₁ → t₁ < t₂ → t₂ ≤ (a : ℝ) + (W : ℝ) → t₂ - t₁ < L_min →
        ∃ j : Fin M, ((a + u j : ℚ) : ℝ) < t₁ ∧ t₂ ≤ ((a + u j + L_win : ℚ) : ℝ) := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < (L_win : ℝ) - L_min by linarith)
  have hδ_pos' : (0 : ℝ) < (δ : ℝ) := hδ_pos
  have hW_pos : (0 : ℝ) < (W : ℝ) := lt_trans (lt_trans hLmin hL_lt) hW_lt
  let M : ℕ := Nat.ceil ((W : ℝ) / (δ : ℝ)) + 1
  let u : Fin M → ℚ := fun j => min ((j.1 : ℚ) * δ) (W - L_win)
  refine ⟨M, u, ?_, ?_⟩
  · intro j
    have hWL : (0 : ℚ) ≤ W - L_win := by
      have : (L_win : ℝ) ≤ (W : ℝ) := le_of_lt hW_lt
      have : L_win ≤ W := by exact_mod_cast this
      linarith
    have hjδ : (0 : ℚ) ≤ (j.1 : ℚ) * δ :=
      mul_nonneg (Nat.cast_nonneg j.1) (by exact_mod_cast le_of_lt hδ_pos')
    exact ⟨le_min hjδ hWL, by linarith [min_le_right ((j.1 : ℚ) * δ) (W - L_win)]⟩
  · intro a t₁ t₂ ht1 ht12 ht2 hclose
    let s : ℝ := t₁ - (a : ℝ)
    have hs_pos : 0 < s := sub_pos.mpr ht1
    have hs_lt_W : s < (W : ℝ) := by linarith
    by_cases hs_hi : (W : ℝ) - (L_win : ℝ) < s
    · -- Use the last window `j = M - 1` where `u j = W - L_win`.
      let j : Fin M := ⟨M - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩
      have hge : (W : ℝ) - (L_win : ℝ) ≤ ((j.1 : ℚ) * δ : ℚ) := by
        have h1 : (W : ℝ) ≤ ((Nat.ceil ((W : ℝ) / (δ : ℝ)) : ℕ) : ℝ) * (δ : ℝ) :=
          (div_le_iff₀ hδ_pos').mp (Nat.le_ceil _)
        have hj_eq : j.1 = Nat.ceil ((W : ℝ) / (δ : ℝ)) := by simp [j, M]
        have hL_pos : (0 : ℝ) < (L_win : ℝ) := lt_trans hLmin hL_lt
        push_cast [hj_eq]
        linarith
      have hu_eq : (u j : ℝ) = (W : ℝ) - (L_win : ℝ) := by
        simp only [u, Rat.cast_min, Rat.cast_sub]
        exact min_eq_right (by simpa using hge)
      refine ⟨j, ?_, ?_⟩
      · push_cast; rw [hu_eq]; linarith
      · push_cast; rw [hu_eq]; linarith
    · push Not at hs_hi
      by_cases hs_lo : s ≤ (δ : ℝ)
      · -- Use `j = 0`, where `u 0 = 0`.
        let j : Fin M := ⟨0, Nat.succ_pos _⟩
        have hu0 : (u j : ℝ) = 0 := by
          have hWL : (0 : ℝ) ≤ (W : ℝ) - (L_win : ℝ) := by linarith
          simp [u, j, min_eq_left hWL]
        refine ⟨j, ?_, ?_⟩
        · push_cast; rw [hu0]; linarith
        · push_cast; rw [hu0]; linarith
      · push Not at hs_lo
        let k : ℕ := Nat.ceil (s / (δ : ℝ)) - 1
        have hk_pos : 1 ≤ Nat.ceil (s / (δ : ℝ)) := by
          have : (1 : ℝ) < s / (δ : ℝ) := (one_lt_div hδ_pos').mpr hs_lo
          have : 0 < Nat.ceil (s / (δ : ℝ)) := Nat.ceil_pos.mpr (by linarith)
          omega
        have hk_lt_M : k < M := by
          have hle : Nat.ceil (s / (δ : ℝ)) ≤ Nat.ceil ((W : ℝ) / (δ : ℝ)) :=
            Nat.ceil_mono (div_le_div_of_nonneg_right (le_of_lt hs_lt_W) (le_of_lt hδ_pos'))
          omega
        let j : Fin M := ⟨k, hk_lt_M⟩
        have hkj_lt : (k : ℝ) * (δ : ℝ) < s := by
          have hk_lt_ceil : (k : ℝ) < s / (δ : ℝ) := by
            by_contra hge
            push Not at hge
            have : Nat.ceil (s / (δ : ℝ)) ≤ k := Nat.ceil_le.mpr hge
            omega
          exact (lt_div_iff₀ hδ_pos').mp hk_lt_ceil
        have hs_le_succ : s ≤ ((k : ℝ) + 1) * (δ : ℝ) := by
          have h1 : s / (δ : ℝ) ≤ (Nat.ceil (s / (δ : ℝ)) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (s / (δ : ℝ)) : ℝ) = (k : ℝ) + 1 := by
            have : Nat.ceil (s / (δ : ℝ)) = k + 1 := by omega
            exact_mod_cast this
          rw [h2] at h1
          exact (div_le_iff₀ hδ_pos').mp h1
        have hu_eq : (u j : ℝ) = (k : ℝ) * (δ : ℝ) := by
          simp only [u, j, Rat.cast_min, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub]
          exact min_eq_left (le_trans (le_of_lt hkj_lt) hs_hi)
        refine ⟨j, ?_, ?_⟩
        · push_cast; rw [hu_eq]; linarith
        · push_cast; rw [hu_eq]; linarith

/-! #### Theorem 7.3: Simulation of `Prim-var(Tr, 1, T_lo, 1, ε)` by Noisy `CCA(R, 1)` -/

/-- Perturbation predicate for continuous-time transition rate matrices:
`R` is an `ε'`-perturbation of `R₀` if every off-diagonal transition rate differs by at most `ε'`. -/
def IsRatePerturbation {S : Type*} [Fintype S] (R₀ R : RateMatrix S) (ε' : ℝ) : Prop :=
  ∀ (s : S) (r : S × S × S), s ≠ r.2.1 → |R.rate s r - R₀.rate s r| ≤ ε'

/-- Noisiness predicate for a continuous-time transition rate matrix (all off-diagonal rates > 0). -/
def IsNoisyRate {S : Type*} [Fintype S] (R : RateMatrix S) : Prop :=
  ∀ (s : S) (r : S × S × S), s ≠ r.2.1 → 0 < R.rate s r

/-- `3n`-stage simulation state space `S' = S³ × {0, ..., 3n - 1}` (Theorem 7.3, p. 72). -/
abbrev SimState (D : Type) (n : ℕ) : Type :=
  (DetRandState D × DetRandState D × DetRandState D) × Fin (3 * n)

instance simState_nonempty {D : Type} [Nonempty D] {n : ℕ} [NeZero n] : Nonempty (SimState D n) :=
  ⟨((Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _), ⟨0, by have := NeZero.pos n; omega⟩)⟩

/-- State projection `π((s_{-1}, s_0, s_1), i) = s_0` (Theorem 7.3, p. 72). -/
def simProj {D : Type} {n : ℕ} (s : SimState D n) : DetRandState D := s.1.2.1

/-- Next phase counter `(i + 1) mod (3n)`. -/
def nextPhase {n : ℕ} (hn : 0 < n) (i : Fin (3 * n)) : Fin (3 * n) :=
  ⟨(i.1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩

theorem nextPhase_ne {n : ℕ} (hn : 0 < n) (i : Fin (3 * n)) : nextPhase hn i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextPhase] at hv
  by_cases hlt : i.1 + 1 < 3 * n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : i.1 + 1 = 3 * n := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- Target subset function `K(r)` of the `3n`-stage CCA in Theorem 7.3 (pp. 72–73). -/
def simStepFn {D : Type} [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) : LocalSubsetFn (SimState D n) where
  fn r :=
    let q := r.2.1.1
    let i := r.2.1.2
    let i' := nextPhase hn i
    if i.1 = n - 1 then
      {((simProj r.1, simProj r.2.1, simProj r.2.2), i')}
    else if i.1 = 3 * n - 1 then
      {((q.1, ⟨(Tr q).det, false⟩, q.2.2), i'), ((q.1, ⟨(Tr q).det, true⟩, q.2.2), i')}
    else
      {(q, i')}
  not_self r hmem := by
    dsimp only at hmem
    split_ifs at hmem with h1 h2
    · simp only [Finset.mem_singleton] at hmem
      exact nextPhase_ne hn r.2.1.2 (congrArg Prod.snd hmem).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> exact nextPhase_ne hn r.2.1.2 (congrArg Prod.snd h).symm
    · simp only [Finset.mem_singleton] at hmem
      exact nextPhase_ne hn r.2.1.2 (congrArg Prod.snd hmem).symm

/-- Faulty-switch subset function `K₀(r) = (S' \ {r₀}) \ K(r)` (Theorem 7.3, p. 73). -/
def simFaultFn {D : Type} [Fintype D] [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) : LocalSubsetFn (SimState D n) where
  fn r := (Finset.univ.erase r.2.1) \ (simStepFn Tr n hn).fn r
  not_self _ hmem := Finset.notMem_erase _ _ (Finset.mem_sdiff.mp hmem).1

/-- Phase-`(3n - 1)` step subset function `K'_proj(r)`: nonempty only at the `π`-switching phase
`3n - 1` (repairing line 3459 of `0003117v2`, where `K'(r) = S' \ {r₀}` would trigger on the first
micro-switch instead of the `π`-switch). -/
def simProjSwitchFn {D : Type} [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) : LocalSubsetFn (SimState D n) where
  fn r := if r.2.1.2.1 = 3 * n - 1 then (simStepFn Tr n hn).fn r else ∅
  not_self r hmem := by
    by_cases h : r.2.1.2.1 = 3 * n - 1
    · simp only [h, ite_true] at hmem
      exact (simStepFn Tr n hn).not_self r hmem
    · simp only [h, ite_false, Finset.notMem_empty] at hmem

/-- Coin-outcome subset function `K''_proj(j, r)` at phase `3n - 1`. -/
def simCoinFn {D : Type} [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) (jb : Bool) : LocalSubsetFn (SimState D n) where
  fn r := ((simProjSwitchFn Tr n hn).fn r).filter fun s => (simProj s).rand = jb
  not_self r hmem := (simProjSwitchFn Tr n hn).not_self r (Finset.mem_filter.mp hmem).1

theorem simCoinFn_sub {D : Type} [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) (jb : Bool) (r : SimState D n × SimState D n × SimState D n) :
    (simCoinFn Tr n hn jb).fn r ⊆ (simProjSwitchFn Tr n hn).fn r :=
  Finset.filter_subset _ _

/-- Ideal `3n`-stage rate matrix `R_n` with repaired total rate `3n / T_mid` where
`T_mid = (T_lo + 1) / 2 ∈ (T_lo, 1)` (repairing the Theorem 7.3 rate-scaling erratum on p. 72,
where total rate `3n` gave expected dwell period `1` and `P(dwPUb) → 1/2`). -/
noncomputable def simIdealRate {D : Type} [Fintype D] [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) (T_lo : ℝ) (hT_lo : 0 < T_lo) : RateMatrix (SimState D n) where
  rate s r :=
    let T_mid := (T_lo + 1) / 2
    let lam := (3 * n : ℝ) / T_mid
    if s ∈ (simStepFn Tr n hn).fn r then
      if r.2.1.2.1 = 3 * n - 1 then lam / 2 else lam
    else 0
  nonneg s r := by
    have hTmid : 0 < (T_lo + 1) / 2 := by linarith
    have hlam : 0 ≤ (3 * n : ℝ) / ((T_lo + 1) / 2) := div_nonneg (by positivity) (le_of_lt hTmid)
    dsimp only
    split_ifs <;> linarith
  diag_zero r := by
    have hnot := (simStepFn Tr n hn).not_self r
    simp [hnot]

/-- Noisy base rate matrix `R₀ = R_n + η₀` (off-diagonal), which is strictly positive off-diagonal
and within `η₀` of `simIdealRate`. -/
noncomputable def simNoisyRate {D : Type} [Fintype D] [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) (T_lo : ℝ) (hT_lo : 0 < T_lo) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    RateMatrix (SimState D n) where
  rate s r := if s = r.2.1 then 0 else (simIdealRate Tr n hn T_lo hT_lo).rate s r + η₀
  nonneg s r := by
    split_ifs
    · exact le_rfl
    · linarith [(simIdealRate Tr n hn T_lo hT_lo).nonneg s r]
  diag_zero r := by simp

theorem simNoisyRate_isNoisy {D : Type} [Fintype D] [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) (T_lo : ℝ) (hT_lo : 0 < T_lo) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    IsNoisyRate (simNoisyRate Tr n hn T_lo hT_lo η₀ hη₀) := by
  intro s r hne
  simp only [simNoisyRate, hne, ite_false]
  linarith [(simIdealRate Tr n hn T_lo hT_lo).nonneg s r]

theorem simNoisyRate_pert_ideal {D : Type} [Fintype D] [DecidableEq D] (Tr : DetTr (DetRandState D))
    (n : ℕ) (hn : 0 < n) (T_lo : ℝ) (hT_lo : 0 < T_lo) (η₀ : ℝ) (hη₀ : 0 < η₀)
    {R : RateMatrix (SimState D n)}
    (hpert : IsRatePerturbation (simNoisyRate Tr n hn T_lo hT_lo η₀ hη₀) R η₀) :
    IsRatePerturbation (simIdealRate Tr n hn T_lo hT_lo) R (2 * η₀) := by
  intro s r hne
  have h1 := hpert s r hne
  simp only [simNoisyRate, hne, ite_false] at h1
  have h2 : |R.rate s r - (simIdealRate Tr n hn T_lo hT_lo).rate s r| ≤
      |R.rate s r - ((simIdealRate Tr n hn T_lo hT_lo).rate s r + η₀)| + |η₀| := by
    have heq : R.rate s r - (simIdealRate Tr n hn T_lo hT_lo).rate s r =
        (R.rate s r - ((simIdealRate Tr n hn T_lo hT_lo).rate s r + η₀)) + η₀ := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_of_pos hη₀] at h2
  linarith

/-! ##### Rate Bounds for Perturbations of `simIdealRate` -/

theorem simIdealRate_step_sum {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) (n : ℕ) (hn : 0 < n) (T_lo : ℝ) (hT_lo : 0 < T_lo)
    (r : SimState D n × SimState D n × SimState D n) :
    rateSet (simIdealRate Tr n hn T_lo hT_lo) ((simStepFn Tr n hn).fn r) r =
      (3 * n : ℝ) / ((T_lo + 1) / 2) := by
  unfold rateSet simIdealRate simStepFn
  dsimp only
  by_cases h1 : r.2.1.2.1 = n - 1
  · have hne : n - 1 ≠ 3 * n - 1 := by omega
    simp [h1, hne]
  · by_cases h2 : r.2.1.2.1 = 3 * n - 1
    · have hne : 3 * n - 1 ≠ n - 1 := by omega
      simp only [h2, hne, ite_false, ite_true]
      let sF : SimState D n := ((r.2.1.1.1, ⟨(Tr r.2.1.1).det, false⟩, r.2.1.1.2.2), nextPhase hn r.2.1.2)
      let sT : SimState D n := ((r.2.1.1.1, ⟨(Tr r.2.1.1).det, true⟩, r.2.1.1.2.2), nextPhase hn r.2.1.2)
      have hne_FT : sF ≠ sT := by
        intro h; have := congrArg (fun x => (simProj x).rand) h; simp [sF, sT, simProj] at this
      change ∑ s ∈ ({sF, sT} : Finset (SimState D n)),
          (if s ∈ ({sF, sT} : Finset (SimState D n)) then ((3 * n : ℝ) / ((T_lo + 1) / 2)) / 2 else 0) = _
      rw [Finset.sum_pair hne_FT]
      simp
    · simp [h1, h2]

theorem simPert_rate_bounds {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (Tr : DetTr (DetRandState D)) (n : ℕ) [NeZero n] (hn : 0 < n) (T_lo : ℝ) (hT_lo : 0 < T_lo)
    {R : RateMatrix (SimState D n)} {ε' : ℝ} (hε' : 0 ≤ ε')
    (hpert : IsRatePerturbation (simIdealRate Tr n hn T_lo hT_lo) R ε') :
    let lam := (3 * n : ℝ) / ((T_lo + 1) / 2)
    let C := (Fintype.card (SimState D n) : ℝ)
    rateHi R (simFaultFn Tr n hn) ≤ C * ε' ∧
    lam - C * ε' ≤ rateLo R (simStepFn Tr n hn) ∧
    rateHi R (simStepFn Tr n hn) ≤ lam + C * ε' ∧
    (∀ jb : Bool, 2 * ε' < lam →
      condMaxR R (simProjSwitchFn Tr n hn) (simCoinFn Tr n hn jb) ≤ (lam / 2 + ε') / (lam - 2 * ε')) := by
  intro lam C
  have hdiff : ∀ (K : LocalSubsetFn (SimState D n)) (r : SimState D n × SimState D n × SimState D n),
      |rateSet R (K.fn r) r - rateSet (simIdealRate Tr n hn T_lo hT_lo) (K.fn r) r| ≤
        ((K.fn r).card : ℝ) * ε' := by
    intro K r
    unfold rateSet
    rw [← Finset.sum_sub_distrib]
    calc |∑ q ∈ K.fn r, (R.rate q r - (simIdealRate Tr n hn T_lo hT_lo).rate q r)|
        ≤ ∑ q ∈ K.fn r, |R.rate q r - (simIdealRate Tr n hn T_lo hT_lo).rate q r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ K.fn r, ε' := Finset.sum_le_sum fun q hq =>
          hpert q r (fun heq => K.not_self r (heq ▸ hq))
      _ = ((K.fn r).card : ℝ) * ε' := by simp
  have hcard_le : ∀ (E : Finset (SimState D n)), (E.card : ℝ) ≤ C := fun E => by
    dsimp [C]
    exact_mod_cast Finset.card_le_univ E
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Fault rate ≤ C * ε'.
    unfold rateHi
    refine Finset.sup'_le _ _ fun r _ => ?_
    have h0 : rateSet (simIdealRate Tr n hn T_lo hT_lo) ((simFaultFn Tr n hn).fn r) r = 0 := by
      unfold rateSet simIdealRate
      refine Finset.sum_eq_zero fun q hq => ?_
      have hnot := (Finset.mem_sdiff.mp hq).2
      simp [hnot]
    have hd := hdiff (simFaultFn Tr n hn) r
    rw [h0, sub_zero, abs_of_nonneg (rateSet_nonneg R _ r)] at hd
    exact le_trans hd (mul_le_mul_of_nonneg_right (hcard_le _) hε')
  · -- Step lower rate ≥ lam - C * ε'.
    unfold rateLo
    refine Finset.le_inf' _ _ fun r _ => ?_
    have hd := hdiff (simStepFn Tr n hn) r
    rw [simIdealRate_step_sum Tr n hn T_lo hT_lo r] at hd
    have h1 := (abs_le.mp hd).1
    have h2 : ((simStepFn Tr n hn).fn r).card * ε' ≤ C * ε' :=
      mul_le_mul_of_nonneg_right (hcard_le _) hε'
    dsimp [lam]; linarith
  · -- Step upper rate ≤ lam + C * ε'.
    unfold rateHi
    refine Finset.sup'_le _ _ fun r _ => ?_
    have hd := hdiff (simStepFn Tr n hn) r
    rw [simIdealRate_step_sum Tr n hn T_lo hT_lo r] at hd
    have h1 := (abs_le.mp hd).2
    have h2 : ((simStepFn Tr n hn).fn r).card * ε' ≤ C * ε' :=
      mul_le_mul_of_nonneg_right (hcard_le _) hε'
    dsimp [lam]; linarith
  · -- Coin conditional probability bound.
    intro jb hlam_gt
    unfold condMaxR
    refine Finset.sup'_le _ _ fun r _ => ?_
    by_cases hph : r.2.1.2.1 = 3 * n - 1
    · have hne : 3 * n - 1 ≠ n - 1 := by omega
      let sF : SimState D n := ((r.2.1.1.1, ⟨(Tr r.2.1.1).det, false⟩, r.2.1.1.2.2), nextPhase hn r.2.1.2)
      let sT : SimState D n := ((r.2.1.1.1, ⟨(Tr r.2.1.1).det, true⟩, r.2.1.1.2.2), nextPhase hn r.2.1.2)
      let sj : SimState D n := ((r.2.1.1.1, ⟨(Tr r.2.1.1).det, jb⟩, r.2.1.1.2.2), nextPhase hn r.2.1.2)
      have hne_FT : sF ≠ sT := by
        intro h; have := congrArg (fun x => (simProj x).rand) h; simp [sF, sT, simProj] at this
      have hfn_proj : (simProjSwitchFn Tr n hn).fn r = {sF, sT} := by
        simp [simProjSwitchFn, simStepFn, hph, hne, sF, sT]
      have hfn_coin : (simCoinFn Tr n hn jb).fn r = {sj} := by
        ext s
        simp only [simCoinFn, Finset.mem_filter, hfn_proj, Finset.mem_insert, Finset.mem_singleton]
        cases jb with
        | false =>
          constructor
          · rintro ⟨rfl | rfl, hr⟩
            · rfl
            · simp [sT, simProj] at hr
          · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
        | true =>
          constructor
          · rintro ⟨rfl | rfl, hr⟩
            · simp [sF, simProj] at hr
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      have hcard_proj : ((simProjSwitchFn Tr n hn).fn r).card = 2 := by
        rw [hfn_proj, Finset.card_pair hne_FT]
      have hcard_coin : ((simCoinFn Tr n hn jb).fn r).card = 1 := by
        rw [hfn_coin, Finset.card_singleton]
      have hid_proj : rateSet (simIdealRate Tr n hn T_lo hT_lo) ((simProjSwitchFn Tr n hn).fn r) r = lam := by
        have : (simProjSwitchFn Tr n hn).fn r = (simStepFn Tr n hn).fn r := by simp [simProjSwitchFn, hph]
        rw [this]; exact simIdealRate_step_sum Tr n hn T_lo hT_lo r
      have hid_coin : rateSet (simIdealRate Tr n hn T_lo hT_lo) ((simCoinFn Tr n hn jb).fn r) r = lam / 2 := by
        rw [hfn_coin]; unfold rateSet; rw [Finset.sum_singleton]
        have hsj_mem : sj ∈ (simStepFn Tr n hn).fn r := by
          have hsj_coin : sj ∈ (simCoinFn Tr n hn jb).fn r := by rw [hfn_coin]; exact Finset.mem_singleton_self sj
          have hsub := simCoinFn_sub Tr n hn jb r hsj_coin
          simpa [simProjSwitchFn, hph] using hsub
        simp [simIdealRate, hsj_mem, hph, lam]
      have hden_ge : lam - 2 * ε' ≤ rateSet R ((simProjSwitchFn Tr n hn).fn r) r := by
        have hd := hdiff (simProjSwitchFn Tr n hn) r
        rw [hid_proj, hcard_proj] at hd
        have := (abs_le.mp hd).1; push_cast at this; linarith
      have hnum_le : rateSet R ((simCoinFn Tr n hn jb).fn r) r ≤ lam / 2 + ε' := by
        have hd := hdiff (simCoinFn Tr n hn jb) r
        rw [hid_coin, hcard_coin] at hd
        have := (abs_le.mp hd).2; push_cast at this; linarith
      have hden_pos : 0 < lam - 2 * ε' := by linarith
      have hnum_nn : 0 ≤ rateSet R ((simCoinFn Tr n hn jb).fn r) r := rateSet_nonneg R _ r
      calc rateSet R ((simCoinFn Tr n hn jb).fn r) r / rateSet R ((simProjSwitchFn Tr n hn).fn r) r
          ≤ (lam / 2 + ε') / rateSet R ((simProjSwitchFn Tr n hn).fn r) r :=
            div_le_div_of_nonneg_right hnum_le (le_trans (le_of_lt hden_pos) hden_ge)
        _ ≤ (lam / 2 + ε') / (lam - 2 * ε') :=
            div_le_div_of_nonneg_left (by linarith [hlam_gt]) hden_pos hden_ge
    · have hempty : (simProjSwitchFn Tr n hn).fn r = ∅ := by simp [simProjSwitchFn, hph]
      have hden0 : rateSet R ((simProjSwitchFn Tr n hn).fn r) r = 0 := by rw [hempty]; simp [rateSet]
      rw [hden0, div_zero]
      exact div_nonneg (by linarith) (by linarith)

/-! ##### Fault-Free Combinatorial Analysis of the `3n`-Stage Automaton -/

/-- Deterministic combinatorial properties of a fault-free `IsRightContLocalFin` trajectory `η` of
`SimState D n` on an interval `(a, b]` (`0 ≤ a < b`). -/
theorem sim_faultFree_combinatorics {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {n : ℕ} (hn : 0 < n) {η : History 0 (SimState D n)} (hη : IsRightContLocalFin η)
    (x : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hnofault : kSwitchCount 1 (simFaultFn Tr n hn) η x a b = 0) :
    let η' : History 0 (DetRandState D) := fun y t => simProj (η y t)
    -- (1) Every switch of `η` at `x` in `(a, b]` is a `simStepFn`-switch.
    (∀ t ∈ Set.Ioc a b, IsSwitchTime η x t → IsKSwitchTime 1 (simStepFn Tr n hn) η x t) ∧
    -- (2) `η'` switches at `t ∈ (a, b]` iff `η` makes a `simProjSwitchFn`-switch at `t`.
    (∀ t ∈ Set.Ioc a b, IsSwitchTime η' x t ↔ IsKSwitchTime 1 (simProjSwitchFn Tr n hn) η x t) ∧
    -- (3) Any two `η'`-switches `t₁ < t₂` in `(a, b]` have `≥ 3n` `simStepFn`-switches in `(t₁, t₂]`.
    (∀ t₁ t₂, a < t₁ → t₁ < t₂ → t₂ ≤ b → IsSwitchTime η' x t₁ → IsSwitchTime η' x t₂ →
      3 * n ≤ kSwitchCount 1 (simStepFn Tr n hn) η x t₁ t₂) ∧
    -- (4) No `η'`-switch in `(a, b]` implies `≤ 3n - 1` `simStepFn`-switches in `(a, b]`.
    ((∀ t ∈ Set.Ioc a b, ¬ IsSwitchTime η' x t) →
      kSwitchCount 1 (simStepFn Tr n hn) η x a b ≤ 3 * n - 1) ∧
    -- (5) Given `s₁ < s₂` in `[a, b]` where either `(s₁ = a ∧ (η x a).2.1 = 0)` or `IsSwitchTime η' x s₁`,
    --     `IsSwitchTime η' x s₂`, and no `η'`-switch in `(s₁, s₂)`, there is an observation time
    --     `t_obs ∈ (s₁, s₂)` with `≥ 2n` `simStepFn`-switches in `(t_obs, s₂]` such that for all `u`
    --     strictly less than `t_obs` and sufficiently close to `t_obs`,
    --     `(η' x s₂).det = (Tr (η' (x-1) u, η' x u, η' (x+1) u)).det`.
    (∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
      ((s₁ = a ∧ (η x a).2.1 = 0) ∨ (a < s₁ ∧ IsSwitchTime η' x s₁)) →
      IsSwitchTime η' x s₂ →
      (∀ t, s₁ < t → t < s₂ → ¬ IsSwitchTime η' x t) →
      ∃ t_obs : ℝ, s₁ < t_obs ∧ t_obs < s₂ ∧
        2 * n ≤ kSwitchCount 1 (simStepFn Tr n hn) η x t_obs s₂ ∧
        ∃ ε_obs > 0, ∀ u, t_obs - ε_obs < u → u < t_obs →
          (η' x s₂).det = (Tr (η' (x - (1 : ℤ)) u, η' x u, η' (x + (1 : ℤ)) u)).det) := by
  classical
  intro η'
  -- Step 1: Every switch in `(a, b]` is a `simStepFn`-switch.
  have hstep_all : ∀ t ∈ Set.Ioc a b, IsSwitchTime η x t → IsKSwitchTime 1 (simStepFn Tr n hn) η x t := by
    intro t ht hsw
    refine ⟨hsw.1, ?_⟩
    by_contra hnot
    have hfault : IsKSwitchTime 1 (simFaultFn Tr n hn) η x t := by
      refine ⟨hsw.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hsw.2.symm, Finset.mem_univ _⟩, hnot⟩⟩
    have hne : (kSwitchSet 1 (simFaultFn Tr n hn) η x a b).Nonempty := ⟨t, ht, hfault⟩
    have hfin := kSwitchSet_finite (B := 1) (b := b) (simFaultFn Tr n hn) hη x ha
    have hpos : 0 < kSwitchCount 1 (simFaultFn Tr n hn) η x a b :=
      (Set.ncard_pos hfin).mpr hne
    omega
  -- Helper: `leftLimit η' y t = simProj (leftLimit η y t)` for `t > 0`.
  have hleft_proj : ∀ (y : ℤ) (t : ℝ), 0 < t → leftLimit η' y t = simProj (leftLimit η y t) := by
    intro y t ht
    obtain ⟨s, ε, hε, hc⟩ := hη.left_const y t ht
    have h1 : leftLimit η y t = s := leftLimit_eq_of_const_left hε hc
    have h2 : leftLimit η' y t = simProj s :=
      leftLimit_eq_of_const_left hε fun u hu1 hu2 => congrArg simProj (hc u hu1 hu2)
    rw [h1, h2]
  -- Step 2: `IsSwitchTime η' x t ↔ IsKSwitchTime 1 (simProjSwitchFn Tr n hn) η x t` on `(a, b]`.
  have hproj_iff : ∀ t ∈ Set.Ioc a b, IsSwitchTime η' x t ↔ IsKSwitchTime 1 (simProjSwitchFn Tr n hn) η x t := by
    intro t ht
    constructor
    · intro hsw'
      have hsw : IsSwitchTime η x t :=
        ⟨hsw'.1, fun heq => hsw'.2 (by rw [hleft_proj x t hsw'.1, heq])⟩
      have hst := hstep_all t ht hsw
      have hmem := hst.2
      simp only [simStepFn] at hmem
      split_ifs at hmem with h1 h2
      · simp only [Finset.mem_singleton] at hmem
        have hpeq : simProj (η x t) = simProj (leftLimit η x t) := by
          rw [hmem]; rfl
        exact absurd (by rw [hleft_proj x t hsw'.1]; exact hpeq.symm) hsw'.2
      · exact ⟨hsw'.1, by simp [simProjSwitchFn, h2, hst.2]⟩
      · simp only [Finset.mem_singleton] at hmem
        have hpeq : simProj (η x t) = simProj (leftLimit η x t) := by
          rw [hmem]; rfl
        exact absurd (by rw [hleft_proj x t hsw'.1]; exact hpeq.symm) hsw'.2
    · intro hks
      refine ⟨hks.1, ?_⟩
      rw [hleft_proj x t hks.1]
      have hmem := hks.2
      simp only [simProjSwitchFn] at hmem
      split_ifs at hmem with hph
      · have hne : 3 * n - 1 ≠ n - 1 := by omega
        dsimp only [simStepFn] at hmem
        simp only [hph, hne, ite_false, ite_true, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hdet : (simProj (η x t)).det = (Tr (leftNbhd 1 η x t).2.1.1).det := by
          rcases hmem with h | h <;> rw [h] <;> rfl
        intro heq
        have hd := congrArg DetRandState.det heq
        rw [hdet] at hd
        exact hTM (leftNbhd 1 η x t).2.1.1 hd.symm
      · simp at hmem
  -- Enumerate all switches of `η` at `x` in `(a, b]` in strictly increasing order!
  let Fsw : Finset ℝ := (hη.locally_finite x a b ha).toFinset
  let m : ℕ := Fsw.card
  let emb : Fin m ↪o ℝ := Fsw.orderEmbOfFin rfl
  have hemb_mem : ∀ k : Fin m, emb k ∈ Set.Ioc a b ∧ IsSwitchTime η x (emb k) := fun k =>
    (Set.Finite.mem_toFinset (hη.locally_finite x a b ha)).mp (Fsw.orderEmbOfFin_mem rfl k)
  have hemb_surj : ∀ t ∈ Set.Ioc a b, IsSwitchTime η x t → ∃ k : Fin m, emb k = t := by
    intro t ht hsw
    have htF : t ∈ Fsw := (Set.Finite.mem_toFinset _).mpr ⟨ht, hsw⟩
    have hmem_rng : t ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact htF
    exact hmem_rng
  -- Helper: `leftLimit η x (emb k)` equals `η x a` for `k = 0` and `η x (emb (k - 1))` for `k > 0`.
  have hleft_emb : ∀ k : Fin m,
      leftLimit η x (emb k) =
        if hk : k.1 = 0 then η x a else η x (emb ⟨k.1 - 1, by omega⟩) := by
    intro k
    by_cases hk : k.1 = 0
    · simp only [hk, dite_true]
      have hlt : a < emb k := (hemb_mem k).1.1
      have hno : ∀ s, a < s → s < emb k → ¬ IsSwitchTime η x s := by
        intro s has hsk hsw
        obtain ⟨j, hj⟩ := hemb_surj s ⟨has, le_trans (le_of_lt hsk) (hemb_mem k).1.2⟩ hsw
        have hjk : j < k := emb.lt_iff_lt.mp (hj.symm ▸ hsk)
        omega
      refine leftLimit_eq_of_const_left (sub_pos.mpr hlt) fun u hu1 hu2 => ?_
      exact hη.const_on_no_switch x ha (le_of_lt (by linarith : a < u))
        (fun s h1 h2 => hno s h1 (lt_of_le_of_lt h2 hu2)) u (by linarith) le_rfl
    · simp only [hk, dite_false]
      let k' : Fin m := ⟨k.1 - 1, by omega⟩
      have hlt : emb k' < emb k := emb.strictMono (show k' < k by change k.1 - 1 < k.1; omega)
      have hno : ∀ s, emb k' < s → s < emb k → ¬ IsSwitchTime η x s := by
        intro s h1 h2 hsw
        obtain ⟨j, hj⟩ := hemb_surj s ⟨lt_trans (hemb_mem k').1.1 h1, le_trans (le_of_lt h2) (hemb_mem k).1.2⟩ hsw
        have hj1 : k' < j := emb.lt_iff_lt.mp (hj.symm ▸ h1)
        have hj2 : j < k := emb.lt_iff_lt.mp (hj.symm ▸ h2)
        have : k.1 - 1 < j.1 := hj1
        have : j.1 < k.1 := hj2
        omega
      refine leftLimit_eq_of_const_left (sub_pos.mpr hlt) fun u hu1 hu2 => ?_
      exact hη.const_on_no_switch x (le_trans ha (le_of_lt (hemb_mem k').1.1)) (le_of_lt (by linarith : emb k' < u))
        (fun s h1 h2 => hno s h1 (lt_of_le_of_lt h2 hu2)) u (by linarith) le_rfl
  -- Phase evolution along `emb k`:
  have hstep_phase : ∀ k : Fin m,
      (η x (emb k)).2 = nextPhase hn (leftLimit η x (emb k)).2 := by
    intro k
    have hmem := (hstep_all (emb k) (hemb_mem k).1 (hemb_mem k).2).2
    simp only [simStepFn] at hmem
    split_ifs at hmem with h1 h2
    · simp only [Finset.mem_singleton] at hmem; rw [hmem]; rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> (rw [h]; rfl)
    · simp only [Finset.mem_singleton] at hmem; rw [hmem]; rfl
  have hphase_mod : ∀ k : Fin m,
      (η x (emb k)).2.1 = ((η x a).2.1 + k.1 + 1) % (3 * n) := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have h1 := hstep_phase ⟨0, hk⟩
      have h2 := hleft_emb ⟨0, hk⟩
      simp only [dite_true] at h2
      rw [h2] at h1
      simpa [nextPhase] using congrArg Fin.val h1
    | succ k ih =>
      have h1 := hstep_phase ⟨k + 1, hk⟩
      have h2 := hleft_emb ⟨k + 1, hk⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, Nat.add_sub_cancel] at h2
      rw [h2] at h1
      have hv := congrArg Fin.val h1
      simp only [nextPhase] at hv
      rw [hv, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
  have hleft_phase_mod : ∀ k : Fin m,
      (leftLimit η x (emb k)).2.1 = ((η x a).2.1 + k.1) % (3 * n) := by
    intro k
    rw [hleft_emb k]
    split_ifs with hk
    · rw [hk, add_zero, Nat.mod_eq_of_lt (η x a).2.2]
    · rw [hphase_mod ⟨k.1 - 1, by omega⟩]
      congr 1; dsimp only; omega
  -- Helper: counting `simStepFn`-switches in `(emb k₁, emb k₂]` equals `k₂ - k₁`.
  have hcount_emb : ∀ (k₁ k₂ : Fin m), k₁ ≤ k₂ →
      k₂.1 - k₁.1 ≤ kSwitchCount 1 (simStepFn Tr n hn) η x (emb k₁) (emb k₂) := by
    intro k₁ k₂ hle
    let idxSet : Finset (Fin m) := Finset.univ.filter fun j => k₁.1 < j.1 ∧ j.1 ≤ k₂.1
    have hcard_idx : idxSet.card = k₂.1 - k₁.1 := by
      have h1 : idxSet.image Fin.val = Finset.Ioc k₁.1 k₂.1 := by
        ext v; simp only [Finset.mem_image, idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · rintro ⟨h1, h2⟩; exact ⟨⟨v, lt_of_le_of_lt h2 k₂.2⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective idxSet Fin.val_injective, h1, Nat.card_Ioc]
    have hsub : (idxSet.image emb : Set ℝ) ⊆ kSwitchSet 1 (simStepFn Tr n hn) η x (emb k₁) (emb k₂) := by
      intro t ht
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, idxSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at ht
      rcases ht with ⟨j, ⟨hj1, hj2⟩, rfl⟩
      refine ⟨⟨emb.strictMono hj1, emb.monotone hj2⟩, hstep_all (emb j) (hemb_mem j).1 (hemb_mem j).2⟩
    have hfin := kSwitchSet_finite (B := 1) (b := emb k₂) (simStepFn Tr n hn) hη x (le_trans ha (le_of_lt (hemb_mem k₁).1.1))
    calc k₂.1 - k₁.1 = (idxSet.image emb).card := by
          rw [Finset.card_image_of_injective _ emb.injective, hcard_idx]
      _ = ((idxSet.image emb : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (kSwitchSet 1 (simStepFn Tr n hn) η x (emb k₁) (emb k₂)).ncard := Set.ncard_le_ncard hsub hfin
  -- Prove (3), (4), (5)!
  refine ⟨hstep_all, hproj_iff, ?_, ?_, ?_⟩
  · -- (3): Two `η'`-switches `t₁ < t₂` in `(a, b]` have `≥ 3n` `simStepFn`-switches in `(t₁, t₂]`.
    intro t₁ t₂ ha1 h12 h2b hsw1' hsw2'
    have h1 := (hproj_iff t₁ ⟨ha1, le_of_lt (lt_of_lt_of_le h12 h2b)⟩).mp hsw1'
    have h2 := (hproj_iff t₂ ⟨lt_trans ha1 h12, h2b⟩).mp hsw2'
    obtain ⟨k₁, rfl⟩ := hemb_surj t₁ ⟨ha1, le_of_lt (lt_of_lt_of_le h12 h2b)⟩ h1.isSwitchTime
    obtain ⟨k₂, rfl⟩ := hemb_surj t₂ ⟨lt_trans ha1 h12, h2b⟩ h2.isSwitchTime
    have hk_lt : k₁ < k₂ := emb.lt_iff_lt.mp h12
    have hph1 : (leftLimit η x (emb k₁)).2.1 = 3 * n - 1 := by
      have hm := h1.2; simp only [simProjSwitchFn] at hm; split_ifs at hm with hp
      · exact hp
      · simp at hm
    have hph2 : (leftLimit η x (emb k₂)).2.1 = 3 * n - 1 := by
      have hm := h2.2; simp only [simProjSwitchFn] at hm; split_ifs at hm with hp
      · exact hp
      · simp at hm
    rw [hleft_phase_mod k₁] at hph1
    rw [hleft_phase_mod k₂] at hph2
    have hdiff_ge : 3 * n ≤ k₂.1 - k₁.1 := by
      have hdvd : (3 * n) ∣ (k₂.1 - k₁.1) := by
        have hmod : ((η x a).2.1 + k₁.1) % (3 * n) = ((η x a).2.1 + k₂.1) % (3 * n) := hph1.trans hph2.symm
        have hmodeq : (η x a).2.1 + k₁.1 ≡ (η x a).2.1 + k₂.1 [MOD 3 * n] := hmod
        have hsub_mod := Nat.ModEq.add_left_cancel' (η x a).2.1 hmodeq
        exact (Nat.modEq_iff_dvd' (le_of_lt hk_lt)).mp hsub_mod
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq
        have : k₁.1 < k₂.1 := hk_lt
        omega
      nlinarith
    exact le_trans hdiff_ge (hcount_emb k₁ k₂ (le_of_lt hk_lt))
  · -- (4): No `η'`-switch in `(a, b]` implies `≤ 3n - 1` `simStepFn`-switches in `(a, b]`.
    intro hno
    have hle_m : kSwitchCount 1 (simStepFn Tr n hn) η x a b ≤ m := by
      have hsub : kSwitchSet 1 (simStepFn Tr n hn) η x a b ⊆ (Fsw : Set ℝ) := by
        intro t ht
        exact (Set.Finite.mem_toFinset _).mpr ⟨ht.1, ht.2.isSwitchTime⟩
      have h1 := Set.ncard_le_ncard hsub Fsw.finite_toSet
      rwa [Set.ncard_coe_finset] at h1
    refine le_trans hle_m ?_
    by_contra hge
    push Not at hge
    -- Since `m ≥ 3n`, pick `k < 3n ≤ m` with `((η x a).2.1 + k) % (3n) = 3n - 1`!
    let k0 : ℕ := (3 * n - 1 - (η x a).2.1) % (3 * n)
    have hk0_lt : k0 < m := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    let k : Fin m := ⟨k0, hk0_lt⟩
    have hph : (leftLimit η x (emb k)).2.1 = 3 * n - 1 := by
      rw [hleft_phase_mod k]
      have hlt_a : (η x a).2.1 < 3 * n := (η x a).2.2
      have hk0_eq : k0 = 3 * n - 1 - (η x a).2.1 := Nat.mod_eq_of_lt (by omega)
      have hsum : (η x a).2.1 + k0 = 3 * n - 1 := by omega
      simp only [k, hsum, Nat.mod_eq_of_lt (by omega : 3 * n - 1 < 3 * n)]
    have hks : IsKSwitchTime 1 (simProjSwitchFn Tr n hn) η x (emb k) :=
      ⟨(hemb_mem k).2.1, by
        have hph' : (leftNbhd 1 η x (emb k)).2.1.2.1 = 3 * n - 1 := hph
        simp only [simProjSwitchFn, hph', ite_true]
        exact (hstep_all (emb k) (hemb_mem k).1 (hemb_mem k).2).2⟩
    exact hno (emb k) (hemb_mem k).1 ((hproj_iff (emb k) (hemb_mem k).1).mpr hks)
  · -- (5): `comput` observation time `t_obs`!
    intro s₁ s₂ has1 hs12 hs2b hs1_case hs2_sw hno_mid
    have hs2_ks := (hproj_iff s₂ ⟨lt_of_le_of_lt has1 hs12, hs2b⟩).mp hs2_sw
    obtain ⟨k₂, rfl⟩ := hemb_surj s₂ ⟨lt_of_le_of_lt has1 hs12, hs2b⟩ hs2_ks.isSwitchTime
    have hph2 : (leftLimit η x (emb k₂)).2.1 = 3 * n - 1 := by
      have hm := hs2_ks.2; simp only [simProjSwitchFn] at hm; split_ifs at hm with hp
      · exact hp
      · simp at hm
    -- Show `2 * n ≤ k₂.1` and find `k_obs := k₂.1 - 2 * n` with `s₁ < emb k_obs < emb k₂` and
    -- `(leftLimit η x (emb k_obs)).2.1 = n - 1`, plus `∀ j ∈ (k_obs, k₂], (η x (emb j)).1 = (η x (emb k_obs)).1` (for `j < k₂`)!
    have hk2_ge : 3 * n - 1 ≤ k₂.1 ∧ (s₁ < emb ⟨k₂.1 - 2 * n, by omega⟩) := by
      rcases hs1_case with ⟨rfl, hph_a⟩ | ⟨ha_s1, hs1_sw⟩
      · have hmod := hleft_phase_mod k₂
        rw [hph2, hph_a, zero_add] at hmod
        have hk2_lb : 3 * n - 1 ≤ k₂.1 := by
          by_contra hlt
          push Not at hlt
          rw [Nat.mod_eq_of_lt (by omega : k₂.1 < 3 * n)] at hmod
          omega
        exact ⟨hk2_lb, (hemb_mem ⟨k₂.1 - 2 * n, by omega⟩).1.1⟩
      · have hs1_ks := (hproj_iff s₁ ⟨ha_s1, le_trans (le_of_lt hs12) hs2b⟩).mp hs1_sw
        obtain ⟨k₁, rfl⟩ := hemb_surj s₁ ⟨ha_s1, le_trans (le_of_lt hs12) hs2b⟩ hs1_ks.isSwitchTime
        have hk12 : k₁ < k₂ := emb.lt_iff_lt.mp hs12
        have hph1 : (leftLimit η x (emb k₁)).2.1 = 3 * n - 1 := by
          have hm := hs1_ks.2; simp only [simProjSwitchFn] at hm; split_ifs at hm with hp
          · exact hp
          · simp at hm
        have hmod1 := hleft_phase_mod k₁; rw [hph1] at hmod1
        have hmod2 := hleft_phase_mod k₂; rw [hph2] at hmod2
        have hdvd : (3 * n) ∣ (k₂.1 - k₁.1) := by
          have hmodeq : (η x a).2.1 + k₁.1 ≡ (η x a).2.1 + k₂.1 [MOD 3 * n] := hmod1.symm.trans hmod2
          exact (Nat.modEq_iff_dvd' (le_of_lt hk12)).mp (Nat.ModEq.add_left_cancel' (η x a).2.1 hmodeq)
        rcases hdvd with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          have : k₁.1 < k₂.1 := hk12
          omega
        have hdiff_ge : 3 * n ≤ k₂.1 - k₁.1 := by nlinarith
        refine ⟨by omega, emb.strictMono ?_⟩
        change k₁.1 < k₂.1 - 2 * n; omega
    let k_obs : Fin m := ⟨k₂.1 - 2 * n, by omega⟩
    have hk_obs_lt : k_obs < k₂ := by change k₂.1 - 2 * n < k₂.1; omega
    have hobs_phase : (leftLimit η x (emb k_obs)).2.1 = n - 1 := by
      have hmod2 := hleft_phase_mod k₂; rw [hph2] at hmod2
      rw [hleft_phase_mod k_obs]
      have hsum : (η x a).2.1 + k₂.1 = ((η x a).2.1 + k_obs.1) + 2 * n := by
        simp only [k_obs]; omega
      rw [hsum] at hmod2
      have hr := Nat.mod_lt ((η x a).2.1 + k_obs.1) (by omega : 0 < 3 * n)
      -- `((r + 2n) % 3n) = 3n - 1` with `r < 3n` forces `r = n - 1`!
      rw [Nat.add_mod] at hmod2
      have h2n_mod : (2 * n) % (3 * n) = 2 * n := Nat.mod_eq_of_lt (by omega)
      rw [h2n_mod] at hmod2
      by_cases hlt : ((η x a).2.1 + k_obs.1) % (3 * n) + 2 * n < 3 * n
      · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
      · have hsub : (((η x a).2.1 + k_obs.1) % (3 * n) + 2 * n) % (3 * n) =
            ((η x a).2.1 + k_obs.1) % (3 * n) + 2 * n - 3 * n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod2; omega
    -- At `k_obs`, `η x (emb k_obs)` records `(simProj (leftLimit (x-1)), simProj (leftLimit x), simProj (leftLimit (x+1)))`.
    have hq_obs : (η x (emb k_obs)).1 =
        (simProj (leftLimit η (x - 1) (emb k_obs)),
         simProj (leftLimit η x (emb k_obs)),
         simProj (leftLimit η (x + 1) (emb k_obs))) := by
      have hm := (hstep_all (emb k_obs) (hemb_mem k_obs).1 (hemb_mem k_obs).2).2
      simp only [simStepFn, leftNbhd, Nat.cast_one, hobs_phase, ite_true, Finset.mem_singleton] at hm
      rw [hm]
    -- Between `k_obs` and `k₂ - 1` (exclusive of `k₂`), the phase is `n, n+1, ..., 3n-2`, so `q` is preserved!
    have hq_pres : ∀ j : Fin m, k_obs ≤ j → j < k₂ → (η x (emb j)).1 = (η x (emb k_obs)).1 := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        intro h1 _
        have : k_obs = ⟨0, hj⟩ := Fin.ext (by change k_obs.1 = 0; have : k_obs.1 ≤ 0 := h1; omega)
        rw [this]
      | succ j ih =>
        intro h1 h2
        by_cases heq : k_obs.1 = j + 1
        · have : (⟨j + 1, hj⟩ : Fin m) = k_obs := Fin.ext heq.symm
          rw [this]
        · have hle_prev : k_obs ≤ ⟨j, by omega⟩ := by change k_obs.1 ≤ j; have : k_obs.1 ≤ j + 1 := h1; omega
          have hlt_prev : (⟨j, by omega⟩ : Fin m) < k₂ := lt_trans (by change j < j + 1; omega) h2
          have hstep_j := (hstep_all (emb ⟨j + 1, hj⟩) (hemb_mem _).1 (hemb_mem _).2).2
          have hleft_j := hleft_emb ⟨j + 1, hj⟩
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, Nat.add_sub_cancel] at hleft_j
          -- Compute phase of `leftLimit η x (emb (j+1))`: it lies in `[n, 3n - 2]`.
          have hj_phase : (leftLimit η x (emb ⟨j + 1, hj⟩)).2.1 = n + (j - k_obs.1) := by
            rw [hleft_phase_mod ⟨j + 1, hj⟩]
            have hmod_obs := hleft_phase_mod k_obs; rw [hobs_phase] at hmod_obs
            have hsum : (η x a).2.1 + (j + 1) = ((η x a).2.1 + k_obs.1) + (j + 1 - k_obs.1) := by
              have : k_obs.1 ≤ j := hle_prev; omega
            have h2' : j + 1 < k₂.1 := h2
            have hk_obs_val : k_obs.1 = k₂.1 - 2 * n := rfl
            rw [hsum, Nat.add_mod, hmod_obs.symm, Nat.mod_eq_of_lt (by omega : j + 1 - k_obs.1 < 3 * n),
              Nat.mod_eq_of_lt (by omega)]
            have : k_obs.1 ≤ j := hle_prev; omega
          have hne1 : (leftLimit η x (emb ⟨j + 1, hj⟩)).2.1 ≠ n - 1 := by
            rw [hj_phase]; omega
          have hne2 : (leftLimit η x (emb ⟨j + 1, hj⟩)).2.1 ≠ 3 * n - 1 := by
            have h2' : j + 1 < k₂.1 := h2
            have hk_obs_val : k_obs.1 = k₂.1 - 2 * n := rfl
            rw [hj_phase]; omega
          simp only [simStepFn, leftNbhd, hne1, hne2, ite_false, Finset.mem_singleton] at hstep_j
          rw [hstep_j, hleft_j]
          exact ih (by omega) hle_prev hlt_prev
    -- At `k₂`, `leftLimit η x (emb k₂) = η x (emb (k₂ - 1))`, whose `.1` equals `(η x (emb k_obs)).1`!
    have hleft_k2_q : (leftLimit η x (emb k₂)).1 = (η x (emb k_obs)).1 := by
      have hk2_ne0 : k₂.1 ≠ 0 := by omega
      have hl := hleft_emb k₂
      simp only [hk2_ne0, dite_false] at hl
      rw [hl]
      exact hq_pres ⟨k₂.1 - 1, by omega⟩ (by change k₂.1 - 2 * n ≤ k₂.1 - 1; omega)
        (by change k₂.1 - 1 < k₂.1; omega)
    have hdet_k2 : (η' x (emb k₂)).det =
        (Tr (simProj (leftLimit η (x - 1) (emb k_obs)),
             simProj (leftLimit η x (emb k_obs)),
             simProj (leftLimit η (x + 1) (emb k_obs)))).det := by
      have hm := (hstep_all (emb k₂) (hemb_mem k₂).1 (hemb_mem k₂).2).2
      have hne1 : 3 * n - 1 ≠ n - 1 := by omega
      dsimp only [simStepFn, leftNbhd] at hm
      simp only [hph2, hne1, ite_false, ite_true, Finset.mem_insert, Finset.mem_singleton] at hm
      have hd : (η' x (emb k₂)).det = (Tr (leftLimit η x (emb k₂)).1).det := by
        rcases hm with h | h <;> rw [show η' x (emb k₂) = simProj (η x (emb k₂)) from rfl, h] <;> rfl
      rw [hd, hleft_k2_q, hq_obs]
    -- Use `hη.left_const` on `x - 1, x, x + 1` at `emb k_obs`!
    have hobs_pos : 0 < emb k_obs := (hemb_mem k_obs).2.1
    obtain ⟨sL, εL, hεL, hcL⟩ := hη.left_const (x - 1) (emb k_obs) hobs_pos
    obtain ⟨sC, εC, hεC, hcC⟩ := hη.left_const x (emb k_obs) hobs_pos
    obtain ⟨sR, εR, hεR, hcR⟩ := hη.left_const (x + 1) (emb k_obs) hobs_pos
    have hLL : leftLimit η (x - 1) (emb k_obs) = sL := leftLimit_eq_of_const_left hεL hcL
    have hLC : leftLimit η x (emb k_obs) = sC := leftLimit_eq_of_const_left hεC hcC
    have hLR : leftLimit η (x + 1) (emb k_obs) = sR := leftLimit_eq_of_const_left hεR hcR
    refine ⟨emb k_obs, hk2_ge.2, emb.strictMono hk_obs_lt, ?_, min εL (min εC εR),
      lt_min hεL (lt_min hεC hεR), ?_⟩
    · have hc := hcount_emb k_obs k₂ (le_of_lt hk_obs_lt)
      have hdiff : k₂.1 - k_obs.1 = 2 * n := by simp only [k_obs]; omega
      rwa [hdiff] at hc
    · intro u hu1 hu2
      have h1 : emb k_obs - εL < u := by linarith [min_le_left εL (min εC εR)]
      have h2 : emb k_obs - εC < u := by linarith [min_le_right εL (min εC εR), min_le_left εC εR]
      have h3 : emb k_obs - εR < u := by linarith [min_le_right εL (min εC εR), min_le_right εC εR]
      rw [hdet_k2, hLL, hLC, hLR]
      simp only [η', hcL u h1 hu2, hcC u h2 hu2, hcR u h3 hu2]

/-- Helper for `theorem_7_3_perturbed`: given the numeric `ccaSwitchBound` and `condMaxR` bounds
for a rate matrix `R` on `SimState D n` together with finite rational window covers `(u_a, L_a)`
and `(u_c, L_c)`, constructs the deterministic canonical simulation map from `ccaCombinedMedium R 1`
to `primVarMedium Tr 1 T_lo 1 ε` and concludes `IsStrongTrajectory`. -/
private theorem theorem_7_3_simMap {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {n : ℕ} [NeZero n] (hn : 0 < n)
    {T_lo ε b_a b_c : ℝ} (hT_lo : 0 < T_lo) (hT_lt : T_lo < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hba_nn : 0 ≤ b_a) (hbc_nn : 0 ≤ b_c)
    {L_a L_c : ℚ} (hLa_pos : 0 < L_a) (hLc_pos : 0 < L_c)
    {M_a M_c : ℕ} {u_a : Fin M_a → ℚ} {u_c : Fin M_c → ℚ}
    (hua_spec : ∀ j : Fin M_a, 0 ≤ u_a j ∧ u_a j + L_a ≤ 1)
    (hua_cov : ∀ (a : ℚ) (t₁ t₂ : ℝ), (a : ℝ) < t₁ → t₁ < t₂ → t₂ ≤ (a : ℝ) + ((1 : ℚ) : ℝ) →
      t₂ - t₁ < T_lo → ∃ j : Fin M_a, ((a + u_a j : ℚ) : ℝ) < t₁ ∧ t₂ ≤ ((a + u_a j + L_a : ℚ) : ℝ))
    (huc_spec : ∀ j : Fin M_c, 0 ≤ u_c j ∧ u_c j + L_c ≤ 2)
    (huc_cov : ∀ (a : ℚ) (t₁ t₂ : ℝ), (a : ℝ) < t₁ → t₁ < t₂ → t₂ ≤ (a : ℝ) + ((2 : ℚ) : ℝ) →
      t₂ - t₁ < T_lo / 2 → ∃ j : Fin M_c, ((a + u_c j : ℚ) : ℝ) < t₁ ∧ t₂ ≤ ((a + u_c j + L_c : ℚ) : ℝ))
    (hBa_le : (M_a : ℝ) * b_a ≤ ε / 2)
    (hBc_le : (M_c : ℝ) * b_c ≤ ε / 4)
    {R : RateMatrix (SimState D n)}
    (hb_fault2 : ccaSwitchBound R (simFaultFn Tr n hn) (2 : ℝ) 1 true ≤ ε / 4)
    (hb_fault1 : ccaSwitchBound R (simFaultFn Tr n hn) (1 : ℝ) 1 true ≤ ε / 4)
    (hb_winA : ccaSwitchBound R (simStepFn Tr n hn) (L_a : ℝ) (3 * n) true ≤ b_a)
    (hb_winB : ccaSwitchBound R (simStepFn Tr n hn) (1 : ℝ) (3 * n - 1) false ≤ ε / 4)
    (hb_winC : ccaSwitchBound R (simStepFn Tr n hn) (L_c : ℝ) (2 * n) true ≤ b_c)
    (hb_coin : ∀ jb : Bool, condMaxR R (simProjSwitchFn Tr n hn) (simCoinFn Tr n hn jb) ≤ 1 / 2 + ε / 2)
    {FH : FilteredHistory (SimState D n)}
    (hCCA : IsCCATrajectory R 1 FH)
    (hinit0 : ∀ ω x, (FH.H.η ω x 0).2.1 = 0)
    (hEvents_proj : (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).EventsMeasurable
      (FH.map fun η x t => simProj (η x t))) :
    (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).IsStrongTrajectory
      (FH.map fun η x t => simProj (η x t)) := by
  classical
  let K_step := simStepFn Tr n hn
  let K_fault := simFaultFn Tr n hn
  let K'_proj := simProjSwitchFn Tr n hn
  let K''_coin := simCoinFn Tr n hn
  let M₁ := ccaCombinedMedium R 1
  let M₂ := primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1
  let isWin1 (v : SpaceTimeRect) : Prop :=
    ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ v = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 1)
  let isWin2 (v : SpaceTimeRect) : Prop :=
    ∃ (x : ℤ) (a₀ : ℚ), 0 ≤ a₀ ∧ v = SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ : ℝ) + 2)
  have hWin1_uniq : ∀ {v : SpaceTimeRect} {x₁ x₂ : ℤ} {a₁ a₂ : ℚ},
      v = SpaceTimeRect.siteRect x₁ (a₁ : ℝ) ((a₁ : ℝ) + 1) →
      v = SpaceTimeRect.siteRect x₂ (a₂ : ℝ) ((a₂ : ℝ) + 1) → x₁ = x₂ ∧ a₁ = a₂ := by
    intro v x₁ x₂ a₁ a₂ h1 h2
    have heq := h1.symm.trans h2
    exact ⟨by simpa [SpaceTimeRect.siteRect] using congrArg SpaceTimeRect.xLo heq,
      by simpa [SpaceTimeRect.siteRect] using congrArg SpaceTimeRect.tLo heq⟩
  have hWin2_uniq : ∀ {v : SpaceTimeRect} {x₁ x₂ : ℤ} {a₁ a₂ : ℚ},
      v = SpaceTimeRect.siteRect x₁ (a₁ : ℝ) ((a₁ : ℝ) + 2) →
      v = SpaceTimeRect.siteRect x₂ (a₂ : ℝ) ((a₂ : ℝ) + 2) → x₁ = x₂ ∧ a₁ = a₂ := by
    intro v x₁ x₂ a₁ a₂ h1 h2
    have heq := h1.symm.trans h2
    exact ⟨by simpa [SpaceTimeRect.siteRect] using congrArg SpaceTimeRect.xLo heq,
      by simpa [SpaceTimeRect.siteRect] using congrArg SpaceTimeRect.tLo heq⟩
  let Φ : DetCanonicalSimMap M₁ M₂ FH :=
    { map := fun η x t => simProj (η x t)
      n := fun a v =>
        match a with
        | .killer => 0
        | .dummy => 1
        | .dwPLb => if isWin1 v then 1 + M_a else 0
        | .dwPUb => if isWin1 v then 2 else 0
        | .comput => if isWin2 v then 3 + M_c else 0
        | .coin _ => if isWin2 v then (if ε ≤ 1 / 2 then 2 else 1) else 0
      k := fun a v _ =>
        match a with
        | .killer => 0
        | .dummy => 0
        | .dwPLb => if isWin1 v then 1 else 0
        | .dwPUb => if isWin1 v then 1 else 0
        | .comput => if isWin2 v then 1 else 0
        | .coin _ => if isWin2 v then (if ε ≤ 1 / 2 then 1 else 0) else 0
      cond := fun a v i j =>
        match a with
        | .killer => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .dwPLb =>
          if i.1 = 0 then .switchUpper K_fault 1 zero_lt_one 1
          else .switchUpper K_step L_a hLa_pos (3 * n)
        | .dwPUb =>
          if i.1 = 0 then .switchUpper K_fault 1 zero_lt_one 1
          else .switchLower K_step 1 zero_lt_one (3 * n - 1)
        | .comput =>
          if i.1 = 0 then .switchUpper K_fault 2 (by norm_num) 1
          else if i.1 = 1 then .switchLower K_step 1 zero_lt_one (3 * n - 1)
          else if i.1 = 2 then .switchLower K_step 1 zero_lt_one (3 * n - 1)
          else .switchUpper K_step L_c hLc_pos (2 * n)
        | .coin jb =>
          if hv : isWin2 v then
            let a₀ := Classical.choose (Classical.choose_spec hv)
            if i.1 = 0 then .switchUpper K_fault 2 (by norm_num) 1
            else .subsetHit K'_proj (K''_coin jb) (simCoinFn_sub Tr n hn jb) (if a₀ = 0 then 0 else 1)
          else .killer
      rect := fun a v i j =>
        match a with
        | .killer => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .dwPLb =>
          if hv : isWin1 v then
            let x := Classical.choose hv
            let a₀ := Classical.choose (Classical.choose_spec hv)
            if hi0 : i.1 = 0 then SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ)
            else
              let jIdx : Fin M_a := ⟨i.1 - 1, by
                have hi := i.2; simp only [hv, ite_true] at hi; omega⟩
              SpaceTimeRect.siteRect x ((a₀ + u_a jIdx : ℚ) : ℝ) ((a₀ + u_a jIdx + L_a : ℚ) : ℝ)
          else SpaceTimeRect.empty
        | .dwPUb =>
          if hv : isWin1 v then
            let x := Classical.choose hv
            let a₀ := Classical.choose (Classical.choose_spec hv)
            SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ)
          else SpaceTimeRect.empty
        | .comput =>
          if hv : isWin2 v then
            let x := Classical.choose hv
            let a₀ := Classical.choose (Classical.choose_spec hv)
            if hi0 : i.1 = 0 then SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ)
            else if hi1 : i.1 = 1 then SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ)
            else if hi2 : i.1 = 2 then SpaceTimeRect.siteRect x ((a₀ + 1 : ℚ) : ℝ) ((a₀ + 2 : ℚ) : ℝ)
            else
              let jIdx : Fin M_c := ⟨i.1 - 3, by
                have hi := i.2; simp only [hv, ite_true] at hi; omega⟩
              SpaceTimeRect.siteRect x ((a₀ + u_c jIdx : ℚ) : ℝ) ((a₀ + u_c jIdx + L_c : ℚ) : ℝ)
          else SpaceTimeRect.empty
        | .coin _ =>
          if hv : isWin2 v then
            let x := Classical.choose hv
            let a₀ := Classical.choose (Classical.choose_spec hv)
            SpaceTimeRect.siteRect x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ)
          else SpaceTimeRect.empty
      c := fun a v i j =>
        match a with
        | .killer => Fin.elim0 i
        | .dummy => Fin.elim0 j
        | .dwPLb =>
          if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal b_a
        | .dwPUb => ENNReal.ofReal (ε / 4)
        | .comput =>
          if i.1 < 3 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal b_c
        | .coin _ =>
          if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal (1 / 2 + ε / 2)
      c_ne_top := fun a v i j => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | dwPLb => by_cases h : i.1 = 0 <;> simp [h]
        | dwPUb => exact ENNReal.ofReal_ne_top
        | comput => by_cases h : i.1 < 3 <;> simp [h]
        | coin _ => by_cases h : i.1 = 0 <;> simp [h]
      b_le_c := fun a v i j => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | dwPLb =>
          by_cases h0 : i.1 = 0
          · simp only [h0, ite_true, M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_one]
            exact ENNReal.ofReal_le_ofReal hb_fault1
          · simp only [h0, ite_false, M₁, ccaCombinedMedium, ConstraintMedium.bENN]
            exact ENNReal.ofReal_le_ofReal hb_winA
        | dwPUb =>
          by_cases h0 : i.1 = 0
          · simp only [h0, ite_true, M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_one]
            exact ENNReal.ofReal_le_ofReal hb_fault1
          · simp only [h0, ite_false, M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_one]
            exact ENNReal.ofReal_le_ofReal hb_winB
        | comput =>
          by_cases h0 : i.1 = 0
          · simp only [h0, ite_true, (by norm_num : 0 < 3), M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_ofNat]
            exact ENNReal.ofReal_le_ofReal hb_fault2
          · by_cases h1 : i.1 = 1
            · simp only [h1, one_ne_zero, ite_false, ite_true, (by norm_num : 1 < 3),
                M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_one]
              exact ENNReal.ofReal_le_ofReal hb_winB
            · by_cases h2 : i.1 = 2
              · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false, ite_true,
                  (by norm_num : 2 < 3), M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_one]
                exact ENNReal.ofReal_le_ofReal hb_winB
              · have hge : ¬ (i.1 < 3) := by omega
                simp only [h0, h1, h2, hge, ite_false, M₁, ccaCombinedMedium, ConstraintMedium.bENN]
                exact ENNReal.ofReal_le_ofReal hb_winC
        | coin jb =>
          by_cases hv : isWin2 v
          · by_cases h0 : i.1 = 0
            · simp only [hv, h0, dite_true, ite_true, M₁, ccaCombinedMedium, ConstraintMedium.bENN, Rat.cast_ofNat]
              exact ENNReal.ofReal_le_ofReal hb_fault2
            · simp only [hv, h0, dite_true, ite_false, M₁, ccaCombinedMedium, ConstraintMedium.bENN]
              exact ENNReal.ofReal_le_ofReal (hb_coin jb)
          · simp only [hv, dite_false, M₁, ccaCombinedMedium, ConstraintMedium.bENN, ENNReal.ofReal_zero]
            exact bot_le
      rect_sub := fun a v i j => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j
        | dwPLb =>
          by_cases hv : isWin1 v
          · have hspec := Classical.choose_spec (Classical.choose_spec hv)
            by_cases h0 : i.1 = 0
            · simp only [hv, h0, dite_true]
              conv_rhs => rw [hspec.2]
              intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
              push_cast at ht; exact ht
            · simp only [hv, h0, dite_true, dite_false]
              conv_rhs => rw [hspec.2]
              intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
              let jIdx : Fin M_a := ⟨i.1 - 1, by have hi := i.2; simp only [hv, ite_true] at hi; omega⟩
              have hspec_u := hua_spec jIdx
              have h1 : (0 : ℝ) ≤ (u_a jIdx : ℝ) := by exact_mod_cast hspec_u.1
              have h2 : (u_a jIdx : ℝ) + (L_a : ℝ) ≤ 1 := by exact_mod_cast hspec_u.2
              push_cast at ht
              exact ⟨ht.1, by linarith, by linarith⟩
          · simp only [hv, dite_false]; simp
        | dwPUb =>
          by_cases hv : isWin1 v
          · have hspec := Classical.choose_spec (Classical.choose_spec hv)
            simp only [hv, dite_true]
            conv_rhs => rw [hspec.2]
            intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
            push_cast at ht; exact ht
          · simp only [hv, dite_false]; simp
        | comput =>
          by_cases hv : isWin2 v
          · have hspec := Classical.choose_spec (Classical.choose_spec hv)
            by_cases h0 : i.1 = 0
            · simp only [hv, h0, dite_true]
              conv_rhs => rw [hspec.2]
              intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
              push_cast at ht; exact ht
            · by_cases h1 : i.1 = 1
              · simp only [hv, h1, one_ne_zero, dite_true, dite_false]
                conv_rhs => rw [hspec.2]
                intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
                push_cast at ht; exact ⟨ht.1, ht.2.1, by linarith⟩
              · by_cases h2 : i.1 = 2
                · simp only [hv, h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, dite_true, dite_false]
                  conv_rhs => rw [hspec.2]
                  intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
                  push_cast at ht; exact ⟨ht.1, by linarith, ht.2.2⟩
                · simp only [hv, h0, h1, h2, dite_true, dite_false]
                  conv_rhs => rw [hspec.2]
                  intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
                  let jIdx : Fin M_c := ⟨i.1 - 3, by have hi := i.2; simp only [hv, ite_true] at hi; omega⟩
                  have hspec_u := huc_spec jIdx
                  have h1' : (0 : ℝ) ≤ (u_c jIdx : ℝ) := by exact_mod_cast hspec_u.1
                  have h2' : (u_c jIdx : ℝ) + (L_c : ℝ) ≤ 2 := by exact_mod_cast hspec_u.2
                  push_cast at ht
                  exact ⟨ht.1, by linarith, by linarith⟩
          · simp only [hv, dite_false]; simp
        | coin _ =>
          by_cases hv : isWin2 v
          · have hspec := Classical.choose_spec (Classical.choose_spec hv)
            simp only [hv, dite_true]
            conv_rhs => rw [hspec.2]
            intro ⟨y, t⟩ ht; rw [SpaceTimeRect.mem_siteRect_iff] at ht ⊢
            push_cast at ht; exact ht
          · simp only [hv, dite_false]; simp
      branch_disjoint := fun a v i j₁ j₂ hne => by
        cases a with
        | killer => exact Fin.elim0 i
        | dummy => exact Fin.elim0 j₁
        | dwPLb =>
          by_cases hv : isWin1 v
          · have h1 : j₁.1 < 1 := by have := j₁.2; simp only [hv, ite_true] at this; exact this
            have h2 : j₂.1 < 1 := by have := j₂.2; simp only [hv, ite_true] at this; exact this
            exact absurd (Fin.ext (by omega)) hne
          · have h0 : j₁.1 < 0 := by have := j₁.2; simp only [hv, ite_false] at this; exact this
            exact absurd h0 (Nat.not_lt_zero _)
        | dwPUb =>
          by_cases hv : isWin1 v
          · have h1 : j₁.1 < 1 := by have := j₁.2; simp only [hv, ite_true] at this; exact this
            have h2 : j₂.1 < 1 := by have := j₂.2; simp only [hv, ite_true] at this; exact this
            exact absurd (Fin.ext (by omega)) hne
          · have h0 : j₁.1 < 0 := by have := j₁.2; simp only [hv, ite_false] at this; exact this
            exact absurd h0 (Nat.not_lt_zero _)
        | comput =>
          by_cases hv : isWin2 v
          · have h1 : j₁.1 < 1 := by have := j₁.2; simp only [hv, ite_true] at this; exact this
            have h2 : j₂.1 < 1 := by have := j₂.2; simp only [hv, ite_true] at this; exact this
            exact absurd (Fin.ext (by omega)) hne
          · have h0 : j₁.1 < 0 := by have := j₁.2; simp only [hv, ite_false] at this; exact this
            exact absurd h0 (Nat.not_lt_zero _)
        | coin _ =>
          by_cases hv : isWin2 v
          · by_cases hεh : ε ≤ 1 / 2
            · have h1 : j₁.1 < 1 := by have := j₁.2; simp only [hv, hεh, ite_true] at this; exact this
              have h2 : j₂.1 < 1 := by have := j₂.2; simp only [hv, hεh, ite_true] at this; exact this
              exact absurd (Fin.ext (by omega)) hne
            · have h0 : j₁.1 < 0 := by have := j₁.2; simp only [hv, hεh, ite_true, ite_false] at this; exact this
              exact absurd h0 (Nat.not_lt_zero _)
          · have h0 : j₁.1 < 0 := by have := j₁.2; simp only [hv, ite_false] at this; exact this
            exact absurd h0 (Nat.not_lt_zero _)
      g_le := fun a v => Filter.Eventually.of_forall fun ω hg => by
        have hη := hCCA.cadlag ω
        cases a with
        | killer => exact False.elim hg
        | dummy => exact ⟨⟨0, Nat.zero_lt_one⟩, fun j => Fin.elim0 j⟩
        | dwPLb =>
          rcases hg with ⟨x, a₀, ha0, hv_eq, t₁, t₂, ht1, ht12, ht2, hsw1, hsw2, hclose⟩
          have hv : isWin1 v := ⟨x, a₀, ha0, hv_eq⟩
          have hspec := Classical.choose_spec (Classical.choose_spec hv)
          obtain ⟨hx_eq, ha_eq⟩ := hWin1_uniq hspec.2 hv_eq
          by_cases hf : 1 ≤ kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ)
          · refine ⟨⟨0, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
            dsimp only; simp only [hv, dite_true, ite_true, M₁, ccaCombinedMedium]
            refine ⟨x, a₀, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, hf⟩
          · have hf0 : kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ) = 0 := by omega
            have hcomb := sim_faultFree_combinatorics hTM hn hη x (by exact_mod_cast ha0)
              (by push_cast; linarith) hf0
            obtain ⟨jIdx, hj1, hj2⟩ := hua_cov a₀ t₁ t₂ ht1 ht12 (by simpa using ht2) hclose
            have hcnt_sub : 3 * n ≤ kSwitchCount 1 K_step (FH.H.η ω) x
                ((a₀ + u_a jIdx : ℚ) : ℝ) ((a₀ + u_a jIdx + L_a : ℚ) : ℝ) := by
              have h3n := hcomb.2.2.1 t₁ t₂ ht1 ht12 (by push_cast; exact ht2) hsw1 hsw2
              have hsub : kSwitchSet 1 K_step (FH.H.η ω) x t₁ t₂ ⊆
                  kSwitchSet 1 K_step (FH.H.η ω) x ((a₀ + u_a jIdx : ℚ) : ℝ) ((a₀ + u_a jIdx + L_a : ℚ) : ℝ) := by
                intro t ht; exact ⟨⟨lt_trans hj1 ht.1.1, le_trans ht.1.2 hj2⟩, ht.2⟩
              have ha_u_nn : (0 : ℝ) ≤ ((a₀ + u_a jIdx : ℚ) : ℝ) := by
                exact_mod_cast add_nonneg ha0 (hua_spec jIdx).1
              exact le_trans h3n (Set.ncard_le_ncard hsub (kSwitchSet_finite (B := 1) K_step hη x ha_u_nn))
            refine ⟨⟨1 + jIdx.1, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
            dsimp only
            have hne0 : 1 + jIdx.1 ≠ 0 := by omega
            simp only [hv, hne0, dite_true, dite_false, ite_false, M₁, ccaCombinedMedium]
            have hidx_eq : ∀ hlt, (⟨1 + jIdx.1 - 1, hlt⟩ : Fin M_a) = jIdx := fun _ => Fin.ext (by dsimp; omega)
            refine ⟨x, a₀ + u_a jIdx, ⟨?_, add_nonneg ha0 (hua_spec jIdx).1, by linarith⟩, hcnt_sub⟩
            rw [ha_eq, hx_eq, hidx_eq]
        | dwPUb =>
          rcases hg with ⟨x, a₀, ha0, hv_eq, hno⟩
          have hv : isWin1 v := ⟨x, a₀, ha0, hv_eq⟩
          have hspec := Classical.choose_spec (Classical.choose_spec hv)
          obtain ⟨hx_eq, ha_eq⟩ := hWin1_uniq hspec.2 hv_eq
          by_cases hf : 1 ≤ kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ)
          · refine ⟨⟨0, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
            dsimp only; simp only [hv, dite_true, ite_true, M₁, ccaCombinedMedium]
            refine ⟨x, a₀, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, hf⟩
          · have hf0 : kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ) = 0 := by omega
            have hcomb := sim_faultFree_combinatorics hTM hn hη x (by exact_mod_cast ha0)
              (by push_cast; linarith) hf0
            have hle := hcomb.2.2.2.1 (fun t ht => hno t ht.1 (by push_cast at ht; exact ht.2))
            refine ⟨⟨1, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
            dsimp only; simp only [hv, dite_true, one_ne_zero, ite_false, M₁, ccaCombinedMedium]
            refine ⟨x, a₀, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, hle⟩
        | comput =>
          rcases hg with ⟨x, a₀, ha0, hv_eq, hno_comp⟩
          rw [mul_one] at hv_eq
          have hv : isWin2 v := ⟨x, a₀, ha0, hv_eq⟩
          have hspec := Classical.choose_spec (Classical.choose_spec hv)
          obtain ⟨hx_eq, ha_eq⟩ := hWin2_uniq hspec.2 hv_eq
          by_cases hf : 1 ≤ kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ)
          · refine ⟨⟨0, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
            dsimp only; simp only [hv, dite_true, ite_true, M₁, ccaCombinedMedium]
            refine ⟨x, a₀, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, hf⟩
          · have hf0 : kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) = 0 := by omega
            have hcomb := sim_faultFree_combinatorics hTM hn hη x (by exact_mod_cast ha0)
              (by push_cast; linarith) hf0
            let η' : History 0 (DetRandState D) := fun y t => simProj (FH.H.η ω y t)
            have hη'_cadlag : IsRightContLocalFin η' :=
              { right_const := fun y t ht => by
                  obtain ⟨εr, hεr, hrc⟩ := hη.right_const y t ht
                  exact ⟨εr, hεr, fun u h1 h2 => congrArg simProj (hrc u h1 h2)⟩
                left_const := fun y t ht => by
                  obtain ⟨s, εl, hεl, hlc⟩ := hη.left_const y t ht
                  exact ⟨simProj s, εl, hεl, fun u h1 h2 => congrArg simProj (hlc u h1 h2)⟩
                locally_finite := fun y u1 u2 hu1 => by
                  refine (hη.locally_finite y u1 u2 hu1).subset fun t ⟨ht, hsw'⟩ => ⟨ht, ?_⟩
                  obtain ⟨s, εl, hεl, hlc⟩ := hη.left_const y t hsw'.1
                  have h1 : leftLimit (FH.H.η ω) y t = s := leftLimit_eq_of_const_left hεl hlc
                  have h2 : leftLimit η' y t = simProj s :=
                    leftLimit_eq_of_const_left hεl fun u hu1' hu2' => congrArg simProj (hlc u hu1' hu2')
                  exact ⟨hsw'.1, fun heq => hsw'.2 (by rw [h2, ← h1, heq])⟩ }
            by_cases hsw_w1 : ∃ t ∈ Set.Ioc (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ), IsSwitchTime η' x t
            · by_cases hsw_w2 : ∃ t ∈ Set.Ioc ((a₀ + 1 : ℚ) : ℝ) ((a₀ + 2 : ℚ) : ℝ), IsSwitchTime η' x t
              · have hσ_pair : ∃ s₁ s₂ : ℝ, sigma1 η' x (a₀ : ℝ) = some s₁ ∧ sigma2 η' x (a₀ : ℝ) = some s₂ ∧
                    (a₀ : ℝ) ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ ((a₀ + 2 : ℚ) : ℝ) ∧
                    ((s₁ = (a₀ : ℝ) ∧ (FH.H.η ω x (a₀ : ℝ)).2.1 = 0) ∨ ((a₀ : ℝ) < s₁ ∧ IsSwitchTime η' x s₁)) ∧
                    IsSwitchTime η' x s₂ ∧ (∀ t, s₁ < t → t < s₂ → ¬ IsSwitchTime η' x t) := by
                  by_cases hz : a₀ = 0
                  · subst hz
                    obtain ⟨s₂, hs2_mem, hs2_eq⟩ := hη'_cadlag.exists_firstSwitchAfter_le x (by exact_mod_cast ha0) hsw_w1
                    simp only [Rat.cast_zero] at hs2_eq
                    have hs2_spec := firstSwitchAfter_eq_some_iff.mp hs2_eq
                    refine ⟨0, s₂, by simp [sigma1], by simp [sigma2, sigma1, hs2_eq],
                      by simp, hs2_spec.1, by push_cast at hs2_mem ⊢; linarith [hs2_mem.2],
                      Or.inl ⟨by simp, by simpa using hinit0 ω x⟩, hs2_spec.2.1, hs2_spec.2.2⟩
                  · have hz' : (a₀ : ℝ) ≠ 0 := by exact_mod_cast hz
                    obtain ⟨s₁, hs1_mem, hs1_eq⟩ := hη'_cadlag.exists_firstSwitchAfter_le x (by exact_mod_cast ha0) hsw_w1
                    have hs1_spec := firstSwitchAfter_eq_some_iff.mp hs1_eq
                    have hex2 : ∃ t ∈ Set.Ioc s₁ ((a₀ + 2 : ℚ) : ℝ), IsSwitchTime η' x t := by
                      rcases hsw_w2 with ⟨t, ht, hswt⟩
                      exact ⟨t, ⟨lt_of_le_of_lt hs1_mem.2 ht.1, ht.2⟩, hswt⟩
                    obtain ⟨s₂, hs2_mem, hs2_eq⟩ := hη'_cadlag.exists_firstSwitchAfter_le x
                      (le_trans (by exact_mod_cast ha0) (le_of_lt hs1_mem.1)) hex2
                    have hs2_spec := firstSwitchAfter_eq_some_iff.mp hs2_eq
                    refine ⟨s₁, s₂, by simp [sigma1, hz', hs1_eq], by simp [sigma2, sigma1, hz', hs1_eq, hs2_eq],
                      le_of_lt hs1_mem.1, hs2_spec.1, hs2_mem.2,
                      Or.inr ⟨hs1_spec.1, hs1_spec.2.1⟩, hs2_spec.2.1, hs2_spec.2.2⟩
                obtain ⟨s₁, s₂, hσ1, hσ2, has1, hs12, hs2b, hs1_case, hs2_sw, hno_mid⟩ := hσ_pair
                obtain ⟨t_obs, h1_obs, hobs_2, h2n_cnt, ε_obs, hε_obs, hobs_tr⟩ :=
                  hcomb.2.2.2.2 s₁ s₂ has1 hs12 hs2b hs1_case hs2_sw hno_mid
                have hclose : s₂ - t_obs < T_lo / 2 := by
                  by_contra hge
                  push Not at hge
                  apply hno_comp
                  let u : ℝ := t_obs - min ε_obs (t_obs - s₁) / 2
                  have hm : 0 < min ε_obs (t_obs - s₁) := lt_min hε_obs (sub_pos.mpr h1_obs)
                  have hm1 : min ε_obs (t_obs - s₁) ≤ ε_obs := min_le_left _ _
                  have hm2 : min ε_obs (t_obs - s₁) ≤ t_obs - s₁ := min_le_right _ _
                  refine ⟨s₁, s₂, hσ1, hσ2, by push_cast at hs2b; linarith, u,
                    by dsimp [u]; linarith, by dsimp [u]; linarith,
                    hobs_tr u (by dsimp [u]; linarith) (by dsimp [u]; linarith)⟩
                obtain ⟨jIdx, hj1, hj2⟩ := huc_cov a₀ t_obs s₂ (lt_of_le_of_lt has1 h1_obs) hobs_2
                  (by push_cast at hs2b ⊢; exact hs2b) hclose
                have hcnt_sub : 2 * n ≤ kSwitchCount 1 K_step (FH.H.η ω) x
                    ((a₀ + u_c jIdx : ℚ) : ℝ) ((a₀ + u_c jIdx + L_c : ℚ) : ℝ) := by
                  have hsub : kSwitchSet 1 K_step (FH.H.η ω) x t_obs s₂ ⊆
                      kSwitchSet 1 K_step (FH.H.η ω) x ((a₀ + u_c jIdx : ℚ) : ℝ) ((a₀ + u_c jIdx + L_c : ℚ) : ℝ) := by
                    intro t ht; exact ⟨⟨lt_trans hj1 ht.1.1, le_trans ht.1.2 hj2⟩, ht.2⟩
                  have ha_u_nn : (0 : ℝ) ≤ ((a₀ + u_c jIdx : ℚ) : ℝ) := by
                    exact_mod_cast add_nonneg ha0 (huc_spec jIdx).1
                  exact le_trans h2n_cnt (Set.ncard_le_ncard hsub (kSwitchSet_finite (B := 1) K_step hη x ha_u_nn))
                refine ⟨⟨3 + jIdx.1, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
                dsimp only
                have hne0 : 3 + jIdx.1 ≠ 0 := by omega
                have hne1 : 3 + jIdx.1 ≠ 1 := by omega
                have hne2 : 3 + jIdx.1 ≠ 2 := by omega
                simp only [hv, hne0, hne1, hne2, dite_true, dite_false, ite_false, M₁, ccaCombinedMedium]
                have hidx_eq : ∀ hlt, (⟨3 + jIdx.1 - 3, hlt⟩ : Fin M_c) = jIdx := fun _ => Fin.ext (by dsimp; omega)
                refine ⟨x, a₀ + u_c jIdx, ⟨?_, add_nonneg ha0 (huc_spec jIdx).1, by linarith⟩, hcnt_sub⟩
                rw [ha_eq, hx_eq, hidx_eq]
              · push Not at hsw_w2
                have hf0_2 : kSwitchCount 1 K_fault (FH.H.η ω) x ((a₀ + 1 : ℚ) : ℝ) ((a₀ + 2 : ℚ) : ℝ) = 0 := by
                  have hsub : kSwitchSet 1 K_fault (FH.H.η ω) x ((a₀ + 1 : ℚ) : ℝ) ((a₀ + 2 : ℚ) : ℝ) ⊆
                      kSwitchSet 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) := by
                    intro t ht; exact ⟨⟨by push_cast at ht ⊢; linarith [ht.1.1], ht.1.2⟩, ht.2⟩
                  have hle := Set.ncard_le_ncard hsub (kSwitchSet_finite (B := 1) K_fault hη x (by exact_mod_cast ha0))
                  change kSwitchCount 1 K_fault (FH.H.η ω) x ((a₀ + 1 : ℚ) : ℝ) ((a₀ + 2 : ℚ) : ℝ) ≤
                    kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) at hle
                  omega
                have hcomb2 := sim_faultFree_combinatorics hTM hn hη x
                  (by push_cast; linarith [show (0 : ℝ) ≤ (a₀ : ℝ) by exact_mod_cast ha0])
                  (by push_cast; linarith) hf0_2
                have hle := hcomb2.2.2.2.1 hsw_w2
                refine ⟨⟨2, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
                dsimp only; simp only [hv, dite_true, dite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
                  ite_false, ite_true, M₁, ccaCombinedMedium]
                refine ⟨x, a₀ + 1, ⟨?_, by linarith, by linarith⟩, ?_⟩
                · rw [ha_eq, hx_eq]; congr 1; push_cast; ring
                · have heq2 : (((a₀ + 1 : ℚ) + 1 : ℚ) : ℝ) = ((a₀ + 2 : ℚ) : ℝ) := by push_cast; ring
                  simpa [K_step, heq2] using hle
            · push Not at hsw_w1
              have hf0_1 : kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ) = 0 := by
                have hsub : kSwitchSet 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ) ⊆
                    kSwitchSet 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) := by
                  intro t ht; exact ⟨⟨ht.1.1, by push_cast at ht ⊢; linarith [ht.1.2]⟩, ht.2⟩
                have hle := Set.ncard_le_ncard hsub (kSwitchSet_finite (B := 1) K_fault hη x (by exact_mod_cast ha0))
                change kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 1 : ℚ) : ℝ) ≤
                  kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) at hle
                omega
              have hcomb1 := sim_faultFree_combinatorics hTM hn hη x (by exact_mod_cast ha0)
                (by push_cast; linarith) hf0_1
              have hle := hcomb1.2.2.2.1 hsw_w1
              refine ⟨⟨1, by simp only [hv, ite_true]; omega⟩, fun j => ?_⟩
              dsimp only; simp only [hv, dite_true, dite_false, one_ne_zero, ite_false, ite_true, M₁, ccaCombinedMedium]
              refine ⟨x, a₀, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, hle⟩
        | coin jb =>
          rcases hg with ⟨x, a₀, ha0, hv_eq, s₂, hσ2, hs2_le, hrand⟩
          rw [mul_one] at hv_eq
          have hv : isWin2 v := ⟨x, a₀, ha0, hv_eq⟩
          have hspec := Classical.choose_spec (Classical.choose_spec hv)
          obtain ⟨hx_eq, ha_eq⟩ := hWin2_uniq hspec.2 hv_eq
          by_cases hεh : ε ≤ 1 / 2
          · by_cases hf : 1 ≤ kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ)
            · refine ⟨⟨0, by simp only [hv, hεh, ite_true]; omega⟩, fun j => ?_⟩
              dsimp only; simp only [hv, dite_true, ite_true, M₁, ccaCombinedMedium]
              refine ⟨x, a₀, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, hf⟩
            · have hf0 : kSwitchCount 1 K_fault (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) = 0 := by omega
              have hcomb := sim_faultFree_combinatorics hTM hn hη x (by exact_mod_cast ha0)
                (by push_cast; linarith) hf0
              have hhit : ccaSubsetHit 1 K'_proj (K''_coin jb) (FH.H.η ω) x (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ)
                  (if a₀ = 0 then 0 else 1) := by
                by_cases hz : a₀ = 0
                · subst hz
                  simp only [ite_true]
                  simp only [sigma2, sigma1, Rat.cast_zero, ite_true, firstSwitchAfter_eq_some_iff] at hσ2
                  have hs2_mem : s₂ ∈ Set.Ioc ((0 : ℚ) : ℝ) ((0 + 2 : ℚ) : ℝ) :=
                    ⟨by simpa using hσ2.1, by push_cast at hs2_le ⊢; linarith⟩
                  have hks := (hcomb.2.1 s₂ hs2_mem).mp hσ2.2.1
                  have hno : { u | u ∈ Set.Ioo ((0 : ℚ) : ℝ) s₂ ∧ IsKSwitchTime 1 K'_proj (FH.H.η ω) x u } = ∅ := by
                    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
                    rintro ⟨⟨hu1, hu2⟩, hku⟩
                    exact hσ2.2.2 u (by simpa using hu1) hu2
                      ((hcomb.2.1 u ⟨hu1, le_trans (le_of_lt hu2) hs2_mem.2⟩).mpr hku)
                  exact ⟨s₂, hs2_mem, hks, by rw [hno, Set.ncard_empty], ⟨hks.1, Finset.mem_filter.mpr ⟨hks.2, hrand⟩⟩⟩
                · simp only [hz, ite_false]
                  have hz' : (a₀ : ℝ) ≠ 0 := by exact_mod_cast hz
                  simp only [sigma2, sigma1, hz', ite_false] at hσ2
                  cases hσ1 : firstSwitchAfter (fun y t => simProj (FH.H.η ω y t)) x (a₀ : ℝ) with
                  | none => simp [hσ1] at hσ2
                  | some s₁ =>
                    rw [hσ1] at hσ2
                    have hs1_spec := firstSwitchAfter_eq_some_iff.mp hσ1
                    have hs2_spec := firstSwitchAfter_eq_some_iff.mp hσ2
                    have hs2_mem : s₂ ∈ Set.Ioc (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) :=
                      ⟨lt_trans hs1_spec.1 hs2_spec.1, by push_cast at hs2_le ⊢; linarith⟩
                    have hs1_mem : s₁ ∈ Set.Ioc (a₀ : ℝ) ((a₀ + 2 : ℚ) : ℝ) :=
                      ⟨hs1_spec.1, le_trans (le_of_lt hs2_spec.1) hs2_mem.2⟩
                    have hks1 := (hcomb.2.1 s₁ hs1_mem).mp hs1_spec.2.1
                    have hks2 := (hcomb.2.1 s₂ hs2_mem).mp hs2_spec.2.1
                    have hsing : { u | u ∈ Set.Ioo (a₀ : ℝ) s₂ ∧ IsKSwitchTime 1 K'_proj (FH.H.η ω) x u } = {s₁} := by
                      ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_singleton_iff]
                      constructor
                      · rintro ⟨⟨hu1, hu2⟩, hku⟩
                        have hswu := (hcomb.2.1 u ⟨hu1, le_trans (le_of_lt hu2) hs2_mem.2⟩).mpr hku
                        by_contra hne
                        rcases lt_or_gt_of_ne hne with hlt | hgt
                        · exact hs1_spec.2.2 u hu1 hlt hswu
                        · exact hs2_spec.2.2 u hgt hu2 hswu
                      · rintro rfl; exact ⟨⟨hs1_spec.1, hs2_spec.1⟩, hks1⟩
                    exact ⟨s₂, hs2_mem, hks2, by rw [hsing, Set.ncard_singleton], ⟨hks2.1, Finset.mem_filter.mpr ⟨hks2.2, hrand⟩⟩⟩
              refine ⟨⟨1, by simp only [hv, hεh, ite_true]; omega⟩, fun j => ?_⟩
              dsimp only; simp only [hv, dite_true, one_ne_zero, ite_false, M₁, ccaCombinedMedium]
              refine ⟨x, a₀, a₀ + 2, ⟨by rw [ha_eq, hx_eq], ha0, by linarith⟩, ?_⟩
              rwa [ha_eq]
          · refine ⟨⟨0, by simp only [hv, hεh, ite_true, ite_false]; omega⟩, fun j => ?_⟩
            have h0 : j.1 < 0 := by have := j.2; simp only [hv, hεh, ite_true, ite_false] at this; exact this
            exact absurd h0 (Nat.not_lt_zero _)
      b_ge := fun a v => by
        cases a with
        | killer => simp [M₂, primVarMedium, ConstraintMedium.bENN]
        | dummy => simp [M₂, primVarMedium, ConstraintMedium.bENN]
        | dwPLb =>
          dsimp only
          by_cases hv : isWin1 v
          · have hsum : (∑ i : Fin (if isWin1 v then 1 + M_a else 0),
                ∏ _j : Fin (if isWin1 v then 1 else 0),
                  if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal b_a) =
                ENNReal.ofReal (ε / 4) + ENNReal.ofReal ((M_a : ℝ) * b_a) := by
              generalize hN : (if isWin1 v then 1 + M_a else 0) = N
              generalize hK : (if isWin1 v then 1 else 0) = K
              have hN' : N = M_a + 1 := by rw [← hN]; simp only [hv, ite_true]; omega
              have hK' : K = 1 := by rw [← hK]; simp only [hv, ite_true]
              subst hN'; subst hK'
              simp only [Fin.prod_univ_one]
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg M_a), ENNReal.ofReal_natCast]
            rw [hsum, ← ENNReal.ofReal_add (by linarith) (mul_nonneg (Nat.cast_nonneg M_a) hba_nn)]
            simp only [M₂, primVarMedium, ConstraintMedium.bENN]
            exact ENNReal.ofReal_le_ofReal (by linarith [hBa_le])
          · have hzero : (∑ i : Fin (if isWin1 v then 1 + M_a else 0),
                ∏ _j : Fin (if isWin1 v then 1 else 0),
                  if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal b_a) = 0 := by simp [hv]
            rw [hzero]; exact bot_le
        | dwPUb =>
          dsimp only
          by_cases hv : isWin1 v
          · have hsum : (∑ _i : Fin (if isWin1 v then 2 else 0),
                ∏ _j : Fin (if isWin1 v then 1 else 0), ENNReal.ofReal (ε / 4)) =
                ENNReal.ofReal (ε / 2) := by
              generalize hN : (if isWin1 v then 2 else 0) = N
              generalize hK : (if isWin1 v then 1 else 0) = K
              have hN' : N = 2 := by rw [← hN]; simp only [hv, ite_true]
              have hK' : K = 1 := by rw [← hK]; simp only [hv, ite_true]
              subst hN'; subst hK'
              simp only [Fin.prod_univ_one, Fin.sum_univ_two]
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 1; ring
            rw [hsum]; simp only [M₂, primVarMedium, ConstraintMedium.bENN]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · have hzero : (∑ _i : Fin (if isWin1 v then 2 else 0),
                ∏ _j : Fin (if isWin1 v then 1 else 0), ENNReal.ofReal (ε / 4)) = 0 := by simp [hv]
            rw [hzero]; exact bot_le
        | comput =>
          dsimp only
          by_cases hv : isWin2 v
          · have hsum : (∑ i : Fin (if isWin2 v then 3 + M_c else 0),
                ∏ _j : Fin (if isWin2 v then 1 else 0),
                  if i.1 < 3 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal b_c) =
                ENNReal.ofReal (3 * (ε / 4)) + ENNReal.ofReal ((M_c : ℝ) * b_c) := by
              generalize hN : (if isWin2 v then 3 + M_c else 0) = N
              generalize hK : (if isWin2 v then 1 else 0) = K
              have hN' : N = 3 + M_c := by rw [← hN]; simp only [hv, ite_true]
              have hK' : K = 1 := by rw [← hK]; simp only [hv, ite_true]
              subst hN'; subst hK'
              simp only [Fin.prod_univ_one]
              rw [Fin.sum_univ_add]
              have h1 : (∑ i : Fin 3, if (Fin.castAdd M_c i).1 < 3 then ENNReal.ofReal (ε / 4)
                  else ENNReal.ofReal b_c) = ENNReal.ofReal (3 * (ε / 4)) := by
                have hall : ∀ i : Fin 3, (Fin.castAdd M_c i).1 < 3 := fun i => i.2
                simp only [hall, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
              have h2 : (∑ i : Fin M_c, if (Fin.natAdd 3 i).1 < 3 then ENNReal.ofReal (ε / 4)
                  else ENNReal.ofReal b_c) = ENNReal.ofReal ((M_c : ℝ) * b_c) := by
                have hnone : ∀ i : Fin M_c, ¬ ((Fin.natAdd 3 i).1 < 3) := fun i => by simp
                simp only [hnone, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg M_c), ENNReal.ofReal_natCast]
              rw [h1, h2]
            rw [hsum, ← ENNReal.ofReal_add (by linarith) (mul_nonneg (Nat.cast_nonneg M_c) hbc_nn)]
            simp only [M₂, primVarMedium, ConstraintMedium.bENN]
            exact ENNReal.ofReal_le_ofReal (by linarith [hBc_le])
          · have hzero : (∑ i : Fin (if isWin2 v then 3 + M_c else 0),
                ∏ _j : Fin (if isWin2 v then 1 else 0),
                  if i.1 < 3 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal b_c) = 0 := by simp [hv]
            rw [hzero]; exact bot_le
        | coin jb =>
          dsimp only
          by_cases hv : isWin2 v
          · by_cases hεh : ε ≤ 1 / 2
            · have hsum : (∑ i : Fin (if isWin2 v then (if ε ≤ 1 / 2 then 2 else 1) else 0),
                  ∏ _j : Fin (if isWin2 v then (if ε ≤ 1 / 2 then 1 else 0) else 0),
                    if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal (1 / 2 + ε / 2)) =
                  ENNReal.ofReal (1 / 2 + 3 * ε / 4) := by
                generalize hN : (if isWin2 v then (if ε ≤ 1 / 2 then 2 else 1) else 0) = N
                generalize hK : (if isWin2 v then (if ε ≤ 1 / 2 then 1 else 0) else 0) = K
                have hN' : N = 2 := by rw [← hN]; simp only [hv, hεh, ite_true]
                have hK' : K = 1 := by rw [← hK]; simp only [hv, hεh, ite_true]
                subst hN'; subst hK'
                simp only [Fin.prod_univ_one, Fin.sum_univ_two, Fin.val_zero,
                  Fin.val_one, one_ne_zero, ite_true, ite_false]
                rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 1; ring
              rw [hsum]; simp only [M₂, primVarMedium, ConstraintMedium.bENN]
              rw [min_eq_right (by linarith)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            · have hsum : (∑ i : Fin (if isWin2 v then (if ε ≤ 1 / 2 then 2 else 1) else 0),
                  ∏ _j : Fin (if isWin2 v then (if ε ≤ 1 / 2 then 1 else 0) else 0),
                    if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal (1 / 2 + ε / 2)) = 1 := by
                generalize hN : (if isWin2 v then (if ε ≤ 1 / 2 then 2 else 1) else 0) = N
                generalize hK : (if isWin2 v then (if ε ≤ 1 / 2 then 1 else 0) else 0) = K
                have hN' : N = 1 := by rw [← hN]; simp only [hv, hεh, ite_true, ite_false]
                have hK' : K = 0 := by rw [← hK]; simp only [hv, hεh, ite_true, ite_false]
                subst hN'; subst hK'
                simp only [Fin.prod_univ_zero, Fin.sum_univ_one]
              rw [hsum]; simp only [M₂, primVarMedium, ConstraintMedium.bENN]
              rw [min_eq_left (by linarith), ENNReal.ofReal_one]
          · have hzero : (∑ i : Fin (if isWin2 v then (if ε ≤ 1 / 2 then 2 else 1) else 0),
                ∏ _j : Fin (if isWin2 v then (if ε ≤ 1 / 2 then 1 else 0) else 0),
                  if i.1 = 0 then ENNReal.ofReal (ε / 4) else ENNReal.ofReal (1 / 2 + ε / 2)) = 0 := by
              simp [hv]
            rw [hzero]; exact bot_le }
  exact Φ.preserves_strong hCCA.events_meas hEvents_proj (proposition_7_17_strong hCCA)

/-- **Perturbation-Robust Theorem 7.3 (Simulation of `Prim-var(Tr, 1, T_lo, 1, ε)` by noisy `CCA`):**
For any time-marking `Tr` on `DetRandState D`, any `0 < T_lo < 1`, and any `0 < ε ≤ 1`,
there exist `n ≥ 1`, a noisy (`IsNoisy`) transition rate matrix `R₀` on `SimState D n`, and
`ε' > 0` such that for EVERY `ε'`-perturbation `R` of `R₀` and EVERY trajectory `FH` of `CCA(R, 1)`
starting at phase `0` (with measurable projected `Prim-var` events), `FH.map (fun η x t => simProj (η x t))`
is a strong trajectory of `Prim-var(Tr, 1, T_lo, 1, ε)`. -/
theorem theorem_7_3_perturbed {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (Tr : DetTr (DetRandState D)) (hTM : IsTimeMarking Tr)
    {T_lo ε : ℝ} (hT_lo : 0 < T_lo) (hT_lt : T_lo < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n) (R₀ : RateMatrix (SimState D n)) (ε' : ℝ),
      IsNoisyRate R₀ ∧ 0 < ε' ∧
      ∀ (R : RateMatrix (SimState D n)), IsRatePerturbation R₀ R ε' →
      ∀ (FH : FilteredHistory (SimState D n)),
        IsCCATrajectory R 1 FH →
        (∀ ω x, (FH.H.η ω x 0).2.1 = 0) →
        (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).EventsMeasurable
          (FH.map fun η x t => simProj (η x t)) →
        (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).IsStrongTrajectory
          (FH.map fun η x t => simProj (η x t)) := by
  classical
  -- Step 1: Choose covering windows for Conditions (a) and (c) depending ONLY on `T_lo`.
  let T_mid : ℝ := (T_lo + 1) / 2
  have hTmid_pos : 0 < T_mid := by dsimp [T_mid]; linarith
  have hTlo_mid : T_lo < T_mid := by dsimp [T_mid]; linarith
  have hTmid_lt1 : T_mid < 1 := by dsimp [T_mid]; linarith
  obtain ⟨L_a, hLa_gt, hLa_lt⟩ := exists_rat_btwn hTlo_mid
  have hLa_pos : (0 : ℚ) < L_a := by exact_mod_cast (lt_trans hT_lo hLa_gt)
  obtain ⟨M_a, u_a, hua_spec, hua_cov⟩ := exists_rat_window_cover (W := 1) hT_lo hLa_gt
    (by exact_mod_cast lt_trans hLa_lt hTmid_lt1)
  have hhalf_lt : T_lo / 2 < (2 / 3 : ℝ) * T_mid := by dsimp [T_mid]; linarith
  obtain ⟨L_c, hLc_gt, hLc_lt⟩ := exists_rat_btwn hhalf_lt
  have hLc_pos : (0 : ℚ) < L_c := by exact_mod_cast (lt_trans (by linarith : (0 : ℝ) < T_lo / 2) hLc_gt)
  obtain ⟨M_c, u_c, huc_spec, huc_cov⟩ := exists_rat_window_cover (W := 2)
    (by linarith : (0 : ℝ) < T_lo / 2) hLc_gt (by push_cast; linarith)
  -- Ratios strictly separated from `1`.
  let α_a : ℝ := ((L_a : ℝ) / T_mid + 1) / 2
  have hαa_gt : (L_a : ℝ) / T_mid < α_a := by
    have hlt1 : (L_a : ℝ) / T_mid < 1 := (div_lt_one hTmid_pos).mpr hLa_lt
    dsimp [α_a]; linarith
  have hαa_lt1 : α_a < 1 := by
    have hlt1 : (L_a : ℝ) / T_mid < 1 := (div_lt_one hTmid_pos).mpr hLa_lt
    dsimp [α_a]; linarith
  have hαa_pos : 0 < α_a := by
    have h0 : 0 < (L_a : ℝ) / T_mid := div_pos (lt_trans hT_lo hLa_gt) hTmid_pos
    dsimp [α_a]; linarith
  let α_b : ℝ := (1 / T_mid + 1) / 2
  have hαb_gt1 : 1 < α_b := by
    have hgt1 : 1 < 1 / T_mid := (one_lt_div hTmid_pos).mpr hTmid_lt1
    dsimp [α_b]; linarith
  have hαb_lt : α_b < 1 / T_mid := by
    have hgt1 : 1 < 1 / T_mid := (one_lt_div hTmid_pos).mpr hTmid_lt1
    dsimp [α_b]; linarith
  let α_c : ℝ := ((3 / 2 : ℝ) * ((L_c : ℝ) / T_mid) + 1) / 2
  have h32_lt1 : (3 / 2 : ℝ) * ((L_c : ℝ) / T_mid) < 1 := by
    have h1 : (L_c : ℝ) / T_mid < 2 / 3 := (div_lt_iff₀ hTmid_pos).mpr (by linarith)
    linarith
  have hαc_gt : (3 / 2 : ℝ) * ((L_c : ℝ) / T_mid) < α_c := by dsimp [α_c]; linarith
  have hαc_lt1 : α_c < 1 := by dsimp [α_c]; linarith
  have hαc_pos : 0 < α_c := by
    have h0 : 0 < (L_c : ℝ) / T_mid := div_pos (lt_trans (by linarith : (0 : ℝ) < T_lo / 2) hLc_gt) hTmid_pos
    dsimp [α_c]; linarith
  -- Step 2: Choose `n ≥ 1` large enough to make all Chebyshev bounds tiny!
  let B_a : ℝ := (M_a : ℝ) * α_a / (3 * (1 - α_a) ^ 2)
  let B_b : ℝ := (1 / T_mid) / (3 * (α_b - 1) ^ 2)
  let B_c : ℝ := (M_c : ℝ) * α_c / (2 * (1 - α_c) ^ 2)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max 1 (max (B_a / (ε / 2)) (max (B_b / (ε / 4)) (B_c / (ε / 4)))))
  have hn : 0 < n := by
    have h1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
    exact_mod_cast lt_trans zero_lt_one h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBa_le : (M_a : ℝ) * (α_a / (3 * (n : ℝ) * (1 - α_a) ^ 2)) ≤ ε / 2 := by
    have h1 : B_a / (ε / 2) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt
    have h2 : B_a ≤ (ε / 2) * (n : ℝ) := by
      have := le_of_lt ((div_lt_iff₀ (by linarith : 0 < ε / 2)).mp h1)
      linarith
    have h3 : (M_a : ℝ) * (α_a / (3 * (n : ℝ) * (1 - α_a) ^ 2)) = B_a / (n : ℝ) := by
      dsimp [B_a]; field_simp
    rw [h3, div_le_iff₀ hn_pos]; exact h2
  have hBb_le : (1 / T_mid) / (3 * (n : ℝ) * (α_b - 1) ^ 2) ≤ ε / 4 := by
    have h1 : B_b / (ε / 4) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn_gt
    have h2 : B_b ≤ (ε / 4) * (n : ℝ) := by
      have := le_of_lt ((div_lt_iff₀ (by linarith : 0 < ε / 4)).mp h1)
      linarith
    have h3 : (1 / T_mid) / (3 * (n : ℝ) * (α_b - 1) ^ 2) = B_b / (n : ℝ) := by
      dsimp [B_b]; field_simp
    rw [h3, div_le_iff₀ hn_pos]; exact h2
  have hBc_le : (M_c : ℝ) * (α_c / (2 * (n : ℝ) * (1 - α_c) ^ 2)) ≤ ε / 4 := by
    have h1 : B_c / (ε / 4) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn_gt
    have h2 : B_c ≤ (ε / 4) * (n : ℝ) := by
      have := le_of_lt ((div_lt_iff₀ (by linarith : 0 < ε / 4)).mp h1)
      linarith
    have h3 : (M_c : ℝ) * (α_c / (2 * (n : ℝ) * (1 - α_c) ^ 2)) = B_c / (n : ℝ) := by
      dsimp [B_c]; field_simp
    rw [h3, div_le_iff₀ hn_pos]; exact h2
  -- Step 3: Choose `η₀ > 0` (so `ε_tot := 2 * η₀` satisfies all perturbation inequalities).
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let C : ℝ := (Fintype.card (SimState D n) : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact_mod_cast Fintype.card_pos (α := SimState D n)
  let lam : ℝ := (3 * (n : ℝ)) / T_mid
  have hlam_pos : 0 < lam := div_pos (by positivity) hTmid_pos
  have hgap_a : 0 < (3 * (n : ℝ) * α_a - (L_a : ℝ) * lam) / ((L_a : ℝ) * C) := by
    have hnum : 0 < 3 * (n : ℝ) * α_a - (L_a : ℝ) * lam := by
      have h1 : (L_a : ℝ) * lam = 3 * (n : ℝ) * ((L_a : ℝ) / T_mid) := by dsimp [lam]; ring
      rw [h1]; nlinarith only [hαa_gt, hn_pos]
    exact div_pos hnum (mul_pos (lt_trans hT_lo hLa_gt) hC_pos)
  have hgap_b : 0 < (lam - 3 * (n : ℝ) * α_b) / C := by
    have hnum : 0 < lam - 3 * (n : ℝ) * α_b := by
      have h1 : lam = 3 * (n : ℝ) * (1 / T_mid) := by dsimp [lam]; ring
      rw [h1]; nlinarith only [hαb_lt, hn_pos]
    exact div_pos hnum hC_pos
  have hgap_c : 0 < (2 * (n : ℝ) * α_c - (L_c : ℝ) * lam) / ((L_c : ℝ) * C) := by
    have hnum : 0 < 2 * (n : ℝ) * α_c - (L_c : ℝ) * lam := by
      have h1 : (L_c : ℝ) * lam = 2 * (n : ℝ) * ((3 / 2 : ℝ) * ((L_c : ℝ) / T_mid)) := by dsimp [lam]; ring
      rw [h1]; nlinarith only [hαc_gt, hn_pos]
    exact div_pos hnum (mul_pos (lt_trans (by linarith : (0 : ℝ) < T_lo / 2) hLc_gt) hC_pos)
  have hgap_f : 0 < ε / (8 * C) := div_pos hε0 (by positivity)
  have hgap_coin : 0 < (ε * lam) / (8 + 4 * ε) := div_pos (mul_pos hε0 hlam_pos) (by linarith)
  let ε_tot : ℝ := min ((3 * (n : ℝ) * α_a - (L_a : ℝ) * lam) / ((L_a : ℝ) * C))
    (min ((lam - 3 * (n : ℝ) * α_b) / C)
      (min ((2 * (n : ℝ) * α_c - (L_c : ℝ) * lam) / ((L_c : ℝ) * C))
        (min (ε / (8 * C)) ((ε * lam) / (8 + 4 * ε)))))
  have hεtot_pos : 0 < ε_tot :=
    lt_min hgap_a (lt_min hgap_b (lt_min hgap_c (lt_min hgap_f hgap_coin)))
  let η₀ : ℝ := ε_tot / 2
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; linarith
  -- Return `(n, inferInstance, hn, simNoisyRate ... η₀, η₀)`.
  refine ⟨n, inferInstance, hn, simNoisyRate Tr n hn T_lo hT_lo η₀ hη₀_pos, η₀,
    simNoisyRate_isNoisy Tr n hn T_lo hT_lo η₀ hη₀_pos, hη₀_pos, ?_⟩
  intro R hpert₀ FH hCCA hinit0 hEvents_proj
  have hpert : IsRatePerturbation (simIdealRate Tr n hn T_lo hT_lo) R ε_tot := by
    have h2 : 2 * η₀ = ε_tot := by dsimp [η₀]; ring
    rw [← h2]; exact simNoisyRate_pert_ideal Tr n hn T_lo hT_lo η₀ hη₀_pos hpert₀
  have hrb := simPert_rate_bounds Tr n hn T_lo hT_lo (le_of_lt hεtot_pos) hpert
  rcases hrb with ⟨hfault_rate, hstep_lo, hstep_hi, hcoin_rate⟩
  -- Deduce exact numeric upper bounds on `ccaCombinedMedium R 1` for our 5 condition types!
  let K_step := simStepFn Tr n hn
  let K_fault := simFaultFn Tr n hn
  let K'_proj := simProjSwitchFn Tr n hn
  let K''_coin := simCoinFn Tr n hn
  have hCε_a : (L_a : ℝ) * (lam + C * ε_tot) ≤ 3 * (n : ℝ) * α_a := by
    have hle : ε_tot ≤ (3 * (n : ℝ) * α_a - (L_a : ℝ) * lam) / ((L_a : ℝ) * C) := min_le_left _ _
    have hmul := (le_div_iff₀ (mul_pos (lt_trans hT_lo hLa_gt) hC_pos)).mp hle
    have hrew : (L_a : ℝ) * (lam + C * ε_tot) = (L_a : ℝ) * lam + ε_tot * ((L_a : ℝ) * C) := by ring
    linarith [hmul, hrew]
  have hCε_b : 3 * (n : ℝ) * α_b ≤ lam - C * ε_tot := by
    have hle : ε_tot ≤ (lam - 3 * (n : ℝ) * α_b) / C := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul := (le_div_iff₀ hC_pos).mp hle
    have hrew : C * ε_tot = ε_tot * C := by ring
    linarith [hmul, hrew]
  have hCε_c : (L_c : ℝ) * (lam + C * ε_tot) ≤ 2 * (n : ℝ) * α_c := by
    have hle : ε_tot ≤ (2 * (n : ℝ) * α_c - (L_c : ℝ) * lam) / ((L_c : ℝ) * C) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hmul := (le_div_iff₀ (mul_pos (lt_trans (by linarith : (0 : ℝ) < T_lo / 2) hLc_gt) hC_pos)).mp hle
    have hrew : (L_c : ℝ) * (lam + C * ε_tot) = (L_c : ℝ) * lam + ε_tot * ((L_c : ℝ) * C) := by ring
    linarith [hmul, hrew]
  have hCε_f : 2 * (C * ε_tot) ≤ ε / 4 := by
    have hle : ε_tot ≤ ε / (8 * C) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C)).mp hle
    have hrew : ε_tot * (8 * C) = 4 * (2 * (C * ε_tot)) := by ring
    linarith [hmul, hrew]
  have hε_coin : 2 * ε_tot < lam ∧ (lam / 2 + ε_tot) / (lam - 2 * ε_tot) ≤ 1 / 2 + ε / 2 := by
    have hle : ε_tot ≤ (ε * lam) / (8 + 4 * ε) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hmul : ε_tot * (8 + 4 * ε) ≤ ε * lam := (le_div_iff₀ (by linarith)).mp hle
    have hlt : 2 * ε_tot < lam := by
      have h1 : ε_tot * 8 < ε_tot * (8 + 4 * ε) := by nlinarith only [hεtot_pos, hε0]
      have h2 : ε * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right hε1 (le_of_lt hlam_pos)
      linarith
    refine ⟨hlt, ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < lam - 2 * ε_tot)]
    have hrew : (1 / 2 + ε / 2) * (lam - 2 * ε_tot) - (lam / 2 + ε_tot) =
        (ε * lam - ε_tot * (4 + 2 * ε)) / 2 := by ring
    have hpos4 : 0 ≤ ε_tot * (4 + 2 * ε) := by positivity
    linarith [hmul, hrew, hpos4]
  -- Concrete `ccaSwitchBound` inequalities:
  have hb_fault2 : ccaSwitchBound R K_fault (2 : ℝ) 1 true ≤ ε / 4 := by
    unfold ccaSwitchBound; simp only [ite_true]
    exact le_trans (min_le_right _ _) (by linarith [hfault_rate])
  have hb_fault1 : ccaSwitchBound R K_fault (1 : ℝ) 1 true ≤ ε / 4 := by
    unfold ccaSwitchBound; simp only [ite_true]
    exact le_trans (min_le_right _ _) (by linarith [hfault_rate, mul_nonneg (le_of_lt hC_pos) (le_of_lt hεtot_pos)])
  have hb_winA : ccaSwitchBound R K_step (L_a : ℝ) (3 * n) true ≤ α_a / (3 * (n : ℝ) * (1 - α_a) ^ 2) := by
    have hμ_le : (L_a : ℝ) * rateHi R K_step ≤ 3 * (n : ℝ) * α_a :=
      le_trans (mul_le_mul_of_nonneg_left hstep_hi (le_of_lt (lt_trans hT_lo hLa_gt))) hCε_a
    have hμ_lt : (L_a : ℝ) * rateHi R K_step < ((3 * n : ℕ) : ℝ) := by
      push_cast; nlinarith only [hαa_lt1, hn_pos, hμ_le]
    have hne1 : 3 * n ≠ 1 := by omega
    unfold ccaSwitchBound; simp only [ite_true, hne1, ite_false, hμ_lt]
    refine le_trans (min_le_right _ _) ?_
    have hden_ge : 3 * (n : ℝ) * (1 - α_a) ≤ ((3 * n : ℕ) : ℝ) - (L_a : ℝ) * rateHi R K_step := by
      push_cast; linarith
    have hden_pos : 0 < (3 * (n : ℝ) * (1 - α_a)) ^ 2 := sq_pos_of_pos (by nlinarith only [hαa_lt1, hn_pos])
    have hsq_le : (3 * (n : ℝ) * (1 - α_a)) ^ 2 ≤ (((3 * n : ℕ) : ℝ) - (L_a : ℝ) * rateHi R K_step) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hαa_lt1, hn_pos]) hden_ge 2
    calc ((L_a : ℝ) * rateHi R K_step) / (((3 * n : ℕ) : ℝ) - (L_a : ℝ) * rateHi R K_step) ^ 2
        ≤ (3 * (n : ℝ) * α_a) / (3 * (n : ℝ) * (1 - α_a)) ^ 2 :=
          div_le_div₀ (by positivity) hμ_le hden_pos hsq_le
      _ = α_a / (3 * (n : ℝ) * (1 - α_a) ^ 2) := by field_simp
  have hb_winB : ccaSwitchBound R K_step (1 : ℝ) (3 * n - 1) false ≤ ε / 4 := by
    have hμ_ge : 3 * (n : ℝ) * α_b ≤ (1 : ℝ) * rateLo R K_step := by rw [one_mul]; exact le_trans hCε_b hstep_lo
    -- Prove `x / (x - k)^2 ≤ (1 / T_mid) / (3n * (α_b - 1)^2)` directly for ALL `x ≥ 3n * α_b`!
    have hk_lt : ((3 * n - 1 : ℕ) : ℝ) < (1 : ℝ) * rateLo R K_step := by
      have hcast : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; nlinarith only [hαb_gt1, hn_pos, hμ_ge]
    unfold ccaSwitchBound; simp only [Bool.false_eq_true, ite_false, hk_lt, ite_true]
    refine le_trans (min_le_right _ _) (le_trans ?_ hBb_le)
    let x : ℝ := (1 : ℝ) * rateLo R K_step
    let y : ℝ := 3 * (n : ℝ) * α_b
    have hxy : y ≤ x := hμ_ge
    have hc : ((3 * n - 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast Nat.sub_le (3 * n) 1
    have hden1 : 0 < x - ((3 * n - 1 : ℕ) : ℝ) := by linarith
    have hden2 : 0 < x - 3 * (n : ℝ) := by dsimp [y] at hxy; nlinarith only [hαb_gt1, hn_pos, hxy]
    have hstep1 : x / (x - ((3 * n - 1 : ℕ) : ℝ)) ^ 2 ≤ x / (x - 3 * (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hden2) (pow_le_pow_left₀ (le_of_lt hden2) (by linarith) 2)
    have hstep2 : x / (x - 3 * (n : ℝ)) ^ 2 ≤ y / (y - 3 * (n : ℝ)) ^ 2 := by
      have hy_sub : 0 < y - 3 * (n : ℝ) := by dsimp [y]; nlinarith only [hαb_gt1, hn_pos]
      rw [div_le_div_iff₀ (sq_pos_of_pos hden2) (sq_pos_of_pos hy_sub)]
      have h3n_pos : 0 < 3 * (n : ℝ) := by positivity
      have hy_gt : 3 * (n : ℝ) < y := by dsimp [y]; nlinarith only [hαb_gt1, hn_pos]
      have hprod : (3 * (n : ℝ)) ^ 2 ≤ x * y := by nlinarith only [hy_gt, hxy, h3n_pos]
      have hid : y * (x - 3 * (n : ℝ)) ^ 2 - x * (y - 3 * (n : ℝ)) ^ 2 =
          (x - y) * (x * y - (3 * (n : ℝ)) ^ 2) := by ring
      nlinarith only [hid, hxy, hprod]
    have hstep3 : y / (y - 3 * (n : ℝ)) ^ 2 ≤ (1 / T_mid) / (3 * (n : ℝ) * (α_b - 1) ^ 2) := by
      have hy_eq : y / (y - 3 * (n : ℝ)) ^ 2 = α_b / (3 * (n : ℝ) * (α_b - 1) ^ 2) := by
        dsimp [y]; field_simp
      rw [hy_eq]
      exact div_le_div_of_nonneg_right (le_of_lt hαb_lt) (by positivity)
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  have hb_winC : ccaSwitchBound R K_step (L_c : ℝ) (2 * n) true ≤ α_c / (2 * (n : ℝ) * (1 - α_c) ^ 2) := by
    have hμ_le : (L_c : ℝ) * rateHi R K_step ≤ 2 * (n : ℝ) * α_c :=
      le_trans (mul_le_mul_of_nonneg_left hstep_hi (le_of_lt (lt_trans (by linarith : (0 : ℝ) < T_lo / 2) hLc_gt))) hCε_c
    have hμ_lt : (L_c : ℝ) * rateHi R K_step < ((2 * n : ℕ) : ℝ) := by
      push_cast; nlinarith only [hαc_lt1, hn_pos, hμ_le]
    have hne1 : 2 * n ≠ 1 := by omega
    unfold ccaSwitchBound; simp only [ite_true, hne1, ite_false, hμ_lt]
    refine le_trans (min_le_right _ _) ?_
    have hden_ge : 2 * (n : ℝ) * (1 - α_c) ≤ ((2 * n : ℕ) : ℝ) - (L_c : ℝ) * rateHi R K_step := by
      push_cast; linarith
    have hden_pos : 0 < (2 * (n : ℝ) * (1 - α_c)) ^ 2 := sq_pos_of_pos (by nlinarith only [hαc_lt1, hn_pos])
    have hsq_le : (2 * (n : ℝ) * (1 - α_c)) ^ 2 ≤ (((2 * n : ℕ) : ℝ) - (L_c : ℝ) * rateHi R K_step) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hαc_lt1, hn_pos]) hden_ge 2
    calc ((L_c : ℝ) * rateHi R K_step) / (((2 * n : ℕ) : ℝ) - (L_c : ℝ) * rateHi R K_step) ^ 2
        ≤ (2 * (n : ℝ) * α_c) / (2 * (n : ℝ) * (1 - α_c)) ^ 2 :=
          div_le_div₀ (by positivity) hμ_le hden_pos hsq_le
      _ = α_c / (2 * (n : ℝ) * (1 - α_c) ^ 2) := by field_simp
  have hb_coin : ∀ jb : Bool, condMaxR R K'_proj (K''_coin jb) ≤ 1 / 2 + ε / 2 := fun jb =>
    le_trans (hcoin_rate jb hε_coin.1) hε_coin.2
  exact theorem_7_3_simMap hTM hn hT_lo hT_lt hε0 hε1
    (by positivity) (by positivity) hLa_pos hLc_pos hua_spec hua_cov huc_spec huc_cov
    hBa_le hBc_le hb_fault2 hb_fault1 hb_winA hb_winB hb_winC hb_coin hCCA hinit0 hEvents_proj

/-- **Theorem 7.3 (Simulation by noisy `CCA`, p. 72):**
For `M = Prim-var(Tr, 1, T_lo, 1, ε)` with time-marking `Tr` (eq. (7.24)) and `0 < T_lo < 1`,
there exists a noisy transition rate matrix `R` on a finite state space `S'` and a projection
`π : S' → DetRandState D` such that `π ∘ η` is a strong trajectory of `M` for every trajectory `η`
of `CCA(R, 1)` starting at phase `0`. -/
theorem theorem_7_3 {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (Tr : DetTr (DetRandState D)) (hTM : IsTimeMarking Tr)
    {T_lo ε : ℝ} (hT_lo : 0 < T_lo) (hT_lt : T_lo < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n) (R : RateMatrix (SimState D n)),
      IsNoisyRate R ∧
      ∀ (FH : FilteredHistory (SimState D n)),
        IsCCATrajectory R 1 FH →
        (∀ ω x, (FH.H.η ω x 0).2.1 = 0) →
        (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).EventsMeasurable
          (FH.map fun η x t => simProj (η x t)) →
        (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).IsStrongTrajectory
          (FH.map fun η x t => simProj (η x t)) := by
  obtain ⟨n, hnz, hn, R₀, ε', hnoisy, hε', hsim⟩ := theorem_7_3_perturbed Tr hTM hT_lo hT_lt hε0 hε1
  refine ⟨n, hnz, hn, R₀, hnoisy, hsim R₀ fun s r _ => by simp only [sub_self, abs_zero]; exact le_of_lt hε'⟩

/-! #### Theorems 7.4–7.6, Theorem 3.2, and Corollary 7.21 (Continuous-Time Generalizations) -/

/-- Convenience shorthand for `Prim-var(Tr, 1, 1/2, 1, ε)` (Theorems 7.4–7.6, p. 74). -/
noncomputable def primVarHalf {D : Type} (Tr : DetTr (DetRandState D))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ConstraintMedium (DetRandState D) :=
  primVarMedium Tr 1 (1 / 2) 1 ε (by norm_num) (by norm_num) hε0 hε1

/-- **Theorem 7.4 (Continuous-time self-organizing storage in `Prim-var`, p. 74):**
Generalization of Theorem 3.1 allowing `Prim-var(Tr', 1, 0.5, 1, ε)` with strong trajectories
(where `Tr'` is time-marking) in place of discrete-time `CA_ε(Tr')`. -/
def Theorem_7_4_Stmt : Prop :=
  ∀ c₁ : ℝ, 1 < c₁ →
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (Tr' : DetTr (DetRandState D)) (_ : IsTimeMarking Tr')
      (V : Type) (_ : Fintype V) (readF : DetRandState D → V)
      (ξ : V → Config 0 (DetRandState D)) (ε₀ C : ℝ),
      0 < ε₀ ∧ ∃ (hε₀1 : ε₀ ≤ 1), 0 ≤ C ∧
      (∀ s, Homogeneous (ξ s)) ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ ε₀),
      ∀ (s : V) (FH : FilteredHistory (DetRandState D)),
        (primVarHalf Tr' ε (le_of_lt hε0) (le_trans hε1 hε₀1)).IsStrongTrajectory FH →
        (∀ ω x, FH.H.η ω x 0 = ξ s x) →
        ∀ (x : Site 0) (t : ℝ), 0 ≤ t →
          (FH.H.μ { ω | readF (FH.H.η ω x t) ≠ s }).toReal < (t + 1) ^ (-c₁) + C * ε

/-- **Theorem 7.5 (Continuous-time infinite-string storage in `Prim-var`, p. 74):**
Generalization of Theorem 3.3 allowing `Prim-var(Tr', 1, 0.5, 1, ε)` with strong trajectories. -/
def Theorem_7_5_InfStmt : Prop :=
  ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (Tr' : DetTr (DetRandState D)) (_ : IsTimeMarking Tr')
      (readF : DetRandState D → Alph)
      (ψ_star : (Site 0 → Alph) → Config 0 (DetRandState D))
      (ε₀ C : ℝ),
      0 < ε₀ ∧ ∃ (hε₀1 : ε₀ ≤ 1), 0 ≤ C ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ ε₀),
      ∀ (ρ : Site 0 → Alph) (FH : FilteredHistory (DetRandState D)),
        (primVarHalf Tr' ε (le_of_lt hε0) (le_trans hε1 hε₀1)).IsStrongTrajectory FH →
        (∀ ω x, FH.H.η ω x 0 = ψ_star ρ x) →
        ∀ (x : Site 0) (t : ℝ), 0 ≤ t →
          (FH.H.μ { ω | readF (FH.H.η ω x t) ≠ ρ x }).toReal ≤ C * ε

/-- **Theorem 7.6 (Reliable computation in `Prim-var`, p. 74):**
Generalization of Theorem 3.4 / Theorem 6.1 allowing `Prim-var(Tr', 1, 0.5, 1, ε)` with strong
trajectories in place of discrete-time `CA_ε(Tr')`. -/
def Theorem_7_6_Stmt : Prop :=
  ∀ (A : Type) [Fintype A] (M : StandardComputingTr A) (δ : ℝ), 0 < δ →
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (Tr' : DetTr (DetRandState D)) (_ : IsTimeMarking Tr')
      (_input' output' : DetRandState D → StdSym)
      (s₀ : DetRandState D) (setColor : DetRandState D → ColorVal → DetRandState D)
      (ψ_star : List StdSym → List (DetRandState D))
      (c₁ : ℝ),
      1 < c₁ ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (ρ : List StdSym) (t : ℕ) (t' : ℝ) (x : Site 0),
        0 ≤ t' → t' > (t : ℝ) * h1 (t : ℝ) c₁ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (hε₀1 : ε₀ ≤ 1),
        ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ ε₀),
        ∀ (FH : FilteredHistory (DetRandState D)),
          (primVarHalf Tr' ε (le_of_lt hε0) (le_trans hε1 hε₀1)).IsStrongTrajectory FH →
          (∀ ω y, FH.H.η ω y 0 = InitInf s₀ setColor ψ_star ρ y) →
          ∀ (ζ : DiscreteHistory 0 A),
            M.Tr.IsTrajectory ζ →
            (∀ y : ℤ,
              if h : 0 ≤ y ∧ y.toNat < ρ.length
              then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
              else ζ y 0 = M.allStar) →
            (FH.H.μ { ω | ¬ (M.output (ζ x t)).SpecLe (output' (FH.H.η ω x t')) }).toReal < δ

/-- **Continuous-time self-organizing storage (`Theorem 3.2` / `Corollary 7.21` interface):**
For any prescribed error margin `δ > 0` (matching the fixed-`n` simulation of Theorem 7.3),
a noisy 1D rate matrix `R₀` remembers a field `readF : S' → V` in a self-organizing way
(homogeneous initial configurations `ξ' s`) with decay `f(t)` under all sufficiently small
`ε'`-perturbations `R` of `R₀`. -/
def RemembersFieldSelfOrg {S' V : Type} [Fintype S'] [DecidableEq S'] [Nonempty S']
    (R₀ : RateMatrix S') (readF : S' → V) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  IsNoisyRate R₀ ∧
  ∃ (ε' : ℝ) (ξ' : V → Config 0 S') (projMeas : FilteredHistory S' → Prop),
    0 < ε' ∧ (∀ s, Homogeneous (ξ' s)) ∧
    ∀ (R : RateMatrix S'), IsRatePerturbation R₀ R ε' →
    ∀ (s : V) (FH : FilteredHistory S'),
      IsCCATrajectory R 1 FH →
      projMeas FH →
      (∀ ω x, FH.H.η ω x 0 = ξ' s x) →
      ∀ (x : Site 0) (t : ℝ), 0 ≤ t →
        (FH.H.μ { ω | readF (FH.H.η ω x t) ≠ s }).toReal < f t + δ

/-- **Statement of Theorem 3.2 (Continuous-time 1D self-organizing information storage, p. 22):**
For every `c₁ > 1` and every `δ > 0`, there exists a noisy 1D continuous-time rate matrix `R₀`
on a finite state space `S'` remembering a field in a self-organizing way with decay `(t + 1)^(-c₁)`
and error margin `< (t + 1)^(-c₁) + δ` under all sufficiently small perturbations of `R₀`. -/
def Theorem_3_2_Stmt : Prop :=
  ∀ (c₁ δ : ℝ), 1 < c₁ → 0 < δ →
    ∃ (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (_ : Nonempty S')
      (V : Type) (_ : Fintype V) (R₀ : RateMatrix S') (readF : S' → V),
      RemembersFieldSelfOrg R₀ readF (fun t => (t + 1) ^ (-c₁)) δ

/-- **Corollary 7.21 (Part 1 — Storage & Proof of Theorem 3.2 from Theorem 7.4 + Theorem 7.3):**
Theorem 7.4 together with Theorem 7.3 implies Theorem 3.2 (for every `c₁ > 1` and `δ > 0`, a
noisy 1D continuous-time rate matrix `R₀` remembers a field in a self-organizing way under all
sufficiently small perturbations of `R₀`). -/
theorem corollary_7_21_of_7_4 (h74 : Theorem_7_4_Stmt) : Theorem_3_2_Stmt := by
  intro c₁ δ hc₁ hδ
  obtain ⟨D, _, _, _, Tr', hTM, V, _, readF, ξ, ε₀, C, hε₀, hε₀1, hC0, hHom, hStore⟩ := h74 c₁ hc₁
  -- Choose `ε ∈ (0, ε₀]` small enough that `C * ε ≤ δ`.
  let ε : ℝ := min ε₀ (δ / (C + 1))
  have hε_pos : 0 < ε := lt_min hε₀ (div_pos hδ (by linarith))
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := le_trans hε_le hε₀1
  have hCε_le : C * ε ≤ δ := by
    have h1 : ε ≤ δ / (C + 1) := min_le_right _ _
    have h2 : ε * (C + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  obtain ⟨n, hnz, hn, R₀, ε', hnoisy, hε'_pos, hsim⟩ :=
    theorem_7_3_perturbed Tr' hTM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hε_pos hε_le1
  refine ⟨SimState D n, inferInstance, inferInstance, inferInstance,
    V, inferInstance, R₀, fun s => readF (simProj s), hnoisy, ε',
    fun s x => ((ξ s (x - 1), ξ s x, ξ s (x + 1)), ⟨0, by omega⟩),
    fun FH => (primVarHalf Tr' ε (le_of_lt hε_pos) hε_le1).EventsMeasurable
      (FH.map fun η x t => simProj (η x t)),
    hε'_pos, ?_, ?_⟩
  · -- Homogeneous initial configurations `ξ s` lift to homogeneous phase-0 configurations on `SimState D n`!
    intro s
    obtain ⟨q, hq⟩ := hHom s
    exact ⟨((q, q, q), ⟨0, by omega⟩), fun x => by simp [hq]⟩
  · intro R hpert s FH hCCA hMeas hinit x t ht
    have hinit0 : ∀ ω y, (FH.H.η ω y 0).2.1 = 0 := fun ω y => by rw [hinit ω y]
    have hStrong := hsim R hpert FH hCCA hinit0 hMeas
    have hinit_proj : ∀ ω y, (FH.map fun η x t => simProj (η x t)).H.η ω y 0 = ξ s y := fun ω y => by
      dsimp [FilteredHistory.map]; rw [hinit ω y]; rfl
    have hbound := hStore ε hε_pos hε_le s (FH.map fun η x t => simProj (η x t)) hStrong hinit_proj x t ht
    exact lt_of_lt_of_le hbound (by linarith)

/-- **Corollary 7.21 (Part 2 — Infinite-String Storage in Noisy `CCA` from Theorem 7.5 + Theorem 7.3):**
For any finite alphabet `Alph` and any prescribed error bound `δ > 0`, there exist a noisy 1D
continuous-time rate matrix `R₀`, an encoding `ψ'_*`, and `ε' > 0` such that all `ε'`-perturbations
of `R₀` preserve `ρ` with pointwise error probability `≤ δ`. -/
theorem corollary_7_21_of_7_5 (h75 : Theorem_7_5_InfStmt) :
    ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph] (δ : ℝ), 0 < δ →
      ∃ (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (_ : Nonempty S')
        (R₀ : RateMatrix S') (readF' : S' → Alph)
        (ψ' : (Site 0 → Alph) → Config 0 S') (ε' : ℝ)
        (projMeas : FilteredHistory S' → Prop),
        IsNoisyRate R₀ ∧ 0 < ε' ∧
        ∀ (R : RateMatrix S'), IsRatePerturbation R₀ R ε' →
        ∀ (ρ : Site 0 → Alph) (FH : FilteredHistory S'),
          IsCCATrajectory R 1 FH →
          projMeas FH →
          (∀ ω x, FH.H.η ω x 0 = ψ' ρ x) →
          ∀ (x : Site 0) (t : ℝ), 0 ≤ t →
            (FH.H.μ { ω | readF' (FH.H.η ω x t) ≠ ρ x }).toReal ≤ δ := by
  intro Alph _ _ δ hδ
  obtain ⟨D, _, _, _, Tr', hTM, readF, ψ_star, ε₀, C, hε₀, hε₀1, hC0, hStore⟩ := h75 Alph
  let ε : ℝ := min ε₀ (δ / (C + 1))
  have hε_pos : 0 < ε := lt_min hε₀ (div_pos hδ (by linarith))
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := le_trans hε_le hε₀1
  have hCε_le : C * ε ≤ δ := by
    have h1 : ε ≤ δ / (C + 1) := min_le_right _ _
    have h2 : ε * (C + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  obtain ⟨n, hnz, hn, R₀, ε', hnoisy, hε'_pos, hsim⟩ :=
    theorem_7_3_perturbed Tr' hTM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hε_pos hε_le1
  refine ⟨SimState D n, inferInstance, inferInstance, inferInstance,
    R₀, fun s => readF (simProj s),
    fun ρ x => ((ψ_star ρ (x - 1), ψ_star ρ x, ψ_star ρ (x + 1)), ⟨0, by omega⟩),
    ε',
    fun FH => (primVarHalf Tr' ε (le_of_lt hε_pos) hε_le1).EventsMeasurable
      (FH.map fun η x t => simProj (η x t)),
    hnoisy, hε'_pos, ?_⟩
  intro R hpert ρ FH hCCA hMeas hinit x t ht
  have hinit0 : ∀ ω y, (FH.H.η ω y 0).2.1 = 0 := fun ω y => by rw [hinit ω y]
  have hStrong := hsim R hpert FH hCCA hinit0 hMeas
  have hinit_proj : ∀ ω y, (FH.map fun η x t => simProj (η x t)).H.η ω y 0 = ψ_star ρ y := fun ω y => by
    dsimp [FilteredHistory.map]; rw [hinit ω y]; rfl
  exact le_trans (hStore ε hε_pos hε_le ρ (FH.map fun η x t => simProj (η x t)) hStrong hinit_proj x t ht) hCε_le

/-- **Corollary 7.21 (Part 3 — Reliable Computation in Noisy `CCA` from Theorem 7.6 + Theorem 7.3):**
In Theorem 7.6, `Tr'` and `Prim-var(Tr', 1, 0.5, 1, ε)` can be replaced by a noisy continuous-time
rate matrix `R₀` and all sufficiently small perturbations `R` of `R₀`. -/
theorem corollary_7_21_of_7_6 (h76 : Theorem_7_6_Stmt) :
    ∀ (A : Type) [Fintype A] (M : StandardComputingTr A) (δ : ℝ), 0 < δ →
      ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
        (output' : DetRandState D → StdSym)
        (s₀ : DetRandState D) (setColor : DetRandState D → ColorVal → DetRandState D)
        (ψ_star : List StdSym → List (DetRandState D))
        (c₁ : ℝ),
        1 < c₁ ∧
        (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
        ∀ (ρ : List StdSym) (t : ℕ) (t' : ℝ) (x : Site 0),
          0 ≤ t' → t' > (t : ℝ) * h1 (t : ℝ) c₁ →
          ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n) (R₀ : RateMatrix (SimState D n)) (ε' : ℝ)
            (projMeas : FilteredHistory (SimState D n) → Prop),
            IsNoisyRate R₀ ∧ 0 < ε' ∧
            ∀ (R : RateMatrix (SimState D n)), IsRatePerturbation R₀ R ε' →
            ∀ (FH : FilteredHistory (SimState D n)),
              IsCCATrajectory R 1 FH →
              projMeas FH →
              (∀ ω y, FH.H.η ω y 0 =
                ((InitInf s₀ setColor ψ_star ρ (y - 1),
                  InitInf s₀ setColor ψ_star ρ y,
                  InitInf s₀ setColor ψ_star ρ (y + 1)), ⟨0, by omega⟩)) →
              ∀ (ζ : DiscreteHistory 0 A),
                M.Tr.IsTrajectory ζ →
                (∀ y : ℤ,
                  if h : 0 ≤ y ∧ y.toNat < ρ.length
                  then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
                  else ζ y 0 = M.allStar) →
                (FH.H.μ { ω | ¬ (M.output (ζ x t)).SpecLe (output' (simProj (FH.H.η ω x t'))) }).toReal < δ := by
  intro A _ M δ hδ
  obtain ⟨D, _, _, _, Tr', hTM, _input', output', s₀, setColor, ψ_star, c₁, hc₁, hlen, hComp⟩ :=
    h76 A M δ hδ
  refine ⟨D, inferInstance, inferInstance, inferInstance, output', s₀, setColor, ψ_star, c₁, hc₁, hlen, ?_⟩
  intro ρ t t' x ht' ht'gt
  obtain ⟨ε₀, hε₀, hε₀1, hComp'⟩ := hComp ρ t t' x ht' ht'gt
  obtain ⟨n, hnz, hn, R₀, ε', hnoisy, hε'_pos, hsim⟩ :=
    theorem_7_3_perturbed Tr' hTM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hε₀ hε₀1
  refine ⟨n, hnz, hn, R₀, ε',
    fun FH => (primVarHalf Tr' ε₀ (le_of_lt hε₀) hε₀1).EventsMeasurable
      (FH.map fun η x t => simProj (η x t)),
    hnoisy, hε'_pos, ?_⟩
  intro R hpert FH hCCA hMeas hinit ζ hζ hζ0
  have hinit0 : ∀ ω y, (FH.H.η ω y 0).2.1 = 0 := fun ω y => by rw [hinit ω y]
  have hStrong := hsim R hpert FH hCCA hinit0 hMeas
  have hinit_proj : ∀ ω y, (FH.map fun η x t => simProj (η x t)).H.η ω y 0 =
      InitInf s₀ setColor ψ_star ρ y := fun ω y => by
    dsimp [FilteredHistory.map]; rw [hinit ω y]; rfl
  exact hComp' ε₀ hε₀ le_rfl (FH.map fun η x t => simProj (η x t)) hStrong hinit_proj ζ hζ hζ0

end Gacs.Sec07



