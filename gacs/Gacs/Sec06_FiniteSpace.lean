import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Gacs.Sec05_Hierarchy
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Section 6: Results for the Finite Space

Faithful Lean 4 formalization of Section 6 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

## Section 6.1 — Relaxation Time and Ergodicity
- **Notation 6.1:** Site spaces `Λ = (ℤ_m)^d` (`m = 0` is `ℤ^d`, `m > 0` is the finite torus
  `(ℤ/mℤ)^d`), boxes `Λ(n) = ([-n, n] ∩ ℤ)^d`, cylinder events and probabilities `ν(s)` (eq. 6.1).
- **Definitions 6.2–6.4:** Weak convergence, Markov operator `P` constructed via Mathlib's
  infinite product measure (`Measure.infinitePi`) and Giry bind (`Measure.bind`), exact cylinder
  transition formula (eq. 6.2), invariant measures, and ergodicity.
- **Finite-space ergodicity of noisy PCAs** (p. 53): proved via Dobrushin `ℓ¹`-contraction,
  giving a unique invariant measure and exponential decay of `D_m^n(t)`.
- **Definition 6.6:** The 2D Toom majority rule `R` on `H = {(0,0), (0,1), (1,0)}`.
- **Definitions 6.8–6.10:** Variation distance `d_n(μ, ν)`, maximal variation distance `D_m^n(t)`,
  monotonicity in `t`, and relaxation time `r_m(n, δ)`.
- **Lemma 6.11:** If `r_∞(n, δ) < (m - 1)/2 - n` and `n < (m - 1)/2`, then
  `r_m(n, δ) ≤ r_∞(n, δ)` (proved via periodic lifting `ν ↦ ν_∞` and sharp `t = r + 1`
  cone injectivity), plus its contrapositive non-ergodicity criterion.
- **Example 6.12 & Definition 6.13:** Alternating configurations on `ℤ` and `StronglyNotForgetful`
  (repaired to require two nonempty disjoint weakly closed, translation-closed sets of
  `P`-invariant measures; see Errata notes below).

## Section 6.2 — Information Storage and Computation in Finite Space
- **Definition 6.14 & eq. (6.3):** Gács–Reif 3D automaton `Tr'` on `ℤ_m × ℤ_m × ℤ_N` and proof
  that the plane-replicated history `ζ(i, j, n, t) = ξ(n, t)` is a trajectory of `CA(Tr')`.
- **Proposition 6.15 (Gács–Reif):** Exact public statement for 3D `ε`-perturbed trajectories.
- **Finite-space clauses of Theorems 3.1 & 3.3, and Theorem 6.1** (reliable computation in finite
  or infinite space), plus proved reductions:
  - `Theorem_3_1_FinStmt → Theorem_3_1_InfStmt`
  - `Theorem_3_3_FinStmt → Theorem_3_3_InfStmt`
  - `Theorem_6_1_Stmt → Theorem_3_4_Stmt`
  - `Theorem_6_1_Stmt` applied to the trivial identity computing CA yields finite-space storage
  - Finite-space relaxation time lower bound `r_N(0, δ) ≥ Ω(ε^{-h₀(N, c₂)})` from `Theorem_3_1_FinStmt`
  - Finite-space amplifier-conditional storage error bound (`FiniteAmplifierSystem`).

## Paper errata / subtle points noted during formalization
1. **Eq. (6.2) (Definition 6.3, p. 53):** The product `∏_{j=-n+1}^{n-1}` over `r ∈ S^{2n+1}`
   computes `(P μ)(s)` for `s ∈ S^{Λ(n-1)}` rather than `s ∈ S^{Λ(n)}` (an off-by-one between
   `n` and `n - 1` relative to Notation 6.1).
2. **Proof of Lemma 6.11 (p. 56):** With `r = r_∞(n, δ) = sup {t : D_∞^n(t) > δ}`, proving
   `D_m^n(r) ≤ D_∞^n(r)` does not by itself imply `r_m(n, δ) ≤ r` when `D_∞^n(r) > δ`; one needs
   `D_m^n(r + 1) ≤ D_∞^n(r + 1) ≤ δ`. Remarkably, the hypothesis `r < (m - 1)/2 - n` still
   suffices because for `t = r + 1` steps, the time-1 dependency box `Λ(n + r)` has width
   `2(n + r) + 1 < m` (injective mod `m`), while time-0 wrapping is handled automatically by the
   `m`-periodic lift `ν_∞`.
3. **Definition 6.13 (p. 57):** The manuscript states "two disjoint (weakly) closed
   translation-invariant sets of measures", omitting that the sets must be *nonempty* and consist
   of *`P`-invariant* measures (without mentioning `P`, the condition would hold vacuously for
   every `P`).
4. **Theorem 3.1 finite-space sentence (p. 21):** States "at time `t`, the probability of
   forgetting it at time `t` is bounded by `ε^{h₀(N, c₂)}`", omitting the `f(t) + O(ε)` base error
   and the time factor `t` that appear in Theorems 3.3 and 6.1 (and are implied by the very next
   sentence: "memory lasts ... for a time exponential in `h₀(N, c₂)`").
-/

namespace Gacs.Sec06

open MeasureTheory Filter Topology

/-! ### Section 6.1: Site Spaces, Boxes, Cylinder Events, and Local Transition Matrices -/

/-- `d`-dimensional site space `Λ_m = (ℤ_m)^d`, where `m = 0` is `ℤ^d` and `m > 0` is `(ℤ/mℤ)^d`
(Notation 6.1, Definition 6.9). -/
abbrev SiteD (d m : ℕ) : Type := Fin d → ZMod m

/-- Configurations on `Λ_m = (ℤ_m)^d`. -/
abbrev ConfigD (d m : ℕ) (S : Type*) : Type _ := SiteD d m → S

/-- The canonical projection `ℤ^d → (ℤ_m)^d`. -/
def projSite (d m : ℕ) (x : Fin d → ℤ) : SiteD d m :=
  fun i => (x i : ZMod m)

/-- Periodic lift of a configuration on `(ℤ_m)^d` to an `m`-periodic configuration on `ℤ^d`. -/
def liftConfig (d m : ℕ) {S : Type*} (ξ : ConfigD d m S) : ConfigD d 0 S :=
  fun x => ξ (projSite d m x)

/-- The finite box `Λ(n) = ([-n, n] ∩ ℤ)^d` (Notation 6.1). -/
def Box (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem mem_Box {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ Box d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [Box]

/-- Injectivity of `projSite d m` on `Box d n` whenever `0 < m` and `2 * n + 1 ≤ m`. -/
theorem projSite_injOn_Box {d m n : ℕ} (hm : 0 < m) (hmn : 2 * n + 1 ≤ m) :
    Set.InjOn (projSite d m) (Box d n : Set (Fin d → ℤ)) := by
  intro x hx y hy hxy
  have hx' := mem_Box.mp (Finset.mem_coe.mp hx)
  have hy' := mem_Box.mp (Finset.mem_coe.mp hy)
  funext i
  have hmod : (x i : ZMod m) = (y i : ZMod m) := congrFun hxy i
  have hdvd : (m : ℤ) ∣ (x i - y i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hmod
  rcases hdvd with ⟨k, hk⟩
  have hlo : -((2 * n : ℕ) : ℤ) ≤ x i - y i := by
    have := (hx' i).1; have := (hy' i).2; push_cast; omega
  have hhi : x i - y i ≤ ((2 * n : ℕ) : ℤ) := by
    have := (hx' i).2; have := (hy' i).1; push_cast; omega
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hkm : (m : ℤ) ≤ |x i - y i| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      nlinarith
    have hlt : |x i - y i| < (m : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    linarith
  rw [hk0, mul_zero] at hk
  omega

/-- Cylinder event `{ξ : ∀ x ∈ I, ξ (projSite d m x) = s x}` on `ConfigD d m S`. -/
def cyl (d m : ℕ) {S : Type*} (I : Finset (Fin d → ℤ)) (s : I → S) : Set (ConfigD d m S) :=
  { ξ | ∀ x : I, ξ (projSite d m x.1) = s x }

/-- Box cylinder event `{ξ : ∀ x ∈ Λ(n), ξ(x) = s_x}` (Notation 6.1, eq. (6.1)). -/
def boxCyl (d m n : ℕ) {S : Type*} (s : Box d n → S) : Set (ConfigD d m S) :=
  cyl d m (Box d n) s

theorem projSite_zero (d : ℕ) (x : Fin d → ℤ) : projSite d 0 x = x := by
  funext i
  exact Int.cast_id

theorem liftConfig_preimage_cyl (d m : ℕ) {S : Type*} (I : Finset (Fin d → ℤ)) (s : I → S) :
    liftConfig d m ⁻¹' cyl d 0 I s = cyl d m I s := by
  ext ξ
  simp [cyl, liftConfig, projSite_zero]

theorem measurable_liftConfig (d m : ℕ) {S : Type*} [MeasurableSpace S] :
    Measurable (liftConfig d m (S := S)) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (projSite d m x)

theorem measurableSet_cyl (d m : ℕ) {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (I : Finset (Fin d → ℤ)) (s : I → S) :
    MeasurableSet (cyl d m I s) := by
  have h : cyl d m I s = ⋂ x : I, (fun ξ : ConfigD d m S => ξ (projSite d m x.1)) ⁻¹' {s x} := by
    ext ξ; simp [cyl]
  rw [h]
  exact MeasurableSet.iInter fun x =>
    (measurable_pi_apply (projSite d m x.1)) (MeasurableSet.of_discrete)

/-- A probability distribution on `ConfigD d m S`. -/
structure ConfigDist (d m : ℕ) (S : Type*) [MeasurableSpace S] where
  μ : Measure (ConfigD d m S)
  isProb : IsProbabilityMeasure μ

attribute [instance] ConfigDist.isProb

namespace ConfigDist

@[ext]
theorem ext {d m : ℕ} {S : Type*} [MeasurableSpace S]
    {μ ν : ConfigDist d m S} (h : μ.μ = ν.μ) : μ = ν := by
  cases μ; cases ν; simp only [mk.injEq]; exact h

/-- Cylinder probability `ν(s) = ν{ξ : ξ(x) = s_x for all x ∈ Λ(n)}` (eq. (6.1)). -/
noncomputable def boxProb {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : ConfigDist d m S) (n : ℕ) (s : Box d n → S) : ℝ :=
  (ν.μ (boxCyl d m n s)).toReal

theorem boxProb_nonneg {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : ConfigDist d m S) (n : ℕ) (s : Box d n → S) :
    0 ≤ ν.boxProb n s := ENNReal.toReal_nonneg

theorem sum_cyl_eq_one {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (ν : ConfigDist d m S) (I : Finset (Fin d → ℤ)) :
    ∑ s : I → S, (ν.μ (cyl d m I s)).toReal = 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (I → S)) : Set (I → S))
      (fun s => cyl d m I s) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h₁ h₂
    apply hne
    funext x
    exact (h₁ x).symm.trans (h₂ x)
  have huniv : (⋃ s ∈ (Finset.univ : Finset (I → S)), cyl d m I s) = Set.univ := by
    ext ξ
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
    exact ⟨fun x => ξ (projSite d m x.1), fun _ => rfl⟩
  have hmeas : ∀ s ∈ (Finset.univ : Finset (I → S)), MeasurableSet (cyl d m I s) :=
    fun s _ => measurableSet_cyl d m I s
  have hsum_enn : ∑ s : I → S, ν.μ (cyl d m I s) = 1 := by
    rw [← measure_biUnion_finset hdisj hmeas, huniv, measure_univ]
  have hfin : ∀ s ∈ (Finset.univ : Finset (I → S)), ν.μ (cyl d m I s) ≠ ⊤ :=
    fun s _ => measure_ne_top _ _
  rw [← ENNReal.toReal_sum hfin, hsum_enn, ENNReal.toReal_one]

theorem sum_boxProb_eq_one {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (ν : ConfigDist d m S) (n : ℕ) :
    ∑ s : Box d n → S, ν.boxProb n s = 1 :=
  ν.sum_cyl_eq_one (Box d n)

/-- Periodic lift of a distribution on `(ℤ_m)^d` to an `m`-periodic distribution on `ℤ^d`. -/
noncomputable def liftPeriodic {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : ConfigDist d m S) : ConfigDist d 0 S where
  μ := ν.μ.map (liftConfig d m)
  isProb := ⟨by
    rw [Measure.map_apply (measurable_liftConfig d m) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

theorem liftPeriodic_cyl {d m : ℕ} {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (ν : ConfigDist d m S) (I : Finset (Fin d → ℤ)) (s : I → S) :
    ν.liftPeriodic.μ (cyl d 0 I s) = ν.μ (cyl d m I s) := by
  dsimp [liftPeriodic]
  rw [Measure.map_apply (measurable_liftConfig d m) (measurableSet_cyl d 0 I s),
      liftConfig_preimage_cyl]

theorem liftPeriodic_boxProb {d m : ℕ} {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (ν : ConfigDist d m S) (n : ℕ) (s : Box d n → S) :
    ν.liftPeriodic.boxProb n s = ν.boxProb n s := by
  simp [boxProb, boxCyl, liftPeriodic_cyl]

/-- Dirac distribution concentrated on a single configuration `ξ`. -/
noncomputable def dirac {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (ξ : ConfigD d m S) : ConfigDist d m S where
  μ := Measure.dirac ξ
  isProb := inferInstance

end ConfigDist

/-- **Definition 6.2 (Weak convergence):** `ν_k → ν` weakly iff `ν_k(s) → ν(s)` for every box
size `n` and every `s ∈ S^{Λ(n)}`. -/
def WeaklyConverges {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (νs : ℕ → ConfigDist d m S) (ν : ConfigDist d m S) : Prop :=
  ∀ (n : ℕ) (s : Box d n → S),
    Tendsto (fun k => (νs k).boxProb n s) atTop (nhds (ν.boxProb n s))

/-- **Definition 6.8 (Variation distance on `Λ(n)`):**
`d_n(μ, ν) = ∑_{s ∈ S^{Λ(n)}} |μ(s) - ν(s)|`. -/
noncomputable def varDist {d m : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (n : ℕ) (μ ν : ConfigDist d m S) : ℝ :=
  ∑ s : Box d n → S, |μ.boxProb n s - ν.boxProb n s|

theorem varDist_nonneg {d m : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (n : ℕ) (μ ν : ConfigDist d m S) : 0 ≤ varDist n μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem varDist_le_two {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (n : ℕ) (μ ν : ConfigDist d m S) : varDist n μ ν ≤ 2 := by
  unfold varDist
  calc ∑ s : Box d n → S, |μ.boxProb n s - ν.boxProb n s|
      ≤ ∑ s : Box d n → S, (μ.boxProb n s + ν.boxProb n s) := by
        refine Finset.sum_le_sum fun s _ => ?_
        calc |μ.boxProb n s - ν.boxProb n s|
            ≤ |μ.boxProb n s| + |ν.boxProb n s| := abs_sub _ _
          _ = μ.boxProb n s + ν.boxProb n s := by
              rw [abs_of_nonneg (μ.boxProb_nonneg n s), abs_of_nonneg (ν.boxProb_nonneg n s)]
    _ = (∑ s : Box d n → S, μ.boxProb n s) + (∑ s : Box d n → S, ν.boxProb n s) :=
        Finset.sum_add_distrib
    _ = 2 := by rw [μ.sum_boxProb_eq_one n, ν.sum_boxProb_eq_one n]; norm_num

/-! ### Local Transition Matrices and the Markov Operator (Definition 6.3) -/

/-- A `d`-dimensional nearest-neighbor probabilistic transition matrix with interaction
neighborhood `nbhd ⊆ {-1, 0, 1}^d` (covering 1D `TransitionMatrix` of Section 2 and 2D
nearest-neighbor / Toom-neighborhood PCAs of Section 6.1). -/
structure LocalTransitionMatrix (d : ℕ) (S : Type*) [Fintype S] where
  nbhd : Finset (Fin d → ℤ)
  nbhd_radius : ∀ v ∈ nbhd, ∀ i : Fin d, |v i| ≤ 1
  prob : S → (nbhd → S) → ℝ
  nonneg : ∀ s r, 0 ≤ prob s r
  sum_one : ∀ r, ∑ s : S, prob s r = 1

namespace LocalTransitionMatrix

/-- A local transition matrix is *noisy* if all transition probabilities are strictly positive
(Definition 2.14 / Section 6.1). -/
def IsNoisy {d : ℕ} {S : Type*} [Fintype S] (P : LocalTransitionMatrix d S) : Prop :=
  ∀ s r, 0 < P.prob s r

/-- Canonical embedding of a 1D `TransitionMatrix S` from Section 2 into
`LocalTransitionMatrix 1 S` with neighborhood `{-1, 0, 1}`. -/
def ofTransitionMatrix {S : Type*} [Fintype S] (P : TransitionMatrix S) :
    LocalTransitionMatrix 1 S where
  nbhd := {![(-1 : ℤ)], ![(0 : ℤ)], ![(1 : ℤ)]}
  nbhd_radius v hv i := by
    fin_cases i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num
  prob s r := P.prob s (r ⟨![(-1 : ℤ)], by simp⟩, r ⟨![(0 : ℤ)], by simp⟩, r ⟨![(1 : ℤ)], by simp⟩)
  nonneg s r := P.nonneg s _
  sum_one r := P.sum_one _

/-- Neighborhood view of configuration `ξ` around site `x : SiteD d m`. -/
def nbhdAt {d m : ℕ} {S : Type*} [Fintype S] (P : LocalTransitionMatrix d S)
    (ξ : ConfigD d m S) (x : SiteD d m) : P.nbhd → S :=
  fun v => ξ (x + projSite d m v.1)

/-- Single-site transition probability measure at site `x` given configuration `ξ`. -/
noncomputable def siteMeasure {d m : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) (x : SiteD d m) : Measure S :=
  ∑ s : S, ENNReal.ofReal (P.prob s (P.nbhdAt ξ x)) • Measure.dirac s

instance siteMeasure_isProb {d m : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) (x : SiteD d m) :
    IsProbabilityMeasure (P.siteMeasure ξ x) := by
  constructor
  simp only [siteMeasure, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => P.nonneg s _), P.sum_one, ENNReal.ofReal_one]

open Classical in
theorem siteMeasure_apply {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) (x : SiteD d m) (A : Set S) :
    P.siteMeasure ξ x A = ∑ s ∈ Finset.univ.filter (· ∈ A), ENNReal.ofReal (P.prob s (P.nbhdAt ξ x)) := by
  simp only [siteMeasure, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := A))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ A <;> simp [hs]

theorem siteMeasure_singleton {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) (x : SiteD d m) (s : S) :
    P.siteMeasure ξ x {s} = ENNReal.ofReal (P.prob s (P.nbhdAt ξ x)) := by
  rw [siteMeasure_apply, Finset.sum_filter]
  simp

/-- One-step transition kernel `κ_m(ξ) = ⨂_{x ∈ Λ_m} P(·, nbhd(ξ, x))` on `ConfigD d m S`. -/
noncomputable def oneStepKernel {d m : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) : Measure (ConfigD d m S) :=
  Measure.infinitePi (P.siteMeasure ξ)

instance oneStepKernel_isProb {d m : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) :
    IsProbabilityMeasure (P.oneStepKernel ξ) := by
  unfold oneStepKernel
  infer_instance

/-- Measurability of `ξ ↦ κ_m(ξ)` into `Measure (ConfigD d m S)` via π-λ induction on finite
cylinder sets. -/
theorem measurable_oneStepKernel {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) :
    Measurable (P.oneStepKernel (m := m)) := by
  apply Measure.measurable_of_measurable_coe
  -- Define the π-system of finite cylinder sets on `ConfigD d m S`.
  let C : Set (Set (ConfigD d m S)) :=
    { B | ∃ (I : Finset (SiteD d m)) (t : SiteD d m → Set S), B = (I : Set (SiteD d m)).pi t }
  have hpi_eq : (inferInstance : MeasurableSpace (ConfigD d m S)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_mono
      rintro B ⟨x, A, _, rfl⟩
      refine ⟨{x}, fun _ => A, ?_⟩
      ext ξ
      simp [Set.pi]
    · apply MeasurableSpace.generateFrom_le
      rintro B ⟨I, t, rfl⟩
      exact MeasurableSet.pi I.countable_toSet fun x _ => MeasurableSet.of_discrete
  have hpi_sys : IsPiSystem C := by
    rintro B₁ ⟨I₁, t₁, rfl⟩ B₂ ⟨I₂, t₂, rfl⟩ _
    classical
    refine ⟨I₁ ∪ I₂, fun x => (if x ∈ I₁ then t₁ x else Set.univ) ∩ (if x ∈ I₂ then t₂ x else Set.univ), ?_⟩
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h₁, h₂⟩ x (hx₁ | hx₂)
      · exact ⟨by simp [hx₁, h₁ x hx₁], by by_cases hx : x ∈ I₂ <;> simp [hx, h₂]⟩
      · exact ⟨by by_cases hx : x ∈ I₁ <;> simp [hx, h₁], by simp [hx₂, h₂ x hx₂]⟩
    · intro h
      exact ⟨fun x hx₁ => by have := (h x (Or.inl hx₁)).1; simp [hx₁] at this; exact this,
             fun x hx₂ => by have := (h x (Or.inr hx₂)).2; simp [hx₂] at this; exact this⟩
  intro A hA
  refine MeasurableSpace.induction_on_inter hpi_eq hpi_sys ?_ ?_ ?_ ?_ A hA
  · simp only [measure_empty]; exact measurable_const
  · rintro B ⟨I, t, rfl⟩
    classical
    have heval : (fun ξ : ConfigD d m S => P.oneStepKernel ξ ((I : Set (SiteD d m)).pi t)) =
        fun ξ => ∏ x ∈ I, P.siteMeasure ξ x (t x) := by
      funext ξ
      exact Measure.infinitePi_pi (P.siteMeasure ξ) fun x _ => MeasurableSet.of_discrete
    rw [heval]
    refine Finset.measurable_prod I fun x _ => ?_
    have hsite : (fun ξ : ConfigD d m S => P.siteMeasure ξ x (t x)) =
        fun ξ => ∑ s ∈ Finset.univ.filter (· ∈ t x), ENNReal.ofReal (P.prob s (P.nbhdAt ξ x)) := by
      funext ξ; exact P.siteMeasure_apply ξ x (t x)
    rw [hsite]
    refine Finset.measurable_sum _ fun s _ => ?_
    have hnbhd : Measurable (fun ξ : ConfigD d m S => P.nbhdAt ξ x) :=
      measurable_pi_iff.mpr fun v => measurable_pi_apply (x + projSite d m v.1)
    exact (measurable_of_finite (fun r => ENNReal.ofReal (P.prob s r))).comp hnbhd
  · intro B hBm ih
    have hcompl : (fun ξ : ConfigD d m S => P.oneStepKernel ξ Bᶜ) =
        fun ξ => 1 - P.oneStepKernel ξ B := by
      funext ξ
      rw [measure_compl hBm (measure_ne_top _ _), measure_univ]
    rw [hcompl]
    exact measurable_const.sub ih
  · intro f hdisj hfm ih
    have hu : (fun ξ : ConfigD d m S => P.oneStepKernel ξ (⋃ i, f i)) =
        fun ξ => ∑' i, P.oneStepKernel ξ (f i) := by
      funext ξ
      exact measure_iUnion hdisj hfm
    rw [hu]
    exact Measurable.tsum ih

/-- **Definition 6.3 (Markov operator `P_m`):** pushes a probability distribution `μ` forward
by one step of the probabilistic cellular automaton `P` on `Λ_m = (ℤ_m)^d`. -/
noncomputable def markovOp {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (μ : ConfigDist d m S) : ConfigDist d m S where
  μ := μ.μ.bind P.oneStepKernel
  isProb := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ P.measurable_oneStepKernel.aemeasurable]
    simp

/-- Enlarged dependency set `I + nbhd = {x + v | x ∈ I, v ∈ nbhd}` for one backward step. -/
def enlargeSet {d : ℕ} {S : Type*} [Fintype S] (P : LocalTransitionMatrix d S)
    (I : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  I.biUnion fun x => P.nbhd.image fun v => x + v

theorem mem_enlargeSet {d : ℕ} {S : Type*} [Fintype S] (P : LocalTransitionMatrix d S)
    {I : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ I) {v : Fin d → ℤ} (hv : v ∈ P.nbhd) :
    x + v ∈ P.enlargeSet I :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

theorem enlargeSet_Box_subset {d : ℕ} {S : Type*} [Fintype S] (P : LocalTransitionMatrix d S)
    (k : ℕ) : P.enlargeSet (Box d k) ⊆ Box d (k + 1) := by
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzx⟩
  rcases Finset.mem_image.mp hzx with ⟨v, hv, rfl⟩
  rw [mem_Box] at hx ⊢
  intro i
  have hxi := hx i
  have hvi : |v i| ≤ 1 := P.nbhd_radius v hv i
  rw [abs_le] at hvi
  push_cast
  constructor <;> dsimp [Pi.add_apply] <;> omega

/-- **Equation (6.2) (Cylinder formula for the Markov operator):**
Whenever `projSite d m` is injective on `I`, the one-step probability `(P_m μ)(cyl I s)` equals
the finite sum over assignments `r` on the enlarged set `I' = I + nbhd` of
`(∏_{x ∈ I} P(s_x, r(x + ·))) * μ(cyl I' r)`. -/
theorem markovOp_cyl_eq {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (μ : ConfigDist d m S)
    (I : Finset (Fin d → ℤ)) (hinj : Set.InjOn (projSite d m) (I : Set (Fin d → ℤ)))
    (s : I → S) :
    ((P.markovOp μ).μ (cyl d m I s)).toReal =
      ∑ r : P.enlargeSet I → S,
        (∏ x : I, P.prob (s x) (fun v => r ⟨x.1 + v.1, P.mem_enlargeSet x.2 v.2⟩)) *
          (μ.μ (cyl d m (P.enlargeSet I) r)).toReal := by
  classical
  -- Step 1: Express `cyl d m I s` as a `Finset.pi` on `I.image (projSite d m)`.
  let J : Finset (SiteD d m) := I.image (projSite d m)
  let t : SiteD d m → Set S := fun y =>
    if h : ∃ x : I, projSite d m x.1 = y then {s (Classical.choose h)} else Set.univ
  have hcyl_eq : cyl d m I s = (J : Set (SiteD d m)).pi t := by
    ext ξ
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, J, Finset.mem_image]
    constructor
    · intro hξ y ⟨x, hxI, hxy⟩
      have hex : ∃ x' : I, projSite d m x'.1 = y := ⟨⟨x, hxI⟩, hxy⟩
      dsimp [t]
      simp only [hex, dite_true, Set.mem_singleton_iff]
      have hch := Classical.choose_spec hex
      have heq : (Classical.choose hex).1 = x :=
        hinj (Classical.choose hex).2 hxI (hch.trans hxy.symm)
      have hsub : Classical.choose hex = ⟨x, hxI⟩ := Subtype.ext heq
      rw [hsub, ← hxy]
      exact hξ ⟨x, hxI⟩
    · intro hξ x
      have hy := hξ (projSite d m x.1) ⟨x.1, x.2, rfl⟩
      have hex : ∃ x' : I, projSite d m x'.1 = projSite d m x.1 := ⟨x, rfl⟩
      dsimp [t] at hy
      simp only [hex, dite_true, Set.mem_singleton_iff] at hy
      have heq : (Classical.choose hex).1 = x.1 :=
        hinj (Classical.choose hex).2 x.2 (Classical.choose_spec hex)
      have hsub : Classical.choose hex = x := Subtype.ext heq
      rwa [hsub] at hy
  -- Step 2: Evaluate `oneStepKernel ξ (cyl d m I s)` as a product over `I`.
  have hkern : ∀ ξ : ConfigD d m S,
      P.oneStepKernel ξ (cyl d m I s) =
        ∏ x : I, ENNReal.ofReal (P.prob (s x) (P.nbhdAt ξ (projSite d m x.1))) := by
    intro ξ
    rw [hcyl_eq, oneStepKernel, Measure.infinitePi_pi (P.siteMeasure ξ) (fun _ _ => MeasurableSet.of_discrete)]
    rw [Finset.prod_image (fun a ha b hb hab => hinj ha hb hab)]
    rw [← Finset.prod_attach I]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hex : ∃ x' : I, projSite d m x'.1 = projSite d m x.1 := ⟨x, rfl⟩
    dsimp [t]
    simp only [hex, dite_true]
    have heq : (Classical.choose hex).1 = x.1 :=
      hinj (Classical.choose hex).2 x.2 (Classical.choose_spec hex)
    have hsub : Classical.choose hex = x := Subtype.ext heq
    rw [hsub, P.siteMeasure_singleton]
  -- Step 3: Integrate over the partition `{cyl d m (enlargeSet I) r}` of `ConfigD d m S`.
  let I' := P.enlargeSet I
  let w : (I' → S) → ENNReal := fun r =>
    ∏ x : I, ENNReal.ofReal (P.prob (s x) (fun v => r ⟨x.1 + v.1, P.mem_enlargeSet x.2 v.2⟩))
  have hdisj : Pairwise fun r₁ r₂ : I' → S => Disjoint (cyl d m I' r₁) (cyl d m I' r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro ξ h₁ h₂
    apply hne; funext z; exact (h₁ z).symm.trans (h₂ z)
  have huniv : (⋃ r : I' → S, cyl d m I' r) = Set.univ := by
    ext ξ; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun z => ξ (projSite d m z.1), fun _ => rfl⟩
  have hmeas_cyl : ∀ r : I' → S, MeasurableSet (cyl d m I' r) :=
    fun r => measurableSet_cyl d m I' r
  have hbind : (P.markovOp μ).μ (cyl d m I s) = ∑ r : I' → S, w r * μ.μ (cyl d m I' r) := by
    dsimp [markovOp]
    rw [Measure.bind_apply (measurableSet_cyl d m I s) P.measurable_oneStepKernel.aemeasurable]
    have hsplit : ∫⁻ ξ, P.oneStepKernel ξ (cyl d m I s) ∂μ.μ =
        ∑ r : I' → S, ∫⁻ ξ in cyl d m I' r, P.oneStepKernel ξ (cyl d m I s) ∂μ.μ := by
      rw [← setLIntegral_univ, ← huniv, lintegral_iUnion hmeas_cyl hdisj, tsum_fintype]
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ ξ ∈ cyl d m I' r, P.oneStepKernel ξ (cyl d m I s) = w r := by
      intro ξ hξ
      rw [hkern ξ]
      refine Finset.prod_congr rfl fun x _ => ?_
      congr 2
      funext v
      have hproj : projSite d m x.1 + projSite d m v.1 = projSite d m (x.1 + v.1) := by
        funext i; simp [projSite]
      dsimp [nbhdAt]
      rw [hproj]
      exact hξ ⟨x.1 + v.1, P.mem_enlargeSet x.2 v.2⟩
    rw [setLIntegral_congr_fun (hmeas_cyl r) hconst, setLIntegral_const]
  rw [hbind]
  have hw_eq : ∀ r : I' → S,
      w r = ENNReal.ofReal (∏ x : I, P.prob (s x) (fun v => r ⟨x.1 + v.1, P.mem_enlargeSet x.2 v.2⟩)) := by
    intro r
    dsimp [w]
    rw [ENNReal.ofReal_prod_of_nonneg (fun x _ => P.nonneg _ _)]
  have hne_top : ∀ r ∈ (Finset.univ : Finset (I' → S)), w r * μ.μ (cyl d m I' r) ≠ ⊤ := by
    intro r _
    rw [hw_eq r]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hne_top]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hw_eq r, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ => P.nonneg _ _)]

/-- Marginalization: if two distributions agree on all cylinders of `I'`, they agree on any
subset `I ⊆ I'`. -/
theorem cyl_eq_of_subset {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : ConfigDist d m S} {μ₀ : ConfigDist d 0 S}
    {I I' : Finset (Fin d → ℤ)} (hsub : I ⊆ I')
    (heq : ∀ r : I' → S, (μ.μ (cyl d m I' r)).toReal = (μ₀.μ (cyl d 0 I' r)).toReal)
    (s : I → S) :
    (μ.μ (cyl d m I s)).toReal = (μ₀.μ (cyl d 0 I s)).toReal := by
  classical
  let extSet : Finset (I' → S) := Finset.univ.filter fun r => ∀ x : I, r ⟨x.1, hsub x.2⟩ = s x
  have hpart : ∀ (m' : ℕ) (ν : ConfigDist d m' S),
      (ν.μ (cyl d m' I s)).toReal = ∑ r ∈ extSet, (ν.μ (cyl d m' I' r)).toReal := by
    intro m' ν
    have hU : cyl d m' I s = ⋃ r ∈ extSet, cyl d m' I' r := by
      ext ξ
      simp only [cyl, Set.mem_ofPred_eq, Set.mem_iUnion, extSet, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hξ
        exact ⟨fun z => ξ (projSite d m' z.1), fun x => hξ x, fun _ => rfl⟩
      · rintro ⟨r, hres, hξ⟩ x
        rw [← hres x]
        exact hξ ⟨x.1, hsub x.2⟩
    have hdisj : Set.PairwiseDisjoint (extSet : Set (I' → S)) (fun r => cyl d m' I' r) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ξ h₁ h₂
      apply hne; funext z; exact (h₁ z).symm.trans (h₂ z)
    rw [hU, measure_biUnion_finset hdisj (fun r _ => measurableSet_cyl d m' I' r),
        ENNReal.toReal_sum (fun r _ => measure_ne_top _ _)]
  rw [hpart m μ, hpart 0 μ₀]
  exact Finset.sum_congr rfl fun r _ => heq r

/-- **Key periodic-coupling identity for Lemma 6.11:**
For `m > 0`, `t ≥ 1`, and `k` satisfying `2 * (k + t - 1) + 1 ≤ m`, the `t`-step box marginals
of `P_m^t ν` on `Box d k` coincide identically with those of `P_∞^t (ν.liftPeriodic)`.
Notice that for `t = r + 1`, this only requires `2 * (k + r) + 1 ≤ m` (which follows from
`r < (m - 1)/2 - k`)! -/
theorem markovOp_iter_liftPeriodic_boxProb {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (hm : 0 < m) (ν : ConfigDist d m S) :
    ∀ (t : ℕ) (k : ℕ), 0 < t → 2 * (k + t - 1) + 1 ≤ m →
      ∀ s : Box d k → S,
        ((P.markovOp^[t] ν).boxProb k s) = ((P.markovOp^[t] ν.liftPeriodic).boxProb k s) := by
  intro t
  induction t with
  | zero => intro _ h0; omega
  | succ t ih =>
    intro k _ hbound s
    cases t with
    | zero =>
      -- Base case `t = 1`: `2 * k + 1 ≤ m`, time-0 lifts agree on EVERY finite set `I'`.
      have h2k : 2 * k + 1 ≤ m := by omega
      have hinj_m : Set.InjOn (projSite d m) (Box d k : Set (Fin d → ℤ)) :=
        projSite_injOn_Box hm h2k
      have hinj_0 : Set.InjOn (projSite d 0) (Box d k : Set (Fin d → ℤ)) := by
        intro x _ y _ hxy; funext i; exact congrFun hxy i
      simp only [zero_add, Function.iterate_one, ConfigDist.boxProb, boxCyl]
      rw [P.markovOp_cyl_eq ν (Box d k) hinj_m s,
          P.markovOp_cyl_eq ν.liftPeriodic (Box d k) hinj_0 s]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ν.liftPeriodic_cyl]
    | succ t' =>
      -- Step `t' + 1 → t' + 2`: apply `ih` at level `k + 1` and time `t' + 1`.
      have h2k : 2 * k + 1 ≤ m := by omega
      have hinj_m : Set.InjOn (projSite d m) (Box d k : Set (Fin d → ℤ)) :=
        projSite_injOn_Box hm h2k
      have hinj_0 : Set.InjOn (projSite d 0) (Box d k : Set (Fin d → ℤ)) := by
        intro x _ y _ hxy; funext i; exact congrFun hxy i
      have hih : ∀ r : Box d (k + 1) → S,
          ((P.markovOp^[t' + 1] ν).μ (cyl d m (Box d (k + 1)) r)).toReal =
          ((P.markovOp^[t' + 1] ν.liftPeriodic).μ (cyl d 0 (Box d (k + 1)) r)).toReal :=
        ih (k + 1) (by omega) (by omega)
      simp only [ConfigDist.boxProb, boxCyl]
      rw [Function.iterate_succ_apply' P.markovOp (t' + 1) ν,
          Function.iterate_succ_apply' P.markovOp (t' + 1) ν.liftPeriodic]
      rw [P.markovOp_cyl_eq (P.markovOp^[t' + 1] ν) (Box d k) hinj_m s,
          P.markovOp_cyl_eq (P.markovOp^[t' + 1] ν.liftPeriodic) (Box d k) hinj_0 s]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub := P.enlargeSet_Box_subset k
      rw [cyl_eq_of_subset hsub hih r]

/-! ### Invariance, Ergodicity, Maximal Variation Distance, and Relaxation Time -/

/-- **Definition 6.3 (Invariance):** `ν` is invariant for `P_m` if `P_m ν = ν`. -/
def IsInvariant {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ν : ConfigDist d m S) : Prop :=
  P.markovOp ν = ν

/-- **Definition 6.4 (Ergodicity):** `P_m` has a unique invariant measure `ν`, and for every
initial distribution `μ₀`, `P_m^t μ₀` converges weakly to `ν`. -/
def IsErgodic {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m : ℕ) : Prop :=
  ∃ ν : ConfigDist d m S,
    P.IsInvariant ν ∧
    (∀ ν' : ConfigDist d m S, P.IsInvariant ν' → ν' = ν) ∧
    (∀ μ₀ : ConfigDist d m S, WeaklyConverges (fun t => P.markovOp^[t] μ₀) ν)

/-- **Definition 6.9 (Maximal variation distance `D_m^n(t)`):**
`D_m^n(t) = sup_{μ, ν} d_n(P_m^t μ, P_m^t ν)`. -/
noncomputable def maxVarDist {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m n t : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ μ ν : ConfigDist d m S,
    r = varDist n (P.markovOp^[t] μ) (P.markovOp^[t] ν) }

theorem maxVarDist_bddAbove {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m n t : ℕ) :
    BddAbove { r : ℝ | ∃ μ ν : ConfigDist d m S,
      r = varDist n (P.markovOp^[t] μ) (P.markovOp^[t] ν) } :=
  ⟨2, by rintro r ⟨μ, ν, rfl⟩; exact varDist_le_two n _ _⟩

theorem maxVarDist_nonempty {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m n t : ℕ) :
    { r : ℝ | ∃ μ ν : ConfigDist d m S,
      r = varDist n (P.markovOp^[t] μ) (P.markovOp^[t] ν) }.Nonempty := by
  let s₀ : S := Classical.arbitrary S
  let μ₀ : ConfigDist d m S := ConfigDist.dirac (fun _ => s₀)
  exact ⟨varDist n (P.markovOp^[t] μ₀) (P.markovOp^[t] μ₀), μ₀, μ₀, rfl⟩

theorem varDist_le_maxVarDist {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {m n t : ℕ} (μ ν : ConfigDist d m S) :
    varDist n (P.markovOp^[t] μ) (P.markovOp^[t] ν) ≤ P.maxVarDist m n t :=
  le_csSup (P.maxVarDist_bddAbove m n t) ⟨μ, ν, rfl⟩

theorem maxVarDist_nonneg {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m n t : ℕ) :
    0 ≤ P.maxVarDist m n t := by
  let s₀ : S := Classical.arbitrary S
  let μ₀ : ConfigDist d m S := ConfigDist.dirac (fun _ => s₀)
  exact (varDist_nonneg n _ _).trans (P.varDist_le_maxVarDist μ₀ μ₀)

/-- `D_m^n(t)` is monotonically decreasing in `t` (Section 6.1, p. 55). -/
theorem maxVarDist_antitone {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m n : ℕ) :
    Antitone (P.maxVarDist m n) := by
  intro t₁ t₂ hle
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine csSup_le (P.maxVarDist_nonempty m n (t₁ + u)) ?_
  rintro r ⟨μ, ν, rfl⟩
  have h1 : P.markovOp^[t₁ + u] μ = P.markovOp^[t₁] (P.markovOp^[u] μ) :=
    Function.iterate_add_apply P.markovOp t₁ u μ
  have h2 : P.markovOp^[t₁ + u] ν = P.markovOp^[t₁] (P.markovOp^[u] ν) :=
    Function.iterate_add_apply P.markovOp t₁ u ν
  rw [h1, h2]
  exact P.varDist_le_maxVarDist (P.markovOp^[u] μ) (P.markovOp^[u] ν)

/-- Comparison `D_m^n(t) ≤ D_∞^n(t)` whenever the time-1 dependency box fits inside `m`. -/
theorem maxVarDist_le_inf {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {m n t : ℕ} (hm : 0 < m)
    (hbound : t = 0 ∨ 2 * (n + t - 1) + 1 ≤ m) :
    P.maxVarDist m n t ≤ P.maxVarDist 0 n t := by
  refine csSup_le (P.maxVarDist_nonempty m n t) ?_
  rintro r ⟨μ, ν, rfl⟩
  have hdist : varDist n (P.markovOp^[t] μ) (P.markovOp^[t] ν) =
      varDist n (P.markovOp^[t] μ.liftPeriodic) (P.markovOp^[t] ν.liftPeriodic) := by
    unfold varDist
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases hbound with rfl | hb
    · simp [ConfigDist.liftPeriodic_boxProb]
    · by_cases ht : t = 0
      · subst ht; simp [ConfigDist.liftPeriodic_boxProb]
      · rw [P.markovOp_iter_liftPeriodic_boxProb hm μ t n (Nat.pos_of_ne_zero ht) hb s,
            P.markovOp_iter_liftPeriodic_boxProb hm ν t n (Nat.pos_of_ne_zero ht) hb s]
  rw [hdist]
  exact P.varDist_le_maxVarDist μ.liftPeriodic ν.liftPeriodic

/-- **Definition 6.10 (Relaxation time):** `r_m(n, δ) := sup {t : D_m^n(t) > δ}`. -/
noncomputable def relaxTime {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m n : ℕ) (δ : ℝ) : ℕ :=
  sSup { t : ℕ | δ < P.maxVarDist m n t }

theorem relaxTime_bddAbove_of_tendsto_zero {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (htend : Tendsto (P.maxVarDist m n) atTop (nhds 0)) :
    BddAbove { t : ℕ | δ < P.maxVarDist m n t } := by
  have hev := (Metric.tendsto_atTop.mp htend) δ hδ
  rcases hev with ⟨T, hT⟩
  refine ⟨T, fun t ht => ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt := hT t (le_of_lt hgt)
  rw [Real.dist_eq, sub_zero] at hlt
  have hle : P.maxVarDist m n t ≤ |P.maxVarDist m n t| := le_abs_self _
  linarith [Set.mem_ofPred.mp ht]

theorem relaxTime_antitone_delta {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {m n : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hbdd : BddAbove { t : ℕ | δ₁ < P.maxVarDist m n t }) :
    P.relaxTime m n δ₂ ≤ P.relaxTime m n δ₁ := by
  by_cases hne : { t : ℕ | δ₂ < P.maxVarDist m n t }.Nonempty
  · refine csSup_le hne fun t ht => ?_
    exact le_csSup hbdd (lt_of_le_of_lt hδ ht)
  · unfold relaxTime
    rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- **Lemma 6.11 (p. 56):**
For all `m > 0`, `n < (m - 1)/2`, and `δ` with `r_∞(n, δ) < (m - 1)/2 - n` (and finite
infinite-space relaxation set `{t : D_∞^n(t) > δ}`), we have
`r_m(n, δ) ≤ r_∞(n, δ)`. -/
theorem lemma_6_11 {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {m n : ℕ} {δ : ℝ}
    (hm : 0 < m)
    (hbdd : BddAbove { t : ℕ | δ < P.maxVarDist 0 n t })
    (_hn : (n : ℝ) < ((m : ℝ) - 1) / 2)
    (hr : (P.relaxTime 0 n δ : ℝ) < ((m : ℝ) - 1) / 2 - (n : ℝ)) :
    P.relaxTime m n δ ≤ P.relaxTime 0 n δ := by
  let S_m := { t : ℕ | δ < P.maxVarDist m n t }
  let S_inf := { t : ℕ | δ < P.maxVarDist 0 n t }
  set r := P.relaxTime 0 n δ
  by_cases hne_m : S_m.Nonempty
  · -- First check whether `S_inf` is empty.
    by_cases hne_inf : S_inf.Nonempty
    · -- `r + 1 ∉ S_inf`, so `D_∞^n(r + 1) ≤ δ`.
      have hinf_le : P.maxVarDist 0 n (r + 1) ≤ δ := by
        by_contra hgt
        push Not at hgt
        have hmem : r + 1 ∈ S_inf := hgt
        have hle : r + 1 ≤ r := le_csSup hbdd hmem
        omega
      -- From `r < (m - 1)/2 - n`, we have `2 * (n + r) + 1 ≤ m`, so `D_m^n(r + 1) ≤ D_∞^n(r + 1)`.
      have h2nr : 2 * (n + (r + 1) - 1) + 1 ≤ m := by
        have hreal : (2 * (n + r) + 1 : ℝ) < (m : ℝ) := by linarith
        have hnat : 2 * (n + r) + 1 < m := by exact_mod_cast hreal
        omega
      have hm_le : P.maxVarDist m n (r + 1) ≤ δ :=
        (P.maxVarDist_le_inf hm (Or.inr h2nr)).trans hinf_le
      -- By monotonicity of `D_m^n`, every `t ∈ S_m` satisfies `t ≤ r`.
      refine csSup_le hne_m fun t ht => ?_
      by_contra hgt
      push Not at hgt
      have hmono : P.maxVarDist m n t ≤ P.maxVarDist m n (r + 1) :=
        P.maxVarDist_antitone m n hgt
      linarith [Set.mem_ofPred.mp ht]
    · -- `S_inf` is empty, so `D_∞^n(0) ≤ δ`; hence `D_m^n(0) ≤ D_∞^n(0) ≤ δ`, contradicting `hne_m`.
      have hinf0 : P.maxVarDist 0 n 0 ≤ δ := by
        by_contra hgt
        push Not at hgt
        exact hne_inf ⟨0, hgt⟩
      have hm0 : P.maxVarDist m n 0 ≤ δ :=
        (P.maxVarDist_le_inf hm (Or.inl rfl)).trans hinf0
      rcases hne_m with ⟨t, ht⟩
      have hmono : P.maxVarDist m n t ≤ P.maxVarDist m n 0 :=
        P.maxVarDist_antitone m n (Nat.zero_le t)
      linarith [Set.mem_ofPred.mp ht]
  · change sSup S_m ≤ r
    rw [Set.not_nonempty_iff_eq_empty.mp hne_m, csSup_empty]
    exact Nat.zero_le _

/-- Corollary of **Lemma 6.11**: if `D_∞^n(t) → 0` and `δ > 0`, then `r_m(n, δ) ≤ r_∞(n, δ)`
for all sufficiently large `m`. -/
theorem lemma_6_11_of_tendsto_zero {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {m n : ℕ} {δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ)
    (htend : Tendsto (P.maxVarDist 0 n) atTop (nhds 0))
    (hn : (n : ℝ) < ((m : ℝ) - 1) / 2)
    (hr : (P.relaxTime 0 n δ : ℝ) < ((m : ℝ) - 1) / 2 - (n : ℝ)) :
    P.relaxTime m n δ ≤ P.relaxTime 0 n δ :=
  P.lemma_6_11 hm (P.relaxTime_bddAbove_of_tendsto_zero hδ htend) hn hr

/-- Contrapositive of **Lemma 6.11**: if the finite-space relaxation time `r_m(n, δ)` exceeds
every threshold `r` for some `m` with `r < (m - 1)/2 - n`, then `D_∞^n(t)` cannot tend to `0`
(the infinite-space CA is non-ergodic). -/
theorem not_tendsto_zero_of_unbounded_relaxTime {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hunb : ∀ r : ℕ, ∃ m : ℕ, 0 < m ∧ (n : ℝ) < ((m : ℝ) - 1) / 2 ∧
      (r : ℝ) < ((m : ℝ) - 1) / 2 - (n : ℝ) ∧ r < P.relaxTime m n δ) :
    ¬ Tendsto (P.maxVarDist 0 n) atTop (nhds 0) := by
  intro htend
  rcases hunb (P.relaxTime 0 n δ) with ⟨m, hm, hn, hr, hlt⟩
  have hle := P.lemma_6_11_of_tendsto_zero hm hδ htend hn hr
  omega

/-! ### Finite-Space Ergodicity of Noisy PCAs (Section 6.1, p. 53) -/

section FiniteErgodicity

/-- On a finite torus `(ℤ_m)^d` (`m > 0`), the product measurable space on `ConfigD d m S`
is discrete (every subset is measurable). -/
theorem measurableSet_finiteConfig {d m : ℕ} {S : Type*} [NeZero m] [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : Set (ConfigD d m S)) :
    MeasurableSet A := by
  have hsing : ∀ ξ : ConfigD d m S, MeasurableSet ({ξ} : Set (ConfigD d m S)) := by
    intro ξ
    have h : ({ξ} : Set (ConfigD d m S)) = ⋂ x : SiteD d m, (fun ζ => ζ x) ⁻¹' {ξ x} := by
      ext ζ; simp [funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun x => (measurable_pi_apply x) MeasurableSet.of_discrete
  have hU : A = ⋃ ξ ∈ (Set.toFinite A).toFinset, ({ξ} : Set (ConfigD d m S)) := by
    ext ξ; simp
  rw [hU]
  exact Finset.measurableSet_biUnion _ fun ξ _ => hsing ξ

/-- Full transition probability `K(ξ, ζ) = ∏_{x ∈ Λ_m} P(ζ(x), nbhd(ξ, x))` on finite `Λ_m`. -/
def finiteTransProb {d m : ℕ} [NeZero m] {S : Type*} [Fintype S]
    (P : LocalTransitionMatrix d S) (ξ ζ : ConfigD d m S) : ℝ :=
  ∏ x : SiteD d m, P.prob (ζ x) (P.nbhdAt ξ x)

theorem finiteTransProb_nonneg {d m : ℕ} [NeZero m] {S : Type*} [Fintype S]
    (P : LocalTransitionMatrix d S) (ξ ζ : ConfigD d m S) :
    0 ≤ P.finiteTransProb ξ ζ :=
  Finset.prod_nonneg fun _ _ => P.nonneg _ _

theorem finiteTransProb_sum_one {d m : ℕ} [NeZero m] {S : Type*} [Fintype S]
    (P : LocalTransitionMatrix d S) (ξ : ConfigD d m S) :
    ∑ ζ : ConfigD d m S, P.finiteTransProb ξ ζ = 1 := by
  classical
  unfold finiteTransProb
  rw [← Fintype.prod_sum (fun x s => P.prob s (P.nbhdAt ξ x))]
  exact Finset.prod_eq_one fun x _ => P.sum_one _

theorem oneStepKernel_singleton_finite {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (ξ ζ : ConfigD d m S) :
    P.oneStepKernel ξ {ζ} = ENNReal.ofReal (P.finiteTransProb ξ ζ) := by
  have hpi : ({ζ} : Set (ConfigD d m S)) =
      ((Finset.univ : Finset (SiteD d m)) : Set (SiteD d m)).pi (fun x => {ζ x}) := by
    ext η; simp [Set.pi, funext_iff]
  rw [hpi, oneStepKernel,
      Measure.infinitePi_pi (P.siteMeasure ξ) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [P.siteMeasure_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun x _ => P.nonneg _ _)]
  rfl

/-- Mass vector `w μ ξ = μ({ξ})` on the finite configuration space `ConfigD d m S`. -/
noncomputable def massVec {d m : ℕ} [NeZero m] {S : Type*} [MeasurableSpace S]
    (μ : ConfigDist d m S) (ξ : ConfigD d m S) : ℝ :=
  (μ.μ {ξ}).toReal

theorem massVec_nonneg {d m : ℕ} [NeZero m] {S : Type*} [MeasurableSpace S]
    (μ : ConfigDist d m S) (ξ : ConfigD d m S) : 0 ≤ massVec μ ξ :=
  ENNReal.toReal_nonneg

theorem sum_massVec {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : ConfigDist d m S) : ∑ ξ : ConfigD d m S, massVec μ ξ = 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ConfigD d m S)) : Set (ConfigD d m S))
      (fun ξ => ({ξ} : Set _)) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  have huniv : (⋃ ξ ∈ (Finset.univ : Finset (ConfigD d m S)), ({ξ} : Set _)) = Set.univ := by
    ext ξ; simp
  have hmeas : ∀ ξ ∈ (Finset.univ : Finset (ConfigD d m S)), MeasurableSet ({ξ} : Set _) :=
    fun ξ _ => measurableSet_finiteConfig {ξ}
  have hsum : ∑ ξ : ConfigD d m S, μ.μ {ξ} = 1 := by
    rw [← measure_biUnion_finset hdisj hmeas, huniv, measure_univ]
  unfold massVec
  rw [← ENNReal.toReal_sum (fun ξ _ => measure_ne_top _ _), hsum, ENNReal.toReal_one]

open Classical in
theorem measure_apply_eq_sum_massVec {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : ConfigDist d m S) (A : Set (ConfigD d m S)) :
    (μ.μ A).toReal = ∑ ξ ∈ Finset.univ.filter (· ∈ A), massVec μ ξ := by
  have hU : A = ⋃ ξ ∈ Finset.univ.filter (· ∈ A), ({ξ} : Set _) := by
    ext ξ; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∈ A)) : Set (ConfigD d m S))
      (fun ξ => ({ξ} : Set _)) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  conv_lhs => rw [hU]
  rw [measure_biUnion_finset hdisj (fun ξ _ => measurableSet_finiteConfig {ξ}),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

theorem configDist_ext_massVec {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ ν : ConfigDist d m S} (h : ∀ ξ, massVec μ ξ = massVec ν ξ) : μ = ν := by
  classical
  ext A _
  have h1 := measure_apply_eq_sum_massVec μ A
  have h2 := measure_apply_eq_sum_massVec ν A
  have hsum : (μ.μ A).toReal = (ν.μ A).toReal := by
    rw [h1, h2]; exact Finset.sum_congr rfl fun ξ _ => h ξ
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hsum

theorem markovOp_massVec {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (μ : ConfigDist d m S) (ζ : ConfigD d m S) :
    massVec (P.markovOp μ) ζ = ∑ ξ : ConfigD d m S, massVec μ ξ * P.finiteTransProb ξ ζ := by
  dsimp [massVec, markovOp]
  rw [Measure.bind_apply (measurableSet_finiteConfig {ζ}) P.measurable_oneStepKernel.aemeasurable]
  have hdisj : Pairwise fun ξ₁ ξ₂ : ConfigD d m S => Disjoint ({ξ₁} : Set _) ({ξ₂} : Set _) :=
    fun _ _ h => Set.disjoint_singleton.mpr h
  have huniv : (⋃ ξ : ConfigD d m S, ({ξ} : Set _)) = Set.univ := by ext ξ; simp
  have hmeas : ∀ ξ : ConfigD d m S, MeasurableSet ({ξ} : Set _) :=
    fun ξ => measurableSet_finiteConfig {ξ}
  have hsplit : ∫⁻ ξ, P.oneStepKernel ξ {ζ} ∂μ.μ =
      ∑ ξ : ConfigD d m S, ENNReal.ofReal (P.finiteTransProb ξ ζ) * μ.μ {ξ} := by
    rw [← setLIntegral_univ, ← huniv, lintegral_iUnion hmeas hdisj, tsum_fintype]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [lintegral_singleton, P.oneStepKernel_singleton_finite ξ ζ]
  rw [hsplit, ENNReal.toReal_sum (fun ξ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.finiteTransProb_nonneg ξ ζ), mul_comm]

/-- Construct a `ConfigDist` on finite `Λ_m` from a probability mass vector `p`. -/
noncomputable def configDistOfMassVec {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (p : ConfigD d m S → ℝ) (hp0 : ∀ ξ, 0 ≤ p ξ) (hsum : ∑ ξ, p ξ = 1) :
    ConfigDist d m S where
  μ := ∑ ξ : ConfigD d m S, ENNReal.ofReal (p ξ) • Measure.dirac ξ
  isProb := by
    constructor
    simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ => hp0 ξ), hsum, ENNReal.ofReal_one]

theorem massVec_configDistOfMassVec {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (p : ConfigD d m S → ℝ) (hp0 : ∀ ξ, 0 ≤ p ξ) (hsum : ∑ ξ, p ξ = 1) (ζ : ConfigD d m S) :
    massVec (configDistOfMassVec p hp0 hsum) ζ = p ζ := by
  dsimp [massVec, configDistOfMassVec]
  simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_finiteConfig {ζ})]
  have hterm : ∑ ξ : ConfigD d m S, ENNReal.ofReal (p ξ) * Set.indicator {ζ} 1 ξ =
      ENNReal.ofReal (p ζ) := by
    rw [Finset.sum_eq_single ζ]
    · simp
    · intro ξ _ hne; simp [Set.mem_singleton_iff, hne]
    · intro h; exact absurd (Finset.mem_univ ζ) h
  rw [hterm, ENNReal.toReal_ofReal (hp0 ζ)]

/-- Total `ℓ¹` distance on finite configuration space `ConfigD d m S`. -/
def l1Dist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x : X, |p x - q x|

theorem varDist_le_l1Dist {d m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (n : ℕ) (μ ν : ConfigDist d m S) :
    varDist n μ ν ≤ l1Dist (massVec μ) (massVec ν) := by
  classical
  unfold varDist l1Dist ConfigDist.boxProb
  calc ∑ s : Box d n → S, |(μ.μ (boxCyl d m n s)).toReal - (ν.μ (boxCyl d m n s)).toReal|
      = ∑ s : Box d n → S,
          |∑ ξ ∈ Finset.univ.filter (· ∈ boxCyl d m n s), (massVec μ ξ - massVec ν ξ)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [measure_apply_eq_sum_massVec μ _, measure_apply_eq_sum_massVec ν _,
            Finset.sum_sub_distrib]
    _ ≤ ∑ s : Box d n → S,
          ∑ ξ ∈ Finset.univ.filter (· ∈ boxCyl d m n s), |massVec μ ξ - massVec ν ξ| :=
        Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ξ : ConfigD d m S, |massVec μ ξ - massVec ν ξ| := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext ξ
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          exact ⟨fun x => ξ (projSite d m x.1), fun _ => rfl⟩
        · intro s₁ _ s₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro ξ h₁ h₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          apply hne; funext x; exact (h₁ x).symm.trans (h₂ x)

/-- Dobrushin `ℓ¹`-contraction for a strictly positive finite-space stochastic matrix `K`:
if `K(ξ, ζ) ≥ β > 0` for all `ξ, ζ`, then with `α = |X| * β ∈ (0, 1]`,
`‖T p - T q‖₁ ≤ (1 - α) ‖p - q‖₁`. -/
theorem dobrushin_contraction {X : Type*} [Fintype X] [Nonempty X]
    (K : X → X → ℝ) (hK_sum : ∀ ξ, ∑ ζ : X, K ξ ζ = 1)
    {β : ℝ} (_hβ_pos : 0 < β) (hK_ge : ∀ ξ ζ, β ≤ K ξ ζ)
    (p q : X → ℝ) (hp_sum : ∑ ξ, p ξ = 1) (hq_sum : ∑ ξ, q ξ = 1) :
    let α := (Fintype.card X : ℝ) * β
    l1Dist (fun ζ => ∑ ξ, p ξ * K ξ ζ) (fun ζ => ∑ ξ, q ξ * K ξ ζ) ≤
      (1 - α) * l1Dist p q := by
  intro α
  -- Bound the row-pair `ℓ¹` distance: `∑_ζ |K(ξ, ζ) - K(ξ', ζ)| ≤ 2 * (1 - α)`.
  have hrow : ∀ ξ ξ' : X, ∑ ζ : X, |K ξ ζ - K ξ' ζ| ≤ 2 * (1 - α) := by
    intro ξ ξ'
    calc ∑ ζ : X, |K ξ ζ - K ξ' ζ|
        = ∑ ζ : X, |(K ξ ζ - β) - (K ξ' ζ - β)| := by
          refine Finset.sum_congr rfl fun ζ _ => by ring_nf
      _ ≤ ∑ ζ : X, ((K ξ ζ - β) + (K ξ' ζ - β)) := by
          refine Finset.sum_le_sum fun ζ _ => ?_
          have h1 : 0 ≤ K ξ ζ - β := sub_nonneg.mpr (hK_ge ξ ζ)
          have h2 : 0 ≤ K ξ' ζ - β := sub_nonneg.mpr (hK_ge ξ' ζ)
          calc |(K ξ ζ - β) - (K ξ' ζ - β)|
              ≤ |K ξ ζ - β| + |K ξ' ζ - β| := abs_sub _ _
            _ = (K ξ ζ - β) + (K ξ' ζ - β) := by
                rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ = (∑ ζ : X, K ξ ζ - α) + (∑ ζ : X, K ξ' ζ - α) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, α]
      _ = 2 * (1 - α) := by rw [hK_sum ξ, hK_sum ξ']; ring
  -- Jordan decomposition of `d = p - q`: `pos(ξ) = max(d ξ, 0)`, `neg(ξ) = max(-d ξ, 0)`.
  let pos : X → ℝ := fun ξ => max (p ξ - q ξ) 0
  let neg : X → ℝ := fun ξ => max (q ξ - p ξ) 0
  have hpos_nonneg : ∀ ξ, 0 ≤ pos ξ := fun ξ => le_max_right _ _
  have hneg_nonneg : ∀ ξ, 0 ≤ neg ξ := fun ξ => le_max_right _ _
  have hdiff : ∀ ξ, p ξ - q ξ = pos ξ - neg ξ := fun ξ => by
    dsimp [pos, neg]; cases le_total (p ξ) (q ξ) with
    | inl h => rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have habs : ∀ ξ, |p ξ - q ξ| = pos ξ + neg ξ := fun ξ => by
    dsimp [pos, neg]; cases le_total (p ξ) (q ξ) with
    | inl h =>
      rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
          max_eq_left (sub_nonneg.mpr h)]; ring
    | inr h =>
      rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
          max_eq_right (sub_nonpos.mpr h)]; ring
  have hsum_sub : ∑ ξ, (p ξ - q ξ) = 0 := by rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have hsum_eq : ∑ ξ, pos ξ = ∑ ξ, neg ξ := by
    have h : ∑ ξ, (pos ξ - neg ξ) = 0 := by
      rw [← hsum_sub]; exact Finset.sum_congr rfl fun ξ _ => (hdiff ξ).symm
    rw [Finset.sum_sub_distrib] at h; linarith
  set c := ∑ ξ, pos ξ
  have hl1 : l1Dist p q = 2 * c := by
    unfold l1Dist
    calc ∑ ξ, |p ξ - q ξ| = ∑ ξ, (pos ξ + neg ξ) := Finset.sum_congr rfl fun ξ _ => habs ξ
      _ = ∑ ξ, pos ξ + ∑ ξ, neg ξ := Finset.sum_add_distrib
      _ = 2 * c := by linarith
  by_cases hc : c = 0
  · -- `p = q`
    have hpq : ∀ ξ, p ξ = q ξ := by
      intro ξ
      have hle : |p ξ - q ξ| ≤ l1Dist p q := by
        unfold l1Dist
        exact Finset.single_le_sum (fun x _ => abs_nonneg (p x - q x)) (Finset.mem_univ ξ)
      rw [hl1, hc, mul_zero] at hle
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    have hzero : l1Dist (fun ζ => ∑ ξ, p ξ * K ξ ζ) (fun ζ => ∑ ξ, q ξ * K ξ ζ) = 0 := by
      unfold l1Dist
      exact Finset.sum_eq_zero fun ζ _ => by
        dsimp only
        have h : (∑ ξ, p ξ * K ξ ζ) = ∑ ξ, q ξ * K ξ ζ :=
          Finset.sum_congr rfl fun ξ _ => by rw [hpq ξ]
        rw [h, sub_self, abs_zero]
    rw [hzero, hl1, hc, mul_zero, mul_zero]
  · have hc_pos : 0 < c := lt_of_le_of_ne (Finset.sum_nonneg fun ξ _ => hpos_nonneg ξ) (Ne.symm hc)
    have hmul_id : ∀ ζ, c * (∑ ξ, p ξ * K ξ ζ - ∑ ξ, q ξ * K ξ ζ) =
        ∑ ξ, ∑ ξ', pos ξ * neg ξ' * (K ξ ζ - K ξ' ζ) := by
      intro ζ
      have h1 : ∑ ξ, p ξ * K ξ ζ - ∑ ξ, q ξ * K ξ ζ = ∑ ξ, (pos ξ - neg ξ) * K ξ ζ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ξ _ => by rw [← sub_mul, hdiff ξ]
      rw [h1]
      calc c * ∑ ξ, (pos ξ - neg ξ) * K ξ ζ
          = (∑ ξ', neg ξ') * (∑ ξ, pos ξ * K ξ ζ) - (∑ ξ, pos ξ) * (∑ ξ', neg ξ' * K ξ' ζ) := by
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
            rw [← hsum_eq]
        _ = ∑ ξ, ∑ ξ', pos ξ * neg ξ' * K ξ ζ - ∑ ξ, ∑ ξ', pos ξ * neg ξ' * K ξ' ζ := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => by ring
            · refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => by ring
        _ = ∑ ξ, ∑ ξ', pos ξ * neg ξ' * (K ξ ζ - K ξ' ζ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ξ' _ => by ring
    have hbound : c * l1Dist (fun ζ => ∑ ξ, p ξ * K ξ ζ) (fun ζ => ∑ ξ, q ξ * K ξ ζ) ≤
        c * ((1 - α) * (2 * c)) := by
      unfold l1Dist
      rw [Finset.mul_sum]
      calc ∑ ζ, c * |∑ ξ, p ξ * K ξ ζ - ∑ ξ, q ξ * K ξ ζ|
          = ∑ ζ, |c * (∑ ξ, p ξ * K ξ ζ - ∑ ξ, q ξ * K ξ ζ)| := by
            refine Finset.sum_congr rfl fun ζ _ => by
              rw [abs_mul, abs_of_pos hc_pos]
        _ = ∑ ζ, |∑ ξ, ∑ ξ', pos ξ * neg ξ' * (K ξ ζ - K ξ' ζ)| :=
            Finset.sum_congr rfl fun ζ _ => by rw [hmul_id ζ]
        _ ≤ ∑ ζ, ∑ ξ, ∑ ξ', pos ξ * neg ξ' * |K ξ ζ - K ξ' ζ| := by
            refine Finset.sum_le_sum fun ζ _ => ?_
            calc |∑ ξ, ∑ ξ', pos ξ * neg ξ' * (K ξ ζ - K ξ' ζ)|
                ≤ ∑ ξ, |∑ ξ', pos ξ * neg ξ' * (K ξ ζ - K ξ' ζ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ ξ, ∑ ξ', |pos ξ * neg ξ' * (K ξ ζ - K ξ' ζ)| :=
                  Finset.sum_le_sum fun ξ _ => Finset.abs_sum_le_sum_abs _ _
              _ = ∑ ξ, ∑ ξ', pos ξ * neg ξ' * |K ξ ζ - K ξ' ζ| := by
                  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
                  rw [abs_mul, abs_of_nonneg (mul_nonneg (hpos_nonneg ξ) (hneg_nonneg ξ'))]
        _ = ∑ ξ, ∑ ξ', pos ξ * neg ξ' * ∑ ζ, |K ξ ζ - K ξ' ζ| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ξ' _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ ξ, ∑ ξ', pos ξ * neg ξ' * (2 * (1 - α)) := by
            refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ξ' _ =>
              mul_le_mul_of_nonneg_left (hrow ξ ξ') (mul_nonneg (hpos_nonneg ξ) (hneg_nonneg ξ'))
        _ = c * ((1 - α) * (2 * c)) := by
            have : ∑ ξ, ∑ ξ', pos ξ * neg ξ' * (2 * (1 - α)) =
                (∑ ξ, pos ξ) * (∑ ξ', neg ξ') * (2 * (1 - α)) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ξ _ => by
                rw [Finset.sum_mul]
            rw [this, ← hsum_eq]
            ring
    rw [hl1]
    exact le_of_mul_le_mul_left hbound hc_pos

/-- **Finite-Space Ergodicity of Noisy PCAs (Section 6.1, p. 53):**
Any noisy local transition matrix on a finite torus `Λ_m = (ℤ_m)^d` (`m > 0`) is ergodic,
and its maximal variation distance `D_m^n(t)` decays exponentially to `0`. -/
theorem noisy_finite_ergodic_and_decay {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (hm : 0 < m) (hnoisy : P.IsNoisy) :
    P.IsErgodic m ∧
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ n t, P.maxVarDist m n t ≤ 2 * (1 - α) ^ t := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  -- Strictly positive lower bound `pmin > 0` on all local transition probabilities.
  have hne_pair : (Finset.univ : Finset (S × (P.nbhd → S))).Nonempty := by
    let s₀ : S := Classical.arbitrary S
    exact ⟨(s₀, fun _ => s₀), Finset.mem_univ _⟩
  obtain ⟨⟨s_min, r_min⟩, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun sr : S × (P.nbhd → S) => P.prob sr.1 sr.2) hne_pair
  set pmin := P.prob s_min r_min
  have hpmin_pos : 0 < pmin := hnoisy s_min r_min
  set β := pmin ^ Fintype.card (SiteD d m)
  have hβ_pos : 0 < β := pow_pos hpmin_pos _
  have hK_ge : ∀ ξ ζ : ConfigD d m S, β ≤ P.finiteTransProb ξ ζ := by
    intro ξ ζ
    unfold finiteTransProb
    calc β = ∏ _x : SiteD d m, pmin := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ x : SiteD d m, P.prob (ζ x) (P.nbhdAt ξ x) := by
          gcongr with x
          exact hmin (ζ x, P.nbhdAt ξ x) (Finset.mem_univ _)
  set α := (Fintype.card (ConfigD d m S) : ℝ) * β
  have hα_pos : 0 < α := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hβ_pos
  have hα_le_one : α ≤ 1 := by
    let ξ₀ : ConfigD d m S := fun _ => Classical.arbitrary S
    calc α = ∑ _ζ : ConfigD d m S, β := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ ζ : ConfigD d m S, P.finiteTransProb ξ₀ ζ :=
          Finset.sum_le_sum fun ζ _ => hK_ge ξ₀ ζ
      _ = 1 := P.finiteTransProb_sum_one ξ₀
  set c := 1 - α
  have hc_nonneg : 0 ≤ c := sub_nonneg.mpr hα_le_one
  have hc_lt_one : c < 1 := sub_lt_self 1 hα_pos
  -- Step 1: One-step contraction in `l1Dist` of `massVec`.
  have hstep : ∀ μ ν : ConfigDist d m S,
      l1Dist (massVec (P.markovOp μ)) (massVec (P.markovOp ν)) ≤ c * l1Dist (massVec μ) (massVec ν) := by
    intro μ ν
    have heq1 : massVec (P.markovOp μ) = fun ζ => ∑ ξ, massVec μ ξ * P.finiteTransProb ξ ζ :=
      funext (P.markovOp_massVec μ)
    have heq2 : massVec (P.markovOp ν) = fun ζ => ∑ ξ, massVec ν ξ * P.finiteTransProb ξ ζ :=
      funext (P.markovOp_massVec ν)
    rw [heq1, heq2]
    exact dobrushin_contraction P.finiteTransProb P.finiteTransProb_sum_one hβ_pos hK_ge
      (massVec μ) (massVec ν) (sum_massVec μ) (sum_massVec ν)
  -- Step 2: `t`-step contraction `l1Dist (P^t μ) (P^t ν) ≤ c^t * l1Dist μ ν ≤ 2 * c^t`.
  have hiter : ∀ t (μ ν : ConfigDist d m S),
      l1Dist (massVec (P.markovOp^[t] μ)) (massVec (P.markovOp^[t] ν)) ≤
        c ^ t * l1Dist (massVec μ) (massVec ν) := by
    intro t
    induction t with
    | zero => intro μ ν; simp
    | succ t ih =>
      intro μ ν
      simp only [Function.iterate_succ_apply']
      calc l1Dist (massVec (P.markovOp (P.markovOp^[t] μ)))
                  (massVec (P.markovOp (P.markovOp^[t] ν)))
          ≤ c * l1Dist (massVec (P.markovOp^[t] μ)) (massVec (P.markovOp^[t] ν)) := hstep _ _
        _ ≤ c * (c ^ t * l1Dist (massVec μ) (massVec ν)) :=
            mul_le_mul_of_nonneg_left (ih μ ν) hc_nonneg
        _ = c ^ (t + 1) * l1Dist (massVec μ) (massVec ν) := by rw [pow_succ']; ring
  have hl1_le_two : ∀ μ ν : ConfigDist d m S, l1Dist (massVec μ) (massVec ν) ≤ 2 := by
    intro μ ν
    unfold l1Dist
    calc ∑ ξ, |massVec μ ξ - massVec ν ξ|
        ≤ ∑ ξ, (massVec μ ξ + massVec ν ξ) := Finset.sum_le_sum fun ξ _ => by
          calc |massVec μ ξ - massVec ν ξ|
              ≤ |massVec μ ξ| + |massVec ν ξ| := abs_sub _ _
            _ = massVec μ ξ + massVec ν ξ := by
                rw [abs_of_nonneg (massVec_nonneg μ ξ), abs_of_nonneg (massVec_nonneg ν ξ)]
      _ = 2 := by rw [Finset.sum_add_distrib, sum_massVec μ, sum_massVec ν]; norm_num
  -- Step 3: Exponential decay of `maxVarDist`.
  have hdecay : ∀ n t, P.maxVarDist m n t ≤ 2 * c ^ t := by
    intro n t
    refine csSup_le (P.maxVarDist_nonempty m n t) ?_
    rintro r ⟨μ, ν, rfl⟩
    calc varDist n (P.markovOp^[t] μ) (P.markovOp^[t] ν)
        ≤ l1Dist (massVec (P.markovOp^[t] μ)) (massVec (P.markovOp^[t] ν)) :=
          varDist_le_l1Dist n _ _
      _ ≤ c ^ t * l1Dist (massVec μ) (massVec ν) := hiter t μ ν
      _ ≤ c ^ t * 2 := mul_le_mul_of_nonneg_left (hl1_le_two μ ν) (pow_nonneg hc_nonneg t)
      _ = 2 * c ^ t := mul_comm _ _
  -- Step 4: Construct the unique invariant measure via Cauchy convergence from an arbitrary `μ₀`.
  let μ₀ : ConfigDist d m S := ConfigDist.dirac (fun _ => Classical.arbitrary S)
  have hcauchy : ∀ ξ : ConfigD d m S, CauchySeq (fun t => massVec (P.markovOp^[t] μ₀) ξ) := by
    intro ξ
    refine cauchySeq_of_le_geometric c 2 hc_lt_one fun t => ?_
    rw [Real.dist_eq, abs_sub_comm]
    have hsingle : |massVec (P.markovOp^[t + 1] μ₀) ξ - massVec (P.markovOp^[t] μ₀) ξ| ≤
        l1Dist (massVec (P.markovOp^[t + 1] μ₀)) (massVec (P.markovOp^[t] μ₀)) := by
      unfold l1Dist
      exact Finset.single_le_sum
        (f := fun x => |massVec (P.markovOp^[t + 1] μ₀) x - massVec (P.markovOp^[t] μ₀) x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ξ)
    have hshift : P.markovOp^[t + 1] μ₀ = P.markovOp^[t] (P.markovOp μ₀) :=
      Function.iterate_succ_apply P.markovOp t μ₀
    calc |massVec (P.markovOp^[t + 1] μ₀) ξ - massVec (P.markovOp^[t] μ₀) ξ|
        ≤ l1Dist (massVec (P.markovOp^[t] (P.markovOp μ₀))) (massVec (P.markovOp^[t] μ₀)) := by
          rwa [← hshift]
      _ ≤ c ^ t * l1Dist (massVec (P.markovOp μ₀)) (massVec μ₀) := hiter t (P.markovOp μ₀) μ₀
      _ ≤ c ^ t * 2 := mul_le_mul_of_nonneg_left (hl1_le_two _ _) (pow_nonneg hc_nonneg t)
      _ = 2 * c ^ t := mul_comm _ _
  choose pStar hpStar using fun ξ => cauchySeq_tendsto_of_complete (hcauchy ξ)
  have hpStar_nonneg : ∀ ξ, 0 ≤ pStar ξ := fun ξ =>
    ge_of_tendsto (hpStar ξ) (Eventually.of_forall fun t => massVec_nonneg _ ξ)
  have hpStar_sum : ∑ ξ, pStar ξ = 1 := by
    have hsum_t : Tendsto (fun t => ∑ ξ, massVec (P.markovOp^[t] μ₀) ξ) atTop (nhds (∑ ξ, pStar ξ)) :=
      tendsto_finsetSum _ fun ξ _ => hpStar ξ
    have hconst : (fun t => ∑ ξ, massVec (P.markovOp^[t] μ₀) ξ) = fun _ => (1 : ℝ) :=
      funext fun t => sum_massVec _
    rw [hconst] at hsum_t
    exact tendsto_nhds_unique hsum_t tendsto_const_nhds
  let νStar : ConfigDist d m S := configDistOfMassVec pStar hpStar_nonneg hpStar_sum
  have hνStar_inv : P.IsInvariant νStar := by
    apply configDist_ext_massVec
    intro ζ
    rw [P.markovOp_massVec νStar ζ, massVec_configDistOfMassVec]
    have h1 : Tendsto (fun t => ∑ ξ, massVec (P.markovOp^[t] μ₀) ξ * P.finiteTransProb ξ ζ)
        atTop (nhds (∑ ξ, pStar ξ * P.finiteTransProb ξ ζ)) :=
      tendsto_finsetSum _ fun ξ _ => (hpStar ξ).mul_const _
    have h2 : (fun t => ∑ ξ, massVec (P.markovOp^[t] μ₀) ξ * P.finiteTransProb ξ ζ) =
        fun t => massVec (P.markovOp^[t + 1] μ₀) ζ := by
      funext t
      rw [Function.iterate_succ_apply', P.markovOp_massVec]
    rw [h2] at h1
    have h3 : Tendsto (fun t => massVec (P.markovOp^[t + 1] μ₀) ζ) atTop (nhds (pStar ζ)) :=
      (hpStar ζ).comp (tendsto_add_atTop_nat 1)
    have heq : ∑ ξ, pStar ξ * P.finiteTransProb ξ ζ = pStar ζ := tendsto_nhds_unique h1 h3
    dsimp only [νStar]
    simp_rw [massVec_configDistOfMassVec]
    exact heq
  -- Step 5: Weak convergence for every initial distribution `μ` and uniqueness of `νStar`.
  have hconv : ∀ μ : ConfigDist d m S, WeaklyConverges (fun t => P.markovOp^[t] μ) νStar := by
    intro μ n s
    have hbound : ∀ t, |(P.markovOp^[t] μ).boxProb n s - νStar.boxProb n s| ≤ 2 * c ^ t := by
      intro t
      have hfix : P.markovOp^[t] νStar = νStar := Function.IsFixedPt.iterate hνStar_inv t
      have hsingle : |(P.markovOp^[t] μ).boxProb n s - (P.markovOp^[t] νStar).boxProb n s| ≤
          varDist n (P.markovOp^[t] μ) (P.markovOp^[t] νStar) := by
        unfold varDist
        exact Finset.single_le_sum
          (f := fun s' => |(P.markovOp^[t] μ).boxProb n s' - (P.markovOp^[t] νStar).boxProb n s'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      rw [hfix] at hsingle
      calc |(P.markovOp^[t] μ).boxProb n s - νStar.boxProb n s|
          ≤ varDist n (P.markovOp^[t] μ) νStar := hsingle
        _ = varDist n (P.markovOp^[t] μ) (P.markovOp^[t] νStar) := by rw [hfix]
        _ ≤ P.maxVarDist m n t := P.varDist_le_maxVarDist μ νStar
        _ ≤ 2 * c ^ t := hdecay n t
    have hpow : Tendsto (fun t => 2 * c ^ t) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one).const_mul 2
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hpow) ε hε with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc_nonneg t))] at hlt
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hbound t) hlt
  have huniq : ∀ ν' : ConfigDist d m S, P.IsInvariant ν' → ν' = νStar := by
    intro ν' hinv'
    apply configDist_ext_massVec
    intro ξ
    have hle : ∀ t, |massVec ν' ξ - massVec νStar ξ| ≤ 2 * c ^ t := by
      intro t
      have h1 : P.markovOp^[t] ν' = ν' := Function.IsFixedPt.iterate hinv' t
      have h2 : P.markovOp^[t] νStar = νStar := Function.IsFixedPt.iterate hνStar_inv t
      calc |massVec ν' ξ - massVec νStar ξ|
          ≤ l1Dist (massVec ν') (massVec νStar) := by
            unfold l1Dist
            exact Finset.single_le_sum
              (f := fun x => |massVec ν' x - massVec νStar x|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ ξ)
        _ = l1Dist (massVec (P.markovOp^[t] ν')) (massVec (P.markovOp^[t] νStar)) := by
            rw [h1, h2]
        _ ≤ c ^ t * l1Dist (massVec ν') (massVec νStar) := hiter t ν' νStar
        _ ≤ c ^ t * 2 := mul_le_mul_of_nonneg_left (hl1_le_two _ _) (pow_nonneg hc_nonneg t)
        _ = 2 * c ^ t := mul_comm _ _
    have hpow : Tendsto (fun t => 2 * c ^ t) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one).const_mul 2
    have hzero : |massVec ν' ξ - massVec νStar ξ| ≤ 0 :=
      ge_of_tendsto hpow (Eventually.of_forall hle)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  exact ⟨⟨νStar, hνStar_inv, huniq, hconv⟩, α, hα_pos, hα_le_one, hdecay⟩

theorem noisy_finite_maxVarDist_tendsto_zero {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (hm : 0 < m) (hnoisy : P.IsNoisy) (n : ℕ) :
    Tendsto (P.maxVarDist m n) atTop (nhds 0) := by
  obtain ⟨_, α, hα_pos, hα_le, hdecay⟩ := P.noisy_finite_ergodic_and_decay hm hnoisy
  refine squeeze_zero (fun t => P.maxVarDist_nonneg m n t) (hdecay n) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα_le)
    (sub_lt_self 1 hα_pos)).const_mul 2

end FiniteErgodicity

end LocalTransitionMatrix

/-! ### Toom Rule (Definition 6.6), Example 6.12, and Strongly Not Forgetful (Definition 6.13) -/

/-- 3-input majority function `maj3 a b c`: returns the majority symbol whenever at least two of
`a, b, c` agree (and coincides with Boolean majority on `Bool`). -/
def maj3 {S : Type*} [DecidableEq S] (a b c : S) : S :=
  if b = c then b else a

theorem maj3_self_left {S : Type*} [DecidableEq S] (s t : S) : maj3 s s t = s := by
  unfold maj3; split_ifs with h <;> simp_all

theorem maj3_self_mid {S : Type*} [DecidableEq S] (s t : S) : maj3 s t s = s := by
  unfold maj3; split_ifs with h <;> simp_all

theorem maj3_self_right {S : Type*} [DecidableEq S] (s t : S) : maj3 t s s = s := by
  unfold maj3; simp

/-- **Definition 6.6 (Toom rule):** 2D neighborhood `H = {(0, 0), (0, 1), (1, 0)}`. -/
def toomNeighborhood : Finset (Fin 2 → ℤ) :=
  {![(0 : ℤ), 0], ![(0 : ℤ), 1], ![(1 : ℤ), 0]}

/-- **Definition 6.6 (Toom rule step):** `Tr_R` updates each cell on `(ℤ_m)^2` to the majority
of itself, its northern neighbor `(0, 1)`, and its eastern neighbor `(1, 0)`. -/
def toomStep (m : ℕ) (ξ : ConfigD 2 m Bool) : ConfigD 2 m Bool :=
  fun x => maj3 (ξ x) (ξ (x + projSite 2 m ![(0 : ℤ), 1])) (ξ (x + projSite 2 m ![(1 : ℤ), 0]))

theorem toomStep_const (m : ℕ) (b : Bool) :
    toomStep m (fun _ => b) = fun _ => b := by
  funext x; simp [toomStep, maj3]

theorem toomStep_mono (m : ℕ) {ξ ζ : ConfigD 2 m Bool} (h : ∀ x, ξ x ≤ ζ x) (x : SiteD 2 m) :
    toomStep m ξ x ≤ toomStep m ζ x := by
  unfold toomStep maj3
  have h1 := h x
  have h2 := h (x + projSite 2 m ![(0 : ℤ), 1])
  have h3 := h (x + projSite 2 m ![(1 : ℤ), 0])
  cases hξ1 : ξ x <;> cases hξ2 : ξ (x + projSite 2 m ![(0 : ℤ), 1]) <;>
    cases hξ3 : ξ (x + projSite 2 m ![(1 : ℤ), 0]) <;>
    cases hζ1 : ζ x <;> cases hζ2 : ζ (x + projSite 2 m ![(0 : ℤ), 1]) <;>
    cases hζ3 : ζ (x + projSite 2 m ![(1 : ℤ), 0]) <;>
    simp_all

/-- Spatial translation of a configuration by `v ∈ Λ_m`. -/
def shiftConfig {d m : ℕ} {S : Type*} (v : SiteD d m) (ξ : ConfigD d m S) : ConfigD d m S :=
  fun x => ξ (x + v)

theorem measurable_shiftConfig {d m : ℕ} {S : Type*} [MeasurableSpace S] (v : SiteD d m) :
    Measurable (shiftConfig (d := d) (m := m) (S := S) v) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x + v)

/-- Spatial translation of a configuration distribution. -/
noncomputable def shiftDist {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (v : SiteD d m) (μ : ConfigDist d m S) : ConfigDist d m S where
  μ := μ.μ.map (shiftConfig v)
  isProb := ⟨by
    rw [Measure.map_apply (measurable_shiftConfig v) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- Sequential weak closure of a set of probability distributions (Definition 6.2). -/
def WeaklyClosed {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set (ConfigDist d m S)) : Prop :=
  ∀ (νs : ℕ → ConfigDist d m S) (ν : ConfigDist d m S),
    (∀ k, νs k ∈ A) → WeaklyConverges νs ν → ν ∈ A

/-- Closure of a set of distributions under all spatial translations. -/
def TranslationClosed {d m : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set (ConfigDist d m S)) : Prop :=
  ∀ (v : SiteD d m) (μ : ConfigDist d m S), μ ∈ A → shiftDist v μ ∈ A

/-- **Definition 6.13 (Strongly not forgetful, repaired):**
A Markov operator `P_m` is *strongly not forgetful* if there exist two nonempty, disjoint,
weakly closed, translation-closed sets of `P_m`-invariant probability measures.
(Note: the printed text on p. 57 omits "nonempty" and "`P`-invariant"; see module docstring.) -/
def LocalTransitionMatrix.StronglyNotForgetful {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix d S) (m : ℕ) : Prop :=
  ∃ A B : Set (ConfigDist d m S),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    WeaklyClosed A ∧ WeaklyClosed B ∧
    TranslationClosed A ∧ TranslationClosed B ∧
    (∀ μ ∈ A, P.IsInvariant μ) ∧ (∀ μ ∈ B, P.IsInvariant μ)

/-- Strongly not forgetful implies non-ergodic (Section 6.1, p. 57). -/
theorem stronglyNotForgetful_not_ergodic {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : LocalTransitionMatrix d S} (hsnf : P.StronglyNotForgetful m) :
    ¬ P.IsErgodic m := by
  rintro ⟨ν, _, huniq, _⟩
  rcases hsnf with ⟨A, B, ⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩, hdisj, _, _, _, _, hinvA, hinvB⟩
  have heq₁ : μ₁ = ν := huniq μ₁ (hinvA μ₁ hμ₁)
  have heq₂ : μ₂ = ν := huniq μ₂ (hinvB μ₂ hμ₂)
  rw [heq₁] at hμ₁
  rw [heq₂] at hμ₂
  exact Set.disjoint_left.mp hdisj hμ₁ hμ₂

/-- **Example 6.12:** The two alternating configurations `ξ₀, ξ₁` on `ℤ` (`0` on even sites /
`1` on odd sites, and vice versa), differing by a shift of `1`. -/
def example_6_12_xi0 : ConfigD 1 0 Bool := fun x => Int.emod (x 0) 2 ≠ 0
def example_6_12_xi1 : ConfigD 1 0 Bool := fun x => Int.emod (x 0) 2 = 0

theorem example_6_12_shift :
    shiftConfig (d := 1) (m := 0) ![(1 : ℤ)] example_6_12_xi0 = example_6_12_xi1 := by
  funext x
  let z : ℤ := x 0
  change decide ((z + 1) % 2 ≠ 0) = decide (z % 2 = 0)
  rw [decide_eq_decide]
  omega

/-- Illustration of Example 6.12 & Definition 6.13: if all invariant measures of `P` lie in a
single translation orbit `{shiftDist v ν₀}`, then `P` is NOT strongly not forgetful (even if it
has multiple invariant measures and is therefore non-ergodic). -/
theorem not_stronglyNotForgetful_of_single_orbit {d m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : LocalTransitionMatrix d S} {ν₀ : ConfigDist d m S}
    (horbit : ∀ ν : ConfigDist d m S, P.IsInvariant ν → ∃ v : SiteD d m, ν = shiftDist v ν₀) :
    ¬ P.StronglyNotForgetful m := by
  rintro ⟨A, B, ⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩, hdisj, _, _, htrA, htrB, hinvA, hinvB⟩
  obtain ⟨v₁, rfl⟩ := horbit μ₁ (hinvA μ₁ hμ₁)
  obtain ⟨v₂, rfl⟩ := horbit μ₂ (hinvB μ₂ hμ₂)
  have hshift_add : ∀ (u v : SiteD d m) (μ : ConfigDist d m S),
      shiftDist u (shiftDist v μ) = shiftDist (u + v) μ := by
    intro u v μ
    apply ConfigDist.ext
    dsimp [shiftDist]
    rw [Measure.map_map (measurable_shiftConfig u) (measurable_shiftConfig v)]
    have hcomp : shiftConfig (d := d) (m := m) (S := S) u ∘ shiftConfig v = shiftConfig (u + v) := by
      funext ξ x
      simp [shiftConfig, add_assoc]
    rw [hcomp]
  have hmemA : shiftDist (v₂ - v₁ + v₁) ν₀ ∈ A := by
    rw [← hshift_add]
    exact htrA (v₂ - v₁) _ hμ₁
  have hv : v₂ - v₁ + v₁ = v₂ := sub_add_cancel v₂ v₁
  rw [hv] at hmemA
  exact Set.disjoint_left.mp hdisj hmemA hμ₂

/-! ### Section 6.2: Gács–Reif 3D Construction (Definition 6.14) and Proposition 6.15 -/

/-- 3D site space `Λ = ℤ_m × ℤ_m × ℤ_N` of Definition 6.14. -/
abbrev Site3D (m N : ℕ) : Type := ZMod m × ZMod m × ZMod N

/-- 3D discrete-time history on `ℤ_m × ℤ_m × ℤ_N`. -/
abbrev DiscreteHistory3D (m N : ℕ) (S : Type*) : Type _ := Site3D m N → ℕ → S

/-- **Definition 6.14 (Gács–Reif 3D transition function `Tr'`):**
First applies the 2D Toom majority rule `maj3` on `H = {(0,0), (0,1), (1,0)}` in each plane
with fixed 3rd coordinate, then applies the 1D transition function `Tr` along the 3rd coordinate. -/
def gacsReifStep {S : Type*} [DecidableEq S] (Tr : DetTr S) {m N : ℕ}
    (ξ : Site3D m N → S) : Site3D m N → S :=
  let planeMaj : Site3D m N → S := fun ⟨i, j, n⟩ =>
    maj3 (ξ (i, j, n)) (ξ (i, j + 1, n)) (ξ (i + 1, j, n))
  fun ⟨i, j, n⟩ => Tr (planeMaj (i, j, n - 1), planeMaj (i, j, n), planeMaj (i, j, n + 1))

/-- Predicate that a 3D discrete history `ζ` is a deterministic trajectory of `CA(Tr')`. -/
def IsGacsReifTrajectory {S : Type*} [DecidableEq S] (Tr : DetTr S) {m N : ℕ}
    (ζ : DiscreteHistory3D m N S) : Prop :=
  ∀ (w : Site3D m N) (t : ℕ), ζ w (t + 1) = gacsReifStep Tr (fun u => ζ u t) w

/-- **Equation (6.3):** Plane-replicated lift `ζ(i, j, n, t) = ξ(n, t)` of a 1D trajectory `ξ`. -/
def gacsReifLift {S : Type*} {m N : ℕ} (ξ : DiscreteHistory N S) : DiscreteHistory3D m N S :=
  fun ⟨_, _, n⟩ t => ξ n t

/-- Every 1D trajectory `ξ` of `CA(Tr)` lifts via eq. (6.3) to a deterministic trajectory of
the 3D Gács–Reif automaton `CA(Tr')` (Definition 6.14). -/
theorem gacsReifLift_isTrajectory {S : Type*} [DecidableEq S] (Tr : DetTr S) {m N : ℕ}
    {ξ : DiscreteHistory N S} (hξ : Tr.IsTrajectory ξ) :
    IsGacsReifTrajectory Tr (gacsReifLift (m := m) ξ) := by
  rintro ⟨i, j, n⟩ t
  simp only [gacsReifLift, gacsReifStep, maj3_self_right]
  exact hξ n t

/-- A random 3D discrete-time history on `ℤ_m × ℤ_m × ℤ_N`. -/
structure Random3DHistory (m N : ℕ) (S : Type*) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [isProb : IsProbabilityMeasure μ]
  η : Ω → DiscreteHistory3D m N S

attribute [instance] Random3DHistory.mΩ Random3DHistory.isProb

/-- Past σ-algebra `A_t` up to discrete time `t` for a 3D random history. -/
@[instance_reducible]
def Random3DHistory.pastSigma {m N : ℕ} {S : Type*}
    (H : Random3DHistory m N S) (t : ℕ) : MeasurableSpace H.Ω :=
  MeasurableSpace.generateFrom
    { E : Set H.Ω | ∃ (w : Site3D m N) (u : ℕ) (s : S), u ≤ t ∧ E = { ω | H.η ω w u = s } }

/-- 3D `ε`-perturbation trajectory `CA_ε(Tr', ℤ_m × ℤ_m × ℤ_N)` (Section 6.2, analog of
`IsPerturbedCATrajectory` in Section 2). -/
def IsPerturbedGacsReifTrajectory {S : Type*} [DecidableEq S] (Tr : DetTr S) (ε : ℝ)
    {m N : ℕ} (H : Random3DHistory m N S) : Prop :=
  ∀ (t : ℕ) (I : Finset (Site3D m N)) (cfg : Site3D m N → S) (E : Set H.Ω),
    @MeasurableSet H.Ω (H.pastSigma t) E →
    let prevEv : Set H.Ω := { ω | ∀ w : Site3D m N, H.η ω w t = cfg w }
    let errEv : Set H.Ω := ⋂ w ∈ I, { ω | H.η ω w (t + 1) ≠ gacsReifStep Tr cfg w }
    (H.μ (errEv ∩ E ∩ prevEv)).toReal ≤ ε ^ I.card * (H.μ (E ∩ prevEv)).toReal

/-- **Statement of Proposition 6.15 (Gács–Reif, p. 57–58):**
For any 1D transition function `Tr` over a finite alphabet `S`, there exist constants
`ε₀, c₁, d₁ > 0` such that for all `N, L ≥ 1` and `m = ⌈c₁ * log(N * L)⌉₊` (with `m ≥ 1`),
for any trajectory `ξ` of `CA(Tr)` over `ℤ_N`, letting `ζ` be its plane-replicated lift (6.3),
for any `0 < ε < ε₀` and any trajectory `H` of `CA_ε(Tr')` with `η(·, 0) = ζ(·, 0)`,
we have `μ{η(w, t) ≠ ζ(w, t)} ≤ d₁ * ε` for all `0 < t ≤ L` and all `w ∈ ℤ_m × ℤ_m × ℤ_N`. -/
def Proposition_6_15_Stmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (Tr : DetTr S),
    ∃ (ε₀ c₁ d₁ : ℝ), 0 < ε₀ ∧ 0 < c₁ ∧ 0 < d₁ ∧
      ∀ (N L : ℕ), 0 < N → 0 < L →
        let m : ℕ := max 1 (Nat.ceil (c₁ * Real.log ((N * L : ℕ) : ℝ)))
        ∀ (ξ : DiscreteHistory N S), Tr.IsTrajectory ξ →
          ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
            ∀ (H : Random3DHistory m N S),
              IsPerturbedGacsReifTrajectory Tr ε H →
              (∀ ω w, H.η ω w 0 = gacsReifLift (m := m) ξ w 0) →
              ∀ (t : ℕ), 0 < t → t ≤ L → ∀ (w : Site3D m N),
                (H.μ { ω | H.η ω w t ≠ gacsReifLift (m := m) ξ w t }).toReal ≤ d₁ * ε

/-! ### Finite-Space `Init`, Support, Finite-Space Theorems 3.1 & 3.3, and Theorem 6.1 -/

/-- Finite-space initial configuration `Init_{ψ_*}(ρ)` on `ℤ_N` (`N > 0`, Definition 3.6, p. 23):
places `ψ_*(ρ)` on `[0, |ψ_*(ρ)|)`, latent `s₀` elsewhere, and assigns `Color = 0` on `[0, |ρ|)`,
`Color = 1` on `[|ρ|, |ρ| + r)` where `r = (N - |ρ|) / 2`, and `Color = -1` on the remaining
segment (which covers `[-r, 0)` mod `N`). -/
def InitFin {S : Type*} (N : ℕ) (hN : 0 < N) (s₀ : S) (setColor : S → ColorVal → S)
    (enc : List StdSym → List S) (ρ : List StdSym) : Config N S :=
  let code := enc ρ
  let n := ρ.length
  let r := (N - n) / 2
  fun (x : ZMod N) =>
    haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    let k : ℕ := x.val
    let base : S := if h : k < code.length then code[k]'h else s₀
    let col : ColorVal :=
      if k < n then .mid
      else if k < n + r then .right
      else .left
    setColor base col

/-- Unified initial configuration `Init_{ψ_*}(ρ)` on `Site N = ZMod N` (`N = 0` gives `InitInf`
on `ℤ`, `N > 0` gives `InitFin` on `ℤ_N`, matching Definition 3.6). -/
def InitSite {S : Type*} (N : ℕ) (s₀ : S) (setColor : S → ColorVal → S)
    (enc : List StdSym → List S) (ρ : List StdSym) : Config N S :=
  match N with
  | 0 => InitInf s₀ setColor enc ρ
  | N' + 1 => InitFin (N' + 1) (Nat.succ_pos N') s₀ setColor enc ρ

theorem InitSite_zero {S : Type*} (s₀ : S) (setColor : S → ColorVal → S)
    (enc : List StdSym → List S) (ρ : List StdSym) :
    InitSite 0 s₀ setColor enc ρ = InitInf s₀ setColor enc ρ := rfl

/-- Finite-space forgetting rate `ε^{h₀(N, c)}` for `N > 0`, and `0` for infinite space `N = 0`
(Theorems 3.1, 3.3, 6.1). -/
noncomputable def finiteErrRate (N : ℕ) (ε c : ℝ) : ℝ :=
  if N = 0 then 0 else ε ^ h0 (N : ℝ) c

theorem finiteErrRate_zero (ε c : ℝ) : finiteErrRate 0 ε c = 0 := by
  simp [finiteErrRate]

/-- A configuration `ξ` of a standard computing CA is *supported by interval `[a, b)`* if every
site outside `[a, b)` is quiescent (`allStar` or `#` in `Input`, Section 6.2, p. 58). -/
def SupportedInInterval {A : Type*} [Fintype A] (M : StandardComputingTr A)
    (ξ : Config 0 A) (a b : ℤ) : Prop :=
  ∀ x : ℤ, ¬(a ≤ x ∧ x < b) → ξ x = M.allStar ∨ M.input (ξ x) = .hash

/-- Predicate asserting that trajectory `ζ` of `M` uses space at most `N` up to time `t`
(vacuously true for infinite space `N = 0`; for `N > 0`, `ζ(·, u)` for all `u ≤ t` is supported
in an interval of length `N`). -/
def UsesSpaceAtMost {A : Type*} [Fintype A] (M : StandardComputingTr A)
    (ζ : DiscreteHistory 0 A) (t N : ℕ) : Prop :=
  N = 0 ∨ ∃ a : ℤ, ∀ u ≤ t, SupportedInInterval M (fun x => ζ x u) a (a + (N : ℤ))

/-- **Theorem 3.1 (Finite and infinite space, p. 20–21):**
For every `c₁ > 1`, there exist a 1D probabilistic transition matrix `P₀`, a field `F`, and
constants `c₂ > 1`, `ε₀ > 0`, `C ≥ 0` such that on any space `Λ = ZMod N` (`N = 0` for `ℤ`,
`N > 0` for finite ring `ℤ_N`), starting from homogeneous configurations `ξ_s`, every
`ε`-perturbation PCA trajectory (`0 < ε ≤ ε₀`) satisfies
`μ{η(x, t).F ≠ s} < (t + 1)^(-c₁) + C * ε + t * finiteErrRate N ε c₂`. -/
def Theorem_3_1_FinStmt : Prop :=
  ∀ c₁ : ℝ, 1 < c₁ →
    ∃ (Cap : ℕ) (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap)
      (c₂ ε₀ C : ℝ) (q : F.Value → BitString Cap),
      1 < c₂ ∧ 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (P : TransitionMatrix (BitString Cap)), P₀.IsTVPerturbation P ε →
        ∀ (s : F.Value) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPCATrajectory P H →
          (∀ ω x, H.η ω x 0 = q s) →
          ∀ (x : Site N) (t : ℕ),
            (H.μ { ω | F.proj (H.η ω x t) ≠ s }).toReal <
              ((t : ℝ) + 1) ^ (-c₁) + C * ε + (t : ℝ) * finiteErrRate N ε c₂

/-- `Theorem_3_1_FinStmt` specializes at `N = 0` to `Theorem_3_1_InfStmt` from `Sec03_Results`. -/
theorem theorem_3_1_fin_implies_inf (h : Theorem_3_1_FinStmt) : Theorem_3_1_InfStmt := by
  intro c₁ hc₁
  rcases h c₁ hc₁ with ⟨Cap, P₀, F, c₂, ε₀, C, q, _, hε₀, hC, hbound⟩
  refine ⟨Cap, P₀, F, ε₀, C, fun s _ => q s, hε₀, hC, fun s => ⟨q s, fun _ => rfl⟩, ?_⟩
  intro ε hε_pos hε_le P hP s H hTraj hinit x t
  have hb := hbound 0 ε hε_pos hε_le P hP s H hTraj hinit x t
  simpa [finiteErrRate_zero] using hb

/-- **Theorem 3.3 (Finite and infinite space, p. 21–22):**
Given a finite nonempty alphabet `Alph`, there exist a 1D deterministic CA `Tr` on `BitString Cap`,
a field readout `readF : BitString Cap → Alph`, encodings `ψ_* : (Site N → Alph) → Config N (BitString Cap)`
for all `N : ℕ` (`N = 0` is `ℤ`, `N > 0` is `ℤ_N`), and constants `c > 1`, `ε₀ > 0`, `C ≥ 0`
such that for all `0 < ε ≤ ε₀` and every trajectory of `CA_ε(Tr, ZMod N)` starting at `ψ_*(ρ)`,
`μ{readF(η(x, t)) ≠ ρ(x)} ≤ C * ε + t * finiteErrRate N ε c`. -/
def Theorem_3_3_FinStmt : Prop :=
  ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
    ∃ (Cap : ℕ) (Tr : DetTr (BitString Cap)) (readF : BitString Cap → Alph)
      (ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap))
      (c ε₀ C : ℝ),
      1 < c ∧ 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCATrajectory Tr ε H →
          (∀ ω x, H.η ω x 0 = ψ_star N ρ x) →
          ∀ (x : Site N) (t : ℕ),
            (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
              C * ε + (t : ℝ) * finiteErrRate N ε c

/-- `Theorem_3_3_FinStmt` specializes at `N = 0` to `Theorem_3_3_InfStmt` from `Sec03_Results`. -/
theorem theorem_3_3_fin_implies_inf (h : Theorem_3_3_FinStmt) : Theorem_3_3_InfStmt := by
  intro Alph _ _
  rcases h Alph with ⟨Cap, Tr, readF, ψ_star, c, ε₀, C, _, hε₀, hC, hbound⟩
  refine ⟨Cap, Tr, readF, ψ_star 0, ε₀, C, hε₀, hC, ?_⟩
  intro ε hε_pos hε_le ρ H hTraj hinit x t
  have hb := hbound 0 ε hε_pos hε_le ρ H hTraj hinit x t
  simpa [finiteErrRate_zero] using hb

/-- **Statement of Theorem 6.1 (Reliable computation in finite or infinite space, p. 58–59):**
Let `M` be a standard computing transition function over `A`, and `δ > 0`. There exist
a transition function `Tr'` on `BitString Cap` with `Input`/`Output` fields in `Σ₀` and
initialization data `(s₀, setColor, ψ_*)` with `|ψ_*(ρ)| ≤ 2 |ρ|`, constants `c₁, c₂ > 1`,
and `ε₀ > 0` such that for any space size `N` (`N = 0` for `ℤ`, or `N > 2 |ρ|` for `ℤ_N`),
any `ρ : List StdSym`, any `0 < ε ≤ ε₀`, any `ε`-perturbation trajectory `H` of `Tr'` on `ZMod N`
starting at `InitSite N s₀ setColor ψ_* ρ`, any trajectory `ζ` of `M` initialized with `ρ` on
`[0, |ρ|)` and `allStar` elsewhere that uses space at most `N` up to time `t`, all
`t' > t * h₁(t, c₁)`, and all `x : ℤ`:
`P{ζ(x, t).Output ⋠ η(x mod N, t').Output} < δ + t' * finiteErrRate N ε c₂`. -/
def Theorem_6_1_Stmt : Prop :=
  ∀ (A : Type) [Fintype A] (M : StandardComputingTr A) (δ : ℝ), 0 < δ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ c₂ ε₀ : ℝ),
      1 < c₁ ∧ 1 < c₂ ∧ 0 < ε₀ ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (N : ℕ) (ρ : List StdSym), (N = 0 ∨ 2 * ρ.length < N) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCATrajectory Tr' ε H →
          (∀ ω y, H.η ω y 0 = InitSite N s₀ setColor ψ_star ρ y) →
          ∀ (ζ : DiscreteHistory 0 A),
            M.Tr.IsTrajectory ζ →
            (∀ y : ℤ,
              if h : 0 ≤ y ∧ y.toNat < ρ.length
              then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
              else ζ y 0 = M.allStar) →
            ∀ (t t' : ℕ) (x : ℤ),
              UsesSpaceAtMost M ζ t N →
              (t' : ℝ) > (t : ℝ) * h1 (t : ℝ) c₁ →
              (H.μ { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) }).toReal <
                δ + (t' : ℝ) * finiteErrRate N ε c₂

/-- **Theorem 6.1 implies Theorem 3.4** (`Sec03_Results.Theorem_3_4_Stmt`) by taking `N = 0`
(infinite space `ℤ`). -/
theorem theorem_6_1_implies_3_4 (h : Theorem_6_1_Stmt) : Theorem_3_4_Stmt := by
  intro A _ M δ hδ
  rcases h A M δ hδ with
    ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, c₂, ε₀, hc₁, _, hε₀, hlen, hbound⟩
  refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, hc₁, hlen, ?_⟩
  intro ρ t t' x ht'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε_pos hε_le H hTraj hinit ζ hζ hζ0
  have hb := hbound 0 ρ (Or.inl rfl) ε hε_pos hε_le H hTraj
    (by simpa [InitSite_zero] using hinit) ζ hζ hζ0 t t' x (Or.inl rfl) ht'
  have hx : ((x : ℤ) : Site 0) = x := Int.cast_id
  rw [hx, finiteErrRate_zero, mul_zero, add_zero] at hb
  exact hb

/-- The trivial standard computing CA over `Σ₀ × Σ₀` that copies `Input` to `Output` in one step
(leaving `#` and `(*, *)` quiescent), used on p. 58 to deduce finite-space string storage from
Theorem 6.1. -/
def trivialOutputTr : StandardComputingTr (StdSym × StdSym) where
  Tr r :=
    let s := r.2.1
    if s.1 = .hash then s
    else if s.2 = .star then (s.1, s.1)
    else s
  input s := s.1
  output s := s.2
  allStar := (.star, .star)
  allStar_input := rfl
  allStar_output := rfl
  input_preserved r := by dsimp; split_ifs <;> rfl
  output_mono r := by
    dsimp [StdSym.SpecLe]
    split_ifs with h1 h2
    · intro _; rfl
    · intro hne; exact absurd h2 hne
    · intro _; rfl
  quiescent_hash r h := by simp [h]
  quiescent_star := by simp

/-- **Special case of Theorem 6.1 (p. 58, lines 2673–2675):**
Applying `Theorem_6_1_Stmt` to `trivialOutputTr` recovers reliable finite-space storage of any
`Σ₀`-string `ρ` (for `2 |ρ| < N` and non-`#`, non-`*` entries) with error
`< δ + t' * ε^{h₀(N, c₂)}`. -/
theorem theorem_6_1_implies_finite_storage (h : Theorem_6_1_Stmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ c₂ ε₀ : ℝ),
      1 < c₁ ∧ 1 < c₂ ∧ 0 < ε₀ ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (N : ℕ) (ρ : List StdSym), 2 * ρ.length < N →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCATrajectory Tr' ε H →
          (∀ ω y, H.η ω y 0 = InitSite N s₀ setColor ψ_star ρ y) →
          ∀ (t' : ℕ), (t' : ℝ) > h1 1 c₁ →
            ∀ (i : Fin ρ.length), ρ[i.1] ≠ .hash → ρ[i.1] ≠ .star →
              (H.μ { ω | output' (H.η ω (i.1 : Site N) t') ≠ ρ[i.1] }).toReal <
                δ + (t' : ℝ) * ε ^ h0 (N : ℝ) c₂ := by
  rcases h (StdSym × StdSym) trivialOutputTr δ hδ with
    ⟨Cap, Tr', _, output', s₀, setColor, ψ_star, c₁, c₂, ε₀, hc₁, hc₂, hε₀, hlen, hbound⟩
  refine ⟨Cap, Tr', output', s₀, setColor, ψ_star, c₁, c₂, ε₀, hc₁, hc₂, hε₀, hlen, ?_⟩
  intro N ρ hN ε hε_pos hε_le H hTraj hinit t' ht' i hi_hash hi_star
  have hN_pos : N ≠ 0 := by omega
  let ξ₀ : Config 0 (StdSym × StdSym) := fun (y : ℤ) =>
    if hy : 0 ≤ y ∧ y.toNat < ρ.length then (ρ[y.toNat]'hy.2, .star) else (.star, .star)
  let ζ : DiscreteHistory 0 (StdSym × StdSym) := trivialOutputTr.Tr.evolve ξ₀
  have hζ_traj : trivialOutputTr.Tr.IsTrajectory ζ := trivialOutputTr.Tr.evolve_isTrajectory ξ₀
  have hζ0 : ∀ y : ℤ, if hy : 0 ≤ y ∧ y.toNat < ρ.length
      then trivialOutputTr.input (ζ y 0) = ρ[y.toNat]'hy.2
      else ζ y 0 = trivialOutputTr.allStar := by
    intro y
    change if hy : 0 ≤ y ∧ y.toNat < ρ.length
      then trivialOutputTr.input (ξ₀ y) = ρ[y.toNat]'hy.2
      else ξ₀ y = trivialOutputTr.allStar
    split_ifs with hy
    · dsimp [ξ₀, trivialOutputTr]; simp [hy]
    · dsimp [ξ₀, trivialOutputTr]; simp [hy]
  -- For `y ∉ [0, N)`, `ζ y u = allStar` for all `u`, so `UsesSpaceAtMost` holds.
  have hζ_out : ∀ (y : ℤ), ¬(0 ≤ y ∧ y < (N : ℤ)) → ∀ u, ζ y u = trivialOutputTr.allStar := by
    intro y hy u
    induction u with
    | zero =>
      change ξ₀ y = trivialOutputTr.allStar
      have hnot : ¬(0 ≤ y ∧ y.toNat < ρ.length) := by omega
      dsimp [ξ₀, trivialOutputTr]
      simp [hnot]
    | succ u ih =>
      rw [hζ_traj y u]
      dsimp [DetTr.intended, trivialOutputTr]
      rw [ih]
      simp [trivialOutputTr]
  have hspace : UsesSpaceAtMost trivialOutputTr ζ 1 N :=
    Or.inr ⟨0, fun u _ y hy => Or.inl (hζ_out y (by simpa using hy) u)⟩
  -- At time `t = 1` and position `x = i`, `ζ i 1 = (ρ[i], ρ[i])`.
  have hζ1 : trivialOutputTr.output (ζ (i.1 : ℤ) 1) = ρ[i.1] := by
    rw [hζ_traj (i.1 : ℤ) 0]
    have hy : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ).toNat < ρ.length := ⟨Nat.cast_nonneg _, by simp⟩
    have h0 : ζ (i.1 : ℤ) 0 = (ρ[i.1], .star) := by
      change ξ₀ (i.1 : ℤ) = (ρ[i.1], .star)
      dsimp [ξ₀]
      simp [hy]
    dsimp [DetTr.intended, trivialOutputTr]
    rw [h0]
    simp [hi_hash]
  have ht1 : (t' : ℝ) > (1 : ℕ) * h1 ((1 : ℕ) : ℝ) c₁ := by simpa using ht'
  have hb := hbound N ρ (Or.inr hN) ε hε_pos hε_le H hTraj hinit ζ hζ_traj hζ0 1 t' (i.1 : ℤ)
    hspace ht1
  have hcast : ((i.1 : ℤ) : Site N) = (i.1 : Site N) := by simp
  rw [hcast, hζ1, finiteErrRate] at hb
  simp only [hN_pos, ite_false] at hb
  have hevent : { ω | output' (H.η ω (i.1 : Site N) t') ≠ ρ[i.1] } =
      { ω | ¬ (ρ[i.1]).SpecLe (output' (H.η ω (i.1 : Site N) t')) } := by
    ext ω
    simp [StdSym.SpecLe, hi_star]
  rwa [hevent]

/-! ### Finite-Space Relaxation Time Lower Bound (Section 3 & Section 6.1) -/

/-- **Two-state variation-distance lower bound:**
If two distributions `μ₀, μ₁` on `ConfigD 1 N S` assign probability `< p` to the complement of
disjoint field values `s₀ ≠ s₁` at site `0`, then `d_0(μ₀, μ₁) ≥ 2 * (1 - 2 * p)`. -/
theorem varDist_zero_lower_bound {N : ℕ} {S V : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (proj : S → V) {s₀ s₁ : V} (hne : s₀ ≠ s₁)
    (μ₀ μ₁ : ConfigDist 1 N S) {p : ℝ}
    (h0 : (μ₀.μ { ξ | proj (ξ 0) ≠ s₀ }).toReal < p)
    (h1 : (μ₁.μ { ξ | proj (ξ 0) ≠ s₁ }).toReal < p) :
    2 * (1 - 2 * p) < varDist 0 μ₀ μ₁ := by
  classical
  -- Identify `Box 1 0` with the singleton `{0}` so `Box 1 0 → S ≃ S`.
  let origin : Box 1 0 := ⟨0, mem_Box.mpr fun _ => by simp⟩
  have hbox_eq : ∀ (μ : ConfigDist 1 N S) (s : Box 1 0 → S),
      boxCyl 1 N 0 s = { ξ : ConfigD 1 N S | ξ 0 = s origin } := by
    intro μ s
    ext ξ
    simp only [boxCyl, cyl, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h0' := h origin
      have hp0 : projSite 1 N origin.1 = 0 := by funext i; simp [projSite, origin]
      rwa [hp0] at h0'
    · intro h x
      have hx0 : x = origin := by
        apply Subtype.ext; funext i
        have := mem_Box.mp x.2 i
        simp only [Nat.cast_zero, neg_zero] at this
        have : x.1 i = 0 := le_antisymm this.2 this.1
        simp [origin, this]
      have hp0 : projSite 1 N origin.1 = 0 := by funext i; simp [projSite, origin]
      rw [hx0, hp0]; exact h
  -- Partition `Box 1 0 → S` into `A₀ = {s | proj (s origin) = s₀}` and its complement.
  let A₀ : Finset (Box 1 0 → S) := Finset.univ.filter fun s => proj (s origin) = s₀
  let A₁ : Finset (Box 1 0 → S) := Finset.univ.filter fun s => proj (s origin) = s₁
  have hdisjA : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro s hs₀ hs₁
    simp only [A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs₀ hs₁
    exact hne (hs₀.symm.trans hs₁)
  -- Helper: `∑_{s ∈ A} μ.boxProb 0 s = (μ.μ {ξ | proj (ξ 0) = v}).toReal`.
  have hsum_val : ∀ (μ : ConfigDist 1 N S) (v : V),
      ∑ s ∈ Finset.univ.filter (fun s : Box 1 0 → S => proj (s origin) = v), μ.boxProb 0 s =
        1 - (μ.μ { ξ | proj (ξ 0) ≠ v }).toReal := by
    intro μ v
    let Av := Finset.univ.filter (fun s : Box 1 0 → S => proj (s origin) = v)
    let Bv := Finset.univ.filter (fun s : Box 1 0 → S => proj (s origin) ≠ v)
    have hsplit : ∑ s ∈ Av, μ.boxProb 0 s + ∑ s ∈ Bv, μ.boxProb 0 s = 1 := by
      rw [← Finset.sum_union]
      · have hu : Av ∪ Bv = Finset.univ := by ext s; simp [Av, Bv, em]
        rw [hu, μ.sum_boxProb_eq_one 0]
      · rw [Finset.disjoint_left]; intro s h1 h2; simp [Av, Bv] at h1 h2; exact h2 h1
    have hBv : ∑ s ∈ Bv, μ.boxProb 0 s = (μ.μ { ξ | proj (ξ 0) ≠ v }).toReal := by
      have hU : { ξ : ConfigD 1 N S | proj (ξ 0) ≠ v } = ⋃ s ∈ Bv, boxCyl 1 N 0 s := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Bv, Finset.mem_filter, Finset.mem_univ,
          true_and, hbox_eq μ]
        constructor
        · intro hξ
          exact ⟨fun _ => ξ 0, hξ, rfl⟩
        · rintro ⟨s, hs, hξ⟩
          rwa [hξ]
      have hpd : Set.PairwiseDisjoint (Bv : Set (Box 1 0 → S)) (fun s => boxCyl 1 N 0 s) := by
        intro s₁ _ s₂ _ hne_s
        rw [Function.onFun, Set.disjoint_left]
        intro ξ h₁ h₂
        apply hne_s; funext x; exact (h₁ x).symm.trans (h₂ x)
      rw [hU, measure_biUnion_finset hpd (fun s _ => measurableSet_cyl 1 N (Box 1 0) s),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      rfl
    linarith
  have hμ₀A₀ : 1 - p < ∑ s ∈ A₀, μ₀.boxProb 0 s := by rw [hsum_val μ₀ s₀]; linarith
  have hμ₁A₁ : 1 - p < ∑ s ∈ A₁, μ₁.boxProb 0 s := by rw [hsum_val μ₁ s₁]; linarith
  have hμ₀A₁ : ∑ s ∈ A₁, μ₀.boxProb 0 s < p := by
    have hle : ∑ s ∈ A₀, μ₀.boxProb 0 s + ∑ s ∈ A₁, μ₀.boxProb 0 s ≤ 1 := by
      rw [← Finset.sum_union hdisjA, ← μ₀.sum_boxProb_eq_one 0]
      exact Finset.sum_le_univ_sum_of_nonneg fun s => μ₀.boxProb_nonneg 0 s
    linarith
  have hμ₁A₀ : ∑ s ∈ A₀, μ₁.boxProb 0 s < p := by
    have hle : ∑ s ∈ A₀, μ₁.boxProb 0 s + ∑ s ∈ A₁, μ₁.boxProb 0 s ≤ 1 := by
      rw [← Finset.sum_union hdisjA, ← μ₁.sum_boxProb_eq_one 0]
      exact Finset.sum_le_univ_sum_of_nonneg fun s => μ₁.boxProb_nonneg 0 s
    linarith
  -- Sum `|μ₀(s) - μ₁(s)|` over `A₀ ∪ A₁ ⊆ univ`.
  have hsub : ∑ s ∈ A₀ ∪ A₁, |μ₀.boxProb 0 s - μ₁.boxProb 0 s| ≤ varDist 0 μ₀ μ₁ :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  rw [Finset.sum_union hdisjA] at hsub
  have hA0 : ∑ s ∈ A₀, μ₀.boxProb 0 s - ∑ s ∈ A₀, μ₁.boxProb 0 s ≤
      ∑ s ∈ A₀, |μ₀.boxProb 0 s - μ₁.boxProb 0 s| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun s _ => le_abs_self _
  have hA1 : ∑ s ∈ A₁, μ₁.boxProb 0 s - ∑ s ∈ A₁, μ₀.boxProb 0 s ≤
      ∑ s ∈ A₁, |μ₀.boxProb 0 s - μ₁.boxProb 0 s| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun s _ => by rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-- **Relaxation time lower bound from two-state memory (Section 3 & Section 6.1):**
If a finite-space 1D PCA `P` on `ℤ_N` preserves two distinct field values `s₀ ≠ s₁` from
initial configurations `ξ₀, ξ₁` up to time `t` with error probability `< (2 - δ) / 4`,
and `P` is noisy (`N > 0`), then the relaxation time satisfies `t ≤ r_N(0, δ)`. -/
theorem relaxTime_ge_of_memory {N : ℕ} {S V : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix 1 S) (hN : 0 < N) (hnoisy : P.IsNoisy)
    (proj : S → V) {s₀ s₁ : V} (hne : s₀ ≠ s₁)
    (μ₀ μ₁ : ConfigDist 1 N S) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (h0 : ((P.markovOp^[t] μ₀).μ { ξ | proj (ξ 0) ≠ s₀ }).toReal < (2 - δ) / 4)
    (h1 : ((P.markovOp^[t] μ₁).μ { ξ | proj (ξ 0) ≠ s₁ }).toReal < (2 - δ) / 4) :
    t ≤ P.relaxTime N 0 δ := by
  have hdist : δ < varDist 0 (P.markovOp^[t] μ₀) (P.markovOp^[t] μ₁) := by
    have h := varDist_zero_lower_bound proj hne (P.markovOp^[t] μ₀) (P.markovOp^[t] μ₁) h0 h1
    linarith
  have hmax : δ < P.maxVarDist N 0 t := lt_of_lt_of_le hdist (P.varDist_le_maxVarDist μ₀ μ₁)
  have hbdd : BddAbove { u : ℕ | δ < P.maxVarDist N 0 u } :=
    P.relaxTime_bddAbove_of_tendsto_zero hδ (P.noisy_finite_maxVarDist_tendsto_zero hN hnoisy 0)
  exact le_csSup hbdd hmax

/-- **Exponential-in-`h₀(N, c₂)` relaxation time lower bound (Section 3.1, p. 21 & Section 6.1):**
If a finite-space noisy 1D PCA on `ℤ_N` remembers two distinct values `s₀ ≠ s₁` of `proj` with
error `< p_base + t * ε^{h₀(N, c₂)}` where `p_base < (2 - δ) / 4` and `0 < ε`, then the
relaxation time satisfies
`⌊((2 - δ) / 4 - p_base) / ε^{h₀(N, c₂)}⌋₊ ≤ r_N(0, δ)`. -/
theorem relaxTime_exp_h0_lower_bound {N : ℕ} {S V : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : LocalTransitionMatrix 1 S) (hN : 0 < N) (hnoisy : P.IsNoisy)
    (proj : S → V) {s₀ s₁ : V} (hne : s₀ ≠ s₁)
    (μ₀ μ₁ : ConfigDist 1 N S) {δ p_base ε c₂ : ℝ}
    (hδ : 0 < δ) (hp : p_base < (2 - δ) / 4) (hε : 0 < ε)
    (herr0 : ∀ t : ℕ, ((P.markovOp^[t] μ₀).μ { ξ | proj (ξ 0) ≠ s₀ }).toReal <
      p_base + (t : ℝ) * ε ^ h0 (N : ℝ) c₂)
    (herr1 : ∀ t : ℕ, ((P.markovOp^[t] μ₁).μ { ξ | proj (ξ 0) ≠ s₁ }).toReal <
      p_base + (t : ℝ) * ε ^ h0 (N : ℝ) c₂) :
    Nat.floor (((2 - δ) / 4 - p_base) / ε ^ h0 (N : ℝ) c₂) ≤ P.relaxTime N 0 δ := by
  set r : ℝ := ε ^ h0 (N : ℝ) c₂
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε _
  set t : ℕ := Nat.floor (((2 - δ) / 4 - p_base) / r)
  have ht_le : (t : ℝ) * r ≤ (2 - δ) / 4 - p_base := by
    have hnonneg : 0 ≤ ((2 - δ) / 4 - p_base) / r := div_nonneg (by linarith) hr_pos.le
    exact (le_div_iff₀ hr_pos).mp (Nat.floor_le hnonneg)
  have hb0 : ((P.markovOp^[t] μ₀).μ { ξ | proj (ξ 0) ≠ s₀ }).toReal < (2 - δ) / 4 := by
    linarith [herr0 t]
  have hb1 : ((P.markovOp^[t] μ₁).μ { ξ | proj (ξ 0) ≠ s₁ }).toReal < (2 - δ) / 4 := by
    linarith [herr1 t]
  exact relaxTime_ge_of_memory P hN hnoisy proj hne μ₀ μ₁ hδ hb0 hb1

/-! ### Finite-Space Amplifier-Conditional Storage Reduction (Counterpart of Section 5.3) -/

/-- An abstract medium on a finite ring `Site N = ZMod N` (`N > 0`), matching `Sec04.AbstractMedium`
on `ℤ`. -/
structure FiniteMedium (N : ℕ) (S : Type*) where
  B : ℕ
  hB : 0 < B
  vacant : Set S
  vac : S
  vac_mem : vac ∈ vacant
  isTraj : RandomHistory N S → Prop

/-- A general simulation between two finite-space media on `Site N`. -/
structure FiniteGeneralSimulation {N : ℕ} {S₁ S₂ : Type*}
    (M₁ : FiniteMedium N S₁) (M₂ : FiniteMedium N S₂) where
  encCfg : Config N S₂ → Config N S₁
  decHist : History N S₁ → History N S₂
  sim_traj : ∀ (ξ : Config N S₂) (H : RandomHistory N S₁),
    M₁.isTraj H →
    (∀ ω x, H.η ω x 0 = encCfg ξ x) →
    M₂.isTraj ⟨H.Ω, H.μ, fun ω => decHist (H.η ω)⟩ ∧
      (∀ ω x, decHist (H.η ω) x 0 = ξ x)

/-- Trickle-down property on finite space `Site N` (exact counterpart of
`Sec04.GeneralSimulation.HasTrickleDown`). -/
def FiniteGeneralSimulation.HasTrickleDown {N : ℕ} {S₁ S₂ V₁ V₂ : Type*} {Q : ℕ}
    {M₁ : FiniteMedium N S₁} {M₂ : FiniteMedium N S₂}
    (Φ : FiniteGeneralSimulation M₁ M₂)
    (ϕ_enc : S₂ → Fin Q → S₁)
    (proj₁ : S₁ → V₁) (proj₂ : S₂ → V₂)
    (D₁ D₂ ε : ℝ) : Prop :=
  ∀ (ξ : Config N S₂) (H : RandomHistory N S₁),
    M₁.isTraj H →
    (∀ ω x, H.η ω x 0 = Φ.encCfg ξ x) →
    ∀ (x₂ : Site N) (a : Fin Q) (t₀ : ℝ),
      let x₁ : Site N := x₂ + ((a.1 * M₁.B : ℕ) : Site N)
      let η₂ : H.Ω → History N S₂ := fun ω => Φ.decHist (H.η ω)
      let E₂ : Set H.Ω :=
        { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₂ < t → t ≤ t₀ + D₂ →
              η₂ ω x₂ t ∉ M₂.vacant ∧ proj₂ (η₂ ω x₂ t) = proj₂ (η₂ ω x₂ t₀) }
      let E₁' : Set H.Ω :=
        { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₁ < t → t ≤ t₀ + D₁ →
              H.η ω x₁ t ∉ M₁.vacant ∧
              proj₁ (H.η ω x₁ t) = proj₁ (ϕ_enc (η₂ ω x₂ t) a) }
      (H.μ (E₂ \ E₁')).toReal ≤ ε

/-- Window stability of a top-level finite medium `M` at initial configuration `ξ`: on every
time window `[j * D, (j + 1) * D]` (`j : ℕ`), the probability that site `x` deviates from its
initial `proj`-field value or becomes vacant during `[j * D, (j + 1) * D]` is at most `ε_top`. -/
def FiniteMedium.WindowStable {N : ℕ} {S V : Type*} (M : FiniteMedium N S)
    (proj : S → V) (ξ : Config N S) (ε_top D : ℝ) : Prop :=
  ∀ (H : RandomHistory N S),
    M.isTraj H →
    (∀ ω x, H.η ω x 0 = ξ x) →
    ∀ (x : Site N) (j : ℕ),
      (H.μ { ω | ∃ t : ℝ, (j : ℝ) * D ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * D ∧
        (H.η ω x t ∈ M.vacant ∨ proj (H.η ω x t) ≠ proj (ξ x)) }).toReal ≤ ε_top

/-- A finite-depth (`L`-level) amplifier hierarchy on finite space `Site N`, modeling the
truncation of Gács's infinite amplifier hierarchy at the highest level `L` whose cell body fits
inside `ℤ_N`. -/
structure FiniteAmplifierSystem (N L : ℕ) where
  S : Fin (L + 1) → Type
  V : Fin (L + 1) → Type
  Q : Fin L → ℕ
  hQ : ∀ k, 1 ≤ Q k
  M : ∀ k, FiniteMedium N (S k)
  proj : ∀ k, S k → V k
  Φ : ∀ k : Fin L, FiniteGeneralSimulation (M k.castSucc) (M k.succ)
  ϕ_enc : ∀ k : Fin L, S k.succ → Fin (Q k) → S k.castSucc
  agg_eq : ∀ (k : Fin L) (u v : S k.succ),
    proj k.succ u = proj k.succ v →
    ∀ a : Fin (Q k), proj k.castSucc (ϕ_enc k u a) = proj k.castSucc (ϕ_enc k v a)
  D : Fin (L + 1) → ℝ
  epsTop : ℝ
  eps'' : Fin L → ℝ
  D_pos : ∀ k, 0 < D k
  D_mono : ∀ k : Fin L, D k.castSucc ≤ D k.succ
  epsTop_nonneg : 0 ≤ epsTop
  eps''_nonneg : ∀ k, 0 ≤ eps'' k
  trickle : ∀ k : Fin L, (Φ k).HasTrickleDown (ϕ_enc k) (proj k.castSucc) (proj k.succ)
    (D k.castSucc) (D k.succ) (eps'' k)

namespace FiniteAmplifierSystem

/-- Decoded level-`k` sample history for `k ≤ L`. -/
def levelEta {N L : ℕ} (A : FiniteAmplifierSystem N L) (H : RandomHistory N (A.S 0)) :
    ∀ (k : ℕ) (hk : k ≤ L), H.Ω → History N (A.S ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => H.η
  | k + 1, hk =>
    fun ω => (A.Φ ⟨k, by omega⟩).decHist (A.levelEta H k (by omega) ω)

/-- Decoded level-`k` random history sharing `(H.Ω, H.μ)`. -/
def levelHist {N L : ℕ} (A : FiniteAmplifierSystem N L) (H : RandomHistory N (A.S 0))
    (k : ℕ) (hk : k ≤ L) : RandomHistory N (A.S ⟨k, Nat.lt_succ_of_le hk⟩) :=
  ⟨H.Ω, H.μ, A.levelEta H k hk⟩

theorem levelHist_isTraj {N L : ℕ} (A : FiniteAmplifierSystem N L)
    (ξ : ∀ k : Fin (L + 1), Config N (A.S k))
    (hξ_compat : ∀ k : Fin L, (A.Φ k).encCfg (ξ k.succ) = ξ k.castSucc)
    (H : RandomHistory N (A.S 0))
    (hH : (A.M 0).isTraj H)
    (hH0 : ∀ ω x, H.η ω x 0 = ξ 0 x) :
    ∀ (k : ℕ) (hk : k ≤ L),
      (A.M ⟨k, Nat.lt_succ_of_le hk⟩).isTraj (A.levelHist H k hk) ∧
      (∀ ω x, A.levelEta H k hk ω x 0 = ξ ⟨k, Nat.lt_succ_of_le hk⟩ x) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hH, hH0⟩
  | succ k ih =>
    intro hk
    have hk' : k ≤ L := by omega
    have hprev := ih hk'
    have hinit : ∀ ω x, (A.levelHist H k hk').η ω x 0 =
        (A.Φ ⟨k, by omega⟩).encCfg (ξ ⟨k + 1, Nat.lt_succ_of_le hk⟩) x := by
      intro ω x
      have hc := hξ_compat ⟨k, by omega⟩
      exact (hprev.2 ω x).trans (congrFun hc.symm x)
    exact (A.Φ ⟨k, by omega⟩).sim_traj (ξ ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (A.levelHist H k hk') hprev.1 hinit

/-- **Finite-Space Amplifier Storage Error Bound (finite-space counterpart of Section 5.3):**
On finite space `Site N` with an `L`-level amplifier whose top level `L` is window-stable with
parameters `(ε_L, D_L)`, for ANY trajectory `H` starting at `ξ_0` and ANY time `t₀ ≥ 0`,
letting `m = ⌊t₀ / D_L⌋₊ + 2` (so `[0, t₀ + D_L] ⊆ ⋃_{j < m} [j * D_L, (j+1) * D_L]`),
the probability of forgetting the initial `F^0` field at `(x_0, t₀)` is bounded by
`(⌊t₀ / D_L⌋₊ + 2) * ε_L + ∑_{k < L} ε''_k`.
When `ε_L ≤ ε^{h₀(N, c₂)}` and `D_L ≥ 1`, this yields the `O(ε) + O(t₀) * ε^{h₀(N, c₂)}`
finite-space reliability law of Theorems 3.1, 3.3, and 6.1. -/
theorem finite_storage_error_bound {N L : ℕ} (A : FiniteAmplifierSystem N L)
    (ξ : ∀ k : Fin (L + 1), Config N (A.S k))
    (hξ_compat : ∀ k : Fin L, (A.Φ k).encCfg (ξ k.succ) = ξ k.castSucc)
    (hTopStable : (A.M (Fin.last L)).WindowStable (A.proj (Fin.last L)) (ξ (Fin.last L))
      A.epsTop (A.D (Fin.last L)))
    (x : Fin (L + 1) → Site N) (a : ∀ k : Fin L, Fin (A.Q k))
    (hx_rel : ∀ k : Fin L,
      x k.castSucc = x k.succ + (((a k).1 * (A.M k.castSucc).B : ℕ) : Site N))
    (hξ_code : ∀ k : Fin L,
      A.proj k.castSucc (ξ k.castSucc (x k.castSucc)) =
        A.proj k.castSucc (A.ϕ_enc k (ξ k.succ (x k.succ)) (a k)))
    (H : RandomHistory N (A.S 0))
    (hH : (A.M 0).isTraj H)
    (hH0 : ∀ ω z, H.η ω z 0 = ξ 0 z)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) :
    (H.μ { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
               A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) }).toReal
      ≤ ((Nat.floor (t₀ / A.D (Fin.last L)) + 2 : ℕ) : ℝ) * A.epsTop +
          ∑ k : Fin L, A.eps'' k := by
  have hTraj := A.levelHist_isTraj ξ hξ_compat H hH hH0
  -- Level-`k` good event `E k` over `[0, ∞) ∩ (t₀ - D_k, t₀ + D_k]`.
  let E : ∀ k : Fin (L + 1), Set H.Ω := fun k =>
    { ω | ∀ t : ℝ, 0 ≤ t → t₀ - A.D k < t → t ≤ t₀ + A.D k →
          A.levelEta H k.1 (Nat.le_of_lt_succ k.2) ω (x k) t ∉ (A.M k).vacant ∧
          A.proj k (A.levelEta H k.1 (Nat.le_of_lt_succ k.2) ω (x k) t) =
            A.proj k (ξ k (x k)) }
  -- Step 1: Bad event at `(x 0, t₀)` is contained in `(E 0)ᶜ`.
  have hbad_sub :
      { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
            A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) } ⊆ (E 0)ᶜ := by
    intro ω hω hE0
    have hD0 : 0 < A.D 0 := A.D_pos 0
    have hspec := hE0 t₀ ht₀ (by linarith) (by linarith)
    rcases hω with hvac | hne
    · exact hspec.1 hvac
    · exact hne hspec.2
  -- Step 2: Telescoping `(E 0)ᶜ ⊆ (E (last L))ᶜ ∪ ⋃_{k : Fin L} (E k.succ \ E k.castSucc)`.
  have htelescope :
      (E 0)ᶜ ⊆ (E (Fin.last L))ᶜ ∪ ⋃ k : Fin L, (E k.succ \ E k.castSucc) := by
    intro ω hω0
    by_cases hEL : ω ∈ E (Fin.last L)
    · right
      have hex : ∀ m (hm : m ≤ L), ω ∈ E ⟨m, Nat.lt_succ_of_le hm⟩ →
          ∃ k : Fin L, ω ∈ E k.succ ∧ ω ∉ E k.castSucc := by
        intro m
        induction m with
        | zero => intro _ h0; exact absurd h0 hω0
        | succ m ih =>
          intro hm hEm1
          by_cases hEm : ω ∈ E ⟨m, by omega⟩
          · exact ih (by omega) hEm
          · exact ⟨⟨m, by omega⟩, hEm1, hEm⟩
      rcases hex L (le_refl L) hEL with ⟨k, h1, h2⟩
      exact Set.mem_iUnion.mpr ⟨k, h1, h2⟩
    · exact Or.inl hEL
  -- Step 3: Bound `μ((E (last L))ᶜ)` by union bound over `m = ⌊t₀ / D_L⌋₊ + 2` top-level windows.
  set DL := A.D (Fin.last L)
  have hDL_pos : 0 < DL := A.D_pos (Fin.last L)
  set mWin : ℕ := Nat.floor (t₀ / DL) + 2
  let W : ℕ → Set H.Ω := fun j =>
    { ω | ∃ t : ℝ, (j : ℝ) * DL ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * DL ∧
      (A.levelEta H L (le_refl L) ω (x (Fin.last L)) t ∈ (A.M (Fin.last L)).vacant ∨
       A.proj (Fin.last L) (A.levelEta H L (le_refl L) ω (x (Fin.last L)) t) ≠
         A.proj (Fin.last L) (ξ (Fin.last L) (x (Fin.last L)))) }
  have hEL_sub : (E (Fin.last L))ᶜ ⊆ ⋃ j ∈ Finset.range mWin, W j := by
    intro ω hω
    simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_forall] at hω
    rcases hω with ⟨t, ht0, _, ht_hi, hbad⟩
    have hbad' : A.levelEta H L (le_refl L) ω (x (Fin.last L)) t ∈ (A.M (Fin.last L)).vacant ∨
        A.proj (Fin.last L) (A.levelEta H L (le_refl L) ω (x (Fin.last L)) t) ≠
          A.proj (Fin.last L) (ξ (Fin.last L) (x (Fin.last L))) := by
      by_contra h
      push Not at h
      exact hbad h
    set j : ℕ := Nat.floor (t / DL)
    have ht_div_nonneg : 0 ≤ t / DL := div_nonneg ht0 hDL_pos.le
    have hj_lo : (j : ℝ) * DL ≤ t := by
      have h1 : (j : ℝ) ≤ t / DL := Nat.floor_le ht_div_nonneg
      exact (le_div_iff₀ hDL_pos).mp h1
    have hj_hi : t ≤ ((j + 1 : ℕ) : ℝ) * DL := by
      have h1 : t / DL < (j : ℝ) + 1 := Nat.lt_floor_add_one (t / DL)
      have h2 : t < ((j : ℝ) + 1) * DL := (div_lt_iff₀ hDL_pos).mp h1
      push_cast; linarith
    have hj_lt : j < mWin := by
      have hdiv_le : t / DL ≤ t₀ / DL + 1 := by
        rw [div_le_iff₀ hDL_pos]
        have : (t₀ / DL + 1) * DL = t₀ + DL := by field_simp
        linarith
      have hfl : (j : ℝ) ≤ t₀ / DL + 1 := (Nat.floor_le ht_div_nonneg).trans hdiv_le
      have hlt_real : (j : ℝ) < (Nat.floor (t₀ / DL) : ℝ) + 2 := by
        have := Nat.lt_floor_add_one (t₀ / DL)
        linarith
      have : (j : ℝ) < (mWin : ℝ) := by dsimp [mWin]; push_cast; linarith
      exact_mod_cast this
    exact Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ⟨t, hj_lo, hj_hi, hbad'⟩
  have hW_bound : ∀ j : ℕ, (H.μ (W j)).toReal ≤ A.epsTop := fun j =>
    hTopStable (A.levelHist H L (le_refl L)) (hTraj L (le_refl L)).1
      (hTraj L (le_refl L)).2 (x (Fin.last L)) j
  have hEL_bound : (H.μ (E (Fin.last L))ᶜ).toReal ≤ (mWin : ℝ) * A.epsTop := by
    have hμ : H.μ (E (Fin.last L))ᶜ ≤ ∑ j ∈ Finset.range mWin, H.μ (W j) :=
      (measure_mono hEL_sub).trans (measure_biUnion_finset_le _ _)
    have hfin : (∑ j ∈ Finset.range mWin, H.μ (W j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
    have hr := ENNReal.toReal_mono hfin hμ
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hr
    calc (H.μ (E (Fin.last L))ᶜ).toReal
        ≤ ∑ j ∈ Finset.range mWin, (H.μ (W j)).toReal := hr
      _ ≤ ∑ _j ∈ Finset.range mWin, A.epsTop := Finset.sum_le_sum fun j _ => hW_bound j
      _ = (mWin : ℝ) * A.epsTop := by simp
  -- Step 4: Bound each trickle-down step `μ(E k.succ \ E k.castSucc) ≤ ε'' k`.
  have hstep_bound : ∀ k : Fin L, (H.μ (E k.succ \ E k.castSucc)).toReal ≤ A.eps'' k := by
    intro k
    have hk_le : k.1 ≤ L := by omega
    have hinit : ∀ ω z, (A.levelHist H k.1 hk_le).η ω z 0 = (A.Φ k).encCfg (ξ k.succ) z := by
      intro ω z
      rw [hξ_compat k]
      exact (hTraj k.1 hk_le).2 ω z
    have htd := A.trickle k (ξ k.succ) (A.levelHist H k.1 hk_le) (hTraj k.1 hk_le).1 hinit
      (x k.succ) (a k) t₀
    let η₂ : H.Ω → History N (A.S k.succ) := fun ω => (A.Φ k).decHist (A.levelEta H k.1 hk_le ω)
    let E₂ : Set H.Ω :=
      { ω | ∀ t : ℝ, 0 ≤ t → t₀ - A.D k.succ < t → t ≤ t₀ + A.D k.succ →
            η₂ ω (x k.succ) t ∉ (A.M k.succ).vacant ∧
            A.proj k.succ (η₂ ω (x k.succ) t) = A.proj k.succ (η₂ ω (x k.succ) t₀) }
    let E₁' : Set H.Ω :=
      { ω | ∀ t : ℝ, 0 ≤ t → t₀ - A.D k.castSucc < t → t ≤ t₀ + A.D k.castSucc →
            A.levelEta H k.1 hk_le ω (x k.succ + (((a k).1 * (A.M k.castSucc).B : ℕ) : Site N)) t
              ∉ (A.M k.castSucc).vacant ∧
            A.proj k.castSucc
                (A.levelEta H k.1 hk_le ω
                  (x k.succ + (((a k).1 * (A.M k.castSucc).B : ℕ) : Site N)) t) =
              A.proj k.castSucc (A.ϕ_enc k (η₂ ω (x k.succ) t) (a k)) }
    have hsub : E k.succ \ E k.castSucc ⊆ E₂ \ E₁' := by
      rintro ω ⟨hEk1, hnotEk⟩
      have hDk1 : 0 < A.D k.succ := A.D_pos k.succ
      have hEk1_t0 := hEk1 t₀ ht₀ (by linarith) (by linarith)
      refine ⟨?_, ?_⟩
      · intro t ht0 ht1 ht2
        have ht := hEk1 t ht0 ht1 ht2
        exact ⟨ht.1, ht.2.trans hEk1_t0.2.symm⟩
      · intro hE1'
        apply hnotEk
        intro t ht0 ht1 ht2
        have h1 := hE1' t ht0 ht1 ht2
        rw [← hx_rel k] at h1
        have hDmono : A.D k.castSucc ≤ A.D k.succ := A.D_mono k
        have hk1t := hEk1 t ht0 (by linarith) (by linarith)
        have hagg : A.proj k.castSucc (A.ϕ_enc k (η₂ ω (x k.succ) t) (a k)) =
            A.proj k.castSucc (A.ϕ_enc k (ξ k.succ (x k.succ)) (a k)) :=
          A.agg_eq k _ _ hk1t.2 (a k)
        exact ⟨h1.1, h1.2.trans (hagg.trans (hξ_code k).symm)⟩
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans htd
  -- Step 5: Combine via union bound.
  have hμ_le : H.μ { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
        A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) }
      ≤ H.μ (E (Fin.last L))ᶜ + ∑ k : Fin L, H.μ (E k.succ \ E k.castSucc) := by
    calc H.μ { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
            A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) }
        ≤ H.μ (E 0)ᶜ := measure_mono hbad_sub
      _ ≤ H.μ ((E (Fin.last L))ᶜ ∪ ⋃ k : Fin L, (E k.succ \ E k.castSucc)) :=
          measure_mono htelescope
      _ ≤ H.μ (E (Fin.last L))ᶜ + H.μ (⋃ k : Fin L, (E k.succ \ E k.castSucc)) :=
          measure_union_le _ _
      _ ≤ H.μ (E (Fin.last L))ᶜ + ∑ k : Fin L, H.μ (E k.succ \ E k.castSucc) := by
          gcongr
          exact (measure_iUnion_le _).trans (by rw [tsum_fintype])
  have hsum_fin : (∑ k : Fin L, H.μ (E k.succ \ E k.castSucc)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hrhs_fin : H.μ (E (Fin.last L))ᶜ + ∑ k : Fin L, H.μ (E k.succ \ E k.castSucc) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hsum_fin⟩
  have hreal := ENNReal.toReal_mono hrhs_fin hμ_le
  rw [ENNReal.toReal_add (measure_ne_top _ _) hsum_fin,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hreal
  have hsum_le : ∑ k : Fin L, (H.μ (E k.succ \ E k.castSucc)).toReal ≤ ∑ k : Fin L, A.eps'' k :=
    Finset.sum_le_sum fun k _ => hstep_bound k
  linarith

end FiniteAmplifierSystem

end Gacs.Sec06
