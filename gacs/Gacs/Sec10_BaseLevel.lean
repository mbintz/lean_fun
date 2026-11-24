import Gacs.Sec07_Media
import Gacs.Sec08_Synchronization
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Mathlib.Tactic

/-!
# Section 10 Base Level (`k = 1`) and Canonical-Simulation Bridge

Bridges `Gacs.Sec07_Media`, `Gacs.Sec08_Synchronization`, `Gacs.Sec10_RobustMedia`, and
`Gacs.Sec11_Parameters`, establishing the end-to-end base level (`k = 1`) of Gács's hierarchy:

1. **Strong-Trajectory → Disjoint-Rectangle Product Bridge:**
   - Converts `Sec10.STRect` rectangles and `Sec10.pastSigmaLT` into `Sec07.SpaceTimeRect` and
     `Sec07.Filtration.strictPast` (`stRectToSec07`, `pastSigmaLT_le_strictPast`).
   - Proves the `ℝ`-valued disjoint-rectangle product bound, general sum-of-products /
     union-of-causes product bound (`IsStrongTrajectory.prob_iInter_causes_le`,
     `IsStrongTrajectory.prob_iInter_three_causes_le` for `Sec21` Lemma 21.14's
     `G_j = F₁_j ∪ F₂_j ∪ F₃_j`), `CanonicalSimMap` pushforward
     (`CanonicalSimMap.prob_iInter_causes_le`), and a reusable `Sec10.HasRestorationProperty`
     criterion (`hasRestorationProperty_of_strongTrajectory`).
2. **Base-Level Robust State Space (`BaseRobustState D`, `baseRobustSpec`, `baseRobustMedium`):**
   - Extends `Sec07.DetRandState D` with a causal bad bit and distinguished `vac` state
     (Example 10.17, p. 106), proving Conditions 10.9 (Time Marking), 10.10 (Latent cells),
     and 10.11 (Cling to Life) unconditionally for every time-marking `Tr`.
3. **Discrete-Time Base Level (`k = 1`):**
   - Proves that every measurable `ε`-perturbed discrete-time CA (`Sec02.IsPerturbedCATrajectory`)
     with time-marking `Tr` realizes `Sec10.RobustMedium` (`Rob(Tr, 1, 1, 1, 2*ε, 1/2)`), and
     with fair or `ε'`-biased coins realizes `Rob(Tr, 1, 1, 1, 2*ε, ε')` (including `ε' = 0`
     for fair coins), genuinely discharging both `HasRestorationProperty` (Condition 10.4) and
     `HasComputationProperty` (Conditions 10.16(a)–(f)).
4. **Continuous-Time Base Level (`k = 1`):**
   - Proves that every adapted right-continuous locally finite strong trajectory of
     `Sec07.primVarMedium Tr 1 T_lo₁ T_hi₁ ε` realizes `Sec10.RobustMedium`
     (`Rob(Tr, 1, T_lo₁ / 2, T_hi₁ + δ, C * ε, 3 * ε)`), discharging `HasRestorationProperty`
     and `HasComputationProperty` (`Cond_10_16_a` via rational approximation `q_N ↓ a_i` and
     3-cause union bound, `Cond_10_16_b–f` deterministically on every sample path).
   - Connects `Sec07.theorem_7_3_perturbed` directly to `Sec10.RobustMedium`, showing that
     for every time-marking `Tr` and every `ε_rob > 0`, a noisy 1D continuous-time rate matrix
     `R₀` and all sufficiently small `ε'`-perturbations `R` of `R₀` realize
     `Rob(Tr, 1, 1/4, 9/8, ε_rob, ε_rob)` (and feed directly into `Sec10.lemma_10_5_restoration_preservation`
     and `Sec11.Params`).
-/

namespace Gacs.Sec10Base

open scoped ENNReal BigOperators
open MeasureTheory Filter Gacs Gacs.Sec04 Gacs.Sec07 Gacs.Sec10

/-! ### Part 1: Strong-Trajectory → Disjoint-Rectangle Product & Restoration Bridge -/

/-- Convert a `Sec10.STRect` (`[xLo, xHi) × (tLo, tHi]` in `ℝ × ℝ`) to a `Sec07.SpaceTimeRect`
with the same four bounds. -/
def stRectToSec07 (R : Sec10.STRect) : Sec07.SpaceTimeRect where
  xLo := R.xLo
  xHi := R.xHi
  tLo := R.tLo
  tHi := R.tHi

theorem mem_stRectToSec07_iff (R : Sec10.STRect) (x : ℤ) (t : ℝ) :
    (x, t) ∈ (stRectToSec07 R).toSet ↔ ((x : ℝ), t) ∈ R.toSet := by
  simp [stRectToSec07, Sec07.SpaceTimeRect.toSet, Sec10.STRect.mem_toSet, and_assoc]

theorem disjoint_stRectToSec07_of_disjoint {R₁ R₂ : Sec10.STRect}
    (h : Disjoint R₁.toSet R₂.toSet) :
    Disjoint (stRectToSec07 R₁).toSet (stRectToSec07 R₂).toSet := by
  rw [Set.disjoint_left] at h ⊢
  intro ⟨x, t⟩ h1 h2
  rw [mem_stRectToSec07_iff] at h1 h2
  exact h h1 h2

theorem timeProj_ge_of_tLo_ge {R : Sec10.STRect} {u : ℝ} (hu : u ≤ R.tLo)
    {t : ℝ} (ht : t ∈ (stRectToSec07 R).timeProj) : u ≤ t := by
  rcases ht with ⟨x, hx⟩
  rw [mem_stRectToSec07_iff, Sec10.STRect.mem_toSet] at hx
  exact le_trans hu (le_of_lt hx.2.1)

private theorem prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hg0 : 0 ≤ g a := le_trans ha0 hag
    exact mul_le_mul hag hsg hs0 hg0

/-- Standard adaptedness of a filtered continuous-time random history: for every `x : ℤ`,
`t ≥ 0`, and `s : S`, the cylinder event `{ω | η ω x t = s}` is `ℱ_t`-measurable. -/
def IsAdaptedHistory {S : Type*} (FH : FilteredHistory S) : Prop :=
  ∀ (x : ℤ) (t : ℝ) (s : S), 0 ≤ t →
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | FH.H.η ω x t = s }

/-- Under `IsAdaptedHistory FH`, the canonical strict-past σ-algebra `Sec10.pastSigmaLT FH.H u`
is contained in `FH.ℱ.strictPast u`. -/
theorem pastSigmaLT_le_strictPast {S : Type*} {FH : FilteredHistory S}
    (hAd : IsAdaptedHistory FH) (u : ℝ) :
    Sec10.pastSigmaLT FH.H u ≤ FH.ℱ.strictPast u := by
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨x, t, s, ht0, htu, rfl⟩
  have hle : FH.ℱ.sigma t ≤ FH.ℱ.strictPast u := by
    unfold Filtration.strictPast
    exact le_iSup (f := fun t' : { r : ℝ // r < u } => FH.ℱ.sigma t'.1) ⟨t, htu⟩
  exact hle _ (hAd x t s ht0)

/-- Probability (`ℝ`-valued) disjoint-rectangle product bound directly from
`Sec07.ConstraintMedium.IsTrajectory`. -/
theorem isTrajectory_prob_iInter_le {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hT : M.IsTrajectory FH)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (α : Fin L → M.CondType) (V : Fin L → SpaceTimeRect)
    (hdisj : Pairwise fun i j => Disjoint (V i).toSet (V j).toSet)
    (htime : ∀ i t, t ∈ (V i).timeProj → u ≤ t)
    {E : Set FH.H.Ω} (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    (FH.H.μ (E ∩ ⋂ i : Fin L, { ω | M.g (α i) (V i) (FH.H.η ω) })).toReal ≤
      (FH.H.μ E).toReal * ∏ i : Fin L, M.b (α i) := by
  have htr := hT u hu0 α V hdisj htime E hE
  let S_inter : Set FH.H.Ω := ⋂ i : Fin L, { ω | M.g (α i) (V i) (FH.H.η ω) }
  have hS_meas : MeasurableSet S_inter :=
    MeasurableSet.iInter fun i => hM (α i) (V i)
  have hind : (fun ω => ∏ i : Fin L, M.gInd (α i) (V i) (FH.H.η ω)) =
      S_inter.indicator (1 : FH.H.Ω → ℝ≥0∞) := by
    funext ω
    by_cases hω : ω ∈ S_inter
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : M.g (α i) (V i) (FH.H.η ω) := Set.mem_iInter.mp hω i
      simp [ConstraintMedium.gInd, hi]
    · rw [Set.indicator_of_notMem hω]
      simp only [S_inter, Set.mem_iInter, Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ConstraintMedium.gInd, hi])
  rw [hind, lintegral_indicator_one hS_meas, Measure.restrict_apply hS_meas, Set.inter_comm] at htr
  have hprod_eq : (∏ i : Fin L, M.bENN (α i)) = ENNReal.ofReal (∏ i : Fin L, M.b (α i)) := by
    simp only [ConstraintMedium.bENN]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => M.b_nonneg (α i))]
  rw [hprod_eq] at htr
  have hne_top : FH.H.μ E * ENNReal.ofReal (∏ i : Fin L, M.b (α i)) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top FH.H.μ E) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne_top htr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => M.b_nonneg (α i))] at hreal
  exact hreal

/-- Probability (`ℝ`-valued) disjoint-rectangle product bound from
`Sec07.ConstraintMedium.IsStrongTrajectory`. -/
theorem isStrongTrajectory_prob_iInter_le {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (α : Fin L → M.CondType) (V : Fin L → SpaceTimeRect)
    (hdisj : Pairwise fun i j => Disjoint (V i).toSet (V j).toSet)
    (htime : ∀ i t, t ∈ (V i).timeProj → u ≤ t)
    {E : Set FH.H.Ω} (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    (FH.H.μ (E ∩ ⋂ i : Fin L, { ω | M.g (α i) (V i) (FH.H.η ω) })).toReal ≤
      (FH.H.μ E).toReal * ∏ i : Fin L, M.b (α i) :=
  isTrajectory_prob_iInter_le hM (hS.toIsTrajectory hM) hu0 α V hdisj htime hE

/-- **General Union-of-Causes Disjoint-Rectangle Product Bound (for `Sec10` Lemma 10.5 and
`Sec21` Lemma 21.14):**
Suppose `W : Fin L → SpaceTimeRect` are pairwise disjoint outer rectangles lying above `u ≥ 0`,
and each target event `G l` is covered by a finite union over `c : Fin (m l)` of conjunctions of
`k l c` pairwise disjoint sub-conditions `(α l c r, V l c r)` contained in `W l`. Then for any
`E ∈ FH.ℱ.strictPast u`:
`P(E ∩ ⋂_l G_l) ≤ P(E) * ∏_l (∑_c ∏_r b(α l c r))`. -/
theorem isTrajectory_prob_iInter_causes_le {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hT : M.IsTrajectory FH)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (W : Fin L → SpaceTimeRect)
    (hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet)
    (hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t)
    (G : Fin L → Set FH.H.Ω)
    (m : Fin L → ℕ)
    (k : ∀ l : Fin L, Fin (m l) → ℕ)
    (α : ∀ (l : Fin L) (c : Fin (m l)), Fin (k l c) → M.CondType)
    (V : ∀ (l : Fin L) (c : Fin (m l)), Fin (k l c) → SpaceTimeRect)
    (hV_sub : ∀ l c r, (V l c r).toSet ⊆ (W l).toSet)
    (hV_disj : ∀ l c, Pairwise fun r₁ r₂ => Disjoint (V l c r₁).toSet (V l c r₂).toSet)
    (hG_cov : ∀ l ω, ω ∈ G l → ∃ c : Fin (m l), ∀ r : Fin (k l c), M.g (α l c r) (V l c r) (FH.H.η ω))
    {E : Set FH.H.Ω} (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    (FH.H.μ (E ∩ ⋂ l : Fin L, G l)).toReal ≤
      (FH.H.μ E).toReal * ∏ l : Fin L, (∑ c : Fin (m l), ∏ r : Fin (k l c), M.b (α l c r)) := by
  classical
  let Choice := ∀ l : Fin L, Fin (m l)
  let branch : Choice → Set FH.H.Ω := fun f =>
    E ∩ ⋂ l : Fin L, ⋂ r : Fin (k l (f l)), { ω | M.g (α l (f l) r) (V l (f l) r) (FH.H.η ω) }
  have hsub : (E ∩ ⋂ l : Fin L, G l) ⊆ ⋃ f : Choice, branch f := by
    intro ω ⟨hωE, hωG⟩
    have hex : ∀ l : Fin L, ∃ c : Fin (m l), ∀ r : Fin (k l c), M.g (α l c r) (V l c r) (FH.H.η ω) :=
      fun l => hG_cov l ω (Set.mem_iInter.mp hωG l)
    choose f hf using hex
    exact Set.mem_iUnion.mpr ⟨f, hωE, Set.mem_iInter.mpr fun l => Set.mem_iInter.mpr fun r => hf l r⟩
  have hbranch_le : ∀ f : Choice,
      (FH.H.μ (branch f)).toReal ≤
        (FH.H.μ E).toReal * ∏ l : Fin L, ∏ r : Fin (k l (f l)), M.b (α l (f l) r) := by
    intro f
    let Idx := Σ l : Fin L, Fin (k l (f l))
    let eqv : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let α' : Fin (Fintype.card Idx) → M.CondType := fun q =>
      let p := eqv.symm q; α p.1 (f p.1) p.2
    let V' : Fin (Fintype.card Idx) → SpaceTimeRect := fun q =>
      let p := eqv.symm q; V p.1 (f p.1) p.2
    have hdisj' : Pairwise fun q₁ q₂ => Disjoint (V' q₁).toSet (V' q₂).toSet := by
      intro q₁ q₂ hne
      generalize h1 : eqv.symm q₁ = p₁
      generalize h2 : eqv.symm q₂ = p₂
      have hne' : p₁ ≠ p₂ := fun h => hne (eqv.symm.injective (h1.trans (h.trans h2.symm)))
      dsimp only [V']
      rw [h1, h2]
      clear h1 h2
      rcases p₁ with ⟨l₁, r₁⟩
      rcases p₂ with ⟨l₂, r₂⟩
      by_cases hl : l₁ = l₂
      · subst hl
        have hr_ne : r₁ ≠ r₂ := fun hr => hne' (by rw [hr])
        exact hV_disj l₁ (f l₁) hr_ne
      · exact (hW_disj hl).mono (hV_sub l₁ (f l₁) r₁) (hV_sub l₂ (f l₂) r₂)
    have htime' : ∀ q t, t ∈ (V' q).timeProj → u ≤ t := by
      intro q t ht
      rcases ht with ⟨x, hx⟩
      exact hW_time (eqv.symm q).1 t ⟨x, hV_sub (eqv.symm q).1 (f (eqv.symm q).1) (eqv.symm q).2 hx⟩
    have hbd := isTrajectory_prob_iInter_le hM hT hu0 α' V' hdisj' htime' hE
    have hset_eq : branch f = E ∩ ⋂ q : Fin (Fintype.card Idx), { ω | M.g (α' q) (V' q) (FH.H.η ω) } := by
      ext ω
      simp only [branch, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      constructor
      · intro h q
        exact h (eqv.symm q).1 (eqv.symm q).2
      · intro h l r
        have hq := h (eqv ⟨l, r⟩)
        dsimp only [α', V'] at hq
        rw [Equiv.symm_apply_apply] at hq
        exact hq
    have hprod_eq : (∏ q : Fin (Fintype.card Idx), M.b (α' q)) =
        ∏ l : Fin L, ∏ r : Fin (k l (f l)), M.b (α l (f l) r) := by
      rw [← Fintype.prod_sigma (f := fun p : Idx => M.b (α p.1 (f p.1) p.2))]
      exact Fintype.prod_equiv eqv.symm (fun q => M.b (α' q)) (fun p => M.b (α p.1 (f p.1) p.2))
        (fun _ => rfl)
    rw [hset_eq, ← hprod_eq]
    exact hbd
  have hμ_le : FH.H.μ (E ∩ ⋂ l : Fin L, G l) ≤ ∑ f : Choice, FH.H.μ (branch f) := by
    calc FH.H.μ (E ∩ ⋂ l : Fin L, G l)
        ≤ FH.H.μ (⋃ f : Choice, branch f) := measure_mono hsub
      _ ≤ ∑' f : Choice, FH.H.μ (branch f) := measure_iUnion_le _
      _ = ∑ f : Choice, FH.H.μ (branch f) := tsum_fintype _
  have hsum_ne_top : (∑ f : Choice, FH.H.μ (branch f)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hreal : (FH.H.μ (E ∩ ⋂ l : Fin L, G l)).toReal ≤ ∑ f : Choice, (FH.H.μ (branch f)).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
    rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1
  calc (FH.H.μ (E ∩ ⋂ l : Fin L, G l)).toReal
      ≤ ∑ f : Choice, (FH.H.μ (branch f)).toReal := hreal
    _ ≤ ∑ f : Choice, ((FH.H.μ E).toReal * ∏ l : Fin L, ∏ r : Fin (k l (f l)), M.b (α l (f l) r)) :=
        Finset.sum_le_sum fun f _ => hbranch_le f
    _ = (FH.H.μ E).toReal * ∑ f : Choice, ∏ l : Fin L, ∏ r : Fin (k l (f l)), M.b (α l (f l) r) := by
        rw [Finset.mul_sum]
    _ = (FH.H.μ E).toReal * ∏ l : Fin L, (∑ c : Fin (m l), ∏ r : Fin (k l c), M.b (α l c r)) := by
        congr 1
        exact (Fintype.prod_sum (fun l c => ∏ r : Fin (k l c), M.b (α l c r))).symm

/-- Strong-trajectory version of `isTrajectory_prob_iInter_causes_le`. -/
theorem isStrongTrajectory_prob_iInter_causes_le {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (W : Fin L → SpaceTimeRect)
    (hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet)
    (hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t)
    (G : Fin L → Set FH.H.Ω)
    (m : Fin L → ℕ) (k : ∀ l : Fin L, Fin (m l) → ℕ)
    (α : ∀ (l : Fin L) (c : Fin (m l)), Fin (k l c) → M.CondType)
    (V : ∀ (l : Fin L) (c : Fin (m l)), Fin (k l c) → SpaceTimeRect)
    (hV_sub : ∀ l c r, (V l c r).toSet ⊆ (W l).toSet)
    (hV_disj : ∀ l c, Pairwise fun r₁ r₂ => Disjoint (V l c r₁).toSet (V l c r₂).toSet)
    (hG_cov : ∀ l ω, ω ∈ G l → ∃ c : Fin (m l), ∀ r : Fin (k l c), M.g (α l c r) (V l c r) (FH.H.η ω))
    {E : Set FH.H.Ω} (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    (FH.H.μ (E ∩ ⋂ l : Fin L, G l)).toReal ≤
      (FH.H.μ E).toReal * ∏ l : Fin L, (∑ c : Fin (m l), ∏ r : Fin (k l c), M.b (α l c r)) :=
  isTrajectory_prob_iInter_causes_le hM (hS.toIsTrajectory hM) hu0 W hW_disj hW_time G m k α V
    hV_sub hV_disj hG_cov hE

/-- **Three-Cause Disjoint-Rectangle Product Bound (`Sec21` Lemma 21.14 `G_j = F₁_j ∪ F₂_j ∪ F₃_j`):**
If each `G l` is contained in a union `F 0 l ∪ F 1 l ∪ F 2 l` of three cause families inside
pairwise disjoint outer rectangles `W l` above `u`, where cause family `a ∈ Fin 3` has total
sum-of-products bound `≤ p a`, and `p 0 + p 1 + p 2 ≤ σStar`, then
`P(E ∩ ⋂_l G_l) ≤ P(E) * σStar ^ L`. -/
theorem isStrongTrajectory_prob_iInter_three_causes_le {S : Type*} {M : ConstraintMedium S}
    {FH : FilteredHistory S} (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (W : Fin L → SpaceTimeRect)
    (hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet)
    (hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t)
    (G : Fin L → Set FH.H.Ω)
    (F : Fin 3 → Fin L → Set FH.H.Ω)
    (hG_sub : ∀ l, G l ⊆ F 0 l ∪ F 1 l ∪ F 2 l)
    (m : Fin 3 → Fin L → ℕ)
    (k : ∀ (a : Fin 3) (l : Fin L), Fin (m a l) → ℕ)
    (α : ∀ (a : Fin 3) (l : Fin L) (c : Fin (m a l)), Fin (k a l c) → M.CondType)
    (V : ∀ (a : Fin 3) (l : Fin L) (c : Fin (m a l)), Fin (k a l c) → SpaceTimeRect)
    (hV_sub : ∀ a l c r, (V a l c r).toSet ⊆ (W l).toSet)
    (hV_disj : ∀ a l c, Pairwise fun r₁ r₂ => Disjoint (V a l c r₁).toSet (V a l c r₂).toSet)
    (hF_cov : ∀ a l ω, ω ∈ F a l →
      ∃ c : Fin (m a l), ∀ r : Fin (k a l c), M.g (α a l c r) (V a l c r) (FH.H.η ω))
    (p : Fin 3 → ℝ) (σStar : ℝ)
    (hp_bd : ∀ a l, (∑ c : Fin (m a l), ∏ r : Fin (k a l c), M.b (α a l c r)) ≤ p a)
    (hsum_le : p 0 + p 1 + p 2 ≤ σStar)
    {E : Set FH.H.Ω} (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    (FH.H.μ (E ∩ ⋂ l : Fin L, G l)).toReal ≤ (FH.H.μ E).toReal * σStar ^ L := by
  classical
  -- Flatten the 3 cause families `(a : Fin 3, c : Fin (m a l))` into a single `Fin (mTot l)`.
  let CType (l : Fin L) := Σ a : Fin 3, Fin (m a l)
  let eqv (l : Fin L) : CType l ≃ Fin (Fintype.card (CType l)) := Fintype.equivFin (CType l)
  let mTot : Fin L → ℕ := fun l => Fintype.card (CType l)
  let kTot : ∀ l, Fin (mTot l) → ℕ := fun l idx =>
    let p := (eqv l).symm idx; k p.1 l p.2
  let αTot : ∀ l (idx : Fin (mTot l)), Fin (kTot l idx) → M.CondType := fun l idx r =>
    let p := (eqv l).symm idx; α p.1 l p.2 r
  let VTot : ∀ l (idx : Fin (mTot l)), Fin (kTot l idx) → SpaceTimeRect := fun l idx r =>
    let p := (eqv l).symm idx; V p.1 l p.2 r
  have hcov : ∀ l ω, ω ∈ G l →
      ∃ idx : Fin (mTot l), ∀ r : Fin (kTot l idx), M.g (αTot l idx r) (VTot l idx r) (FH.H.η ω) := by
    intro l ω hω
    have hmem := hG_sub l hω
    have h3 : ∃ a : Fin 3, ω ∈ F a l := by
      rcases hmem with (h0 | h1) | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    rcases h3 with ⟨a, ha⟩
    obtain ⟨c, hc⟩ := hF_cov a l ω ha
    refine ⟨eqv l ⟨a, c⟩, fun r => ?_⟩
    dsimp only [αTot, VTot, kTot] at r ⊢
    generalize hp : (eqv l).symm (eqv l ⟨a, c⟩) = q at r ⊢
    rw [Equiv.symm_apply_apply] at hp
    subst hp
    exact hc r
  have hmain := isStrongTrajectory_prob_iInter_causes_le hM hS hu0 W hW_disj hW_time G mTot kTot
    αTot VTot (fun l idx r => hV_sub _ l _ r) (fun l idx => hV_disj _ l _) hcov hE
  have hper_l : ∀ l : Fin L,
      0 ≤ (∑ idx : Fin (mTot l), ∏ r : Fin (kTot l idx), M.b (αTot l idx r)) ∧
      (∑ idx : Fin (mTot l), ∏ r : Fin (kTot l idx), M.b (αTot l idx r)) ≤ σStar := by
    intro l
    have hnn : 0 ≤ ∑ idx : Fin (mTot l), ∏ r : Fin (kTot l idx), M.b (αTot l idx r) :=
      Finset.sum_nonneg fun idx _ => Finset.prod_nonneg fun r _ => M.b_nonneg _
    have heq : (∑ idx : Fin (mTot l), ∏ r : Fin (kTot l idx), M.b (αTot l idx r)) =
        ∑ a : Fin 3, ∑ c : Fin (m a l), ∏ r : Fin (k a l c), M.b (α a l c r) := by
      rw [← Fintype.sum_sigma (f := fun p : CType l => ∏ r : Fin (k p.1 l p.2), M.b (α p.1 l p.2 r))]
      exact Fintype.sum_equiv (eqv l).symm _ _ (fun _ => rfl)
    refine ⟨hnn, ?_⟩
    rw [heq, Fin.sum_univ_three]
    linarith [hp_bd 0 l, hp_bd 1 l, hp_bd 2 l]
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  calc ∏ l : Fin L, (∑ idx : Fin (mTot l), ∏ r : Fin (kTot l idx), M.b (αTot l idx r))
      ≤ ∏ _l : Fin L, σStar :=
        prod_le_prod_nonneg Finset.univ
          (fun l => ∑ idx : Fin (mTot l), ∏ r : Fin (kTot l idx), M.b (αTot l idx r))
          (fun _ => σStar) (fun l _ => (hper_l l).1) (fun l _ => (hper_l l).2)
    _ = σStar ^ L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Canonical-Simulation Pushforward Product Bound (`theorem_7_2` + causes product bound):**
Pushes a strong trajectory through any `Sec07.CanonicalSimMap` and yields the disjoint-rectangle
union-of-causes product bound on the target medium `M'`. -/
theorem canonicalSimMap_prob_iInter_causes_le {S S' : Type*}
    {M : ConstraintMedium S} {M' : ConstraintMedium S'} {FH : FilteredHistory S}
    (Φ : CanonicalSimMap M M' FH)
    (hM : M.EventsMeasurable FH) (hM' : M'.EventsMeasurable (FH.map Φ.map))
    (hS : M.IsStrongTrajectory FH)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (W : Fin L → SpaceTimeRect)
    (hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet)
    (hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t)
    (G : Fin L → Set FH.H.Ω)
    (m : Fin L → ℕ) (k : ∀ l : Fin L, Fin (m l) → ℕ)
    (α : ∀ (l : Fin L) (c : Fin (m l)), Fin (k l c) → M'.CondType)
    (V : ∀ (l : Fin L) (c : Fin (m l)), Fin (k l c) → SpaceTimeRect)
    (hV_sub : ∀ l c r, (V l c r).toSet ⊆ (W l).toSet)
    (hV_disj : ∀ l c, Pairwise fun r₁ r₂ => Disjoint (V l c r₁).toSet (V l c r₂).toSet)
    (hG_cov : ∀ l ω, ω ∈ G l →
      ∃ c : Fin (m l), ∀ r : Fin (k l c), M'.g (α l c r) (V l c r) (Φ.map (FH.H.η ω)))
    {E : Set FH.H.Ω} (hE : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E) :
    (FH.H.μ (E ∩ ⋂ l : Fin L, G l)).toReal ≤
      (FH.H.μ E).toReal * ∏ l : Fin L, (∑ c : Fin (m l), ∏ r : Fin (k l c), M'.b (α l c r)) :=
  isStrongTrajectory_prob_iInter_causes_le hM' (Φ.theorem_7_2 hM hM' hS) hu0 W hW_disj hW_time
    G m k α V hV_sub hV_disj hG_cov hE

/-- **Reusable `Sec10.HasRestorationProperty` criterion from `Sec07.IsStrongTrajectory`:**
If `Φ : History 0 S → History 0 S'` is adapted to `FH.ℱ` (`pastSigmaLT ≤ strictPast`) and for
every restoration center `c` above `0`, `RestorEvent B T (damageSet Bad (Φ η)) c` is covered by a
finite union of single `M`-conditions inside `c + α_W V(B, T)` whose bounds sum to `≤ ε_out`,
then `HasRestorationProperty α_W B T ε_out Bad (FH.map Φ).H` holds. -/
theorem hasRestorationProperty_of_strongTrajectory {S S' : Type*}
    {M : ConstraintMedium S} {FH : FilteredHistory S}
    (hM : M.EventsMeasurable FH) (hS : M.IsStrongTrajectory FH)
    {α_W B T ε_out : ℝ} {Bad : Set S'} (Φ : History 0 S → History 0 S')
    (hFilt : ∀ u : ℝ, 0 ≤ u → Sec10.pastSigmaLT (FH.map Φ).H u ≤ FH.ℱ.strictPast u)
    (hCov : ∀ c : ℝ × ℝ, 0 ≤ (STRect.centered α_W B T c).tLo →
      ∃ (m : ℕ) (α : Fin m → M.CondType) (V : Fin m → SpaceTimeRect),
        (∀ r, (V r).toSet ⊆ (stRectToSec07 (STRect.centered α_W B T c)).toSet) ∧
        (∀ ω, RestorEvent B T (damageSet Bad (Φ (FH.H.η ω))) c →
          ∃ r : Fin m, M.g (α r) (V r) (FH.H.η ω)) ∧
        (∑ r : Fin m, M.b (α r)) ≤ ε_out) :
    Sec10.HasRestorationProperty α_W B T ε_out Bad (FH.map Φ).H := by
  classical
  intro u hu0 L c hDisj hTime E hE
  have hE' : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E := hFilt u hu0 E hE
  have hCovL : ∀ l : Fin L,
      ∃ (m : ℕ) (α : Fin m → M.CondType) (V : Fin m → SpaceTimeRect),
        (∀ r, (V r).toSet ⊆ (stRectToSec07 (STRect.centered α_W B T (c l))).toSet) ∧
        (∀ ω, RestorEvent B T (damageSet Bad (Φ (FH.H.η ω))) (c l) →
          ∃ r : Fin m, M.g (α r) (V r) (FH.H.η ω)) ∧
        (∑ r : Fin m, M.b (α r)) ≤ ε_out :=
    fun l => hCov (c l) (le_trans hu0 (hTime l))
  choose m α V hV_sub hG_cov hSum_le using hCovL
  let W : Fin L → SpaceTimeRect := fun l => stRectToSec07 (STRect.centered α_W B T (c l))
  have hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet :=
    fun l₁ l₂ hne => disjoint_stRectToSec07_of_disjoint (hDisj l₁ l₂ hne)
  have hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t :=
    fun l _ ht => timeProj_ge_of_tLo_ge (hTime l) ht
  have hbd := isStrongTrajectory_prob_iInter_causes_le hM hS hu0 W hW_disj hW_time
    (fun l => { ω | RestorEvent B T (damageSet Bad (Φ (FH.H.η ω))) (c l) })
    m (fun _ _ => 1) (fun l r _ => α l r) (fun l r _ => V l r)
    (fun l r _ => hV_sub l r)
    (fun _ _ i j hij => absurd (Subsingleton.elim i j) hij)
    (fun l ω hω => by
      obtain ⟨r, hr⟩ := hG_cov l ω hω
      exact ⟨r, fun _ => hr⟩)
    hE'
  have hnn : ∀ l : Fin L, 0 ≤ ∑ r : Fin (m l), M.b (α l r) :=
    fun l => Finset.sum_nonneg fun r _ => M.b_nonneg _
  refine hbd.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  calc ∏ l : Fin L, (∑ r : Fin (m l), ∏ _j : Fin 1, M.b (α l r))
      = ∏ l : Fin L, (∑ r : Fin (m l), M.b (α l r)) := by simp
    _ ≤ ∏ _l : Fin L, ε_out :=
        prod_le_prod_nonneg Finset.univ (fun l => ∑ r : Fin (m l), M.b (α l r)) (fun _ => ε_out)
          (fun l _ => hnn l) (fun l _ => hSum_le l)
    _ = ε_out ^ L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Part 2: Base-Level Robust State Space (`BaseRobustState D`, `baseRobustSpec`) -/

/-- Base-level (`k = 1`) robust state space extending `Sec07.DetRandState D` with a causal
`bad` bit and a distinguished vacant non-bad state `vac` (Example 10.17, p. 106). -/
inductive BaseRobustState (D : Type) : Type
  | normal (s : DetRandState D)
  | bad (s : DetRandState D)
  | vac
  deriving DecidableEq

namespace BaseRobustState

def isNormal {D : Type} : BaseRobustState D → Bool
  | .normal _ => true
  | _ => false

def isBad {D : Type} : BaseRobustState D → Bool
  | .bad _ => true
  | _ => false

def randBit {D : Type} : BaseRobustState D → Bool
  | .normal s => s.rand
  | .bad s => s.rand
  | .vac => false

def detPart {D : Type} : BaseRobustState D → Option D
  | .normal s => some s.det
  | .bad s => some s.det
  | .vac => none

/-- Extract the underlying `DetRandState D`, defaulting to an arbitrary element on `vac`. -/
noncomputable def toDetRand {D : Type} [Nonempty D] : BaseRobustState D → DetRandState D
  | .normal s => s
  | .bad s => s
  | .vac => Classical.arbitrary (DetRandState D)

instance {D : Type} [Fintype D] : Fintype (BaseRobustState D) :=
  Fintype.ofEquiv (Option (DetRandState D × Bool))
    { toFun := fun o =>
        match o with
        | none => .vac
        | some (s, false) => .normal s
        | some (s, true) => .bad s
      invFun := fun b =>
        match b with
        | .vac => none
        | .normal s => some (s, false)
        | .bad s => some (s, true)
      left_inv := fun o => by
        cases o with
        | none => rfl
        | some p => rcases p with ⟨s, b⟩; cases b <;> rfl
      right_inv := fun b => by cases b <;> rfl }

instance {D : Type} : Nonempty (BaseRobustState D) := ⟨.vac⟩

end BaseRobustState

/-- Base-level `Sec10.RobustSpec` associated with a transition function `Tr` on `DetRandState D`
(Example 10.17, p. 106): `vacant = {bad _, vac}`, `bad = {bad _}`, no cell creation or erasure. -/
noncomputable def baseRobustSpec {D : Type} [Nonempty D]
    (Tr : DetTr (DetRandState D)) : RobustSpec (BaseRobustState D) (Option D) where
  vacant := { s | ¬ s.isNormal = true }
  bad := { s | s.isBad = true }
  bad_sub_vacant := fun s hs => by cases s <;> simp [BaseRobustState.isBad, BaseRobustState.isNormal] at hs ⊢
  vac := .vac
  vac_mem := by simp [BaseRobustState.isNormal]
  vac_not_bad := by simp [BaseRobustState.isBad]
  randBit := BaseRobustState.randBit
  detPart := BaseRobustState.detPart
  isLatent _ := False
  Tr s _ :=
    match s.2.1 with
    | .normal q0 => .normal (Tr (s.1.toDetRand, q0, s.2.2.toDetRand))
    | _ => .vac
  indep_adj_left _ _ _ _ := rfl
  indep_adj_right _ _ _ _ := rfl

theorem baseRobustSpec_not_vacant_iff {D : Type} [Nonempty D] (Tr : DetTr (DetRandState D))
    (s : BaseRobustState D) :
    s ∉ (baseRobustSpec Tr).vacant ↔ ∃ q : DetRandState D, s = .normal q := by
  cases s with
  | normal q => simp [baseRobustSpec, BaseRobustState.isNormal]
  | bad q => simp [baseRobustSpec, BaseRobustState.isNormal]
  | vac => simp [baseRobustSpec, BaseRobustState.isNormal]

theorem baseRobustSpec_bad_iff {D : Type} [Nonempty D] (Tr : DetTr (DetRandState D))
    (s : BaseRobustState D) :
    s ∈ (baseRobustSpec Tr).bad ↔ ∃ q : DetRandState D, s = .bad q := by
  cases s with
  | normal q => simp [baseRobustSpec, BaseRobustState.isBad]
  | bad q => simp [baseRobustSpec, BaseRobustState.isBad]
  | vac => simp [baseRobustSpec, BaseRobustState.isBad]

theorem baseRobustSpec_timeMarking {D : Type} [Nonempty D] {Tr : DetTr (DetRandState D)}
    (hTM : IsTimeMarking Tr) : (baseRobustSpec Tr).TimeMarking := by
  intro sL s0 sR a _ hs0 _
  obtain ⟨q0, rfl⟩ := (baseRobustSpec_not_vacant_iff Tr s0).mp hs0
  simp only [baseRobustSpec, BaseRobustState.detPart, ne_eq, Option.some.injEq]
  exact hTM (sL.toDetRand, q0, sR.toDetRand)

theorem baseRobustSpec_latentProp {D : Type} [Nonempty D] (Tr : DetTr (DetRandState D)) :
    (baseRobustSpec Tr).LatentProperty := by
  refine ⟨?_, ?_, ?_⟩
  · intro sL s0 sR a _ hs0 _ _ hne
    cases s0 with
    | normal q0 => exact absurd (by simp [BaseRobustState.isNormal]) hs0
    | bad _ => exact absurd (by simp [baseRobustSpec, BaseRobustState.isNormal]) hne
    | vac => exact absurd (by simp [baseRobustSpec, BaseRobustState.isNormal]) hne
  · intro sL s0 sR aL aR hL hLnb
    rcases hL with hvac | hlat
    · cases sL with
      | normal _ => exact absurd (by simp [BaseRobustState.isNormal]) hvac
      | bad _ => exact absurd (by simp [baseRobustSpec, BaseRobustState.isBad]) hLnb
      | vac => rfl
    · exact False.elim hlat
  · intro sL s0 sR aL aR hR hRnb
    rcases hR with hvac | hlat
    · cases sR with
      | normal _ => exact absurd (by simp [BaseRobustState.isNormal]) hvac
      | bad _ => exact absurd (by simp [baseRobustSpec, BaseRobustState.isBad]) hRnb
      | vac => rfl
    · exact False.elim hlat

theorem baseRobustSpec_clingToLife {D : Type} [Nonempty D] (Tr : DetTr (DetRandState D)) :
    (baseRobustSpec Tr).ClingToLife := by
  intro uL u0 uR aL aR _ hu0 _ hvac
  obtain ⟨q0, rfl⟩ := (baseRobustSpec_not_vacant_iff Tr u0).mp hu0
  exact absurd (by simp [baseRobustSpec, BaseRobustState.isNormal]) hvac

/-- Construct a `Sec10.RobustMedium` at base level (`B = 1`) from any time-marking `Tr`. -/
noncomputable def baseRobustMedium {D : Type} [Nonempty D]
    (Tr : DetTr (DetRandState D)) (hTM : IsTimeMarking Tr)
    (T_lo T_hi ε ε' : ℝ) (hT_lo : 0 < T_lo) (hT : T_lo ≤ T_hi)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    RobustMedium (BaseRobustState D) (Option D) where
  spec := baseRobustSpec Tr
  B := 1
  hB := Nat.one_pos
  T_lo := T_lo
  T_hi := T_hi
  hT_lo := hT_lo
  hT := hT
  ε := ε
  ε' := ε'
  hε := hε
  hε' := hε'
  timeMarking := baseRobustSpec_timeMarking hTM
  latentProp := baseRobustSpec_latentProp Tr
  clingToLife := baseRobustSpec_clingToLife Tr

/-- Every configuration on `ℤ` trivially has body size `B = 1` (since distinct integers are at
distance `≥ 1`). -/
theorem isBodyConfig_one {S : Type*} (vacant : Set S) (ξ : ℤ → S) :
    IsBodyConfig vacant 1 ξ := by
  intro x y _ _ hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < |x - y| := abs_pos.mpr hsub
  omega

/-- At `B = 1`, if `x - 1, x, x + 1` are all `normal` at time `t`, then `trEval 1` agrees
directly with `Tr` on `(x - 1, x, x + 1)`. -/
theorem baseRobustSpec_trEval_of_normal {D : Type} [Nonempty D]
    (Tr : DetTr (DetRandState D)) {η : History 0 (BaseRobustState D)}
    {x : ℤ} {t : ℝ} {qL q0 qR : DetRandState D}
    (hL : η (x - (1 : ℤ)) t = .normal qL) (h0 : η x t = .normal q0) (hR : η (x + (1 : ℤ)) t = .normal qR) :
    (baseRobustSpec Tr).trEval 1 η x t = .normal (Tr (qL, q0, qR)) := by
  have hnbL : (baseRobustSpec Tr).IsNeighbor 1 η x t .left (x - 1) := by
    refine ⟨by rw [hL]; simp [baseRobustSpec, BaseRobustState.isNormal], by simp [Dir.toInt],
      by simp [Dir.toInt], ?_⟩
    intro z hz1 hz2
    have hmin : min x (x - 1) = x - 1 := min_eq_right (by omega)
    have hmax : max x (x - 1) = x := max_eq_left (by omega)
    omega
  have hnbR : (baseRobustSpec Tr).IsNeighbor 1 η x t .right (x + 1) := by
    refine ⟨by rw [hR]; simp [baseRobustSpec, BaseRobustState.isNormal], by simp [Dir.toInt],
      by simp [Dir.toInt], ?_⟩
    intro z hz1 hz2
    have hmin : min x (x + 1) = x := min_eq_left (by omega)
    have hmax : max x (x + 1) = x + 1 := max_eq_right (by omega)
    omega
  have hposL : (baseRobustSpec Tr).neighborPos 1 η x t .left = some (x - 1) := by
    unfold RobustSpec.neighborPos
    have hex : ∃ y, (baseRobustSpec Tr).IsNeighbor 1 η x t .left y := ⟨x - 1, hnbL⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact (baseRobustSpec Tr).neighbor_unique (isBodyConfig_one _ _)
      (by rw [h0]; simp [baseRobustSpec, BaseRobustState.isNormal])
      (Classical.choose_spec hex) hnbL
  have hposR : (baseRobustSpec Tr).neighborPos 1 η x t .right = some (x + 1) := by
    unfold RobustSpec.neighborPos
    have hex : ∃ y, (baseRobustSpec Tr).IsNeighbor 1 η x t .right y := ⟨x + 1, hnbR⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact (baseRobustSpec Tr).neighbor_unique (isBodyConfig_one _ _)
      (by rw [h0]; simp [baseRobustSpec, BaseRobustState.isNormal])
      (Classical.choose_spec hex) hnbR
  unfold RobustSpec.trEval RobustSpec.neighborState
  rw [hposL, hposR]
  dsimp only
  rw [hL, h0, hR]
  rfl

/-! ### Part 3: Discrete-Time Base Level (`k = 1`) — `CA_ε(Tr)` → `Sec10.RobustMedium` -/

/-- Cylinder measurability for a discrete-time random history on `ℤ` (Definition 2.9). -/
def IsMeasurableDiscreteHistory {S : Type*} (H : RandomDiscreteHistory 0 S) : Prop :=
  ∀ (x : ℤ) (t : ℕ) (s : S), MeasurableSet (H.siteEq x t s)

theorem pastSigma_le_ambient {S : Type*} {H : RandomDiscreteHistory 0 S}
    (hMeas : IsMeasurableDiscreteHistory H) (t : ℕ) :
    H.pastSigma t ≤ H.mΩ := by
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨x, v, s, _, rfl⟩
  exact hMeas x v s

theorem measurableSet_pastSigma_siteEq {S : Type*} (H : RandomDiscreteHistory 0 S)
    {x : ℤ} {v t : ℕ} (hvt : v ≤ t) (s : S) :
    @MeasurableSet H.Ω (H.pastSigma t) (H.siteEq x v s) :=
  MeasurableSpace.measurableSet_generateFrom ⟨x, v, s, hvt, rfl⟩

/-- Discrete step-error predicate at `(x, k)` (`k ≥ 1`): the deterministic part of `η(x, k)`
deviates from `Tr(η(x - 1, k - 1), η(x, k - 1), η(x + 1, k - 1)).det`. -/
def discStepErr {D : Type} (Tr : DetTr (DetRandState D))
    (η : DiscreteHistory 0 (DetRandState D)) (x : ℤ) (k : ℕ) : Prop :=
  0 < k ∧ (η x k).det ≠ (Tr (η (x - (1 : ℤ)) (k - 1), η x (k - 1), η (x + (1 : ℤ)) (k - 1))).det

/-- Causal bad-bit lift of a discrete-time history `η` to `History 0 (BaseRobustState D)`:
vacant for `t < 0`, and on `[k, k + 1)` (`k : ℕ`) marks `(x, t)` as `bad (η x k)` iff a
deterministic step error occurred at `(x, k)`, and `normal (η x k)` otherwise. -/
noncomputable def discToBaseHistory {D : Type} (Tr : DetTr (DetRandState D))
    (η : DiscreteHistory 0 (DetRandState D)) : History 0 (BaseRobustState D) := by
  classical
  exact fun x t =>
    if t < 0 then .vac
    else
      let k := Nat.floor t
      if discStepErr Tr η x k then .bad (η x k) else .normal (η x k)

/-- Random-history version of `discToBaseHistory`. -/
noncomputable def discToBaseRandomHistory {D : Type} (Tr : DetTr (DetRandState D))
    (H : RandomDiscreteHistory 0 (DetRandState D)) : RandomHistory 0 (BaseRobustState D) where
  Ω := H.Ω
  μ := H.μ
  η := fun ω => discToBaseHistory Tr (H.η ω)

theorem measurableSet_pastSigma_discStepErr {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) (H : RandomDiscreteHistory 0 (DetRandState D))
    (x : ℤ) {k t : ℕ} (hkt : k ≤ t) :
    @MeasurableSet H.Ω (H.pastSigma t) { ω | discStepErr Tr (H.η ω) x k } := by
  by_cases hk : 0 < k
  · let Bad4 : Finset (DetRandState D × DetRandState D × DetRandState D × DetRandState D) :=
      Finset.univ.filter fun q => q.2.2.2.det ≠ (Tr (q.1, q.2.1, q.2.2.1)).det
    have heq : { ω | discStepErr Tr (H.η ω) x k } =
        ⋃ q ∈ Bad4,
          (H.siteEq (x - (1 : ℤ)) (k - 1) q.1 ∩ H.siteEq x (k - 1) q.2.1 ∩
           H.siteEq (x + (1 : ℤ)) (k - 1) q.2.2.1 ∩ H.siteEq x k q.2.2.2) := by
      ext ω
      simp only [Set.mem_ofPred_eq, discStepErr, hk, true_and, Set.mem_iUnion,
        Bad4, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        RandomDiscreteHistory.siteEq]
      constructor
      · intro hne
        exact ⟨(H.η ω (x - (1 : ℤ)) (k - 1), H.η ω x (k - 1), H.η ω (x + (1 : ℤ)) (k - 1), H.η ω x k),
          hne, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
      · rintro ⟨⟨qL, q0, qR, qN⟩, hne, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        rw [h1, h2, h3, h4]; exact hne
    rw [heq]
    refine MeasurableSet.biUnion (m := H.pastSigma t) Bad4.countable_toSet fun q _ => ?_
    have hk1 : k - 1 ≤ t := Nat.le_trans (Nat.sub_le k 1) hkt
    exact (((measurableSet_pastSigma_siteEq H hk1 q.1).inter (m := H.pastSigma t)
      (measurableSet_pastSigma_siteEq H hk1 q.2.1)).inter (m := H.pastSigma t)
      (measurableSet_pastSigma_siteEq H hk1 q.2.2.1)).inter (m := H.pastSigma t)
      (measurableSet_pastSigma_siteEq H hkt q.2.2.2)
  · have hempty : { ω | discStepErr Tr (H.η ω) x k } = ∅ := by
      ext ω; simp [discStepErr, hk]
    rw [hempty]
    exact @MeasurableSet.empty H.Ω (H.pastSigma t)

/-- **Causality of the discrete base lift:** for every `u ≥ 0`,
`Sec10.pastSigmaLT (discToBaseRandomHistory Tr H) u ≤ H.pastSigma ⌊u⌋₊`. -/
theorem pastSigmaLT_discToBase_le {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) (H : RandomDiscreteHistory 0 (DetRandState D))
    {u : ℝ} (_hu : 0 ≤ u) :
    Sec10.pastSigmaLT (discToBaseRandomHistory Tr H) u ≤ H.pastSigma (Nat.floor u) := by
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨x, t, s, ht0, htu, rfl⟩
  let k := Nat.floor t
  have hku : k ≤ Nat.floor u := Nat.floor_mono (le_of_lt htu)
  have hnot_lt : ¬ (t < 0) := not_lt_of_ge ht0
  cases s with
  | vac =>
    have hempty : { ω | (discToBaseRandomHistory Tr H).η ω x t = .vac } = ∅ := by
      refine Set.ext fun (ω : H.Ω) => ?_
      change (discToBaseHistory Tr (H.η ω) x t = .vac) ↔ False
      by_cases herr : discStepErr Tr (H.η ω) x (Nat.floor t) <;>
        simp [discToBaseHistory, hnot_lt, herr]
    rw [hempty]; exact @MeasurableSet.empty H.Ω (H.pastSigma (Nat.floor u))
  | bad q =>
    have heq : { ω | (discToBaseRandomHistory Tr H).η ω x t = .bad q } =
        { ω | discStepErr Tr (H.η ω) x k } ∩ H.siteEq x k q := by
      refine Set.ext fun (ω : H.Ω) => ?_
      change (discToBaseHistory Tr (H.η ω) x t = .bad q) ↔
        (discStepErr Tr (H.η ω) x k ∧ H.η ω x k = q)
      by_cases herr : discStepErr Tr (H.η ω) x (Nat.floor t) <;>
        simp [discToBaseHistory, hnot_lt, k, herr]
    rw [heq]
    exact (measurableSet_pastSigma_discStepErr Tr H x hku).inter (m := H.pastSigma (Nat.floor u))
      (measurableSet_pastSigma_siteEq H hku q)
  | normal q =>
    have heq : { ω | (discToBaseRandomHistory Tr H).η ω x t = .normal q } =
        ({ ω | discStepErr Tr (H.η ω) x k })ᶜ ∩ H.siteEq x k q := by
      refine Set.ext fun (ω : H.Ω) => ?_
      change (discToBaseHistory Tr (H.η ω) x t = .normal q) ↔
        (¬ discStepErr Tr (H.η ω) x k ∧ H.η ω x k = q)
      by_cases herr : discStepErr Tr (H.η ω) x (Nat.floor t) <;>
        simp [discToBaseHistory, hnot_lt, k, herr]
    rw [heq]
    exact (MeasurableSet.compl (m := H.pastSigma (Nat.floor u))
      (measurableSet_pastSigma_discStepErr Tr H x hku)).inter (m := H.pastSigma (Nat.floor u))
      (measurableSet_pastSigma_siteEq H hku q)

/-- **Multi-step fault-set bound from `Sec02.IsPerturbedCATrajectory`:**
For any `ε`-perturbed CA trajectory `H` (`0 ≤ ε`), any `t₀ : ℕ`, any `E ∈ H.pastSigma t₀`,
and any finite set `F` of space-time coordinates `(x, k)` with `∀ p ∈ F, t₀ < p.2`, the
joint probability of deterministic step errors at all `p ∈ F` given `E` is at most
`P(E) * ε ^ F.card`. -/
theorem prob_discStepErr_iInter_le {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} {ε : ℝ} (hε : 0 ≤ ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    ∀ (N : ℕ) (t₀ : ℕ) (F : Finset (ℤ × ℕ)),
      (∀ p ∈ F, p.2 ≤ N) → (∀ p ∈ F, t₀ < p.2) →
      ∀ (E : Set H.Ω), @MeasurableSet H.Ω (H.pastSigma t₀) E →
      (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal ≤
        (H.μ E).toReal * ε ^ F.card := by
  intro N
  induction N with
  | zero =>
    intro t₀ F hN ht₀ E _
    have hF0 : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := hN p hp; have := ht₀ p hp; omega
    subst hF0
    simp
  | succ T ih =>
    intro t₀ F hN ht₀ E hE
    let F_top : Finset (ℤ × ℕ) := F.filter fun p => p.2 = T + 1
    let F_prev : Finset (ℤ × ℕ) := F.filter fun p => p.2 ≠ T + 1
    have hprev_le : ∀ p ∈ F_prev, p.2 ≤ T := by
      intro p hp
      have h1 := hN p (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      omega
    have hprev_gt : ∀ p ∈ F_prev, t₀ < p.2 := fun p hp => ht₀ p (Finset.mem_filter.mp hp).1
    have hcard_add : F.card = F_prev.card + F_top.card := by
      have := Finset.card_filter_add_card_filter_not (s := F) (p := fun p => p.2 = T + 1)
      simpa [F_top, F_prev, add_comm] using this.symm
    by_cases htop_empty : F_top = ∅
    · have hFeq : F = F_prev := by
        ext p
        simp only [F_prev, Finset.mem_filter]
        exact ⟨fun hp => ⟨hp, fun hEq =>
          Finset.notMem_empty p (htop_empty ▸ Finset.mem_filter.mpr ⟨hp, hEq⟩)⟩, And.left⟩
      rw [hFeq]
      exact ih t₀ F_prev hprev_le hprev_gt E hE
    · have htop_ne : F_top.Nonempty := Finset.nonempty_iff_ne_empty.mpr htop_empty
      have ht₀_le_T : t₀ ≤ T := by
        obtain ⟨p, hp⟩ := htop_ne
        have h1 := ht₀ p (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        omega
      let E_prev : Set H.Ω := E ∩ ⋂ p ∈ F_prev, { ω | discStepErr Tr (H.η ω) p.1 p.2 }
      have hE_prev_meas : @MeasurableSet H.Ω (H.pastSigma T) E_prev := by
        refine (H.pastSigma_mono ht₀_le_T E hE).inter (m := H.pastSigma T) ?_
        refine MeasurableSet.biInter (m := H.pastSigma T) F_prev.countable_toSet fun p hp => ?_
        exact measurableSet_pastSigma_discStepErr Tr H p.1 (hprev_le p hp)
      have hE_prev_amb : MeasurableSet E_prev := pastSigma_le_ambient hMeas T E_prev hE_prev_meas
      -- Construct contiguous spatial block `[xMin - 1, xMax + 1]` covering `F_top.image Prod.fst`.
      let xs : Finset ℤ := F_top.image Prod.fst
      have hxs_ne : xs.Nonempty := htop_ne.image Prod.fst
      let xMin : ℤ := xs.min' hxs_ne
      let xMax : ℤ := xs.max' hxs_ne
      have hx_le : xMin ≤ xMax := Finset.min'_le xs xMax (Finset.max'_mem xs hxs_ne)
      let x₀ : ℤ := xMin - 1
      let n : ℕ := (xMax - xMin).toNat + 1
      let I : Finset (Fin n) := Finset.univ.filter fun i => (x₀ + (i.1 + 1 : ℤ), T + 1) ∈ F_top
      have hI_card : I.card = F_top.card := by
        refine Finset.card_bij (fun i _ => (x₀ + (i.1 + 1 : ℤ), T + 1)) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq
          have h1 := congrArg Prod.fst heq
          dsimp only at h1
          exact Fin.ext (by omega)
        · intro p hp
          have hp2 : p.2 = T + 1 := (Finset.mem_filter.mp hp).2
          have hpx : p.1 ∈ xs := Finset.mem_image.mpr ⟨p, hp, rfl⟩
          have hlo : xMin ≤ p.1 := Finset.min'_le xs p.1 hpx
          have hhi : p.1 ≤ xMax := Finset.le_max' xs p.1 hpx
          have hi_lt : (p.1 - xMin).toNat < n := by omega
          let i : Fin n := ⟨(p.1 - xMin).toNat, hi_lt⟩
          have hxe : x₀ + (i.1 + 1 : ℤ) = p.1 := by
            have : ((p.1 - xMin).toNat : ℤ) = p.1 - xMin := Int.toNat_of_nonneg (by omega)
            dsimp only [i, x₀]; omega
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, Prod.ext hxe hp2.symm⟩
          have hpeq : (x₀ + (i.1 + 1 : ℤ), T + 1) = p := Prod.ext hxe hp2.symm
          rwa [hpeq]
      -- Partition `E_prev ∩ ⋂ p ∈ F_top, err(p)` by `r : Fin (n + 2) → DetRandState D`.
      let prevEv : (Fin (n + 2) → DetRandState D) → Set H.Ω := fun r =>
        ⋂ j : Fin (n + 2), H.siteEq (x₀ + (j.1 : ℤ)) T (r j)
      let errEv : (Fin (n + 2) → DetRandState D) → Set H.Ω := fun r =>
        ⋂ i ∈ I, { ω | H.η ω (x₀ + (i.1 + 1 : ℤ)) (T + 1) ≠
          Tr (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) }
      have hprev_meas : ∀ r, MeasurableSet (prevEv r) := fun r =>
        MeasurableSet.iInter fun j => hMeas (x₀ + (j.1 : ℤ)) T (r j)
      have hprev_disj : Pairwise fun r₁ r₂ => Disjoint (prevEv r₁) (prevEv r₂) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]
        intro ω h1 h2
        apply hne
        funext j
        have hj1 : H.η ω (x₀ + (j.1 : ℤ)) T = r₁ j := Set.mem_iInter.mp h1 j
        have hj2 : H.η ω (x₀ + (j.1 : ℤ)) T = r₂ j := Set.mem_iInter.mp h2 j
        exact hj1.symm.trans hj2
      have hprev_univ : (⋃ r : Fin (n + 2) → DetRandState D, prevEv r) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine ⟨fun j => H.η ω (x₀ + (j.1 : ℤ)) T, Set.mem_iInter.mpr fun j => rfl⟩
      have htarget_sub : (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 }) ⊆
          ⋃ r : Fin (n + 2) → DetRandState D, (errEv r ∩ E_prev ∩ prevEv r) := by
        intro ω ⟨hωE, hωF⟩
        let r : Fin (n + 2) → DetRandState D := fun j => H.η ω (x₀ + (j.1 : ℤ)) T
        refine Set.mem_iUnion.mpr ⟨r, ⟨⟨?_, ?_⟩, Set.mem_iInter.mpr fun j => rfl⟩⟩
        · refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_
          have hp_top : (x₀ + (i.1 + 1 : ℤ), T + 1) ∈ F_top := (Finset.mem_filter.mp hi).2
          have hp_F : (x₀ + (i.1 + 1 : ℤ), T + 1) ∈ F := (Finset.mem_filter.mp hp_top).1
          have herr := Set.mem_iInter.mp (Set.mem_iInter.mp hωF _) hp_F
          intro heq
          apply herr.2
          have hL : x₀ + (i.1 + 1 : ℤ) - (1 : ℤ) = x₀ + (i.1 : ℤ) := by omega
          have hR : x₀ + (i.1 + 1 : ℤ) + (1 : ℤ) = x₀ + ((i.1 + 2 : ℕ) : ℤ) := by push_cast; omega
          have hT : T + 1 - 1 = T := Nat.add_sub_cancel T 1
          rw [hT, hL, hR]
          exact congrArg DetRandState.det heq
        · refine ⟨hωE, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp => ?_⟩
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hωF p) (Finset.mem_filter.mp hp).1
      have hμ_le : H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 }) ≤
          ∑ r : Fin (n + 2) → DetRandState D, H.μ (errEv r ∩ E_prev ∩ prevEv r) := by
        calc H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })
            ≤ H.μ (⋃ r, (errEv r ∩ E_prev ∩ prevEv r)) := measure_mono htarget_sub
          _ ≤ ∑' r, H.μ (errEv r ∩ E_prev ∩ prevEv r) := measure_iUnion_le _
          _ = ∑ r, H.μ (errEv r ∩ E_prev ∩ prevEv r) := tsum_fintype _
      have hsum_ne_top : (∑ r : Fin (n + 2) → DetRandState D, H.μ (errEv r ∩ E_prev ∩ prevEv r)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
      have hreal : (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal ≤
          ∑ r : Fin (n + 2) → DetRandState D, (H.μ (errEv r ∩ E_prev ∩ prevEv r)).toReal := by
        have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
        rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1
      have hpart_sum : ∑ r : Fin (n + 2) → DetRandState D, (H.μ (E_prev ∩ prevEv r)).toReal =
          (H.μ E_prev).toReal := by
        have hunion : E_prev = ⋃ r ∈ (Finset.univ : Finset (Fin (n + 2) → DetRandState D)),
            (E_prev ∩ prevEv r) := by
          rw [← Set.inter_iUnion₂]
          simp [hprev_univ]
        have hdisj' : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (n + 2) → DetRandState D)) : Set _)
            (fun r => E_prev ∩ prevEv r) :=
          fun r₁ _ r₂ _ hne => (hprev_disj hne).mono Set.inter_subset_right Set.inter_subset_right
        have hμ_eq : H.μ E_prev = ∑ r : Fin (n + 2) → DetRandState D, H.μ (E_prev ∩ prevEv r) := by
          conv_lhs => rw [hunion]
          exact measure_biUnion_finset hdisj' fun r _ => hE_prev_amb.inter (hprev_meas r)
        rw [hμ_eq, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      have hstep_top : (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal ≤
          ε ^ F_top.card * (H.μ E_prev).toReal := by
        calc (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal
            ≤ ∑ r, (H.μ (errEv r ∩ E_prev ∩ prevEv r)).toReal := hreal
          _ ≤ ∑ r, (ε ^ I.card * (H.μ (E_prev ∩ prevEv r)).toReal) :=
              Finset.sum_le_sum fun r _ => hPert T x₀ n r I E_prev hE_prev_meas
          _ = ε ^ I.card * ∑ r, (H.μ (E_prev ∩ prevEv r)).toReal := by rw [Finset.mul_sum]
          _ = ε ^ F_top.card * (H.μ E_prev).toReal := by rw [hpart_sum, hI_card]
      have hih := ih t₀ F_prev hprev_le hprev_gt E hE
      calc (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal
          ≤ ε ^ F_top.card * (H.μ E_prev).toReal := hstep_top
        _ ≤ ε ^ F_top.card * ((H.μ E).toReal * ε ^ F_prev.card) :=
            mul_le_mul_of_nonneg_left hih (pow_nonneg hε _)
        _ = (H.μ E).toReal * (ε ^ F_prev.card * ε ^ F_top.card) := by ring
        _ = (H.μ E).toReal * ε ^ F.card := by rw [← pow_add, ← hcard_add]

/-- **Discrete-Time Base Restoration Property (Condition 10.4):**
Every measurable `ε`-perturbed discrete-time CA trajectory `H` (`0 ≤ ε`) realizes
`Sec10.HasRestorationProperty alphaW 1 1 (2 * ε)` under the causal bad-bit lift
`discToBaseRandomHistory Tr H`. -/
theorem discBase_hasRestorationProperty {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} {ε : ℝ} (hε : 0 ≤ ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    Sec10.HasRestorationProperty alphaW 1 1 (2 * ε) (baseRobustSpec Tr).bad
      (discToBaseRandomHistory Tr H) := by
  classical
  intro u hu L c hDisj hTime E hE
  have hE_past : @MeasurableSet H.Ω (H.pastSigma (Nat.floor u)) E :=
    pastSigmaLT_discToBase_le Tr H hu E hE
  -- For each window `l : Fin L`, find the unique integer site `x_l` and the 2 candidate integer times.
  let xSite : Fin L → ℤ := fun l => ⌈(c l).1 - 1 / 2⌉
  let kBase : Fin L → ℕ := fun l => (⌊(c l).2 - 3 / 2⌋ + 1).toNat
  let cand : Fin L → Fin 2 → ℤ × ℕ := fun l b => (xSite l, kBase l + b.1)
  have hcand_spec : ∀ l b,
      Nat.floor u < (cand l b).2 ∧
      (((cand l b).1 : ℝ), ((cand l b).2 : ℝ)) ∈ (STRect.centered alphaW 1 1 (c l)).toSet := by
    intro l b
    have htLo : u ≤ (c l).2 - alphaW * 1 / 2 := by simpa [STRect.centered_tLo] using hTime l
    have hαW : alphaW = 13 := by norm_num [alphaW, gamma]
    have hc2_ge : u + 13 / 2 ≤ (c l).2 := by rw [hαW] at htLo; linarith
    have hfl_nn : 0 ≤ ⌊(c l).2 - 3 / 2⌋ + 1 := by
      have : (0 : ℝ) ≤ (c l).2 - 3 / 2 := by linarith
      have : (0 : ℤ) ≤ ⌊(c l).2 - 3 / 2⌋ := Int.floor_nonneg.mpr this
      omega
    have hk_cast : ((kBase l : ℕ) : ℝ) = ((⌊(c l).2 - 3 / 2⌋ + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hfl_lo : (c l).2 - 3 / 2 < ((⌊(c l).2 - 3 / 2⌋ + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have hfl_hi : ((⌊(c l).2 - 3 / 2⌋ + 1 : ℤ) : ℝ) ≤ (c l).2 - 1 / 2 := by
      push_cast; linarith [Int.floor_le ((c l).2 - 3 / 2)]
    have hb_le1 : (b.1 : ℝ) ≤ 1 := by have := b.2; exact_mod_cast (by omega : b.1 ≤ 1)
    have hb_nn : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
    have hcand_t_lo : (c l).2 - 3 / 2 < ((cand l b).2 : ℝ) := by
      dsimp only [cand]; push_cast; linarith
    have hcand_t_hi : ((cand l b).2 : ℝ) ≤ (c l).2 + 1 / 2 := by
      dsimp only [cand]; push_cast; linarith
    refine ⟨?_, ?_⟩
    · have hflu : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu
      have hlt : (Nat.floor u : ℝ) < ((cand l b).2 : ℝ) := by linarith
      exact_mod_cast hlt
    · rw [STRect.mem_centered, hαW]
      have hx_lo : (c l).1 - 1 / 2 ≤ (xSite l : ℝ) := Int.le_ceil _
      have hx_hi : (xSite l : ℝ) < (c l).1 + 1 / 2 := by
        have := Int.ceil_lt_add_one ((c l).1 - 1 / 2); linarith
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- Cover `E ∩ ⋂ l, RestorEvent` by `2^L` branches `f : Fin L → Fin 2`.
  let branch : (Fin L → Fin 2) → Set H.Ω := fun f =>
    E ∩ ⋂ l : Fin L, { ω | discStepErr Tr (H.η ω) (cand l (f l)).1 (cand l (f l)).2 }
  have hcov : (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
      (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) }) ⊆
      ⋃ f : Fin L → Fin 2, branch f := by
    intro ω ⟨hωE, hωR⟩
    have hex : ∀ l : Fin L, ∃ b : Fin 2, discStepErr Tr (H.η ω) (cand l b).1 (cand l b).2 := by
      intro l
      rcases Set.mem_iInter.mp hωR l with ⟨⟨px, pt⟩, ⟨x, hpx, hbad⟩, hmem⟩
      rw [STRect.mem_centered] at hmem
      dsimp only at hpx hmem
      subst hpx
      have hx_eq : x = xSite l := by
        symm; rw [Int.ceil_eq_iff]; exact ⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩
      have hpt_nn : ¬ (pt < 0) := by
        intro hlt
        simp only [discToBaseHistory, hlt, ite_true, baseRobustSpec_bad_iff] at hbad
        rcases hbad with ⟨_, h⟩; cases h
      have hpt0 : 0 ≤ pt := le_of_not_gt hpt_nn
      have herr : discStepErr Tr (H.η ω) x (Nat.floor pt) := by
        simp only [discToBaseHistory, hpt_nn, ite_false] at hbad
        split_ifs at hbad with he
        · exact he
        · simp [baseRobustSpec, BaseRobustState.isBad] at hbad
      have hfl_le : (Nat.floor pt : ℝ) ≤ pt := Nat.floor_le hpt0
      have hfl_gt : pt - 1 < (Nat.floor pt : ℝ) := by linarith [Nat.lt_floor_add_one pt]
      have htLo : u ≤ (c l).2 - alphaW * 1 / 2 := by simpa [STRect.centered_tLo] using hTime l
      have hαW : alphaW = 13 := by norm_num [alphaW, gamma]
      have hfl_nn : 0 ≤ ⌊(c l).2 - 3 / 2⌋ + 1 := by
        have : (0 : ℝ) ≤ (c l).2 - 3 / 2 := by rw [hαW] at htLo; linarith
        have : (0 : ℤ) ≤ ⌊(c l).2 - 3 / 2⌋ := Int.floor_nonneg.mpr this
        omega
      have hk_cast : ((kBase l : ℕ) : ℝ) = ((⌊(c l).2 - 3 / 2⌋ + 1 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hk_ge : kBase l ≤ Nat.floor pt := by
        have hlt : (c l).2 - 3 / 2 < (Nat.floor pt : ℝ) := by linarith [hmem.2.1]
        have h1 : ⌊(c l).2 - 3 / 2⌋ < (Nat.floor pt : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
        have h2 : (kBase l : ℤ) ≤ (Nat.floor pt : ℤ) := by
          have : (kBase l : ℤ) = ⌊(c l).2 - 3 / 2⌋ + 1 := Int.toNat_of_nonneg hfl_nn
          omega
        exact_mod_cast h2
      have hk_le : Nat.floor pt ≤ kBase l + 1 := by
        have hle : (Nat.floor pt : ℝ) ≤ (c l).2 + 1 / 2 := by linarith [hmem.2.2]
        have h1 : (Nat.floor pt : ℤ) ≤ ⌊(c l).2 + 1 / 2⌋ := Int.le_floor.mpr (by exact_mod_cast hle)
        have h2 : ⌊(c l).2 + 1 / 2⌋ = ⌊(c l).2 - 3 / 2⌋ + 2 := by
          have heq : (c l).2 + 1 / 2 = ((c l).2 - 3 / 2) + (2 : ℤ) := by push_cast; ring
          rw [heq, Int.floor_add_intCast]
        have h3 : (kBase l : ℤ) = ⌊(c l).2 - 3 / 2⌋ + 1 := Int.toNat_of_nonneg hfl_nn
        omega
      by_cases heq0 : Nat.floor pt = kBase l
      · exact ⟨0, by simpa [cand, hx_eq, heq0] using herr⟩
      · have heq1 : Nat.floor pt = kBase l + 1 := by omega
        exact ⟨1, by simpa [cand, hx_eq, heq1] using herr⟩
    choose f hf using hex
    exact Set.mem_iUnion.mpr ⟨f, hωE, Set.mem_iInter.mpr hf⟩
  -- Bound each branch using `prob_discStepErr_iInter_le`.
  have hbranch_bd : ∀ f : Fin L → Fin 2, (H.μ (branch f)).toReal ≤ (H.μ E).toReal * ε ^ L := by
    intro f
    let F : Finset (ℤ × ℕ) := Finset.univ.image fun l : Fin L => cand l (f l)
    have hinj : Function.Injective (fun l : Fin L => cand l (f l)) := by
      intro l₁ l₂ heq
      by_contra hne
      have h1 := (hcand_spec l₁ (f l₁)).2
      have h2 := (hcand_spec l₂ (f l₂)).2
      dsimp only at heq
      rw [heq] at h1
      exact Set.disjoint_left.mp (hDisj l₁ l₂ hne) h1 h2
    have hF_card : F.card = L := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hF_gt : ∀ p ∈ F, Nat.floor u < p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨l, _, rfl⟩
      exact (hcand_spec l (f l)).1
    have hset_eq : branch f = E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 } := by
      ext ω
      constructor
      · rintro ⟨hωE, hωI⟩
        refine ⟨hωE, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp => ?_⟩
        rcases Finset.mem_image.mp hp with ⟨l, _, rfl⟩
        exact Set.mem_iInter.mp hωI l
      · rintro ⟨hωE, hωI⟩
        refine ⟨hωE, Set.mem_iInter.mpr fun l => ?_⟩
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hωI (cand l (f l)))
          (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
    rw [hset_eq, ← hF_card]
    exact prob_discStepErr_iInter_le hε hMeas hPert (F.sup Prod.snd) (Nat.floor u) F
      (fun p hp => Finset.le_sup (f := Prod.snd) hp) hF_gt E hE_past
  have hμ_le : H.μ (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
      (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) }) ≤
      ∑ f : Fin L → Fin 2, H.μ (branch f) := by
    calc H.μ _ ≤ H.μ (⋃ f : Fin L → Fin 2, branch f) := measure_mono hcov
      _ ≤ ∑' f : Fin L → Fin 2, H.μ (branch f) := measure_iUnion_le _
      _ = ∑ f : Fin L → Fin 2, H.μ (branch f) := tsum_fintype _
  have hsum_ne_top : (∑ f : Fin L → Fin 2, H.μ (branch f)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hreal : (H.μ (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
      (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) })).toReal ≤
      ∑ f : Fin L → Fin 2, (H.μ (branch f)).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
    rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1
  calc (H.μ (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
        (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) })).toReal
      ≤ ∑ f : Fin L → Fin 2, (H.μ (branch f)).toReal := hreal
    _ ≤ ∑ _f : Fin L → Fin 2, ((H.μ E).toReal * ε ^ L) := Finset.sum_le_sum fun f _ => hbranch_bd f
    _ = ((Fintype.card (Fin L → Fin 2) : ℕ) : ℝ) * ((H.μ E).toReal * ε ^ L) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ L * ((H.μ E).toReal * ε ^ L) := by simp
    _ = (H.μ E).toReal * (2 * ε) ^ L := by rw [mul_pow]; ring

/-! #### Deterministic Computation Property (`Cond_10_16_b`–`f`) for Discrete-Time Base Lift -/

private theorem discToBase_normal_of_f0 {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} {η : DiscreteHistory 0 (DetRandState D)}
    {x : ℤ} {a : ℝ} (hf0 : f0 (baseRobustSpec Tr).bad 1 1 x a (discToBaseHistory Tr η))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : a - 2 < t) (ht2 : t ≤ a + 3) :
    discToBaseHistory Tr η x t = .normal (η x (Nat.floor t)) ∧ ¬ discStepErr Tr η x (Nat.floor t) := by
  have hnot_lt : ¬ (t < 0) := not_lt_of_ge ht0
  have hnot_bad : discToBaseHistory Tr η x t ∉ (baseRobustSpec Tr).bad := by
    intro hbad
    have hmemD : ((x : ℝ), t) ∈ damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr η) :=
      ⟨x, rfl, hbad⟩
    have hmemW : ((x : ℝ), t) ∈ (W0 1 1 x a).toSet := by
      rw [STRect.mem_toSet]; simp only [W0, Nat.cast_one, mul_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨ht1, ht2⟩⟩
    exact Set.disjoint_left.mp hf0 hmemD hmemW
  have hno_err : ¬ discStepErr Tr η x (Nat.floor t) := by
    intro herr
    apply hnot_bad
    simp [discToBaseHistory, hnot_lt, herr, baseRobustSpec, BaseRobustState.isBad]
  exact ⟨by simp [discToBaseHistory, hnot_lt, hno_err], hno_err⟩

private theorem discToBase_isSwitchingTime_iff {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {η : DiscreteHistory 0 (DetRandState D)}
    {x : ℤ} {a : ℝ} (_ha : 0 ≤ a)
    (hf0 : f0 (baseRobustSpec Tr).bad 1 1 x a (discToBaseHistory Tr η))
    {t : ℝ} (ht1 : a - 2 < t) (ht2 : t ≤ a + 3) :
    (baseRobustSpec Tr).IsSwitchingTime (discToBaseHistory Tr η) x t ↔ ∃ k : ℕ, t = (k : ℝ) := by
  constructor
  · rintro (⟨rfl, _⟩ | ⟨ht_pos, s_prev, ⟨δ, hδ, hconst⟩, hne⟩)
    · exact ⟨0, by simp⟩
    · let k := Nat.floor t
      have hlo : (k : ℝ) ≤ t := Nat.floor_le (le_of_lt ht_pos)
      have hhi : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      by_cases heq : t = (k : ℝ)
      · exact ⟨k, heq⟩
      · exfalso
        have hlt : (k : ℝ) < t := lt_of_le_of_ne hlo (Ne.symm heq)
        let u : ℝ := max (t - δ / 2) (((k : ℝ) + t) / 2)
        have hu_lt : u < t := max_lt (by linarith) (by linarith)
        have hu_ge_k : (k : ℝ) ≤ u := le_trans (by linarith) (le_max_right _ _)
        have hu_nn : 0 ≤ u := le_trans (Nat.cast_nonneg k) hu_ge_k
        have hu_fl : Nat.floor u = k := Nat.floor_eq_iff hu_nn |>.mpr ⟨hu_ge_k, lt_trans hu_lt hhi⟩
        have hu_const : discToBaseHistory Tr η x u = s_prev :=
          hconst u (le_trans (by linarith) (le_max_left _ _)) hu_lt
        have hu_t : discToBaseHistory Tr η x u = discToBaseHistory Tr η x t := by
          have h1 : ¬ (u < 0) := not_lt_of_ge hu_nn
          have h2 : ¬ (t < 0) := not_lt_of_ge (le_of_lt ht_pos)
          simp only [discToBaseHistory, h1, h2, ite_false]
          rw [hu_fl]
        exact hne (hu_const.symm.trans hu_t)
  · rintro ⟨k, rfl⟩
    cases k with
    | zero =>
      left
      refine ⟨Nat.cast_zero, ?_⟩
      have h0 := (discToBase_normal_of_f0 hf0 le_rfl (by simpa using ht1) (by simpa using ht2)).1
      rw [h0]; simp [baseRobustSpec, BaseRobustState.isNormal]
    | succ m =>
      right
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hnorm := discToBase_normal_of_f0 hf0 (le_of_lt hpos) ht1 ht2
      have hfl : Nat.floor ((m + 1 : ℕ) : ℝ) = m + 1 := Nat.floor_natCast (m + 1)
      have hno_err : ¬ discStepErr Tr η x (m + 1) := by have h2 := hnorm.2; rwa [hfl] at h2
      have hdet_eq : (η x (m + 1)).det = (Tr (η (x - (1 : ℤ)) m, η x m, η (x + (1 : ℤ)) m)).det := by
        by_contra hne_d
        exact hno_err ⟨Nat.succ_pos m, by simpa using hne_d⟩
      have hdet_ne : (η x (m + 1)).det ≠ (η x m).det := by
        rw [hdet_eq]; exact hTM (η (x - (1 : ℤ)) m, η x m, η (x + (1 : ℤ)) m)
      -- State on `[m, m + 1)` is constant (either `normal (η x m)` or `bad (η x m)`).
      let s_prev : BaseRobustState D := discToBaseHistory Tr η x (m : ℝ)
      refine ⟨hpos, s_prev, ⟨1 / 2, by norm_num, fun u hu1 hu2 => ?_⟩, ?_⟩
      · have hu_nn : 0 ≤ u := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast at hu1; linarith
        have hu_fl : Nat.floor u = m := by
          rw [Nat.floor_eq_iff hu_nn]
          push_cast at hu1 hu2
          exact ⟨by linarith, hu2⟩
        have hm_fl : Nat.floor (m : ℝ) = m := Nat.floor_natCast m
        simp only [s_prev, discToBaseHistory, not_lt_of_ge hu_nn, not_lt_of_ge (Nat.cast_nonneg m),
          ite_false]
        rw [hu_fl, hm_fl]
      · intro heq
        have hdet_prev : s_prev.detPart = some (η x m).det := by
          simp only [s_prev, discToBaseHistory, not_lt_of_ge (Nat.cast_nonneg m), ite_false,
            Nat.floor_natCast]
          split_ifs <;> rfl
        have hdet_cur : (discToBaseHistory Tr η x ((m + 1 : ℕ) : ℝ)).detPart = some (η x (m + 1)).det := by
          rw [hnorm.1, hfl]; rfl
        have hEqDet := congrArg BaseRobustState.detPart heq
        rw [hdet_prev, hdet_cur, Option.some.injEq] at hEqDet
        exact hdet_ne hEqDet.symm

/-- **Deterministic Computation Property (Conditions 10.16(b)–(f)) for `discToBaseHistory`:**
Holds on EVERY sample path `η` for any time-marking `Tr`. -/
theorem discBase_computation_deterministic {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    (η : DiscreteHistory 0 (DetRandState D)) :
    Cond_10_16_b (baseRobustSpec Tr) 1 1 1 (discToBaseHistory Tr η) ∧
    Cond_10_16_c (baseRobustSpec Tr) 1 1 (discToBaseHistory Tr η) ∧
    Cond_10_16_d (baseRobustSpec Tr) 1 1 1 (discToBaseHistory Tr η) ∧
    Cond_10_16_e (baseRobustSpec Tr) 1 1 1 (discToBaseHistory Tr η) ∧
    Cond_10_16_f (baseRobustSpec Tr) 1 1 (discToBaseHistory Tr η) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Cond_10_16_b
    intro x a ha hf0
    simp only [mul_one] at *
    constructor
    · intro s₁ s₂ hs1 h12 hs2 hsw1 hsw2
      obtain ⟨k₁, rfl⟩ := (discToBase_isSwitchingTime_iff hTM ha hf0 hs1 (le_trans (le_of_lt h12) hs2)).mp hsw1
      obtain ⟨k₂, rfl⟩ := (discToBase_isSwitchingTime_iff hTM ha hf0 (lt_trans hs1 h12) hs2).mp hsw2
      have hk : k₁ < k₂ := by exact_mod_cast h12
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk
      linarith
    · intro t₁ t₂ ht1 ht2 hlen hnv
      have ht1_nn : 0 ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        let u : ℝ := min t₂ (t₁ / 2)
        have hu1 : t₁ < u := lt_min (by linarith) (by linarith)
        have hu2 : u ≤ t₂ := min_le_left _ _
        have hu_neg : u < 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hv := hnv u hu1 hu2
        simp [discToBaseHistory, hu_neg, baseRobustSpec, BaseRobustState.isNormal] at hv
      let k : ℕ := Nat.floor t₁ + 1
      have hk1 : t₁ < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one t₁
      have hk2 : (k : ℝ) ≤ t₂ := by
        have := Nat.floor_le ht1_nn
        push_cast [k]; linarith
      refine ⟨(k : ℝ), hk1, hk2, ?_⟩
      exact (discToBase_isSwitchingTime_iff hTM ha hf0 (lt_trans ht1 hk1) (le_trans hk2 ht2)).mpr ⟨k, rfl⟩
  · -- Cond_10_16_c
    intro x a σ₁ σ₂ ha hf0 hσ2
    rcases hσ2 with ⟨hσ1, _, ⟨⟨h12, hσ2_le⟩, hsw2, _⟩⟩
    have hσ1_ge : a ≤ σ₁ := by
      rcases hσ1 with ⟨⟨h0, _⟩, rfl⟩ | ⟨_, ⟨h1, _⟩, _, _⟩
      · rw [h0]
      · exact le_of_lt h1
    have hσ1_nn : 0 ≤ σ₁ := le_trans ha hσ1_ge
    have hσ2_pos : 0 < σ₂ := lt_of_le_of_lt hσ1_nn h12
    obtain ⟨k, rfl⟩ := (discToBase_isSwitchingTime_iff hTM ha hf0 (by linarith) (by linarith)).mp hsw2
    cases k with
    | zero => simp at hσ2_pos
    | succ m =>
      have hm_in : a - 2 < (m : ℝ) ∧ (m : ℝ) ≤ a + 3 := by
        have hle : ((m + 1 : ℕ) : ℝ) ≤ a + 2 := by linarith
        have hge : a ≤ ((m + 1 : ℕ) : ℝ) := by linarith
        push_cast at hle hge
        exact ⟨by linarith, by linarith⟩
      have hnorm_m := (discToBase_normal_of_f0 hf0 (Nat.cast_nonneg m) hm_in.1 hm_in.2).1
      have hnorm_m1 := discToBase_normal_of_f0 hf0 (le_of_lt hσ2_pos) (by linarith) (by linarith)
      rw [Nat.floor_natCast] at hnorm_m hnorm_m1
      have hdet_eq : (η x (m + 1)).det = (Tr (η (x - (1 : ℤ)) m, η x m, η (x + (1 : ℤ)) m)).det := by
        by_contra hne
        exact hnorm_m1.2 ⟨Nat.succ_pos m, by simpa using hne⟩
      refine ⟨.normal (η x m), ⟨1 / 2, by norm_num, fun u hu1 hu2 => ?_⟩, ?_⟩
      · have hu_nn : 0 ≤ u := by push_cast at hu1; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hu_fl : Nat.floor u = m := by
          rw [Nat.floor_eq_iff hu_nn]; push_cast at hu1 hu2; exact ⟨by linarith, hu2⟩
        have hnu := (discToBase_normal_of_f0 hf0 hu_nn (by linarith) (by linarith)).1
        rwa [hu_fl] at hnu
      · refine ⟨.normal (η (x - (1 : ℤ)) m), .normal (η (x + (1 : ℤ)) m), (true, true),
          by simp [baseRobustSpec, BaseRobustState.isBad],
          by simp [baseRobustSpec, BaseRobustState.isBad],
          by simp [baseRobustSpec, BaseRobustState.isBad], ?_⟩
        rw [hnorm_m1.1]
        simp only [baseRobustSpec, BaseRobustState.detPart, BaseRobustState.toDetRand,
          Option.some.injEq]
        exact hdet_eq
  · -- Cond_10_16_d (vacuously true: `a + 1` is non-vacant under `f0`)
    constructor
    · intro x a σ₀ ha hf1 hσ0
      have hnorm := (discToBase_normal_of_f0 (f0_of_f1 hf1) (by linarith : (0 : ℝ) ≤ a + 1)
        (by linarith : a - 2 < a + 1) (by linarith : a + 1 ≤ a + 3)).1
      have hvac := hσ0.1
      rw [hnorm] at hvac
      exact absurd (by simp [BaseRobustState.isNormal]) hvac
    · intro x a σ₀ ha hf0 hσ0
      have hnorm := (discToBase_normal_of_f0 hf0 (by linarith : (0 : ℝ) ≤ a + 1)
        (by linarith : a - 2 < a + 1) (by linarith : a + 1 ≤ a + 3)).1
      have hvac := hσ0.1
      rw [hnorm] at hvac
      exact absurd (by simp [BaseRobustState.isNormal]) hvac
  · -- Cond_10_16_e (atomicity at `σ₂ = m + 1`, observation time `t' = m + 1/2`)
    intro x a σ₁ σ₂ ha hf1 hσ2
    have hf0 := f0_of_f1 hf1
    rcases hσ2 with ⟨hσ1, _, ⟨⟨h12, hσ2_le⟩, hsw2, hfirst2⟩⟩
    have hσ1_ge : a ≤ σ₁ := by
      rcases hσ1 with ⟨⟨h0, _⟩, rfl⟩ | ⟨_, ⟨h1, _⟩, _, _⟩
      · rw [h0]
      · exact le_of_lt h1
    have hσ1_nn : 0 ≤ σ₁ := le_trans ha hσ1_ge
    have hσ1_sw : (baseRobustSpec Tr).IsSwitchingTime (discToBaseHistory Tr η) x σ₁ := by
      rcases hσ1 with ⟨⟨_, _⟩, rfl⟩ | ⟨_, _, hsw, _⟩
      · exact (discToBase_isSwitchingTime_iff hTM ha hf0 (by linarith) (by linarith)).mpr ⟨0, Nat.cast_zero.symm⟩
      · exact hsw
    obtain ⟨k₁, rfl⟩ := (discToBase_isSwitchingTime_iff hTM ha hf0 (by linarith) (by linarith)).mp hσ1_sw
    obtain ⟨k₂, rfl⟩ := (discToBase_isSwitchingTime_iff hTM ha hf0 (by linarith) (by linarith)).mp hsw2
    have hk12 : k₁ < k₂ := by exact_mod_cast h12
    have hk2_eq : k₂ = k₁ + 1 := by
      by_contra hne
      have hlt : k₁ + 1 < k₂ := by omega
      have hlt_r : ((k₁ + 1 : ℕ) : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
      have hsw_mid := (discToBase_isSwitchingTime_iff hTM ha hf0
        (by push_cast; linarith) (by linarith)).mpr ⟨k₁ + 1, rfl⟩
      have hle := hfirst2 ((k₁ + 1 : ℕ) : ℝ)
        ⟨by push_cast; linarith, by linarith⟩ hsw_mid
      have : k₂ ≤ k₁ + 1 := by exact_mod_cast hle
      omega
    subst hk2_eq
    let t' : ℝ := (k₁ : ℝ) + 1 / 2
    have ht'_fl : Nat.floor t' = k₁ := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩
    have ht'_in : a - 2 < t' ∧ t' ≤ a + 3 := by
      have hle : ((k₁ + 1 : ℕ) : ℝ) ≤ a + 2 := by linarith
      push_cast at hle
      exact ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩
    have hnorm_at : ∀ y : ℤ, y ∈ ({x - 1, x, x + 1} : Finset ℤ) →
        discToBaseHistory Tr η y t' = .normal (η y k₁) := by
      intro y hy
      have hnot_bad : discToBaseHistory Tr η y t' ∉ (baseRobustSpec Tr).bad := by
        intro hbad
        have hmemD : ((y : ℝ), t') ∈ damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr η) :=
          ⟨y, rfl, hbad⟩
        have hmemW : ((y : ℝ), t') ∈ (W1 1 1 x a).toSet := by
          rw [STRect.mem_toSet]; simp only [W1, Nat.cast_one, mul_one]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          refine ⟨?_, ht'_in.1, ht'_in.2⟩
          rcases hy with rfl | rfl | rfl <;> push_cast <;> constructor <;> linarith
        exact Set.disjoint_left.mp hf1 hmemD hmemW
      have hno_err : ¬ discStepErr Tr η y k₁ := by
        intro herr
        apply hnot_bad
        have ht'_nn : ¬ (t' < 0) := by dsimp [t']; linarith [Nat.cast_nonneg (α := ℝ) k₁]
        simp [discToBaseHistory, ht'_nn, ht'_fl, herr, baseRobustSpec, BaseRobustState.isBad]
      have ht'_nn : ¬ (t' < 0) := by dsimp [t']; linarith [Nat.cast_nonneg (α := ℝ) k₁]
      simp [discToBaseHistory, ht'_nn, ht'_fl, hno_err]
    have htr := baseRobustSpec_trEval_of_normal Tr
      (hnorm_at (x - 1) (by simp)) (hnorm_at x (by simp)) (hnorm_at (x + 1) (by simp))
    have hnorm_k2 := discToBase_normal_of_f0 hf0 (Nat.cast_nonneg (k₁ + 1)) (by linarith) (by linarith)
    rw [Nat.floor_natCast] at hnorm_k2
    have hdet_eq : (η x (k₁ + 1)).det = (Tr (η (x - (1 : ℤ)) k₁, η x k₁, η (x + (1 : ℤ)) k₁)).det := by
      by_contra hne
      exact hnorm_k2.2 ⟨Nat.succ_pos k₁, by simpa using hne⟩
    refine ⟨t', by dsimp [t']; linarith, by dsimp [t']; push_cast; linarith, ?_⟩
    rw [htr, hnorm_k2.1]
    simp only [baseRobustSpec, BaseRobustState.detPart, Option.some.injEq]
    exact hdet_eq
  · -- Cond_10_16_f (at `t = a`, cell `x` is already non-vacant under `f1`)
    intro x a ha hf1 _ _
    have hnorm := (discToBase_normal_of_f0 (f0_of_f1 hf1) ha (by linarith) (by linarith)).1
    exact ⟨a, le_rfl, by linarith, by rw [hnorm]; simp [baseRobustSpec, BaseRobustState.isNormal]⟩

/-! #### Discrete-Time Coin-Tossing (`Cond_10_16_a`) & Headline Base-Level Theorems -/

/-- Trivial `Cond_10_16_a` with `ε' = 1 / 2` (holds unconditionally for EVERY random history
since `(1 / 2 + 1 / 2) ^ n = 1`). -/
theorem cond_10_16_a_half {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_hi : ℝ) (H : RandomHistory 0 S) :
    Cond_10_16_a spec B T_hi (1 / 2) H := by
  intro u _ n x a j _ _ E _
  have h1 : (1 / 2 + 1 / 2 : ℝ) ^ n = 1 := by norm_num
  rw [h1, mul_one]
  exact ENNReal.toReal_mono (measure_ne_top H.μ E) (measure_mono Set.inter_subset_left)

/-- Discrete coin-bias condition: for any `t₀ : ℕ`, any `E ∈ H.pastSigma t₀`, and any finite
set of distinct future space-time coordinates `(x_i, k_i)` (`k_i > t₀`) with target bits `j_i`,
`P(E ∩ ⋂_i {(η x_i k_i).rand = j_i}) ≤ P(E) * (1 / 2 + ε') ^ n`. -/
def IsCoinBiasedDiscrete {D : Type} (H : RandomDiscreteHistory 0 (DetRandState D)) (ε' : ℝ) : Prop :=
  ∀ (t₀ : ℕ) (E : Set H.Ω), @MeasurableSet H.Ω (H.pastSigma t₀) E →
  ∀ (n : ℕ) (x : Fin n → ℤ) (k : Fin n → ℕ) (j : Fin n → Bool),
    Function.Injective (fun i => (x i, k i)) →
    (∀ i : Fin n, t₀ < k i) →
    (H.μ (E ∩ ⋂ i : Fin n, { ω | (H.η ω (x i) (k i)).rand = j i })).toReal ≤
      (H.μ E).toReal * (1 / 2 + ε') ^ n

/-- Every `IsPCATrajectory P H` whose transition matrix `P` has `rand`-marginal `≤ 1 / 2 + ε'`
satisfies `IsCoinBiasedDiscrete H ε'`. (In particular, `detCoinMatrix Tr` has `ε' = 0`.) -/
theorem isCoinBiasedDiscrete_of_isPCATrajectory {D : Type} [Fintype D] [DecidableEq D]
    {P : TransitionMatrix (DetRandState D)} {ε' : ℝ} (hε' : 0 ≤ ε')
    (hCoin : ∀ (r : DetRandState D × DetRandState D × DetRandState D) (jb : Bool),
      ∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.rand = jb), P.prob s r ≤ 1 / 2 + ε')
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    IsCoinBiasedDiscrete H ε' := by
  classical
  -- Prove by strong induction on `N ≥ max k_i` using a Finset of triples `(x, k, j)`.
  have hgen : ∀ (N : ℕ) (t₀ : ℕ) (F : Finset (ℤ × ℕ × Bool)),
      (∀ p ∈ F, p.2.1 ≤ N) → (∀ p ∈ F, t₀ < p.2.1) →
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p.2.1 = q.2.1 → p = q) →
      ∀ (E : Set H.Ω), @MeasurableSet H.Ω (H.pastSigma t₀) E →
      (H.μ (E ∩ ⋂ p ∈ F, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 })).toReal ≤
        (H.μ E).toReal * (1 / 2 + ε') ^ F.card := by
    intro N
    induction N with
    | zero =>
      intro t₀ F hN ht₀ _ E _
      have hF0 : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; have := hN p hp; have := ht₀ p hp; omega
      subst hF0; simp
    | succ T ih =>
      intro t₀ F hN ht₀ huniq E hE
      let F_top := F.filter fun p => p.2.1 = T + 1
      let F_prev := F.filter fun p => p.2.1 ≠ T + 1
      have hprev_le : ∀ p ∈ F_prev, p.2.1 ≤ T := fun p hp => by
        have := hN p (Finset.mem_filter.mp hp).1; have := (Finset.mem_filter.mp hp).2; omega
      have hprev_gt : ∀ p ∈ F_prev, t₀ < p.2.1 := fun p hp => ht₀ p (Finset.mem_filter.mp hp).1
      have hprev_uniq : ∀ p ∈ F_prev, ∀ q ∈ F_prev, p.1 = q.1 → p.2.1 = q.2.1 → p = q :=
        fun p hp q hq => huniq p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      have hcard_add : F.card = F_prev.card + F_top.card := by
        have := Finset.card_filter_add_card_filter_not (s := F) (p := fun p => p.2.1 = T + 1)
        simpa [F_top, F_prev, add_comm] using this.symm
      by_cases htop_empty : F_top = ∅
      · have hFeq : F = F_prev := by
          ext p
          simp only [F_prev, Finset.mem_filter]
          exact ⟨fun hp => ⟨hp, fun hEq =>
            Finset.notMem_empty p (htop_empty ▸ Finset.mem_filter.mpr ⟨hp, hEq⟩)⟩, And.left⟩
        rw [hFeq]; exact ih t₀ F_prev hprev_le hprev_gt hprev_uniq E hE
      · have htop_ne : F_top.Nonempty := Finset.nonempty_iff_ne_empty.mpr htop_empty
        have ht₀_le_T : t₀ ≤ T := by
          obtain ⟨p, hp⟩ := htop_ne
          have := ht₀ p (Finset.mem_filter.mp hp).1; have := (Finset.mem_filter.mp hp).2; omega
        let E_prev : Set H.Ω := E ∩ ⋂ p ∈ F_prev, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 }
        have hE_prev_meas : @MeasurableSet H.Ω (H.pastSigma T) E_prev := by
          refine (H.pastSigma_mono ht₀_le_T E hE).inter (m := H.pastSigma T) ?_
          refine MeasurableSet.biInter (m := H.pastSigma T) F_prev.countable_toSet fun p hp => ?_
          have heq : { ω | (H.η ω p.1 p.2.1).rand = p.2.2 } =
              ⋃ s ∈ (Finset.univ.filter fun s : DetRandState D => s.rand = p.2.2),
                H.siteEq p.1 p.2.1 s := by
            ext ω; simp [RandomDiscreteHistory.siteEq]
          rw [heq]
          exact MeasurableSet.biUnion (m := H.pastSigma T) (Finset.countable_toSet _)
            fun s _ => measurableSet_pastSigma_siteEq H (hprev_le p hp) s
        have hE_prev_amb : MeasurableSet E_prev := pastSigma_le_ambient hMeas T E_prev hE_prev_meas
        let xs : Finset ℤ := F_top.image Prod.fst
        have hxs_ne : xs.Nonempty := htop_ne.image Prod.fst
        let xMin : ℤ := xs.min' hxs_ne
        let xMax : ℤ := xs.max' hxs_ne
        let x₀ : ℤ := xMin - 1
        let n : ℕ := (xMax - xMin).toNat + 1
        -- Target subset at each interior position `i : Fin n`: filtered by `jb` if `i` is in `F_top`, else `univ`.
        let allowed : Fin n → Finset (DetRandState D) := fun i =>
          if h : ∃ jb : Bool, (x₀ + (i.1 + 1 : ℤ), T + 1, jb) ∈ F_top then
            Finset.univ.filter fun s => s.rand = Classical.choose h
          else Finset.univ
        let I : Finset (Fin n) := Finset.univ.filter fun i =>
          ∃ jb : Bool, (x₀ + (i.1 + 1 : ℤ), T + 1, jb) ∈ F_top
        have hI_card : I.card = F_top.card := by
          have hinj_fst : Set.InjOn Prod.fst (F_top : Set (ℤ × ℕ × Bool)) := by
            intro p hp q hq hfst
            exact huniq p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hfst
              ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
          have hxs_card : xs.card = F_top.card := Finset.card_image_of_injOn hinj_fst
          rw [← hxs_card]
          refine Finset.card_bij (fun i _ => x₀ + (i.1 + 1 : ℤ)) ?_ ?_ ?_
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨jb, hmem⟩
            exact Finset.mem_image.mpr ⟨_, hmem, rfl⟩
          · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
            have hlo : xMin ≤ p.1 := Finset.min'_le xs p.1 hy
            have hhi : p.1 ≤ xMax := Finset.le_max' xs p.1 hy
            have hi_lt : (p.1 - xMin).toNat < n := by omega
            let i : Fin n := ⟨(p.1 - xMin).toNat, hi_lt⟩
            have hxe : x₀ + (i.1 + 1 : ℤ) = p.1 := by
              have : ((p.1 - xMin).toNat : ℤ) = p.1 - xMin := Int.toNat_of_nonneg (by omega)
              dsimp only [i, x₀]; omega
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, p.2.2, ?_⟩, hxe⟩
            have hp2 : p.2.1 = T + 1 := (Finset.mem_filter.mp hp).2
            have heqp : (x₀ + (i.1 + 1 : ℤ), T + 1, p.2.2) = p :=
              Prod.ext hxe (Prod.ext hp2.symm rfl)
            rwa [heqp]
        let prevEv : (Fin (n + 2) → DetRandState D) → Set H.Ω := fun r =>
          ⋂ j : Fin (n + 2), H.siteEq (x₀ + (j.1 : ℤ)) T (r j)
        let nextEv : (Fin n → DetRandState D) → Set H.Ω := fun s =>
          ⋂ i : Fin n, H.siteEq (x₀ + (i.1 + 1 : ℤ)) (T + 1) (s i)
        let S_all : Finset (Fin n → DetRandState D) := Fintype.piFinset allowed
        have hprev_meas : ∀ r, MeasurableSet (prevEv r) := fun r =>
          MeasurableSet.iInter fun j => hMeas (x₀ + (j.1 : ℤ)) T (r j)
        have hprev_disj : Pairwise fun r₁ r₂ => Disjoint (prevEv r₁) (prevEv r₂) := by
          intro r₁ r₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; apply hne; funext j
          exact (Set.mem_iInter.mp h1 j).symm.trans (Set.mem_iInter.mp h2 j)
        have hprev_univ : (⋃ r : Fin (n + 2) → DetRandState D, prevEv r) = Set.univ := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨fun j => H.η ω (x₀ + (j.1 : ℤ)) T, Set.mem_iInter.mpr fun j => rfl⟩
        have hsub : (E ∩ ⋂ p ∈ F, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 }) ⊆
            ⋃ r : Fin (n + 2) → DetRandState D, ⋃ s ∈ S_all, (nextEv s ∩ E_prev ∩ prevEv r) := by
          intro ω ⟨hωE, hωF⟩
          let r : Fin (n + 2) → DetRandState D := fun j => H.η ω (x₀ + (j.1 : ℤ)) T
          let s : Fin n → DetRandState D := fun i => H.η ω (x₀ + (i.1 + 1 : ℤ)) (T + 1)
          have hs_mem : s ∈ S_all := by
            rw [Fintype.mem_piFinset]
            intro i
            dsimp only [allowed]
            split_ifs with h
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
              have hp_top := Classical.choose_spec h
              exact Set.mem_iInter.mp (Set.mem_iInter.mp hωF _) (Finset.mem_filter.mp hp_top).1
            · exact Finset.mem_univ _
          refine Set.mem_iUnion.mpr ⟨r, Set.mem_biUnion hs_mem ⟨⟨Set.mem_iInter.mpr fun _ => rfl, ?_⟩,
            Set.mem_iInter.mpr fun _ => rfl⟩⟩
          exact ⟨hωE, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp =>
            Set.mem_iInter.mp (Set.mem_iInter.mp hωF p) (Finset.mem_filter.mp hp).1⟩
        have hper_r : ∀ r : Fin (n + 2) → DetRandState D,
            ∑ s ∈ S_all, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal ≤
              (1 / 2 + ε') ^ F_top.card * (H.μ (E_prev ∩ prevEv r)).toReal := by
          intro r
          have hsum_eq : ∑ s ∈ S_all, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal =
              (H.μ (E_prev ∩ prevEv r)).toReal *
                ∏ i : Fin n, ∑ q ∈ allowed i,
                  P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) := by
            have h1 : ∀ s ∈ S_all, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal =
                (H.μ (E_prev ∩ prevEv r)).toReal *
                  ∏ i : Fin n, P.prob (s i) (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) :=
              fun s _ => hPCA T x₀ n r s E_prev hE_prev_meas
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
            congr 1
            calc ∑ s ∈ S_all,
                  ∏ i : Fin n, P.prob (s i) (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩)
                = ∑ f : (∀ i : Fin n, allowed i),
                  ∏ i : Fin n, P.prob (f i).1 (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) := by
                  symm
                  refine Finset.sum_bij (fun (f : ∀ i : Fin n, allowed i) _ => fun i => (f i).1)
                    (fun f _ => Fintype.mem_piFinset.mpr fun i => (f i).2)
                    (fun f₁ _ f₂ _ h => funext fun i => Subtype.ext (congrFun h i))
                    (fun s hs => ⟨fun i => ⟨s i, Fintype.mem_piFinset.mp hs i⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
              _ = ∏ i : Fin n, ∑ q : allowed i,
                  P.prob q.1 (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) :=
                  (Fintype.prod_sum (fun i (q : allowed i) =>
                    P.prob q.1 (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩))).symm
              _ = ∏ i : Fin n, ∑ q ∈ allowed i,
                  P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) :=
                  Finset.prod_congr rfl fun i _ =>
                    Finset.sum_coe_sort (allowed i) (fun q =>
                      P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩))
          rw [hsum_eq, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          have hfac : ∀ i : Fin n,
              0 ≤ ∑ q ∈ allowed i, P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) ∧
              ∑ q ∈ allowed i, P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) ≤
                if i ∈ I then 1 / 2 + ε' else 1 := by
            intro i
            refine ⟨Finset.sum_nonneg fun q _ => P.nonneg q _, ?_⟩
            by_cases hi : i ∈ I
            · have hex : ∃ jb : Bool, (x₀ + (i.1 + 1 : ℤ), T + 1, jb) ∈ F_top := (Finset.mem_filter.mp hi).2
              simp only [allowed, hex, dite_true, hi, ite_true]
              exact hCoin _ _
            · have hnex : ¬ ∃ jb : Bool, (x₀ + (i.1 + 1 : ℤ), T + 1, jb) ∈ F_top := by
                intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              simp only [allowed, hnex, dite_false, hi, ite_false, P.sum_one, le_rfl]
          calc ∏ i : Fin n, ∑ q ∈ allowed i, P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩)
              ≤ ∏ i : Fin n, (if i ∈ I then 1 / 2 + ε' else (1 : ℝ)) :=
                prod_le_prod_nonneg Finset.univ _ _ (fun i _ => (hfac i).1) (fun i _ => (hfac i).2)
            _ = (1 / 2 + ε') ^ I.card := by
                rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
                congr 1; simp
            _ = (1 / 2 + ε') ^ F_top.card := by rw [hI_card]
        have hμ_le : H.μ (E ∩ ⋂ p ∈ F, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 }) ≤
            ∑ r : Fin (n + 2) → DetRandState D, ∑ s ∈ S_all, H.μ (nextEv s ∩ E_prev ∩ prevEv r) := by
          calc H.μ _ ≤ H.μ (⋃ r, ⋃ s ∈ S_all, (nextEv s ∩ E_prev ∩ prevEv r)) := measure_mono hsub
            _ ≤ ∑' r, H.μ (⋃ s ∈ S_all, (nextEv s ∩ E_prev ∩ prevEv r)) := measure_iUnion_le _
            _ = ∑ r, H.μ (⋃ s ∈ S_all, (nextEv s ∩ E_prev ∩ prevEv r)) := tsum_fintype _
            _ ≤ ∑ r, ∑ s ∈ S_all, H.μ (nextEv s ∩ E_prev ∩ prevEv r) :=
                Finset.sum_le_sum fun r _ => measure_biUnion_finset_le _ _
        have hsum_ne_top : (∑ r : Fin (n + 2) → DetRandState D,
            ∑ s ∈ S_all, H.μ (nextEv s ∩ E_prev ∩ prevEv r)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
        have hreal : (H.μ (E ∩ ⋂ p ∈ F, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 })).toReal ≤
            ∑ r : Fin (n + 2) → DetRandState D, ∑ s ∈ S_all, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal := by
          have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
          rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)] at h1
          simpa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] using h1
        have hpart_sum : ∑ r : Fin (n + 2) → DetRandState D, (H.μ (E_prev ∩ prevEv r)).toReal =
            (H.μ E_prev).toReal := by
          have hunion : E_prev = ⋃ r ∈ (Finset.univ : Finset (Fin (n + 2) → DetRandState D)),
              (E_prev ∩ prevEv r) := by
            rw [← Set.inter_iUnion₂]; simp [hprev_univ]
          have hdisj' : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (n + 2) → DetRandState D)) : Set _)
              (fun r => E_prev ∩ prevEv r) :=
            fun r₁ _ r₂ _ hne => (hprev_disj hne).mono Set.inter_subset_right Set.inter_subset_right
          have hμ_eq : H.μ E_prev = ∑ r : Fin (n + 2) → DetRandState D, H.μ (E_prev ∩ prevEv r) := by
            conv_lhs => rw [hunion]
            exact measure_biUnion_finset hdisj' fun r _ => hE_prev_amb.inter (hprev_meas r)
          rw [hμ_eq, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        have hih := ih t₀ F_prev hprev_le hprev_gt hprev_uniq E hE
        calc (H.μ (E ∩ ⋂ p ∈ F, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 })).toReal
            ≤ ∑ r, ∑ s ∈ S_all, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal := hreal
          _ ≤ ∑ r, ((1 / 2 + ε') ^ F_top.card * (H.μ (E_prev ∩ prevEv r)).toReal) :=
              Finset.sum_le_sum fun r _ => hper_r r
          _ = (1 / 2 + ε') ^ F_top.card * ∑ r, (H.μ (E_prev ∩ prevEv r)).toReal := by rw [Finset.mul_sum]
          _ = (1 / 2 + ε') ^ F_top.card * (H.μ E_prev).toReal := by rw [hpart_sum]
          _ ≤ (1 / 2 + ε') ^ F_top.card * ((H.μ E).toReal * (1 / 2 + ε') ^ F_prev.card) :=
              mul_le_mul_of_nonneg_left hih (pow_nonneg (by linarith) _)
          _ = (H.μ E).toReal * ((1 / 2 + ε') ^ F_prev.card * (1 / 2 + ε') ^ F_top.card) := by ring
          _ = (H.μ E).toReal * (1 / 2 + ε') ^ F.card := by rw [← pow_add, ← hcard_add]
  intro t₀ E hE n x k j hinj hk
  let F : Finset (ℤ × ℕ × Bool) := Finset.univ.image fun i : Fin n => (x i, k i, j i)
  have hinj3 : Function.Injective (fun i : Fin n => (x i, k i, j i)) := by
    intro i₁ i₂ heq
    have h1 : x i₁ = x i₂ := congrArg Prod.fst heq
    have h2 : k i₁ = k i₂ := congrArg (fun p : ℤ × ℕ × Bool => p.2.1) heq
    exact hinj (Prod.ext h1 h2)
  have hF_card : F.card = n := by
    rw [Finset.card_image_of_injective _ hinj3, Finset.card_univ, Fintype.card_fin]
  have huniq : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p.2.1 = q.2.1 → p = q := by
    intro p hp q hq h1 h2
    rcases Finset.mem_image.mp hp with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨i₂, _, rfl⟩
    have : i₁ = i₂ := hinj (Prod.ext h1 h2)
    subst this; rfl
  have hset_eq : (E ∩ ⋂ i : Fin n, { ω | (H.η ω (x i) (k i)).rand = j i }) =
      (E ∩ ⋂ p ∈ F, { ω | (H.η ω p.1 p.2.1).rand = p.2.2 }) := by
    ext ω
    simp only [F, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · intro h p ⟨i, hi⟩; subst hi; exact h i
    · intro h i; exact h (x i, k i, j i) ⟨i, rfl⟩
  rw [hset_eq, ← hF_card]
  exact hgen (F.sup (fun p => p.2.1)) t₀ F
    (fun p hp => Finset.le_sup (f := fun p : ℤ × ℕ × Bool => p.2.1) hp)
    (fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hk i)
    huniq E hE

/-- Under `IsCoinBiasedDiscrete H ε'`, the discrete base lift satisfies `Cond_10_16_a` with
bias `ε'` (in particular `ε' = 0` for fair coins!). -/
theorem discBase_cond_10_16_a_of_coinBiased {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {H : RandomDiscreteHistory 0 (DetRandState D)} {ε' : ℝ}
    (hCoin : IsCoinBiasedDiscrete H ε') :
    Cond_10_16_a (baseRobustSpec Tr) 1 1 ε' (discToBaseRandomHistory Tr H) := by
  intro u hu n x a j hDisj hTime E hE
  have hE_past : @MeasurableSet H.Ω (H.pastSigma (Nat.floor u)) E :=
    pastSigmaLT_discToBase_le Tr H hu E hE
  -- Every window has `a i ≥ u + 2 ≥ 2 > 0`, so `σ₂` under `f0` is deterministically `k i = ⌊a i⌋₊ + 2`.
  let k : Fin n → ℕ := fun i => Nat.floor (a i) + 2
  have ha_ge : ∀ i : Fin n, u + 2 ≤ a i := fun i => by
    have := (hTime i).2; simp only [W0, mul_one] at this; linarith
  have hk_gt : ∀ i : Fin n, Nat.floor u < k i := fun i => by
    have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu
    have h2 : a i < (Nat.floor (a i) : ℝ) + 1 := Nat.lt_floor_add_one (a i)
    have hlt : (Nat.floor u : ℝ) < (k i : ℝ) := by dsimp [k]; push_cast; linarith [ha_ge i]
    exact_mod_cast hlt
  have hinj : Function.Injective (fun i => (x i, k i)) := by
    intro i₁ i₂ heq
    by_contra hne
    have hmem : ∀ i : Fin n, ((x i : ℝ), (k i : ℝ)) ∈ (W0 1 1 (x i) (a i)).toSet := by
      intro i
      rw [STRect.mem_toSet]; simp only [W0, Nat.cast_one, mul_one]
      have hfl1 : (Nat.floor (a i) : ℝ) ≤ a i := Nat.floor_le (hTime i).1
      have hfl2 : a i < (Nat.floor (a i) : ℝ) + 1 := Nat.lt_floor_add_one (a i)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by dsimp [k]; push_cast; linarith, by dsimp [k]; push_cast; linarith⟩⟩
    have h1 := hmem i₁
    have h2 := hmem i₂
    have hx_eq : x i₁ = x i₂ := congrArg Prod.fst heq
    have hk_eq : k i₁ = k i₂ := congrArg Prod.snd heq
    have hpt : ((x i₁ : ℝ), (k i₁ : ℝ)) = ((x i₂ : ℝ), (k i₂ : ℝ)) := by rw [hx_eq, hk_eq]
    exact Set.disjoint_left.mp (hDisj i₁ i₂ hne) h1 (hpt ▸ h2)
  have hsub : (E ∩ ⋂ i : Fin n,
      { ω | f0 (baseRobustSpec Tr).bad 1 1 (x i) (a i) (discToBaseHistory Tr (H.η ω)) ∧
            ∃ σ₁ σ₂, (baseRobustSpec Tr).IsSigma2 1 (discToBaseHistory Tr (H.η ω)) (x i) (a i) σ₁ σ₂ ∧
              (baseRobustSpec Tr).randBit (discToBaseHistory Tr (H.η ω) (x i) σ₂) = j i }) ⊆
      (E ∩ ⋂ i : Fin n, { ω | (H.η ω (x i) (k i)).rand = j i }) := by
    intro ω ⟨hωE, hωI⟩
    refine ⟨hωE, Set.mem_iInter.mpr fun i => ?_⟩
    rcases Set.mem_iInter.mp hωI i with ⟨hf0, σ₁, σ₂, hσ2, hrand⟩
    have hai_pos : 0 < a i := by linarith [ha_ge i]
    have hai_ne0 : a i ≠ 0 := ne_of_gt hai_pos
    rcases hσ2 with ⟨hσ1, _, hfirst2⟩
    rcases hσ1 with ⟨⟨h0, _⟩, _⟩ | ⟨_, hfirst1⟩
    · exact absurd h0 hai_ne0
    · -- `σ₁ = ⌊a i⌋₊ + 1` and `σ₂ = ⌊a i⌋₊ + 2 = k i`.
      have hfl1 : (Nat.floor (a i) : ℝ) ≤ a i := Nat.floor_le (hTime i).1
      have hfl2 : a i < (Nat.floor (a i) : ℝ) + 1 := Nat.lt_floor_add_one (a i)
      let m₁ : ℕ := Nat.floor (a i) + 1
      have hm1_mem : (m₁ : ℝ) ∈ Set.Ioc (a i) (a i + 2 * 1) := by
        dsimp [m₁]; push_cast; exact ⟨hfl2, by linarith⟩
      have hm1_sw : (baseRobustSpec Tr).IsSwitchingTime (discToBaseHistory Tr (H.η ω)) (x i) (m₁ : ℝ) :=
        (discToBase_isSwitchingTime_iff hTM (hTime i).1 hf0 (by linarith [hm1_mem.1]) (by linarith [hm1_mem.2])).mpr
          ⟨m₁, rfl⟩
      obtain ⟨s₁_nat, hs1_eq⟩ := (discToBase_isSwitchingTime_iff hTM (hTime i).1 hf0
        (by linarith [hfirst1.1.1]) (by linarith [hfirst1.1.2])).mp hfirst1.2.1
      have hσ1_eq : σ₁ = (m₁ : ℝ) := by
        have hle1 : σ₁ ≤ (m₁ : ℝ) := hfirst1.2.2 _ hm1_mem hm1_sw
        have hgt : a i < (s₁_nat : ℝ) := hs1_eq ▸ hfirst1.1.1
        have hge : m₁ ≤ s₁_nat := by
          have : Nat.floor (a i) < s₁_nat := (Nat.floor_lt (hTime i).1).mpr hgt
          omega
        have hle2 : (m₁ : ℝ) ≤ σ₁ := by rw [hs1_eq]; exact_mod_cast hge
        exact le_antisymm hle1 hle2
      have hk_mem : (k i : ℝ) ∈ Set.Ioc σ₁ (a i + 2 * 1) := by
        rw [hσ1_eq]; dsimp [m₁, k]; push_cast; exact ⟨by linarith, by linarith⟩
      have hk_sw : (baseRobustSpec Tr).IsSwitchingTime (discToBaseHistory Tr (H.η ω)) (x i) (k i : ℝ) :=
        (discToBase_isSwitchingTime_iff hTM (hTime i).1 hf0 (by linarith [hk_mem.1, hm1_mem.1])
          (by linarith [hk_mem.2])).mpr ⟨k i, rfl⟩
      obtain ⟨s₂_nat, hs2_eq⟩ := (discToBase_isSwitchingTime_iff hTM (hTime i).1 hf0
        (by linarith [hfirst2.1.1, hfirst1.1.1]) (by linarith [hfirst2.1.2])).mp hfirst2.2.1
      have hσ2_eq : σ₂ = (k i : ℝ) := by
        have hle1 : σ₂ ≤ (k i : ℝ) := hfirst2.2.2 _ hk_mem hk_sw
        have hgt : (m₁ : ℝ) < (s₂_nat : ℝ) := by rw [← hs2_eq, ← hσ1_eq]; exact hfirst2.1.1
        have hge : k i ≤ s₂_nat := by
          have : m₁ < s₂_nat := by exact_mod_cast hgt
          dsimp [k, m₁] at *; omega
        have hle2 : (k i : ℝ) ≤ σ₂ := by rw [hs2_eq]; exact_mod_cast hge
        exact le_antisymm hle1 hle2
      rw [hσ2_eq] at hrand
      have hnorm := (discToBase_normal_of_f0 hf0 (Nat.cast_nonneg (k i))
        (by linarith [hk_mem.1, hm1_mem.1]) (by linarith [hk_mem.2])).1
      rw [hnorm, Nat.floor_natCast] at hrand
      exact hrand
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
  exact hCoin (Nat.floor u) E hE_past n x k j hinj hk_gt

/-- **Discrete-Time Base Level (`k = 1`, General Perturbed CA):**
Every measurable `ε`-perturbed discrete-time CA trajectory `H` (`0 ≤ ε`) with time-marking `Tr`
realizes `Sec10.RobustMedium` (`Rob(baseRobustSpec Tr, 1, 1, 1, 2*ε, 1/2)`). -/
theorem discBase_realizes_robustMedium {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {ε : ℝ} (hε : 0 ≤ ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    (baseRobustMedium Tr hTM 1 1 (2 * ε) (1 / 2) one_pos le_rfl (by linarith) (by norm_num)).IsTrajectory
      (discToBaseRandomHistory Tr H) :=
  ⟨fun _ _ => isBodyConfig_one _ _,
   by simpa [baseRobustMedium] using discBase_hasRestorationProperty hε hMeas hPert,
   cond_10_16_a_half _ 1 1 _,
   Filter.Eventually.of_forall fun ω => discBase_computation_deterministic hTM (H.η ω)⟩

/-- **Discrete-Time Base Level (`k = 1`, Perturbed CA with Fair / `ε'`-Biased Coins):**
Every measurable `ε`-perturbed discrete-time CA trajectory `H` (`0 ≤ ε`) with `IsCoinBiasedDiscrete H ε'`
(in particular `ε' = 0` for fair coins) realizes `Rob(baseRobustSpec Tr, 1, 1, 1, 2*ε, ε')`. -/
theorem discBase_realizes_robustMedium_coin {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H)
    (hCoin : IsCoinBiasedDiscrete H ε') :
    (baseRobustMedium Tr hTM 1 1 (2 * ε) ε' one_pos le_rfl (by linarith) hε').IsTrajectory
      (discToBaseRandomHistory Tr H) :=
  ⟨fun _ _ => isBodyConfig_one _ _,
   by simpa [baseRobustMedium] using discBase_hasRestorationProperty hε hMeas hPert,
   discBase_cond_10_16_a_of_coinBiased hTM hCoin,
   Filter.Eventually.of_forall fun ω => discBase_computation_deterministic hTM (H.η ω)⟩

/-- **Discrete-Time PCA Base Level (`k = 1`):**
Convenience wrapper combining `IsPCATrajectory P H`, `IsPerturbedCATrajectory Tr ε H`, and a
per-step coin-bias bound `≤ 1/2 + ε'` into `Rob(baseRobustSpec Tr, 1, 1, 1, 2*ε, ε')`. -/
theorem pcaCoin_realizes_robustMedium {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {P : TransitionMatrix (DetRandState D)} {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hCoin : ∀ r jb, (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.rand = jb),
      P.prob s r) ≤ 1 / 2 + ε')
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    (baseRobustMedium Tr hTM 1 1 (2 * ε) ε' one_pos le_rfl (by linarith) hε').IsTrajectory
      (discToBaseRandomHistory Tr H) :=
  discBase_realizes_robustMedium_coin hTM hε hε' hMeas hPert
    (isCoinBiasedDiscrete_of_isPCATrajectory hε' hCoin hMeas hPCA)

/-! ### Part 4: Continuous-Time Base Level (`k = 1`, `Prim-var` & Noisy `CCA` → `Sec10.RobustMedium`) -/

/-! #### Càdlàg & Adaptedness Helpers for State-Space Maps and Rational Characterizations -/

theorem isRightContLocalFin_map_state {S S' : Type*} {η : History 0 S}
    (hη : IsRightContLocalFin η) (f : S → S') :
    IsRightContLocalFin (fun x t => f (η x t)) where
  right_const x t ht := by
    obtain ⟨ε, hε, hrc⟩ := hη.right_const x t ht
    exact ⟨ε, hε, fun u h1 h2 => congrArg f (hrc u h1 h2)⟩
  left_const x t ht := by
    obtain ⟨s, ε, hε, hlc⟩ := hη.left_const x t ht
    exact ⟨f s, ε, hε, fun u h1 h2 => congrArg f (hlc u h1 h2)⟩
  locally_finite x a b ha := by
    refine (hη.locally_finite x a b ha).subset ?_
    intro t ⟨htab, htpos, hne⟩
    refine ⟨htab, htpos, fun heq => hne ?_⟩
    obtain ⟨s, ε, hε, hlc⟩ := hη.left_const x t htpos
    have hL1 : leftLimit η x t = s := leftLimit_eq_of_const_left hε hlc
    have hL2 : leftLimit (fun y u => f (η y u)) x t = f s :=
      leftLimit_eq_of_const_left hε fun u h1 h2 => congrArg f (hlc u h1 h2)
    rw [hL2, ← hL1, heq]

theorem IsAdaptedHistory.map_state {S S' : Type*} [Fintype S] {FH : FilteredHistory S}
    (hAd : IsAdaptedHistory FH) (f : S → S') :
    IsAdaptedHistory (FH.map fun η x t => f (η x t)) := by
  classical
  intro x t s' ht
  let S_pre : Finset S := Finset.univ.filter fun s => f s = s'
  have heq : { ω | f (FH.H.η ω x t) = s' } = ⋃ s ∈ S_pre, { ω | FH.H.η ω x t = s } := by
    ext ω
    simp only [S_pre, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h => ⟨FH.H.η ω x t, h, rfl⟩, fun ⟨s, h1, h2⟩ => h2 ▸ h1⟩
  change @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | f (FH.H.η ω x t) = s' }
  rw [heq]
  exact MeasurableSet.biUnion (m := FH.ℱ.sigma t) S_pre.countable_toSet fun s _ => hAd x t s ht

private theorem leftLimit_eq_iff_rat {S : Type*} {η : History 0 S}
    (hη : IsRightContLocalFin η) {x : ℤ} {t : ℝ} (ht : 0 < t) (s : S) :
    leftLimit η x t = s ↔
      ∃ N : ℕ, ∀ q : ℚ, max 0 (t - 1 / ((N : ℝ) + 1)) < (q : ℝ) → (q : ℝ) < t →
        η x (q : ℝ) = s := by
  obtain ⟨s₀, ε, hε, hlc⟩ := hη.left_const x t ht
  have hL : leftLimit η x t = s₀ := leftLimit_eq_of_const_left hε hlc
  rw [hL]
  constructor
  · rintro rfl
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun q hq1 hq2 => hlc (q : ℝ) ?_ hq2⟩
    have hle : t - 1 / ((N : ℝ) + 1) ≤ max 0 (t - 1 / ((N : ℝ) + 1)) := le_max_right _ _
    linarith
  · rintro ⟨N, hN⟩
    have hlt : max (max 0 (t - 1 / ((N : ℝ) + 1))) (t - ε) < t := by
      refine max_lt (max_lt ht ?_) (by linarith)
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 : η x (q : ℝ) = s := hN q (lt_of_le_of_lt (le_max_left _ _) hq1) hq2
    have h2 : η x (q : ℝ) = s₀ := hlc (q : ℝ) (lt_of_le_of_lt (le_max_right _ _) hq1) hq2
    exact h2.symm.trans h1

private theorem no_switch_Ioo_iff_rat {S : Type*} {η : History 0 S}
    (hη : IsRightContLocalFin η) {x : ℤ} {a b : ℝ} (ha : 0 ≤ a) (_hab : a < b) :
    (∀ u : ℝ, a < u → u < b → ¬ IsSwitchTime η x u) ↔
      (∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b → η x (q : ℝ) = η x a) := by
  constructor
  · intro hno q hq1 hq2
    exact hη.const_on_no_switch x ha (le_of_lt hq1)
      (fun u hu1 hu2 => hno u hu1 (lt_of_le_of_lt hu2 hq2)) (q : ℝ) (le_of_lt hq1) le_rfl
  · intro hrat
    have hconst : ∀ v : ℝ, a ≤ v → v < b → η x v = η x a := by
      intro v hv1 hv2
      by_cases hva : v = a
      · rw [hva]
      · obtain ⟨ε, hε, hrc⟩ := hη.right_const x v (le_trans ha hv1)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hv2 (by linarith : v < v + ε))
        have hqa : a < (q : ℝ) := lt_of_le_of_lt hv1 hq1
        have hqb : (q : ℝ) < b := lt_of_lt_of_le hq2 (min_le_left _ _)
        have hqe : (q : ℝ) < v + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
        exact (hrc (q : ℝ) (le_of_lt hq1) hqe).symm.trans (hrat q hqa hqb)
    intro u hu1 hu2 ⟨_, hne⟩
    have hL : leftLimit η x u = η x a :=
      leftLimit_eq_of_const_left (sub_pos.mpr hu1) fun v hv1 hv2 =>
        hconst v (by linarith) (lt_trans hv2 hu2)
    exact hne (hL.trans (hconst u (le_of_lt hu1) hu2).symm)

private theorem no_switch_Ioc_iff_rat {S : Type*} {η : History 0 S}
    (hη : IsRightContLocalFin η) {x : ℤ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∀ u : ℝ, a < u → u ≤ b → ¬ IsSwitchTime η x u) ↔
      (η x b = η x a ∧ ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b → η x (q : ℝ) = η x a) := by
  constructor
  · intro hno
    exact ⟨hη.const_on_no_switch x ha (le_of_lt hab) hno b (le_of_lt hab) le_rfl,
      (no_switch_Ioo_iff_rat hη ha hab).mp fun u hu1 hu2 => hno u hu1 (le_of_lt hu2)⟩
  · rintro ⟨hb, hrat⟩
    have hno_oo := (no_switch_Ioo_iff_rat hη ha hab).mpr hrat
    intro u hu1 hu2
    by_cases hub : u = b
    · subst hub
      intro ⟨_, hne⟩
      have hL : leftLimit η x u = η x a :=
        leftLimit_eq_of_const_left (sub_pos.mpr hab) fun v hv1 hv2 =>
          hη.const_on_no_switch x ha (by linarith)
            (fun w hw1 hw2 => hno_oo w hw1 (lt_of_le_of_lt hw2 hv2)) v (by linarith) le_rfl
      exact hne (hL.trans hb.symm)
    · exact hno_oo u hu1 (lt_of_le_of_ne hu2 hub)

private theorem measurableSet_sigma_leftLimit {S : Type*} [Fintype S] {FH : FilteredHistory S}
    (hAd : IsAdaptedHistory FH) (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (x : ℤ) {t : ℝ} (ht : 0 < t) (s : S) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | leftLimit (FH.H.η ω) x t = s } := by
  have heq : { ω | leftLimit (FH.H.η ω) x t = s } =
      ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : max 0 (t - 1 / ((N : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t),
        { ω | FH.H.η ω x (q : ℝ) = s } := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, and_imp]
    exact leftLimit_eq_iff_rat (hCad ω) ht s
  rw [heq]
  refine MeasurableSet.iUnion (m := FH.ℱ.sigma t) fun N =>
    MeasurableSet.iInter (m := FH.ℱ.sigma t) fun q =>
    MeasurableSet.iInter (m := FH.ℱ.sigma t) fun hq => ?_
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq.1)
  exact FH.ℱ.mono (le_of_lt hq.2) _ (hAd x (q : ℝ) s hq0)

private theorem measurableSet_sigma_isSwitchTime {S : Type*} [Fintype S] [DecidableEq S]
    {FH : FilteredHistory S} (hAd : IsAdaptedHistory FH) (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (x : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | IsSwitchTime (FH.H.η ω) x t } := by
  by_cases htpos : 0 < t
  · let DiffPairs : Finset (S × S) := Finset.univ.filter fun p => p.1 ≠ p.2
    have heq : { ω | IsSwitchTime (FH.H.η ω) x t } =
        ⋃ p ∈ DiffPairs,
          ({ ω | leftLimit (FH.H.η ω) x t = p.1 } ∩ { ω | FH.H.η ω x t = p.2 }) := by
      ext ω
      simp only [Set.mem_ofPred_eq, IsSwitchTime, htpos, true_and, Set.mem_iUnion, DiffPairs,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
      constructor
      · intro hne; exact ⟨(leftLimit (FH.H.η ω) x t, FH.H.η ω x t), hne, rfl, rfl⟩
      · rintro ⟨⟨s₁, s₂⟩, hne, h1, h2⟩; rw [h1, h2]; exact hne
    rw [heq]
    refine MeasurableSet.biUnion (m := FH.ℱ.sigma t) DiffPairs.countable_toSet fun p _ => ?_
    exact (measurableSet_sigma_leftLimit hAd hCad x htpos p.1).inter (m := FH.ℱ.sigma t)
      (hAd x t p.2 ht)
  · have hempty : { ω | IsSwitchTime (FH.H.η ω) x t } = ∅ := by
      ext ω; simp [IsSwitchTime, htpos]
    rw [hempty]; exact @MeasurableSet.empty FH.H.Ω (FH.ℱ.sigma t)

private theorem measurableSet_sigma_noSwitch_Ioo {S : Type*} [Fintype S] {FH : FilteredHistory S}
    (hAd : IsAdaptedHistory FH) (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (x : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma b)
      { ω | ∀ u : ℝ, a < u → u < b → ¬ IsSwitchTime (FH.H.η ω) x u } := by
  by_cases hlt : a < b
  · have heq : { ω | ∀ u : ℝ, a < u → u < b → ¬ IsSwitchTime (FH.H.η ω) x u } =
        ⋃ s : S, ({ ω | FH.H.η ω x a = s } ∩
          ⋂ q : ℚ, ⋂ (_ : a < (q : ℝ) ∧ (q : ℝ) < b), { ω | FH.H.η ω x (q : ℝ) = s }) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, and_imp]
      rw [no_switch_Ioo_iff_rat (hCad ω) ha hlt]
      constructor
      · intro h; exact ⟨FH.H.η ω x a, rfl, h⟩
      · rintro ⟨s, hs, h⟩ q hq1 hq2; rw [hs]; exact h q hq1 hq2
    rw [heq]
    refine MeasurableSet.iUnion (m := FH.ℱ.sigma b) fun s =>
      (FH.ℱ.mono hab _ (hAd x a s ha)).inter (m := FH.ℱ.sigma b) ?_
    refine MeasurableSet.iInter (m := FH.ℱ.sigma b) fun q =>
      MeasurableSet.iInter (m := FH.ℱ.sigma b) fun hq => ?_
    exact FH.ℱ.mono (le_of_lt hq.2) _ (hAd x (q : ℝ) s (le_trans ha (le_of_lt hq.1)))
  · have huniv : { ω | ∀ u : ℝ, a < u → u < b → ¬ IsSwitchTime (FH.H.η ω) x u } = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro u hu1 hu2; linarith
    rw [huniv]; exact @MeasurableSet.univ FH.H.Ω (FH.ℱ.sigma b)

private theorem measurableSet_sigma_noSwitch_Ioc {S : Type*} [Fintype S] {FH : FilteredHistory S}
    (hAd : IsAdaptedHistory FH) (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (x : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma b)
      { ω | ∀ u : ℝ, a < u → u ≤ b → ¬ IsSwitchTime (FH.H.η ω) x u } := by
  by_cases hlt : a < b
  · have heq : { ω | ∀ u : ℝ, a < u → u ≤ b → ¬ IsSwitchTime (FH.H.η ω) x u } =
        ⋃ s : S, ({ ω | FH.H.η ω x a = s } ∩ { ω | FH.H.η ω x b = s } ∩
          ⋂ q : ℚ, ⋂ (_ : a < (q : ℝ) ∧ (q : ℝ) < b), { ω | FH.H.η ω x (q : ℝ) = s }) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, and_imp]
      rw [no_switch_Ioc_iff_rat (hCad ω) ha hlt]
      constructor
      · rintro ⟨hb, h⟩; exact ⟨FH.H.η ω x a, ⟨rfl, hb⟩, h⟩
      · rintro ⟨s, ⟨hs, hb⟩, h⟩; exact ⟨hb.trans hs.symm, fun q hq1 hq2 => (h q hq1 hq2).trans hs.symm⟩
    rw [heq]
    refine MeasurableSet.iUnion (m := FH.ℱ.sigma b) fun s =>
      ((FH.ℱ.mono hab _ (hAd x a s ha)).inter (m := FH.ℱ.sigma b)
        (hAd x b s (le_trans ha hab))).inter (m := FH.ℱ.sigma b) ?_
    refine MeasurableSet.iInter (m := FH.ℱ.sigma b) fun q =>
      MeasurableSet.iInter (m := FH.ℱ.sigma b) fun hq => ?_
    exact FH.ℱ.mono (le_of_lt hq.2) _ (hAd x (q : ℝ) s (le_trans ha (le_of_lt hq.1)))
  · have huniv : { ω | ∀ u : ℝ, a < u → u ≤ b → ¬ IsSwitchTime (FH.H.η ω) x u } = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro u hu1 hu2; linarith
    rw [huniv]; exact @MeasurableSet.univ FH.H.Ω (FH.ℱ.sigma b)

/-! #### Causal Bad-Bit Lift for `Prim-var(Tr, 1, T_lo₁, T_hi₁, ε)` -/

/-- Causal lower-dwell-violation flag at `(x, t)`: `t > 0` is a switch preceded by another switch
within `< T_lo₁ / 2`. -/
def isBadDwPLb {D : Type} (T_lo₁ : ℝ) (η : History 0 (DetRandState D)) (x : ℤ) (t : ℝ) : Prop :=
  0 < t ∧ IsSwitchTime η x t ∧
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < t ∧ t - s₁ < T_lo₁ / 2 ∧ IsSwitchTime η x s₁

/-- Causal upper-dwell-violation flag at `(x, t)`: `t = k * δ + T_hi₁` is a grid endpoint with no
switch of `x` in `(k * δ, t]`. -/
def isBadDwPUb {D : Type} (T_hi₁ δ : ℚ) (η : History 0 (DetRandState D)) (x : ℤ) (t : ℝ) : Prop :=
  ∃ k : ℕ, t = ((k : ℚ) * δ : ℝ) + (T_hi₁ : ℝ) ∧
    ∀ u : ℝ, ((k : ℚ) * δ : ℝ) < u → u ≤ t → ¬ IsSwitchTime η x u

/-- Causal computation-validity predicate at `(x, t)`: there exists `t' ∈ (0, t - T_lo₁ / 2]` with
no switch of `x` in `[t', t)` such that `(η x t).det = (Tr (η(x-1, t'), η(x, t'), η(x+1, t'))).det`. -/
def isGoodComputCT {D : Type} (Tr : DetTr (DetRandState D)) (T_lo₁ : ℝ)
    (η : History 0 (DetRandState D)) (x : ℤ) (t : ℝ) : Prop :=
  ∃ t' : ℝ, 0 < t' ∧ t' ≤ t - T_lo₁ / 2 ∧
    (∀ u : ℝ, t' ≤ u → u < t → ¬ IsSwitchTime η x u) ∧
    (η x t).det = (Tr (η (x - (1 : ℤ)) t', η x t', η (x + (1 : ℤ)) t')).det

/-- Causal computation-failure flag at `(x, t)`. -/
def isBadComput {D : Type} (Tr : DetTr (DetRandState D)) (T_lo₁ : ℝ)
    (η : History 0 (DetRandState D)) (x : ℤ) (t : ℝ) : Prop :=
  0 < t ∧ IsSwitchTime η x t ∧ ¬ isGoodComputCT Tr T_lo₁ η x t

/-- Combined causal bad-bit predicate for continuous-time `Prim-var` histories. -/
def isBadCT {D : Type} (Tr : DetTr (DetRandState D)) (T_lo₁ : ℝ) (T_hi₁ δ : ℚ)
    (η : History 0 (DetRandState D)) (x : ℤ) (t : ℝ) : Prop :=
  isBadDwPLb T_lo₁ η x t ∨ isBadDwPUb T_hi₁ δ η x t ∨ isBadComput Tr T_lo₁ η x t

/-- Lift a continuous-time `DetRandState D` history to `BaseRobustState D` by setting `t < 0` to
`.vac` (non-bad) and flagging `t ≥ 0` with the causal bad-bit `isBadCT`. -/
noncomputable def primVarToBaseHistory {D : Type} (Tr : DetTr (DetRandState D))
    (T_lo₁ : ℝ) (T_hi₁ δ : ℚ) (η : History 0 (DetRandState D)) : History 0 (BaseRobustState D) :=
  fun x t =>
    if t < 0 then .vac
    else
      letI := Classical.propDecidable (isBadCT Tr T_lo₁ T_hi₁ δ η x t)
      if isBadCT Tr T_lo₁ T_hi₁ δ η x t then .bad (η x t) else .normal (η x t)

/-- Random-history lift for continuous-time `Prim-var` trajectories. -/
noncomputable def primVarToBaseRandomHistory {D : Type} (Tr : DetTr (DetRandState D))
    (T_lo₁ : ℝ) (T_hi₁ δ : ℚ) (H : RandomHistory 0 (DetRandState D)) :
    RandomHistory 0 (BaseRobustState D) where
  Ω := H.Ω
  μ := H.μ
  η := fun ω => primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (H.η ω)

private theorem isGoodComputCT_iff_rat {D : Type} {Tr : DetTr (DetRandState D)}
    {T_lo₁ : ℝ} (hT_lo : 0 < T_lo₁) {η : History 0 (DetRandState D)}
    (hη : IsRightContLocalFin η) {x : ℤ} {t : ℝ} :
    isGoodComputCT Tr T_lo₁ η x t ↔
      (0 < t - T_lo₁ / 2 ∧
        ¬ IsSwitchTime η x (t - T_lo₁ / 2) ∧
        (∀ u : ℝ, t - T_lo₁ / 2 < u → u < t → ¬ IsSwitchTime η x u) ∧
        (η x t).det = (Tr (η (x - (1 : ℤ)) (t - T_lo₁ / 2), η x (t - T_lo₁ / 2),
          η (x + (1 : ℤ)) (t - T_lo₁ / 2))).det) ∨
      (∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < t - T_lo₁ / 2 ∧
        ¬ IsSwitchTime η x (q : ℝ) ∧
        (∀ u : ℝ, (q : ℝ) < u → u < t → ¬ IsSwitchTime η x u) ∧
        (η x t).det = (Tr (η (x - (1 : ℤ)) (q : ℝ), η x (q : ℝ), η (x + (1 : ℤ)) (q : ℝ))).det) := by
  constructor
  · rintro ⟨t', ht'0, ht'le, hno, hdet⟩
    rcases eq_or_lt_of_le ht'le with rfl | ht'lt
    · left
      exact ⟨ht'0, hno (t - T_lo₁ / 2) le_rfl (by linarith), fun u hu1 hu2 => hno u (le_of_lt hu1) hu2, hdet⟩
    · right
      obtain ⟨εL, hεL, hrcL⟩ := hη.right_const (x - (1 : ℤ)) t' (le_of_lt ht'0)
      obtain ⟨ε0, hε0, hrc0⟩ := hη.right_const x t' (le_of_lt ht'0)
      obtain ⟨εR, hεR, hrcR⟩ := hη.right_const (x + (1 : ℤ)) t' (le_of_lt ht'0)
      let ε : ℝ := min εL (min ε0 εR)
      have hε : 0 < ε := lt_min hεL (lt_min hε0 hεR)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min ht'lt (by linarith : t' < t' + ε))
      have hq_lt : (q : ℝ) < t - T_lo₁ / 2 := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hq_eps : (q : ℝ) < t' + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
      have hqL : η (x - (1 : ℤ)) (q : ℝ) = η (x - (1 : ℤ)) t' :=
        hrcL (q : ℝ) (le_of_lt hq1) (lt_of_lt_of_le hq_eps (by dsimp [ε]; linarith [min_le_left εL (min ε0 εR)]))
      have hq0 : η x (q : ℝ) = η x t' :=
        hrc0 (q : ℝ) (le_of_lt hq1) (lt_of_lt_of_le hq_eps (by
          dsimp [ε]; linarith [min_le_right εL (min ε0 εR), min_le_left ε0 εR]))
      have hqR : η (x + (1 : ℤ)) (q : ℝ) = η (x + (1 : ℤ)) t' :=
        hrcR (q : ℝ) (le_of_lt hq1) (lt_of_lt_of_le hq_eps (by
          dsimp [ε]; linarith [min_le_right εL (min ε0 εR), min_le_right ε0 εR]))
      refine ⟨q, lt_trans ht'0 hq1, hq_lt, hno (q : ℝ) (le_of_lt hq1) (by linarith),
        fun u hu1 hu2 => hno u (le_of_lt (lt_trans hq1 hu1)) hu2, ?_⟩
      rw [hqL, hq0, hqR]; exact hdet
  · rintro (⟨hpos, hnsw, hno, hdet⟩ | ⟨q, hq0, hqlt, hnsw, hno, hdet⟩)
    · refine ⟨t - T_lo₁ / 2, hpos, le_rfl, fun u hu1 hu2 => ?_, hdet⟩
      rcases eq_or_lt_of_le hu1 with rfl | hlt
      · exact hnsw
      · exact hno u hlt hu2
    · refine ⟨(q : ℝ), hq0, le_of_lt hqlt, fun u hu1 hu2 => ?_, hdet⟩
      rcases eq_or_lt_of_le hu1 with rfl | hlt
      · exact hnsw
      · exact hno u hlt hu2

private theorem measurableSet_sigma_trMatch {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} {FH : FilteredHistory (DetRandState D)}
    (hAd : IsAdaptedHistory FH) (x : ℤ) {t' t : ℝ} (ht'0 : 0 ≤ t') (ht't : t' ≤ t) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma t)
      { ω | (FH.H.η ω x t).det =
        (Tr (FH.H.η ω (x - (1 : ℤ)) t', FH.H.η ω x t', FH.H.η ω (x + (1 : ℤ)) t')).det } := by
  let Good4 : Finset (DetRandState D × DetRandState D × DetRandState D × DetRandState D) :=
    Finset.univ.filter fun p => p.2.2.2.det = (Tr (p.1, p.2.1, p.2.2.1)).det
  have heq : { ω | (FH.H.η ω x t).det =
        (Tr (FH.H.η ω (x - (1 : ℤ)) t', FH.H.η ω x t', FH.H.η ω (x + (1 : ℤ)) t')).det } =
      ⋃ p ∈ Good4,
        ({ ω | FH.H.η ω (x - (1 : ℤ)) t' = p.1 } ∩ { ω | FH.H.η ω x t' = p.2.1 } ∩
         { ω | FH.H.η ω (x + (1 : ℤ)) t' = p.2.2.1 } ∩ { ω | FH.H.η ω x t = p.2.2.2 }) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Good4, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨(FH.H.η ω (x - (1 : ℤ)) t', FH.H.η ω x t', FH.H.η ω (x + (1 : ℤ)) t', FH.H.η ω x t),
        h, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨pL, p0, pR, pN⟩, h, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      rw [h1, h2, h3, h4]; exact h
  rw [heq]
  refine MeasurableSet.biUnion (m := FH.ℱ.sigma t) Good4.countable_toSet fun p _ => ?_
  exact (((FH.ℱ.mono ht't _ (hAd (x - (1 : ℤ)) t' p.1 ht'0)).inter (m := FH.ℱ.sigma t)
    (FH.ℱ.mono ht't _ (hAd x t' p.2.1 ht'0))).inter (m := FH.ℱ.sigma t)
    (FH.ℱ.mono ht't _ (hAd (x + (1 : ℤ)) t' p.2.2.1 ht'0))).inter (m := FH.ℱ.sigma t)
    (hAd x t p.2.2.2 (le_trans ht'0 ht't))

private theorem measurableSet_sigma_isBadCT {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) {T_lo₁ : ℝ} (hT_lo : 0 < T_lo₁)
    {T_hi₁ δ : ℚ} (hT_hi : T_lo₁ ≤ (T_hi₁ : ℝ)) (hδ : 0 < (δ : ℝ))
    {FH : FilteredHistory (DetRandState D)}
    (hAd : IsAdaptedHistory FH) (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (x : ℤ) {t : ℝ} (ht0 : 0 ≤ t) :
    @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t } := by
  have hm1 : @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | isBadDwPLb T_lo₁ (FH.H.η ω) x t } := by
    by_cases htpos : 0 < t
    · have heq : { ω | isBadDwPLb T_lo₁ (FH.H.η ω) x t } =
          { ω | IsSwitchTime (FH.H.η ω) x t } ∩
            ({ ω | ∀ u : ℝ, max 0 (t - T_lo₁ / 2) < u → u < t → ¬ IsSwitchTime (FH.H.η ω) x u })ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, isBadDwPLb, htpos, true_and, Set.mem_inter_iff,
          Set.mem_compl_iff, not_forall, not_not, and_congr_right_iff]
        intro _
        constructor
        · rintro ⟨s₁, hs1, hs1t, hdiff, hsw⟩
          exact ⟨s₁, max_lt hs1 (by linarith), hs1t, hsw⟩
        · rintro ⟨s₁, hmax, hs1t, hsw⟩
          exact ⟨s₁, lt_of_le_of_lt (le_max_left _ _) hmax, hs1t,
            by linarith [lt_of_le_of_lt (le_max_right _ _) hmax], hsw⟩
      rw [heq]
      refine (measurableSet_sigma_isSwitchTime hAd hCad x ht0).inter (m := FH.ℱ.sigma t) ?_
      refine MeasurableSet.compl (m := FH.ℱ.sigma t) ?_
      exact measurableSet_sigma_noSwitch_Ioo hAd hCad x (le_max_left _ _)
        (max_le ht0 (by linarith))
    · have hempty : { ω | isBadDwPLb T_lo₁ (FH.H.η ω) x t } = ∅ := by
        ext ω; simp [isBadDwPLb, htpos]
      rw [hempty]; exact @MeasurableSet.empty FH.H.Ω (FH.ℱ.sigma t)
  have hm2 : @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | isBadDwPUb T_hi₁ δ (FH.H.η ω) x t } := by
    by_cases hex : ∃ k : ℕ, t = ((k : ℚ) * δ : ℝ) + (T_hi₁ : ℝ)
    · obtain ⟨k, hk⟩ := hex
      have huniq : ∀ k' : ℕ, t = ((k' : ℚ) * δ : ℝ) + (T_hi₁ : ℝ) → k' = k := by
        intro k' hk'
        have hmul : (k' : ℝ) * (δ : ℝ) = (k : ℝ) * (δ : ℝ) := by
          push_cast at hk hk'; linarith
        have hq : (k' : ℝ) = (k : ℝ) := mul_right_cancel₀ (ne_of_gt hδ) hmul
        exact_mod_cast hq
      have heq : { ω | isBadDwPUb T_hi₁ δ (FH.H.η ω) x t } =
          { ω | ∀ u : ℝ, ((k : ℚ) * δ : ℝ) < u → u ≤ t → ¬ IsSwitchTime (FH.H.η ω) x u } := by
        ext ω
        simp only [Set.mem_ofPred_eq, isBadDwPUb]
        exact ⟨fun ⟨k', hk', h⟩ => huniq k' hk' ▸ h, fun h => ⟨k, hk, h⟩⟩
      rw [heq]
      have ha0 : (0 : ℝ) ≤ ((k : ℚ) * δ : ℝ) := by push_cast; positivity
      have hab : ((k : ℚ) * δ : ℝ) ≤ t := by rw [hk]; linarith
      exact measurableSet_sigma_noSwitch_Ioc hAd hCad x ha0 hab
    · have hempty : { ω | isBadDwPUb T_hi₁ δ (FH.H.η ω) x t } = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, isBadDwPUb, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩; exact hex ⟨k, hk⟩
      rw [hempty]; exact @MeasurableSet.empty FH.H.Ω (FH.ℱ.sigma t)
  have hm3 : @MeasurableSet FH.H.Ω (FH.ℱ.sigma t) { ω | isBadComput Tr T_lo₁ (FH.H.η ω) x t } := by
    by_cases htpos : 0 < t
    · have heq : { ω | isBadComput Tr T_lo₁ (FH.H.η ω) x t } =
          { ω | IsSwitchTime (FH.H.η ω) x t } ∩
            ({ ω | isGoodComputCT Tr T_lo₁ (FH.H.η ω) x t })ᶜ := by
        ext ω; simp [isBadComput, htpos]
      rw [heq]
      refine (measurableSet_sigma_isSwitchTime hAd hCad x ht0).inter (m := FH.ℱ.sigma t) ?_
      refine MeasurableSet.compl (m := FH.ℱ.sigma t) ?_
      have hgood_eq : { ω | isGoodComputCT Tr T_lo₁ (FH.H.η ω) x t } =
          ({ ω | 0 < t - T_lo₁ / 2 } ∩
            ({ ω | IsSwitchTime (FH.H.η ω) x (t - T_lo₁ / 2) })ᶜ ∩
            { ω | ∀ u : ℝ, t - T_lo₁ / 2 < u → u < t → ¬ IsSwitchTime (FH.H.η ω) x u } ∩
            { ω | (FH.H.η ω x t).det =
              (Tr (FH.H.η ω (x - (1 : ℤ)) (t - T_lo₁ / 2), FH.H.η ω x (t - T_lo₁ / 2),
                FH.H.η ω (x + (1 : ℤ)) (t - T_lo₁ / 2))).det }) ∪
          (⋃ q : ℚ, ⋃ (_ : 0 < (q : ℝ) ∧ (q : ℝ) < t - T_lo₁ / 2),
            ({ ω | IsSwitchTime (FH.H.η ω) x (q : ℝ) })ᶜ ∩
            { ω | ∀ u : ℝ, (q : ℝ) < u → u < t → ¬ IsSwitchTime (FH.H.η ω) x u } ∩
            { ω | (FH.H.η ω x t).det =
              (Tr (FH.H.η ω (x - (1 : ℤ)) (q : ℝ), FH.H.η ω x (q : ℝ),
                FH.H.η ω (x + (1 : ℤ)) (q : ℝ))).det }) := by
        ext ω
        rw [Set.mem_ofPred_eq, isGoodComputCT_iff_rat hT_lo (hCad ω)]
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, exists_prop, and_assoc]
      rw [hgood_eq]
      refine MeasurableSet.union (m := FH.ℱ.sigma t) ?_ ?_
      · by_cases hpos : 0 < t - T_lo₁ / 2
        · have hle : t - T_lo₁ / 2 ≤ t := by linarith
          have hset1 : { ω : FH.H.Ω | 0 < t - T_lo₁ / 2 } = Set.univ := by
            ext ω; simp [hpos]
          rw [hset1, Set.univ_inter]
          exact ((MeasurableSet.compl (m := FH.ℱ.sigma t)
            (FH.ℱ.mono hle _ (measurableSet_sigma_isSwitchTime hAd hCad x (le_of_lt hpos)))).inter
            (m := FH.ℱ.sigma t)
            (measurableSet_sigma_noSwitch_Ioo hAd hCad x (le_of_lt hpos) hle)).inter
            (m := FH.ℱ.sigma t)
            (measurableSet_sigma_trMatch hAd x (le_of_lt hpos) hle)
        · have hset1 : { ω : FH.H.Ω | 0 < t - T_lo₁ / 2 } = ∅ := by
            ext ω; simp [hpos]
          rw [hset1, Set.empty_inter, Set.empty_inter, Set.empty_inter]
          exact @MeasurableSet.empty FH.H.Ω (FH.ℱ.sigma t)
      · refine MeasurableSet.iUnion (m := FH.ℱ.sigma t) fun q =>
          MeasurableSet.iUnion (m := FH.ℱ.sigma t) fun hq => ?_
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hq.1
        have hqt : (q : ℝ) ≤ t := by linarith [hq.2]
        exact ((MeasurableSet.compl (m := FH.ℱ.sigma t)
          (FH.ℱ.mono hqt _ (measurableSet_sigma_isSwitchTime hAd hCad x hq0))).inter
          (m := FH.ℱ.sigma t)
          (measurableSet_sigma_noSwitch_Ioo hAd hCad x hq0 hqt)).inter
          (m := FH.ℱ.sigma t)
          (measurableSet_sigma_trMatch hAd x hq0 hqt)
    · have hempty : { ω | isBadComput Tr T_lo₁ (FH.H.η ω) x t } = ∅ := by
        ext ω; simp [isBadComput, htpos]
      rw [hempty]; exact @MeasurableSet.empty FH.H.Ω (FH.ℱ.sigma t)
  exact (hm1.union (m := FH.ℱ.sigma t) (hm2.union (m := FH.ℱ.sigma t) hm3))

/-- **Causality of the continuous-time `Prim-var` base lift:**
For every adapted càdlàg `FH`, `Sec10.pastSigmaLT (FH.map (primVarToBaseHistory ...)).H u ≤ FH.ℱ.strictPast u`. -/
theorem pastSigmaLT_primVarToBase_le {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) {T_lo₁ : ℝ} (hT_lo : 0 < T_lo₁)
    {T_hi₁ δ : ℚ} (hT_hi : T_lo₁ ≤ (T_hi₁ : ℝ)) (hδ : 0 < (δ : ℝ))
    {FH : FilteredHistory (DetRandState D)}
    (hAd : IsAdaptedHistory FH) (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (u : ℝ) (_hu : 0 ≤ u) :
    Sec10.pastSigmaLT (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H u ≤ FH.ℱ.strictPast u := by
  have _ : (0 : ℝ) ≤ (T_hi₁ : ℝ) := le_trans (le_of_lt hT_lo) hT_hi
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨x, t, s, ht0, htu, rfl⟩
  have hle : FH.ℱ.sigma t ≤ FH.ℱ.strictPast u :=
    le_iSup (f := fun t' : { r : ℝ // r < u } => FH.ℱ.sigma t'.1) ⟨t, htu⟩
  apply hle
  have hnot_lt : ¬ (t < 0) := not_lt_of_ge ht0
  have hbad_meas := measurableSet_sigma_isBadCT Tr hT_lo hT_hi hδ hAd hCad x ht0
  cases s with
  | vac =>
    have hempty : { ω | (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H.η ω x t = .vac } = ∅ := by
      refine Set.ext fun (ω : FH.H.Ω) => ?_
      change (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t = .vac) ↔ False
      by_cases hb : isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t <;>
        simp [primVarToBaseHistory, hnot_lt, hb]
    rw [hempty]; exact @MeasurableSet.empty FH.H.Ω (FH.ℱ.sigma t)
  | bad q =>
    have heq : { ω | (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H.η ω x t = .bad q } =
        { ω | isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t } ∩ { ω | FH.H.η ω x t = q } := by
      refine Set.ext fun (ω : FH.H.Ω) => ?_
      change (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t = .bad q) ↔
        (isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t ∧ FH.H.η ω x t = q)
      by_cases hb : isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t <;>
        simp [primVarToBaseHistory, hnot_lt, hb]
    rw [heq]
    exact hbad_meas.inter (m := FH.ℱ.sigma t) (hAd x t q ht0)
  | normal q =>
    have heq : { ω | (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H.η ω x t = .normal q } =
        ({ ω | isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t })ᶜ ∩ { ω | FH.H.η ω x t = q } := by
      refine Set.ext fun (ω : FH.H.Ω) => ?_
      change (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t = .normal q) ↔
        (¬ isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t ∧ FH.H.η ω x t = q)
      by_cases hb : isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x t <;>
        simp [primVarToBaseHistory, hnot_lt, hb]
    rw [heq]
    exact (MeasurableSet.compl (m := FH.ℱ.sigma t) hbad_meas).inter (m := FH.ℱ.sigma t)
      (hAd x t q ht0)

/-! #### Deterministic Computation Property (`Cond_10_16_b`–`f`) for Continuous-Time `Prim-var` Lift -/

private theorem primVarToBase_normal_of_f0 {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} {T_lo₁ : ℝ} {T_hi₁ δ : ℚ}
    {η : History 0 (DetRandState D)} {x : ℤ} {a : ℝ}
    (hf0 : f0 (baseRobustSpec Tr).bad 1 ((T_hi₁ : ℝ) + (δ : ℝ)) x a
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η))
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : a - 2 * ((T_hi₁ : ℝ) + (δ : ℝ)) < t)
    (ht2 : t ≤ a + 3 * ((T_hi₁ : ℝ) + (δ : ℝ))) :
    primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η x t = .normal (η x t) ∧
      ¬ isBadCT Tr T_lo₁ T_hi₁ δ η x t := by
  have hnot_lt : ¬ (t < 0) := not_lt_of_ge ht0
  have hnot_bad : primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η x t ∉ (baseRobustSpec Tr).bad := by
    intro hbad
    have hmemD : ((x : ℝ), t) ∈
        damageSet (baseRobustSpec Tr).bad (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) :=
      ⟨x, rfl, hbad⟩
    have hmemW : ((x : ℝ), t) ∈ (W0 1 ((T_hi₁ : ℝ) + (δ : ℝ)) x a).toSet := by
      rw [STRect.mem_toSet]; simp only [W0, Nat.cast_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨ht1, ht2⟩⟩
    exact Set.disjoint_left.mp hf0 hmemD hmemW
  have hno_err : ¬ isBadCT Tr T_lo₁ T_hi₁ δ η x t := by
    intro hb
    apply hnot_bad
    simp [primVarToBaseHistory, hnot_lt, hb, baseRobustSpec, BaseRobustState.isBad]
  exact ⟨by simp [primVarToBaseHistory, hnot_lt, hno_err], hno_err⟩

private theorem primVarToBase_hasLeftLimit_of_f0 {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} {T_lo₁ : ℝ} {T_hi₁ δ : ℚ}
    {η : History 0 (DetRandState D)} (hη : IsRightContLocalFin η) {x : ℤ} {a : ℝ}
    (hf0 : f0 (baseRobustSpec Tr).bad 1 ((T_hi₁ : ℝ) + (δ : ℝ)) x a
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η))
    {t : ℝ} (ht_pos : 0 < t)
    (ht1 : a - 2 * ((T_hi₁ : ℝ) + (δ : ℝ)) < t)
    (ht2 : t ≤ a + 3 * ((T_hi₁ : ℝ) + (δ : ℝ))) :
    RobustSpec.HasLeftLimit (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) x t
      (.normal (leftLimit η x t)) := by
  obtain ⟨s_prev, ε₁, hε₁, hlc⟩ := hη.left_const x t ht_pos
  have hL : leftLimit η x t = s_prev := leftLimit_eq_of_const_left hε₁ hlc
  rw [hL]
  let ε₀ : ℝ := min t (t - (a - 2 * ((T_hi₁ : ℝ) + (δ : ℝ))))
  have hε₀ : 0 < ε₀ := lt_min ht_pos (by linarith)
  refine ⟨min ε₀ ε₁ / 2, by positivity, fun u hu1 hu2 => ?_⟩
  have hu_pos : 0 < u := by
    have : min ε₀ ε₁ ≤ t := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hu_gt : a - 2 * ((T_hi₁ : ℝ) + (δ : ℝ)) < u := by
    have : min ε₀ ε₁ ≤ t - (a - 2 * ((T_hi₁ : ℝ) + (δ : ℝ))) :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hu_lc : t - ε₁ < u := by
    have : min ε₀ ε₁ ≤ ε₁ := min_le_right _ _
    linarith
  rw [(primVarToBase_normal_of_f0 hf0 (le_of_lt hu_pos) hu_gt (le_trans (le_of_lt hu2) ht2)).1,
    hlc u hu_lc hu2]

private theorem primVarToBase_isSwitchingTime_iff {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} {T_lo₁ : ℝ} {T_hi₁ δ : ℚ}
    {η : History 0 (DetRandState D)} (hη : IsRightContLocalFin η) {x : ℤ} {a : ℝ}
    (hf0 : f0 (baseRobustSpec Tr).bad 1 ((T_hi₁ : ℝ) + (δ : ℝ)) x a
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η))
    {t : ℝ}
    (ht1 : a - 2 * ((T_hi₁ : ℝ) + (δ : ℝ)) < t)
    (ht2 : t ≤ a + 3 * ((T_hi₁ : ℝ) + (δ : ℝ))) :
    (baseRobustSpec Tr).IsSwitchingTime (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) x t ↔
      (t = 0 ∨ IsSwitchTime η x t) := by
  constructor
  · rintro (⟨rfl, _⟩ | ⟨ht_pos, s_prev, hLL1, hne⟩)
    · exact Or.inl rfl
    · right
      have hLL2 := primVarToBase_hasLeftLimit_of_f0 hη hf0 ht_pos ht1 ht2
      have hsp : s_prev = .normal (leftLimit η x t) := by
        rcases hLL1 with ⟨δ₁, hδ₁, h1⟩
        rcases hLL2 with ⟨δ₂, hδ₂, h2⟩
        let u := t - min δ₁ δ₂ / 2
        have h1' := h1 u (by dsimp only [u]; linarith [min_le_left δ₁ δ₂])
          (by dsimp only [u]; linarith [lt_min hδ₁ hδ₂])
        have h2' := h2 u (by dsimp only [u]; linarith [min_le_right δ₁ δ₂])
          (by dsimp only [u]; linarith [lt_min hδ₁ hδ₂])
        exact h1'.symm.trans h2'
      rw [hsp, (primVarToBase_normal_of_f0 hf0 (le_of_lt ht_pos) ht1 ht2).1] at hne
      exact ⟨ht_pos, fun heq => hne (congrArg BaseRobustState.normal heq)⟩
  · rintro (rfl | ⟨ht_pos, hne⟩)
    · left
      refine ⟨rfl, ?_⟩
      rw [(primVarToBase_normal_of_f0 hf0 le_rfl ht1 ht2).1]
      simp [baseRobustSpec, BaseRobustState.isNormal]
    · right
      refine ⟨ht_pos, .normal (leftLimit η x t),
        primVarToBase_hasLeftLimit_of_f0 hη hf0 ht_pos ht1 ht2, ?_⟩
      rw [(primVarToBase_normal_of_f0 hf0 (le_of_lt ht_pos) ht1 ht2).1]
      intro heq
      exact hne (BaseRobustState.normal.inj heq)

/-- **Deterministic Computation Property (Conditions 10.16(b)–(f)) for `primVarToBaseHistory`:**
Holds on EVERY `IsRightContLocalFin` sample path `η`. -/
theorem primVarBase_computation_deterministic {D : Type} [Nonempty D]
    {Tr : DetTr (DetRandState D)} {T_lo₁ : ℝ} {T_hi₁ δ : ℚ}
    (hT_lo : 0 < T_lo₁) (hT_hi : T_lo₁ ≤ (T_hi₁ : ℝ)) (hδ : 0 < (δ : ℝ))
    {η : History 0 (DetRandState D)} (hη : IsRightContLocalFin η) :
    Cond_10_16_b (baseRobustSpec Tr) 1 (T_lo₁ / 2) ((T_hi₁ : ℝ) + (δ : ℝ))
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) ∧
    Cond_10_16_c (baseRobustSpec Tr) 1 ((T_hi₁ : ℝ) + (δ : ℝ))
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) ∧
    Cond_10_16_d (baseRobustSpec Tr) 1 (T_lo₁ / 2) ((T_hi₁ : ℝ) + (δ : ℝ))
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) ∧
    Cond_10_16_e (baseRobustSpec Tr) 1 (T_lo₁ / 2) ((T_hi₁ : ℝ) + (δ : ℝ))
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) ∧
    Cond_10_16_f (baseRobustSpec Tr) 1 ((T_hi₁ : ℝ) + (δ : ℝ))
      (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) := by
  let T_hi₂ : ℝ := (T_hi₁ : ℝ) + (δ : ℝ)
  have hThi2_pos : 0 < T_hi₂ := by dsimp [T_hi₂]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Cond_10_16_b
    intro x a ha hf0
    constructor
    · -- Lower dwell bound `T_lo₁ / 2 ≤ s₂ - s₁`
      intro s₁ s₂ hs1 h12 hs2 hsw1 hsw2
      have hsw1' := (primVarToBase_isSwitchingTime_iff hη hf0 hs1 (le_trans (le_of_lt h12) hs2)).mp hsw1
      have hsw2' := (primVarToBase_isSwitchingTime_iff hη hf0 (lt_trans hs1 h12) hs2).mp hsw2
      have hs1_nn : 0 ≤ s₁ := by
        rcases hsw1' with rfl | h
        · exact le_rfl
        · exact le_of_lt h.1
      have hs2_pos : 0 < s₂ := lt_of_le_of_lt hs1_nn h12
      have hsw2_eta : IsSwitchTime η x s₂ := by
        rcases hsw2' with rfl | h
        · linarith
        · exact h
      rcases hsw1' with rfl | hsw1_eta
      · -- `s₁ = 0 < s₂`: let `s₂'` be the first switch `> 0` (`s₂' ≤ s₂`).
        obtain ⟨s₂', ⟨hs2'_pos, hs2'_le⟩, hfirst⟩ :=
          hη.exists_firstSwitchAfter_le x le_rfl ⟨s₂, ⟨hs2_pos, le_rfl⟩, hsw2_eta⟩
        have hs2'_sw : IsSwitchTime η x s₂' := (firstSwitchAfter_eq_some_iff.mp hfirst).2.1
        have hno_bad := (primVarToBase_normal_of_f0 hf0 (le_of_lt hs2'_pos)
          (lt_trans hs1 hs2'_pos) (le_trans hs2'_le hs2)).2
        have hnot_comp : ¬ isBadComput Tr T_lo₁ η x s₂' := fun hc => hno_bad (Or.inr (Or.inr hc))
        have hgood : isGoodComputCT Tr T_lo₁ η x s₂' := by
          by_contra hng
          exact hnot_comp ⟨hs2'_pos, hs2'_sw, hng⟩
        rcases hgood with ⟨t', ht'0, ht'le, _, _⟩
        linarith
      · -- `0 < s₁ < s₂`: use `¬ isBadDwPLb` at `s₂`.
        have hno_bad := (primVarToBase_normal_of_f0 hf0 (le_of_lt hs2_pos)
          (lt_trans hs1 h12) hs2).2
        have hnot_lb : ¬ isBadDwPLb T_lo₁ η x s₂ := fun hlb => hno_bad (Or.inl hlb)
        by_contra hlt
        push Not at hlt
        exact hnot_lb ⟨hs2_pos, hsw2_eta, s₁, hsw1_eta.1, h12, hlt, hsw1_eta⟩
    · -- Upper dwell bound: any non-vacant `(t₁, t₂]` of length `> T_hi₁ + δ` contains a switch.
      intro t₁ t₂ ht1 ht2 hlen hnv
      have ht1_nn : 0 ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        let u : ℝ := min t₂ (t₁ / 2)
        have hu1 : t₁ < u := lt_min (by linarith) (by linarith)
        have hu2 : u ≤ t₂ := min_le_left _ _
        have hu_neg : u < 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hv := hnv u hu1 hu2
        simp [primVarToBaseHistory, hu_neg, baseRobustSpec, BaseRobustState.isNormal] at hv
      let k : ℕ := Nat.floor (t₁ / (δ : ℝ)) + 1
      have hk_gt : t₁ < ((k : ℚ) * δ : ℝ) := by
        have h1 : t₁ / (δ : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
        have h2 : t₁ < (k : ℝ) * (δ : ℝ) := (div_lt_iff₀ hδ).mp h1
        simpa [Rat.cast_mul, Rat.cast_natCast] using h2
      have hk_le : ((k : ℚ) * δ : ℝ) ≤ t₁ + (δ : ℝ) := by
        have h1 : (Nat.floor (t₁ / (δ : ℝ)) : ℝ) ≤ t₁ / (δ : ℝ) := Nat.floor_le (div_nonneg ht1_nn (le_of_lt hδ))
        have h2 : (Nat.floor (t₁ / (δ : ℝ)) : ℝ) * (δ : ℝ) ≤ t₁ := (le_div_iff₀ hδ).mp h1
        have h3 : ((k : ℚ) * δ : ℝ) = (Nat.floor (t₁ / (δ : ℝ)) : ℝ) * (δ : ℝ) + (δ : ℝ) := by
          dsimp [k]; push_cast; ring
        linarith
      let t_end : ℝ := ((k : ℚ) * δ : ℝ) + (T_hi₁ : ℝ)
      have ht_end_pos : 0 < t_end := by dsimp [t_end]; linarith
      have ht_end_lt : t_end < t₂ := by dsimp [t_end, T_hi₂] at *; linarith
      have hno_bad := (primVarToBase_normal_of_f0 hf0 (le_of_lt ht_end_pos)
        (by dsimp [t_end]; linarith) (le_of_lt (lt_of_lt_of_le ht_end_lt ht2))).2
      have hnot_ub : ¬ isBadDwPUb T_hi₁ δ η x t_end := fun hub => hno_bad (Or.inr (Or.inl hub))
      have hex_sw : ∃ u : ℝ, ((k : ℚ) * δ : ℝ) < u ∧ u ≤ t_end ∧ IsSwitchTime η x u := by
        by_contra hnone
        push Not at hnone
        exact hnot_ub ⟨k, rfl, hnone⟩
      rcases hex_sw with ⟨u, hu1, hu2, hsw_u⟩
      refine ⟨u, lt_trans hk_gt hu1, le_of_lt (lt_of_le_of_lt hu2 ht_end_lt), ?_⟩
      exact (primVarToBase_isSwitchingTime_iff hη hf0 (lt_trans ht1 (lt_trans hk_gt hu1))
        (le_trans (le_of_lt (lt_of_le_of_lt hu2 ht_end_lt)) ht2)).mpr (Or.inr hsw_u)
  · -- Cond_10_16_c (legality at `σ₂` under `f0`)
    intro x a σ₁ σ₂ ha hf0 hσ2
    rcases hσ2 with ⟨hσ1, _, ⟨⟨h12, hσ2_le⟩, hsw2, _⟩⟩
    have hσ1_ge : a ≤ σ₁ := by
      rcases hσ1 with ⟨⟨h0, _⟩, rfl⟩ | ⟨_, ⟨h1, _⟩, _, _⟩
      · rw [h0]
      · exact le_of_lt h1
    have hσ1_nn : 0 ≤ σ₁ := le_trans ha hσ1_ge
    have hσ2_pos : 0 < σ₂ := lt_of_le_of_lt hσ1_nn h12
    have hσ2_in1 : a - 2 * T_hi₂ < σ₂ := by dsimp [T_hi₂] at *; linarith
    have hσ2_in2 : σ₂ ≤ a + 3 * T_hi₂ := by dsimp [T_hi₂] at *; linarith
    have hsw2_eta : IsSwitchTime η x σ₂ := by
      rcases (primVarToBase_isSwitchingTime_iff hη hf0 hσ2_in1 hσ2_in2).mp hsw2 with rfl | h
      · linarith
      · exact h
    have hnorm := primVarToBase_normal_of_f0 hf0 (le_of_lt hσ2_pos) hσ2_in1 hσ2_in2
    have hgood : isGoodComputCT Tr T_lo₁ η x σ₂ := by
      by_contra hng
      exact hnorm.2 (Or.inr (Or.inr ⟨hσ2_pos, hsw2_eta, hng⟩))
    rcases hgood with ⟨t', ht'0, ht'le, hno_sw, hdet_eq⟩
    have hL_eq : leftLimit η x σ₂ = η x t' :=
      leftLimit_eq_of_const_left (by linarith : 0 < σ₂ - t') fun u hu1 hu2 =>
        hη.const_on_no_switch x (le_of_lt ht'0) (by linarith)
          (fun w hw1 hw2 => hno_sw w (le_of_lt hw1) (lt_of_le_of_lt hw2 hu2)) u (by linarith) le_rfl
    have hLL := primVarToBase_hasLeftLimit_of_f0 hη hf0 hσ2_pos hσ2_in1 hσ2_in2
    rw [hL_eq] at hLL
    refine ⟨.normal (η x t'), hLL, ?_⟩
    refine ⟨.normal (η (x - (1 : ℤ)) t'), .normal (η (x + (1 : ℤ)) t'), (true, true),
      by simp [baseRobustSpec, BaseRobustState.isBad],
      by simp [baseRobustSpec, BaseRobustState.isBad],
      by simp [baseRobustSpec, BaseRobustState.isBad], ?_⟩
    rw [hnorm.1]
    simp only [baseRobustSpec, BaseRobustState.detPart, BaseRobustState.toDetRand,
      Option.some.injEq]
    exact hdet_eq
  · -- Cond_10_16_d (vacuously true: `a + T_hi₂ ≥ 0` is non-vacant under `f0`)
    constructor
    · intro x a σ₀ ha hf1 hσ0
      have hnorm := (primVarToBase_normal_of_f0 (f0_of_f1 hf1) (by linarith : 0 ≤ a + T_hi₂)
        (by dsimp [T_hi₂]; linarith) (by dsimp [T_hi₂]; linarith)).1
      have hvac := hσ0.1
      rw [hnorm] at hvac
      exact absurd (by simp [BaseRobustState.isNormal]) hvac
    · intro x a σ₀ ha hf0 hσ0
      have hnorm := (primVarToBase_normal_of_f0 hf0 (by linarith : 0 ≤ a + T_hi₂)
        (by dsimp [T_hi₂]; linarith) (by dsimp [T_hi₂]; linarith)).1
      have hvac := hσ0.1
      rw [hnorm] at hvac
      exact absurd (by simp [BaseRobustState.isNormal]) hvac
  · -- Cond_10_16_e (atomicity at `σ₂` under `f1`)
    intro x a σ₁ σ₂ ha hf1 hσ2
    have hf0 := f0_of_f1 hf1
    rcases hσ2 with ⟨hσ1, _, ⟨⟨h12, hσ2_le⟩, hsw2, _⟩⟩
    have hσ1_ge : a ≤ σ₁ := by
      rcases hσ1 with ⟨⟨h0, _⟩, rfl⟩ | ⟨_, ⟨h1, _⟩, _, _⟩
      · rw [h0]
      · exact le_of_lt h1
    have hσ1_nn : 0 ≤ σ₁ := le_trans ha hσ1_ge
    have hσ2_pos : 0 < σ₂ := lt_of_le_of_lt hσ1_nn h12
    have hσ1_sw : (baseRobustSpec Tr).IsSwitchingTime (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) x σ₁ := by
      rcases hσ1 with ⟨⟨h0, _⟩, rfl⟩ | ⟨_, _, hsw, _⟩
      · exact (primVarToBase_isSwitchingTime_iff hη hf0 (by linarith)
          (by linarith)).mpr (Or.inl rfl)
      · exact hsw
    have hσ1_sw' := (primVarToBase_isSwitchingTime_iff hη hf0 (by linarith)
      (by linarith)).mp hσ1_sw
    have hσ2_in1 : a - 2 * T_hi₂ < σ₂ := by dsimp [T_hi₂] at *; linarith
    have hσ2_in2 : σ₂ ≤ a + 3 * T_hi₂ := by dsimp [T_hi₂] at *; linarith
    have hsw2_eta : IsSwitchTime η x σ₂ := by
      rcases (primVarToBase_isSwitchingTime_iff hη hf0 hσ2_in1 hσ2_in2).mp hsw2 with rfl | h
      · linarith
      · exact h
    have hnorm2 := primVarToBase_normal_of_f0 hf0 (le_of_lt hσ2_pos) hσ2_in1 hσ2_in2
    have hgood : isGoodComputCT Tr T_lo₁ η x σ₂ := by
      by_contra hng
      exact hnorm2.2 (Or.inr (Or.inr ⟨hσ2_pos, hsw2_eta, hng⟩))
    rcases hgood with ⟨t', ht'0, ht'le, hno_sw, hdet_eq⟩
    have hσ1_lt_t' : σ₁ < t' := by
      rcases hσ1_sw' with rfl | hsw1_eta
      · exact ht'0
      · by_contra hle
        push Not at hle
        exact hno_sw σ₁ hle h12 hsw1_eta
    have ht'_in : a - 2 * T_hi₂ < t' ∧ t' ≤ a + 3 * T_hi₂ :=
      ⟨by dsimp [T_hi₂] at *; linarith, by dsimp [T_hi₂] at *; linarith⟩
    have hnorm_at : ∀ y : ℤ, y ∈ ({x - (1 : ℤ), x, x + (1 : ℤ)} : Finset ℤ) →
        primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η y t' = .normal (η y t') := by
      intro y hy
      have hnot_bad : primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η y t' ∉ (baseRobustSpec Tr).bad := by
        intro hbad
        have hmemD : ((y : ℝ), t') ∈
            damageSet (baseRobustSpec Tr).bad (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ η) :=
          ⟨y, rfl, hbad⟩
        have hmemW : ((y : ℝ), t') ∈ (W1 1 T_hi₂ x a).toSet := by
          rw [STRect.mem_toSet]; simp only [W1, Nat.cast_one]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          refine ⟨?_, ht'_in.1, ht'_in.2⟩
          rcases hy with rfl | rfl | rfl <;> push_cast <;> constructor <;> linarith
        exact Set.disjoint_left.mp hf1 hmemD hmemW
      have hnot_lt : ¬ (t' < 0) := not_lt_of_ge (le_of_lt ht'0)
      have hno_err : ¬ isBadCT Tr T_lo₁ T_hi₁ δ η y t' := by
        intro hb; apply hnot_bad
        simp [primVarToBaseHistory, hnot_lt, hb, baseRobustSpec, BaseRobustState.isBad]
      simp [primVarToBaseHistory, hnot_lt, hno_err]
    have htr := baseRobustSpec_trEval_of_normal Tr
      (hnorm_at (x - (1 : ℤ)) (by simp)) (hnorm_at x (by simp)) (hnorm_at (x + (1 : ℤ)) (by simp))
    refine ⟨t', hσ1_lt_t', by linarith, ?_⟩
    rw [htr, hnorm2.1]
    simp only [baseRobustSpec, BaseRobustState.detPart, Option.some.injEq]
    exact hdet_eq
  · -- Cond_10_16_f (at `t = a ≥ 0`, cell `x` is already non-vacant under `f1`)
    intro x a ha hf1 _ _
    have hnorm := (primVarToBase_normal_of_f0 (f0_of_f1 hf1) ha
      (by linarith) (by linarith)).1
    exact ⟨a, le_rfl, by linarith, by rw [hnorm]; simp [baseRobustSpec, BaseRobustState.isNormal]⟩

/-! #### Continuous-Time Base Restoration Property (Condition 10.4) -/

/-- Number of `δ`-grid offsets covering `c + V(1, T_hi₁ + δ)` inside `c + 13 V(1, T_hi₁ + δ)`. -/
noncomputable def ctRestorGridCount (T_hi₁ δ : ℚ) : ℕ :=
  Nat.ceil (4 * ((T_hi₁ : ℝ) + (δ : ℝ)) / (δ : ℝ)) + 2

/-- **Continuous-Time Base Restoration Property (Condition 10.4):**
Every adapted càdlàg strong trajectory `FH` of `Prim-var(Tr, 1, T_lo₁, T_hi₁, ε)` realizes
`Sec10.HasRestorationProperty alphaW 1 (T_hi₁ + δ) ((3 * ctRestorGridCount T_hi₁ δ : ℝ) * ε)`. -/
theorem primVarBase_hasRestorationProperty {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} {T_lo₁ ε : ℝ} {T_hi₁ δ : ℚ}
    (hT_lo : 0 < T_lo₁) (hT_hi : T_lo₁ ≤ (T_hi₁ : ℝ))
    (hδ0 : 0 < (δ : ℝ)) (hδ_le : (δ : ℝ) ≤ T_lo₁ / 4)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FH : FilteredHistory (DetRandState D)}
    (hAd : IsAdaptedHistory FH)
    (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (hM : (primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1).EventsMeasurable FH)
    (hS : (primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1).IsStrongTrajectory FH) :
    Sec10.HasRestorationProperty alphaW 1 ((T_hi₁ : ℝ) + (δ : ℝ))
      ((3 * ctRestorGridCount T_hi₁ δ : ℕ) * ε) (baseRobustSpec Tr).bad
      (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H := by
  let M := primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1
  let T_hi₂ : ℝ := (T_hi₁ : ℝ) + (δ : ℝ)
  have hThi2_pos : 0 < T_hi₂ := by dsimp [T_hi₂]; linarith
  have hδ_lt_Thi2 : (δ : ℝ) ≤ T_hi₂ / 4 := by dsimp [T_hi₂]; linarith
  refine hasRestorationProperty_of_strongTrajectory (M := M) hM hS
    (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)
    (pastSigmaLT_primVarToBase_le Tr hT_lo hT_hi hδ0 hAd hCad) ?_
  intro c hc_tLo
  -- `hc_tLo : 0 ≤ c.2 - 13 / 2 * T_hi₂`, so `c.2 ≥ 13 / 2 * T_hi₂`.
  have hc2_ge : 13 / 2 * T_hi₂ ≤ c.2 := by
    simp only [STRect.centered, STRect.translate, STRect.scale, STRect.unit, alphaW, gamma,
      T_hi₂] at hc_tLo ⊢
    linarith
  let x : ℤ := Int.ceil (c.1 - 1 / 2)
  let K : ℕ := ctRestorGridCount T_hi₁ δ
  let kLo : ℕ := Nat.floor ((c.2 - 3 * T_hi₂) / (δ : ℝ))
  let aGrid : Fin K → ℚ := fun j => ((kLo + j.1 : ℕ) : ℚ) * δ
  have hkLo_le : ((kLo : ℚ) * δ : ℝ) ≤ c.2 - 3 * T_hi₂ := by
    have hnn : 0 ≤ (c.2 - 3 * T_hi₂) / (δ : ℝ) := div_nonneg (by linarith) (le_of_lt hδ0)
    have h1 : (kLo : ℝ) ≤ (c.2 - 3 * T_hi₂) / (δ : ℝ) := Nat.floor_le hnn
    have h2 : (kLo : ℝ) * (δ : ℝ) ≤ c.2 - 3 * T_hi₂ := (le_div_iff₀ hδ0).mp h1
    simpa [Rat.cast_mul, Rat.cast_natCast] using h2
  have hkLo_gt : c.2 - 3 * T_hi₂ - (δ : ℝ) < ((kLo : ℚ) * δ : ℝ) := by
    have h1 : (c.2 - 3 * T_hi₂) / (δ : ℝ) < (kLo : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : c.2 - 3 * T_hi₂ < ((kLo : ℝ) + 1) * (δ : ℝ) := (div_lt_iff₀ hδ0).mp h1
    have h3 : ((kLo : ℚ) * δ : ℝ) = (kLo : ℝ) * (δ : ℝ) := by simp
    linarith
  have hK_top : c.2 + T_hi₂ < (((kLo + (K - 1) : ℕ) : ℚ) * δ : ℝ) := by
    have hceil : 4 * T_hi₂ / (δ : ℝ) ≤ (Nat.ceil (4 * T_hi₂ / (δ : ℝ)) : ℝ) := Nat.le_ceil _
    have hK_eq : K - 1 = Nat.ceil (4 * T_hi₂ / (δ : ℝ)) + 1 := rfl
    have hmul : 4 * T_hi₂ ≤ (Nat.ceil (4 * T_hi₂ / (δ : ℝ)) : ℝ) * (δ : ℝ) := (div_le_iff₀ hδ0).mp hceil
    have hrhs : (((kLo + (K - 1) : ℕ) : ℚ) * δ : ℝ) =
        ((kLo : ℚ) * δ : ℝ) + (Nat.ceil (4 * T_hi₂ / (δ : ℝ)) : ℝ) * (δ : ℝ) + (δ : ℝ) := by
      rw [hK_eq]; push_cast; ring
    linarith
  have haGrid_hi : ∀ j : Fin K, (aGrid j : ℝ) + 2 * (T_hi₁ : ℝ) ≤ c.2 + 13 / 2 * T_hi₂ := by
    intro j
    have hj_le : (j.1 : ℝ) ≤ (Nat.ceil (4 * T_hi₂ / (δ : ℝ)) : ℝ) + 1 := by
      have : j.1 ≤ Nat.ceil (4 * T_hi₂ / (δ : ℝ)) + 1 := by
        have := j.2; dsimp [K, ctRestorGridCount, T_hi₂] at this ⊢; omega
      exact_mod_cast this
    have hceil_lt : (Nat.ceil (4 * T_hi₂ / (δ : ℝ)) : ℝ) < 4 * T_hi₂ / (δ : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) (le_of_lt hδ0))
    have hj_mul : (j.1 : ℝ) * (δ : ℝ) ≤ 4 * T_hi₂ + 2 * (δ : ℝ) := by
      have h1 : (j.1 : ℝ) ≤ 4 * T_hi₂ / (δ : ℝ) + 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ0)
      have h3 : (4 * T_hi₂ / (δ : ℝ) + 2) * (δ : ℝ) = 4 * T_hi₂ + 2 * (δ : ℝ) := by
        field_simp [ne_of_gt hδ0]
      linarith
    have ha_eq : (aGrid j : ℝ) = ((kLo : ℚ) * δ : ℝ) + (j.1 : ℝ) * (δ : ℝ) := by
      dsimp [aGrid]; push_cast; ring
    dsimp [T_hi₂] at *
    linarith
  have haGrid_lo : ∀ j : Fin K, c.2 - 13 / 2 * T_hi₂ ≤ (aGrid j : ℝ) := by
    intro j
    have ha_eq : (aGrid j : ℝ) = ((kLo : ℚ) * δ : ℝ) + (j.1 : ℝ) * (δ : ℝ) := by
      dsimp [aGrid]; push_cast; ring
    have hj0 : 0 ≤ (j.1 : ℝ) * (δ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ0)
    linarith
  -- Index `3 * K` single conditions via `Fin 3 × Fin K ≃ Fin (3 * K)`.
  let eqv : Fin 3 × Fin K ≃ Fin (3 * K) := finProdFinEquiv
  let α : Fin (3 * K) → M.CondType := fun idx =>
    match (eqv.symm idx).1 with
    | ⟨0, _⟩ => .dwPLb
    | ⟨1, _⟩ => .dwPUb
    | ⟨2, _⟩ => .comput
  let V : Fin (3 * K) → SpaceTimeRect := fun idx =>
    let p := eqv.symm idx
    match p.1 with
    | ⟨0, _⟩ => SpaceTimeRect.siteRect x (aGrid p.2 : ℝ) ((aGrid p.2 : ℝ) + (T_hi₁ : ℝ))
    | ⟨1, _⟩ => SpaceTimeRect.siteRect x (aGrid p.2 : ℝ) ((aGrid p.2 : ℝ) + (T_hi₁ : ℝ))
    | ⟨2, _⟩ => SpaceTimeRect.siteRect x (aGrid p.2 : ℝ) ((aGrid p.2 : ℝ) + 2 * (T_hi₁ : ℝ))
  have hx_bounds : c.1 - 1 / 2 ≤ (x : ℝ) ∧ (x : ℝ) < c.1 + 1 / 2 := by
    refine ⟨Int.le_ceil _, ?_⟩
    have hlt := Int.ceil_lt_add_one (c.1 - 1 / 2)
    linarith
  have hV_sub : ∀ r : Fin (3 * K),
      (V r).toSet ⊆ (stRectToSec07 (STRect.centered alphaW 1 T_hi₂ c)).toSet := by
    intro r ⟨y, t⟩ hmem
    rw [mem_stRectToSec07_iff, STRect.mem_toSet]
    simp only [STRect.centered, STRect.translate, STRect.scale, STRect.unit, alphaW, gamma]
    dsimp only [V] at hmem
    rcases hp : (eqv.symm r).1 with ⟨a_idx, ha_idx⟩
    rw [hp] at hmem
    interval_cases a_idx
    · rw [SpaceTimeRect.mem_siteRect_iff] at hmem
      rcases hmem with ⟨rfl, ht1, ht2⟩
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [haGrid_lo (eqv.symm r).2], by linarith [haGrid_hi (eqv.symm r).2]⟩⟩
    · rw [SpaceTimeRect.mem_siteRect_iff] at hmem
      rcases hmem with ⟨rfl, ht1, ht2⟩
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [haGrid_lo (eqv.symm r).2], by linarith [haGrid_hi (eqv.symm r).2]⟩⟩
    · rw [SpaceTimeRect.mem_siteRect_iff] at hmem
      rcases hmem with ⟨rfl, ht1, ht2⟩
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [haGrid_lo (eqv.symm r).2], by linarith [haGrid_hi (eqv.symm r).2]⟩⟩
  have hSum_le : (∑ r : Fin (3 * K), M.b (α r)) ≤ ((3 * K : ℕ) : ℝ) * ε := by
    have hb_eq : ∀ r : Fin (3 * K), M.b (α r) = ε := by
      intro r
      dsimp only [α, M, primVarMedium]
      rcases hp : (eqv.symm r).1 with ⟨a_idx, ha_idx⟩
      interval_cases a_idx <;> rfl
    simp [hb_eq]
  refine ⟨3 * K, α, V, hV_sub, ?_, hSum_le⟩
  -- Helper: any `k : ℕ` with `c.2 - 3 * T_hi₂ < (k : ℝ) * δ` and `(k : ℝ) * δ ≤ c.2 + T_hi₂`
  -- lies in `[kLo, kLo + K)`.
  have hk_in : ∀ k : ℕ, c.2 - 3 * T_hi₂ < ((k : ℚ) * δ : ℝ) → ((k : ℚ) * δ : ℝ) ≤ c.2 + T_hi₂ →
      ∃ j : Fin K, k = kLo + j.1 := by
    intro k hlo hhi
    have hge : kLo ≤ k := by
      have h1 : ((kLo : ℚ) * δ : ℝ) < ((k : ℚ) * δ : ℝ) := lt_of_le_of_lt hkLo_le hlo
      have h2 : (kLo : ℝ) * (δ : ℝ) < (k : ℝ) * (δ : ℝ) := by simpa using h1
      have h3 : (kLo : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right h2 (le_of_lt hδ0)
      have h4 : kLo < k := by exact_mod_cast h3
      omega
    have hlt : k < kLo + K := by
      have h1 : ((k : ℚ) * δ : ℝ) < (((kLo + (K - 1) : ℕ) : ℚ) * δ : ℝ) :=
        lt_of_le_of_lt hhi hK_top
      have h2 : (k : ℝ) * (δ : ℝ) < ((kLo + (K - 1) : ℕ) : ℝ) * (δ : ℝ) := by simpa using h1
      have h3 : (k : ℝ) < ((kLo + (K - 1) : ℕ) : ℝ) := lt_of_mul_lt_mul_right h2 (le_of_lt hδ0)
      have h4 : k < kLo + (K - 1) := by exact_mod_cast h3
      omega
    exact ⟨⟨k - kLo, by omega⟩, by dsimp only; omega⟩
  intro ω hRestor
  rcases hRestor with ⟨p, ⟨y, hpx, hbad⟩, hp_mem⟩
  rw [STRect.mem_toSet] at hp_mem
  simp only [STRect.centered, STRect.translate, STRect.scale, STRect.unit, one_mul] at hp_mem
  rcases hp_mem with ⟨⟨hy1, hy2⟩, ⟨ht1, ht2⟩⟩
  rw [hpx] at hy1 hy2
  have hy_eq : y = x := by
    have h1 : x ≤ y := Int.ceil_le.mpr (by linarith)
    have h2 : (y : ℝ) < (x : ℝ) + 1 := by linarith [hx_bounds.1]
    have h3 : y < x + 1 := by exact_mod_cast h2
    omega
  subst hy_eq
  have hδ_q : (0 : ℚ) ≤ δ := by exact_mod_cast le_of_lt hδ0
  have haGrid_nn : ∀ j : Fin K, (0 : ℚ) ≤ aGrid j := fun j =>
    mul_nonneg (Nat.cast_nonneg _) hδ_q
  have ht_pos : 0 < p.2 := by linarith
  have hnot_lt : ¬ (p.2 < 0) := not_lt_of_ge (le_of_lt ht_pos)
  have hbadCT : isBadCT Tr T_lo₁ T_hi₁ δ (FH.H.η ω) x p.2 := by
    by_contra hnb
    simp [primVarToBaseHistory, hnot_lt, hnb, baseRobustSpec, BaseRobustState.isBad] at hbad
  rcases hbadCT with hlb | hub | hcomp
  · -- Case 1: `isBadDwPLb` → `.dwPLb` at `k = ⌈s₁ / δ⌉₊ - 1`.
    rcases hlb with ⟨_, hsw_t, s₁, hs1_pos, hs1_lt, hdiff, hsw_s1⟩
    have hs1_gt : (δ : ℝ) < s₁ := by dsimp [T_hi₂] at *; linarith
    have hceil_ge2 : 2 ≤ Nat.ceil (s₁ / (δ : ℝ)) := by
      have h1 : (1 : ℝ) < s₁ / (δ : ℝ) := (one_lt_div hδ0).mpr hs1_gt
      have h2 : (1 : ℝ) < (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
      have h3 : 1 < Nat.ceil (s₁ / (δ : ℝ)) := by exact_mod_cast h2
      omega
    let k : ℕ := Nat.ceil (s₁ / (δ : ℝ)) - 1
    have hk_lt_s1 : ((k : ℚ) * δ : ℝ) < s₁ := by
      have h1 : (k : ℝ) < s₁ / (δ : ℝ) := by
        have hlt : k < Nat.ceil (s₁ / (δ : ℝ)) := by dsimp [k]; omega
        exact (Nat.lt_ceil).mp hlt
      have h2 : (k : ℝ) * (δ : ℝ) < s₁ := (lt_div_iff₀ hδ0).mp h1
      simpa using h2
    have hs1_le_k1 : s₁ ≤ ((k : ℚ) * δ : ℝ) + (δ : ℝ) := by
      have h1 : s₁ / (δ : ℝ) ≤ (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : s₁ ≤ (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) * (δ : ℝ) := (div_le_iff₀ hδ0).mp h1
      have h3 : (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) = (k : ℝ) + 1 := by
        dsimp [k]; have : Nat.ceil (s₁ / (δ : ℝ)) = Nat.ceil (s₁ / (δ : ℝ)) - 1 + 1 := by omega
        exact_mod_cast this
      have h4 : ((k : ℚ) * δ : ℝ) = (k : ℝ) * (δ : ℝ) := by simp
      nlinarith
    obtain ⟨j, hj⟩ := hk_in k (by dsimp [T_hi₂] at *; linarith) (by linarith)
    have haj_r : (aGrid j : ℝ) = ((k : ℚ) * δ : ℝ) := by dsimp [aGrid]; rw [← hj]; push_cast; rfl
    refine ⟨eqv (0, j), ?_⟩
    have hα : α (eqv (0, j)) = .dwPLb := by simp only [α, Equiv.symm_apply_apply]; rfl
    have hV : V (eqv (0, j)) = SpaceTimeRect.siteRect x (aGrid j : ℝ) ((aGrid j : ℝ) + (T_hi₁ : ℝ)) := by
      simp only [V, Equiv.symm_apply_apply]
    rw [hα, hV]
    refine ⟨x, aGrid j, haGrid_nn j, rfl, s₁, p.2,
      by rw [haj_r]; exact hk_lt_s1, hs1_lt, by rw [haj_r]; linarith, hsw_s1, hsw_t, by linarith⟩
  · -- Case 2: `isBadDwPUb` → `.dwPUb` at the exact `k`.
    rcases hub with ⟨k, hk_eq, hno_sw⟩
    obtain ⟨j, hj⟩ := hk_in k (by dsimp [T_hi₂] at *; linarith) (by dsimp [T_hi₂] at *; linarith)
    have haj_r : (aGrid j : ℝ) = ((k : ℚ) * δ : ℝ) := by dsimp [aGrid]; rw [← hj]; push_cast; rfl
    refine ⟨eqv (1, j), ?_⟩
    have hα : α (eqv (1, j)) = .dwPUb := by simp only [α, Equiv.symm_apply_apply]; rfl
    have hV : V (eqv (1, j)) = SpaceTimeRect.siteRect x (aGrid j : ℝ) ((aGrid j : ℝ) + (T_hi₁ : ℝ)) := by
      simp only [V, Equiv.symm_apply_apply]
    rw [hα, hV]
    refine ⟨x, aGrid j, haGrid_nn j, rfl, fun u hu1 hu2 => ?_⟩
    rw [haj_r] at hu1 hu2
    exact hno_sw u hu1 (by linarith)
  · -- Case 3: `isBadComput` → either `.dwPUb`, `.dwPLb`, or `.comput` on the grid!
    rcases hcomp with ⟨_, hsw_t, hnot_good⟩
    let s_start : ℝ := p.2 - (T_hi₁ : ℝ) - (δ : ℝ)
    have hs_start_pos : 0 < s_start := by dsimp [s_start, T_hi₂] at *; linarith
    by_cases hex_prev : ∃ s : ℝ, s_start < s ∧ s < p.2 ∧ IsSwitchTime (FH.H.η ω) x s
    · -- Subcase 3b: there is a switch in `(s_start, p.2)`; let `s₁` be the MAX switch in `(0, p.2)`.
      let S_fin : Finset ℝ := ((hCad ω).locally_finite x 0 p.2 le_rfl).toFinset.filter fun s => s < p.2
      have hS_ne : S_fin.Nonempty := by
        rcases hex_prev with ⟨s, hs1, hs2, hsw⟩
        refine ⟨s, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨by linarith, le_of_lt hs2⟩, hsw⟩, hs2⟩⟩
      let s₁ : ℝ := S_fin.max' hS_ne
      have hs1_mem := Finset.mem_filter.mp (Finset.max'_mem S_fin hS_ne)
      have hs1_spec := (Set.Finite.mem_toFinset _).mp hs1_mem.1
      have hs1_lt : s₁ < p.2 := hs1_mem.2
      have hs1_sw : IsSwitchTime (FH.H.η ω) x s₁ := hs1_spec.2
      have hs1_gt_start : s_start < s₁ := by
        rcases hex_prev with ⟨s, hs1, hs2, hsw⟩
        have hs_in : s ∈ S_fin := Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨by linarith, le_of_lt hs2⟩, hsw⟩, hs2⟩
        exact lt_of_lt_of_le hs1 (Finset.le_max' S_fin s hs_in)
      have hno_between : ∀ u : ℝ, s₁ < u → u < p.2 → ¬ IsSwitchTime (FH.H.η ω) x u := by
        intro u hu1 hu2 hsw_u
        have hu_in : u ∈ S_fin := Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨by linarith, le_of_lt hu2⟩, hsw_u⟩, hu2⟩
        exact not_lt_of_ge (Finset.le_max' S_fin u hu_in) hu1
      have hceil_ge2 : 2 ≤ Nat.ceil (s₁ / (δ : ℝ)) := by
        have h1 : (1 : ℝ) < s₁ / (δ : ℝ) := (one_lt_div hδ0).mpr (by dsimp [s_start, T_hi₂] at *; linarith)
        have h2 : (1 : ℝ) < (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
        have h3 : 1 < Nat.ceil (s₁ / (δ : ℝ)) := by exact_mod_cast h2
        omega
      let k : ℕ := Nat.ceil (s₁ / (δ : ℝ)) - 1
      have hk_pos : (0 : ℝ) < ((k : ℚ) * δ : ℝ) := by
        have hk1 : 1 ≤ k := by dsimp [k]; omega
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        simpa [Rat.cast_mul, Rat.cast_natCast] using mul_pos this hδ0
      have hk_lt_s1 : ((k : ℚ) * δ : ℝ) < s₁ := by
        have h1 : (k : ℝ) < s₁ / (δ : ℝ) := (Nat.lt_ceil).mp (by dsimp [k]; omega)
        simpa using (lt_div_iff₀ hδ0).mp h1
      have hs1_le_k1 : s₁ ≤ ((k : ℚ) * δ : ℝ) + (δ : ℝ) := by
        have h1 : s₁ ≤ (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) * (δ : ℝ) := (div_le_iff₀ hδ0).mp (Nat.le_ceil _)
        have h2 : (Nat.ceil (s₁ / (δ : ℝ)) : ℝ) = (k : ℝ) + 1 := by
          dsimp [k]; have : Nat.ceil (s₁ / (δ : ℝ)) = Nat.ceil (s₁ / (δ : ℝ)) - 1 + 1 := by omega
          exact_mod_cast this
        have h3 : ((k : ℚ) * δ : ℝ) = (k : ℝ) * (δ : ℝ) := by simp
        nlinarith
      obtain ⟨j, hj⟩ := hk_in k (by dsimp [s_start, T_hi₂] at *; linarith) (by linarith)
      have haj_r : (aGrid j : ℝ) = ((k : ℚ) * δ : ℝ) := by dsimp [aGrid]; rw [← hj]; push_cast; rfl
      obtain ⟨s₁', ⟨hs1'_gt, hs1'_le⟩, hfirst1⟩ :=
        (hCad ω).exists_firstSwitchAfter_le x (le_of_lt hk_pos) ⟨s₁, ⟨hk_lt_s1, le_rfl⟩, hs1_sw⟩
      rcases lt_or_eq_of_le hs1'_le with hlt' | rfl
      · -- Sub-subcase 3b(i): `s₁' < s₁` → `.dwPLb` at `aGrid j`!
        refine ⟨eqv (0, j), ?_⟩
        have hα : α (eqv (0, j)) = .dwPLb := by simp only [α, Equiv.symm_apply_apply]; rfl
        have hV : V (eqv (0, j)) = SpaceTimeRect.siteRect x (aGrid j : ℝ) ((aGrid j : ℝ) + (T_hi₁ : ℝ)) := by
          simp only [V, Equiv.symm_apply_apply]
        rw [hα, hV]
        refine ⟨x, aGrid j, haGrid_nn j, rfl, s₁', s₁,
          by rw [haj_r]; exact hs1'_gt, hlt', by rw [haj_r]; linarith,
          (firstSwitchAfter_eq_some_iff.mp hfirst1).2.1, hs1_sw, by linarith⟩
      · -- Sub-subcase 3b(ii): `s₁' = s₁` → `.comput` at `aGrid j`!
        have hsig1 : sigma1 (FH.H.η ω) x (aGrid j : ℝ) = some s₁ := by
          rw [haj_r]; simp only [sigma1, ne_of_gt hk_pos, ite_false]; exact hfirst1
        have hfirst2 : firstSwitchAfter (FH.H.η ω) x s₁ = some p.2 :=
          firstSwitchAfter_eq_some_iff.mpr ⟨hs1_lt, hsw_t, hno_between⟩
        have hsig2 : sigma2 (FH.H.η ω) x (aGrid j : ℝ) = some p.2 := by
          simp only [sigma2, hsig1]; exact hfirst2
        refine ⟨eqv (2, j), ?_⟩
        have hα : α (eqv (2, j)) = .comput := by simp only [α, Equiv.symm_apply_apply]; rfl
        have hV : V (eqv (2, j)) = SpaceTimeRect.siteRect x (aGrid j : ℝ) ((aGrid j : ℝ) + 2 * (T_hi₁ : ℝ)) := by
          simp only [V, Equiv.symm_apply_apply]
        rw [hα, hV]
        refine ⟨x, aGrid j, haGrid_nn j, rfl, ?_⟩
        rintro ⟨s₁_c, s₂_c, h1c, h2c, _, t', ht'1, ht'2, hdet⟩
        rw [hsig1, Option.some.injEq] at h1c
        rw [hsig2, Option.some.injEq] at h2c
        subst h1c; subst h2c
        apply hnot_good
        refine ⟨t', lt_trans (lt_trans hk_pos hk_lt_s1) ht'1, ht'2,
          fun u hu1 hu2 => hno_between u (lt_of_lt_of_le ht'1 hu1) hu2, ?_⟩
        simpa using hdet
    · -- Subcase 3a: NO switch in `(s_start, p.2)` → `.dwPUb` at `k = ⌈s_start / δ⌉₊`!
      push Not at hex_prev
      let k : ℕ := Nat.ceil (s_start / (δ : ℝ))
      have hk_ge : s_start ≤ ((k : ℚ) * δ : ℝ) := by
        have h1 : s_start ≤ (k : ℝ) * (δ : ℝ) := (div_le_iff₀ hδ0).mp (Nat.le_ceil _)
        simpa using h1
      have hk_lt : ((k : ℚ) * δ : ℝ) < s_start + (δ : ℝ) := by
        have h1 : (k : ℝ) < s_start / (δ : ℝ) + 1 := Nat.ceil_lt_add_one (div_nonneg (le_of_lt hs_start_pos) (le_of_lt hδ0))
        have h2 : (k : ℝ) * (δ : ℝ) < s_start + (δ : ℝ) := by
          have := mul_lt_mul_of_pos_right h1 hδ0
          have h3 : (s_start / (δ : ℝ) + 1) * (δ : ℝ) = s_start + (δ : ℝ) := by field_simp [ne_of_gt hδ0]
          linarith
        simpa using h2
      obtain ⟨j, hj⟩ := hk_in k (by dsimp [s_start, T_hi₂] at *; linarith) (by dsimp [s_start, T_hi₂] at *; linarith)
      have haj_r : (aGrid j : ℝ) = ((k : ℚ) * δ : ℝ) := by dsimp [aGrid]; rw [← hj]; push_cast; rfl
      refine ⟨eqv (1, j), ?_⟩
      have hα : α (eqv (1, j)) = .dwPUb := by simp only [α, Equiv.symm_apply_apply]; rfl
      have hV : V (eqv (1, j)) = SpaceTimeRect.siteRect x (aGrid j : ℝ) ((aGrid j : ℝ) + (T_hi₁ : ℝ)) := by
        simp only [V, Equiv.symm_apply_apply]
      rw [hα, hV]
      refine ⟨x, aGrid j, haGrid_nn j, rfl, fun u hu1 hu2 => ?_⟩
      rw [haj_r] at hu1 hu2
      exact hex_prev u (lt_of_le_of_lt hk_ge hu1) (by dsimp [s_start] at *; linarith)

/-! #### Continuous-Time Coin-Tossing Property (`Cond_10_16_a`) with `ε' = 3 * ε` -/

/-- **Continuous-Time Base Coin-Tossing Property (Condition 10.16(a)):**
Every adapted càdlàg strong trajectory `FH` of `Prim-var(Tr, 1, T_lo₁, T_hi₁, ε)` realizes
`Cond_10_16_a` with bias `ε' = 3 * ε`. -/
theorem primVarBase_cond_10_16_a {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} {T_lo₁ ε : ℝ} {T_hi₁ δ : ℚ}
    (hT_lo : 0 < T_lo₁) (hT_hi : T_lo₁ ≤ (T_hi₁ : ℝ))
    (hδ0 : 0 < (δ : ℝ)) (hδ_le : (δ : ℝ) ≤ T_lo₁ / 4)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FH : FilteredHistory (DetRandState D)}
    (hAd : IsAdaptedHistory FH)
    (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (hM : (primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1).EventsMeasurable FH)
    (hS : (primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1).IsStrongTrajectory FH) :
    Cond_10_16_a (baseRobustSpec Tr) 1 ((T_hi₁ : ℝ) + (δ : ℝ)) (3 * ε)
      (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H := by
  classical
  let M := primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1
  let T_hi₂ : ℝ := (T_hi₁ : ℝ) + (δ : ℝ)
  have hThi2_pos : 0 < T_hi₂ := by dsimp [T_hi₂]; linarith
  intro u hu n x a j hDisj hTime E hE
  have hE' : @MeasurableSet FH.H.Ω (FH.ℱ.strictPast u) E :=
    pastSigmaLT_primVarToBase_le Tr hT_lo hT_hi hδ0 hAd hCad u hu E hE
  -- Every window satisfies `a i ≥ u + 2 * T_hi₂ ≥ 2 * T_hi₂ > 0`.
  have ha_ge : ∀ i : Fin n, u + 2 * T_hi₂ ≤ a i := fun i => by
    have := (hTime i).2; simp only [W0, T_hi₂] at this ⊢; linarith
  -- Choose a sequence of rationals `q i N ↓ a i` with `a i < q i N < a i + min (T_hi₂ / 2) (1 / (N + 1))`.
  have hq_ex : ∀ (i : Fin n) (N : ℕ),
      ∃ q : ℚ, a i < (q : ℝ) ∧ (q : ℝ) < a i + min (T_hi₂ / 2) (1 / ((N : ℝ) + 1)) := by
    intro i N
    have hpos : 0 < min (T_hi₂ / 2) (1 / ((N : ℝ) + 1)) := lt_min (by linarith) (by positivity)
    exact exists_rat_btwn (by linarith : a i < a i + min (T_hi₂ / 2) (1 / ((N : ℝ) + 1)))
  choose q hq_gt hq_lt using hq_ex
  have hq_nn : ∀ i N, (0 : ℚ) ≤ q i N := by
    intro i N
    have : (0 : ℝ) ≤ (q i N : ℝ) := by linarith [ha_ge i, hq_gt i N]
    exact_mod_cast this
  -- For each `N : ℕ` and `i : Fin n`, define the 3-cause event `A N i` inside `W0 1 T_hi₂ (x i) (a i)`.
  let αN : Fin n → Fin 3 → M.CondType := fun i c =>
    match c with
    | ⟨0, _⟩ => .dwPUb
    | ⟨1, _⟩ => .dwPUb
    | ⟨2, _⟩ => .coin (j i)
  let VN : ℕ → Fin n → Fin 3 → SpaceTimeRect := fun N i c =>
    match c with
    | ⟨0, _⟩ => SpaceTimeRect.siteRect (x i) (q i N : ℝ) ((q i N : ℝ) + (T_hi₁ : ℝ))
    | ⟨1, _⟩ => SpaceTimeRect.siteRect (x i) (((q i N + T_hi₁ : ℚ) : ℝ))
        (((q i N + T_hi₁ : ℚ) : ℝ) + (T_hi₁ : ℝ))
    | ⟨2, _⟩ => SpaceTimeRect.siteRect (x i) (q i N : ℝ) ((q i N : ℝ) + 2 * (T_hi₁ : ℝ))
  let A : ℕ → Fin n → Set FH.H.Ω := fun N i =>
    { ω | ∃ c : Fin 3, M.g (αN i c) (VN N i c) (FH.H.η ω) }
  -- Bound `P(E ∩ ⋂_i A N i) ≤ P(E) * (1 / 2 + 3 * ε) ^ n` for every `N : ℕ`.
  have hN_bd : ∀ N : ℕ, (FH.H.μ (E ∩ ⋂ i : Fin n, A N i)).toReal ≤
      (FH.H.μ E).toReal * (1 / 2 + 3 * ε) ^ n := by
    intro N
    let W : Fin n → SpaceTimeRect := fun i => stRectToSec07 (W0 1 T_hi₂ (x i) (a i))
    have hW_disj : Pairwise fun i₁ i₂ => Disjoint (W i₁).toSet (W i₂).toSet :=
      fun i₁ i₂ hne => disjoint_stRectToSec07_of_disjoint (hDisj i₁ i₂ hne)
    have hW_time : ∀ i t, t ∈ (W i).timeProj → u ≤ t :=
      fun i _ ht => timeProj_ge_of_tLo_ge (hTime i).2 ht
    have hV_sub : ∀ i (c : Fin 3) (_r : Fin 1), (VN N i c).toSet ⊆ (W i).toSet := by
      intro i c _ ⟨y, t⟩ hmem
      rw [mem_stRectToSec07_iff, STRect.mem_toSet]
      simp only [W0, Nat.cast_one]
      have hq_hi : (q i N : ℝ) < a i + T_hi₂ / 2 :=
        lt_of_lt_of_le (hq_lt i N) (by linarith [min_le_left (T_hi₂ / 2) (1 / ((N : ℝ) + 1))])
      have hq_lo : a i < (q i N : ℝ) := hq_gt i N
      rcases c with ⟨ci, hci⟩
      interval_cases ci
      · rw [SpaceTimeRect.mem_siteRect_iff] at hmem
        rcases hmem with ⟨rfl, ht1, ht2⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by dsimp [T_hi₂] at *; linarith⟩⟩
      · rw [SpaceTimeRect.mem_siteRect_iff] at hmem
        rcases hmem with ⟨rfl, ht1, ht2⟩
        push_cast at ht1 ht2
        exact ⟨⟨by linarith, by linarith⟩, ⟨by dsimp [T_hi₂] at *; linarith, by dsimp [T_hi₂] at *; linarith⟩⟩
      · rw [SpaceTimeRect.mem_siteRect_iff] at hmem
        rcases hmem with ⟨rfl, ht1, ht2⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by dsimp [T_hi₂] at *; linarith⟩⟩
    have hbd := isStrongTrajectory_prob_iInter_causes_le (M := M) hM hS hu W hW_disj hW_time
      (A N) (fun _ => 3) (fun _ _ => 1) (fun i c _ => αN i c) (fun i c _ => VN N i c)
      hV_sub (fun _ _ r₁ r₂ hne => absurd (Subsingleton.elim r₁ r₂) hne)
      (fun i ω hω => by rcases hω with ⟨c, hc⟩; exact ⟨c, fun _ => hc⟩) hE'
    refine hbd.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    have hper : ∀ i : Fin n,
        0 ≤ (∑ c : Fin 3, ∏ _r : Fin 1, M.b (αN i c)) ∧
        (∑ c : Fin 3, ∏ _r : Fin 1, M.b (αN i c)) ≤ 1 / 2 + 3 * ε := by
      intro i
      refine ⟨Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun _ _ => M.b_nonneg _, ?_⟩
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Fin.sum_univ_three]
      change ε + ε + min 1 (1 / 2 + ε) ≤ 1 / 2 + 3 * ε
      linarith [min_le_right (1 : ℝ) (1 / 2 + ε)]
    calc ∏ i : Fin n, (∑ c : Fin 3, ∏ _r : Fin 1, M.b (αN i c))
        ≤ ∏ _i : Fin n, (1 / 2 + 3 * ε) :=
          prod_le_prod_nonneg Finset.univ _ _ (fun i _ => (hper i).1) (fun i _ => (hper i).2)
      _ = (1 / 2 + 3 * ε) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Monotone convergence: `Target ⊆ ⋃ N, B N` where `B N = ⋂ m ≥ N, (E ∩ ⋂ i, A m i)`.
  let Target : Set FH.H.Ω := E ∩ ⋂ i : Fin n,
    { ω | f0 (baseRobustSpec Tr).bad 1 T_hi₂ (x i) (a i)
            (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (FH.H.η ω)) ∧
          ∃ σ₁ σ₂, (baseRobustSpec Tr).IsSigma2 T_hi₂
            (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (FH.H.η ω)) (x i) (a i) σ₁ σ₂ ∧
            (baseRobustSpec Tr).randBit
              (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ (FH.H.η ω) (x i) σ₂) = j i }
  let B : ℕ → Set FH.H.Ω := fun N => ⋂ m : ℕ, ⋂ (_ : N ≤ m), (E ∩ ⋂ i : Fin n, A m i)
  have hB_mono : Monotone B := by
    intro N₁ N₂ hle ω hω
    refine Set.mem_iInter.mpr fun m => Set.mem_iInter.mpr fun hm => ?_
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hω m) (le_trans hle hm)
  have hTarget_sub : Target ⊆ ⋃ N : ℕ, B N := by
    intro ω ⟨hωE, hωI⟩
    have hper_i : ∀ i : Fin n, ∃ N_i : ℕ, ∀ m ≥ N_i, ω ∈ A m i := by
      intro i
      rcases Set.mem_iInter.mp hωI i with ⟨hf0, σ₁, σ₂, hσ2, hrand⟩
      have hai_pos : 0 < a i := by linarith [ha_ge i]
      rcases hσ2 with ⟨hσ1, _, ⟨⟨h12, hσ2_le⟩, hsw2, hfirst2⟩⟩
      rcases hσ1 with ⟨⟨h0, _⟩, _⟩ | ⟨_, ⟨hσ1_gt, hσ1_le⟩, hsw1, hfirst1⟩
      · exact absurd h0 (ne_of_gt hai_pos)
      · have hsw1_eta : IsSwitchTime (FH.H.η ω) (x i) σ₁ := by
          rcases (primVarToBase_isSwitchingTime_iff (hCad ω) hf0 (by linarith)
            (by linarith)).mp hsw1 with rfl | h
          · linarith
          · exact h
        have hsw2_eta : IsSwitchTime (FH.H.η ω) (x i) σ₂ := by
          rcases (primVarToBase_isSwitchingTime_iff (hCad ω) hf0 (by linarith)
            (by linarith)).mp hsw2 with rfl | h
          · linarith
          · exact h
        have hno1 : ∀ s : ℝ, a i < s → s < σ₁ → ¬ IsSwitchTime (FH.H.η ω) (x i) s := by
          intro s hs1 hs2 hsw_s
          have hsw_b := (primVarToBase_isSwitchingTime_iff (hCad ω) hf0 (by linarith)
            (by linarith)).mpr (Or.inr hsw_s)
          have hle := hfirst1 s ⟨hs1, le_trans (le_of_lt hs2) hσ1_le⟩ hsw_b
          linarith
        have hno2 : ∀ s : ℝ, σ₁ < s → s < σ₂ → ¬ IsSwitchTime (FH.H.η ω) (x i) s := by
          intro s hs1 hs2 hsw_s
          have hsw_b := (primVarToBase_isSwitchingTime_iff (hCad ω) hf0 (by linarith)
            (by linarith)).mpr (Or.inr hsw_s)
          have hle := hfirst2 s ⟨hs1, le_trans (le_of_lt hs2) hσ2_le⟩ hsw_b
          linarith
        obtain ⟨N_i, hNi⟩ := exists_nat_one_div_lt (sub_pos.mpr hσ1_gt)
        refine ⟨N_i, fun m hm => ?_⟩
        have hqm_lt_σ1 : (q i m : ℝ) < σ₁ := by
          have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N_i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
          have h2 : (q i m : ℝ) < a i + 1 / ((m : ℝ) + 1) :=
            lt_of_lt_of_le (hq_lt i m) (by linarith [min_le_right (T_hi₂ / 2) (1 / ((m : ℝ) + 1))])
          linarith
        have hqm_pos : (0 : ℝ) < (q i m : ℝ) := lt_trans hai_pos (hq_gt i m)
        have hsig1 : sigma1 (FH.H.η ω) (x i) (q i m : ℝ) = some σ₁ := by
          simp only [sigma1, ne_of_gt hqm_pos, ite_false]
          exact firstSwitchAfter_eq_some_iff.mpr ⟨hqm_lt_σ1, hsw1_eta,
            fun s hs1 hs2 => hno1 s (lt_trans (hq_gt i m) hs1) hs2⟩
        have hsig2 : sigma2 (FH.H.η ω) (x i) (q i m : ℝ) = some σ₂ := by
          simp only [sigma2, hsig1]
          exact firstSwitchAfter_eq_some_iff.mpr ⟨h12, hsw2_eta, hno2⟩
        by_cases hle2 : σ₂ ≤ (q i m : ℝ) + 2 * (T_hi₁ : ℝ)
        · -- Cause 2: `coin (j i)` holds!
          refine ⟨2, x i, q i m, hq_nn i m, rfl, σ₂, hsig2, hle2, ?_⟩
          have hnorm := (primVarToBase_normal_of_f0 (t := σ₂) hf0 (by linarith) (by linarith) (by linarith)).1
          rw [hnorm] at hrand
          exact hrand
        · push Not at hle2
          by_cases hlt1 : (q i m : ℝ) + (T_hi₁ : ℝ) < σ₁
          · -- Cause 0: `dwPUb` on first half `(q i m, q i m + T_hi₁]`!
            refine ⟨0, x i, q i m, hq_nn i m, rfl, fun s hs1 hs2 => ?_⟩
            exact hno1 s (lt_trans (hq_gt i m) hs1) (lt_of_le_of_lt hs2 hlt1)
          · -- Cause 1: `dwPUb` on second half `(q i m + T_hi₁, q i m + 2 * T_hi₁]`!
            push Not at hlt1
            have hqT_nn : (0 : ℚ) ≤ q i m + T_hi₁ := by
              have : (0 : ℝ) ≤ (q i m : ℝ) + (T_hi₁ : ℝ) := by linarith
              exact_mod_cast this
            refine ⟨1, x i, q i m + T_hi₁, hqT_nn, rfl, fun s hs1 hs2 => ?_⟩
            push_cast at hs1 hs2
            exact hno2 s (lt_of_le_of_lt hlt1 hs1) (by linarith)
    choose N_of hN_of using hper_i
    let N₀ : ℕ := Finset.univ.sup N_of
    refine Set.mem_iUnion.mpr ⟨N₀, Set.mem_iInter.mpr fun m => Set.mem_iInter.mpr fun hm => ?_⟩
    exact ⟨hωE, Set.mem_iInter.mpr fun i => hN_of i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm)⟩
  have hRHS_nn : 0 ≤ (FH.H.μ E).toReal * (1 / 2 + 3 * ε) ^ n :=
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) _)
  have hB_le : ∀ N : ℕ, FH.H.μ (B N) ≤ ENNReal.ofReal ((FH.H.μ E).toReal * (1 / 2 + 3 * ε) ^ n) := by
    intro N
    have hsubN : B N ⊆ E ∩ ⋂ i : Fin n, A N i := fun ω hω =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hω N) le_rfl
    have h1 : (FH.H.μ (B N)).toReal ≤ (FH.H.μ E).toReal * (1 / 2 + 3 * ε) ^ n :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubN)).trans (hN_bd N)
    rw [← ENNReal.ofReal_toReal (measure_ne_top FH.H.μ (B N))]
    exact ENNReal.ofReal_le_ofReal h1
  have hμ_target : FH.H.μ Target ≤ ENNReal.ofReal ((FH.H.μ E).toReal * (1 / 2 + 3 * ε) ^ n) := by
    calc FH.H.μ Target
        ≤ FH.H.μ (⋃ N : ℕ, B N) := measure_mono hTarget_sub
      _ = ⨆ N : ℕ, FH.H.μ (B N) := hB_mono.measure_iUnion
      _ ≤ ENNReal.ofReal ((FH.H.μ E).toReal * (1 / 2 + 3 * ε) ^ n) := iSup_le hB_le
  have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_target
  rwa [ENNReal.toReal_ofReal hRHS_nn] at hres

/-! #### Continuous-Time Headline Theorems (`Prim-var` → `RobustMedium` & Noisy `CCA` → `RobustMedium`) -/

/-- **Continuous-Time Base Level (`k = 1`, `Prim-var` → `Sec10.RobustMedium`):**
Every adapted càdlàg strong trajectory `FH` of `Prim-var(Tr, 1, T_lo₁, T_hi₁, ε)` with time-marking
`Tr`, `0 < T_lo₁ ≤ T_hi₁`, `0 < δ ≤ T_lo₁ / 4`, `0 ≤ ε ≤ 1` realizes
`Rob(baseRobustSpec Tr, 1, T_lo₁ / 2, T_hi₁ + δ, (3 * ctRestorGridCount T_hi₁ δ) * ε, 3 * ε)`. -/
theorem primVar_realizes_robustMedium {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {T_lo₁ ε : ℝ} {T_hi₁ δ : ℚ}
    (hT_lo : 0 < T_lo₁) (hT_hi : T_lo₁ ≤ (T_hi₁ : ℝ))
    (hδ0 : 0 < (δ : ℝ)) (hδ_le : (δ : ℝ) ≤ T_lo₁ / 4)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FH : FilteredHistory (DetRandState D)}
    (hAd : IsAdaptedHistory FH)
    (hCad : ∀ ω, IsRightContLocalFin (FH.H.η ω))
    (hM : (primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1).EventsMeasurable FH)
    (hS : (primVarMedium Tr 1 T_lo₁ (T_hi₁ : ℝ) ε hT_lo hT_hi hε0 hε1).IsStrongTrajectory FH) :
    (baseRobustMedium Tr hTM (T_lo₁ / 2) ((T_hi₁ : ℝ) + (δ : ℝ))
      ((3 * ctRestorGridCount T_hi₁ δ : ℕ) * ε) (3 * ε)
      (by linarith) (by linarith) (by positivity) (by linarith)).IsTrajectory
      (FH.map (primVarToBaseHistory Tr T_lo₁ T_hi₁ δ)).H :=
  ⟨fun _ _ => isBodyConfig_one _ _,
   by simpa [baseRobustMedium] using
     primVarBase_hasRestorationProperty hT_lo hT_hi hδ0 hδ_le hε0 hε1 hAd hCad hM hS,
   primVarBase_cond_10_16_a hT_lo hT_hi hδ0 hδ_le hε0 hε1 hAd hCad hM hS,
   Filter.Eventually.of_forall fun ω =>
     primVarBase_computation_deterministic hT_lo hT_hi hδ0 (hCad ω)⟩

/-- Monotonicity of `Sec10.HasRestorationProperty` in the error parameter `ε`. -/
theorem hasRestorationProperty_mono_eps {S : Type*} {α_W B T ε₁ ε₂ : ℝ} {Bad : Set S}
    {H : RandomHistory 0 S} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂)
    (hR : Sec10.HasRestorationProperty α_W B T ε₁ Bad H) :
    Sec10.HasRestorationProperty α_W B T ε₂ Bad H := by
  intro u hu n c hDisj hTime A hA
  exact (hR u hu n c hDisj hTime A hA).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₁ hle n) ENNReal.toReal_nonneg)

/-- Monotonicity of `Sec10.Cond_10_16_a` in the coin-bias parameter `ε'`. -/
theorem cond_10_16_a_mono_eps {S Det : Type*} {spec : RobustSpec S Det}
    {B : ℕ} {T_hi ε₁' ε₂' : ℝ} {H : RandomHistory 0 S} (hε₁ : 0 ≤ ε₁') (hle : ε₁' ≤ ε₂')
    (hC : Cond_10_16_a spec B T_hi ε₁' H) :
    Cond_10_16_a spec B T_hi ε₂' H := by
  intro u hu n x a j hDisj hTime A hA
  exact (hC u hu n x a j hDisj hTime A hA).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) ENNReal.toReal_nonneg)

/-- **End-to-End Noisy `CCA` → Continuous-Time Level-1 `Sec10.RobustMedium` (for Theorem 3.2):**
For any time-marking `Tr` on `DetRandState D` and any target base robust error `0 < ε_rob ≤ 1`,
there exist `n ≥ 1`, a noisy (`IsNoisyRate`) rate matrix `R₀` on `SimState D n`, and a perturbation
radius `ε' > 0` such that EVERY `ε'`-perturbation `R` of `R₀` and EVERY adapted trajectory `FH` of
`CCA(R, 1)` starting at phase `0` (with measurable projected `Prim-var` events) projects and lifts
causally to a full trajectory of `Rob(baseRobustSpec Tr, 1, 1/4, 9/8, ε_rob, ε_rob)`. -/
theorem noisyCCA_realizes_robustMedium {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (Tr : DetTr (DetRandState D)) (hTM : IsTimeMarking Tr)
    {ε_rob : ℝ} (hε0 : 0 < ε_rob) (hε1 : ε_rob ≤ 1) :
    ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n) (R₀ : RateMatrix (SimState D n)) (ε' : ℝ),
      IsNoisyRate R₀ ∧ 0 < ε' ∧
      ∀ (R : RateMatrix (SimState D n)), IsRatePerturbation R₀ R ε' →
      ∀ (FH : FilteredHistory (SimState D n)),
        IsCCATrajectory R 1 FH →
        IsAdaptedHistory FH →
        (∀ ω x, (FH.H.η ω x 0).2.1 = 0) →
        (primVarMedium Tr 1 (1 / 2) 1 (ε_rob / 120)
          (by norm_num) (by norm_num) (by linarith) (by linarith)).EventsMeasurable
          (FH.map fun η x t => simProj (η x t)) →
        (baseRobustMedium Tr hTM (1 / 4) (9 / 8) ε_rob ε_rob
          (by norm_num) (by norm_num) (le_of_lt hε0) (le_of_lt hε0)).IsTrajectory
          ((FH.map fun η x t => simProj (η x t)).map
            (primVarToBaseHistory Tr (1 / 2) 1 (1 / 8))).H := by
  obtain ⟨n, hnz, hpos, R₀, ε', hNoisy, hε'_pos, hSim⟩ :=
    theorem_7_3_perturbed Tr hTM (T_lo := 1 / 2) (ε := ε_rob / 120)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
  refine ⟨n, hnz, hpos, R₀, ε', hNoisy, hε'_pos, fun R hPert FH hCCA hAd hInit hMeas => ?_⟩
  let FH_proj := FH.map fun η x t => simProj (η x t)
  have hAd_proj : IsAdaptedHistory FH_proj := hAd.map_state simProj
  have hCad_proj : ∀ ω, IsRightContLocalFin (FH_proj.H.η ω) :=
    fun ω => isRightContLocalFin_map_state (hCCA.cadlag ω) simProj
  have hS_proj := hSim R hPert FH hCCA hInit hMeas
  have hMeas' : (primVarMedium Tr 1 (1 / 2) ((1 : ℚ) : ℝ) (ε_rob / 120)
      (by norm_num) (by norm_num) (by linarith) (by linarith)).EventsMeasurable FH_proj := by
    simpa only [Rat.cast_one] using hMeas
  have hS_proj' : (primVarMedium Tr 1 (1 / 2) ((1 : ℚ) : ℝ) (ε_rob / 120)
      (by norm_num) (by norm_num) (by linarith) (by linarith)).IsStrongTrajectory FH_proj := by
    simpa only [Rat.cast_one] using hS_proj
  have hGrid_le : ((3 * ctRestorGridCount (1 : ℚ) (1 / 8 : ℚ) : ℕ) : ℝ) ≤ 120 := by
    have hval : (4 * (((1 : ℚ) : ℝ) + ((1 / 8 : ℚ) : ℝ)) / ((1 / 8 : ℚ) : ℝ)) = 36 := by norm_num
    have hceil : Nat.ceil (4 * (((1 : ℚ) : ℝ) + ((1 / 8 : ℚ) : ℝ)) / ((1 / 8 : ℚ) : ℝ)) = 36 := by
      rw [hval]; norm_num
    unfold ctRestorGridCount
    rw [hceil]; norm_num
  have hRob := primVar_realizes_robustMedium (T_lo₁ := 1 / 2) (T_hi₁ := 1) (δ := 1 / 8)
    (ε := ε_rob / 120) hTM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hAd_proj hCad_proj hMeas' hS_proj'
  have hTlo_eq : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have hThi_eq : ((1 : ℚ) : ℝ) + ((1 / 8 : ℚ) : ℝ) = 9 / 8 := by norm_num
  refine ⟨fun _ _ => isBodyConfig_one _ _, ?_, ?_, ?_⟩
  · have hR1 : Sec10.HasRestorationProperty alphaW 1 (((1 : ℚ) : ℝ) + ((1 / 8 : ℚ) : ℝ))
        ((3 * ctRestorGridCount (1 : ℚ) (1 / 8 : ℚ) : ℕ) * (ε_rob / 120))
        (baseRobustSpec Tr).bad (FH_proj.map (primVarToBaseHistory Tr (1 / 2) 1 (1 / 8))).H := by
      simpa [baseRobustMedium] using hRob.2.1
    rw [hThi_eq] at hR1
    simpa [baseRobustMedium] using hasRestorationProperty_mono_eps (by positivity)
      (by nlinarith) hR1
  · have hC1 : Cond_10_16_a (baseRobustSpec Tr) 1 (((1 : ℚ) : ℝ) + ((1 / 8 : ℚ) : ℝ))
        (3 * (ε_rob / 120)) (FH_proj.map (primVarToBaseHistory Tr (1 / 2) 1 (1 / 8))).H :=
      hRob.2.2.1
    rw [hThi_eq] at hC1
    simpa [baseRobustMedium] using cond_10_16_a_mono_eps (by linarith) (by linarith) hC1
  · refine Filter.Eventually.of_forall fun ω => ?_
    have hDet := primVarBase_computation_deterministic (Tr := Tr) (T_lo₁ := 1 / 2)
      (T_hi₁ := 1) (δ := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (hCad_proj ω)
    rwa [hTlo_eq, hThi_eq] at hDet

/-! ### Part 5: Base-Level (`k = 1`) → Level-2 (`k = 2`) Restoration Bridge with `Sec11.Params` -/

/-- **Base-Level (`k = 1`) → Level-2 (`k = 2`) Restoration Bridge:**
Any base-level `Sec10.RobustMedium` trajectory with `B = 1` (`= p.B 1`), `α_W = alphaW`, `T_hi > 0`,
and damage bound `ε ≥ 0` feeds directly into `Sec10.lemma_10_5_restoration_preservation` with
`Sec11.Params` parameters `(p.B 2, p.U' 1 * T_hi, p.eps ε 2)` whenever `p.cDam = Sec10.cDam` and
`2 * beta ≤ p.Q 1`, `2 * beta ≤ p.U' 1` (e.g., `p.R ≥ 8` or `p.shift ≥ 2`). -/
theorem baseLevel_restoration_step_to_level2 {S Det Sstar : Type*}
    {M : Sec10.RobustMedium S Det} (hB1 : M.B = 1) (hα : M.α_W = alphaW)
    {H : RandomHistory 0 S} (hTraj : M.IsTrajectory H)
    (p : Sec11.Params) (hcDam : p.cDam = Sec10.cDam)
    (hScaleQ : 2 * beta ≤ p.Q 1) (hScaleU : 2 * beta ≤ p.U' 1)
    {Badstar : Set Sstar} (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : Sec10.IsAdapted Φ_star H)
    (hDamMap : ∀ η, damageSet Badstar (Φ_star η) =
      damageMap gamma beta 1 M.T_hi (p.B 2) (p.U' 1 * M.T_hi) (damageSet M.spec.bad η)) :
    Sec10.HasRestorationProperty alphaW (p.B 2) (p.U' 1 * M.T_hi) (p.eps M.ε 2) Badstar
      ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ := by
  have hT_pos : 0 < M.T_hi := lt_of_lt_of_le M.hT_lo M.hT
  have hRestor1 : Sec10.HasRestorationProperty alphaW 1 M.T_hi M.ε M.spec.bad H := by
    have h := hTraj.2.1; rwa [hB1, hα, Nat.cast_one] at h
  have hB2_eq : p.B 2 = p.Q 1 := by simp [Sec11.Params.B]
  have hScaleX : 2 * beta * 1 ≤ p.B 2 := by rw [hB2_eq, mul_one]; exact hScaleQ
  have hScaleT : 2 * beta * M.T_hi ≤ p.U' 1 * M.T_hi :=
    mul_le_mul_of_nonneg_right hScaleU (le_of_lt hT_pos)
  have hEps : Sec10.cDam * ((p.B 2 / 1) * (p.U' 1 * M.T_hi / M.T_hi) * M.ε) ^ 2 ≤ p.eps M.ε 2 := by
    have hTne : M.T_hi ≠ 0 := ne_of_gt hT_pos
    rw [hB2_eq, div_one, mul_div_cancel_right₀ _ hTne, ← hcDam]
    simp only [Sec11.Params.eps, le_rfl]
  exact Sec10.lemma_10_5_restoration_preservation one_pos hT_pos M.hε hScaleX hScaleT hEps
    hRestor1 Φ_star hAdapted hDamMap

end Gacs.Sec10Base
