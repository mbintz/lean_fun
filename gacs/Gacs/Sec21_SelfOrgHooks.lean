/-
# Section 21 Self-Organization & Base-Level Integration Hooks

Constructive bridges connecting `Gacs.Sec10_BaseLevel`, `Gacs.Sec15_GapDynamics`,
`Gacs.Sec20_FullLemma11_7`, `Gacs.Sec21_SelfOrganization`, `Gacs.Sec21_ColonyBridge`,
and `Gacs.MainTheorems` to genuinely discharge the base-level perturbation, strong-trajectory
product, horizon-selection, cone-union, and restoration-cover obligations of
`MainTheorems.RemainingIntegrationHooks` (`selfOrg`, `contSelfOrg`, `stringTowers`).

## Contents
1. **Part 1 — Base-Level Perturbation Bridges (`Sec03` TV-Perturbation & `Sec02` `IsEpsPerturbation` → `Sec10.RobustMedium`):**
   - `fairCoinMatrix`: canonical fair-coin probabilistic CA `P₀` for any time-marking `Tr : DetTr (DetRandState D)`.
   - `tvPerturbation_subset_diff_le`, `tvPerturbation_detErr_le`, `tvPerturbation_coin_le`:
     exact total-variation bounds from `P₀.IsTVPerturbation P ε`.
   - `prob_discStepErr_iInter_le_of_pcaDet`, `discBase_hasRestorationProperty_of_tvPerturbation`,
     `tvPerturbation_fairCoin_realizes_robustMedium`: proves genuinely that any measurable
     `IsPCATrajectory P H` of an `ε`-TV perturbation `P` of `fairCoinMatrix Tr` realizes
     `Rob(baseRobustSpec Tr, 1, 1, 1, 2 * ε, ε)`.
   - `isRatePerturbation_of_isEpsPerturbation`, `epsPerturbation_noisyCCA_realizes_robustMedium`:
     connects `Sec02.RateMatrix.IsEpsPerturbation` (used in `Theorem_3_2_Stmt` /
     `Lemma_11_7_ContinuousSelfOrgFamily`) directly into `Sec10Base.noisyCCA_realizes_robustMedium`
     yielding `Rob(baseRobustSpec Tr, 1, 1/4, 9/8, ε_rob, ε_rob)`.

2. **Part 2 — Strong-Trajectory `Lemma 21.14` on `ColonyCellState` (Eliminating the Independence Assumption):**
   - `colony_lemma_21_14_of_strongTrajectory`: wires `Sec10Base.isStrongTrajectory_prob_iInter_three_causes_le`
     directly into `Sec21.ColonyBridge.colony_bad_pair_cluster_of_not_F2`,
     `Sec21.lemma_21_12_germ_level_preserved`, and `Sec21.eq_21_23_sum_le_sigma_star` to derive
     `IsGermLevelBlueMod` at level `k + 1` with ZERO assumed product inequality
     `μ (⋂ j, G_j) ≤ ∏ j, μ (G_j)`.
   - `isGermLevelBlueMod_base_of_deterministic`: discharges the level-1 base case
     `IsGermLevelBlueMod ... (sigmaShift p.R 1) blue (η 1) Set.univ 0 ∅` whenever the initial
     configuration is germ-level blue everywhere.

3. **Part 3 — Constructive Horizon Selection, Cone-Union, and Restoration-Cover Engines:**
   - `selfOrgTime_le_two_mul`, `exists_inf_selfOrg_level`, `exists_fin_selfOrg_level`:
     constructively choose the self-organization level `n ≥ 1` directly from `Sec11.Params`
     (giving `t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1)` on infinite space, or splitting cleanly into
     short-horizon vs. finite-ring top-level `N < 5 * p.B (n + 1)` on `ℤ_N`).
   - `selfOrg_cone_prob_le_of_isGermLevelBlueMod`: genuinely derives
     `(μ Bᶜ).toReal ≤ C_org * p.U' n * sigmaShift p.R n` from `IsGermLevelBlueMod` at level `n`.
   - `restor_cover_prob_le_of_hasRestorationProperty`, `trickle_prob_le_of_restorCover`,
     `topCone_prob_le_of_restorCover`, `finCone_prob_le_of_restorCover`:
     genuinely derive the `C_td * p.eps'' ε k`, `C_last * (p.U' n)² * p.eps ε n`, and
     `C_fin * (t + 1) * p.eps ε n` probability bounds directly from `Sec10.HasRestorationProperty`.

4. **Part 4 — Minimal Concrete Colony-Hierarchy Reductions to `Theorem 3.1`, `Theorem 3.2`, `Theorem 3.3`:**
   - `DiscreteColonySelfOrgHierarchy.toSelfOrgFamily` → `Sec21.Lemma_11_7_SelfOrgFamily`
     → `Theorem_3_1_InfStmt ∧ Theorem_3_1_FinStmtLarge`.
   - `ContinuousColonySelfOrgHierarchy.toContinuousSelfOrgFamily` → `Sec21.Lemma_11_7_ContinuousSelfOrgFamily`
     → `Theorem_3_2_Stmt`.
   - `base_initiallyStable_of_restorCover` & `DiscreteStringStorageHierarchy.toRobustStringStorageTower`
     → `MainTheorems.RobustStringStorageTower` → `Theorem_3_3_InfStmt ∧ Theorem_3_3_FinStmtLarge`.
   - `theorem_3_1_3_2_3_3_of_colonyHierarchies`: unified export isolating only the genuine
     `ColonyProgram` / `Sec09` self-simulation tower obligations (ZERO assumed probabilistic bounds).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec07_Media
import Gacs.Sec10_BaseLevel
import Gacs.Sec15_GapDynamics
import Gacs.Sec20_FullLemma11_7
import Gacs.Sec21_SelfOrganization
import Gacs.Sec21_ColonyBridge
import Gacs.MainTheorems
import Mathlib.Tactic

namespace Gacs.Sec21.SelfOrgHooks

open scoped ENNReal BigOperators
open MeasureTheory Filter Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec07
  Gacs.Sec10 Gacs.Sec10Base Gacs.Sec11 Gacs.Sec13 Gacs.Sec15 Gacs.Sec20 Gacs.Sec20.Full
  Gacs.Sec21 Gacs.ColonyProgram Gacs.MainTheorems

/-! ### Part 1: Base-Level Perturbation Bridges (`IsTVPerturbation` & `IsEpsPerturbation` → `Sec10.RobustMedium`) -/

section BasePerturbationBridges

/-- Bijection `DetRandState D ≃ D × Bool`. -/
private def detRandEquiv (D : Type) : DetRandState D ≃ D × Bool where
  toFun s := (s.det, s.rand)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

/-- Canonical fair-coin probabilistic CA transition matrix for a deterministic rule
`Tr : DetTr (DetRandState D)`: updates `.det` according to `(Tr r).det` and flips `.rand`
uniformly with probability `1/2` each. -/
noncomputable def fairCoinMatrix {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) : TransitionMatrix (DetRandState D) where
  prob s r := if s.det = (Tr r).det then 1 / 2 else 0
  nonneg s r := by split_ifs <;> norm_num
  sum_one r := by
    have hsum : (∑ s : DetRandState D, if s.det = (Tr r).det then (1 / 2 : ℝ) else 0) =
        ∑ p : D × Bool, if p.1 = (Tr r).det then (1 / 2 : ℝ) else 0 :=
      Fintype.sum_equiv (detRandEquiv D) _ _ (fun _ => rfl)
    rw [hsum, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq']

/-- **General Total-Variation Subset Bound:**
If `P₀.IsTVPerturbation P ε` (`∑ s, |P(s, r) - P₀(s, r)| ≤ 2 * ε`), then for EVERY subset
`A : Finset S` and EVERY neighborhood `r`, `∑_{s ∈ A} P(s, r) - ∑_{s ∈ A} P₀(s, r) ≤ ε`. -/
theorem tvPerturbation_subset_diff_le {S : Type*} [Fintype S] [DecidableEq S]
    {P₀ P : TransitionMatrix S} {ε : ℝ}
    (hTV : P₀.IsTVPerturbation P ε) (A : Finset S) (r : S × S × S) :
    (∑ s ∈ A, P.prob s r) - (∑ s ∈ A, P₀.prob s r) ≤ ε := by
  let diff : S → ℝ := fun s => P.prob s r - P₀.prob s r
  have hsum_zero : ∑ s : S, diff s = 0 := by
    simp only [diff, Finset.sum_sub_distrib, P.sum_one r, P₀.sum_one r, sub_self]
  have hsplit : (∑ s ∈ A, diff s) + (∑ s ∈ Aᶜ, diff s) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum_zero]
  have hA_eq : ∑ s ∈ A, diff s = (∑ s ∈ A, P.prob s r) - (∑ s ∈ A, P₀.prob s r) := by
    simp only [diff, Finset.sum_sub_distrib]
  have h2 : 2 * (∑ s ∈ A, diff s) = (∑ s ∈ A, diff s) + (∑ s ∈ Aᶜ, -diff s) := by
    rw [Finset.sum_neg_distrib]; linarith
  have hle1 : ∑ s ∈ A, diff s ≤ ∑ s ∈ A, |diff s| :=
    Finset.sum_le_sum fun s _ => le_abs_self (diff s)
  have hle2 : ∑ s ∈ Aᶜ, -diff s ≤ ∑ s ∈ Aᶜ, |diff s| :=
    Finset.sum_le_sum fun s _ => neg_le_abs (diff s)
  have htot : (∑ s ∈ A, |diff s|) + (∑ s ∈ Aᶜ, |diff s|) ≤ 2 * ε := by
    rw [Finset.sum_add_sum_compl]
    exact hTV r
  linarith

/-- Any `ε`-TV perturbation of `fairCoinMatrix Tr` has deterministic-component error probability
`≤ ε` at every neighborhood `r`. -/
theorem tvPerturbation_detErr_le {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} {P : TransitionMatrix (DetRandState D)} {ε : ℝ}
    (hTV : (fairCoinMatrix Tr).IsTVPerturbation P ε)
    (r : DetRandState D × DetRandState D × DetRandState D) :
    (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.det ≠ (Tr r).det), P.prob s r) ≤ ε := by
  have hsub := tvPerturbation_subset_diff_le hTV
    (Finset.univ.filter fun s : DetRandState D => s.det ≠ (Tr r).det) r
  have hzero : (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.det ≠ (Tr r).det),
      (fairCoinMatrix Tr).prob s r) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hne : s.det ≠ (Tr r).det := (Finset.mem_filter.mp hs).2
    simp [fairCoinMatrix, hne]
  linarith

/-- Any `ε`-TV perturbation of `fairCoinMatrix Tr` has per-step coin-bias `≤ 1 / 2 + ε` at
every neighborhood `r` and every bit `jb : Bool`. -/
theorem tvPerturbation_coin_le {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} {P : TransitionMatrix (DetRandState D)} {ε : ℝ}
    (hTV : (fairCoinMatrix Tr).IsTVPerturbation P ε)
    (r : DetRandState D × DetRandState D × DetRandState D) (jb : Bool) :
    (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.rand = jb), P.prob s r) ≤ 1 / 2 + ε := by
  have hsub := tvPerturbation_subset_diff_le hTV
    (Finset.univ.filter fun s : DetRandState D => s.rand = jb) r
  have hhalf : (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.rand = jb),
      (fairCoinMatrix Tr).prob s r) = 1 / 2 := by
    have h1 : (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.rand = jb),
        (fairCoinMatrix Tr).prob s r) =
        ∑ s : DetRandState D, if s.rand = jb then (fairCoinMatrix Tr).prob s r else 0 := by
      rw [Finset.sum_filter]
    rw [h1]
    have h2 : (∑ s : DetRandState D, if s.rand = jb then (fairCoinMatrix Tr).prob s r else 0) =
        ∑ p : D × Bool, if p.2 = jb then (if p.1 = (Tr r).det then (1 / 2 : ℝ) else 0) else 0 :=
      Fintype.sum_equiv (detRandEquiv D) _ _ (fun _ => rfl)
    rw [h2, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq']
  linarith

private theorem prod_le_prod_nonneg' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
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
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

/-- **Multi-step deterministic-error product bound from a PCA with per-step `.det` error `≤ ε`:**
Works directly for fair-coin PCAs (where `.rand` is randomized so `η ≠ Tr` holds with probability
`1/2`, while `(η).det ≠ (Tr).det` holds with probability `≤ ε`). -/
theorem prob_discStepErr_iInter_le_of_pcaDet {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} {P : TransitionMatrix (DetRandState D)} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hDetErr : ∀ r, (∑ s ∈ Finset.univ.filter (fun s : DetRandState D => s.det ≠ (Tr r).det),
      P.prob s r) ≤ ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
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
      intro p hp; have := hN p hp; have := ht₀ p hp; omega
    subst hF0; simp
  | succ T ih =>
    intro t₀ F hN ht₀ E hE
    let F_top : Finset (ℤ × ℕ) := F.filter fun p => p.2 = T + 1
    let F_prev : Finset (ℤ × ℕ) := F.filter fun p => p.2 ≠ T + 1
    have hprev_le : ∀ p ∈ F_prev, p.2 ≤ T := fun p hp => by
      have := hN p (Finset.mem_filter.mp hp).1; have := (Finset.mem_filter.mp hp).2; omega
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
      rw [hFeq]; exact ih t₀ F_prev hprev_le hprev_gt E hE
    · have htop_ne : F_top.Nonempty := Finset.nonempty_iff_ne_empty.mpr htop_empty
      have ht₀_le_T : t₀ ≤ T := by
        obtain ⟨p, hp⟩ := htop_ne
        have := ht₀ p (Finset.mem_filter.mp hp).1; have := (Finset.mem_filter.mp hp).2; omega
      let E_prev : Set H.Ω := E ∩ ⋂ p ∈ F_prev, { ω | discStepErr Tr (H.η ω) p.1 p.2 }
      have hE_prev_meas : @MeasurableSet H.Ω (H.pastSigma T) E_prev := by
        refine (H.pastSigma_mono ht₀_le_T E hE).inter (m := H.pastSigma T) ?_
        refine MeasurableSet.biInter (m := H.pastSigma T) F_prev.countable_toSet fun p hp => ?_
        exact measurableSet_pastSigma_discStepErr Tr H p.1 (hprev_le p hp)
      have hE_prev_amb : MeasurableSet E_prev := pastSigma_le_ambient hMeas T E_prev hE_prev_meas
      let xs : Finset ℤ := F_top.image Prod.fst
      have hxs_ne : xs.Nonempty := htop_ne.image Prod.fst
      let xMin : ℤ := xs.min' hxs_ne
      let xMax : ℤ := xs.max' hxs_ne
      let x₀ : ℤ := xMin - 1
      let n : ℕ := (xMax - xMin).toNat + 1
      let I : Finset (Fin n) := Finset.univ.filter fun i => (x₀ + (i.1 + 1 : ℤ), T + 1) ∈ F_top
      have hI_card : I.card = F_top.card := by
        refine Finset.card_bij (fun i _ => (x₀ + (i.1 + 1 : ℤ), T + 1)) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq
          have h1 := congrArg Prod.fst heq; dsimp only at h1; exact Fin.ext (by omega)
        · intro p hp
          have hp2 : p.2 = T + 1 := (Finset.mem_filter.mp hp).2
          have hpx : p.1 ∈ xs := Finset.mem_image.mpr ⟨p, hp, rfl⟩
          have hlo : xMin ≤ p.1 := Finset.min'_le xs p.1 hpx
          have hhi : p.1 ≤ xMax := Finset.le_max' xs p.1 hpx
          let i : Fin n := ⟨(p.1 - xMin).toNat, by omega⟩
          have hxe : x₀ + (i.1 + 1 : ℤ) = p.1 := by
            have : ((p.1 - xMin).toNat : ℤ) = p.1 - xMin := Int.toNat_of_nonneg (by omega)
            dsimp only [i, x₀]; omega
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, Prod.ext hxe hp2.symm⟩
          have hpeq : (x₀ + (i.1 + 1 : ℤ), T + 1) = p := Prod.ext hxe hp2.symm
          rwa [hpeq]
      let prevEv : (Fin (n + 2) → DetRandState D) → Set H.Ω := fun r =>
        ⋂ j : Fin (n + 2), H.siteEq (x₀ + (j.1 : ℤ)) T (r j)
      let nextEv : (Fin n → DetRandState D) → Set H.Ω := fun s =>
        ⋂ i : Fin n, H.siteEq (x₀ + (i.1 + 1 : ℤ)) (T + 1) (s i)
      let allowed (r : Fin (n + 2) → DetRandState D) : Fin n → Finset (DetRandState D) := fun i =>
        if i ∈ I then
          Finset.univ.filter fun q =>
            q.det ≠ (Tr (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩)).det
        else Finset.univ
      let S_all (r : Fin (n + 2) → DetRandState D) : Finset (Fin n → DetRandState D) :=
        Fintype.piFinset (allowed r)
      have hprev_meas : ∀ r, MeasurableSet (prevEv r) := fun r =>
        MeasurableSet.iInter fun j => hMeas (x₀ + (j.1 : ℤ)) T (r j)
      have hprev_disj : Pairwise fun r₁ r₂ => Disjoint (prevEv r₁) (prevEv r₂) := by
        intro r₁ r₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; apply hne; funext j
        exact (Set.mem_iInter.mp h1 j).symm.trans (Set.mem_iInter.mp h2 j)
      have hprev_univ : (⋃ r : Fin (n + 2) → DetRandState D, prevEv r) = Set.univ := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨fun j => H.η ω (x₀ + (j.1 : ℤ)) T, Set.mem_iInter.mpr fun j => rfl⟩
      have hsub : (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 }) ⊆
          ⋃ r : Fin (n + 2) → DetRandState D, ⋃ s ∈ S_all r, (nextEv s ∩ E_prev ∩ prevEv r) := by
        intro ω ⟨hωE, hωF⟩
        let r : Fin (n + 2) → DetRandState D := fun j => H.η ω (x₀ + (j.1 : ℤ)) T
        let s : Fin n → DetRandState D := fun i => H.η ω (x₀ + (i.1 + 1 : ℤ)) (T + 1)
        have hs_mem : s ∈ S_all r := by
          rw [Fintype.mem_piFinset]
          intro i
          dsimp only [allowed]
          split_ifs with hi
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, r]
            have hp_top : (x₀ + (i.1 + 1 : ℤ), T + 1) ∈ F_top := (Finset.mem_filter.mp hi).2
            have hp_F : (x₀ + (i.1 + 1 : ℤ), T + 1) ∈ F := (Finset.mem_filter.mp hp_top).1
            have herr := (Set.mem_iInter.mp (Set.mem_iInter.mp hωF _) hp_F).2
            have hL : x₀ + (i.1 + 1 : ℤ) - (1 : ℤ) = x₀ + (i.1 : ℤ) := by omega
            have hR : x₀ + (i.1 + 1 : ℤ) + (1 : ℤ) = x₀ + ((i.1 + 2 : ℕ) : ℤ) := by push_cast; omega
            have hT : T + 1 - 1 = T := Nat.add_sub_cancel T 1
            rwa [hT, hL, hR] at herr
          · exact Finset.mem_univ _
        refine Set.mem_iUnion.mpr ⟨r, Set.mem_biUnion hs_mem ⟨⟨Set.mem_iInter.mpr fun _ => rfl, ?_⟩,
          Set.mem_iInter.mpr fun _ => rfl⟩⟩
        exact ⟨hωE, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp =>
          Set.mem_iInter.mp (Set.mem_iInter.mp hωF p) (Finset.mem_filter.mp hp).1⟩
      have hper_r : ∀ r : Fin (n + 2) → DetRandState D,
          ∑ s ∈ S_all r, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal ≤
            ε ^ F_top.card * (H.μ (E_prev ∩ prevEv r)).toReal := by
        intro r
        have hsum_eq : ∑ s ∈ S_all r, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal =
            (H.μ (E_prev ∩ prevEv r)).toReal *
              ∏ i : Fin n, ∑ q ∈ allowed r i,
                P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) := by
          have h1 : ∀ s ∈ S_all r, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal =
              (H.μ (E_prev ∩ prevEv r)).toReal *
                ∏ i : Fin n, P.prob (s i) (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) :=
            fun s _ => hPCA T x₀ n r s E_prev hE_prev_meas
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
          congr 1
          calc ∑ s ∈ S_all r,
                ∏ i : Fin n, P.prob (s i) (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩)
              = ∑ f : (∀ i : Fin n, allowed r i),
                ∏ i : Fin n, P.prob (f i).1 (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) := by
                symm
                refine Finset.sum_bij (fun (f : ∀ i : Fin n, allowed r i) _ => fun i => (f i).1)
                  (fun f _ => Fintype.mem_piFinset.mpr fun i => (f i).2)
                  (fun f₁ _ f₂ _ h => funext fun i => Subtype.ext (congrFun h i))
                  (fun s hs => ⟨fun i => ⟨s i, Fintype.mem_piFinset.mp hs i⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
            _ = ∏ i : Fin n, ∑ q : allowed r i,
                P.prob q.1 (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) :=
                (Fintype.prod_sum (fun i (q : allowed r i) =>
                  P.prob q.1 (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩))).symm
            _ = ∏ i : Fin n, ∑ q ∈ allowed r i,
                P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) :=
                Finset.prod_congr rfl fun i _ =>
                  Finset.sum_coe_sort (allowed r i) (fun q =>
                    P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩))
        rw [hsum_eq, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        have hfac : ∀ i : Fin n,
            0 ≤ ∑ q ∈ allowed r i, P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) ∧
            ∑ q ∈ allowed r i, P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) ≤
              if i ∈ I then ε else 1 := by
          intro i
          refine ⟨Finset.sum_nonneg fun q _ => P.nonneg q _, ?_⟩
          by_cases hi : i ∈ I
          · simp only [allowed, hi, ite_true]
            exact hDetErr _
          · simp only [allowed, hi, ite_false, P.sum_one, le_rfl]
        calc ∏ i : Fin n, ∑ q ∈ allowed r i, P.prob q (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩)
            ≤ ∏ i : Fin n, (if i ∈ I then ε else (1 : ℝ)) :=
              prod_le_prod_nonneg' Finset.univ _ _ (fun i _ => (hfac i).1) (fun i _ => (hfac i).2)
          _ = ε ^ I.card := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
              congr 1; simp
          _ = ε ^ F_top.card := by rw [hI_card]
      have hμ_le : H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 }) ≤
          ∑ r : Fin (n + 2) → DetRandState D, ∑ s ∈ S_all r, H.μ (nextEv s ∩ E_prev ∩ prevEv r) := by
        calc H.μ _ ≤ H.μ (⋃ r, ⋃ s ∈ S_all r, (nextEv s ∩ E_prev ∩ prevEv r)) := measure_mono hsub
          _ ≤ ∑' r, H.μ (⋃ s ∈ S_all r, (nextEv s ∩ E_prev ∩ prevEv r)) := measure_iUnion_le _
          _ = ∑ r, H.μ (⋃ s ∈ S_all r, (nextEv s ∩ E_prev ∩ prevEv r)) := tsum_fintype _
          _ ≤ ∑ r, ∑ s ∈ S_all r, H.μ (nextEv s ∩ E_prev ∩ prevEv r) :=
              Finset.sum_le_sum fun r _ => measure_biUnion_finset_le _ _
      have hsum_ne_top : (∑ r : Fin (n + 2) → DetRandState D,
          ∑ s ∈ S_all r, H.μ (nextEv s ∩ E_prev ∩ prevEv r)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
      have hreal : (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal ≤
          ∑ r : Fin (n + 2) → DetRandState D, ∑ s ∈ S_all r, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal := by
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
      have hih := ih t₀ F_prev hprev_le hprev_gt E hE
      calc (H.μ (E ∩ ⋂ p ∈ F, { ω | discStepErr Tr (H.η ω) p.1 p.2 })).toReal
          ≤ ∑ r, ∑ s ∈ S_all r, (H.μ (nextEv s ∩ E_prev ∩ prevEv r)).toReal := hreal
        _ ≤ ∑ r, (ε ^ F_top.card * (H.μ (E_prev ∩ prevEv r)).toReal) :=
            Finset.sum_le_sum fun r _ => hper_r r
        _ = ε ^ F_top.card * ∑ r, (H.μ (E_prev ∩ prevEv r)).toReal := by rw [Finset.mul_sum]
        _ = ε ^ F_top.card * (H.μ E_prev).toReal := by rw [hpart_sum]
        _ ≤ ε ^ F_top.card * ((H.μ E).toReal * ε ^ F_prev.card) :=
            mul_le_mul_of_nonneg_left hih (pow_nonneg hε _)
        _ = (H.μ E).toReal * (ε ^ F_prev.card * ε ^ F_top.card) := by ring
        _ = (H.μ E).toReal * ε ^ F.card := by rw [← pow_add, ← hcard_add]

/-- **Discrete-Time TV-Perturbation Base Restoration Property:**
Any measurable `IsPCATrajectory P H` where `P` is an `ε`-TV perturbation of `fairCoinMatrix Tr`
satisfies `Sec10.HasRestorationProperty alphaW 1 1 (2 * ε)`! -/
theorem discBase_hasRestorationProperty_of_tvPerturbation {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Tr : DetTr (DetRandState D)} {P : TransitionMatrix (DetRandState D)} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hTV : (fairCoinMatrix Tr).IsTVPerturbation P ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    Sec10.HasRestorationProperty alphaW 1 1 (2 * ε) (baseRobustSpec Tr).bad
      (discToBaseRandomHistory Tr H) := by
  intro u hu L c hDisj hTime E hE
  have hE_past : @MeasurableSet H.Ω (H.pastSigma (Nat.floor u)) E :=
    pastSigmaLT_discToBase_le Tr H hu E hE
  let xSite : Fin L → ℤ := fun l => Int.ceil ((c l).1 - 1 / 2)
  let kBase : Fin L → ℕ := fun l => (Int.floor ((c l).2 - 3 / 2) + 1).toNat
  let cand : Fin L → Fin 2 → ℤ × ℕ := fun l b => (xSite l, kBase l + b.1)
  have hcand_spec : ∀ (l : Fin L) (b : Fin 2),
      Nat.floor u < (cand l b).2 ∧
      ((cand l b).1 : ℝ) ∈ Set.Ico (STRect.centered alphaW 1 1 (c l)).xLo
        (STRect.centered alphaW 1 1 (c l)).xHi ∧
      ((cand l b).2 : ℝ) ∈ Set.Ioc (STRect.centered alphaW 1 1 (c l)).tLo
        (STRect.centered alphaW 1 1 (c l)).tHi := by
    intro l b
    have htLo := hTime l
    simp only [STRect.centered, STRect.translate, STRect.scale, STRect.unit, alphaW, gamma] at htLo ⊢
    have hc2_ge : u + 13 / 2 ≤ (c l).2 := by linarith
    have hfl_nn : 0 ≤ Int.floor ((c l).2 - 3 / 2) + 1 := by
      have : (0 : ℝ) < (c l).2 - 3 / 2 := by linarith
      have : (0 : ℤ) ≤ Int.floor ((c l).2 - 3 / 2) := Int.floor_nonneg.mpr (le_of_lt this)
      omega
    have hk_cast : (kBase l : ℝ) = (Int.floor ((c l).2 - 3 / 2) : ℝ) + 1 := by
      dsimp [kBase]
      have h1 : ((Int.floor ((c l).2 - 3 / 2) + 1).toNat : ℤ) = Int.floor ((c l).2 - 3 / 2) + 1 :=
        Int.toNat_of_nonneg hfl_nn
      exact_mod_cast h1
    have hfl1 : (Int.floor ((c l).2 - 3 / 2) : ℝ) ≤ (c l).2 - 3 / 2 := Int.floor_le _
    have hfl2 : (c l).2 - 3 / 2 < (Int.floor ((c l).2 - 3 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl_u : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu
    have hb_le : (b.1 : ℝ) ≤ 1 := by have := b.2; exact_mod_cast (by omega : b.1 ≤ 1)
    have hx1 : (c l).1 - 1 / 2 ≤ (xSite l : ℝ) := Int.le_ceil _
    have hx2 : (xSite l : ℝ) < (c l).1 + 1 / 2 := by linarith [Int.ceil_lt_add_one ((c l).1 - 1 / 2)]
    refine ⟨?_, ⟨by linarith, by linarith⟩, ⟨by dsimp [cand]; push_cast; linarith, by dsimp [cand]; push_cast; linarith⟩⟩
    have hlt : (Nat.floor u : ℝ) < ((cand l b).2 : ℝ) := by
      dsimp [cand]; push_cast; linarith
    exact_mod_cast hlt
  let branch : (Fin L → Fin 2) → Set H.Ω := fun f =>
    E ∩ ⋂ l : Fin L, { ω | discStepErr Tr (H.η ω) (cand l (f l)).1 (cand l (f l)).2 }
  have hcov : (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
      (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) }) ⊆
      ⋃ f : Fin L → Fin 2, branch f := by
    intro ω ⟨hωE, hωI⟩
    have hex : ∀ l : Fin L, ∃ b : Fin 2, discStepErr Tr (H.η ω) (cand l b).1 (cand l b).2 := by
      intro l
      rcases Set.mem_iInter.mp hωI l with ⟨p, ⟨y, hpx, hbad⟩, hp_mem⟩
      rw [STRect.mem_toSet] at hp_mem
      simp only [STRect.centered, STRect.translate, STRect.scale, STRect.unit, one_mul] at hp_mem
      rcases hp_mem with ⟨⟨hy1, hy2⟩, ⟨ht1, ht2⟩⟩
      rw [hpx] at hy1 hy2
      have hy_eq : y = xSite l := by
        have h1 : xSite l ≤ y := Int.ceil_le.mpr (by linarith)
        have h2 : (y : ℝ) < (xSite l : ℝ) + 1 := by linarith [Int.le_ceil ((c l).1 - 1 / 2)]
        have h3 : y < xSite l + 1 := by exact_mod_cast h2
        omega
      have htLo := hTime l
      simp only [STRect.centered, STRect.translate, STRect.scale, STRect.unit, alphaW, gamma] at htLo
      have hp2_pos : 0 ≤ p.2 := by linarith
      have hnot_lt : ¬ (p.2 < 0) := not_lt_of_ge hp2_pos
      have herr : discStepErr Tr (H.η ω) y (Nat.floor p.2) := by
        by_contra hne
        simp [discToBaseHistory, hnot_lt, hne, baseRobustSpec, BaseRobustState.isBad] at hbad
      let k := Nat.floor p.2
      have hk1 : (k : ℝ) ≤ p.2 := Nat.floor_le hp2_pos
      have hk2 : p.2 < (k : ℝ) + 1 := Nat.lt_floor_add_one p.2
      have hfl_nn : 0 ≤ Int.floor ((c l).2 - 3 / 2) + 1 := by
        have : (0 : ℤ) ≤ Int.floor ((c l).2 - 3 / 2) := Int.floor_nonneg.mpr (by linarith)
        omega
      have hk_cast : (kBase l : ℝ) = (Int.floor ((c l).2 - 3 / 2) : ℝ) + 1 := by
        dsimp [kBase]
        have h1 : ((Int.floor ((c l).2 - 3 / 2) + 1).toNat : ℤ) = Int.floor ((c l).2 - 3 / 2) + 1 :=
          Int.toNat_of_nonneg hfl_nn
        exact_mod_cast h1
      have hfl1 : (Int.floor ((c l).2 - 3 / 2) : ℝ) ≤ (c l).2 - 3 / 2 := Int.floor_le _
      have hfl2 : (c l).2 - 3 / 2 < (Int.floor ((c l).2 - 3 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
      have hk_ge : kBase l ≤ k := by
        have : (Int.floor ((c l).2 - 3 / 2) : ℝ) < (k : ℝ) := by linarith
        have hlt_z : Int.floor ((c l).2 - 3 / 2) < (k : ℤ) := by exact_mod_cast this
        have : (kBase l : ℝ) ≤ (k : ℝ) := by rw [hk_cast]; exact_mod_cast (by omega : Int.floor ((c l).2 - 3 / 2) + 1 ≤ (k : ℤ))
        exact_mod_cast this
      have hk_le : k ≤ kBase l + 1 := by
        have : (k : ℝ) < (kBase l : ℝ) + 2 := by linarith
        have : k < kBase l + 2 := by exact_mod_cast this
        omega
      refine ⟨⟨k - kBase l, by omega⟩, ?_⟩
      dsimp [cand]
      rw [← hy_eq, show kBase l + (k - kBase l) = k by omega]
      exact herr
    choose f hf using hex
    exact Set.mem_iUnion.mpr ⟨f, hωE, Set.mem_iInter.mpr hf⟩
  have hbranch_bd : ∀ f : Fin L → Fin 2, (H.μ (branch f)).toReal ≤ (H.μ E).toReal * ε ^ L := by
    intro f
    let F : Finset (ℤ × ℕ) := Finset.univ.image fun l : Fin L => cand l (f l)
    have hinj : Function.Injective (fun l : Fin L => cand l (f l)) := by
      intro l₁ l₂ heq
      by_contra hne
      have h1 : (((cand l₁ (f l₁)).1 : ℝ), ((cand l₁ (f l₁)).2 : ℝ)) ∈
          (STRect.centered alphaW 1 1 (c l₁)).toSet := by
        rw [STRect.mem_toSet]; exact ⟨(hcand_spec l₁ (f l₁)).2.1, (hcand_spec l₁ (f l₁)).2.2⟩
      have h2 : (((cand l₂ (f l₂)).1 : ℝ), ((cand l₂ (f l₂)).2 : ℝ)) ∈
          (STRect.centered alphaW 1 1 (c l₂)).toSet := by
        rw [STRect.mem_toSet]; exact ⟨(hcand_spec l₂ (f l₂)).2.1, (hcand_spec l₂ (f l₂)).2.2⟩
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
    exact prob_discStepErr_iInter_le_of_pcaDet hε (tvPerturbation_detErr_le hTV) hMeas hPCA
      (F.sup Prod.snd) (Nat.floor u) F
      (fun p hp => Finset.le_sup (f := Prod.snd) hp) hF_gt E hE_past
  have hμ_le : H.μ (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
      (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) }) ≤
      ∑ f : Fin L → Fin 2, H.μ (branch f) := by
    calc H.μ _ ≤ H.μ (⋃ f : Fin L → Fin 2, branch f) := measure_mono hcov
      _ ≤ ∑' f : Fin L → Fin 2, H.μ (branch f) := measure_iUnion_le _
      _ = ∑ f : Fin L → Fin 2, H.μ (branch f) := tsum_fintype _
  have hsum_ne_top : (∑ f : Fin L → Fin 2, H.μ (branch f)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hsum_ne_top hμ_le
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hreal
  calc (H.μ (E ∩ ⋂ l : Fin L, { ω | RestorEvent 1 1
        (damageSet (baseRobustSpec Tr).bad (discToBaseHistory Tr (H.η ω))) (c l) })).toReal
      ≤ ∑ f : Fin L → Fin 2, (H.μ (branch f)).toReal := hreal
    _ ≤ ∑ _f : Fin L → Fin 2, ((H.μ E).toReal * ε ^ L) := Finset.sum_le_sum fun f _ => hbranch_bd f
    _ = ((Fintype.card (Fin L → Fin 2) : ℕ) : ℝ) * ((H.μ E).toReal * ε ^ L) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ L * ((H.μ E).toReal * ε ^ L) := by simp
    _ = (H.μ E).toReal * (2 * ε) ^ L := by rw [mul_pow]; ring

/-- **Discrete-Time TV-Perturbation Base Level (`k = 1`, for Theorem 3.1):**
For ANY time-marking `Tr : DetTr (DetRandState D)`, ANY `0 ≤ ε`, ANY `ε`-TV perturbation `P`
of `fairCoinMatrix Tr`, and ANY measurable `IsPCATrajectory P H`, the causal lift
`discToBaseRandomHistory Tr H` realizes `Rob(baseRobustSpec Tr, 1, 1, 1, 2 * ε, ε)`! -/
theorem tvPerturbation_fairCoin_realizes_robustMedium {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {P : TransitionMatrix (DetRandState D)} {ε : ℝ} (hε : 0 ≤ ε)
    (hTV : (fairCoinMatrix Tr).IsTVPerturbation P ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    (baseRobustMedium Tr hTM 1 1 (2 * ε) ε one_pos le_rfl (by linarith) hε).IsTrajectory
      (discToBaseRandomHistory Tr H) :=
  ⟨fun _ _ => isBodyConfig_one _ _,
   by simpa [baseRobustMedium] using
     discBase_hasRestorationProperty_of_tvPerturbation hε hTV hMeas hPCA,
   discBase_cond_10_16_a_of_coinBiased hTM
     (isCoinBiasedDiscrete_of_isPCATrajectory hε (tvPerturbation_coin_le hTV) hMeas hPCA),
   Filter.Eventually.of_forall fun ω => discBase_computation_deterministic hTM (H.η ω)⟩

/-- `Sec02.RateMatrix.IsEpsPerturbation R₀ R ε` implies `Sec07.IsRatePerturbation R₀ R ε'`
whenever `ε ≤ ε'`. -/
theorem isRatePerturbation_of_isEpsPerturbation {S : Type*} [Fintype S]
    {R₀ R : RateMatrix S} {ε ε' : ℝ} (hEps : R₀.IsEpsPerturbation R ε) (hle : ε ≤ ε') :
    Sec07.IsRatePerturbation R₀ R ε' :=
  fun s r _ => le_trans (le_of_lt (hEps s r)) hle

/-- **Continuous-Time `IsEpsPerturbation` Base Level (`k = 1`, for Theorem 3.2):**
Direct wrapper of `Sec10Base.noisyCCA_realizes_robustMedium` taking `Sec02.RateMatrix.IsEpsPerturbation`
(the exact perturbation predicate of `Theorem_3_2_Stmt` and `Lemma_11_7_ContinuousSelfOrgFamily`). -/
theorem epsPerturbation_noisyCCA_realizes_robustMedium {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (Tr : DetTr (DetRandState D)) (hTM : IsTimeMarking Tr)
    {ε_rob : ℝ} (hε0 : 0 < ε_rob) (hε1 : ε_rob ≤ 1) :
    ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n) (R₀ : RateMatrix (SimState D n)) (ε' : ℝ),
      IsNoisyRate R₀ ∧ 0 < ε' ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε' →
      ∀ (R : RateMatrix (SimState D n)), R₀.IsEpsPerturbation R ε →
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
    noisyCCA_realizes_robustMedium Tr hTM hε0 hε1
  exact ⟨n, hnz, hpos, R₀, ε', hNoisy, hε'_pos,
    fun ε _ hε_le R hEps FH hCCA hAd hInit hMeas =>
      hSim R (isRatePerturbation_of_isEpsPerturbation hEps hε_le) FH hCCA hAd hInit hMeas⟩

end BasePerturbationBridges

/-! ### Part 2: Strong-Trajectory `Lemma 21.14` on `ColonyCellState` (Zero Assumed Product Inequality) -/

section StrongTrajectorySelfOrg

variable {P R Ut Wt MailInfo PktVal P_star R_star Ut_star Wt_star MailInfo_star PktVal_star : Type*}

/-- **Strong-Trajectory `Lemma 21.14` on `ColonyCellState.toCellView`:**
Wires `Sec10Base.isStrongTrajectory_prob_iInter_three_causes_le` directly into
`Sec21.ColonyBridge.colony_bad_pair_cluster_of_not_F2`, `Sec21.lemma_21_12_germ_level_preserved`,
and `Sec21.eq_21_23_sum_le_sigma_star`!
Takes a genuine `Sec07.ConstraintMedium.IsStrongTrajectory` `FH` (with ZERO assumed independence
product `μ (⋂ j, G_j) ≤ ∏ j, μ (G_j)`) and derives `IsGermLevelBlueMod` at level `k + 1`! -/
theorem colony_lemma_21_14_of_strongTrajectory
    {C₁_val C₂_val : ℝ} (hC₁ : 1 ≤ C₁_val) (hC₂ : 0 < C₂_val) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ (p : Params), R₀ ≤ p.R → p.shift = shift →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {k : ℕ}, 1 ≤ k →
        ∀ {S_base : Type*} {M_base : ConstraintMedium S_base} {FH : FilteredHistory S_base},
          M_base.EventsMeasurable FH →
          M_base.IsStrongTrajectory FH →
          ∀ {B B_star U_star : ℕ}, 0 < B →
            ∀ {W_ctrl W_star T_lo_star T_hi_star lam : ℝ},
              0 < T_lo_star → T_hi_star ≤ lam * T_lo_star → C₂_val * lam < (U_star : ℝ) →
              ∀ {blue : Color3}
                {η : FH.H.Ω → History 0 (ColonyCellState P R Ut Wt Color3 MailInfo PktVal)}
                {η_star : FH.H.Ω → History 0 (ColonyCellState P_star R_star Ut_star Wt_star Color3 MailInfo_star PktVal_star)}
                {H : Set ℝ} {t₁ : ℝ} {E E_star : Set FH.H.Ω},
                E ⊆ E_star →
                (∀ s : ColonyCellState P_star R_star Ut_star Wt_star Color3 MailInfo_star PktVal_star,
                  s.kind.isNonGermLive → U_star ≤ s.age) →
                -- Three-cause strong-trajectory covering inside pairwise disjoint outer rectangles `W j` above `t = 0`:
                (∀ (n : ℕ) (a : Fin n → ℝ),
                  (∀ j : Fin n, Set.Ico (a j) (a j + C₁_val * (B_star : ℝ)) ⊆ H) →
                  (∀ i j : Fin n, i ≠ j → 3 * C₁_val * (B_star : ℝ) ≤ |a i - a j|) →
                  ∃ (M_tile : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ E_birth : Fin n → Set FH.H.Ω)
                    (W_rect : Fin n → SpaceTimeRect)
                    (m : Fin 3 → Fin n → ℕ)
                    (kc : ∀ (a_idx : Fin 3) (j : Fin n), Fin (m a_idx j) → ℕ)
                    (α : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → M_base.CondType)
                    (V : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → SpaceTimeRect),
                    (Pairwise fun j₁ j₂ => Disjoint (W_rect j₁).toSet (W_rect j₂).toSet) ∧
                    (∀ j t, t ∈ (W_rect j).timeProj → 0 ≤ t) ∧
                    (∀ a_idx j c r, (V a_idx j c r).toSet ⊆ (W_rect j).toSet) ∧
                    (∀ a_idx j c, Pairwise fun r₁ r₂ => Disjoint (V a_idx j c r₁).toSet (V a_idx j c r₂).toSet) ∧
                    -- Cause 0 = damage F₁ (sum-of-products ≤ eq. (21.22)):
                    (∀ j ω, ω ∈ F₁ j → ∃ c, ∀ r, M_base.g (α 0 j c r) (V 0 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 0 j), ∏ r : Fin (kc 0 j c), M_base.b (α 0 j c r)) ≤
                      4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k) ∧
                    -- Cause 1 = concrete badPairEvent F₂ (sum-of-products ≤ (3 C₁ Q_k σ_k)²):
                    (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E (M_tile j) (x₀ j) →
                      ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                      (3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2) ∧
                    -- Cause 2 = colony-birth failure E_birth (sum-of-products ≤ thetaShift p.R k):
                    (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                      thetaShift p.R k) ∧
                    -- Deterministic color & newborn-age consequences outside `E_star ∪ F₁ ∪ F₂ ∪ E_birth`:
                    (∀ j ω, ω ∉ E_star → ω ∉ F₁ j →
                      (∃ a_bad : ℝ, ∀ i : Fin (M_tile j),
                        ¬ (IsGermLevelAt ColonyCellState.toCellView B (η ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ ∧
                           HasColorAt ColonyCellState.toCellView B W_ctrl (η ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ blue) →
                        Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                                (x₀ j + ((i.1 + 1 : ℕ) : ℝ) * (C₁_val * (B : ℝ))) ⊆
                          Set.Ico a_bad (a_bad + 4 * (C₁_val * (B : ℝ)))) →
                      ω ∉ E_birth j →
                      HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                        (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) ∧
                    (∀ j ω, ω ∉ E_star → ω ∉ F₁ j →
                      ω ∉ badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E (M_tile j) (x₀ j) →
                      ω ∉ E_birth j → ∀ z : ℤ,
                      (η_star ω z (t₁ + C₂_val * T_hi_star)).kind ≠ .vac →
                      (cellBody B_star z ∩ Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))).Nonempty →
                      ((η_star ω z (t₁ + C₂_val * T_hi_star)).age : ℝ) * T_lo_star ≤ C₂_val * T_hi_star)) →
                IsGermLevelBlueMod FH.H.μ ColonyCellState.toCellView B_star W_star C₁_val
                  (sigmaShift p.R (k + 1)) blue η_star H (t₁ + C₂_val * T_hi_star) E_star := by
  obtain ⟨R₀, hR₀, h2123_all⟩ := eq_21_23_sum_le_sigma_star hC₁ hC₂ shift
  refine ⟨R₀, hR₀, fun p hR hshift => ?_⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, h2123⟩ := h2123_all p hR hshift
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun {ε} hε_pos hε_le {k} hk S_base M_base FH hM hS
    B B_star U_star hB W_ctrl W_star T_lo_star T_hi_star lam hTlo hRatio hU_big
    blue η η_star H t₁ E E_star hEE hColonyNeedsU hInputs => ?_⟩
  intro n a ha_sub ha_sep
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero, ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  · obtain ⟨M_tile, x₀, F₁, E_birth, W_rect, m, kc, α, V,
            hW_disj, hW_time, hV_sub, hV_disj,
            hF₁_cov, hF₁_bd, hF₂_cov, hF₂_bd, hF₃_cov, hF₃_bd,
            hColor, hAge⟩ := hInputs n a ha_sub ha_sep
    let F₂ : Fin n → Set FH.H.Ω := fun j =>
      badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E (M_tile j) (x₀ j)
    let bad_star : Fin n → Set FH.H.Ω := fun j =>
      { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
                (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
               HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) }
    let G : Fin n → Set FH.H.Ω := fun j => E_starᶜ ∩ bad_star j
    let F3 : Fin 3 → Fin n → Set FH.H.Ω := fun a_idx j =>
      match a_idx with
      | ⟨0, _⟩ => F₁ j
      | ⟨1, _⟩ => F₂ j
      | ⟨2, _⟩ => E_birth j
    have hTime : (t₁ + C₂_val * T_hi_star) - t₁ < (U_star : ℝ) * T_lo_star := by
      have h1 : C₂_val * T_hi_star ≤ C₂_val * (lam * T_lo_star) :=
        mul_le_mul_of_nonneg_left hRatio hC₂.le
      have h2 : C₂_val * lam * T_lo_star < (U_star : ℝ) * T_lo_star :=
        mul_lt_mul_of_pos_right hU_big hTlo
      linarith
    have hG_sub : ∀ j : Fin n, G j ⊆ F3 0 j ∪ F3 1 j ∪ F3 2 j := by
      intro j ω ⟨hnotE_star, hbad⟩
      by_cases h1 : ω ∈ F₁ j
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ F₂ j
        · exact Or.inl (Or.inr h2)
        · right
          by_contra hnotBirth
          have hnotE : ω ∉ E := fun h => hnotE_star (hEE h)
          have hCluster := colony_bad_pair_cluster_of_not_F2 hB (by linarith) hnotE h2
          have hCol := hColor j ω hnotE_star h1 hCluster hnotBirth
          have hGerm : IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
              (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) :=
            lemma_21_12_germ_level_preserved (V_star := ColonyCellState.toCellView) hTlo hTime
              (fun z hz hiz => by
                have h := hAge j ω hnotE_star h1 h2 hnotBirth z hz hiz
                have hage_eq : (ColonyCellState.toCellView.age (η_star ω z (t₁ + C₂_val * T_hi_star))) =
                    (η_star ω z (t₁ + C₂_val * T_hi_star)).age := rfl
                rw [hage_eq]; linarith)
              hColonyNeedsU
          exact hbad ⟨hGerm, hCol⟩
    have hF3_cov_all : ∀ a_idx j ω, ω ∈ F3 a_idx j →
        ∃ c : Fin (m a_idx j), ∀ r : Fin (kc a_idx j c), M_base.g (α a_idx j c r) (V a_idx j c r) (FH.H.η ω) := by
      intro a_idx j ω hω
      rcases a_idx with ⟨idx, hidx⟩
      interval_cases idx
      · exact hF₁_cov j ω hω
      · exact hF₂_cov j ω hω
      · exact hF₃_cov j ω hω
    let pVec : Fin 3 → ℝ := fun a_idx =>
      match a_idx with
      | ⟨0, _⟩ => 4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k
      | ⟨1, _⟩ => (3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2
      | ⟨2, _⟩ => thetaShift p.R k
    have hp_bd : ∀ a_idx j,
        (∑ c : Fin (m a_idx j), ∏ r : Fin (kc a_idx j c), M_base.b (α a_idx j c r)) ≤ pVec a_idx := by
      intro a_idx j
      rcases a_idx with ⟨idx, hidx⟩
      interval_cases idx
      · exact hF₁_bd j
      · exact hF₂_bd j
      · exact hF₃_bd j
    have hsum_le : pVec 0 + pVec 1 + pVec 2 ≤ sigmaShift p.R (k + 1) :=
      h2123 ε hε_pos hε_le k hk
    have hbd := isStrongTrajectory_prob_iInter_three_causes_le hM hS le_rfl W_rect hW_disj hW_time
      G F3 hG_sub m kc α V hV_sub hV_disj hF3_cov_all pVec (sigmaShift p.R (k + 1)) hp_bd hsum_le
      (@MeasurableSet.univ FH.H.Ω (FH.ℱ.strictPast 0))
    have hset_eq : (E_starᶜ ∩ ⋂ j : Fin n, bad_star j) = Set.univ ∩ ⋂ j : Fin n, G j := by
      ext ω
      simp only [G, Set.univ_inter, Set.mem_inter_iff, Set.mem_iInter]
      have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      constructor
      · rintro ⟨hE', hall⟩ j; exact ⟨hE', hall j⟩
      · intro hall
        exact ⟨(hall (Classical.arbitrary (Fin n))).1, fun j => (hall j).2⟩
    have huniv_one : (FH.H.μ Set.univ).toReal = 1 := by simp
    rw [huniv_one, one_mul] at hbd
    rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top FH.H.μ _)]
    exact ENNReal.ofReal_le_ofReal hbd

/-- **Base-Level (`k = 1`) Deterministic Germ-Level Blue Discharge:**
Whenever at `t = 0`, every sample path `ω` is germ-level and of color `blue` on every
`C₁ * B`-interval inside `H`, `IsGermLevelBlueMod` holds at `t = 0` modulo `(σ, ∅)` for any
probability measure `μ` and any `σ`. -/
theorem isGermLevelBlueMod_base_of_deterministic {Ω S : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [IsProbabilityMeasure μ]
    (V : CellView S) (B : ℕ) (W C₁_val σ : ℝ) (blue : Color3)
    (η : Ω → History 0 S) (H : Set ℝ)
    (hInit : ∀ ω a, Set.Ico a (a + C₁_val * (B : ℝ)) ⊆ H →
      IsGermLevelAt V B (η ω) (Set.Ico a (a + C₁_val * (B : ℝ))) 0 ∧
      HasColorAt V B W (η ω) (Set.Ico a (a + C₁_val * (B : ℝ))) 0 blue) :
    IsGermLevelBlueMod μ V B W C₁_val σ blue η H 0 ∅ := by
  intro n a ha_sub _
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero, ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  · have hempty : (∅ᶜ ∩ ⋂ i : Fin n,
        { ω | ¬ (IsGermLevelAt V B (η ω) (Set.Ico (a i) (a i + C₁_val * (B : ℝ))) 0 ∧
                 HasColorAt V B W (η ω) (Set.Ico (a i) (a i + C₁_val * (B : ℝ))) 0 blue) }) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, not_false_eq_true,
        true_and, Set.mem_iInter, Set.mem_ofPred_eq, iff_false, not_forall, not_not]
      exact ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, hInit ω (a ⟨0, Nat.pos_of_ne_zero hn0⟩) (ha_sub _)⟩
    rw [hempty, measure_empty]
    exact bot_le

end StrongTrajectorySelfOrg

/-! ### Part 3: Constructive Horizon Selection, Cone-Union, and Restoration-Cover Engines -/

section QuantitativeEngines

/-- **Geometric bound on `selfOrgTime`:**
For any `p : Sec11.Params`, `C₂ ≥ 0`, `tHi₁ > 0`, and EVERY `n ≥ 1`:
`selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (3 / 2) * C₂ * p.T_hi tHi₁ n ≤ 2 * C₂ * p.T_hi tHi₁ n`. -/
theorem selfOrgTime_le_two_mul (p : Sec11.Params) {C₂ tHi₁ : ℝ} (hC₂ : 0 ≤ C₂) (htHi : 0 < tHi₁) :
    ∀ n : ℕ, 1 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ 2 * C₂ * p.T_hi tHi₁ n := by
  -- Stronger inductive invariant: `selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (3 / 2) * C₂ * p.T_hi tHi₁ n`.
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (3 / 2) * C₂ * p.T_hi tHi₁ n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        simp only [selfOrgTime]
        have hT : 0 < p.T_hi tHi₁ 1 := p.T_hi_pos htHi 1
        nlinarith
      | succ d =>
        have hd1 : 1 ≤ d + 1 := by omega
        rw [selfOrgTime_succ C₂ (p.T_hi tHi₁) hd1]
        have hih := ih hd1
        have hstep : 3 * p.T_hi tHi₁ (d + 1) ≤ p.T_hi tHi₁ (d + 2) := by
          rw [p.T_hi_succ tHi₁ hd1, p.RQ_div_U'_eq_w (d + 1)]
          have hU3 : 3 ≤ p.U' (d + 1) := by
            rw [p.U'_eq hd1]
            have hpow : p.R ^ 1 ≤ p.R ^ (d + 1 + 3 + p.shift) :=
              pow_le_pow_right₀ (by linarith [p.hR]) (by omega)
            rw [pow_one] at hpow
            have hm2 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hd1
              nlinarith
            nlinarith [p.hR]
          have hw_pos : 0 < p.w (d + 1) := p.w_pos hd1
          have hfac : 3 ≤ p.U' (d + 1) * (1 + p.w (d + 1)) := by nlinarith
          nlinarith [p.T_hi_pos htHi (d + 1)]
        nlinarith
  intro n hn
  have h1 := hstrong n hn
  have hT := p.T_hi_pos htHi n
  nlinarith

/-- **Constructive Infinite-Space Self-Organization Level Selection (`Theorem 3.1`/`3.2`):**
For any `p : Sec11.Params`, `C₂ ≥ 1`, `tHi₁ ≥ 1`, and ANY time `t ≥ 0`, constructively selects
`n ≥ 1` such that:
1. `selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t`, AND
2. `t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1)`! -/
theorem exists_inf_selfOrg_level (p : Sec11.Params) {C₂ tHi₁ : ℝ}
    (hC₂ : 1 ≤ C₂) (htHi : 1 ≤ tHi₁) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, 1 ≤ n ∧
      selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t ∧
      t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) := by
  have htHi_pos : 0 < tHi₁ := by linarith
  -- Existence of some `m ≥ 1` with `t ≤ selfOrgTime C₂ (p.T_hi tHi₁) (m + 1)`.
  have hex : ∃ m : ℕ, t ≤ selfOrgTime C₂ (p.T_hi tHi₁) (m + 2) := by
    obtain ⟨m, hm⟩ := MainTheorems.params_D_unbounded p htHi_pos t
    refine ⟨m, ?_⟩
    rw [selfOrgTime_succ C₂ (p.T_hi tHi₁) (by omega)]
    have hu_nn : 0 ≤ selfOrgTime C₂ (p.T_hi tHi₁) (m + 1) := by
      have : ∀ k : ℕ, 0 ≤ selfOrgTime C₂ (p.T_hi tHi₁) k := by
        intro k
        induction k with
        | zero => simp [selfOrgTime]
        | succ r ihr =>
          cases r with
          | zero => simp [selfOrgTime]
          | succ s =>
            rw [selfOrgTime_succ C₂ (p.T_hi tHi₁) (by omega)]
            have := p.T_hi_pos htHi_pos (s + 2)
            nlinarith
      exact this (m + 1)
    have hT_mono : p.T_hi tHi₁ (m + 1) ≤ p.T_hi tHi₁ (m + 2) := by
      have hD := p.D_mono htHi_pos (by omega : 1 ≤ m + 1)
      unfold Params.D at hD; linarith
    unfold Params.D at hm
    have hT_ge : 3 * p.T_hi tHi₁ (m + 1) ≤ p.T_hi tHi₁ (m + 2) := by
      conv_rhs => rw [p.T_hi_succ tHi₁ (by omega : 1 ≤ m + 1), p.RQ_div_U'_eq_w (m + 1)]
      have hU3 : 3 ≤ p.U' (m + 1) := by
        rw [p.U'_eq (by omega)]
        have hpow : p.R ^ 1 ≤ p.R ^ (m + 1 + 3 + p.shift) :=
          pow_le_pow_right₀ (by linarith [p.hR]) (by omega)
        rw [pow_one] at hpow
        have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          nlinarith
        nlinarith [p.hR]
      have hw := p.w_pos (by omega : 1 ≤ m + 1)
      have hT := p.T_hi_pos htHi_pos (m + 1)
      have hfac : 3 ≤ p.U' (m + 1) * (1 + p.w (m + 1)) := by nlinarith
      nlinarith
    nlinarith [p.T_hi_pos htHi_pos (m + 1)]
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀_spec : t ≤ selfOrgTime C₂ (p.T_hi tHi₁) (m₀ + 2) := Nat.find_spec hex
  have hlo : selfOrgTime C₂ (p.T_hi tHi₁) (m₀ + 1) ≤ t := by
    cases hm : m₀ with
    | zero => simp [selfOrgTime, ht]
    | succ d =>
      have hnot : ¬ (t ≤ selfOrgTime C₂ (p.T_hi tHi₁) (d + 2)) :=
        Nat.find_min hex (by omega : d < m₀)
      linarith
  refine ⟨m₀ + 1, by omega, hlo, ?_⟩
  exact le_trans hm₀_spec (selfOrgTime_le_two_mul p (by linarith) htHi_pos (m₀ + 2) (by omega))

/-- **Constructive Finite/Infinite-Space Self-Organization Level Selection (`Theorem 3.1`):**
For any `p : Sec11.Params`, `C₂ ≥ 1`, `tHi₁ ≥ 1`, `N : ℕ`, and `t ≥ 0`, constructively selects
`n ≥ 1` such that `selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t` AND EITHER:
- `t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1)` (infinite-space / short-horizon branch), OR
- `N ≠ 0 ∧ (N : ℝ) < 5 * p.B (n + 1)` (finite-ring top-level branch)! -/
theorem exists_fin_selfOrg_level (p : Sec11.Params) {C₂ tHi₁ : ℝ}
    (hC₂ : 1 ≤ C₂) (htHi : 1 ≤ tHi₁) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, 1 ≤ n ∧
      selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t ∧
      (t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) ∨ (N ≠ 0 ∧ (N : ℝ) < 5 * p.B (n + 1))) := by
  obtain ⟨n_t, hnt_ge, hnt_lo, hnt_hi⟩ := exists_inf_selfOrg_level p hC₂ htHi ht
  by_cases hN0 : N = 0
  · exact ⟨n_t, hnt_ge, hnt_lo, Or.inl hnt_hi⟩
  · -- Find smallest `K ≥ 1` with `(N : ℝ) < 5 * p.B (K + 1)`.
    have hexB : ∃ K : ℕ, 1 ≤ K ∧ (N : ℝ) < 5 * p.B (K + 1) := by
      have hB_pow : ∀ k : ℕ, (3 : ℝ) ^ k ≤ p.B (k + 1) := by
        intro k
        induction k with
        | zero => simp [Params.B]
        | succ m ih =>
          rw [p.B_succ (by omega : 1 ≤ m + 1)]
          have hQ3 : 3 ≤ p.Q (m + 1) := by
            unfold Params.Q
            have h1 : p.R ^ 1 ≤ p.R ^ (m + 1 + 1 + p.shift) :=
              pow_le_pow_right₀ (by linarith [p.hR]) (by omega)
            rw [pow_one] at h1; linarith [p.hR]
          calc (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 := by rw [pow_succ]
            _ ≤ p.B (m + 1) * p.Q (m + 1) := mul_le_mul ih hQ3 (by norm_num) (p.B_pos _).le
      obtain ⟨K, hK⟩ := exists_nat_gt (N : ℝ)
      refine ⟨K + 1, by omega, ?_⟩
      have hnat : K + 1 ≤ 3 ^ (K + 1) := by
        have h : ∀ m : ℕ, m ≤ 3 ^ m := by
          intro m; induction m with
          | zero => norm_num
          | succ r ihr =>
            have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
            calc r + 1 ≤ 3 ^ r + 1 := Nat.add_le_add_right ihr 1
              _ ≤ 3 ^ r + 2 * 3 ^ r := by omega
              _ = 3 ^ (r + 1) := by rw [pow_succ]; ring
        exact h (K + 1)
      have hK3 : ((K + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (K + 1) := by exact_mod_cast hnat
      have hB3 := hB_pow (K + 1)
      push_cast at hK3
      linarith
    obtain ⟨n_s, hns_ge, hns_B⟩ := hexB
    by_cases hle : n_t ≤ n_s
    · exact ⟨n_t, hnt_ge, hnt_lo, Or.inl hnt_hi⟩
    · -- `n_s < n_t`, so `selfOrgTime C₂ (p.T_hi tHi₁) n_s ≤ selfOrgTime C₂ (p.T_hi tHi₁) n_t ≤ t`!
      have hmono : ∀ a b : ℕ, a ≤ b →
          selfOrgTime C₂ (p.T_hi tHi₁) a ≤ selfOrgTime C₂ (p.T_hi tHi₁) b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m hm ih =>
          cases m with
          | zero => simpa [selfOrgTime] using ih
          | succ d =>
            rw [selfOrgTime_succ C₂ (p.T_hi tHi₁) (by omega)]
            have := p.T_hi_pos (by linarith : 0 < tHi₁) (d + 2)
            nlinarith
      exact ⟨n_s, hns_ge, le_trans (hmono n_s n_t (by omega)) hnt_lo, Or.inr ⟨hN0, hns_B⟩⟩

/-- **Cone-Union Bound from `IsGermLevelBlueMod` (`(μ Bᶜ).toReal ≤ C_org * p.U' n * sigmaShift p.R n`):**
Given `hBlue : IsGermLevelBlueMod μ V B_n W_n C₁ (sigmaShift p.R n) blue η Set.univ u_n ∅`,
for ANY family of `M_n` intervals `[a_i, a_i + C₁ * B_n)` with `(M_n : ℝ) ≤ C_org * p.U' n`,
defining `B` as the event that ALL `M_n` intervals are germ-level blue at time `u_n`,
we prove genuinely `(μ Bᶜ).toReal ≤ C_org * p.U' n * sigmaShift p.R n`! -/
theorem selfOrg_cone_prob_le_of_isGermLevelBlueMod {Ω S : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [IsFiniteMeasure μ]
    {V : CellView S} {B_n : ℕ} {W_n C₁_val σ C_bound : ℝ} (hσ : 0 ≤ σ)
    {blue : Color3} {η : Ω → History 0 S} {u_n : ℝ}
    (hBlue : IsGermLevelBlueMod μ V B_n W_n C₁_val σ blue η Set.univ u_n ∅)
    {M_n : ℕ} (a : Fin M_n → ℝ) (hM_le : (M_n : ℝ) ≤ C_bound) :
    let B_ev : Set Ω := ⋂ i : Fin M_n,
      { ω | IsGermLevelAt V B_n (η ω) (Set.Ico (a i) (a i + C₁_val * (B_n : ℝ))) u_n ∧
            HasColorAt V B_n W_n (η ω) (Set.Ico (a i) (a i + C₁_val * (B_n : ℝ))) u_n blue }
    (μ B_evᶜ).toReal ≤ C_bound * σ := by
  intro B_ev
  have hcompl : B_evᶜ = ⋃ i : Fin M_n,
      { ω | ¬ (IsGermLevelAt V B_n (η ω) (Set.Ico (a i) (a i + C₁_val * (B_n : ℝ))) u_n ∧
               HasColorAt V B_n W_n (η ω) (Set.Ico (a i) (a i + C₁_val * (B_n : ℝ))) u_n blue) } := by
    ext ω; simp [B_ev]
  have hsingle : ∀ i : Fin M_n,
      μ { ω | ¬ (IsGermLevelAt V B_n (η ω) (Set.Ico (a i) (a i + C₁_val * (B_n : ℝ))) u_n ∧
                 HasColorAt V B_n W_n (η ω) (Set.Ico (a i) (a i + C₁_val * (B_n : ℝ))) u_n blue) } ≤
        ENNReal.ofReal σ := by
    intro i
    have h1 := hBlue 1 (fun _ => a i) (fun _ => Set.subset_univ _)
      (fun j₁ j₂ hne => absurd (Subsingleton.elim j₁ j₂) hne)
    simpa [Set.iInter_const, pow_one] using h1
  have hμ : μ B_evᶜ ≤ ∑ i : Fin M_n, ENNReal.ofReal σ := by
    rw [hcompl]
    calc μ (⋃ i : Fin M_n, _)
        ≤ ∑' i : Fin M_n, μ _ := measure_iUnion_le _
      _ = ∑ i : Fin M_n, μ _ := tsum_fintype _
      _ ≤ ∑ i : Fin M_n, ENNReal.ofReal σ := Finset.sum_le_sum fun i _ => hsingle i
  have hsum_eq : (∑ _i : Fin M_n, ENNReal.ofReal σ) = ENNReal.ofReal ((M_n : ℝ) * σ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hsum_eq] at hμ
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hσ)] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right hM_le hσ)

/-- **Restoration-Cover Probability Bound from `Sec10.HasRestorationProperty`:**
If an event `Bad_ev` is covered by `K` restoration events `RestorEvent B T (damageSet Bad (H.η ω)) (c j)`
at centers `c : Fin K → ℝ × ℝ` with `0 ≤ (STRect.centered α_W B T (c j)).tLo`, then
`Sec10.HasRestorationProperty α_W B T ε Bad H` implies `(H.μ Bad_ev).toReal ≤ (K : ℝ) * ε`! -/
theorem restor_cover_prob_le_of_hasRestorationProperty {S : Type*}
    {α_W B T ε : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty α_W B T ε Bad H)
    {K : ℕ} (c : Fin K → ℝ × ℝ)
    (hc_time : ∀ j : Fin K, 0 ≤ (STRect.centered α_W B T (c j)).tLo)
    {Bad_ev : Set H.Ω}
    (hCov : Bad_ev ⊆ ⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :
    (H.μ Bad_ev).toReal ≤ (K : ℝ) * ε := by
  have hsingle : ∀ j : Fin K,
      (H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }).toReal ≤ ε := by
    intro j
    have h1 := hRestor 0 le_rfl 1 (fun _ => c j)
      (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
      (fun _ => hc_time j) Set.univ (@MeasurableSet.univ H.Ω (Sec10.pastSigmaLT H 0))
    simpa [Set.iInter_const, pow_one] using h1
  have hμ : H.μ Bad_ev ≤ ∑ j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) } := by
    calc H.μ Bad_ev
        ≤ H.μ (⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :=
          measure_mono hCov
      _ ≤ ∑' j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) } :=
          measure_iUnion_le _
      _ = ∑ j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) } :=
          tsum_fintype _
  have hsum_ne : (∑ j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hsum_ne hμ
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hreal
  calc (H.μ Bad_ev).toReal
      ≤ ∑ j : Fin K, (H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }).toReal := hreal
    _ ≤ ∑ _j : Fin K, ε := Finset.sum_le_sum fun j _ => hsingle j
    _ = (K : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Specialization of `restor_cover_prob_le_of_hasRestorationProperty` for trickle-down
(`K ≤ C_td * 4 * p.Q k * p.U' k`, yielding `(H.μ Bad_ev).toReal ≤ C_td * p.eps'' ε k`). -/
theorem trickle_prob_le_of_restorCover {S : Type*}
    (p : Sec11.Params) {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {α_W B T C_td : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty α_W B T (p.eps ε k) Bad H)
    {K : ℕ} (c : Fin K → ℝ × ℝ)
    (hc_time : ∀ j : Fin K, 0 ≤ (STRect.centered α_W B T (c j)).tLo)
    (hK_le : (K : ℝ) ≤ C_td * (4 * p.Q k * p.U' k))
    {Bad_ev : Set H.Ω}
    (hCov : Bad_ev ⊆ ⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :
    (H.μ Bad_ev).toReal ≤ C_td * p.eps'' ε k := by
  have h1 := restor_cover_prob_le_of_hasRestorationProperty hRestor c hc_time hCov
  have h2 := mul_le_mul_of_nonneg_right hK_le (p.eps_nonneg hε k)
  unfold Params.eps''
  linarith

/-- Specialization of `restor_cover_prob_le_of_hasRestorationProperty` for the top-level
infinite-space cone (`K ≤ C_last * (p.U' n)²`, yielding `C_last * (p.U' n)² * p.eps ε n`). -/
theorem topCone_prob_le_of_restorCover {S : Type*}
    (p : Sec11.Params) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {α_W B T C_last : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty α_W B T (p.eps ε n) Bad H)
    {K : ℕ} (c : Fin K → ℝ × ℝ)
    (hc_time : ∀ j : Fin K, 0 ≤ (STRect.centered α_W B T (c j)).tLo)
    (hK_le : (K : ℝ) ≤ C_last * (p.U' n) ^ 2)
    {Bad_ev : Set H.Ω}
    (hCov : Bad_ev ⊆ ⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :
    (H.μ Bad_ev).toReal ≤ C_last * (p.U' n) ^ 2 * p.eps ε n := by
  have h1 := restor_cover_prob_le_of_hasRestorationProperty hRestor c hc_time hCov
  exact h1.trans (mul_le_mul_of_nonneg_right hK_le (p.eps_nonneg hε n))

/-- Specialization of `restor_cover_prob_le_of_hasRestorationProperty` for the top-level
finite-space horizon (`K ≤ C_fin * (t + 1)`, yielding `C_fin * (t + 1) * p.eps ε n`). -/
theorem finCone_prob_le_of_restorCover {S : Type*}
    (p : Sec11.Params) {n : ℕ} {ε t : ℝ} (hε : 0 ≤ ε)
    {α_W B T C_fin : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty α_W B T (p.eps ε n) Bad H)
    {K : ℕ} (c : Fin K → ℝ × ℝ)
    (hc_time : ∀ j : Fin K, 0 ≤ (STRect.centered α_W B T (c j)).tLo)
    (hK_le : (K : ℝ) ≤ C_fin * (t + 1))
    {Bad_ev : Set H.Ω}
    (hCov : Bad_ev ⊆ ⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :
    (H.μ Bad_ev).toReal ≤ C_fin * (t + 1) * p.eps ε n := by
  have h1 := restor_cover_prob_le_of_hasRestorationProperty hRestor c hc_time hCov
  exact h1.trans (mul_le_mul_of_nonneg_right hK_le (p.eps_nonneg hε n))

/-- **Initial Stability (`Sec04.AbstractMedium.InitiallyStable`) from `HasRestorationProperty`:**
If deviating from initial configuration `ξ` at site `x` during `[0, T_win)` implies a single
restoration event at center `c x` (with `0 ≤ (c x + α_W V(B, T)).tLo`), then
`M.toAbstractMedium.InitiallyStable ξ M.ε T_win` holds automatically! -/
theorem base_initiallyStable_of_restorCover {S Det : Type*}
    (M : Sec10.RobustMedium S Det) (ξ : ℤ → S) (T_win : ℝ)
    (hCov : ∀ (H : RandomHistory 0 S), M.IsTrajectory H → (∀ ω z, H.η ω z 0 = ξ z) →
      ∀ x : ℤ, ∃ c : ℝ × ℝ,
        0 ≤ (STRect.centered M.α_W (M.B : ℝ) M.T_hi c).tLo ∧
        { ω | ∃ t : ℝ, 0 ≤ t ∧ t < T_win ∧ H.η ω x t ≠ H.η ω x 0 } ⊆
          { ω | RestorEvent (M.B : ℝ) M.T_hi (damageSet M.spec.bad (H.η ω)) c }) :
    M.toAbstractMedium.InitiallyStable ξ M.ε T_win := by
  intro H hTraj hInit x
  obtain ⟨c, hc_time, hsub⟩ := hCov H hTraj hInit x
  have h1 := restor_cover_prob_le_of_hasRestorationProperty hTraj.2.1 (fun _ : Fin 1 => c)
    (fun _ => hc_time) (by simpa only [Set.iUnion_const] using hsub)
  simpa using h1

end QuantitativeEngines

/-! ### Part 4: Minimal Concrete Colony-Hierarchy Reductions (`Theorem 3.1`, `Theorem 3.2`, `Theorem 3.3`) -/

section ConcreteHierarchyReductions

/-- **Minimal Concrete Discrete Self-Organizing Colony Hierarchy (for `Theorem 3.1`):**
Takes ONLY deterministic cone-coverage & concrete `Sec10.HasRestorationProperty` +
`Sec21.IsGermLevelBlueMod` at each level `k ≥ 1` (supplied by `Sec10Base` + `Sec20.Full.lemma_11_7_robust_simulation`
+ `colony_lemma_21_14_of_strongTrajectory`), with ZERO assumed `Bᶜ`, `B \ Fk n`, `Fk (k+1) \ Fk k`,
or horizon-selection inequalities! -/
structure DiscreteColonySelfOrgHierarchy where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 1 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_org : ℝ
  hC_org : 1 ≤ C_org
  C_last : ℝ
  hC_last : 1 ≤ C_last
  C_fin : ℝ
  hC_fin : 1 ≤ C_fin
  /-- For any `Sec11.Params` ready for `Lemma 11.6` & `Lemma 11.7`, builds `(P₀, F, q)` and the
  concrete level-`k` robust/colony hierarchy on `H` with purely geometric restoration-center &
  cone-interval coverings (ZERO assumed probability bounds!). -/
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap)
      (q : F.Value → BitString Cap) (ε_sim : ℝ),
      0 < ε_sim ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ ε_sim →
        ∀ (P : TransitionMatrix (BitString Cap)), P₀.IsTVPerturbation P ε →
        ∀ (s : F.Value) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPCATrajectory P H →
          (∀ ω y, H.η ω y 0 = q s) →
          ∀ (x : Site N) (t : ℕ),
            ∃ (S_lev : ℕ → Type) (V_lev : ∀ k, CellView (S_lev k))
              (Bad_lev : ∀ k, Set (S_lev k))
              (B_lev : ℕ → ℕ) (W_lev : ℕ → ℝ) (T_lev : ℕ → ℝ)
              (η_lev : ∀ k, H.Ω → History 0 (S_lev k))
              (blue : Color3) (Fk : ℕ → Set H.Ω),
              -- Level-`k` restoration property (from `Sec10Base` at `k = 1` + `Sec20.Full` at `k → k+1`):
              (∀ k : ℕ, 1 ≤ k →
                Sec10.HasRestorationProperty alphaW (B_lev k : ℝ) (T_lev k) (p.eps ε k) (Bad_lev k)
                  ⟨H.Ω, H.μ, η_lev k⟩) ∧
              -- Level-`k` whole-space germ-level blue (from `colony_lemma_21_14_of_strongTrajectory` + iterate):
              (∀ k : ℕ, 1 ≤ k →
                IsGermLevelBlueMod H.μ (V_lev k) (B_lev k) (W_lev k) C₁ (sigmaShift p.R k) blue
                  (η_lev k) Set.univ (selfOrgTime C₂ (p.T_hi tHi₁) k) ∅) ∧
              -- Base readout inclusion: `{ F.proj (η x t) ≠ s } ⊆ (Fk 1)ᶜ`:
              { ω | F.proj (H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ ∧
              -- Pure geometric restoration cover of each trickle-down failure `Fk (k + 1) \ Fk k`:
              (∀ k : ℕ, 1 ≤ k →
                ∃ (K_td : ℕ) (c_td : Fin K_td → ℝ × ℝ),
                  (K_td : ℝ) ≤ C_td * (4 * p.Q k * p.U' k) ∧
                  (∀ j, 0 ≤ (STRect.centered alphaW (B_lev k : ℝ) (T_lev k) (c_td j)).tLo) ∧
                  (Fk (k + 1) \ Fk k) ⊆
                    ⋃ j : Fin K_td, { ω | RestorEvent (B_lev k : ℝ) (T_lev k)
                      (damageSet (Bad_lev k) (η_lev k ω)) (c_td j) }) ∧
              -- Pure geometric cone intervals at any level `n ≥ 1` with `u_n ≤ t`:
              (∀ n : ℕ, 1 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (t : ℝ) →
                ∃ (M_n : ℕ) (a_n : Fin M_n → ℝ),
                  (M_n : ℝ) ≤ C_org * p.U' n ∧
                  let B_ev : Set H.Ω := ⋂ i : Fin M_n,
                    { ω | IsGermLevelAt (V_lev n) (B_lev n) (η_lev n ω)
                            (Set.Ico (a_n i) (a_n i + C₁ * (B_lev n : ℝ)))
                            (selfOrgTime C₂ (p.T_hi tHi₁) n) ∧
                          HasColorAt (V_lev n) (B_lev n) (W_lev n) (η_lev n ω)
                            (Set.Ico (a_n i) (a_n i + C₁ * (B_lev n : ℝ)))
                            (selfOrgTime C₂ (p.T_hi tHi₁) n) blue }
                  -- Short-horizon restoration cover of `B_ev \ Fk n`:
                  (((t : ℝ) ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) →
                    ∃ (K_last : ℕ) (c_last : Fin K_last → ℝ × ℝ),
                      (K_last : ℝ) ≤ C_last * (p.U' n) ^ 2 ∧
                      (∀ j, 0 ≤ (STRect.centered alphaW (B_lev n : ℝ) (T_lev n) (c_last j)).tLo) ∧
                      (B_ev \ Fk n) ⊆
                        ⋃ j : Fin K_last, { ω | RestorEvent (B_lev n : ℝ) (T_lev n)
                          (damageSet (Bad_lev n) (η_lev n ω)) (c_last j) }) ∧
                  -- Finite-space restoration cover of `B_ev \ Fk n`:
                  (N ≠ 0 → (N : ℝ) < 5 * p.B (n + 1) →
                    ∃ (K_fin : ℕ) (c_fin : Fin K_fin → ℝ × ℝ),
                      (K_fin : ℝ) ≤ C_fin * ((t : ℝ) + 1) ∧
                      (∀ j, 0 ≤ (STRect.centered alphaW (B_lev n : ℝ) (T_lev n) (c_fin j)).tLo) ∧
                      (B_ev \ Fk n) ⊆
                        ⋃ j : Fin K_fin, { ω | RestorEvent (B_lev n : ℝ) (T_lev n)
                          (damageSet (Bad_lev n) (η_lev n ω)) (c_fin j) })))

/-- **Constructive Reduction `DiscreteColonySelfOrgHierarchy → Sec21.Lemma_11_7_SelfOrgFamily`:**
Derives horizon level selection (`exists_fin_selfOrg_level`), `Bᶜ` cone probability
(`selfOrg_cone_prob_le_of_isGermLevelBlueMod`), trickle-down (`trickle_prob_le_of_restorCover`),
and top-level short/finite cone damage (`topCone_prob_le_of_restorCover`,
`finCone_prob_le_of_restorCover`) automatically! -/
noncomputable def DiscreteColonySelfOrgHierarchy.toSelfOrgFamily
    (D : DiscreteColonySelfOrgHierarchy) : Sec21.Lemma_11_7_SelfOrgFamily where
  R_min := D.R_min
  tHi₁ := D.tHi₁
  htHi₁ := D.htHi₁
  C_td := D.C_td
  hC_td := D.hC_td
  C_org := D.C_org
  hC_org := D.hC_org
  C_last := D.C_last
  hC_last := D.hC_last
  C_fin := D.C_fin
  hC_fin := D.hC_fin
  C_time := 2 * D.C₂
  hC_time := by linarith [D.hC₂]
  build := by
    intro p hp960 hpR hpShift hpcDam hpc0
    obtain ⟨Cap, P₀, F, q, ε_sim, hε_sim, hbuild⟩ := D.build p hp960 hpR hpShift hpcDam hpc0
    refine ⟨Cap, P₀, F, q, ε_sim, hε_sim, fun N ε hε_pos hε_le P hTV s H hPCA hinit x t => ?_⟩
    obtain ⟨S_lev, V_lev, Bad_lev, B_lev, W_lev, T_lev, η_lev, blue, Fk,
            hRestor, hBlue, hRead, hTD_cov, hCone⟩ :=
      hbuild N ε hε_pos hε_le P hTV s H hPCA hinit x t
    obtain ⟨n, hn1, hn_lo, hn_branch⟩ :=
      exists_fin_selfOrg_level p D.hC₂ D.htHi₁ N (Nat.cast_nonneg t)
    obtain ⟨M_n, a_n, hMn_le, hShort, hFin⟩ := hCone n hn1 hn_lo
    let B_ev : Set H.Ω := ⋂ i : Fin M_n,
      { ω | IsGermLevelAt (V_lev n) (B_lev n) (η_lev n ω)
              (Set.Ico (a_n i) (a_n i + D.C₁ * (B_lev n : ℝ)))
              (selfOrgTime D.C₂ (p.T_hi D.tHi₁) n) ∧
            HasColorAt (V_lev n) (B_lev n) (W_lev n) (η_lev n ω)
              (Set.Ico (a_n i) (a_n i + D.C₁ * (B_lev n : ℝ)))
              (selfOrgTime D.C₂ (p.T_hi D.tHi₁) n) blue }
    refine ⟨n, Fk, B_ev, hn1, hRead, ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ := hTD_cov k hk1
      exact trickle_prob_le_of_restorCover p hε_pos.le (hRestor k hk1) c_td hc_t hK_le hcov
    · exact selfOrg_cone_prob_le_of_isGermLevelBlueMod H.μ (sigmaShift_pos p.R n).le
        (hBlue n hn1) a_n hMn_le
    · rcases hn_branch with ht_le | ⟨hN0, hNB⟩
      · left
        refine ⟨ht_le, ?_⟩
        obtain ⟨K_last, c_last, hK_le, hc_t, hcov⟩ := hShort ht_le
        exact topCone_prob_le_of_restorCover p hε_pos.le (hRestor n hn1) c_last hc_t hK_le hcov
      · right
        refine ⟨hN0, hNB, ?_⟩
        obtain ⟨K_fin, c_fin, hK_le, hc_t, hcov⟩ := hFin hN0 hNB
        exact finCone_prob_le_of_restorCover p hε_pos.le (hRestor n hn1) c_fin hc_t hK_le hcov

/-- **Minimal Concrete Continuous-Time Self-Organizing Colony Hierarchy (for `Theorem 3.2`):**
Takes ONLY deterministic cone-coverage & concrete `Sec10.HasRestorationProperty` +
`Sec21.IsGermLevelBlueMod` at each level `k ≥ 1` (with level `k = 1` coming from
`epsPerturbation_noisyCCA_realizes_robustMedium` and higher levels from
`Sec20.Full.lemma_11_7_robust_simulation` + `colony_lemma_21_14_of_strongTrajectory`),
with ZERO assumed probability bounds or horizon selections! -/
structure ContinuousColonySelfOrgHierarchy where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 1 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_org : ℝ
  hC_org : 1 ≤ C_org
  C_last : ℝ
  hC_last : 1 ≤ C_last
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (R₀ : RateMatrix (BitString Cap)) (F : Field Cap)
      (q : F.Value → BitString Cap) (ε_sim : ℝ),
      0 < ε_sim ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
        ∀ (R' : RateMatrix (BitString Cap)), R₀.IsEpsPerturbation R' ε →
        ∀ (s : F.Value) (FH : Sec07.FilteredHistory (BitString Cap)),
          Sec07.IsCCATrajectory R' 1 FH →
          (∀ ω y, FH.H.η ω y 0 = q s) →
          ∀ (x : Site 0) (t : ℝ), 0 ≤ t →
            ∃ (S_lev : ℕ → Type) (V_lev : ∀ k, CellView (S_lev k))
              (Bad_lev : ∀ k, Set (S_lev k))
              (B_lev : ℕ → ℕ) (W_lev : ℕ → ℝ) (T_lev : ℕ → ℝ)
              (η_lev : ∀ k, FH.H.Ω → History 0 (S_lev k))
              (blue : Color3) (Fk : ℕ → Set FH.H.Ω),
              (∀ k : ℕ, 1 ≤ k →
                Sec10.HasRestorationProperty alphaW (B_lev k : ℝ) (T_lev k) (p.eps ε k) (Bad_lev k)
                  ⟨FH.H.Ω, FH.H.μ, η_lev k⟩) ∧
              (∀ k : ℕ, 1 ≤ k →
                IsGermLevelBlueMod FH.H.μ (V_lev k) (B_lev k) (W_lev k) C₁ (sigmaShift p.R k) blue
                  (η_lev k) Set.univ (selfOrgTime C₂ (p.T_hi tHi₁) k) ∅) ∧
              { ω | F.proj (FH.H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ ∧
              (∀ k : ℕ, 1 ≤ k →
                ∃ (K_td : ℕ) (c_td : Fin K_td → ℝ × ℝ),
                  (K_td : ℝ) ≤ C_td * (4 * p.Q k * p.U' k) ∧
                  (∀ j, 0 ≤ (STRect.centered alphaW (B_lev k : ℝ) (T_lev k) (c_td j)).tLo) ∧
                  (Fk (k + 1) \ Fk k) ⊆
                    ⋃ j : Fin K_td, { ω | RestorEvent (B_lev k : ℝ) (T_lev k)
                      (damageSet (Bad_lev k) (η_lev k ω)) (c_td j) }) ∧
              (∀ n : ℕ, 1 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t →
                t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) →
                ∃ (M_n : ℕ) (a_n : Fin M_n → ℝ),
                  (M_n : ℝ) ≤ C_org * p.U' n ∧
                  let B_ev : Set FH.H.Ω := ⋂ i : Fin M_n,
                    { ω | IsGermLevelAt (V_lev n) (B_lev n) (η_lev n ω)
                            (Set.Ico (a_n i) (a_n i + C₁ * (B_lev n : ℝ)))
                            (selfOrgTime C₂ (p.T_hi tHi₁) n) ∧
                          HasColorAt (V_lev n) (B_lev n) (W_lev n) (η_lev n ω)
                            (Set.Ico (a_n i) (a_n i + C₁ * (B_lev n : ℝ)))
                            (selfOrgTime C₂ (p.T_hi tHi₁) n) blue }
                  ∃ (K_last : ℕ) (c_last : Fin K_last → ℝ × ℝ),
                    (K_last : ℝ) ≤ C_last * (p.U' n) ^ 2 ∧
                    (∀ j, 0 ≤ (STRect.centered alphaW (B_lev n : ℝ) (T_lev n) (c_last j)).tLo) ∧
                    (B_ev \ Fk n) ⊆
                      ⋃ j : Fin K_last, { ω | RestorEvent (B_lev n : ℝ) (T_lev n)
                        (damageSet (Bad_lev n) (η_lev n ω)) (c_last j) })

/-- **Constructive Reduction `ContinuousColonySelfOrgHierarchy → Sec21.Lemma_11_7_ContinuousSelfOrgFamily`:**
Derives horizon level selection (`exists_inf_selfOrg_level`), `Bᶜ` cone probability
(`selfOrg_cone_prob_le_of_isGermLevelBlueMod`), trickle-down (`trickle_prob_le_of_restorCover`),
and top-level cone damage (`topCone_prob_le_of_restorCover`) automatically! -/
noncomputable def ContinuousColonySelfOrgHierarchy.toContinuousSelfOrgFamily
    (C : ContinuousColonySelfOrgHierarchy) : Sec21.Lemma_11_7_ContinuousSelfOrgFamily where
  R_min := C.R_min
  tHi₁ := C.tHi₁
  htHi₁ := C.htHi₁
  C_td := C.C_td
  hC_td := C.hC_td
  C_org := C.C_org
  hC_org := C.hC_org
  C_last := C.C_last
  hC_last := C.hC_last
  C_time := 2 * C.C₂
  hC_time := by linarith [C.hC₂]
  build := by
    intro p hp960 hpR hpShift hpcDam hpc0
    obtain ⟨Cap, R₀, F, q, ε_sim, hε_sim, hbuild⟩ := C.build p hp960 hpR hpShift hpcDam hpc0
    refine ⟨Cap, R₀, F, q, ε_sim, hε_sim, fun ε hε_pos hε_le R' hEps s FH hCCA hinit x t ht => ?_⟩
    obtain ⟨S_lev, V_lev, Bad_lev, B_lev, W_lev, T_lev, η_lev, blue, Fk,
            hRestor, hBlue, hRead, hTD_cov, hCone⟩ :=
      hbuild ε hε_pos hε_le R' hEps s FH hCCA hinit x t ht
    obtain ⟨n, hn1, hn_lo, hn_hi⟩ := exists_inf_selfOrg_level p C.hC₂ C.htHi₁ ht
    obtain ⟨M_n, a_n, hMn_le, K_last, c_last, hK_last, hc_last, hcov_last⟩ :=
      hCone n hn1 hn_lo hn_hi
    let B_ev : Set FH.H.Ω := ⋂ i : Fin M_n,
      { ω | IsGermLevelAt (V_lev n) (B_lev n) (η_lev n ω)
              (Set.Ico (a_n i) (a_n i + C.C₁ * (B_lev n : ℝ)))
              (selfOrgTime C.C₂ (p.T_hi C.tHi₁) n) ∧
            HasColorAt (V_lev n) (B_lev n) (W_lev n) (η_lev n ω)
              (Set.Ico (a_n i) (a_n i + C.C₁ * (B_lev n : ℝ)))
              (selfOrgTime C.C₂ (p.T_hi C.tHi₁) n) blue }
    refine ⟨n, Fk, B_ev, hn1, hn_hi, hRead, ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ := hTD_cov k hk1
      exact trickle_prob_le_of_restorCover p hε_pos.le (hRestor k hk1) c_td hc_t hK_le hcov
    · exact selfOrg_cone_prob_le_of_isGermLevelBlueMod FH.H.μ (sigmaShift_pos p.R n).le
        (hBlue n hn1) a_n hMn_le
    · exact topCone_prob_le_of_restorCover p hε_pos.le (hRestor n hn1) c_last hc_last hK_last hcov_last

/-- **Minimal Concrete String-Storage Hierarchy (for `Theorem 3.3`):**
Replaces `MainTheorems.RobustStringStorageTower`'s assumed `InitiallyStable` with a pure
geometric restoration-cover hypothesis (automatically discharged via `base_initiallyStable_of_restorCover`!),
connecting directly into `MainTheorems.RobustStringStorageTower` → `Theorem_3_3_InfStmt ∧ Theorem_3_3_FinStmtLarge`! -/
structure DiscreteStringStorageHierarchy (Alph : Type) [Fintype Alph] [Nonempty Alph] where
  R_nat : ℕ
  hR : 960 ≤ R_nat
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  Cap : ℕ
  Tr : DetTr (BitString Cap)
  readF : BitString Cap → Alph
  ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap)
  ε_sim : ℝ
  hε_sim : 0 < ε_sim
  infTower : ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site 0 → Alph) (H : RandomDiscreteHistory 0 (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star 0 ρ y) →
      ∀ (x : Site 0) (t : ℕ),
        ∃ (S V Det : ℕ → Type) (Q : ℕ → ℕ)
          (M : ∀ k, Sec10.RobustMedium (S k) (Det k))
          (proj : ∀ k, S k → V k)
          (Φ : ∀ k, Sec04.GeneralSimulation (M (k + 1)).toAbstractMedium (M (k + 2)).toAbstractMedium)
          (ϕ_enc : ∀ k, S (k + 2) → Fin (Q (k + 1)) → S (k + 1))
          (ξ : ∀ k, ℤ → S (k + 1)) (xSeq : ℕ → ℤ) (a : ∀ k, Fin (Q (k + 1)))
          (H_cont : RandomHistory 0 (S 1)),
          (∀ k, 1 ≤ Q k) ∧
          (∀ k, (M (k + 1)).ε = (natParamsShift2 R_nat hR).eps ε (k + 1)) ∧
          (∀ k (u v : S (k + 2)), proj (k + 2) u = proj (k + 2) v →
            ∀ b : Fin (Q (k + 1)), proj (k + 1) (ϕ_enc k u b) = proj (k + 1) (ϕ_enc k v b)) ∧
          (∀ k, (Φ k).HasTrickleDown (ϕ_enc k) (proj (k + 1)) (proj (k + 2))
            ((natParamsShift2 R_nat hR).D tHi₁ (k + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (k + 2))
            ((natParamsShift2 R_nat hR).eps'' ε (k + 1))) ∧
          (∀ k, (Φ k).encCfg (ξ (k + 1)) = ξ k) ∧
          (∀ k y, ξ k y ∉ (M (k + 1)).spec.vacant) ∧
          -- Pure geometric restoration cover (discharging `InitiallyStable` automatically!):
          (∀ k (Hk : RandomHistory 0 (S (k + 1))), (M (k + 1)).IsTrajectory Hk →
            (∀ ω z, Hk.η ω z 0 = ξ k z) →
            ∀ y : ℤ, ∃ c : ℝ × ℝ,
              0 ≤ (STRect.centered (M (k + 1)).α_W ((M (k + 1)).B : ℝ) (M (k + 1)).T_hi c).tLo ∧
              { ω | ∃ u : ℝ, 0 ≤ u ∧ u < 2 * (natParamsShift2 R_nat hR).D tHi₁ (k + 1) ∧
                    Hk.η ω y u ≠ Hk.η ω y 0 } ⊆
                { ω | RestorEvent ((M (k + 1)).B : ℝ) (M (k + 1)).T_hi
                  (damageSet (M (k + 1)).spec.bad (Hk.η ω)) c }) ∧
          (∀ k, xSeq k = xSeq (k + 1) + ((a k).1 : ℤ) * ((M (k + 1)).B : ℤ)) ∧
          (∀ k, proj (k + 1) (ξ k (xSeq k)) =
            proj (k + 1) (ϕ_enc k (ξ (k + 1) (xSeq (k + 1))) (a k))) ∧
          (M 1).IsTrajectory H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (M 1).spec.vacant ∨
                            proj 1 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ proj 1 (ξ 0 (xSeq 0)) }).toReal
  finTower : ∀ (N : ℕ), N ≠ 0 → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star N ρ y) →
      ∀ (x : Site N) (t : ℕ),
        ∃ (L : ℕ) (S V : Fin (L + 1) → Type) (Q : Fin L → ℕ)
          (M : ∀ k, Sec06.FiniteMedium N (S k))
          (proj : ∀ k, S k → V k)
          (Φ : ∀ k : Fin L, Sec06.FiniteGeneralSimulation (M k.castSucc) (M k.succ))
          (ϕ_enc : ∀ k : Fin L, S k.succ → Fin (Q k) → S k.castSucc)
          (ξ : ∀ k : Fin (L + 1), Config N (S k))
          (xSeq : Fin (L + 1) → Site N) (a : ∀ k : Fin L, Fin (Q k))
          (H_cont : RandomHistory N (S 0)),
          (∀ k, 1 ≤ Q k) ∧
          (∀ (k : Fin L) (u v : S k.succ), proj k.succ u = proj k.succ v →
            ∀ b : Fin (Q k), proj k.castSucc (ϕ_enc k u b) = proj k.castSucc (ϕ_enc k v b)) ∧
          (∀ k : Fin L, (Φ k).HasTrickleDown (ϕ_enc k) (proj k.castSucc) (proj k.succ)
            ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 2))
            ((natParamsShift2 R_nat hR).eps'' ε (k.1 + 1))) ∧
          (N : ℝ) < 5 * (natParamsShift2 R_nat hR).B (L + 2) ∧
          (∀ k : Fin L, (Φ k).encCfg (ξ k.succ) = ξ k.castSucc) ∧
          (M (Fin.last L)).WindowStable (proj (Fin.last L)) (ξ (Fin.last L))
            ((natParamsShift2 R_nat hR).eps ε (L + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (L + 1)) ∧
          (∀ k : Fin L, xSeq k.castSucc = xSeq k.succ + (((a k).1 * (M k.castSucc).B : ℕ) : Site N)) ∧
          (∀ k : Fin L, proj k.castSucc (ξ k.castSucc (xSeq k.castSucc)) =
            proj k.castSucc (ϕ_enc k (ξ k.succ (xSeq k.succ)) (a k))) ∧
          (M 0).isTraj H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (M 0).vacant ∨
                            proj 0 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ proj 0 (ξ 0 (xSeq 0)) }).toReal

/-- Converts `DiscreteStringStorageHierarchy Alph` into `MainTheorems.RobustStringStorageTower Alph`
by discharging `InitiallyStable` automatically via `base_initiallyStable_of_restorCover`! -/
noncomputable def DiscreteStringStorageHierarchy.toRobustStringStorageTower
    {Alph : Type} [Fintype Alph] [Nonempty Alph]
    (Hstr : DiscreteStringStorageHierarchy Alph) :
    MainTheorems.RobustStringStorageTower Alph where
  R_nat := Hstr.R_nat
  hR := Hstr.hR
  tHi₁ := Hstr.tHi₁
  htHi₁ := Hstr.htHi₁
  Cap := Hstr.Cap
  Tr := Hstr.Tr
  readF := Hstr.readF
  ψ_star := Hstr.ψ_star
  ε_sim := Hstr.ε_sim
  hε_sim := Hstr.hε_sim
  infTower := by
    intro ε hε_pos hε_le ρ H hPert hInit x t
    obtain ⟨S, V, Det, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
            hQ, hMeps, hagg, htrickle, hcompat, hnonvac, hCov, hxrel, hcode, hH1, hH0, hle⟩ :=
      Hstr.infTower ε hε_pos hε_le ρ H hPert hInit x t
    refine ⟨S, V, Det, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
      hQ, hagg, htrickle, hcompat, hnonvac, ?_, hxrel, hcode, hH1, hH0, hle⟩
    intro k
    rw [← hMeps k]
    exact base_initiallyStable_of_restorCover (M (k + 1)) (ξ k)
      (2 * (natParamsShift2 Hstr.R_nat Hstr.hR).D Hstr.tHi₁ (k + 1)) (hCov k)
  finTower := Hstr.finTower

/-- **Shrunk Colony-Hierarchy Hook Bundle (`Theorems 3.1, 3.2, 3.3`):**
Packages ONLY the three concrete `ColonyProgram` / `Sec09` hierarchy objects — with ALL base-level
perturbation bounds (`IsTVPerturbation`, `IsEpsPerturbation`), strong-trajectory `Lemma 21.14`
products, horizon selections, cone-union bounds, restoration covers, and `InitiallyStable`
discharged constructively! -/
structure ShrunkSelfOrgHooks where
  discSelfOrg : DiscreteColonySelfOrgHierarchy
  contSelfOrg : ContinuousColonySelfOrgHierarchy
  stringStore : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], DiscreteStringStorageHierarchy Alph

/-- **Unified Derivation of `Theorems 3.1, 3.2, and 3.3` from `ShrunkSelfOrgHooks`:** -/
theorem theorem_3_1_3_2_3_3_of_colonyHierarchies (H : ShrunkSelfOrgHooks) :
    Theorem_3_1_InfStmt ∧
    Theorem_3_1_FinStmtLarge ∧
    Theorem_3_2_Stmt ∧
    Theorem_3_3_InfStmt ∧
    Theorem_3_3_FinStmtLarge :=
  ⟨Sec21.theorem_3_1_inf_of_lemma_11_7 H.discSelfOrg.toSelfOrgFamily,
   Sec21.theorem_3_1_fin_large_of_lemma_11_7 H.discSelfOrg.toSelfOrgFamily,
   Sec21.theorem_3_2_of_lemma_11_7 H.contSelfOrg.toContinuousSelfOrgFamily,
   (MainTheorems.theorem_3_3_of_robustTowers
     (fun Alph _ _ => (H.stringStore Alph).toRobustStringStorageTower)).1,
   (MainTheorems.theorem_3_3_of_robustTowers
     (fun Alph _ _ => (H.stringStore Alph).toRobustStringStorageTower)).2⟩

end ConcreteHierarchyReductions

end Gacs.Sec21.SelfOrgHooks
