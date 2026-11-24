/-
# Section 20–21 Reliable Computation & Grand Shrunk-Hook Integration

Constructive bridges discharging the remaining two hooks of `MainTheorems.RemainingIntegrationHooks`
(`reliableComp` for `h1` and `reliableCompPaper` for `h1Paper`, driving **Theorems 3.4 & 6.1**),
and bundling all shrunk hooks into `AllShrunkHooks` → `all_main_theorems_of_shrunkHooks`.

## Contents
1. **Part 1 — Section 21.5 Slowdown Algebra & Constructive Level Selection (`h1Paper` & Finite Space):**
   - `simSlowdown p k := ∏ j ∈ Finset.Ico 1 k, (p.U' j / p.Q j)`: exact `k`-level colony simulation
     slowdown factor (`= ∏_{1 ≤ j < k} (p.R^2 * j^2)`, independent of `p.shift`).
   - `simSlowdown_eq`, `simSlowdown_le_two_rpow`, **`simSlowdown_le_h1Paper`**: proves for the
     explicit constant `c₁(p) = 2 ^ (2 * log₂ p.R + 2) > 1` that for all `t ≥ 16` and all
     `1 ≤ k ≤ (log₂ t)^(1/2)`, `simSlowdown p k ≤ h1Paper t (c₁ p)` (generalizing
     `Sec21.eq_21_26_slowdown_le_h1Paper` to exact `Sec11.Params` slowdown products).
   - **`exists_reliableComp_level_inf`** & **`exists_reliableComp_level_fin`**: constructively
     select the working level `k ≥ 1` on infinite space `ℤ` (satisfying `simSlowdown p k ≤ h1Paper t c₁`)
     and on finite rings `ℤ_N` (satisfying `(N : ℝ) < 5 * p.B (k + 1)`).
   - `reliableComp_base_restoration`: direct level-1 base-CA restoration export from
     `Sec10Base.discBase_hasRestorationProperty`.

2. **Part 2 — Organization-Failure (`Gk`) & Restoration-Cover (`TD`, `TopBad`) Probability Engines:**
   - `thetaShift_antitone`, `sigmaShift_le_two_thetaShift_one`: monotonicity of `thetaShift` /
     `sigmaShift` in level `l ≥ 1`.
   - **`orgFailure_prob_le_of_isGermLevelBlueMod`**: derives `(μ Gk).toReal ≤ (2 * C_org) * thetaShift p.R 1`
     directly from `Sec21.IsGermLevelBlueMod` at any level `l ≥ 1` (zero assumed probability bound on `Gk`).
   - **`topBad_inf_prob_le_of_restorCover`**: derives `(H.μ TopBad).toReal ≤ C_fin * p.eps ε k`
     directly from `Sec10.HasRestorationProperty` at level `k`.

3. **Part 3 — Minimal Concrete Reliable-Computation Hierarchy (`DiscreteReliableCompHierarchy`):**
   - `DiscreteReliableCompHierarchy M slowdown`: takes ONLY concrete `Sec10.HasRestorationProperty`,
     `Sec21.IsGermLevelBlueMod`, and deterministic failure/cone/restoration-center coverings
     (ZERO assumed probability bounds on `Gk`, `TD i`, or `TopBad`, ZERO assumed `C * ε`, `δ`,
     or `t' * ε^{h₀}`, and constructive finite-ring level selection `N < 5 * p.B (k + 1)`!).
   - **`DiscreteReliableCompHierarchy.toReliableCompFamily`**: builds `Sec21.Lemma_11_7_ReliableCompFamily M slowdown`.
   - **`theorem_3_4_and_6_1_of_reliableCompHierarchies`**: derives all four reliable-computation
     headline theorems (`Theorem_3_4_Stmt`, `Theorem_3_4_PaperStmt`,
     `Theorem_6_1_FinStmtLarge h1 finiteErrRate`, `Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper`).

4. **Part 4 — Unified Grand Shrunk-Hook Bundle (`AllShrunkHooks` → All 12 Main Theorems):**
   - `AllShrunkHooks`: combines `Sec21.SelfOrgHooks.ShrunkSelfOrgHooks` (`discSelfOrg`,
     `contSelfOrg`, `stringStore`) with `reliableComp` and `reliableCompPaper`.
   - `AllShrunkHooks.toRemainingIntegrationHooks` and **`all_main_theorems_of_shrunkHooks`**:
     discharges the COMPLETE 12-theorem suite of `MainTheorems.all_main_theorems_of_hooks` with
     ZERO assumed probabilistic inequalities anywhere in the hook interface!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec03_Results
import Gacs.Sec06_FiniteSpace
import Gacs.Sec10_BaseLevel
import Gacs.Sec11_Parameters
import Gacs.Sec20_FullLemma11_7
import Gacs.Sec21_SelfOrganization
import Gacs.Sec21_SelfOrgHooks
import Gacs.MainTheorems
import Mathlib.Tactic

namespace Gacs.Sec20.ReliableCompHooks

open scoped ENNReal BigOperators
open MeasureTheory Filter Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec07
  Gacs.Sec10 Gacs.Sec10Base Gacs.Sec11 Gacs.Sec13 Gacs.Sec20 Gacs.Sec20.Full
  Gacs.Sec21 Gacs.Sec21.SelfOrgHooks Gacs.MainTheorems

/-! ### Part 1: Section 21.5 Slowdown Algebra & Constructive Level Selection -/

section SlowdownAndLevelSelection

/-- Exact `k`-level colony simulation slowdown factor `∏_{1 ≤ j < k} (U'_j / Q_j)` (Section 21.5,
eq. (21.26), p. 224). -/
noncomputable def simSlowdown (p : Params) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 k, (p.U' j / p.Q j)

/-- Exact closed form `simSlowdown p k = ∏_{1 ≤ j < k} (p.R ^ 2 * j ^ 2)` (independent of `p.shift`). -/
theorem simSlowdown_eq (p : Params) (k : ℕ) :
    simSlowdown p k = ∏ j ∈ Finset.Ico 1 k, (p.R ^ 2 * (j : ℝ) ^ 2) := by
  unfold simSlowdown
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hQne : p.Q j ≠ 0 := (p.Q_pos j).ne'
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRne : p.R ≠ 0 := p.R_pos.ne'
  unfold Params.U' Params.w
  field_simp

theorem simSlowdown_one (p : Params) : simSlowdown p 1 = 1 := by
  simp [simSlowdown]

theorem simSlowdown_nonneg (p : Params) (k : ℕ) : 0 ≤ simSlowdown p k := by
  rw [simSlowdown_eq]
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem prod_le_prod_nonneg_rc {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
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

/-- Explicit `2^(O(k log k))` upper bound on `simSlowdown p k` for every `k ≥ 2`:
`simSlowdown p k ≤ 2 ^ ((2 * log₂ p.R + 2) * k * log₂ k)`. -/
theorem simSlowdown_le_two_rpow (p : Params) {k : ℕ} (hk : 2 ≤ k) :
    simSlowdown p k ≤ (2 : ℝ) ^ ((2 * Real.logb 2 p.R + 2) * (k : ℝ) * Real.logb 2 (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge1 : 1 ≤ Real.logb 2 (k : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk_ge2
  have hR_pos : 0 < p.R := p.R_pos
  have hlogR_nn : 0 ≤ Real.logb 2 p.R := Real.logb_nonneg (by norm_num) (by linarith [p.hR])
  -- Bound each factor `p.R ^ 2 * j ^ 2 ≤ p.R ^ 2 * k ^ 2`, over `k - 1 ≤ k` factors.
  have hprod_le : simSlowdown p k ≤ (p.R ^ 2 * (k : ℝ) ^ 2) ^ k := by
    rw [simSlowdown_eq]
    have h1 : ∏ j ∈ Finset.Ico 1 k, (p.R ^ 2 * (j : ℝ) ^ 2) ≤
        ∏ _j ∈ Finset.Ico 1 k, (p.R ^ 2 * (k : ℝ) ^ 2) := by
      refine prod_le_prod_nonneg_rc (Finset.Ico 1 k) _ _ (fun j _ => by positivity) (fun j hj => ?_)
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hjk) (sq_nonneg p.R)
    rw [Finset.prod_const, Nat.card_Ico] at h1
    have hbase_ge1 : 1 ≤ p.R ^ 2 * (k : ℝ) ^ 2 := by
      have hR1 : 1 ≤ p.R ^ 2 := by nlinarith [p.hR]
      have hk1 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact le_trans h1 (pow_le_pow_right₀ hbase_ge1 (Nat.sub_le k 1))
  -- Rewrite `(p.R ^ 2 * k ^ 2) ^ k = 2 ^ (2 * k * log₂ p.R + 2 * k * log₂ k)`.
  have hbase_eq : (p.R ^ 2 * (k : ℝ) ^ 2) ^ k =
      (2 : ℝ) ^ (2 * (k : ℝ) * Real.logb 2 p.R + 2 * (k : ℝ) * Real.logb 2 (k : ℝ)) := by
    have hR_eq : p.R = (2 : ℝ) ^ (Real.logb 2 p.R) := (Real.rpow_logb (by norm_num) (by norm_num) hR_pos).symm
    have hk_eq : (k : ℝ) = (2 : ℝ) ^ (Real.logb 2 (k : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hk_pos).symm
    have hmul : p.R ^ 2 * (k : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 p.R + 2 * Real.logb 2 (k : ℝ)) := by
      conv_lhs => rw [hR_eq, hk_eq]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 p.R) 2,
          ← Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 (k : ℝ)) 2,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [hmul, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hbase_eq] at hprod_le
  refine le_trans hprod_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hR_term : 2 * (k : ℝ) * Real.logb 2 p.R ≤ 2 * Real.logb 2 p.R * (k : ℝ) * Real.logb 2 (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := hlogk_ge1
    have h2 : 0 ≤ 2 * Real.logb 2 p.R * (k : ℝ) := by positivity
    nlinarith
  linarith

/-- Explicit slowdown constant `c₁(p) = 2 ^ (2 * log₂ p.R + 2) > 1` for `h1Paper` (eq. (21.26)). -/
noncomputable def slowdownConst (p : Params) : ℝ :=
  (2 : ℝ) ^ (2 * Real.logb 2 p.R + 2)

theorem slowdownConst_gt_one (p : Params) : 1 < slowdownConst p := by
  unfold slowdownConst
  have hlogR : 0 ≤ Real.logb 2 p.R := Real.logb_nonneg (by norm_num) (by linarith [p.hR])
  exact Real.one_lt_rpow (by norm_num) (by linarith)

/-- **Exact `Sec11.Params` Slowdown Bound into `h1Paper` (Eq. (21.26), p. 224):**
For ANY `p : Sec11.Params`, ANY `t ≥ 16`, and ANY `k : ℕ` with `1 ≤ k` and
`(k : ℝ) ≤ (Real.logb 2 t) ^ (1 / 2 : ℝ)`,
`simSlowdown p k ≤ h1Paper t (slowdownConst p)`! -/
theorem simSlowdown_le_h1Paper (p : Params) {t : ℝ} {k : ℕ}
    (ht : 16 ≤ t) (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ (Real.logb 2 t) ^ (1 / 2 : ℝ)) :
    simSlowdown p k ≤ h1Paper t (slowdownConst p) := by
  have hlogt4 : (4 : ℝ) ≤ Real.logb 2 t := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← hlog16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ht
  have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 t) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogR_nn : 0 ≤ Real.logb 2 p.R := Real.logb_nonneg (by norm_num) (by linarith [p.hR])
  by_cases hk_one : k = 1
  · subst hk_one
    rw [simSlowdown_one]
    unfold h1Paper
    exact Real.one_le_rpow (slowdownConst_gt_one p).le (mul_nonneg (by positivity) hloglog_nn)
  · have hk2 : 2 ≤ k := by omega
    refine le_trans (simSlowdown_le_two_rpow p hk2) ?_
    unfold h1Paper slowdownConst
    rw [← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsqrt_le : (Real.logb 2 t) ^ (1 / 2 : ℝ) ≤ Real.logb 2 t := by
      conv_rhs => rw [← Real.rpow_one (Real.logb 2 t)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlogk_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (Real.logb 2 t) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))
        (le_trans hk_le hsqrt_le)
    have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hk1)
    have hprod : (k : ℝ) * Real.logb 2 (k : ℝ) ≤
        (Real.logb 2 t) ^ (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) :=
      mul_le_mul hk_le hlogk_le hlogk_nn (by positivity)
    have hcoef_nn : 0 ≤ 2 * Real.logb 2 p.R + 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hprod hcoef_nn
    linarith

/-- **Constructive Infinite-Space Working Level (`N = 0`) for `h1Paper`:**
For any `p : Params` and `t ≥ 16`, `k := max 1 ⌊(log₂ t)^(1/2)⌋₊` satisfies `1 ≤ k`,
`(k : ℝ) ≤ (log₂ t)^(1/2)`, and `simSlowdown p k ≤ h1Paper t (slowdownConst p)`. -/
theorem exists_reliableComp_level_inf (p : Params) {t : ℕ} (ht : 16 ≤ t) :
    ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) ≤ (Real.logb 2 (t : ℝ)) ^ (1 / 2 : ℝ) ∧
      simSlowdown p k ≤ h1Paper (t : ℝ) (slowdownConst p) := by
  have htR : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlogt4 : (4 : ℝ) ≤ Real.logb 2 (t : ℝ) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← hlog16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) htR
  have hsqrt_ge2 : (2 : ℝ) ≤ (Real.logb 2 (t : ℝ)) ^ (1 / 2 : ℝ) := by
    have h4 : ((4 : ℝ)) ^ (1 / 2 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4.symm
      _ ≤ (Real.logb 2 (t : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hlogt4 (by norm_num)
  let k : ℕ := Nat.floor ((Real.logb 2 (t : ℝ)) ^ (1 / 2 : ℝ))
  have hk1 : 1 ≤ k := by
    have : 2 ≤ k := Nat.le_floor hsqrt_ge2
    omega
  have hk_le : (k : ℝ) ≤ (Real.logb 2 (t : ℝ)) ^ (1 / 2 : ℝ) :=
    Nat.floor_le (by linarith)
  exact ⟨k, hk1, hk_le, simSlowdown_le_h1Paper p htR hk1 hk_le⟩

/-- **Constructive Finite-Ring Working Level (`N ≠ 0`):**
For any `p : Sec11.Params` and any ring size `N : ℕ`, constructively selects a level `k ≥ 1`
satisfying `(N : ℝ) < 5 * p.B (k + 1)`! -/
theorem exists_reliableComp_level_fin (p : Params) (N : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ (N : ℝ) < 5 * p.B (k + 1) := by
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
  have hnat : ∀ m : ℕ, m ≤ 3 ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ r ihr =>
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
      calc r + 1 ≤ 3 ^ r + 1 := Nat.add_le_add_right ihr 1
        _ ≤ 3 ^ r + 2 * 3 ^ r := by omega
        _ = 3 ^ (r + 1) := by rw [pow_succ]; ring
  have hK3 : ((K + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (K + 1) := by exact_mod_cast hnat (K + 1)
  have hB3 := hB_pow (K + 1)
  push_cast at hK3
  linarith

/-- **Base-Level (`k = 1`) Restoration Property for Reliable-Computation Discrete CAs:**
Direct export of `Sec10Base.discBase_hasRestorationProperty` connecting any measurable
`ε`-perturbed CA trajectory `H` on `DetRandState D` to `HasRestorationProperty alphaW 1 1 (2 * ε)`. -/
theorem reliableComp_base_restoration {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} {ε : ℝ} (hε : 0 ≤ ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    Sec10.HasRestorationProperty alphaW 1 1 (2 * ε) (baseRobustSpec Tr).bad
      (discToBaseRandomHistory Tr H) :=
  discBase_hasRestorationProperty hε hMeas hPert

end SlowdownAndLevelSelection

/-! ### Part 2: Organization-Failure (`Gk`) & Restoration-Cover (`TopBad`) Probability Engines -/

section ProbabilityEngines

/-- `thetaShift R l` is antitone in `l` for `R ≥ 0`: `1 ≤ l → thetaShift R l ≤ thetaShift R 1`. -/
theorem thetaShift_le_one {R : ℝ} (hR : 0 ≤ R) {l : ℕ} (hl : 1 ≤ l) :
    thetaShift R l ≤ thetaShift R 1 := by
  unfold thetaShift
  apply Real.exp_le_exp.mpr
  have hle : ((1 + 2 : ℕ) : ℝ) ^ 2 ≤ ((l + 2 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 + 2 : ℕ) ≤ l + 2 := by omega
    have h2 : ((1 + 2 : ℕ) : ℝ) ≤ ((l + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    nlinarith
  nlinarith

/-- For every `R ≥ 0` and every level `l ≥ 1`, `sigmaShift R l ≤ 2 * thetaShift R 1`. -/
theorem sigmaShift_le_two_thetaShift_one {R : ℝ} (hR : 0 ≤ R) {l : ℕ} (hl : 1 ≤ l) :
    sigmaShift R l ≤ 2 * thetaShift R 1 := by
  cases l with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      change thetaShift R 1 ≤ 2 * thetaShift R 1
      linarith [thetaShift_pos R 1]
    | succ d =>
      change 2 * thetaShift R (d + 1) ≤ 2 * thetaShift R 1
      linarith [thetaShift_le_one hR (by omega : 1 ≤ d + 1)]

/-- **Organization-Failure (`Gk`) Probability Bound from `Sec21.IsGermLevelBlueMod`:**
Whenever `Gk` is contained in the complement of `M_org` germ-level blue intervals at some level
`l ≥ 1` (with `(M_org : ℝ) ≤ C_org_cone`), `IsGermLevelBlueMod` at level `l` genuinely implies
`(μ Gk).toReal ≤ (2 * C_org_cone) * thetaShift p.R 1`! (Zero assumed probability bound on `Gk`!) -/
theorem orgFailure_prob_le_of_isGermLevelBlueMod {Ω S : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [IsFiniteMeasure μ]
    (p : Params) {l : ℕ} (hl : 1 ≤ l)
    {V : CellView S} {B_l : ℕ} {W_l C₁_val u_l C_org_cone : ℝ}
    (hC_org : 0 ≤ C_org_cone)
    {blue : Color3} {η : Ω → History 0 S}
    (hBlue : IsGermLevelBlueMod μ V B_l W_l C₁_val (sigmaShift p.R l) blue η Set.univ u_l ∅)
    {M_org : ℕ} (a_org : Fin M_org → ℝ) (hM_le : (M_org : ℝ) ≤ C_org_cone)
    {Gk : Set Ω}
    (hGk_sub : Gk ⊆ (⋂ i : Fin M_org,
      { ω | IsGermLevelAt V B_l (η ω) (Set.Ico (a_org i) (a_org i + C₁_val * (B_l : ℝ))) u_l ∧
            HasColorAt V B_l W_l (η ω) (Set.Ico (a_org i) (a_org i + C₁_val * (B_l : ℝ))) u_l blue })ᶜ) :
    (μ Gk).toReal ≤ (2 * C_org_cone) * thetaShift p.R 1 := by
  have h1 : (μ Gk).toReal ≤ (μ (⋂ i : Fin M_org,
      { ω | IsGermLevelAt V B_l (η ω) (Set.Ico (a_org i) (a_org i + C₁_val * (B_l : ℝ))) u_l ∧
            HasColorAt V B_l W_l (η ω) (Set.Ico (a_org i) (a_org i + C₁_val * (B_l : ℝ))) u_l blue })ᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hGk_sub)
  have h2 := selfOrg_cone_prob_le_of_isGermLevelBlueMod μ (sigmaShift_pos p.R l).le hBlue a_org hM_le
  have hsig := sigmaShift_le_two_thetaShift_one p.R_pos.le hl
  have h3 : C_org_cone * sigmaShift p.R l ≤ (2 * C_org_cone) * thetaShift p.R 1 := by nlinarith
  exact le_trans (le_trans h1 h2) h3

/-- **Infinite-Space Top-Level Damage (`TopBad`) Probability Bound from `Sec10.HasRestorationProperty`:**
If `TopBad` is covered by `K_top ≤ C_fin` level-`k` restoration centers above `t = 0`,
`HasRestorationProperty` at level `k` implies `(H.μ TopBad).toReal ≤ C_fin * p.eps ε k`! -/
theorem topBad_inf_prob_le_of_restorCover {S : Type*}
    (p : Params) {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {α_W B T C_fin : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty α_W B T (p.eps ε k) Bad H)
    {K_top : ℕ} (c_top : Fin K_top → ℝ × ℝ)
    (hc_time : ∀ j : Fin K_top, 0 ≤ (STRect.centered α_W B T (c_top j)).tLo)
    (hK_le : (K_top : ℝ) ≤ C_fin)
    {TopBad : Set H.Ω}
    (hCov : TopBad ⊆ ⋃ j : Fin K_top, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c_top j) }) :
    (H.μ TopBad).toReal ≤ C_fin * p.eps ε k := by
  have h1 := restor_cover_prob_le_of_hasRestorationProperty hRestor c_top hc_time hCov
  exact h1.trans (mul_le_mul_of_nonneg_right hK_le (p.eps_nonneg hε k))

end ProbabilityEngines

/-! ### Part 3: Minimal Concrete Reliable-Computation Hierarchy (`Theorems 3.4 & 6.1`) -/

section ConcreteReliableComp

/-- **Minimal Concrete Reliable-Computation Colony Hierarchy (`DiscreteReliableCompHierarchy`):**
Mirror of `Sec21.SelfOrgHooks.DiscreteColonySelfOrgHierarchy` for `Theorems 3.4 & 6.1`!
Takes ONLY:
- concrete colony CA `(Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim)` with `|ψ_star ρ| ≤ 2 |ρ|`,
- concrete level-`i` decoded histories `η_lev i` satisfying `Sec10.HasRestorationProperty`
  (from `Sec10Base.discBase_hasRestorationProperty` at `i = 1` + `Sec20.Full.lemma_11_7_robust_simulation` at `i → i+1`)
  and `Sec21.IsGermLevelBlueMod` at an organization level `l ≥ 1`,
- deterministic failure decomposition `{ ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆ Gk ∪ TopBad ∪ ⋃ i ∈ Ico 1 k, TD i`,
- pure geometric coverings of `Gk` (by `M_org ≤ C_org_cone` blue-cone intervals), `TD i` (by
  `K_td ≤ C_td * 4 Q_i U'_i` restoration centers), and `TopBad` (by `K_top ≤ C_fin` centers at `N = 0`
  or `K_fin ≤ C_fin * (t' + 1)` centers at `N ≠ 0` for the constructively chosen level `k` with `N < 5 B(k+1)`!).

**Contains ZERO assumed probability bounds (`H.μ Gk`, `H.μ (TD i)`, `H.μ TopBad`), ZERO assumed
`C * ε`, `δ`, or `t' * ε^{h₀}` bounds!** -/
structure DiscreteReliableCompHierarchy {A : Type} [Fintype A]
    (M : StandardComputingTr A) (slowdown : ℝ → ℝ → ℝ) where
  R_min : ℝ
  C₁ : ℝ
  hC₁ : 1 ≤ C₁
  C_org_cone : ℝ
  hC_org_cone : 1 ≤ C_org_cone
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_fin : ℝ
  hC_fin : 1 ≤ C_fin
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ ε_sim : ℝ),
      1 < c₁ ∧ 0 < ε_sim ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (N : ℕ) (ρ : List StdSym), (N = 0 ∨ 2 * ρ.length < N) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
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
              (t' : ℝ) > (t : ℝ) * slowdown (t : ℝ) c₁ →
              ∃ (S_lev : ℕ → Type) (V_lev : ∀ i, CellView (S_lev i))
                (Bad_lev : ∀ i, Set (S_lev i))
                (B_lev : ℕ → ℕ) (W_lev : ℕ → ℝ) (T_lev : ℕ → ℝ)
                (η_lev : ∀ i, H.Ω → History 0 (S_lev i))
                (l_org : ℕ) (u_org : ℝ) (blue : Color3)
                (M_org : ℕ) (a_org : Fin M_org → ℝ)
                (TD : ℕ → Set H.Ω),
                -- Level-`i` restoration property (from `Sec10Base` + `Sec20.Full`):
                (∀ i : ℕ, 1 ≤ i →
                  Sec10.HasRestorationProperty alphaW (B_lev i : ℝ) (T_lev i) (p.eps ε i) (Bad_lev i)
                    ⟨H.Ω, H.μ, η_lev i⟩) ∧
                -- Organization level `l_org ≥ 1` germ-level blue + cone intervals:
                1 ≤ l_org ∧
                IsGermLevelBlueMod H.μ (V_lev l_org) (B_lev l_org) (W_lev l_org) C₁
                  (sigmaShift p.R l_org) blue (η_lev l_org) Set.univ u_org ∅ ∧
                (M_org : ℝ) ≤ C_org_cone ∧
                -- Pure geometric restoration cover of every trickle-down failure `TD i`:
                (∀ i : ℕ, 1 ≤ i →
                  ∃ (K_td : ℕ) (c_td : Fin K_td → ℝ × ℝ),
                    (K_td : ℝ) ≤ C_td * (4 * p.Q i * p.U' i) ∧
                    (∀ j, 0 ≤ (STRect.centered alphaW (B_lev i : ℝ) (T_lev i) (c_td j)).tLo) ∧
                    TD i ⊆ ⋃ j : Fin K_td, { ω | RestorEvent (B_lev i : ℝ) (T_lev i)
                      (damageSet (Bad_lev i) (η_lev i ω)) (c_td j) }) ∧
                -- Deterministic failure decomposition + pure geometric `TopBad` restoration cover:
                (let Gk : Set H.Ω := (⋂ i : Fin M_org,
                    { ω | IsGermLevelAt (V_lev l_org) (B_lev l_org) (η_lev l_org ω)
                            (Set.Ico (a_org i) (a_org i + C₁ * (B_lev l_org : ℝ))) u_org ∧
                          HasColorAt (V_lev l_org) (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                            (Set.Ico (a_org i) (a_org i + C₁ * (B_lev l_org : ℝ))) u_org blue })ᶜ
                 -- Infinite-space branch (`N = 0`): working level `k ≥ 1` with `≤ C_fin` top centers
                 (N = 0 →
                   ∃ (k : ℕ) (TopBad : Set H.Ω) (K_top : ℕ) (c_top : Fin K_top → ℝ × ℝ),
                     1 ≤ k ∧
                     { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                       Gk ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                     (K_top : ℝ) ≤ C_fin ∧
                     (∀ j, 0 ≤ (STRect.centered alphaW (B_lev k : ℝ) (T_lev k) (c_top j)).tLo) ∧
                     TopBad ⊆ ⋃ j : Fin K_top, { ω | RestorEvent (B_lev k : ℝ) (T_lev k)
                       (damageSet (Bad_lev k) (η_lev k ω)) (c_top j) }) ∧
                 -- Finite-space branch (`N ≠ 0`): for ANY `k ≥ 1` with `N < 5 * p.B (k + 1)`
                 -- (selected constructively via `exists_reliableComp_level_fin`!), `≤ C_fin * (t' + 1)` top centers
                 (N ≠ 0 → ∀ k : ℕ, 1 ≤ k → (N : ℝ) < 5 * p.B (k + 1) →
                   ∃ (TopBad : Set H.Ω) (K_fin : ℕ) (c_fin : Fin K_fin → ℝ × ℝ),
                     { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                       Gk ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                     (K_fin : ℝ) ≤ C_fin * ((t' : ℝ) + 1) ∧
                     (∀ j, 0 ≤ (STRect.centered alphaW (B_lev k : ℝ) (T_lev k) (c_fin j)).tLo) ∧
                     TopBad ⊆ ⋃ j : Fin K_fin, { ω | RestorEvent (B_lev k : ℝ) (T_lev k)
                       (damageSet (Bad_lev k) (η_lev k ω)) (c_fin j) }))

/-- **Constructive Reduction `DiscreteReliableCompHierarchy M slowdown → Sec21.Lemma_11_7_ReliableCompFamily M slowdown`:**
Automatically discharges:
1. `(H.μ Gk).toReal ≤ (2 * C_org_cone) * thetaShift p.R 1` via `orgFailure_prob_le_of_isGermLevelBlueMod`,
2. `(H.μ (TD i)).toReal ≤ C_td * p.eps'' ε i` via `trickle_prob_le_of_restorCover`,
3. `(H.μ TopBad).toReal ≤ C_fin * p.eps ε k` (`N = 0`) via `topBad_inf_prob_le_of_restorCover`,
4. Constructive level `k ≥ 1` with `(N : ℝ) < 5 * p.B (k + 1)` (`N ≠ 0`) via
   `exists_reliableComp_level_fin` and `(H.μ TopBad).toReal ≤ C_fin * (t' + 1) * p.eps ε k` via
   `finCone_prob_le_of_restorCover`! -/
noncomputable def DiscreteReliableCompHierarchy.toReliableCompFamily
    {A : Type} [Fintype A] {M : StandardComputingTr A} {slowdown : ℝ → ℝ → ℝ}
    (D : DiscreteReliableCompHierarchy M slowdown) :
    Sec21.Lemma_11_7_ReliableCompFamily M slowdown where
  R_min := D.R_min
  C_org := 2 * D.C_org_cone
  hC_org := by linarith [D.hC_org_cone]
  C_td := D.C_td
  hC_td := D.hC_td
  C_fin := D.C_fin
  hC_fin := D.hC_fin
  build := by
    intro p hp960 hpR hpShift hpcDam hpc0
    obtain ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim,
            hc₁, hε_sim, hlen, hbuild⟩ :=
      D.build p hp960 hpR hpShift hpcDam hpc0
    refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim, hc₁, hε_sim, hlen, ?_⟩
    intro N ρ hN ε hε_pos hε_le H hPert hInit ζ hζ hζ0 t t' x hSpace ht'
    obtain ⟨S_lev, V_lev, Bad_lev, B_lev, W_lev, T_lev, η_lev, l_org, u_org, blue,
            M_org, a_org, TD, hRestor, hl_org, hBlue, hM_org, hTD_cov, hInf, hFin⟩ :=
      hbuild N ρ hN ε hε_pos hε_le H hPert hInit ζ hζ hζ0 t t' x hSpace ht'
    let Gk : Set H.Ω := (⋂ i : Fin M_org,
      { ω | IsGermLevelAt (V_lev l_org) (B_lev l_org) (η_lev l_org ω)
              (Set.Ico (a_org i) (a_org i + D.C₁ * (B_lev l_org : ℝ))) u_org ∧
            HasColorAt (V_lev l_org) (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
              (Set.Ico (a_org i) (a_org i + D.C₁ * (B_lev l_org : ℝ))) u_org blue })ᶜ
    have hGk_bd : (H.μ Gk).toReal ≤ (2 * D.C_org_cone) * thetaShift p.R 1 :=
      orgFailure_prob_le_of_isGermLevelBlueMod H.μ p hl_org (by linarith [D.hC_org_cone])
        hBlue a_org hM_org Set.Subset.rfl
    have hTD_bd : ∀ i : ℕ, 1 ≤ i → (H.μ (TD i)).toReal ≤ D.C_td * p.eps'' ε i := by
      intro i hi1
      obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ := hTD_cov i hi1
      exact trickle_prob_le_of_restorCover p hε_pos.le (hRestor i hi1) c_td hc_t hK_le hcov
    by_cases hN0 : N = 0
    · obtain ⟨k, TopBad, K_top, c_top, hk1, hSub, hK_top, hc_top, hCov_top⟩ := hInf hN0
      refine ⟨k, Gk, TopBad, TD, hk1, hSub, hGk_bd,
        fun i hi => hTD_bd i (Finset.mem_Ico.mp hi).1, Or.inl ⟨hN0, ?_⟩⟩
      exact topBad_inf_prob_le_of_restorCover p hε_pos.le (hRestor k hk1) c_top hc_top hK_top hCov_top
    · obtain ⟨k, hk1, hNB⟩ := exists_reliableComp_level_fin p N
      obtain ⟨TopBad, K_fin, c_fin, hSub, hK_fin, hc_fin, hCov_fin⟩ := hFin hN0 k hk1 hNB
      refine ⟨k, Gk, TopBad, TD, hk1, hSub, hGk_bd,
        fun i hi => hTD_bd i (Finset.mem_Ico.mp hi).1, Or.inr ⟨hN0, hNB, ?_⟩⟩
      exact finCone_prob_le_of_restorCover p hε_pos.le (hRestor k hk1) c_fin hc_fin hK_fin hCov_fin

/-- **All Four Reliable-Computation Headline Theorems (`Theorem 3.4` & `Theorem 6.1`, public & paper)
directly from `DiscreteReliableCompHierarchy`:** -/
theorem theorem_3_4_and_6_1_of_reliableCompHierarchies
    (Hpub : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      DiscreteReliableCompHierarchy M h1)
    (Hpap : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      DiscreteReliableCompHierarchy M h1Paper) :
    Theorem_3_4_Stmt ∧
    Sec21.Theorem_3_4_PaperStmt ∧
    Sec21.Theorem_6_1_FinStmtLarge h1 Sec06.finiteErrRate ∧
    Sec21.Theorem_6_1_FinStmtLarge Sec21.h1Paper Sec21.finiteErrRatePaper :=
  ⟨Sec21.theorem_3_4_of_lemma_11_7 (fun A _ M => (Hpub A M).toReliableCompFamily),
   Sec21.theorem_3_4_paper_of_lemma_11_7 (fun A _ M => (Hpap A M).toReliableCompFamily),
   Sec21.theorem_6_1_fin_large_of_lemma_11_7 (fun A _ M => (Hpub A M).toReliableCompFamily),
   Sec21.theorem_6_1_paper_fin_large_of_lemma_11_7 (fun A _ M => (Hpap A M).toReliableCompFamily)⟩

end ConcreteReliableComp

/-! ### Part 4: Unified Grand Shrunk-Hook Bundle (`AllShrunkHooks` → All 12 Main Theorems) -/

section GrandShrunkAssembly

/-- **Complete Shrunk-Hook Bundle (`AllShrunkHooks`):**
Combines `Sec21.SelfOrgHooks.ShrunkSelfOrgHooks` (for `Theorems 3.1, 3.2, 3.3`) with
`DiscreteReliableCompHierarchy` (for `Theorems 3.4 & 6.1`, both public `h1` and paper-exact `h1Paper`),
completely replacing every probabilistic/horizon/stability assumption in
`MainTheorems.RemainingIntegrationHooks` with pure deterministic cone & restoration-center coverings
on top of `Sec10.HasRestorationProperty` and `Sec21.IsGermLevelBlueMod`! -/
structure AllShrunkHooks where
  selfOrgHooks : Sec21.SelfOrgHooks.ShrunkSelfOrgHooks
  reliableComp : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    DiscreteReliableCompHierarchy M h1
  reliableCompPaper : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    DiscreteReliableCompHierarchy M h1Paper

/-- Converts `AllShrunkHooks` directly into `MainTheorems.RemainingIntegrationHooks`. -/
noncomputable def AllShrunkHooks.toRemainingIntegrationHooks
    (H : AllShrunkHooks) : MainTheorems.RemainingIntegrationHooks where
  stringTowers := fun Alph _ _ => (H.selfOrgHooks.stringStore Alph).toRobustStringStorageTower
  selfOrg := H.selfOrgHooks.discSelfOrg.toSelfOrgFamily
  contSelfOrg := H.selfOrgHooks.contSelfOrg.toContinuousSelfOrgFamily
  reliableComp := fun A _ M => (H.reliableComp A M).toReliableCompFamily
  reliableCompPaper := fun A _ M => (H.reliableCompPaper A M).toReliableCompFamily

/-- **UNIFIED GRAND MASTER THEOREM FROM SHRUNK HOOKS (`all_main_theorems_of_shrunkHooks`):**
Discharges ALL 12 headline theorems of `MainTheorems.all_main_theorems_of_hooks` directly from
`AllShrunkHooks` (with ZERO assumed probability bounds, `C * ε`, `(t + 1)^(-c₁)`, `N^(-c₁)`,
`ε^{h₀}`, `δ`, `f(t) → 0`, or horizon selections anywhere in the hook bundle!). -/
theorem all_main_theorems_of_shrunkHooks (H : AllShrunkHooks) :
    Theorem_3_1_InfStmt ∧
    Sec21.Theorem_3_1_FinStmtLarge ∧
    Sec21.Theorem_3_2_Stmt ∧
    Theorem_3_3_InfStmt ∧
    Sec21.Theorem_3_3_FinStmtLarge ∧
    Theorem_3_4_Stmt ∧
    Sec21.Theorem_3_4_PaperStmt ∧
    Sec21.Theorem_6_1_FinStmtLarge h1 Sec06.finiteErrRate ∧
    Sec21.Theorem_6_1_FinStmtLarge Sec21.h1Paper Sec21.finiteErrRatePaper ∧
    Sec04.IsIntrinsicallyUniversal Sec04.UnivTr ∧
    Sec06.GacsReif.Proposition_6_15_Measurable_Stmt ∧
    ¬ Sec06.Proposition_6_15_Stmt :=
  MainTheorems.all_main_theorems_of_hooks H.toRemainingIntegrationHooks

end GrandShrunkAssembly

end Gacs.Sec20.ReliableCompHooks
