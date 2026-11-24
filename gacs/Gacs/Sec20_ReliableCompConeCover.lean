/-
# Section 20–21 Deterministic Cone Coverings for Reliable Computation, String Storage, & Grand Geometric Assembly

Extends the deterministic space-time grid tiling, overlapping interval gluing, and inductive
`IsGermLevelBlueMod` tower of `Gacs.Sec21_DeterministicConeCover` to the remaining three
headline theorems (**Theorems 3.3, 3.4, and 6.1**), and unifies all 12 headline theorems of
`MainTheorems.all_main_theorems_of_hooks` under a single pure-geometric hook bundle
`GeometricAllHooks`.

## Contents
1. **Part 1 — Deterministic Grid & Cone Coverings for Reliable Computation (`Theorems 3.4 & 6.1`):**
   - `exists_reliableComp_level_fin_ge_two`: constructive finite-ring working level `k ≥ 2` with
     `(N : ℝ) < 5 * p.B (k + 1)` (ensuring `p.Q k ≤ p.T_hi tHi₁ k`).
   - `org_zone_overlap_cover`: tiles any organization-zone interval `[xLo, xHi)` of width
     `≤ cX_org * B_l` with `M_org ≤ cX_org + 2` overlapping `C₁ * B_l`-intervals (`2 ≤ C₁`),
     gluing `IsGermLevelAt ∧ HasColorAt` from the finite family onto all of `Set.Ico xLo xHi`.
   - `topBad_inf_rect_restor_cover`: tiles any `O(B_k) × O(T_k)` infinite-space `TopBad` box
     with `K_top ≤ (cX_inf + 1) * (cT_inf + 1)` restoration centers above `t = 0`.
   - `fin_reliableComp_cylinder_restor_cover_ge_two`: 2-case (`t' ≤ T_k` vs. `T_k < t'`)
     light-cone + ring-period tiling proving `K_fin ≤ max (c₀ + c_v + 1) (10 * cX_fin + 2) * (t' + 1)`
     for EVERY `t' ≥ 0`, EVERY `N ≥ 1`, and EVERY `k ≥ 2` with `(N : ℝ) < 5 * p.B (k + 1)`
     (completely independent of `p.R`, `k`, and `N`!).
2. **Part 2 — Pure Geometric Reliable-Computation Hierarchy (`GeometricReliableCompHierarchy`):**
   - Eliminates ALL manual `IsGermLevelBlueMod`, `M_org`/`a_org`, `K_td`/`c_td`, `K_top`/`c_top`,
     and `K_fin`/`c_fin` constructions from `Sec20.ReliableCompHooks.DiscreteReliableCompHierarchy`.
   - `GeometricReliableCompHierarchy.toReliableCompFamily` → `Sec21.Lemma_11_7_ReliableCompFamily`.
   - `theorem_3_4_and_6_1_of_geometricReliableComp`: derives all four reliable-computation
     headline theorems (`Theorem_3_4_Stmt`, `Theorem_3_4_PaperStmt`,
     `Theorem_6_1_FinStmtLarge h1 finiteErrRate`, `Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper`).
3. **Part 3 — Deterministic `InitiallyStable` Restoration Cover for String Storage (`Theorem 3.3`):**
   - `singleCenter_restor_cover_of_damage_box`, `singleCenter_initiallyStable_of_damage_box`,
     and `grid_initiallyStable_of_damage_rect` (directly from `rectGridCenter`, `rectGrid_covers_damage`,
     `rectGrid_event_cover`, and `Sec21.SelfOrgHooks.base_initiallyStable_of_restorCover`).
   - `GeometricStringStorageHierarchy.toDiscreteStringStorageHierarchy` &
     `.toRobustStringStorageTower` → `Theorem_3_3_InfStmt ∧ Sec21.Theorem_3_3_FinStmtLarge`.
4. **Part 4 — Unified Grand Geometric Bundle (`GeometricAllHooks` → All 12 Main Theorems):**
   - `GeometricAllHooks` combines `DiscreteGeometricColonyHierarchy`, `ContinuousGeometricColonyHierarchy`,
     `GeometricStringStorageHierarchy`, and `GeometricReliableCompHierarchy` (`h1` & `h1Paper`).
   - `GeometricAllHooks.toRemainingIntegrationHooks` and **`all_main_theorems_of_geometricHooks`**:
     discharges ALL 12 headline theorems of `MainTheorems.all_main_theorems_of_hooks` with ZERO
     manual probability bounds, `IsGermLevelBlueMod` inductions, restoration-center grids,
     cone-interval tilings, or `InitiallyStable` boilerplate!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec10_RobustMedia
import Gacs.Sec10_BaseLevel
import Gacs.Sec11_Parameters
import Gacs.Sec20_FullLemma11_7
import Gacs.Sec20_ReliableCompHooks
import Gacs.Sec21_ColorControl
import Gacs.Sec21_SelfOrganization
import Gacs.Sec21_ColonyBridge
import Gacs.Sec21_SelfOrgHooks
import Gacs.Sec21_DeterministicConeCover
import Gacs.MainTheorems
import Mathlib.Tactic

namespace Gacs.Sec20.ReliableCompConeCover

open scoped ENNReal BigOperators
open MeasureTheory Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec07
  Gacs.Sec10 Gacs.Sec10Base Gacs.Sec11 Gacs.Sec13 Gacs.Sec20 Gacs.Sec20.Full
  Gacs.Sec20.ReliableCompHooks Gacs.Sec21 Gacs.Sec21.SelfOrgHooks Gacs.Sec21.ConeCover
  Gacs.ColonyProgram Gacs.MainTheorems

/-! ### Part 1: Deterministic Grid & Cone Coverings for Reliable Computation (`Theorems 3.4 & 6.1`) -/

section ReliableCompGrids

/-- **Constructive Finite-Ring Working Level `k ≥ 2`:**
For any `p : Params` and any ring size `N : ℕ`, constructively selects `k ≥ 2` satisfying
`(N : ℝ) < 5 * p.B (k + 1)` (guaranteeing `p.Q k ≤ p.T_hi tHi₁ k` via `Q_le_T_hi_of_two_le`!). -/
theorem exists_reliableComp_level_fin_ge_two (p : Params) (N : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ (N : ℝ) < 5 * p.B (k + 1) := by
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
  refine ⟨K + 2, by omega, ?_⟩
  have hnat : ∀ m : ℕ, m ≤ 3 ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ r ihr =>
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
      calc r + 1 ≤ 3 ^ r + 1 := Nat.add_le_add_right ihr 1
        _ ≤ 3 ^ r + 2 * 3 ^ r := by omega
        _ = 3 ^ (r + 1) := by rw [pow_succ]; ring
  have hK3 : ((K + 2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (K + 2) := by exact_mod_cast hnat (K + 2)
  have hB3 := hB_pow (K + 2)
  push_cast at hK3
  linarith

/-- **Deterministic Organization-Zone Overlapping Interval Cover (`M_org ≤ cX_org + 2`):**
Tiles any organization-zone interval `[xLo, xHi)` of width `≤ cX_org * B_l` with overlapping
`C₁ * B_l`-intervals (`2 ≤ C₁`, step `C₁ * B_l / 2`), proving BOTH `(M_org : ℝ) ≤ cX_org + 2`
AND that `∀ i, IsGermLevelAt ∧ HasColorAt` on the tiles glues to `IsGermLevelAt ∧ HasColorAt`
on the ENTIRE organization zone `Set.Ico xLo xHi`! -/
theorem org_zone_overlap_cover {S : Type*} {V : CellView S}
    {B_l : ℕ} (hB : 0 < B_l) {W_l C₁_val cX_org xLo xHi u_l : ℝ}
    (hC₁ : 2 ≤ C₁_val) (hcX : 0 ≤ cX_org)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX_org * (B_l : ℝ))
    {blue : Color3} :
    ∃ (M_org : ℕ) (a_org : Fin M_org → ℝ),
      (M_org : ℝ) ≤ cX_org + 2 ∧
      ∀ (η : History 0 S),
        (∀ i : Fin M_org,
          IsGermLevelAt V B_l η (Set.Ico (a_org i) (a_org i + C₁_val * (B_l : ℝ))) u_l ∧
          HasColorAt V B_l W_l η (Set.Ico (a_org i) (a_org i + C₁_val * (B_l : ℝ))) u_l blue) →
        IsGermLevelAt V B_l η (Set.Ico xLo xHi) u_l ∧
        HasColorAt V B_l W_l η (Set.Ico xLo xHi) u_l blue := by
  have hB_pos : (0 : ℝ) < (B_l : ℝ) := Nat.cast_pos.mpr hB
  let step : ℝ := C₁_val * (B_l : ℝ) / 2
  have hstep_pos : 0 < step := by dsimp [step]; nlinarith
  have hstep_ge_B : (B_l : ℝ) ≤ step := by dsimp [step]; nlinarith
  let M_org : ℕ := Nat.ceil ((xHi - xLo) / step) + 1
  refine ⟨M_org, overlapGridStart xLo step M_org, ?_, fun η hAll =>
    overlapGrid_glues_germLevel_and_hasColorAt hB hC₁ hAll⟩
  have hcard := overlapGrid_card_le hstep_pos hx_le
  have hdiv : (xHi - xLo) / step ≤ cX_org := by
    rw [div_le_iff₀ hstep_pos]
    calc xHi - xLo ≤ cX_org * (B_l : ℝ) := hx_w
      _ ≤ cX_org * step := mul_le_mul_of_nonneg_left hstep_ge_B hcX
  linarith

/-- **Deterministic Infinite-Space `TopBad` Box Restoration Cover (`K_top ≤ (cX_inf + 1) * (cT_inf + 1)`):**
Constructs explicit `K_top` and `c_top : Fin K_top → ℝ × ℝ` covering any bounded top-level damage
box `[xLo, xHi) × (tLo, tHi]` of dimensions `≤ (cX_inf * B_k) × (cT_inf * T_k)` with
`(alphaW - 1) * T_k / 2 ≤ tLo`, proving `(K_top : ℝ) ≤ (cX_inf + 1) * (cT_inf + 1)`! -/
theorem topBad_inf_rect_restor_cover {Ω S : Type*}
    {B_k T_k cX_inf cT_inf xLo xHi tLo tHi : ℝ}
    (hB : 0 < B_k) (hT : 0 < T_k) (hcX : 0 ≤ cX_inf) (_hcT : 0 ≤ cT_inf)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX_inf * B_k)
    (ht_le : tLo ≤ tHi) (htLo : (alphaW - 1) * T_k / 2 ≤ tLo)
    (ht_h : tHi - tLo ≤ cT_inf * T_k)
    {Bad : Set S} {η : Ω → History 0 S} {TopBad : Set Ω}
    (hTrig : ∀ ω ∈ TopBad, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    ∃ (K_top : ℕ) (c_top : Fin K_top → ℝ × ℝ),
      (K_top : ℝ) ≤ (cX_inf + 1) * (cT_inf + 1) ∧
      (∀ j : Fin K_top, 0 ≤ (STRect.centered alphaW B_k T_k (c_top j)).tLo) ∧
      TopBad ⊆ ⋃ j : Fin K_top, { ω | RestorEvent B_k T_k (damageSet Bad (η ω)) (c_top j) } := by
  let nx := Nat.ceil ((xHi - xLo) / B_k)
  let nt := Nat.ceil ((tHi - tLo) / T_k)
  refine ⟨nx * nt, rectGridCenter xLo tLo B_k T_k nx nt, ?_,
    rectGridCenter_tLo_nonneg hT htLo, rectGrid_event_cover hB hT hTrig⟩
  have hcard := rectGrid_card_le hB hT hx_le ht_le
  have hx_div : (xHi - xLo) / B_k + 1 ≤ cX_inf + 1 := by
    have h1 : (xHi - xLo) / B_k ≤ cX_inf := (div_le_iff₀ hB).mpr hx_w
    linarith
  have ht_div : (tHi - tLo) / T_k + 1 ≤ cT_inf + 1 := by
    have h1 : (tHi - tLo) / T_k ≤ cT_inf := (div_le_iff₀ hT).mpr ht_h
    linarith
  exact hcard.trans (mul_le_mul hx_div ht_div (by positivity) (by positivity))

/-- **Deterministic Finite-Ring Reliable-Computation `TopBad` Cover (`2 ≤ k`, ALL `t' ≥ 0`!):**
Handles BOTH short horizons (`t' ≤ T_k`, via finite propagation speed `xHi - xLo ≤ c₀ B_k + c_v t' (B_k / T_k)`)
AND long horizons (`T_k < t'`, via ring periodicity `xHi - xLo ≤ cX_fin * N` + `p.Q k ≤ T_k < t'`
from `Q_le_T_hi_of_two_le`!), proving
`(K_fin : ℝ) ≤ max (c₀ + c_v + 1) (10 * cX_fin + 2) * (t' + 1)`
completely independently of `p.R`, `k`, `N`, and `t'`! -/
theorem fin_reliableComp_cylinder_restor_cover_ge_two {Ω S : Type*} (p : Params) {k N : ℕ}
    (hk2 : 2 ≤ k) {tHi₁ t' B_k cX_fin c₀ c_v xLo xHi tLo tHi : ℝ}
    (htHi : 1 ≤ tHi₁) (ht' : 0 ≤ t')
    (hNB : (N : ℝ) < 5 * p.B (k + 1)) (hB_ge : p.B k ≤ B_k)
    (hcX : 0 ≤ cX_fin) (hc₀ : 0 ≤ c₀) (hc_v : 0 ≤ c_v)
    (hx_le : xLo ≤ xHi)
    (hx_ring : xHi - xLo ≤ cX_fin * (N : ℝ))
    (hx_cone : xHi - xLo ≤ c₀ * B_k + c_v * t' * (B_k / p.T_hi tHi₁ k))
    (ht_le : tLo ≤ tHi) (htLo : (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo)
    (ht_h : tHi - tLo ≤ t')
    {Bad : Set S} {η : Ω → History 0 S} {TopBad : Set Ω}
    (hTrig : ∀ ω ∈ TopBad, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    ∃ (K_fin : ℕ) (c_fin : Fin K_fin → ℝ × ℝ),
      (K_fin : ℝ) ≤ max (c₀ + c_v + 1) (10 * cX_fin + 2) * (t' + 1) ∧
      (∀ j : Fin K_fin, 0 ≤ (STRect.centered alphaW B_k (p.T_hi tHi₁ k) (c_fin j)).tLo) ∧
      TopBad ⊆ ⋃ j : Fin K_fin,
        { ω | RestorEvent B_k (p.T_hi tHi₁ k) (damageSet Bad (η ω)) (c_fin j) } := by
  have hB_pos : 0 < B_k := lt_of_lt_of_le (p.B_pos k) hB_ge
  have hT_pos : 0 < p.T_hi tHi₁ k := p.T_hi_pos (by linarith) k
  let nx := Nat.ceil ((xHi - xLo) / B_k)
  let nt := Nat.ceil ((tHi - tLo) / p.T_hi tHi₁ k)
  refine ⟨nx * nt, rectGridCenter xLo tLo B_k (p.T_hi tHi₁ k) nx nt, ?_,
    rectGridCenter_tLo_nonneg hT_pos htLo, rectGrid_event_cover hB_pos hT_pos hTrig⟩
  by_cases hshort : t' ≤ p.T_hi tHi₁ k
  · -- Case 1 (`t' ≤ T_k`): at most 1 time tile (`nt ≤ 1`), spatial width `≤ (c₀ + c_v) * B_k`!
    have hnt_le1 : nt ≤ 1 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_one, div_le_one hT_pos]
      linarith
    have hnt_le1R : (nt : ℝ) ≤ 1 := by exact_mod_cast hnt_le1
    have hnx_le : (nx : ℝ) ≤ c₀ + c_v + 1 := by
      have h1 : (nx : ℝ) ≤ (xHi - xLo) / B_k + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by linarith) hB_pos.le)).le
      have hratio : t' / p.T_hi tHi₁ k ≤ 1 := (div_le_one hT_pos).mpr hshort
      have h2 : xHi - xLo ≤ (c₀ + c_v) * B_k := by
        have hcv : c_v * t' * (B_k / p.T_hi tHi₁ k) = c_v * (t' / p.T_hi tHi₁ k) * B_k := by ring
        have hcv_le : c_v * (t' / p.T_hi tHi₁ k) * B_k ≤ c_v * 1 * B_k := by
          have := mul_le_mul_of_nonneg_left hratio hc_v
          exact mul_le_mul_of_nonneg_right this hB_pos.le
        linarith
      have h3 : (xHi - xLo) / B_k ≤ c₀ + c_v := (div_le_iff₀ hB_pos).mpr h2
      linarith
    have hprod : ((nx * nt : ℕ) : ℝ) ≤ (c₀ + c_v + 1) * 1 := by
      push_cast
      exact mul_le_mul hnx_le hnt_le1R (Nat.cast_nonneg _) (by positivity)
    have hmax : c₀ + c_v + 1 ≤ max (c₀ + c_v + 1) (10 * cX_fin + 2) := le_max_left _ _
    have h1 : (c₀ + c_v + 1) * 1 ≤ max (c₀ + c_v + 1) (10 * cX_fin + 2) * (t' + 1) := by
      have : 0 ≤ max (c₀ + c_v + 1) (10 * cX_fin + 2) := le_trans (by linarith) hmax
      nlinarith
    exact hprod.trans h1
  · -- Case 2 (`T_k < t'`): since `2 ≤ k`, `p.Q k ≤ T_k < t'`!
    push Not at hshort
    have hcard := rectGrid_card_le hB_pos hT_pos hx_le ht_le
    have hQ1 : 1 ≤ p.Q k := params_Q_ge_one p k
    have hQ_le_T : p.Q k ≤ p.T_hi tHi₁ k := Q_le_T_hi_of_two_le p htHi hk2
    have hQ_le_t' : p.Q k ≤ t' := le_trans hQ_le_T hshort.le
    have hB_succ : p.B (k + 1) = p.B k * p.Q k := p.B_succ (by omega)
    have hx_div : (xHi - xLo) / B_k + 1 ≤ (5 * cX_fin + 1) * p.Q k := by
      have h1 : xHi - xLo ≤ (5 * cX_fin * p.Q k) * B_k := by
        have hN5 : (N : ℝ) ≤ 5 * p.B k * p.Q k := by linarith
        have h2 : cX_fin * (N : ℝ) ≤ cX_fin * (5 * p.B k * p.Q k) :=
          mul_le_mul_of_nonneg_left hN5 hcX
        have h3 : 5 * cX_fin * p.Q k * p.B k ≤ 5 * cX_fin * p.Q k * B_k :=
          mul_le_mul_of_nonneg_left hB_ge (by positivity)
        linarith
      have h2 : (xHi - xLo) / B_k ≤ 5 * cX_fin * p.Q k := (div_le_iff₀ hB_pos).mpr h1
      linarith
    have ht_div : (tHi - tLo) / p.T_hi tHi₁ k + 1 ≤ t' / p.T_hi tHi₁ k + 1 := by
      have h1 : (tHi - tLo) / p.T_hi tHi₁ k ≤ t' / p.T_hi tHi₁ k :=
        div_le_div_of_nonneg_right ht_h hT_pos.le
      linarith
    have hprod : ((xHi - xLo) / B_k + 1) * ((tHi - tLo) / p.T_hi tHi₁ k + 1) ≤
        (5 * cX_fin + 1) * p.Q k * (t' / p.T_hi tHi₁ k + 1) :=
      mul_le_mul hx_div ht_div (by positivity) (by positivity)
    have hQt : p.Q k * (t' / p.T_hi tHi₁ k) ≤ t' := by
      calc p.Q k * (t' / p.T_hi tHi₁ k)
          = (p.Q k / p.T_hi tHi₁ k) * t' := by ring
        _ ≤ 1 * t' := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hQ_le_T hT_pos.le) ht'
        _ = t' := one_mul t'
    have hle10 : ((nx * nt : ℕ) : ℝ) ≤ (10 * cX_fin + 2) * (t' + 1) := by
      calc ((nx * nt : ℕ) : ℝ)
          ≤ ((xHi - xLo) / B_k + 1) * ((tHi - tLo) / p.T_hi tHi₁ k + 1) := hcard
        _ ≤ (5 * cX_fin + 1) * p.Q k * (t' / p.T_hi tHi₁ k + 1) := hprod
        _ = (5 * cX_fin + 1) * (p.Q k * (t' / p.T_hi tHi₁ k) + p.Q k) := by ring
        _ ≤ (5 * cX_fin + 1) * (t' + t') := by nlinarith
        _ ≤ (10 * cX_fin + 2) * (t' + 1) := by nlinarith
    exact hle10.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

end ReliableCompGrids

/-! ### Part 2: Pure Geometric Reliable-Computation Hierarchy (`Theorems 3.4 & 6.1`) -/

section GeometricReliableComp

/-- **Pure Geometric Reliable-Computation Colony Hierarchy (`Theorems 3.4 & 6.1`):**
Eliminates ALL manual `IsGermLevelBlueMod`, `M_org`/`a_org`, `K_td`/`c_td`, `K_top`/`c_top`,
and `K_fin`/`c_fin` constructions from `Sec20.ReliableCompHooks.DiscreteReliableCompHierarchy`!
Takes ONLY:
- concrete colony CA `(Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim)` with `|ψ_star ρ| ≤ 2 |ρ|`,
- concrete `ColonyCellState` level-`i` histories coupled via `π : FH.H.Ω → H.Ω` to a strong-trajectory `FH`,
- level-`i` `Sec10.HasRestorationProperty`,
- level-1 deterministic initial germ-level blueness + level-`i → i+1` 3-cause strong-trajectory
  coverings (automatically lifted to `∀ l ≥ 1, IsGermLevelBlueMod` via `inductive_isGermLevelBlueMod_tower`!),
- deterministic organization-zone interval `[xLo_org, xHi_org)` (width `≤ cX_org * B_{l_org}`),
- deterministic trickle-down cylinders `[xLo_td i, xHi_td i) × (tLo_td i, tHi_td i]`
  (dimensions `≤ (cX_td * Q_i * B_i) × (cT_td * U'_i * T_i)`),
- deterministic infinite-space `TopBad` box (dimensions `≤ (cX_inf * B_k) × (cT_inf * T_k)`), and
- deterministic finite-ring `TopBad` cylinder (`2 ≤ k`, `N < 5 * p.B (k + 1)`, width bounded by
  both ring period `cX_fin * N` and light cone `c₀_fin * B_k + c_v_fin * t' * (B_k / T_k)`). -/
structure GeometricReliableCompHierarchy {A : Type} [Fintype A]
    (M : StandardComputingTr A) (slowdown : ℝ → ℝ → ℝ) where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 2 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  cX_org : ℝ
  hcX_org : 0 ≤ cX_org
  cX_td : ℝ
  hcX_td : 0 ≤ cX_td
  cT_td : ℝ
  hcT_td : 0 ≤ cT_td
  cX_inf : ℝ
  hcX_inf : 0 ≤ cX_inf
  cT_inf : ℝ
  hcT_inf : 0 ≤ cT_inf
  cX_fin : ℝ
  hcX_fin : 0 ≤ cX_fin
  c₀_fin : ℝ
  hc₀_fin : 0 ≤ c₀_fin
  c_v_fin : ℝ
  hc_v_fin : 0 ≤ c_v_fin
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
              ∃ (S_base : Type) (M_base : ConstraintMedium S_base) (FH : Sec07.FilteredHistory S_base)
                (π : FH.H.Ω → H.Ω)
                (P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev : ℕ → Type)
                (Bad_lev : ∀ i, Set (ColonyCellState (P_lev i) (R_lev i) (Ut_lev i) (Wt_lev i)
                  Color3 (Mail_lev i) (Pkt_lev i)))
                (B_lev U_lev : ℕ → ℕ) (W_lev T_lo_lev : ℕ → ℝ) (lam : ℝ)
                (η_lev : ∀ i, H.Ω → History 0
                  (ColonyCellState (P_lev i) (R_lev i) (Ut_lev i) (Wt_lev i)
                    Color3 (Mail_lev i) (Pkt_lev i)))
                (l_org : ℕ) (blue : Color3)
                (xLo_org xHi_org : ℝ)
                (TD : ℕ → Set H.Ω)
                (xLo_td xHi_td tLo_td tHi_td : ℕ → ℝ),
                -- Measure-preserving coupling `π : FH.H.Ω → H.Ω`
                (∀ E : Set H.Ω, FH.H.μ (π ⁻¹' E) = H.μ E) ∧
                M_base.EventsMeasurable FH ∧
                M_base.IsStrongTrajectory FH ∧
                (∀ i : ℕ, 1 ≤ i → 0 < B_lev i) ∧
                (∀ i : ℕ, 1 ≤ i → p.B i ≤ (B_lev i : ℝ)) ∧
                (∀ i : ℕ, 1 ≤ i → 0 < T_lo_lev (i + 1)) ∧
                (∀ i : ℕ, 1 ≤ i → p.T_hi tHi₁ (i + 1) ≤ lam * T_lo_lev (i + 1)) ∧
                (∀ i : ℕ, 1 ≤ i → C₂ * lam < (U_lev (i + 1) : ℝ)) ∧
                (∀ i : ℕ, 1 ≤ i →
                  ∀ st : ColonyCellState (P_lev (i + 1)) (R_lev (i + 1)) (Ut_lev (i + 1)) (Wt_lev (i + 1))
                    Color3 (Mail_lev (i + 1)) (Pkt_lev (i + 1)),
                    st.kind.isNonGermLive → U_lev (i + 1) ≤ st.age) ∧
                -- Level-`i` restoration property
                (∀ i : ℕ, 1 ≤ i →
                  Sec10.HasRestorationProperty alphaW (B_lev i : ℝ) (p.T_hi tHi₁ i) (p.eps ε i) (Bad_lev i)
                    ⟨H.Ω, H.μ, η_lev i⟩) ∧
                -- Level-1 deterministic initial germ-level blueness at `t = 0`
                (∀ ω a,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev 1) (η_lev 1 ω)
                    (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 ∧
                  HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                    (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 blue) ∧
                -- Per-level strong-trajectory 3-cause covering (`i → i + 1`)
                (∀ i : ℕ, 1 ≤ i →
                  let t₁ := selfOrgTime C₂ (p.T_hi tHi₁) i
                  let T_hi_star := p.T_hi tHi₁ (i + 1)
                  let η_i := fun ω : FH.H.Ω => η_lev i (π ω)
                  let η_i1 := fun ω : FH.H.Ω => η_lev (i + 1) (π ω)
                  ∀ (n : ℕ) (a : Fin n → ℝ),
                    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → 3 * C₁ * (B_lev (i + 1) : ℝ) ≤ |a j₁ - a j₂|) →
                    ∃ (M_tile : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ E_birth : Fin n → Set FH.H.Ω)
                      (W_rect : Fin n → SpaceTimeRect)
                      (m : Fin 3 → Fin n → ℕ)
                      (kc : ∀ (a_idx : Fin 3) (j : Fin n), Fin (m a_idx j) → ℕ)
                      (α : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → M_base.CondType)
                      (V : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → SpaceTimeRect),
                      (Pairwise fun j₁ j₂ => Disjoint (W_rect j₁).toSet (W_rect j₂).toSet) ∧
                      (∀ j u, u ∈ (W_rect j).timeProj → 0 ≤ u) ∧
                      (∀ a_idx j c r, (V a_idx j c r).toSet ⊆ (W_rect j).toSet) ∧
                      (∀ a_idx j c, Pairwise fun r₁ r₂ => Disjoint (V a_idx j c r₁).toSet (V a_idx j c r₂).toSet) ∧
                      (∀ j ω, ω ∈ F₁ j → ∃ c, ∀ r, M_base.g (α 0 j c r) (V 0 j c r) (FH.H.η ω)) ∧
                      (∀ j, (∑ c : Fin (m 0 j), ∏ r : Fin (kc 0 j c), M_base.b (α 0 j c r)) ≤
                        4 * C₁ * C₂ * p.Q i * p.U' i * p.eps ε i) ∧
                      (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView (B_lev i) (W_lev i) C₁
                          blue η_i t₁ ∅ (M_tile j) (x₀ j) →
                        ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                      (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                        (3 * C₁ * p.Q i * sigmaShift p.R i) ^ 2) ∧
                      (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                      (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                        thetaShift p.R i) ∧
                      (∀ j ω, ω ∉ F₁ j →
                        (∃ a_bad : ℝ, ∀ r : Fin (M_tile j),
                          ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev i) (η_i ω)
                              (Set.Ico (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)))
                                       (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)) + C₁ * (B_lev i : ℝ))) t₁ ∧
                             HasColorAt ColonyCellState.toCellView (B_lev i) (W_lev i) (η_i ω)
                              (Set.Ico (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)))
                                       (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)) + C₁ * (B_lev i : ℝ))) t₁ blue) →
                          Set.Ico (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)))
                                  (x₀ j + ((r.1 + 1 : ℕ) : ℝ) * (C₁ * (B_lev i : ℝ))) ⊆
                            Set.Ico a_bad (a_bad + 4 * (C₁ * (B_lev i : ℝ)))) →
                        ω ∉ E_birth j →
                        HasColorAt ColonyCellState.toCellView (B_lev (i + 1)) (W_lev (i + 1)) (η_i1 ω)
                          (Set.Ico (a j) (a j + C₁ * (B_lev (i + 1) : ℝ))) (t₁ + C₂ * T_hi_star) blue) ∧
                      (∀ j ω, ω ∉ F₁ j →
                        ω ∉ badPairEvent ColonyCellState.toCellView (B_lev i) (W_lev i) C₁
                          blue η_i t₁ ∅ (M_tile j) (x₀ j) →
                        ω ∉ E_birth j → ∀ z : ℤ,
                        (η_i1 ω z (t₁ + C₂ * T_hi_star)).kind ≠ .vac →
                        (cellBody (B_lev (i + 1)) z ∩ Set.Ico (a j) (a j + C₁ * (B_lev (i + 1) : ℝ))).Nonempty →
                        ((η_i1 ω z (t₁ + C₂ * T_hi_star)).age : ℝ) * T_lo_lev (i + 1) ≤
                          C₂ * T_hi_star)) ∧
                -- Organization level `l_org ≥ 1` and organization zone `[xLo_org, xHi_org)`
                1 ≤ l_org ∧
                xLo_org ≤ xHi_org ∧
                xHi_org - xLo_org ≤ cX_org * (B_lev l_org : ℝ) ∧
                -- Deterministic trickle-down cylinder damage triggers
                (∀ i : ℕ, 1 ≤ i →
                  xLo_td i ≤ xHi_td i ∧ xHi_td i - xLo_td i ≤ cX_td * p.Q i * (B_lev i : ℝ) ∧
                  tLo_td i ≤ tHi_td i ∧ (alphaW - 1) * p.T_hi tHi₁ i / 2 ≤ tLo_td i ∧
                  tHi_td i - tLo_td i ≤ cT_td * p.U' i * p.T_hi tHi₁ i ∧
                  (∀ ω ∈ TD i, ∃ q ∈ damageSet (Bad_lev i) (η_lev i ω),
                    q.1 ∈ Set.Ico (xLo_td i) (xHi_td i) ∧ q.2 ∈ Set.Ioc (tLo_td i) (tHi_td i))) ∧
                -- Deterministic failure decomposition (with `Gk_zone := ¬(germ-level ∧ blue on [xLo_org, xHi_org))`):
                (let Gk_zone : Set H.Ω :=
                  { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                             (Set.Ico xLo_org xHi_org) (selfOrgTime C₂ (p.T_hi tHi₁) l_org) ∧
                           HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                             (Set.Ico xLo_org xHi_org) (selfOrgTime C₂ (p.T_hi tHi₁) l_org) blue) }
                 -- Infinite-space branch (`N = 0`): working level `k ≥ 1` + bounded `TopBad` damage box
                 (N = 0 →
                   ∃ (k : ℕ) (TopBad : Set H.Ω) (xLo_inf xHi_inf tLo_inf tHi_inf : ℝ),
                     1 ≤ k ∧
                     { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                       Gk_zone ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                     xLo_inf ≤ xHi_inf ∧ xHi_inf - xLo_inf ≤ cX_inf * (B_lev k : ℝ) ∧
                     tLo_inf ≤ tHi_inf ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_inf ∧
                     tHi_inf - tLo_inf ≤ cT_inf * p.T_hi tHi₁ k ∧
                     (∀ ω ∈ TopBad, ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                       q.1 ∈ Set.Ico xLo_inf xHi_inf ∧ q.2 ∈ Set.Ioc tLo_inf tHi_inf)) ∧
                 -- Finite-ring branch (`N ≠ 0`, `2 ≤ k`, `N < 5 * p.B (k + 1)`): ring + light-cone damage cylinder
                 (N ≠ 0 → ∀ k : ℕ, 2 ≤ k → (N : ℝ) < 5 * p.B (k + 1) →
                   ∃ (TopBad : Set H.Ω) (xLo_fin xHi_fin tLo_fin tHi_fin : ℝ),
                     { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                       Gk_zone ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                     xLo_fin ≤ xHi_fin ∧
                     xHi_fin - xLo_fin ≤ cX_fin * (N : ℝ) ∧
                     xHi_fin - xLo_fin ≤
                       c₀_fin * (B_lev k : ℝ) + c_v_fin * (t' : ℝ) * ((B_lev k : ℝ) / p.T_hi tHi₁ k) ∧
                     tLo_fin ≤ tHi_fin ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_fin ∧
                     tHi_fin - tLo_fin ≤ (t' : ℝ) ∧
                     (∀ ω ∈ TopBad, ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                       q.1 ∈ Set.Ico xLo_fin xHi_fin ∧ q.2 ∈ Set.Ioc tLo_fin tHi_fin)))

/-- **Constructive Reduction `GeometricReliableCompHierarchy M slowdown → Sec21.Lemma_11_7_ReliableCompFamily M slowdown`:**
Automatically discharges:
1. Inductive `∀ l ≥ 1, IsGermLevelBlueMod` via `inductive_isGermLevelBlueMod_tower`,
2. Organization failure `(H.μ Gk).toReal ≤ 2 * (cX_org + 2) * thetaShift p.R 1` via
   `org_zone_overlap_cover` + `orgFailure_prob_le_of_isGermLevelBlueMod`,
3. Trickle-down `(H.μ (TD i)).toReal ≤ C_td * p.eps'' ε i` via `trickle_cylinder_restor_cover` +
   `trickle_prob_le_of_restorCover`,
4. Infinite-space `(H.μ TopBad).toReal ≤ C_fin * p.eps ε k` via `topBad_inf_rect_restor_cover` +
   `topBad_inf_prob_le_of_restorCover`,
5. Constructive finite-ring working level `k ≥ 2` (`exists_reliableComp_level_fin_ge_two`) and
   `(H.μ TopBad).toReal ≤ C_fin * (t' + 1) * p.eps ε k` via `fin_reliableComp_cylinder_restor_cover_ge_two` +
   `finCone_prob_le_of_restorCover`! -/
noncomputable def GeometricReliableCompHierarchy.toReliableCompFamily
    {A : Type} [Fintype A] {M : StandardComputingTr A} {slowdown : ℝ → ℝ → ℝ}
    (G : GeometricReliableCompHierarchy M slowdown) :
    Sec21.Lemma_11_7_ReliableCompFamily M slowdown :=
  let hTowerAll := inductive_isGermLevelBlueMod_tower (C₁_val := G.C₁) (C₂_val := G.C₂)
    (by linarith [G.hC₁]) (by linarith [G.hC₂]) 2
  { R_min := max G.R_min (Classical.choose hTowerAll)
    C_org := 2 * (G.cX_org + 2)
    hC_org := by linarith [G.hcX_org]
    C_td := (G.cX_td + 1) * (G.cT_td + 1)
    hC_td := by nlinarith [G.hcX_td, G.hcT_td]
    C_fin := max ((G.cX_inf + 1) * (G.cT_inf + 1)) (max (G.c₀_fin + G.c_v_fin + 1) (10 * G.cX_fin + 2))
    hC_fin := le_trans (by nlinarith [G.hcX_inf, G.hcT_inf]) (le_max_left _ _)
    build := by
      intro p hp960 hpR hpShift hpcDam hpc0
      have hR_G : G.R_min ≤ p.R := le_trans (le_max_left _ _) hpR
      have hR_0 : Classical.choose hTowerAll ≤ p.R := le_trans (le_max_right _ _) hpR
      obtain ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim,
              hc₁, hε_sim, hlen, hbuild⟩ := G.build p hp960 hR_G hpShift hpcDam hpc0
      obtain ⟨ε_tower, hε_tower_pos, _, hTower⟩ := (Classical.choose_spec hTowerAll).2 p hR_0 hpShift
      refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁,
        min ε_sim ε_tower, hc₁, lt_min hε_sim hε_tower_pos, hlen, ?_⟩
      intro N ρ hN ε hε_pos hε_le H hPert hInit ζ hζ hζ0 t t' x hSpace ht'
      obtain ⟨S_base, M_base, FH, π, P_lev, R_lev, Ut_lev, Wt_lev, Mail_lev, Pkt_lev,
              Bad_lev, B_lev, U_lev, W_lev, T_lo_lev, lam, η_lev,
              l_org, blue, xLo_org, xHi_org, TD, xLo_td, xHi_td, tLo_td, tHi_td,
              hμ_eq, hMeas, hStrong, hB_pos, hB_ge, hTlo_pos, hRatio, hU_big, hColonyNeedsU,
              hRestor, hInitBlue, hStepCauses, hl_org, hx_org_le, hx_org_w, hTD_geom, hInf, hFin⟩ :=
        hbuild N ρ hN ε hε_pos (le_trans hε_le (min_le_left _ _)) H hPert hInit ζ hζ hζ0 t t' x hSpace ht'
      -- Step 1: Derive `IsGermLevelBlueMod` at `l_org` from `inductive_isGermLevelBlueMod_tower` + `π`:
      have hBlueFH := hTower hε_pos (le_trans hε_le (min_le_right _ _)) hMeas hStrong
        P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev B_lev U_lev W_lev T_lo_lev G.tHi₁ lam blue
        (fun i ω => η_lev i (π ω))
        hB_pos hTlo_pos hRatio hU_big hColonyNeedsU (fun ω a => hInitBlue (π ω) a) hStepCauses
      have hBlue_l : IsGermLevelBlueMod H.μ ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) G.C₁
          (sigmaShift p.R l_org) blue (η_lev l_org) Set.univ (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∅ := by
        intro m a ha_sub ha_sep
        have h1 := hBlueFH l_org hl_org m a ha_sub ha_sep
        have hEqSet : (π ⁻¹' ((∅ : Set H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue) })) =
          ((∅ : Set FH.H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue) }) := by
          ext ω; simp
        rw [← hμ_eq, hEqSet]
        exact h1
      -- Step 2: Tile `[xLo_org, xHi_org)` with `M_org ≤ cX_org + 2` overlapping intervals!
      obtain ⟨M_org, a_org, hM_org, hGlue_org⟩ :=
        org_zone_overlap_cover (V := ColonyCellState.toCellView) (hB_pos l_org hl_org)
          G.hC₁ G.hcX_org hx_org_le hx_org_w
          (W_l := W_lev l_org) (u_l := selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) (blue := blue)
      let Gk_zone : Set H.Ω :=
        { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                   (Set.Ico xLo_org xHi_org) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                 HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                   (Set.Ico xLo_org xHi_org) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue) }
      have hGk_sub : Gk_zone ⊆ (⋂ i : Fin M_org,
          { ω | IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                  (Set.Ico (a_org i) (a_org i + G.C₁ * (B_lev l_org : ℝ)))
                  (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                  (Set.Ico (a_org i) (a_org i + G.C₁ * (B_lev l_org : ℝ)))
                  (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue })ᶜ := by
        intro ω hbad hall
        exact hbad (hGlue_org (η_lev l_org ω) (fun i => Set.mem_iInter.mp hall i))
      have hGk_bd : (H.μ Gk_zone).toReal ≤ (2 * (G.cX_org + 2)) * thetaShift p.R 1 :=
        orgFailure_prob_le_of_isGermLevelBlueMod H.μ p hl_org (by linarith [G.hcX_org])
          hBlue_l a_org hM_org hGk_sub
      -- Step 3: Trickle-down cylinder grid covers `TD i`
      have hTD_bd : ∀ i : ℕ, 1 ≤ i → (H.μ (TD i)).toReal ≤ ((G.cX_td + 1) * (G.cT_td + 1)) * p.eps'' ε i := by
        intro i hi1
        obtain ⟨hx_le, hx_w, ht_le, htLo, ht_h, hTrig⟩ := hTD_geom i hi1
        obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ :=
          trickle_cylinder_restor_cover p hi1 (Nat.cast_pos.mpr (hB_pos i hi1))
            (p.T_hi_pos (by linarith [G.htHi₁]) i) G.hcX_td G.hcT_td
            hx_le hx_w ht_le htLo ht_h hTrig
        exact trickle_prob_le_of_restorCover p hε_pos.le (hRestor i hi1) c_td hc_t hK_le hcov
      -- Step 4: Branch on `N = 0` vs. `N ≠ 0` (using `exists_reliableComp_level_fin_ge_two`!)
      by_cases hN0 : N = 0
      · obtain ⟨k, TopBad, xLo_inf, xHi_inf, tLo_inf, tHi_inf, hk1, hSub,
                hx_le, hx_w, ht_le, htLo, ht_h, hTrig⟩ := hInf hN0
        obtain ⟨K_top, c_top, hK_top, hc_top, hcov_top⟩ :=
          topBad_inf_rect_restor_cover (Nat.cast_pos.mpr (hB_pos k hk1))
            (p.T_hi_pos (by linarith [G.htHi₁]) k) G.hcX_inf G.hcT_inf
            hx_le hx_w ht_le htLo ht_h hTrig
        have hK_le_Cfin : (K_top : ℝ) ≤
            max ((G.cX_inf + 1) * (G.cT_inf + 1)) (max (G.c₀_fin + G.c_v_fin + 1) (10 * G.cX_fin + 2)) :=
          hK_top.trans (le_max_left _ _)
        refine ⟨k, Gk_zone, TopBad, TD, hk1, hSub, hGk_bd,
          fun i hi => hTD_bd i (Finset.mem_Ico.mp hi).1, Or.inl ⟨hN0, ?_⟩⟩
        exact topBad_inf_prob_le_of_restorCover p hε_pos.le (hRestor k hk1)
          c_top hc_top hK_le_Cfin hcov_top
      · obtain ⟨k, hk2, hNB⟩ := exists_reliableComp_level_fin_ge_two p N
        have hk1 : 1 ≤ k := by omega
        obtain ⟨TopBad, xLo_fin, xHi_fin, tLo_fin, tHi_fin, hSub,
                hx_le, hx_ring, hx_cone, ht_le, htLo, ht_h, hTrig⟩ := hFin hN0 k hk2 hNB
        obtain ⟨K_fin, c_fin, hK_fin, hc_fin, hcov_fin⟩ :=
          fin_reliableComp_cylinder_restor_cover_ge_two p hk2 G.htHi₁ (Nat.cast_nonneg t')
            hNB (hB_ge k hk1) G.hcX_fin G.hc₀_fin G.hc_v_fin
            hx_le hx_ring hx_cone ht_le htLo ht_h hTrig
        have hK_le_Cfin : (K_fin : ℝ) ≤
            max ((G.cX_inf + 1) * (G.cT_inf + 1)) (max (G.c₀_fin + G.c_v_fin + 1) (10 * G.cX_fin + 2)) *
              ((t' : ℝ) + 1) :=
          hK_fin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        refine ⟨k, Gk_zone, TopBad, TD, hk1, hSub, hGk_bd,
          fun i hi => hTD_bd i (Finset.mem_Ico.mp hi).1, Or.inr ⟨hN0, hNB, ?_⟩⟩
        exact finCone_prob_le_of_restorCover p hε_pos.le (hRestor k hk1)
          c_fin hc_fin hK_le_Cfin hcov_fin }

/-- **All Four Reliable-Computation Headline Theorems (`Theorem 3.4` & `Theorem 6.1`, public & paper)
directly from `GeometricReliableCompHierarchy`!** -/
theorem theorem_3_4_and_6_1_of_geometricReliableComp
    (Hpub : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      GeometricReliableCompHierarchy M h1)
    (Hpap : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      GeometricReliableCompHierarchy M h1Paper) :
    Theorem_3_4_Stmt ∧
    Sec21.Theorem_3_4_PaperStmt ∧
    Sec21.Theorem_6_1_FinStmtLarge h1 Sec06.finiteErrRate ∧
    Sec21.Theorem_6_1_FinStmtLarge Sec21.h1Paper Sec21.finiteErrRatePaper :=
  ⟨Sec21.theorem_3_4_of_lemma_11_7 (fun A _ M => (Hpub A M).toReliableCompFamily),
   Sec21.theorem_3_4_paper_of_lemma_11_7 (fun A _ M => (Hpap A M).toReliableCompFamily),
   Sec21.theorem_6_1_fin_large_of_lemma_11_7 (fun A _ M => (Hpub A M).toReliableCompFamily),
   Sec21.theorem_6_1_paper_fin_large_of_lemma_11_7 (fun A _ M => (Hpap A M).toReliableCompFamily)⟩

end GeometricReliableComp

/-! ### Part 3: Deterministic `InitiallyStable` Restoration Cover for String Storage (`Theorem 3.3`) -/

section GeometricStringStorage

/-- **Single-Box `RestorEvent` Center Discharge:**
Given any single `B × T` damage box `[xLo, xLo + B) × (tLo, tLo + T]` with `(α_W - 1) * T / 2 ≤ tLo`,
explicitly constructs `c := (xLo + B / 2, tLo + T / 2)` (the `1 × 1` `rectGridCenter`) proving
`0 ≤ (STRect.centered α_W B T c).tLo` AND that any event implying a damage point in the box is
contained in `{ ω | RestorEvent B T (damageSet Bad (η ω)) c }`! -/
theorem singleCenter_restor_cover_of_damage_box {Ω S : Type*}
    {α_W B T xLo tLo : ℝ} (_hB : 0 < B) (hT : 0 < T) (htLo : (α_W - 1) * T / 2 ≤ tLo)
    {Bad : Set S} {η : Ω → History 0 S} {Ev : Set Ω}
    (hTrig : ∀ ω ∈ Ev, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo (xLo + B) ∧ q.2 ∈ Set.Ioc tLo (tLo + T)) :
    ∃ c : ℝ × ℝ,
      0 ≤ (STRect.centered α_W B T c).tLo ∧
      Ev ⊆ { ω | RestorEvent B T (damageSet Bad (η ω)) c } := by
  let c : ℝ × ℝ := rectGridCenter xLo tLo B T 1 1 ⟨0, by norm_num⟩
  refine ⟨c, rectGridCenter_tLo_nonneg hT htLo ⟨0, by norm_num⟩, ?_⟩
  intro ω hω
  obtain ⟨q, hqD, hqx, hqt⟩ := hTrig ω hω
  refine ⟨q, hqD, ?_⟩
  rw [STRect.mem_centered]
  simp only [c, rectGridCenter, one_mul]
  have h0 : (finProdFinEquiv.symm (⟨0, by norm_num⟩ : Fin (1 * 1))) = (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) :=
    Subsingleton.elim _ _
  rw [h0]
  simp only [Nat.cast_zero, zero_add]
  exact ⟨⟨by linarith [hqx.1], by linarith [hqx.2]⟩, ⟨by linarith [hqt.1], by linarith [hqt.2]⟩⟩

/-- **Single-Box `InitiallyStable` Discharge (`Sec04.AbstractMedium.InitiallyStable`):**
Directly discharges `M.toAbstractMedium.InitiallyStable ξ M.ε T_win` from a per-site `B × T_hi`
damage box trigger via `singleCenter_restor_cover_of_damage_box` + `base_initiallyStable_of_restorCover`! -/
theorem singleCenter_initiallyStable_of_damage_box {S Det : Type*}
    (M : Sec10.RobustMedium S Det) (ξ : ℤ → S) (T_win : ℝ)
    (hBox : ∀ (H : RandomHistory 0 S), M.IsTrajectory H → (∀ ω z, H.η ω z 0 = ξ z) →
      ∀ y : ℤ, ∃ (xLo tLo : ℝ),
        (M.α_W - 1) * M.T_hi / 2 ≤ tLo ∧
        ∀ ω, (∃ u : ℝ, 0 ≤ u ∧ u < T_win ∧ H.η ω y u ≠ H.η ω y 0) →
          ∃ q ∈ damageSet M.spec.bad (H.η ω),
            q.1 ∈ Set.Ico xLo (xLo + (M.B : ℝ)) ∧ q.2 ∈ Set.Ioc tLo (tLo + M.T_hi)) :
    M.toAbstractMedium.InitiallyStable ξ M.ε T_win := by
  apply base_initiallyStable_of_restorCover M ξ T_win
  intro H hTraj hInit y
  obtain ⟨xLo, tLo, htLo, hTrig⟩ := hBox H hTraj hInit y
  exact singleCenter_restor_cover_of_damage_box (Nat.cast_pos.mpr M.hB)
    (lt_of_lt_of_le M.hT_lo M.hT) htLo hTrig

/-- **General Multi-Tile `InitiallyStable` Discharge from `rectGrid_event_cover`:**
For any damage rectangle `[xLo, xHi) × (tLo, tHi]` with `(M.α_W - 1) * M.T_hi / 2 ≤ tLo` and
dimensions `≤ (cX * M.B) × (cT * M.T_hi)`, directly proves
`M.toAbstractMedium.InitiallyStable ξ (((cX + 1) * (cT + 1)) * M.ε) T_win`! -/
theorem grid_initiallyStable_of_damage_rect {S Det : Type*}
    (M : Sec10.RobustMedium S Det) (ξ : ℤ → S) {T_win cX cT : ℝ}
    (hcX : 0 ≤ cX) (_hcT : 0 ≤ cT)
    (hRect : ∀ (H : RandomHistory 0 S), M.IsTrajectory H → (∀ ω z, H.η ω z 0 = ξ z) →
      ∀ y : ℤ, ∃ (xLo xHi tLo tHi : ℝ),
        xLo ≤ xHi ∧ xHi - xLo ≤ cX * (M.B : ℝ) ∧
        tLo ≤ tHi ∧ (M.α_W - 1) * M.T_hi / 2 ≤ tLo ∧ tHi - tLo ≤ cT * M.T_hi ∧
        ∀ ω, (∃ u : ℝ, 0 ≤ u ∧ u < T_win ∧ H.η ω y u ≠ H.η ω y 0) →
          ∃ q ∈ damageSet M.spec.bad (H.η ω),
            q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    M.toAbstractMedium.InitiallyStable ξ (((cX + 1) * (cT + 1)) * M.ε) T_win := by
  intro H hTraj hInit y
  obtain ⟨xLo, xHi, tLo, tHi, hx_le, hx_w, ht_le, htLo, ht_h, hTrig⟩ := hRect H hTraj hInit y
  have hB_pos : (0 : ℝ) < (M.B : ℝ) := Nat.cast_pos.mpr M.hB
  have hT_pos : 0 < M.T_hi := lt_of_lt_of_le M.hT_lo M.hT
  let nx := Nat.ceil ((xHi - xLo) / (M.B : ℝ))
  let nt := Nat.ceil ((tHi - tLo) / M.T_hi)
  have hcov := rectGrid_event_cover hB_pos hT_pos
    (Bad := M.spec.bad) (η := H.η)
    (Bad_ev := { ω | ∃ u : ℝ, 0 ≤ u ∧ u < T_win ∧ H.η ω y u ≠ H.η ω y 0 }) hTrig
  have hprob := restor_cover_prob_le_of_hasRestorationProperty hTraj.2.1
    (rectGridCenter xLo tLo (M.B : ℝ) M.T_hi nx nt)
    (rectGridCenter_tLo_nonneg hT_pos htLo) hcov
  have hcard := rectGrid_card_le hB_pos hT_pos hx_le ht_le
  have hx_div : (xHi - xLo) / (M.B : ℝ) + 1 ≤ cX + 1 := by
    have := (div_le_iff₀ hB_pos).mpr hx_w; linarith
  have ht_div : (tHi - tLo) / M.T_hi + 1 ≤ cT + 1 := by
    have := (div_le_iff₀ hT_pos).mpr ht_h; linarith
  have hK : ((nx * nt : ℕ) : ℝ) ≤ (cX + 1) * (cT + 1) :=
    hcard.trans (mul_le_mul hx_div ht_div (by positivity) (by positivity))
  exact hprob.trans (mul_le_mul_of_nonneg_right hK M.hε)

/-- **Pure Geometric String-Storage Hierarchy (`Theorem 3.3`):**
Replaces `Sec21.SelfOrgHooks.DiscreteStringStorageHierarchy`'s manual restoration-center `∃ c`
obligation with an explicit `(xLo y, tLo y)` damage-box trigger discharged automatically by
`singleCenter_restor_cover_of_damage_box`! -/
structure GeometricStringStorageHierarchy (Alph : Type) [Fintype Alph] [Nonempty Alph] where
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
          -- Pure damage-box trigger (automatically discharged to `∃ c, ...` via `singleCenter_restor_cover_of_damage_box`!):
          (∀ k (Hk : RandomHistory 0 (S (k + 1))), (M (k + 1)).IsTrajectory Hk →
            (∀ ω z, Hk.η ω z 0 = ξ k z) →
            ∀ y : ℤ, ∃ (xLo tLo : ℝ),
              ((M (k + 1)).α_W - 1) * (M (k + 1)).T_hi / 2 ≤ tLo ∧
              ∀ ω, (∃ u : ℝ, 0 ≤ u ∧ u < 2 * (natParamsShift2 R_nat hR).D tHi₁ (k + 1) ∧
                    Hk.η ω y u ≠ Hk.η ω y 0) →
                ∃ q ∈ damageSet (M (k + 1)).spec.bad (Hk.η ω),
                  q.1 ∈ Set.Ico xLo (xLo + ((M (k + 1)).B : ℝ)) ∧
                  q.2 ∈ Set.Ioc tLo (tLo + (M (k + 1)).T_hi)) ∧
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

/-- Converts `GeometricStringStorageHierarchy Alph` into `Sec21.SelfOrgHooks.DiscreteStringStorageHierarchy Alph`
by discharging the `∃ c` restoration-center cover automatically via `singleCenter_restor_cover_of_damage_box`! -/
noncomputable def GeometricStringStorageHierarchy.toDiscreteStringStorageHierarchy
    {Alph : Type} [Fintype Alph] [Nonempty Alph]
    (G : GeometricStringStorageHierarchy Alph) :
    DiscreteStringStorageHierarchy Alph where
  R_nat := G.R_nat
  hR := G.hR
  tHi₁ := G.tHi₁
  htHi₁ := G.htHi₁
  Cap := G.Cap
  Tr := G.Tr
  readF := G.readF
  ψ_star := G.ψ_star
  ε_sim := G.ε_sim
  hε_sim := G.hε_sim
  infTower := by
    intro ε hε_pos hε_le ρ H hPert hInit x t
    obtain ⟨S, V, Det, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
            hQ, hMeps, hagg, htrickle, hcompat, hnonvac, hBox, hxrel, hcode, hH1, hH0, hle⟩ :=
      G.infTower ε hε_pos hε_le ρ H hPert hInit x t
    refine ⟨S, V, Det, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
      hQ, hMeps, hagg, htrickle, hcompat, hnonvac, ?_, hxrel, hcode, hH1, hH0, hle⟩
    intro k Hk hTraj hInitK y
    obtain ⟨xLo, tLo, htLo, hTrig⟩ := hBox k Hk hTraj hInitK y
    exact singleCenter_restor_cover_of_damage_box
      (Nat.cast_pos.mpr (M (k + 1)).hB) (lt_of_lt_of_le (M (k + 1)).hT_lo (M (k + 1)).hT) htLo hTrig
  finTower := G.finTower

/-- Converts `GeometricStringStorageHierarchy Alph` directly into `MainTheorems.RobustStringStorageTower Alph`. -/
noncomputable def GeometricStringStorageHierarchy.toRobustStringStorageTower
    {Alph : Type} [Fintype Alph] [Nonempty Alph]
    (G : GeometricStringStorageHierarchy Alph) :
    MainTheorems.RobustStringStorageTower Alph :=
  G.toDiscreteStringStorageHierarchy.toRobustStringStorageTower

/-- **Theorem 3.3 (infinite & large-`N` finite space) directly from `GeometricStringStorageHierarchy`!** -/
theorem theorem_3_3_of_geometricStringStorage
    (G : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], GeometricStringStorageHierarchy Alph) :
    Theorem_3_3_InfStmt ∧ Sec21.Theorem_3_3_FinStmtLarge :=
  MainTheorems.theorem_3_3_of_robustTowers (fun Alph _ _ => (G Alph).toRobustStringStorageTower)

end GeometricStringStorage

/-! ### Part 4: Unified Grand Geometric Bundle (`GeometricAllHooks` → All 12 Main Theorems) -/

section GrandGeometricAssembly

/-- **Unified Pure-Geometric Hook Bundle (`GeometricAllHooks`):**
Bundles all five geometric colony-hierarchy hooks (`Theorems 3.1, 3.2, 3.3, 3.4, 6.1`) with:
- ZERO manual probability bounds (`Bᶜ`, `B \ Fk n`, `Fk (k+1) \ Fk k`, `Gk`, `TD i`, `TopBad`),
- ZERO manual `IsGermLevelBlueMod` inductions,
- ZERO manual restoration-center grids (`K_td`/`c_td`, `K_last`/`c_last`, `K_fin`/`c_fin`, `K_top`/`c_top`, `∃ c`),
- ZERO manual overlapping cone-interval tilings (`M_n`/`a_n`, `M_org`/`a_org`),
- ZERO horizon/working-level selections (`n`, `k`), and
- ZERO `InitiallyStable` boilerplate! -/
structure GeometricAllHooks where
  discSelfOrg : DiscreteGeometricColonyHierarchy
  contSelfOrg : ContinuousGeometricColonyHierarchy
  stringStore : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], GeometricStringStorageHierarchy Alph
  reliableComp : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    GeometricReliableCompHierarchy M h1
  reliableCompPaper : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    GeometricReliableCompHierarchy M h1Paper

/-- Converts `GeometricAllHooks` directly into `MainTheorems.RemainingIntegrationHooks`. -/
noncomputable def GeometricAllHooks.toRemainingIntegrationHooks
    (H : GeometricAllHooks) : MainTheorems.RemainingIntegrationHooks where
  stringTowers := fun Alph _ _ => (H.stringStore Alph).toRobustStringStorageTower
  selfOrg := H.discSelfOrg.toSelfOrgFamily
  contSelfOrg := H.contSelfOrg.toContinuousColonySelfOrgHierarchy.toContinuousSelfOrgFamily
  reliableComp := fun A _ M => (H.reliableComp A M).toReliableCompFamily
  reliableCompPaper := fun A _ M => (H.reliableCompPaper A M).toReliableCompFamily

/-- **GRAND MASTER THEOREM FROM PURE GEOMETRIC HOOKS (`all_main_theorems_of_geometricHooks`):**
Discharges ALL 12 headline theorems of `MainTheorems.all_main_theorems_of_hooks` directly from
`GeometricAllHooks` (`Theorems 3.1, 3.2, 3.3, 3.4, 4.1, 6.1, Prop. 6.15`, both `h1` and `h1Paper`,
plus the machine-verified `N = 2` erratum)! -/
theorem all_main_theorems_of_geometricHooks (H : GeometricAllHooks) :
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

end GrandGeometricAssembly

end Gacs.Sec20.ReliableCompConeCover
