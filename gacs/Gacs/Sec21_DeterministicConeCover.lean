/-
# Section 21 Deterministic Geometric Cone Coverings & Inductive Self-Organization Tower

Constructive, zero-boilerplate discharge of the deterministic geometric cone-coverings and
inductive `IsGermLevelBlueMod` tower inside `Sec21_SelfOrgHooks.DiscreteColonySelfOrgHierarchy`
and `ContinuousColonySelfOrgHierarchy` (for **Theorems 3.1 & 3.2**):

## Contents
1. **Part 1 — Inductive `IsGermLevelBlueMod` Tower (`∀ k ≥ 1`):**
   - `inductive_isGermLevelBlueMod_tower`: combines `Sec21.SelfOrgHooks.isGermLevelBlueMod_base_of_deterministic`,
     `Sec21.SelfOrgHooks.colony_lemma_21_14_of_strongTrajectory`, and `Sec21.lemma_21_14_iterate`
     once and for all to produce
     `∀ k ≥ 1, IsGermLevelBlueMod ... (sigmaShift p.R k) blue ... (selfOrgTime C₂ (p.T_hi tHi₁) k) ∅`
     directly from level-wise `IsStrongTrajectory` + `ColonyCellState` 3-cause coverings.
2. **Part 2 — Deterministic Space-Time Rectangle Grid Tiling & Overlapping Interval Gluing:**
   - `rectGridCenter`, `rectGridCenter_tLo_nonneg`, `rectGrid_covers_damage`, `rectGrid_event_cover`,
     and `rectGrid_card_le`: explicit finite grid covering any rectangle `[xLo, xHi) × (tLo, tHi]`
     with `(α_W - 1) * T / 2 ≤ tLo` by `RestorEvent B T` tiles whose outer `α_W`-windows lie above `t = 0`.
   - `overlapGridStart`, `overlapGrid_covers_point`, `overlapGrid_covers_unitInterval`,
     `overlapGrid_glues_germLevel_and_hasColorAt`, and `overlapGrid_card_le`: explicit overlapping
     `C₁ * B`-interval tiling that glues `IsGermLevelAt ∧ HasColorAt` from the finite family `B_ev`
     to the ENTIRE cone base `Set.Ico xLo xHi`.
3. **Part 3 — Exact `Sec11.Params` Cone Cardinality Bounds (`hTD_cov`, `hShort`, `hFin`, `M_n`):**
   - `params_w_le_one`, `T_hi_succ_le_two_mul_U'_mul_T_hi`, `Q_le_U'`, `Q_le_T_hi_of_two_le`,
     `Q_le_selfOrgTime_of_two_le`, and `exists_fin_selfOrg_level_ge_two` (refined level selection
     guaranteeing `2 ≤ n` in the finite-ring branch so `K_fin ≤ C_fin * (t + 1)` is completely
     `R`-independent for ALL `N : ℕ` and `t ≥ 0`!).
   - `trickle_cylinder_restor_cover`: explicit `K_td ≤ C_td * (4 * p.Q k * p.U' k)` grid cover.
   - `short_cone_restor_cover` & `short_cone_base_overlap_cover`: explicit `K_last ≤ C_last * (p.U' n)²`
     and `M_n ≤ C_org * p.U' n` covers.
   - `fin_cylinder_restor_cover_ge_two` & `fin_cone_base_overlap_cover_ge_two`: explicit
     `K_fin ≤ C_fin * (t + 1)` and `M_n ≤ C_org * p.U' n` covers for every finite-ring level `n ≥ 2`.
4. **Part 4 — `Lemma 21.8` Color Trickle-Down Wiring & Reductions to `Theorems 3.1 & 3.2`:**
   - `trickle_down_damage_trigger_of_lemma_21_8`: wires `Sec21.lemma_21_8_color_trickle_down`
     directly into the trickle-down damage trigger `Fk (k + 1) \ Fk k ⊆ { damage in cylinder_k }`.
   - `ContinuousGeometricColonyHierarchy.toContinuousColonySelfOrgHierarchy` & `.toTheorem_3_2`:
     discharges `hBlue`, `hTD_cov`, `M_n`, `a_n`, and `K_last`/`c_last` automatically into
     `Sec21.SelfOrgHooks.ContinuousColonySelfOrgHierarchy` → `Theorem_3_2_Stmt`.
   - `DiscreteGeometricColonyHierarchy.toSelfOrgFamily` & `.toTheorem_3_1`:
     discharges `hBlue`, `hTD_cov`, `M_n`, `a_n`, `K_last`/`c_last`, and `K_fin`/`c_fin`
     automatically into `Sec21.Lemma_11_7_SelfOrgFamily` → `Theorem_3_1_InfStmt ∧ Theorem_3_1_FinStmtLarge`.
   - `theorem_3_1_3_2_of_geometricHierarchies`: unified export isolating ONLY the concrete
     `Sec09`-compiled self-simulating colony hierarchy!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec10_RobustMedia
import Gacs.Sec10_BaseLevel
import Gacs.Sec11_Parameters
import Gacs.Sec20_FullLemma11_7
import Gacs.Sec21_ColorControl
import Gacs.Sec21_SelfOrganization
import Gacs.Sec21_ColonyBridge
import Gacs.Sec21_SelfOrgHooks
import Mathlib.Tactic

namespace Gacs.Sec21.ConeCover

open scoped ENNReal BigOperators
open MeasureTheory Gacs Gacs.Sec07 Gacs.Sec10 Gacs.Sec10Base Gacs.Sec11 Gacs.Sec13
  Gacs.Sec20 Gacs.Sec20.Full Gacs.Sec21 Gacs.Sec21.SelfOrgHooks Gacs.ColonyProgram

/-! ### Part 1: Inductive `IsGermLevelBlueMod` Tower (`∀ k ≥ 1`) -/

section InductiveSelfOrgTower

/-- **Inductive `IsGermLevelBlueMod` Tower (`∀ k ≥ 1`) from `IsStrongTrajectory` + `ColonyCellState`:**
Combines `Sec21.SelfOrgHooks.isGermLevelBlueMod_base_of_deterministic`,
`Sec21.SelfOrgHooks.colony_lemma_21_14_of_strongTrajectory`, and `Sec21.lemma_21_14_iterate`
to lift deterministic level-1 germ-level blueness at `t = 0` to EVERY level `k ≥ 1` at time
`selfOrgTime C₂ (p.T_hi tHi₁) k` modulo `(sigmaShift p.R k, ∅)` — with ZERO assumed product
inequality `μ (⋂ j, G_j) ≤ ∏ j, μ (G_j)` and ZERO repeated induction boilerplate! -/
theorem inductive_isGermLevelBlueMod_tower
    {C₁_val C₂_val : ℝ} (hC₁ : 1 ≤ C₁_val) (hC₂ : 0 < C₂_val) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ (p : Params), R₀ ≤ p.R → p.shift = shift →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {S_base : Type*} {M_base : ConstraintMedium S_base} {FH : FilteredHistory S_base},
          M_base.EventsMeasurable FH →
          M_base.IsStrongTrajectory FH →
          ∀ (P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev : ℕ → Type)
            (B_lev U_lev : ℕ → ℕ) (W_lev T_lo_lev : ℕ → ℝ) (tHi₁ lam : ℝ) (blue : Color3)
            (η_lev : ∀ k, FH.H.Ω → History 0
              (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                Color3 (Mail_lev k) (Pkt_lev k))),
            (∀ k : ℕ, 1 ≤ k → 0 < B_lev k) →
            (∀ k : ℕ, 1 ≤ k → 0 < T_lo_lev (k + 1)) →
            (∀ k : ℕ, 1 ≤ k → p.T_hi tHi₁ (k + 1) ≤ lam * T_lo_lev (k + 1)) →
            (∀ k : ℕ, 1 ≤ k → C₂_val * lam < (U_lev (k + 1) : ℝ)) →
            (∀ k : ℕ, 1 ≤ k →
              ∀ s : ColonyCellState (P_lev (k + 1)) (R_lev (k + 1)) (Ut_lev (k + 1)) (Wt_lev (k + 1))
                Color3 (Mail_lev (k + 1)) (Pkt_lev (k + 1)),
                s.kind.isNonGermLive → U_lev (k + 1) ≤ s.age) →
            -- Level-1 deterministic initial germ-level blueness at `t = 0`:
            (∀ ω a,
              IsGermLevelAt ColonyCellState.toCellView (B_lev 1) (η_lev 1 ω)
                (Set.Ico a (a + C₁_val * (B_lev 1 : ℝ))) 0 ∧
              HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                (Set.Ico a (a + C₁_val * (B_lev 1 : ℝ))) 0 blue) →
            -- Per-level strong-trajectory 3-cause covering (`k → k + 1` at `t₁ = selfOrgTime ... k`):
            (∀ k : ℕ, 1 ≤ k →
              let t₁ := selfOrgTime C₂_val (p.T_hi tHi₁) k
              let T_hi_star := p.T_hi tHi₁ (k + 1)
              ∀ (n : ℕ) (a : Fin n → ℝ),
                (∀ i j : Fin n, i ≠ j → 3 * C₁_val * (B_lev (k + 1) : ℝ) ≤ |a i - a j|) →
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
                  (∀ j ω, ω ∈ F₁ j → ∃ c, ∀ r, M_base.g (α 0 j c r) (V 0 j c r) (FH.H.η ω)) ∧
                  (∀ j, (∑ c : Fin (m 0 j), ∏ r : Fin (kc 0 j c), M_base.b (α 0 j c r)) ≤
                    4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k) ∧
                  (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁_val
                      blue (η_lev k) t₁ ∅ (M_tile j) (x₀ j) →
                    ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                  (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                    (3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2) ∧
                  (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                  (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                    thetaShift p.R k) ∧
                  (∀ j ω, ω ∉ F₁ j →
                    (∃ a_bad : ℝ, ∀ i : Fin (M_tile j),
                      ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_lev k ω)
                          (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B_lev k : ℝ)))
                                   (x₀ j + (i.1 : ℝ) * (C₁_val * (B_lev k : ℝ)) + C₁_val * (B_lev k : ℝ))) t₁ ∧
                         HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                          (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B_lev k : ℝ)))
                                   (x₀ j + (i.1 : ℝ) * (C₁_val * (B_lev k : ℝ)) + C₁_val * (B_lev k : ℝ))) t₁ blue) →
                      Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B_lev k : ℝ)))
                              (x₀ j + ((i.1 + 1 : ℕ) : ℝ) * (C₁_val * (B_lev k : ℝ))) ⊆
                        Set.Ico a_bad (a_bad + 4 * (C₁_val * (B_lev k : ℝ)))) →
                    ω ∉ E_birth j →
                    HasColorAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1)) (η_lev (k + 1) ω)
                      (Set.Ico (a j) (a j + C₁_val * (B_lev (k + 1) : ℝ))) (t₁ + C₂_val * T_hi_star) blue) ∧
                  (∀ j ω, ω ∉ F₁ j →
                    ω ∉ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁_val
                      blue (η_lev k) t₁ ∅ (M_tile j) (x₀ j) →
                    ω ∉ E_birth j → ∀ z : ℤ,
                    (η_lev (k + 1) ω z (t₁ + C₂_val * T_hi_star)).kind ≠ .vac →
                    (cellBody (B_lev (k + 1)) z ∩ Set.Ico (a j) (a j + C₁_val * (B_lev (k + 1) : ℝ))).Nonempty →
                    ((η_lev (k + 1) ω z (t₁ + C₂_val * T_hi_star)).age : ℝ) * T_lo_lev (k + 1) ≤
                      C₂_val * T_hi_star)) →
            ∀ k : ℕ, 1 ≤ k →
              IsGermLevelBlueMod FH.H.μ ColonyCellState.toCellView (B_lev k) (W_lev k) C₁_val
                (sigmaShift p.R k) blue (η_lev k) Set.univ (selfOrgTime C₂_val (p.T_hi tHi₁) k) ∅ := by
  obtain ⟨R₀, hR₀, h2123_all⟩ := eq_21_23_sum_le_sigma_star hC₁ hC₂ shift
  refine ⟨R₀, hR₀, fun p hR hshift => ?_⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, h2123⟩ := h2123_all p hR hshift
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun {ε} hε_pos hε_le {S_base} {M_base} {FH} hM hS
    P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev B_lev U_lev W_lev T_lo_lev tHi₁ lam blue η_lev
    hB_pos hTlo_pos hRatio hU_big hColonyNeedsU hInit hStepCauses => ?_⟩
  have hBase : IsGermLevelBlueMod FH.H.μ ColonyCellState.toCellView (B_lev 1) (W_lev 1) C₁_val
      (sigmaShift p.R 1) blue (η_lev 1) Set.univ 0 ∅ :=
    isGermLevelBlueMod_base_of_deterministic FH.H.μ ColonyCellState.toCellView (B_lev 1) (W_lev 1)
      C₁_val (sigmaShift p.R 1) blue (η_lev 1) Set.univ (fun ω a _ => hInit ω a)
  refine colony_lemma_21_14_iterate_discharged FH.H.μ P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev
    B_lev W_lev p tHi₁ C₁_val C₂_val blue η_lev hBase ?_
  intro k hk _hprev n a _ha_sub ha_sep
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero, ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  · set t₁ : ℝ := selfOrgTime C₂_val (p.T_hi tHi₁) k
    set T_hi_star : ℝ := p.T_hi tHi₁ (k + 1)
    obtain ⟨M_tile, x₀, F₁, E_birth, W_rect, m, kc, α, V,
            hW_disj, hW_time, hV_sub, hV_disj,
            hF₁_cov, hF₁_bd, hF₂_cov, hF₂_bd, hF₃_cov, hF₃_bd,
            hColor, hAge⟩ := hStepCauses k hk n a ha_sep
    let F₂ : Fin n → Set FH.H.Ω := fun j =>
      badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁_val blue (η_lev k) t₁ ∅ (M_tile j) (x₀ j)
    let bad_star : Fin n → Set FH.H.Ω := fun j =>
      { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev (k + 1)) (η_lev (k + 1) ω)
                (Set.Ico (a j) (a j + C₁_val * (B_lev (k + 1) : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
               HasColorAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1)) (η_lev (k + 1) ω)
                (Set.Ico (a j) (a j + C₁_val * (B_lev (k + 1) : ℝ))) (t₁ + C₂_val * T_hi_star) blue) }
    let G : Fin n → Set FH.H.Ω := fun j => (∅ : Set FH.H.Ω)ᶜ ∩ bad_star j
    let F3 : Fin 3 → Fin n → Set FH.H.Ω := fun a_idx j =>
      match a_idx with
      | ⟨0, _⟩ => F₁ j
      | ⟨1, _⟩ => F₂ j
      | ⟨2, _⟩ => E_birth j
    have hTime : (t₁ + C₂_val * T_hi_star) - t₁ < (U_lev (k + 1) : ℝ) * T_lo_lev (k + 1) := by
      have h1 : C₂_val * T_hi_star ≤ C₂_val * (lam * T_lo_lev (k + 1)) :=
        mul_le_mul_of_nonneg_left (hRatio k hk) hC₂.le
      have h2 : C₂_val * lam * T_lo_lev (k + 1) < (U_lev (k + 1) : ℝ) * T_lo_lev (k + 1) :=
        mul_lt_mul_of_pos_right (hU_big k hk) (hTlo_pos k hk)
      linarith
    have hG_sub : ∀ j : Fin n, G j ⊆ F3 0 j ∪ F3 1 j ∪ F3 2 j := by
      intro j ω ⟨_, hbad⟩
      by_cases h1 : ω ∈ F₁ j
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ F₂ j
        · exact Or.inl (Or.inr h2)
        · right
          by_contra hnotBirth
          have hCluster := colony_bad_pair_cluster_of_not_F2 (hB_pos k hk) (by linarith)
            (Set.notMem_empty ω) h2
          have hCol := hColor j ω h1 hCluster hnotBirth
          have hGerm : IsGermLevelAt ColonyCellState.toCellView (B_lev (k + 1)) (η_lev (k + 1) ω)
              (Set.Ico (a j) (a j + C₁_val * (B_lev (k + 1) : ℝ))) (t₁ + C₂_val * T_hi_star) :=
            lemma_21_12_germ_level_preserved (V_star := ColonyCellState.toCellView)
              (hTlo_pos k hk) hTime
              (fun z hz hiz => by
                have h := hAge j ω h1 h2 hnotBirth z hz hiz
                simp only [toCellView_age]
                linarith)
              (hColonyNeedsU k hk)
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
    have hset_eq : ((∅ : Set FH.H.Ω)ᶜ ∩ ⋂ j : Fin n, bad_star j) = Set.univ ∩ ⋂ j : Fin n, G j := by
      ext ω
      simp only [G, Set.compl_empty, Set.univ_inter, Set.mem_iInter]
    have huniv_one : (FH.H.μ Set.univ).toReal = 1 := by simp
    rw [huniv_one, one_mul] at hbd
    rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top FH.H.μ _)]
    exact ENNReal.ofReal_le_ofReal hbd

end InductiveSelfOrgTower

/-! ### Part 2: Deterministic Space-Time Rectangle Grid Tiling & Overlapping Interval Gluing -/

section DeterministicGrids

/-- Explicit 2D center grid tiling `[xLo, xLo + nx * B) × (tLo, tLo + nt * T]` with unit
`B × T` tiles `STRect.centered 1 B T c = [xLo + i B, xLo + (i+1) B) × (tLo + j T, tLo + (j+1) T]`. -/
noncomputable def rectGridCenter (xLo tLo B T : ℝ) (nx nt : ℕ) (idx : Fin (nx * nt)) : ℝ × ℝ :=
  let p := finProdFinEquiv.symm idx
  (xLo + ((p.1.1 : ℝ) + 1 / 2) * B, tLo + ((p.2.1 : ℝ) + 1 / 2) * T)

/-- Every grid center's outer `α_W`-window lies above `t = 0` whenever `(α_W - 1) * T / 2 ≤ tLo`. -/
theorem rectGridCenter_tLo_nonneg {xLo tLo α_W B T : ℝ} {nx nt : ℕ}
    (hT : 0 < T) (htLo : (α_W - 1) * T / 2 ≤ tLo) (idx : Fin (nx * nt)) :
    0 ≤ (STRect.centered α_W B T (rectGridCenter xLo tLo B T nx nt idx)).tLo := by
  simp only [STRect.centered_tLo, rectGridCenter]
  have hj : (0 : ℝ) ≤ (((finProdFinEquiv.symm idx).2.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Deterministic 2D Grid Covering Theorem:**
Any damage point `q ∈ D` inside `[xLo, xHi) × (tLo, tHi]` triggers `RestorEvent B T D` at one
of the `nx * nt` explicit grid centers (`nx = ⌈(xHi - xLo) / B⌉₊`, `nt = ⌈(tHi - tLo) / T⌉₊`)! -/
theorem rectGrid_covers_damage {xLo xHi tLo tHi B T : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    {D : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hqD : q ∈ D) (hqx : q.1 ∈ Set.Ico xLo xHi) (hqt : q.2 ∈ Set.Ioc tLo tHi) :
    let nx := Nat.ceil ((xHi - xLo) / B)
    let nt := Nat.ceil ((tHi - tLo) / T)
    ∃ idx : Fin (nx * nt), RestorEvent B T D (rectGridCenter xLo tLo B T nx nt idx) := by
  intro nx nt
  -- Space tile index `i = ⌊(q.1 - xLo) / B⌋₊ < nx`
  have hqx_nn : 0 ≤ (q.1 - xLo) / B := div_nonneg (by linarith [hqx.1]) hB.le
  have hqx_lt : (q.1 - xLo) / B < (xHi - xLo) / B :=
    div_lt_div_of_pos_right (by linarith [hqx.2]) hB
  let iNat : ℕ := Nat.floor ((q.1 - xLo) / B)
  have hi_le : (iNat : ℝ) ≤ (q.1 - xLo) / B := Nat.floor_le hqx_nn
  have hi_gt : (q.1 - xLo) / B < (iNat : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi_lt : iNat < nx := by
    have hlt_real : (iNat : ℝ) < (nx : ℝ) := lt_of_le_of_lt hi_le (lt_of_lt_of_le hqx_lt (Nat.le_ceil _))
    exact_mod_cast hlt_real
  -- Time tile index `j = ⌈(q.2 - tLo) / T⌉₊ - 1 < nt`
  have hqt_pos : 0 < (q.2 - tLo) / T := div_pos (by linarith [hqt.1]) hT
  have hqt_le : (q.2 - tLo) / T ≤ (tHi - tLo) / T :=
    div_le_div_of_nonneg_right (by linarith [hqt.2]) hT.le
  let cNat : ℕ := Nat.ceil ((q.2 - tLo) / T)
  have hc_pos : 1 ≤ cNat := by
    have : 0 < cNat := Nat.ceil_pos.mpr hqt_pos
    omega
  have hc_le : cNat ≤ nt := Nat.ceil_mono hqt_le
  let jNat : ℕ := cNat - 1
  have hj_lt : jNat < nt := by omega
  have hj_cast : (jNat : ℝ) + 1 = (cNat : ℝ) := by
    have : jNat + 1 = cNat := by omega
    exact_mod_cast this
  have hj_lt_q : (jNat : ℝ) < (q.2 - tLo) / T := by
    by_contra hge
    push Not at hge
    have hceil_le : cNat ≤ jNat := Nat.ceil_le.mpr hge
    omega
  have hj_ge_q : (q.2 - tLo) / T ≤ (jNat : ℝ) + 1 := by
    rw [hj_cast]; exact Nat.le_ceil _
  -- Combine `(i, j)` via `finProdFinEquiv`!
  let i : Fin nx := ⟨iNat, hi_lt⟩
  let j : Fin nt := ⟨jNat, hj_lt⟩
  refine ⟨finProdFinEquiv (i, j), ⟨q, hqD, ?_⟩⟩
  rw [STRect.mem_centered]
  simp only [rectGridCenter, Equiv.symm_apply_apply, one_mul]
  have hx1 : (iNat : ℝ) * B ≤ q.1 - xLo := (le_div_iff₀ hB).mp hi_le
  have hx2 : q.1 - xLo < ((iNat : ℝ) + 1) * B := (div_lt_iff₀ hB).mp hi_gt
  have ht1 : (jNat : ℝ) * T < q.2 - tLo := (lt_div_iff₀ hT).mp hj_lt_q
  have ht2 : q.2 - tLo ≤ ((jNat : ℝ) + 1) * T := (div_le_iff₀ hT).mp hj_ge_q
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Sample-space lift of `rectGrid_covers_damage`: any event implying a damage point in
`[xLo, xHi) × (tLo, tHi]` is covered by the finite union of `RestorEvent` tiles on the grid! -/
theorem rectGrid_event_cover {Ω S : Type*} {xLo xHi tLo tHi B T : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    {Bad : Set S} {η : Ω → History 0 S} {Bad_ev : Set Ω}
    (hTrig : ∀ ω ∈ Bad_ev, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    let nx := Nat.ceil ((xHi - xLo) / B)
    let nt := Nat.ceil ((tHi - tLo) / T)
    Bad_ev ⊆ ⋃ idx : Fin (nx * nt),
      { ω | RestorEvent B T (damageSet Bad (η ω)) (rectGridCenter xLo tLo B T nx nt idx) } := by
  intro nx nt ω hω
  obtain ⟨q, hqD, hqx, hqt⟩ := hTrig ω hω
  obtain ⟨idx, hrest⟩ := rectGrid_covers_damage hB hT hqD hqx hqt
  exact Set.mem_iUnion.mpr ⟨idx, hrest⟩

/-- Exact cardinality upper bound for the 2D grid:
`(⌈(xHi - xLo) / B⌉₊ * ⌈(tHi - tLo) / T⌉₊ : ℝ) ≤ ((xHi - xLo) / B + 1) * ((tHi - tLo) / T + 1)`. -/
theorem rectGrid_card_le {xLo xHi tLo tHi B T : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hx : xLo ≤ xHi) (ht : tLo ≤ tHi) :
    ((Nat.ceil ((xHi - xLo) / B) * Nat.ceil ((tHi - tLo) / T) : ℕ) : ℝ) ≤
      ((xHi - xLo) / B + 1) * ((tHi - tLo) / T + 1) := by
  have h1 : (Nat.ceil ((xHi - xLo) / B) : ℝ) ≤ (xHi - xLo) / B + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) hB.le)).le
  have h2 : (Nat.ceil ((tHi - tLo) / T) : ℝ) ≤ (tHi - tLo) / T + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) hT.le)).le
  push_cast
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

/-- Explicit 1D overlapping interval grid starting points `a i = xLo + i * step`. -/
def overlapGridStart (xLo step : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  xLo + (i.1 : ℝ) * step

/-- Every point `y ∈ [xLo, xHi)` lies in `[a i, a i + w)` for some tile `i : Fin M`
where `M = ⌈(xHi - xLo) / step⌉₊ + 1` and `step ≤ w`. -/
theorem overlapGrid_covers_point {xLo xHi step w : ℝ}
    (hstep : 0 < step) (hw : step ≤ w) {y : ℝ} (hy : y ∈ Set.Ico xLo xHi) :
    let M := Nat.ceil ((xHi - xLo) / step) + 1
    ∃ i : Fin M, y ∈ Set.Ico (overlapGridStart xLo step M i) (overlapGridStart xLo step M i + w) := by
  intro M
  have hy_nn : 0 ≤ (y - xLo) / step := div_nonneg (by linarith [hy.1]) hstep.le
  have hy_lt : (y - xLo) / step < (xHi - xLo) / step :=
    div_lt_div_of_pos_right (by linarith [hy.2]) hstep
  let iNat : ℕ := Nat.floor ((y - xLo) / step)
  have hi_le : (iNat : ℝ) ≤ (y - xLo) / step := Nat.floor_le hy_nn
  have hi_gt : (y - xLo) / step < (iNat : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi_lt : iNat < M := by
    have hlt_real : (iNat : ℝ) < (Nat.ceil ((xHi - xLo) / step) : ℝ) :=
      lt_of_le_of_lt hi_le (lt_of_lt_of_le hy_lt (Nat.le_ceil _))
    have hlt_nat : iNat < Nat.ceil ((xHi - xLo) / step) := by exact_mod_cast hlt_real
    omega
  refine ⟨⟨iNat, hi_lt⟩, ?_⟩
  simp only [overlapGridStart, Set.mem_Ico]
  have h1 : (iNat : ℝ) * step ≤ y - xLo := (le_div_iff₀ hstep).mp hi_le
  have h2 : y - xLo < ((iNat : ℝ) + 1) * step := (div_lt_iff₀ hstep).mp hi_gt
  exact ⟨by linarith, by linarith⟩

/-- **Overlapping Unit-Interval Covering Lemma:**
When `step + B ≤ w` (e.g. `w = C₁ * B` with `2 ≤ C₁` and `step = w / 2 ≥ B`), EVERY `B`-subinterval
`[y, y + B) ⊆ [xLo, xHi)` lies COMPLETELY INSIDE one tile `[a i, a i + w)`! -/
theorem overlapGrid_covers_unitInterval {xLo xHi step w B_real : ℝ}
    (hstep : 0 < step) (hB : 0 < B_real) (hw : step + B_real ≤ w)
    {y : ℝ} (hsub : Set.Ico y (y + B_real) ⊆ Set.Ico xLo xHi) :
    let M := Nat.ceil ((xHi - xLo) / step) + 1
    ∃ i : Fin M, Set.Ico y (y + B_real) ⊆
      Set.Ico (overlapGridStart xLo step M i) (overlapGridStart xLo step M i + w) := by
  intro M
  have hy_mem : y ∈ Set.Ico xLo xHi := hsub ⟨le_rfl, by linarith⟩
  have hy_nn : 0 ≤ (y - xLo) / step := div_nonneg (by linarith [hy_mem.1]) hstep.le
  have hy_lt : (y - xLo) / step < (xHi - xLo) / step :=
    div_lt_div_of_pos_right (by linarith [hy_mem.2]) hstep
  let iNat : ℕ := Nat.floor ((y - xLo) / step)
  have hi_le : (iNat : ℝ) ≤ (y - xLo) / step := Nat.floor_le hy_nn
  have hi_gt : (y - xLo) / step < (iNat : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi_lt : iNat < M := by
    have hlt_real : (iNat : ℝ) < (Nat.ceil ((xHi - xLo) / step) : ℝ) :=
      lt_of_le_of_lt hi_le (lt_of_lt_of_le hy_lt (Nat.le_ceil _))
    have hlt_nat : iNat < Nat.ceil ((xHi - xLo) / step) := by exact_mod_cast hlt_real
    omega
  refine ⟨⟨iNat, hi_lt⟩, ?_⟩
  intro z ⟨hz1, hz2⟩
  simp only [overlapGridStart, Set.mem_Ico]
  have h1 : (iNat : ℝ) * step ≤ y - xLo := (le_div_iff₀ hstep).mp hi_le
  have h2 : y - xLo < ((iNat : ℝ) + 1) * step := (div_lt_iff₀ hstep).mp hi_gt
  exact ⟨by linarith, by linarith⟩

/-- **Exact Gluing of `IsGermLevelAt ∧ HasColorAt` Across Overlapping `C₁ * B`-Tiles:**
If every overlapping tile `i : Fin M` (`step = C₁ * B / 2`, `2 ≤ C₁`) is germ-level and of color
`blue` at time `u`, then the ENTIRE cone base `Set.Ico xLo xHi` is germ-level and of color `blue`
at time `u`! -/
theorem overlapGrid_glues_germLevel_and_hasColorAt {S : Type*} {V : CellView S}
    {B : ℕ} (hB : 0 < B) {W C₁_val xLo xHi u : ℝ} (hC₁ : 2 ≤ C₁_val)
    {blue : Color3} {η : History 0 S} :
    let step := C₁_val * (B : ℝ) / 2
    let M := Nat.ceil ((xHi - xLo) / step) + 1
    (∀ i : Fin M,
      IsGermLevelAt V B η
        (Set.Ico (overlapGridStart xLo step M i) (overlapGridStart xLo step M i + C₁_val * (B : ℝ))) u ∧
      HasColorAt V B W η
        (Set.Ico (overlapGridStart xLo step M i) (overlapGridStart xLo step M i + C₁_val * (B : ℝ))) u blue) →
    IsGermLevelAt V B η (Set.Ico xLo xHi) u ∧
    HasColorAt V B W η (Set.Ico xLo xHi) u blue := by
  intro step M hAll
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hstep_pos : 0 < step := by dsimp [step]; nlinarith
  have hw_step : step ≤ C₁_val * (B : ℝ) := by dsimp [step]; nlinarith
  have hw_plus : step + (B : ℝ) ≤ C₁_val * (B : ℝ) := by dsimp [step]; nlinarith
  have hColorAll : ∀ s ∈ controlWindow W u, ∀ z : ℤ,
      η z s ∉ V.vacant → (cellBody B z ∩ Set.Ico xLo xHi).Nonempty → V.color (η z s) = blue := by
    intro s hs z hz ⟨y, hy_body, hy_I⟩
    obtain ⟨i, hy_tile⟩ := overlapGrid_covers_point hstep_pos hw_step hy_I
    exact (hAll i).2.2 s hs z hz ⟨y, hy_body, hy_tile⟩
  refine ⟨?_, ⟨?_, ?_⟩, hColorAll⟩
  · -- `IsGermLevelAt` on `Set.Ico xLo xHi`
    intro z hz ⟨y, hy_body, hy_I⟩
    obtain ⟨i, hy_tile⟩ := overlapGrid_covers_point hstep_pos hw_step hy_I
    exact (hAll i).1 z hz ⟨y, hy_body, hy_tile⟩
  · -- `IsControlledAt` on `Set.Ico xLo xHi`: every `B`-subinterval lies inside one overlapping tile!
    intro y hsub
    obtain ⟨i, htile⟩ := overlapGrid_covers_unitInterval hstep_pos hB_pos hw_plus hsub
    exact (hAll i).2.1.1 y htile
  · -- `IsColorFittedOn` on `Set.Ico xLo xHi`: every non-vacant cell has the same color `blue`!
    intro s hs x₁ x₂ _ hx₁ hx₂ hix₁ hix₂
    rw [hColorAll s hs x₁ hx₁ hix₁, hColorAll s hs x₂ hx₂ hix₂]

/-- Cardinality bound for `overlapGridStart`: `(M : ℝ) ≤ (xHi - xLo) / step + 2` for `xLo ≤ xHi`. -/
theorem overlapGrid_card_le {xLo xHi step : ℝ} (hstep : 0 < step) (hx : xLo ≤ xHi) :
    ((Nat.ceil ((xHi - xLo) / step) + 1 : ℕ) : ℝ) ≤ (xHi - xLo) / step + 2 := by
  have h1 : (Nat.ceil ((xHi - xLo) / step) : ℝ) ≤ (xHi - xLo) / step + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) hstep.le)).le
  push_cast
  linarith

end DeterministicGrids

/-! ### Part 3: Exact `Sec11.Params` Cone Cardinality Bounds (`hTD_cov`, `hShort`, `hFin`, `M_n`) -/

section ParamConeCovers

/-- `p.w k ≤ 1` for all `k ≥ 1` (since `p.w k = 1 / (p.R * k^2) ≤ 1 / 3 ≤ 1`). -/
theorem params_w_le_one (p : Params) {k : ℕ} (hk : 1 ≤ k) : p.w k ≤ 1 := by
  unfold Params.w
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hden : (1 : ℝ) ≤ p.R * (k : ℝ) ^ 2 := by nlinarith [p.hR]
  exact div_le_one_of_le₀ hden (by linarith)

/-- `1 ≤ p.Q k` for all `k : ℕ`. -/
theorem params_Q_ge_one (p : Params) (k : ℕ) : 1 ≤ p.Q k := by
  unfold Params.Q
  exact one_le_pow₀ (by linarith [p.hR])

/-- `1 ≤ p.U' k` for all `k ≥ 1`. -/
theorem params_U'_ge_one (p : Params) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ p.U' k := by
  rw [p.U'_eq hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hpow : (1 : ℝ) ≤ p.R ^ (k + 3 + p.shift) := one_le_pow₀ (by linarith [p.hR])
  nlinarith

/-- `p.Q k ≤ p.U' k` for all `k ≥ 1`. -/
theorem params_Q_le_U' (p : Params) {k : ℕ} (hk : 1 ≤ k) : p.Q k ≤ p.U' k := by
  rw [p.U'_eq hk]
  unfold Params.Q
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hpow : p.R ^ (k + 1 + p.shift) ≤ p.R ^ (k + 3 + p.shift) :=
    pow_le_pow_right₀ (by linarith [p.hR]) (by omega)
  have hpow_nn : 0 ≤ p.R ^ (k + 3 + p.shift) := pow_nonneg p.R_pos.le _
  nlinarith

/-- **One-step upper bound on `p.T_hi`:**
`p.T_hi tHi₁ (n + 1) ≤ 2 * p.U' n * p.T_hi tHi₁ n` for all `n ≥ 1` and `tHi₁ > 0`. -/
theorem T_hi_succ_le_two_mul_U'_mul_T_hi (p : Params) {tHi₁ : ℝ} (htHi : 0 < tHi₁)
    {n : ℕ} (hn : 1 ≤ n) :
    p.T_hi tHi₁ (n + 1) ≤ 2 * p.U' n * p.T_hi tHi₁ n := by
  rw [p.T_hi_succ tHi₁ hn, p.RQ_div_U'_eq_w n]
  have hw := params_w_le_one p hn
  have hU := (p.U'_pos hn).le
  have hT := (p.T_hi_pos htHi n).le
  have h1 : p.U' n * (1 + p.w n) ≤ 2 * p.U' n := by nlinarith
  nlinarith

/-- **Key Finite-Ring Ratio Bound (`2 ≤ n`):**
For EVERY `n ≥ 2` and `tHi₁ ≥ 1`, `p.Q n ≤ p.T_hi tHi₁ n` (because
`T_hi tHi₁ n ≥ U' (n - 1) ≥ R^(n + 2 + shift) = R * Q n ≥ Q n`)! -/
theorem Q_le_T_hi_of_two_le (p : Params) {tHi₁ : ℝ} (htHi : 1 ≤ tHi₁)
    {n : ℕ} (hn : 2 ≤ n) :
    p.Q n ≤ p.T_hi tHi₁ n := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hns : n = (n - 1) + 1 := by omega
  rw [hns, p.T_hi_succ tHi₁ hm1, p.RQ_div_U'_eq_w (n - 1)]
  have hT_ge1 : 1 ≤ p.T_hi tHi₁ (n - 1) := by
    have hmon : ∀ k : ℕ, 1 ≤ k → tHi₁ ≤ p.T_hi tHi₁ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simp [Params.T_hi]
        | succ d =>
          have h1 := ih (by omega)
          have hD := p.D_mono (by linarith : 0 < tHi₁) (by omega : 1 ≤ d + 1)
          unfold Params.D at hD; linarith
    exact le_trans htHi (hmon (n - 1) hm1)
  have hU_ge_Q : p.Q ((n - 1) + 1) ≤ p.U' (n - 1) := by
    rw [p.U'_eq hm1]
    unfold Params.Q
    have hm1R : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hm2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpow : p.R ^ (n - 1 + 1 + 1 + p.shift) ≤ p.R ^ (n - 1 + 3 + p.shift) :=
      pow_le_pow_right₀ (by linarith [p.hR]) (by omega)
    have hpow_nn : 0 ≤ p.R ^ (n - 1 + 3 + p.shift) := pow_nonneg p.R_pos.le _
    nlinarith
  have hw_pos : 0 < p.w (n - 1) := p.w_pos hm1
  have hU_pos : 0 < p.U' (n - 1) := p.U'_pos hm1
  have hfac : p.U' (n - 1) ≤ p.U' (n - 1) * (1 + p.w (n - 1)) := by nlinarith
  nlinarith

/-- For every `n ≥ 2`, `1 ≤ C₂`, `1 ≤ tHi₁`: `p.Q n ≤ selfOrgTime C₂ (p.T_hi tHi₁) n`. -/
theorem Q_le_selfOrgTime_of_two_le (p : Params) {C₂ tHi₁ : ℝ}
    (hC₂ : 1 ≤ C₂) (htHi : 1 ≤ tHi₁) {n : ℕ} (hn : 2 ≤ n) :
    p.Q n ≤ selfOrgTime C₂ (p.T_hi tHi₁) n := by
  have hns : n = (n - 1) + 1 := by omega
  have hm1 : 1 ≤ n - 1 := by omega
  have hQ_le_T : p.Q n ≤ p.T_hi tHi₁ n := Q_le_T_hi_of_two_le p htHi hn
  rw [hns, selfOrgTime_succ C₂ (p.T_hi tHi₁) hm1]
  have hso_nn : 0 ≤ selfOrgTime C₂ (p.T_hi tHi₁) (n - 1) := by
    have : ∀ k : ℕ, 0 ≤ selfOrgTime C₂ (p.T_hi tHi₁) k := by
      intro k
      induction k with
      | zero => simp [selfOrgTime]
      | succ r ihr =>
        cases r with
        | zero => simp [selfOrgTime]
        | succ d =>
          rw [selfOrgTime_succ C₂ (p.T_hi tHi₁) (by omega)]
          have := p.T_hi_pos (by linarith : 0 < tHi₁) (d + 2)
          nlinarith
    exact this (n - 1)
  have hT_pos : 0 < p.T_hi tHi₁ n := p.T_hi_pos (by linarith) n
  rw [← hns]
  nlinarith

/-- **Refined Finite/Infinite Self-Organization Level Selection (`2 ≤ n` in Finite-Ring Branch!):**
For ANY `p : Params`, `C₂ ≥ 1`, `tHi₁ ≥ 1`, `N : ℕ`, and `t ≥ 0`, constructively selects `n ≥ 1`
such that `selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t` AND EITHER:
- `t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1)` (short-horizon / infinite-space branch), OR
- **`2 ≤ n ∧ N ≠ 0 ∧ (N : ℝ) < 5 * p.B (n + 1)`** (finite-ring branch ALWAYS has `2 ≤ n`,
  guaranteeing `p.Q n ≤ p.T_hi tHi₁ n ≤ t` and an `R`-independent `C_fin`!). -/
theorem exists_fin_selfOrg_level_ge_two (p : Params) {C₂ tHi₁ : ℝ}
    (hC₂ : 1 ≤ C₂) (htHi : 1 ≤ tHi₁) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, 1 ≤ n ∧
      selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t ∧
      (t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) ∨
        (2 ≤ n ∧ N ≠ 0 ∧ (N : ℝ) < 5 * p.B (n + 1))) := by
  obtain ⟨n_t, hnt_ge, hnt_lo, hnt_hi⟩ := exists_inf_selfOrg_level p hC₂ htHi ht
  by_cases hN0 : N = 0
  · exact ⟨n_t, hnt_ge, hnt_lo, Or.inl hnt_hi⟩
  · -- Find `n_s ≥ 2` with `(N : ℝ) < 5 * p.B (n_s + 1)`.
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
    let n_s : ℕ := K + 2
    have hns_ge2 : 2 ≤ n_s := by omega
    have hns_B : (N : ℝ) < 5 * p.B (n_s + 1) := by
      have hnat : ∀ m : ℕ, m ≤ 3 ^ m := by
        intro m; induction m with
        | zero => norm_num
        | succ r ihr =>
          have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
          calc r + 1 ≤ 3 ^ r + 1 := Nat.add_le_add_right ihr 1
            _ ≤ 3 ^ r + 2 * 3 ^ r := by omega
            _ = 3 ^ (r + 1) := by rw [pow_succ]; ring
      have hK3 : (n_s : ℝ) ≤ (3 : ℝ) ^ n_s := by exact_mod_cast hnat n_s
      have hB3 := hB_pow n_s
      have hN_lt_ns : (N : ℝ) < (n_s : ℝ) := by dsimp [n_s]; push_cast; linarith
      linarith
    by_cases hle : n_t ≤ n_s
    · exact ⟨n_t, hnt_ge, hnt_lo, Or.inl hnt_hi⟩
    · have hmono : ∀ a b : ℕ, a ≤ b →
          selfOrgTime C₂ (p.T_hi tHi₁) a ≤ selfOrgTime C₂ (p.T_hi tHi₁) b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
          cases m with
          | zero => simpa [selfOrgTime] using ih
          | succ d =>
            rw [selfOrgTime_succ C₂ (p.T_hi tHi₁) (by omega)]
            have := p.T_hi_pos (by linarith : 0 < tHi₁) (d + 2)
            nlinarith
      exact ⟨n_s, by omega, le_trans (hmono n_s n_t (by omega)) hnt_lo, Or.inr ⟨hns_ge2, hN0, hns_B⟩⟩

/-- **Deterministic Trickle-Down Cylinder Restoration Cover (`hTD_cov`):**
Constructs explicit `K_td` and `c_td : Fin K_td → ℝ × ℝ` covering any trickle-down damage
cylinder `[xLo, xHi) × (tLo, tHi]` of dimensions `≤ (cX * p.Q k * B_k) × (cT * p.U' k * T_k)`
with `(alphaW - 1) * T_k / 2 ≤ tLo`, proving `(K_td : ℝ) ≤ ((cX + 1) * (cT + 1)) * (4 * p.Q k * p.U' k)`! -/
theorem trickle_cylinder_restor_cover {Ω S : Type*} (p : Params) {k : ℕ} (hk : 1 ≤ k)
    {B_k T_k cX cT xLo xHi tLo tHi : ℝ}
    (hB : 0 < B_k) (hT : 0 < T_k) (hcX : 0 ≤ cX) (hcT : 0 ≤ cT)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX * p.Q k * B_k)
    (ht_le : tLo ≤ tHi) (htLo : (alphaW - 1) * T_k / 2 ≤ tLo)
    (ht_h : tHi - tLo ≤ cT * p.U' k * T_k)
    {Bad : Set S} {η : Ω → History 0 S} {Bad_ev : Set Ω}
    (hTrig : ∀ ω ∈ Bad_ev, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    ∃ (K_td : ℕ) (c_td : Fin K_td → ℝ × ℝ),
      (K_td : ℝ) ≤ ((cX + 1) * (cT + 1)) * (4 * p.Q k * p.U' k) ∧
      (∀ j : Fin K_td, 0 ≤ (STRect.centered alphaW B_k T_k (c_td j)).tLo) ∧
      Bad_ev ⊆ ⋃ j : Fin K_td, { ω | RestorEvent B_k T_k (damageSet Bad (η ω)) (c_td j) } := by
  let nx := Nat.ceil ((xHi - xLo) / B_k)
  let nt := Nat.ceil ((tHi - tLo) / T_k)
  refine ⟨nx * nt, rectGridCenter xLo tLo B_k T_k nx nt, ?_,
    rectGridCenter_tLo_nonneg hT htLo, rectGrid_event_cover hB hT hTrig⟩
  have hcard := rectGrid_card_le hB hT hx_le ht_le
  have hQ1 : 1 ≤ p.Q k := params_Q_ge_one p k
  have hU1 : 1 ≤ p.U' k := params_U'_ge_one p hk
  have hx_div : (xHi - xLo) / B_k + 1 ≤ (cX + 1) * p.Q k := by
    have h1 : (xHi - xLo) / B_k ≤ cX * p.Q k := (div_le_iff₀ hB).mpr hx_w
    linarith
  have ht_div : (tHi - tLo) / T_k + 1 ≤ (cT + 1) * p.U' k := by
    have h1 : (tHi - tLo) / T_k ≤ cT * p.U' k := (div_le_iff₀ hT).mpr ht_h
    linarith
  have hprod : ((xHi - xLo) / B_k + 1) * ((tHi - tLo) / T_k + 1) ≤
      ((cX + 1) * p.Q k) * ((cT + 1) * p.U' k) :=
    mul_le_mul hx_div ht_div (by positivity) (by positivity)
  have hQU_nn : 0 ≤ ((cX + 1) * (cT + 1)) * (p.Q k * p.U' k) := by positivity
  calc ((nx * nt : ℕ) : ℝ)
      ≤ ((xHi - xLo) / B_k + 1) * ((tHi - tLo) / T_k + 1) := hcard
    _ ≤ ((cX + 1) * p.Q k) * ((cT + 1) * p.U' k) := hprod
    _ = ((cX + 1) * (cT + 1)) * (p.Q k * p.U' k) := by ring
    _ ≤ ((cX + 1) * (cT + 1)) * (4 * p.Q k * p.U' k) := by linarith

/-- **Deterministic Short-Horizon Top-Cone Restoration Cover (`hShort`):**
For any level `n ≥ 1`, `T_n = p.T_hi tHi₁ n`, and horizon `t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1)`,
constructs explicit `K_last` and `c_last : Fin K_last → ℝ × ℝ` covering any cone bounding box
`[xLo, xHi) × (tLo, tHi]` with `xHi - xLo ≤ cX_cone * p.U' n * B_n`, `(alphaW - 1) * T_n / 2 ≤ tLo`,
and `tHi - tLo ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1)`, proving
`(K_last : ℝ) ≤ ((cX_cone + 1) * (4 * C₂ + 1)) * (p.U' n) ^ 2`! -/
theorem short_cone_restor_cover {Ω S : Type*} (p : Params) {n : ℕ} (hn : 1 ≤ n)
    {tHi₁ C₂ B_n cX_cone xLo xHi tLo tHi : ℝ}
    (htHi : 0 < tHi₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B_n) (hcX : 0 ≤ cX_cone)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX_cone * p.U' n * B_n)
    (ht_le : tLo ≤ tHi) (htLo : (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo)
    (ht_h : tHi - tLo ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1))
    {Bad : Set S} {η : Ω → History 0 S} {Bad_ev : Set Ω}
    (hTrig : ∀ ω ∈ Bad_ev, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    ∃ (K_last : ℕ) (c_last : Fin K_last → ℝ × ℝ),
      (K_last : ℝ) ≤ ((cX_cone + 1) * (4 * C₂ + 1)) * (p.U' n) ^ 2 ∧
      (∀ j : Fin K_last, 0 ≤ (STRect.centered alphaW B_n (p.T_hi tHi₁ n) (c_last j)).tLo) ∧
      Bad_ev ⊆ ⋃ j : Fin K_last,
        { ω | RestorEvent B_n (p.T_hi tHi₁ n) (damageSet Bad (η ω)) (c_last j) } := by
  have hT : 0 < p.T_hi tHi₁ n := p.T_hi_pos htHi n
  let nx := Nat.ceil ((xHi - xLo) / B_n)
  let nt := Nat.ceil ((tHi - tLo) / p.T_hi tHi₁ n)
  refine ⟨nx * nt, rectGridCenter xLo tLo B_n (p.T_hi tHi₁ n) nx nt, ?_,
    rectGridCenter_tLo_nonneg hT htLo, rectGrid_event_cover hB hT hTrig⟩
  have hcard := rectGrid_card_le hB hT hx_le ht_le
  have hU1 : 1 ≤ p.U' n := params_U'_ge_one p hn
  have hT_succ := T_hi_succ_le_two_mul_U'_mul_T_hi p htHi hn
  have hx_div : (xHi - xLo) / B_n + 1 ≤ (cX_cone + 1) * p.U' n := by
    have h1 : (xHi - xLo) / B_n ≤ cX_cone * p.U' n := (div_le_iff₀ hB).mpr hx_w
    linarith
  have ht_h' : tHi - tLo ≤ (4 * C₂ * p.U' n) * p.T_hi tHi₁ n := by nlinarith
  have ht_div : (tHi - tLo) / p.T_hi tHi₁ n + 1 ≤ (4 * C₂ + 1) * p.U' n := by
    have h1 : (tHi - tLo) / p.T_hi tHi₁ n ≤ 4 * C₂ * p.U' n := (div_le_iff₀ hT).mpr ht_h'
    linarith
  have hprod : ((xHi - xLo) / B_n + 1) * ((tHi - tLo) / p.T_hi tHi₁ n + 1) ≤
      ((cX_cone + 1) * p.U' n) * ((4 * C₂ + 1) * p.U' n) :=
    mul_le_mul hx_div ht_div (by positivity) (by positivity)
  calc ((nx * nt : ℕ) : ℝ)
      ≤ ((xHi - xLo) / B_n + 1) * ((tHi - tLo) / p.T_hi tHi₁ n + 1) := hcard
    _ ≤ ((cX_cone + 1) * p.U' n) * ((4 * C₂ + 1) * p.U' n) := hprod
    _ = ((cX_cone + 1) * (4 * C₂ + 1)) * (p.U' n) ^ 2 := by ring

/-- **Deterministic Cone-Base Overlapping `C₁ * B_n`-Interval Cover (`M_n ≤ C_org * p.U' n`):**
Tiles any cone base `[xLo, xHi)` of width `≤ cX_cone * p.U' n * B_n` with overlapping
`C₁ * B_n`-intervals (`2 ≤ C₁`, step `C₁ * B_n / 2`), proving BOTH `(M_n : ℝ) ≤ (cX_cone + 2) * p.U' n`
AND that `B_ev` glues to `IsGermLevelAt ∧ HasColorAt` on the ENTIRE cone base `Set.Ico xLo xHi`! -/
theorem short_cone_base_overlap_cover {S : Type*} {V : CellView S}
    (p : Params) {n : ℕ} (hn : 1 ≤ n)
    {B_n : ℕ} (hB : 0 < B_n) {W_n C₁_val cX_cone xLo xHi u : ℝ}
    (hC₁ : 2 ≤ C₁_val) (hcX : 0 ≤ cX_cone)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX_cone * p.U' n * (B_n : ℝ))
    {blue : Color3} :
    ∃ (M_n : ℕ) (a_n : Fin M_n → ℝ),
      (M_n : ℝ) ≤ (cX_cone + 2) * p.U' n ∧
      ∀ (η : History 0 S),
        (∀ i : Fin M_n,
          IsGermLevelAt V B_n η (Set.Ico (a_n i) (a_n i + C₁_val * (B_n : ℝ))) u ∧
          HasColorAt V B_n W_n η (Set.Ico (a_n i) (a_n i + C₁_val * (B_n : ℝ))) u blue) →
        IsGermLevelAt V B_n η (Set.Ico xLo xHi) u ∧
        HasColorAt V B_n W_n η (Set.Ico xLo xHi) u blue := by
  have hB_pos : (0 : ℝ) < (B_n : ℝ) := Nat.cast_pos.mpr hB
  let step : ℝ := C₁_val * (B_n : ℝ) / 2
  have hstep_pos : 0 < step := by dsimp [step]; nlinarith
  have hstep_ge_B : (B_n : ℝ) ≤ step := by dsimp [step]; nlinarith
  let M_n : ℕ := Nat.ceil ((xHi - xLo) / step) + 1
  refine ⟨M_n, overlapGridStart xLo step M_n, ?_, fun η hAll =>
    overlapGrid_glues_germLevel_and_hasColorAt hB hC₁ hAll⟩
  have hcard := overlapGrid_card_le hstep_pos hx_le
  have hU1 : 1 ≤ p.U' n := params_U'_ge_one p hn
  have hdiv : (xHi - xLo) / step ≤ cX_cone * p.U' n := by
    rw [div_le_iff₀ hstep_pos]
    calc xHi - xLo ≤ cX_cone * p.U' n * (B_n : ℝ) := hx_w
      _ ≤ cX_cone * p.U' n * step :=
          mul_le_mul_of_nonneg_left hstep_ge_B (mul_nonneg hcX (p.U'_pos hn).le)
  linarith

/-- **Deterministic Finite-Ring Cylinder Restoration Cover (`hFin`, `2 ≤ n`, `R`-independent!):**
For ANY `2 ≤ n`, `selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t`, `(N : ℝ) < 5 * p.B (n + 1)`, and
`p.B n ≤ B_n`, covers ANY ring cylinder `[xLo, xHi) × (tLo, tHi]` with `xHi - xLo ≤ cX_fin * N`,
`(alphaW - 1) * T_n / 2 ≤ tLo`, and `tHi - tLo ≤ t` using explicit `K_fin` and `c_fin` satisfying
`(K_fin : ℝ) ≤ (10 * cX_fin + 2) * (t + 1)` — completely independent of `p.R`, `n`, and `N`! -/
theorem fin_cylinder_restor_cover_ge_two {Ω S : Type*} (p : Params) {n N : ℕ}
    (hn2 : 2 ≤ n) {C₂ tHi₁ t B_n cX_fin xLo xHi tLo tHi : ℝ}
    (hC₂ : 1 ≤ C₂) (htHi : 1 ≤ tHi₁) (ht_so : selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t)
    (hNB : (N : ℝ) < 5 * p.B (n + 1)) (hB_ge : p.B n ≤ B_n) (hcX : 0 ≤ cX_fin)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX_fin * (N : ℝ))
    (ht_le : tLo ≤ tHi) (htLo : (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo)
    (ht_h : tHi - tLo ≤ t)
    {Bad : Set S} {η : Ω → History 0 S} {Bad_ev : Set Ω}
    (hTrig : ∀ ω ∈ Bad_ev, ∃ q ∈ damageSet Bad (η ω),
      q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) :
    ∃ (K_fin : ℕ) (c_fin : Fin K_fin → ℝ × ℝ),
      (K_fin : ℝ) ≤ (10 * cX_fin + 2) * (t + 1) ∧
      (∀ j : Fin K_fin, 0 ≤ (STRect.centered alphaW B_n (p.T_hi tHi₁ n) (c_fin j)).tLo) ∧
      Bad_ev ⊆ ⋃ j : Fin K_fin,
        { ω | RestorEvent B_n (p.T_hi tHi₁ n) (damageSet Bad (η ω)) (c_fin j) } := by
  have hB_pos : 0 < B_n := lt_of_lt_of_le (p.B_pos n) hB_ge
  have hT_pos : 0 < p.T_hi tHi₁ n := p.T_hi_pos (by linarith) n
  let nx := Nat.ceil ((xHi - xLo) / B_n)
  let nt := Nat.ceil ((tHi - tLo) / p.T_hi tHi₁ n)
  refine ⟨nx * nt, rectGridCenter xLo tLo B_n (p.T_hi tHi₁ n) nx nt, ?_,
    rectGridCenter_tLo_nonneg hT_pos htLo, rectGrid_event_cover hB_pos hT_pos hTrig⟩
  have hcard := rectGrid_card_le hB_pos hT_pos hx_le ht_le
  have hQ1 : 1 ≤ p.Q n := params_Q_ge_one p n
  have hQ_le_T : p.Q n ≤ p.T_hi tHi₁ n := Q_le_T_hi_of_two_le p htHi hn2
  have hQ_le_t : p.Q n ≤ t := le_trans (Q_le_selfOrgTime_of_two_le p hC₂ htHi hn2) ht_so
  have hB_succ : p.B (n + 1) = p.B n * p.Q n := p.B_succ (by omega)
  have hx_div : (xHi - xLo) / B_n + 1 ≤ (5 * cX_fin + 1) * p.Q n := by
    have h1 : xHi - xLo ≤ (5 * cX_fin * p.Q n) * B_n := by
      have hN5 : (N : ℝ) ≤ 5 * p.B n * p.Q n := by linarith
      have h2 : cX_fin * (N : ℝ) ≤ cX_fin * (5 * p.B n * p.Q n) :=
        mul_le_mul_of_nonneg_left hN5 hcX
      have h3 : 5 * cX_fin * p.Q n * p.B n ≤ 5 * cX_fin * p.Q n * B_n :=
        mul_le_mul_of_nonneg_left hB_ge (by positivity)
      linarith
    have h2 : (xHi - xLo) / B_n ≤ 5 * cX_fin * p.Q n := (div_le_iff₀ hB_pos).mpr h1
    linarith
  have ht_div : (tHi - tLo) / p.T_hi tHi₁ n + 1 ≤ t / p.T_hi tHi₁ n + 1 := by
    have h1 : (tHi - tLo) / p.T_hi tHi₁ n ≤ t / p.T_hi tHi₁ n :=
      div_le_div_of_nonneg_right ht_h hT_pos.le
    linarith
  have hprod : ((xHi - xLo) / B_n + 1) * ((tHi - tLo) / p.T_hi tHi₁ n + 1) ≤
      (5 * cX_fin + 1) * p.Q n * (t / p.T_hi tHi₁ n + 1) :=
    mul_le_mul hx_div ht_div (by positivity) (by positivity)
  have hQt : p.Q n * (t / p.T_hi tHi₁ n) ≤ t := by
    have ht_nn : 0 ≤ t := le_trans (p.Q_pos n).le hQ_le_t
    calc p.Q n * (t / p.T_hi tHi₁ n)
        = (p.Q n / p.T_hi tHi₁ n) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hQ_le_T hT_pos.le) ht_nn
      _ = t := one_mul t
  calc ((nx * nt : ℕ) : ℝ)
      ≤ ((xHi - xLo) / B_n + 1) * ((tHi - tLo) / p.T_hi tHi₁ n + 1) := hcard
    _ ≤ (5 * cX_fin + 1) * p.Q n * (t / p.T_hi tHi₁ n + 1) := hprod
    _ = (5 * cX_fin + 1) * (p.Q n * (t / p.T_hi tHi₁ n) + p.Q n) := by ring
    _ ≤ (5 * cX_fin + 1) * (t + t) := by nlinarith
    _ ≤ (10 * cX_fin + 2) * (t + 1) := by nlinarith [hQ_le_t, hQ1]

/-- **Deterministic Finite-Ring Base Overlapping `C₁ * B_n`-Interval Cover (`M_n ≤ C_org * p.U' n`):**
Since `N < 5 * p.B (n + 1) = 5 * p.Q n * p.B n ≤ 5 * p.U' n * B_n`, the entire finite-ring base
`[xLo, xHi)` of width `≤ cX_fin * N` is covered by `M_n ≤ (5 * cX_fin + 2) * p.U' n` overlapping
`C₁ * B_n`-intervals, gluing `B_ev` to `IsGermLevelAt ∧ HasColorAt` on all of `Set.Ico xLo xHi`! -/
theorem fin_cone_base_overlap_cover {S : Type*} {V : CellView S}
    (p : Params) {n N : ℕ} (hn : 1 ≤ n)
    {B_n : ℕ} (hB_ge : p.B n ≤ (B_n : ℝ)) (hNB : (N : ℝ) < 5 * p.B (n + 1))
    {W_n C₁_val cX_fin xLo xHi u : ℝ}
    (hC₁ : 2 ≤ C₁_val) (hcX : 0 ≤ cX_fin)
    (hx_le : xLo ≤ xHi) (hx_w : xHi - xLo ≤ cX_fin * (N : ℝ))
    {blue : Color3} :
    ∃ (M_n : ℕ) (a_n : Fin M_n → ℝ),
      (M_n : ℝ) ≤ (5 * cX_fin + 2) * p.U' n ∧
      ∀ (η : History 0 S),
        (∀ i : Fin M_n,
          IsGermLevelAt V B_n η (Set.Ico (a_n i) (a_n i + C₁_val * (B_n : ℝ))) u ∧
          HasColorAt V B_n W_n η (Set.Ico (a_n i) (a_n i + C₁_val * (B_n : ℝ))) u blue) →
        IsGermLevelAt V B_n η (Set.Ico xLo xHi) u ∧
        HasColorAt V B_n W_n η (Set.Ico xLo xHi) u blue := by
  have hB_posR : (0 : ℝ) < (B_n : ℝ) := lt_of_lt_of_le (p.B_pos n) hB_ge
  have hB_pos : 0 < B_n := by exact_mod_cast hB_posR
  have hx_w' : xHi - xLo ≤ (5 * cX_fin) * p.U' n * (B_n : ℝ) := by
    have hB_succ : p.B (n + 1) = p.B n * p.Q n := p.B_succ hn
    have hQ_le_U := params_Q_le_U' p hn
    have h1 : (N : ℝ) ≤ 5 * (B_n : ℝ) * p.U' n := by
      have h2 : p.B n * p.Q n ≤ (B_n : ℝ) * p.U' n :=
        mul_le_mul hB_ge hQ_le_U (p.Q_pos n).le hB_posR.le
      linarith
    have h3 : cX_fin * (N : ℝ) ≤ cX_fin * (5 * (B_n : ℝ) * p.U' n) :=
      mul_le_mul_of_nonneg_left h1 hcX
    linarith
  exact short_cone_base_overlap_cover p hn hB_pos hC₁ (by linarith) hx_le hx_w'

end ParamConeCovers

/-! ### Part 4: `Lemma 21.8` Color Trickle-Down Wiring & End-to-End Reductions (`Theorems 3.1 & 3.2`) -/

section Lemma21_8AndReductions

/-- **Deterministic Trickle-Down Trigger directly via `Sec21.lemma_21_8_color_trickle_down`:**
Define the level-`k` good-color event
`Fk k := { ω | HasColorAt V_k B_k W_k (η_k ω) (Set.Ico a_k b_k) t_k blue }`.
Suppose that whenever `η_k ω` is damage-free on the cylinder `[xLo, xHi) × (tLo, tHi]` and
`η_{k+1} ω` is color-controlled on `intervalNbhd a_k b_k R_cone` at `t_{k+1}` (with
`t_k = t_{k+1} + T_hi_star`), Present Attribution + Lemma 21.4 hold (the exact `hPresentAndLasting`
hypothesis of `Sec21.lemma_21_8_color_trickle_down`).
Then EVERY failure `ω ∈ Fk (k + 1) \ Fk k` MUST contain a damage point `q ∈ damageSet Bad_k (η_k ω)`
inside `[xLo, xHi) × (tLo, tHi]`! -/
theorem trickle_down_damage_trigger_of_lemma_21_8 {Ω S S_star : Type*}
    {V : CellView S} {V_star : CellView S_star}
    {B B_star : ℕ} {W W_star T_hi_star R_cone a b a_star b_star t_star : ℝ}
    {xLo xHi tLo tHi : ℝ} {Bad : Set S}
    {η : Ω → History 0 S} {η_star : Ω → History 0 S_star} {blue : Color3}
    (hNbhdSub : intervalNbhd a b R_cone ⊆ Set.Ico a_star b_star)
    -- Clean-cylinder Present Attribution + Lemma 21.4 (feeding directly into `lemma_21_8_color_trickle_down`):
    (hCleanPresent : ∀ ω,
      (¬ ∃ q ∈ damageSet Bad (η ω), q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi) →
      IsColorControlledAt V_star B_star W_star (η_star ω) (intervalNbhd a b R_cone) t_star →
      IsColorControlledAt V B W (η ω) (Set.Ico a b) (t_star + T_hi_star) ∧
      ∀ s ∈ controlWindow W (t_star + T_hi_star), ∀ z : ℤ,
        η ω z s ∉ V.vacant → (cellBody B z ∩ Set.Ico a b).Nonempty →
        ∃ s' ∈ controlWindow W_star t_star, ∃ z' : ℤ,
          η_star ω z' s' ∉ V_star.vacant ∧
          (cellBody B_star z' ∩ intervalNbhd a b R_cone).Nonempty ∧
          V.color (η ω z s) = V_star.color (η_star ω z' s')) :
    ({ ω | HasColorAt V_star B_star W_star (η_star ω) (Set.Ico a_star b_star) t_star blue } \
     { ω | HasColorAt V B W (η ω) (Set.Ico a b) (t_star + T_hi_star) blue }) ⊆
    { ω | ∃ q ∈ damageSet Bad (η ω), q.1 ∈ Set.Ico xLo xHi ∧ q.2 ∈ Set.Ioc tLo tHi } := by
  intro ω ⟨hStar, hNotSmall⟩
  by_contra hClean
  have hStarNbhd : HasColorAt V_star B_star W_star (η_star ω) (intervalNbhd a b R_cone) t_star blue :=
    hasColorAt_mono hNbhdSub hStar
  have h21_8 := lemma_21_8_color_trickle_down hStarNbhd.1 (hCleanPresent ω hClean hStarNbhd.1)
  exact hNotSmall (h21_8.2 blue hStarNbhd)

/-- **Pure Geometric Continuous-Time Colony Hierarchy (for `Theorem 3.2`):**
Eliminates ALL manual `IsGermLevelBlueMod`, `K_td`/`c_td`, `M_n`/`a_n`, and `K_last`/`c_last`
constructions from `Sec21.SelfOrgHooks.ContinuousColonySelfOrgHierarchy`!
Takes ONLY:
- level-`k` `ColonyCellState` histories on a strong-trajectory `FilteredHistory`,
- level-`k` `Sec10.HasRestorationProperty` (`Sec10Base` + `Sec20.Full`),
- level-1 deterministic germ-level blueness + level-`k → k+1` 3-cause strong-trajectory coverings
  (automatically lifted to `∀ k ≥ 1, IsGermLevelBlueMod` by `inductive_isGermLevelBlueMod_tower`!),
- clean-cylinder `Lemma 21.8` Present Attribution (`trickle_down_damage_trigger_of_lemma_21_8` +
  `trickle_cylinder_restor_cover`), and
- clean-cone top-level preservation (`short_cone_base_overlap_cover` + `short_cone_restor_cover`). -/
structure ContinuousGeometricColonyHierarchy where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 2 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  cX_td : ℝ
  hcX_td : 0 ≤ cX_td
  cT_td : ℝ
  hcT_td : 0 ≤ cT_td
  cX_cone : ℝ
  hcX_cone : 0 ≤ cX_cone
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
            ∃ (M_base : ConstraintMedium (BitString Cap))
              (P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev : ℕ → Type)
              (Bad_lev : ∀ k, Set (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                Color3 (Mail_lev k) (Pkt_lev k)))
              (B_lev U_lev : ℕ → ℕ) (W_lev T_lo_lev : ℕ → ℝ) (lam : ℝ)
              (η_lev : ∀ k, FH.H.Ω → History 0
                (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                  Color3 (Mail_lev k) (Pkt_lev k)))
              (blue : Color3)
              -- Nested trickle-down intervals `[a_k, b_k)` at times `t_k` with `t_k = t_{k+1} + T_hi (k+1)`:
              (a_lev b_lev t_lev R_cone_lev : ℕ → ℝ)
              -- Trickle-down cylinder bounds `[xLo_td k, xHi_td k) × (tLo_td k, tHi_td k]`:
              (xLo_td xHi_td tLo_td tHi_td : ℕ → ℝ)
              -- Short-horizon cone bounding box `[xLo_top n, xHi_top n) × (tLo_top n, tHi_top n]`:
              (xLo_top xHi_top tLo_top tHi_top : ℕ → ℝ),
              M_base.EventsMeasurable FH ∧
              M_base.IsStrongTrajectory FH ∧
              (∀ k : ℕ, 1 ≤ k → 0 < B_lev k) ∧
              (∀ k : ℕ, 1 ≤ k → 0 < T_lo_lev (k + 1)) ∧
              (∀ k : ℕ, 1 ≤ k → p.T_hi tHi₁ (k + 1) ≤ lam * T_lo_lev (k + 1)) ∧
              (∀ k : ℕ, 1 ≤ k → C₂ * lam < (U_lev (k + 1) : ℝ)) ∧
              (∀ k : ℕ, 1 ≤ k →
                ∀ st : ColonyCellState (P_lev (k + 1)) (R_lev (k + 1)) (Ut_lev (k + 1)) (Wt_lev (k + 1))
                  Color3 (Mail_lev (k + 1)) (Pkt_lev (k + 1)),
                  st.kind.isNonGermLive → U_lev (k + 1) ≤ st.age) ∧
              -- Level-`k` restoration property:
              (∀ k : ℕ, 1 ≤ k →
                Sec10.HasRestorationProperty alphaW (B_lev k : ℝ) (p.T_hi tHi₁ k) (p.eps ε k) (Bad_lev k)
                  ⟨FH.H.Ω, FH.H.μ, η_lev k⟩) ∧
              -- Level-1 deterministic initial germ-level blueness at `t = 0`:
              (∀ ω a,
                IsGermLevelAt ColonyCellState.toCellView (B_lev 1) (η_lev 1 ω)
                  (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 ∧
                HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                  (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 blue) ∧
              -- Per-level strong-trajectory 3-cause covering (`k → k + 1`):
              (∀ k : ℕ, 1 ≤ k →
                let t₁ := selfOrgTime C₂ (p.T_hi tHi₁) k
                let T_hi_star := p.T_hi tHi₁ (k + 1)
                ∀ (n : ℕ) (a : Fin n → ℝ),
                  (∀ i j : Fin n, i ≠ j → 3 * C₁ * (B_lev (k + 1) : ℝ) ≤ |a i - a j|) →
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
                      4 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k) ∧
                    (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁
                        blue (η_lev k) t₁ ∅ (M_tile j) (x₀ j) →
                      ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                      (3 * C₁ * p.Q k * sigmaShift p.R k) ^ 2) ∧
                    (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                      thetaShift p.R k) ∧
                    (∀ j ω, ω ∉ F₁ j →
                      (∃ a_bad : ℝ, ∀ i : Fin (M_tile j),
                        ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_lev k ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)) + C₁ * (B_lev k : ℝ))) t₁ ∧
                           HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)) + C₁ * (B_lev k : ℝ))) t₁ blue) →
                        Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                (x₀ j + ((i.1 + 1 : ℕ) : ℝ) * (C₁ * (B_lev k : ℝ))) ⊆
                          Set.Ico a_bad (a_bad + 4 * (C₁ * (B_lev k : ℝ)))) →
                      ω ∉ E_birth j →
                      HasColorAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1)) (η_lev (k + 1) ω)
                        (Set.Ico (a j) (a j + C₁ * (B_lev (k + 1) : ℝ))) (t₁ + C₂ * T_hi_star) blue) ∧
                    (∀ j ω, ω ∉ F₁ j →
                      ω ∉ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁
                        blue (η_lev k) t₁ ∅ (M_tile j) (x₀ j) →
                      ω ∉ E_birth j → ∀ z : ℤ,
                      (η_lev (k + 1) ω z (t₁ + C₂ * T_hi_star)).kind ≠ .vac →
                      (cellBody (B_lev (k + 1)) z ∩ Set.Ico (a j) (a j + C₁ * (B_lev (k + 1) : ℝ))).Nonempty →
                      ((η_lev (k + 1) ω z (t₁ + C₂ * T_hi_star)).age : ℝ) * T_lo_lev (k + 1) ≤
                        C₂ * T_hi_star)) ∧
              -- Base readout from level-1 color control `HasColorAt ... [a_lev 1, b_lev 1) (t_lev 1) blue`:
              (∀ ω, HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                (Set.Ico (a_lev 1) (b_lev 1)) (t_lev 1) blue → F.proj (FH.H.η ω x t) = s) ∧
              -- Deterministic trickle-down cylinder geometry + clean-cylinder `Lemma 21.8` Present Attribution:
              (∀ k : ℕ, 1 ≤ k →
                t_lev k = t_lev (k + 1) + p.T_hi tHi₁ (k + 1) ∧
                intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k) ⊆ Set.Ico (a_lev (k + 1)) (b_lev (k + 1)) ∧
                xLo_td k ≤ xHi_td k ∧ xHi_td k - xLo_td k ≤ cX_td * p.Q k * (B_lev k : ℝ) ∧
                tLo_td k ≤ tHi_td k ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_td k ∧
                tHi_td k - tLo_td k ≤ cT_td * p.U' k * p.T_hi tHi₁ k ∧
                (∀ ω,
                  (¬ ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                    q.1 ∈ Set.Ico (xLo_td k) (xHi_td k) ∧ q.2 ∈ Set.Ioc (tLo_td k) (tHi_td k)) →
                  IsColorControlledAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1))
                    (η_lev (k + 1) ω) (intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k)) (t_lev (k + 1)) →
                  IsColorControlledAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                    (Set.Ico (a_lev k) (b_lev k)) (t_lev (k + 1) + p.T_hi tHi₁ (k + 1)) ∧
                  ∀ s' ∈ controlWindow (W_lev k) (t_lev (k + 1) + p.T_hi tHi₁ (k + 1)), ∀ z : ℤ,
                    η_lev k ω z s' ∉ ColonyCellState.toCellView.vacant →
                    (cellBody (B_lev k) z ∩ Set.Ico (a_lev k) (b_lev k)).Nonempty →
                    ∃ s'' ∈ controlWindow (W_lev (k + 1)) (t_lev (k + 1)), ∃ z' : ℤ,
                      η_lev (k + 1) ω z' s'' ∉ ColonyCellState.toCellView.vacant ∧
                      (cellBody (B_lev (k + 1)) z' ∩ intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k)).Nonempty ∧
                      (η_lev k ω z s').color = (η_lev (k + 1) ω z' s'').color)) ∧
              -- Deterministic top-cone bounding box + clean-cone preservation (Lemma 21.4):
              (∀ n : ℕ, 1 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ t →
                t ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) →
                xLo_top n ≤ xHi_top n ∧
                xHi_top n - xLo_top n ≤ cX_cone * p.U' n * (B_lev n : ℝ) ∧
                tLo_top n ≤ tHi_top n ∧
                (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo_top n ∧
                tHi_top n - tLo_top n ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) ∧
                (∀ ω,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                    (Set.Ico (xLo_top n) (xHi_top n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (xLo_top n) (xHi_top n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) blue →
                  (¬ ∃ q ∈ damageSet (Bad_lev n) (η_lev n ω),
                    q.1 ∈ Set.Ico (xLo_top n) (xHi_top n) ∧ q.2 ∈ Set.Ioc (tLo_top n) (tHi_top n)) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (a_lev n) (b_lev n)) (t_lev n) blue))

/-- **Constructive Reduction `ContinuousGeometricColonyHierarchy → ContinuousColonySelfOrgHierarchy`:**
Discharges EVERY SINGLE `IsGermLevelBlueMod`, `K_td`/`c_td`, `M_n`/`a_n`, and `K_last`/`c_last`
obligation automatically via `inductive_isGermLevelBlueMod_tower`, `trickle_down_damage_trigger_of_lemma_21_8`,
`trickle_cylinder_restor_cover`, `short_cone_base_overlap_cover`, and `short_cone_restor_cover`! -/
noncomputable def ContinuousGeometricColonyHierarchy.toContinuousColonySelfOrgHierarchy
    (G : ContinuousGeometricColonyHierarchy) : ContinuousColonySelfOrgHierarchy :=
  let hTowerAll := inductive_isGermLevelBlueMod_tower (C₁_val := G.C₁) (C₂_val := G.C₂)
    (by linarith [G.hC₁]) (by linarith [G.hC₂]) 2
  { R_min := max G.R_min (Classical.choose hTowerAll)
    tHi₁ := G.tHi₁
    htHi₁ := G.htHi₁
    C₁ := G.C₁
    hC₁ := by linarith [G.hC₁]
    C₂ := G.C₂
    hC₂ := G.hC₂
    C_td := (G.cX_td + 1) * (G.cT_td + 1)
    hC_td := by nlinarith [G.hcX_td, G.hcT_td]
    C_org := G.cX_cone + 2
    hC_org := by linarith [G.hcX_cone]
    C_last := (G.cX_cone + 1) * (4 * G.C₂ + 1)
    hC_last := by nlinarith [G.hcX_cone, G.hC₂]
    build := by
      intro p hp960 hpR hpShift hpcDam hpc0
      have hR_G : G.R_min ≤ p.R := le_trans (le_max_left _ _) hpR
      have hR_0 : Classical.choose hTowerAll ≤ p.R := le_trans (le_max_right _ _) hpR
      obtain ⟨Cap, R₀, F, q, ε_sim, hε_sim, hbuild⟩ := G.build p hp960 hR_G hpShift hpcDam hpc0
      obtain ⟨ε_tower, hε_tower_pos, _, hTower⟩ := (Classical.choose_spec hTowerAll).2 p hR_0 hpShift
      refine ⟨Cap, R₀, F, q, min ε_sim ε_tower, lt_min hε_sim hε_tower_pos, ?_⟩
      intro ε hε_pos hε_le R' hEps s FH hCCA hinit x t ht
      obtain ⟨M_base, P_lev, R_lev, Ut_lev, Wt_lev, Mail_lev, Pkt_lev,
              Bad_lev, B_lev, U_lev, W_lev, T_lo_lev, lam, η_lev, blue,
              a_lev, b_lev, t_lev, R_cone_lev, xLo_td, xHi_td, tLo_td, tHi_td,
              xLo_top, xHi_top, tLo_top, tHi_top,
              hMeas, hStrong, hB_pos, hTlo_pos, hRatio, hU_big, hColonyNeedsU,
              hRestor, hInit, hStepCauses, hRead, hTD, hTop⟩ :=
        hbuild ε hε_pos (le_trans hε_le (min_le_left _ _)) R' hEps s FH hCCA hinit x t ht
      let S_lev : ℕ → Type := fun k =>
        ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k) Color3 (Mail_lev k) (Pkt_lev k)
      let Fk : ℕ → Set FH.H.Ω := fun k =>
        { ω | HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                (Set.Ico (a_lev k) (b_lev k)) (t_lev k) blue }
      have hBlueAll := hTower hε_pos (le_trans hε_le (min_le_right _ _)) hMeas hStrong
        P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev B_lev U_lev W_lev T_lo_lev G.tHi₁ lam blue η_lev
        hB_pos hTlo_pos hRatio hU_big hColonyNeedsU hInit hStepCauses
      refine ⟨S_lev, fun _ => ColonyCellState.toCellView, Bad_lev, B_lev, W_lev,
        fun k => p.T_hi G.tHi₁ k, η_lev, blue, Fk, hRestor, hBlueAll, ?_, ?_, ?_⟩
      · intro ω hne hcol
        exact hne (hRead ω hcol)
      · intro k hk
        obtain ⟨ht_eq, hNbhdSub, hx_le, hx_w, ht_le, htLo, ht_h, hCleanPresent⟩ := hTD k hk
        have hTrig : (Fk (k + 1) \ Fk k) ⊆
            { ω | ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
              q.1 ∈ Set.Ico (xLo_td k) (xHi_td k) ∧ q.2 ∈ Set.Ioc (tLo_td k) (tHi_td k) } := by
          dsimp only [Fk]
          rw [ht_eq]
          exact trickle_down_damage_trigger_of_lemma_21_8 hNbhdSub hCleanPresent
        exact trickle_cylinder_restor_cover p hk (Nat.cast_pos.mpr (hB_pos k hk))
          (p.T_hi_pos (by linarith [G.htHi₁]) k) G.hcX_td G.hcT_td
          hx_le hx_w ht_le htLo ht_h (fun ω hω => hTrig hω)
      · intro n hn hso ht_le
        obtain ⟨hx_le, hx_w, ht_le', htLo, ht_h, hCleanTop⟩ := hTop n hn hso ht_le
        obtain ⟨M_n, a_n, hMn_le, hGlue⟩ :=
          short_cone_base_overlap_cover (V := ColonyCellState.toCellView) p hn (hB_pos n hn)
            G.hC₁ G.hcX_cone hx_le hx_w (W_n := W_lev n) (u := selfOrgTime G.C₂ (p.T_hi G.tHi₁) n)
            (blue := blue)
        refine ⟨M_n, a_n, hMn_le, ?_⟩
        apply short_cone_restor_cover p hn (by linarith [G.htHi₁]) (by linarith [G.hC₂])
          (Nat.cast_pos.mpr (hB_pos n hn)) G.hcX_cone hx_le hx_w ht_le' htLo ht_h
        intro ω ⟨hB_ev, hNotF⟩
        have hAll : ∀ i : Fin M_n,
            IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
              (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) ∧
            HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
              (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) blue :=
          fun i => Set.mem_iInter.mp hB_ev i
        obtain ⟨hGermBase, hColorBase⟩ := hGlue (η_lev n ω) hAll
        by_contra hClean
        exact hNotF (hCleanTop ω hGermBase hColorBase hClean) }

/-- **Theorem 3.2 directly from `ContinuousGeometricColonyHierarchy`!** -/
theorem ContinuousGeometricColonyHierarchy.toTheorem_3_2
    (G : ContinuousGeometricColonyHierarchy) : Theorem_3_2_Stmt :=
  Sec21.theorem_3_2_of_lemma_11_7 G.toContinuousColonySelfOrgHierarchy.toContinuousSelfOrgFamily

/-- **Pure Geometric Discrete-Time Colony Hierarchy (for `Theorem 3.1`, infinite & large-`N` finite space):**
Exact discrete counterpart of `ContinuousGeometricColonyHierarchy`, discharging ALL `IsGermLevelBlueMod`,
`K_td`/`c_td`, `M_n`/`a_n`, `K_last`/`c_last`, AND `K_fin`/`c_fin` obligations automatically via
`inductive_isGermLevelBlueMod_tower`, `exists_fin_selfOrg_level_ge_two`,
`trickle_down_damage_trigger_of_lemma_21_8`, `trickle_cylinder_restor_cover`,
`short_cone_restor_cover`, `short_cone_base_overlap_cover`, `fin_cylinder_restor_cover_ge_two`,
and `fin_cone_base_overlap_cover` — with ZERO `n = 1` tiny-ring caveat! -/
structure DiscreteGeometricColonyHierarchy where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 2 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  cX_td : ℝ
  hcX_td : 0 ≤ cX_td
  cT_td : ℝ
  hcT_td : 0 ≤ cT_td
  cX_cone : ℝ
  hcX_cone : 0 ≤ cX_cone
  cX_fin : ℝ
  hcX_fin : 0 ≤ cX_fin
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
            ∃ (S_base : Type) (M_base : ConstraintMedium S_base) (FH : Sec07.FilteredHistory S_base)
              (π : FH.H.Ω → H.Ω)
              (P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev : ℕ → Type)
              (Bad_lev : ∀ k, Set (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                Color3 (Mail_lev k) (Pkt_lev k)))
              (B_lev U_lev : ℕ → ℕ) (W_lev T_lo_lev : ℕ → ℝ) (lam : ℝ)
              (η_lev : ∀ k, H.Ω → History 0
                (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                  Color3 (Mail_lev k) (Pkt_lev k)))
              (blue : Color3)
              (a_lev b_lev t_lev R_cone_lev : ℕ → ℝ)
              (xLo_td xHi_td tLo_td tHi_td : ℕ → ℝ)
              (xLo_top xHi_top tLo_top tHi_top : ℕ → ℝ)
              (xLo_fin xHi_fin tLo_fin tHi_fin : ℕ → ℝ),
              -- Measure-preserving coupling `π : FH.H.Ω → H.Ω` (e.g. `id` when `FH.H.Ω = H.Ω`):
              (∀ E : Set H.Ω, FH.H.μ (π ⁻¹' E) = H.μ E) ∧
              M_base.EventsMeasurable FH ∧
              M_base.IsStrongTrajectory FH ∧
              (∀ k : ℕ, 1 ≤ k → 0 < B_lev k) ∧
              (∀ k : ℕ, 1 ≤ k → p.B k ≤ (B_lev k : ℝ)) ∧
              (∀ k : ℕ, 1 ≤ k → 0 < T_lo_lev (k + 1)) ∧
              (∀ k : ℕ, 1 ≤ k → p.T_hi tHi₁ (k + 1) ≤ lam * T_lo_lev (k + 1)) ∧
              (∀ k : ℕ, 1 ≤ k → C₂ * lam < (U_lev (k + 1) : ℝ)) ∧
              (∀ k : ℕ, 1 ≤ k →
                ∀ st : ColonyCellState (P_lev (k + 1)) (R_lev (k + 1)) (Ut_lev (k + 1)) (Wt_lev (k + 1))
                  Color3 (Mail_lev (k + 1)) (Pkt_lev (k + 1)),
                  st.kind.isNonGermLive → U_lev (k + 1) ≤ st.age) ∧
              (∀ k : ℕ, 1 ≤ k →
                Sec10.HasRestorationProperty alphaW (B_lev k : ℝ) (p.T_hi tHi₁ k) (p.eps ε k) (Bad_lev k)
                  ⟨H.Ω, H.μ, η_lev k⟩) ∧
              (∀ ω a,
                IsGermLevelAt ColonyCellState.toCellView (B_lev 1) (η_lev 1 ω)
                  (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 ∧
                HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                  (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 blue) ∧
              (∀ k : ℕ, 1 ≤ k →
                let t₁ := selfOrgTime C₂ (p.T_hi tHi₁) k
                let T_hi_star := p.T_hi tHi₁ (k + 1)
                let η_k := fun ω : FH.H.Ω => η_lev k (π ω)
                let η_k1 := fun ω : FH.H.Ω => η_lev (k + 1) (π ω)
                ∀ (n : ℕ) (a : Fin n → ℝ),
                  (∀ i j : Fin n, i ≠ j → 3 * C₁ * (B_lev (k + 1) : ℝ) ≤ |a i - a j|) →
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
                      4 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k) ∧
                    (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁
                        blue η_k t₁ ∅ (M_tile j) (x₀ j) →
                      ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                      (3 * C₁ * p.Q k * sigmaShift p.R k) ^ 2) ∧
                    (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                      thetaShift p.R k) ∧
                    (∀ j ω, ω ∉ F₁ j →
                      (∃ a_bad : ℝ, ∀ i : Fin (M_tile j),
                        ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_k ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)) + C₁ * (B_lev k : ℝ))) t₁ ∧
                           HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_k ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)) + C₁ * (B_lev k : ℝ))) t₁ blue) →
                        Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                (x₀ j + ((i.1 + 1 : ℕ) : ℝ) * (C₁ * (B_lev k : ℝ))) ⊆
                          Set.Ico a_bad (a_bad + 4 * (C₁ * (B_lev k : ℝ)))) →
                      ω ∉ E_birth j →
                      HasColorAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1)) (η_k1 ω)
                        (Set.Ico (a j) (a j + C₁ * (B_lev (k + 1) : ℝ))) (t₁ + C₂ * T_hi_star) blue) ∧
                    (∀ j ω, ω ∉ F₁ j →
                      ω ∉ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁
                        blue η_k t₁ ∅ (M_tile j) (x₀ j) →
                      ω ∉ E_birth j → ∀ z : ℤ,
                      (η_k1 ω z (t₁ + C₂ * T_hi_star)).kind ≠ .vac →
                      (cellBody (B_lev (k + 1)) z ∩ Set.Ico (a j) (a j + C₁ * (B_lev (k + 1) : ℝ))).Nonempty →
                      ((η_k1 ω z (t₁ + C₂ * T_hi_star)).age : ℝ) * T_lo_lev (k + 1) ≤
                        C₂ * T_hi_star)) ∧
              (∀ ω, HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                (Set.Ico (a_lev 1) (b_lev 1)) (t_lev 1) blue → F.proj (H.η ω x t) = s) ∧
              -- Trickle-down cylinder geometry + clean-cylinder `Lemma 21.8` Present Attribution:
              (∀ k : ℕ, 1 ≤ k →
                t_lev k = t_lev (k + 1) + p.T_hi tHi₁ (k + 1) ∧
                intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k) ⊆ Set.Ico (a_lev (k + 1)) (b_lev (k + 1)) ∧
                xLo_td k ≤ xHi_td k ∧ xHi_td k - xLo_td k ≤ cX_td * p.Q k * (B_lev k : ℝ) ∧
                tLo_td k ≤ tHi_td k ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_td k ∧
                tHi_td k - tLo_td k ≤ cT_td * p.U' k * p.T_hi tHi₁ k ∧
                (∀ ω,
                  (¬ ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                    q.1 ∈ Set.Ico (xLo_td k) (xHi_td k) ∧ q.2 ∈ Set.Ioc (tLo_td k) (tHi_td k)) →
                  IsColorControlledAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1))
                    (η_lev (k + 1) ω) (intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k)) (t_lev (k + 1)) →
                  IsColorControlledAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                    (Set.Ico (a_lev k) (b_lev k)) (t_lev (k + 1) + p.T_hi tHi₁ (k + 1)) ∧
                  ∀ s' ∈ controlWindow (W_lev k) (t_lev (k + 1) + p.T_hi tHi₁ (k + 1)), ∀ z : ℤ,
                    η_lev k ω z s' ∉ ColonyCellState.toCellView.vacant →
                    (cellBody (B_lev k) z ∩ Set.Ico (a_lev k) (b_lev k)).Nonempty →
                    ∃ s'' ∈ controlWindow (W_lev (k + 1)) (t_lev (k + 1)), ∃ z' : ℤ,
                      η_lev (k + 1) ω z' s'' ∉ ColonyCellState.toCellView.vacant ∧
                      (cellBody (B_lev (k + 1)) z' ∩ intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k)).Nonempty ∧
                      (η_lev k ω z s').color = (η_lev (k + 1) ω z' s'').color)) ∧
              -- Short-horizon cone bounding box + clean-cone preservation:
              (∀ n : ℕ, 1 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (t : ℝ) →
                (t : ℝ) ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) →
                xLo_top n ≤ xHi_top n ∧
                xHi_top n - xLo_top n ≤ cX_cone * p.U' n * (B_lev n : ℝ) ∧
                tLo_top n ≤ tHi_top n ∧
                (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo_top n ∧
                tHi_top n - tLo_top n ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) ∧
                (∀ ω,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                    (Set.Ico (xLo_top n) (xHi_top n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (xLo_top n) (xHi_top n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) blue →
                  (¬ ∃ q ∈ damageSet (Bad_lev n) (η_lev n ω),
                    q.1 ∈ Set.Ico (xLo_top n) (xHi_top n) ∧ q.2 ∈ Set.Ioc (tLo_top n) (tHi_top n)) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (a_lev n) (b_lev n)) (t_lev n) blue)) ∧
              -- Finite-ring cylinder bounding box (`2 ≤ n`!) + clean-cylinder preservation:
              (∀ n : ℕ, 2 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (t : ℝ) →
                N ≠ 0 → (N : ℝ) < 5 * p.B (n + 1) →
                xLo_fin n ≤ xHi_fin n ∧
                xHi_fin n - xLo_fin n ≤ cX_fin * (N : ℝ) ∧
                tLo_fin n ≤ tHi_fin n ∧
                (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo_fin n ∧
                tHi_fin n - tLo_fin n ≤ (t : ℝ) ∧
                (∀ ω,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                    (Set.Ico (xLo_fin n) (xHi_fin n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (xLo_fin n) (xHi_fin n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) blue →
                  (¬ ∃ q ∈ damageSet (Bad_lev n) (η_lev n ω),
                    q.1 ∈ Set.Ico (xLo_fin n) (xHi_fin n) ∧ q.2 ∈ Set.Ioc (tLo_fin n) (tHi_fin n)) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (a_lev n) (b_lev n)) (t_lev n) blue))

/-- **Constructive Reduction `DiscreteGeometricColonyHierarchy → Sec21.Lemma_11_7_SelfOrgFamily`:**
Uses `exists_fin_selfOrg_level_ge_two` + `inductive_isGermLevelBlueMod_tower` +
`trickle_down_damage_trigger_of_lemma_21_8` + all deterministic grid coverings to discharge EVERY
probability, cone-cover, and horizon obligation of `Sec21.Lemma_11_7_SelfOrgFamily` automatically! -/
noncomputable def DiscreteGeometricColonyHierarchy.toSelfOrgFamily
    (G : DiscreteGeometricColonyHierarchy) : Sec21.Lemma_11_7_SelfOrgFamily :=
  let hTowerAll := inductive_isGermLevelBlueMod_tower (C₁_val := G.C₁) (C₂_val := G.C₂)
    (by linarith [G.hC₁]) (by linarith [G.hC₂]) 2
  { R_min := max G.R_min (Classical.choose hTowerAll)
    tHi₁ := G.tHi₁
    htHi₁ := G.htHi₁
    C_td := (G.cX_td + 1) * (G.cT_td + 1)
    hC_td := by nlinarith [G.hcX_td, G.hcT_td]
    C_org := max (G.cX_cone + 2) (5 * G.cX_fin + 2)
    hC_org := le_trans (by linarith [G.hcX_cone]) (le_max_left _ _)
    C_last := (G.cX_cone + 1) * (4 * G.C₂ + 1)
    hC_last := by nlinarith [G.hcX_cone, G.hC₂]
    C_fin := 10 * G.cX_fin + 2
    hC_fin := by linarith [G.hcX_fin]
    C_time := 2 * G.C₂
    hC_time := by linarith [G.hC₂]
    build := by
      intro p hp960 hpR hpShift hpcDam hpc0
      have hR_G : G.R_min ≤ p.R := le_trans (le_max_left _ _) hpR
      have hR_0 : Classical.choose hTowerAll ≤ p.R := le_trans (le_max_right _ _) hpR
      obtain ⟨Cap, P₀, F, q, ε_sim, hε_sim, hbuild⟩ := G.build p hp960 hR_G hpShift hpcDam hpc0
      obtain ⟨ε_tower, hε_tower_pos, _, hTower⟩ := (Classical.choose_spec hTowerAll).2 p hR_0 hpShift
      refine ⟨Cap, P₀, F, q, min ε_sim ε_tower, lt_min hε_sim hε_tower_pos, ?_⟩
      intro N ε hε_pos hε_le P hTV s H hPCA hinit x t
      obtain ⟨S_base, M_base, FH, π, P_lev, R_lev, Ut_lev, Wt_lev, Mail_lev, Pkt_lev,
              Bad_lev, B_lev, U_lev, W_lev, T_lo_lev, lam, η_lev, blue,
              a_lev, b_lev, t_lev, R_cone_lev, xLo_td, xHi_td, tLo_td, tHi_td,
              xLo_top, xHi_top, tLo_top, tHi_top, xLo_fin, xHi_fin, tLo_fin, tHi_fin,
              hμ_eq, hMeas, hStrong, hB_pos, hB_ge, hTlo_pos, hRatio, hU_big, hColonyNeedsU,
              hRestor, hInit, hStepCauses, hRead, hTD, hTop, hFin⟩ :=
        hbuild N ε hε_pos (le_trans hε_le (min_le_left _ _)) P hTV s H hPCA hinit x t
      -- Transport `IsGermLevelBlueMod` from `FH.H.μ` to `H.μ` via `π` + `hμ_eq`:
      have hBlueFH := hTower hε_pos (le_trans hε_le (min_le_right _ _)) hMeas hStrong
        P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev B_lev U_lev W_lev T_lo_lev G.tHi₁ lam blue
        (fun k ω => η_lev k (π ω))
        hB_pos hTlo_pos hRatio hU_big hColonyNeedsU (fun ω a => hInit (π ω) a) hStepCauses
      have hBlueH : ∀ k : ℕ, 1 ≤ k →
          IsGermLevelBlueMod H.μ ColonyCellState.toCellView (B_lev k) (W_lev k) G.C₁
            (sigmaShift p.R k) blue (η_lev k) Set.univ (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) ∅ := by
        intro k hk m a ha_sub ha_sep
        have h1 := hBlueFH k hk m a ha_sub ha_sep
        have hEqSet : (π ⁻¹' ((∅ : Set H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_lev k ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) blue) })) =
          ((∅ : Set FH.H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_lev k (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) blue) }) := by
          ext ω; simp
        rw [← hμ_eq, hEqSet]
        exact h1
      let Fk : ℕ → Set H.Ω := fun k =>
        { ω | HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                (Set.Ico (a_lev k) (b_lev k)) (t_lev k) blue }
      -- Choose level `n ≥ 1` with `2 ≤ n` guaranteed in the finite-ring branch!
      obtain ⟨n, hn1, hn_so, hn_branch⟩ :=
        exists_fin_selfOrg_level_ge_two p G.hC₂ G.htHi₁ N (Nat.cast_nonneg t)
      have hTD_prob : ∀ k ∈ Finset.Ico 1 n,
          (H.μ (Fk (k + 1) \ Fk k)).toReal ≤ ((G.cX_td + 1) * (G.cT_td + 1)) * p.eps'' ε k := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        obtain ⟨ht_eq, hNbhdSub, hx_le, hx_w, ht_le, htLo, ht_h, hCleanPresent⟩ := hTD k hk1
        have hTrig : (Fk (k + 1) \ Fk k) ⊆
            { ω | ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
              q.1 ∈ Set.Ico (xLo_td k) (xHi_td k) ∧ q.2 ∈ Set.Ioc (tLo_td k) (tHi_td k) } := by
          dsimp only [Fk]; rw [ht_eq]
          exact trickle_down_damage_trigger_of_lemma_21_8 hNbhdSub hCleanPresent
        obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ :=
          trickle_cylinder_restor_cover p hk1 (Nat.cast_pos.mpr (hB_pos k hk1))
            (p.T_hi_pos (by linarith [G.htHi₁]) k) G.hcX_td G.hcT_td
            hx_le hx_w ht_le htLo ht_h (fun ω hω => hTrig hω)
        exact trickle_prob_le_of_restorCover p hε_pos.le (hRestor k hk1) c_td hc_t hK_le hcov
      have hReadSub : { ω | F.proj (H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ := fun ω hne hcol => hne (hRead ω hcol)
      rcases hn_branch with ht_le | ⟨hn2, hN0, hNB⟩
      · -- Short-horizon / infinite-space branch
        obtain ⟨hx_le, hx_w, ht_le', htLo, ht_h, hCleanTop⟩ := hTop n hn1 hn_so ht_le
        obtain ⟨M_n, a_n, hMn_le, hGlue⟩ :=
          short_cone_base_overlap_cover (V := ColonyCellState.toCellView) p hn1 (hB_pos n hn1)
            G.hC₁ G.hcX_cone hx_le hx_w (W_n := W_lev n) (u := selfOrgTime G.C₂ (p.T_hi G.tHi₁) n)
            (blue := blue)
        let B_ev : Set H.Ω := ⋂ i : Fin M_n,
          { ω | IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) ∧
                HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) blue }
        have hMn_org : (M_n : ℝ) ≤ max (G.cX_cone + 2) (5 * G.cX_fin + 2) * p.U' n :=
          hMn_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p.U'_pos hn1).le)
        have hOrg := selfOrg_cone_prob_le_of_isGermLevelBlueMod H.μ (sigmaShift_pos p.R n).le
          (hBlueH n hn1) a_n hMn_org
        obtain ⟨K_last, c_last, hK_last, hc_last, hcov_last⟩ :=
          short_cone_restor_cover p hn1 (by linarith [G.htHi₁]) (by linarith [G.hC₂])
            (Nat.cast_pos.mpr (hB_pos n hn1)) G.hcX_cone hx_le hx_w ht_le' htLo ht_h
            (Bad := Bad_lev n) (η := η_lev n) (Bad_ev := B_ev \ Fk n) (fun ω ⟨hB_ev, hNotF⟩ => by
              obtain ⟨hGermBase, hColorBase⟩ := hGlue (η_lev n ω) (fun i => Set.mem_iInter.mp hB_ev i)
              by_contra hClean
              exact hNotF (hCleanTop ω hGermBase hColorBase hClean))
        exact ⟨n, Fk, B_ev, hn1, hReadSub, hTD_prob, hOrg,
          Or.inl ⟨ht_le, topCone_prob_le_of_restorCover p hε_pos.le (hRestor n hn1)
            c_last hc_last hK_last hcov_last⟩⟩
      · -- Finite-ring branch (`2 ≤ n` guaranteed!)
        obtain ⟨hx_le, hx_w, ht_le', htLo, ht_h, hCleanFin⟩ := hFin n hn2 hn_so hN0 hNB
        obtain ⟨M_n, a_n, hMn_le, hGlue⟩ :=
          fin_cone_base_overlap_cover (V := ColonyCellState.toCellView) p hn1 (hB_ge n hn1) hNB
            G.hC₁ G.hcX_fin hx_le hx_w (W_n := W_lev n) (u := selfOrgTime G.C₂ (p.T_hi G.tHi₁) n)
            (blue := blue)
        let B_ev : Set H.Ω := ⋂ i : Fin M_n,
          { ω | IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) ∧
                HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) blue }
        have hMn_org : (M_n : ℝ) ≤ max (G.cX_cone + 2) (5 * G.cX_fin + 2) * p.U' n :=
          hMn_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (p.U'_pos hn1).le)
        have hOrg := selfOrg_cone_prob_le_of_isGermLevelBlueMod H.μ (sigmaShift_pos p.R n).le
          (hBlueH n hn1) a_n hMn_org
        obtain ⟨K_fin, c_fin, hK_fin, hc_fin, hcov_fin⟩ :=
          fin_cylinder_restor_cover_ge_two p hn2 G.hC₂ G.htHi₁ hn_so hNB (hB_ge n hn1)
            G.hcX_fin hx_le hx_w ht_le' htLo ht_h
            (Bad := Bad_lev n) (η := η_lev n) (Bad_ev := B_ev \ Fk n) (fun ω ⟨hB_ev, hNotF⟩ => by
              obtain ⟨hGermBase, hColorBase⟩ := hGlue (η_lev n ω) (fun i => Set.mem_iInter.mp hB_ev i)
              by_contra hClean
              exact hNotF (hCleanFin ω hGermBase hColorBase hClean))
        exact ⟨n, Fk, B_ev, hn1, hReadSub, hTD_prob, hOrg,
          Or.inr ⟨hN0, hNB, finCone_prob_le_of_restorCover p hε_pos.le (hRestor n hn1)
            c_fin hc_fin hK_fin hcov_fin⟩⟩ }

/-- **Theorem 3.1 (infinite space `ℤ` & large-`N` finite rings) directly from `DiscreteGeometricColonyHierarchy`!** -/
theorem DiscreteGeometricColonyHierarchy.toTheorem_3_1
    (G : DiscreteGeometricColonyHierarchy) :
    Theorem_3_1_InfStmt ∧ Theorem_3_1_FinStmtLarge :=
  ⟨Sec21.theorem_3_1_inf_of_lemma_11_7 G.toSelfOrgFamily,
   Sec21.theorem_3_1_fin_large_of_lemma_11_7 G.toSelfOrgFamily⟩

/-- **Unified Export for Theorems 3.1 & 3.2 from Pure Geometric Colony Hierarchies:**
All inductive `IsGermLevelBlueMod` lifting, `Lemma 21.8` color trickle-down triggers, overlapping
cone-base interval gluings, finite/infinite level selection (`2 ≤ n` in finite rings), and explicit
space-time restoration grid coverings are discharged constructively — leaving ONLY the concrete
`Sec09`-compiled self-simulating colony hierarchy! -/
theorem theorem_3_1_3_2_of_geometricHierarchies
    (D : DiscreteGeometricColonyHierarchy)
    (C : ContinuousGeometricColonyHierarchy) :
    Theorem_3_1_InfStmt ∧ Theorem_3_1_FinStmtLarge ∧ Theorem_3_2_Stmt :=
  ⟨D.toTheorem_3_1.1, D.toTheorem_3_1.2, C.toTheorem_3_2⟩

end Lemma21_8AndReductions

end Gacs.Sec21.ConeCover
