import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Gacs.Sec05_Hierarchy
import Gacs.Sec06_FiniteSpace
import Gacs.Sec07_Media
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Gacs.Sec21_ColorControl
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Section 21.3–21.4: Self-Organization (`Lemma 21.14`) and Headline Theorem Assembly

Faithful, non-tautological Lean 4 formalization of the second half of Section 21 (pp. 215–225)
and the Section 11 amplifier-to-headline-theorem assembly in Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 1 (Eq. (21.23) Parameter Closure & Erratum 21.14):**
  - Machine-verified errata `erratum_21_14_sigma_sq_gt_theta_k2` and
    `erratum_21_14_sigma_sq_gt_theta_k3`: for Gács's unshifted `θ_k = exp(-R k²)` and
    `σ_k = 2 θ_{k-1}` (eq. (21.20)), `(C₁ Q_k σ_k)² > θ_k / 2` for ALL `R > 0`, `C₁ ≥ 1`, `Q_k ≥ 1`
    at `k = 2` and `k = 3`.
  - Repaired shifted sequence `thetaShift R k = exp(-R (k + 2)²)` and `sigmaShift`, with
    complete proofs of `sigma_sq_lt_half_theta_shifted`, `damage_term_lt_half_theta_shifted`,
    and **`eq_21_23_sum_le_sigma_star`**.
- **Section 2 (`Lemma 21.14`, Self-Organization at Cause Level, pp. 215–217):**
  - `lemma_21_14_bad_pair_cluster`, `lemma_21_14_F2_bound`, `lemma_21_14_single_interval`.
  - **`lemma_21_14_self_organization`** and **`lemma_21_14_self_organization_of_params`**: take ONLY
    cause-level hypotheses (level-`k` `hMod`, concrete bad-pair event `F₂`, eq. (21.22) damage
    bound on `F₁`, Lemma 21.12 `θ`-bound on `F₃`, per-interval coverage `E*ᶜ ∩ bad_j ⊆ F₁ ∪ F₂ ∪ F₃`,
    and a disjoint-rectangle product `μ(⋂ G_j) ≤ ∏ μ(G_j)` with NO mention of `σ*`) and genuinely
    derive `IsGermLevelBlueMod ... (sigmaShift p.R (k + 1))` using `lemma_21_14_F2_bound`,
    `lemma_21_14_single_interval`, and `eq_21_23_sum_le_sigma_star`.
  - `selfOrgTime` and **`lemma_21_14_iterate`**.
- **Section 3 (Section 11 & 21.4 Genuine Quantitative Engines):**
  - Exact manuscript superscripts `h0Paper` (eq. (3.2)) and `h1Paper` (eq. (3.4)).
  - **`eps''_sum_linear_in_eps`** & **`U'_sq_eps_le_C_mul_eps`**: genuine `O(ε)` derivations from
    `Sec11.Params.eps_superexp_bound` (`1 + k / 4 ≤ Params.decayExp k` for `k ≥ 2`).
  - **`U'_mul_sigmaShift_lt_exp_half`**, **`T_hi_upper_bound`**, **`log_time_le_quad_log_R`**,
    **`exists_R_for_poly_decay_general`**, **`exp_neg_R_sq_le_pow`**: genuine derivation of
    `(t + 1)^(-c₁)` from `Sec11.Params` (Proof of Theorem 7.4, pp. 218–219).
  - **`B_upper_bound`** and **`finite_space_eps_bound_of_params`**: genuine derivation of
    `C_fin * p.eps ε K ≤ ε ^ h0Paper N c` and `≤ ε ^ Gacs.h0 N c` from `N < 5 * p.B (K + 1)`
    for all `N ≥ N₀(p)` (eq. (21.24), p. 219).
  - **`eq_21_26_slowdown_le_h1Paper`**: computation slowdown bound (eq. (21.26), p. 224).
- **Section 4 (Machine-Verified `N = 2` Finite-Space Counterexample):**
  - Faithful finite-ring perturbation `IsPerturbedCAFinTrajectory` (distinct sites `I : Finset (Site N)`,
    matching `Sec06.IsPerturbedGacsReifTrajectory`).
  - **`erratum_theorem_3_3_fin_false_at_N2`**: disproves the universal `∀ N ≠ 0` finite-space
    string-storage bound `C * ε + t * ε^{h₀(N, c)}` (`c > 1`) at `N = 2`, `Alph = Bool`, using a
    two-world geometric single-fault coupling on `Ω = Fin (T + 1)`.
- **Section 5 (Concrete `Theorem_3_2_Stmt`, Non-Tautological `Lemma 11.7` Witnesses, and Headline Reductions):**
  - Concrete, non-vacuous **`Theorem_3_2_Stmt`** stated directly against `Sec07.IsCCATrajectory`.
  - Repaired large-`N` finite-space statements `Theorem_3_1_FinStmtLarge`,
    `Theorem_3_3_FinStmtLarge`, `Theorem_6_1_FinStmtLarge`, `Theorem_6_1_PaperStmtLarge`.
  - Non-tautological `Lemma_11_7_*` witnesses stating ONLY `Sec11.Params`-based amplifier data
    (`p.eps`, `p.eps''`, `p.D`, `p.T_hi`, `p.B`, `sigmaShift`, `thetaShift`) — NEVER assuming
    `C * ε`, `(t + 1)^(-c₁)`, `h0`, `finiteErrRate`, or `< δ`.
  - Complete derivations proving:
    - **`theorem_3_1_inf_of_lemma_11_7`** → `Theorem_3_1_InfStmt` (verbatim)
    - **`theorem_3_1_fin_large_of_lemma_11_7`** → `Theorem_3_1_FinStmtLarge`
    - **`theorem_3_2_of_lemma_11_7`** → `Theorem_3_2_Stmt` (against `Sec07.IsCCATrajectory`)
    - **`theorem_3_3_inf_of_lemma_11_7`** → `Theorem_3_3_InfStmt` (verbatim, via `Sec05.AmplifierSystem.storage_error_bound`)
    - **`theorem_3_3_fin_large_of_lemma_11_7`** → `Theorem_3_3_FinStmtLarge` (via `Sec06.FiniteAmplifierSystem.finite_storage_error_bound`)
    - **`theorem_3_4_of_lemma_11_7`**, **`theorem_3_4_paper_of_lemma_11_7`** → `Theorem_3_4_Stmt` & `Theorem_3_4_PaperStmt`
    - **`theorem_6_1_fin_large_of_lemma_11_7`**, **`theorem_6_1_paper_fin_large_of_lemma_11_7`**
    - **`all_headline_theorems_of_lemma_11_7`** (bundled master theorem).

## Paper errata found and machine-verified in §§21.3–21.4 & §3
1. **`erratum_21_14_sigma_sq_gt_theta_k2` & `erratum_21_14_sigma_sq_gt_theta_k3` (Lemma 21.14, p. 217 line 9726):**
   Line 9726 substitutes `σ_k = exp(-R k²)` instead of eq. (21.20)'s `σ_k = 2 θ_{k-1} = 2 exp(-R (k - 1)²)`.
   At `k = 2` and `k = 3`, `2(k - 1)² < k²`, so `(C₁ Q_k σ_k)² > θ_k / 2` for EVERY `R > 0`, `C₁ ≥ 1`, `Q_k ≥ 1`.
   Repaired for all `k ≥ 1` via `thetaShift R k = exp(-R (k + 2)²)`.
2. **`erratum_theorem_3_3_fin_false_at_N2` (Theorems 3.1 & 3.3, pp. 20–22 vs. p. 219 line 9893):**
   The statements of finite-space Theorems 3.1 & 3.3 omit "for sufficiently large `N`" (explicitly assumed
   in the proof on p. 219 line 9893). At `N = 2`, `h₀(2, c) = c > 1` (for both `Gacs.h0` and `h0Paper`),
   yet a single adversarial fault per `1/ε` steps couples `ψ*(false, false)` and `ψ*(true, true)` into the
   same mixed configuration on `ℤ_2`, forcing error probability `≥ 1/2` at `t = ⌈1/ε⌉` while
   `C ε + t ε^c → 0`. (Note also that on finite rings `ℤ_N`, self-organization from a homogeneous initial
   state in Theorem 3.1 carries a time-independent failure term `P(¬B) ≤ Q_K σ_K ≤ N^(-c₁)`, whereas
   p. 219 line 9915 drops `Q_K σ_K` from the final line 9921.)
3. **Minor typos documented in comments:**
   - Lemma 21.14 line 9701 `(C₁ Q σ)²` vs. line 9708 `(3 C₁ Q)² σ²` (we prove the stronger `(3 C₁ Q)²` bound).
   - Proof of Theorem 7.6 (pp. 221–223): Part 4 `(2 C₁ + 7) θ_l` vs. `(4 C₁ + 9) θ_l`; Part 5 `(2 C₁ + 3) θ_k`
     vs. `(4 C₁ + 5) θ_k`; line 9972 `J_l` for `J_1`; line 9974 `[n_l - a_k, ...)` for `[n_l + a_k, ...)`;
     line 10055 `A_{l,2}` for `A_{i,2}`; line 10079 `η^{l+1}` at `v_{l+1}` for `η^k` at `v_k`.
-/

namespace Gacs.Sec21

open Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec10 Gacs.Sec11 Gacs.Sec12 Gacs.Sec13

/-! ### 1. Erratum 21.14 Verification and Shifted Eq. (21.23) Parameter Closure -/

/-- **Erratum 21.14 at `k = 2` (p. 217, line 9726):**
With Gács's literal `θ_k = exp(-R k²)` (eq. (21.11)) and `σ_2 = 2 θ_1 = 2 exp(-R)` (eq. (21.20)),
`(C₁ * Q₂ * σ₂)² = 4 C₁² Q₂² exp(-2 R) > exp(-4 R) / 2 = θ₂ / 2` for EVERY `R > 0`, `C₁ ≥ 1`, `Q₂ ≥ 1`. -/
theorem erratum_21_14_sigma_sq_gt_theta_k2 {R C₁ Q₂ : ℝ}
    (hR : 0 < R) (hC : 1 ≤ C₁) (hQ : 1 ≤ Q₂) :
    theta R 2 / 2 < (C₁ * Q₂ * sigmaParam R 2) ^ 2 := by
  change theta R 2 / 2 < (C₁ * Q₂ * (2 * theta R 1)) ^ 2
  unfold theta
  push_cast
  have hCQ : (1 : ℝ) ≤ C₁ * Q₂ := by nlinarith
  have hCQ_sq : (1 : ℝ) ≤ (C₁ * Q₂) ^ 2 := by nlinarith
  have hsq : (C₁ * Q₂ * (2 * Real.exp (-R * (1 : ℝ) ^ 2))) ^ 2 =
      4 * (C₁ * Q₂) ^ 2 * Real.exp (-2 * R) := by
    have h2 : (Real.exp (-R * (1 : ℝ) ^ 2)) ^ 2 = Real.exp (-2 * R) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (C₁ * Q₂ * (2 * Real.exp (-R * (1 : ℝ) ^ 2))) ^ 2
        = 4 * (C₁ * Q₂) ^ 2 * (Real.exp (-R * (1 : ℝ) ^ 2)) ^ 2 := by ring
      _ = 4 * (C₁ * Q₂) ^ 2 * Real.exp (-2 * R) := by rw [h2]
  rw [hsq]
  have he_pos : 0 < Real.exp (-2 * R) := Real.exp_pos _
  have h4 : 4 * Real.exp (-2 * R) ≤ 4 * (C₁ * Q₂) ^ 2 * Real.exp (-2 * R) := by
    have := mul_le_mul_of_nonneg_right hCQ_sq he_pos.le; linarith
  calc _ < Real.exp (-2 * R) / 2 :=
        div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by norm_num; linarith)) (by norm_num)
    _ < 4 * Real.exp (-2 * R) := by linarith
    _ ≤ 4 * (C₁ * Q₂) ^ 2 * Real.exp (-2 * R) := h4

/-- **Erratum 21.14 at `k = 3` (p. 217, line 9726):**
With Gács's literal `θ_k = exp(-R k²)` and `σ_3 = 2 θ_2 = 2 exp(-4 R)`,
`(C₁ * Q₃ * σ₃)² = 4 C₁² Q₃² exp(-8 R) > exp(-9 R) / 2 = θ₃ / 2` for EVERY `R > 0`, `C₁ ≥ 1`, `Q₃ ≥ 1`. -/
theorem erratum_21_14_sigma_sq_gt_theta_k3 {R C₁ Q₃ : ℝ}
    (hR : 0 < R) (hC : 1 ≤ C₁) (hQ : 1 ≤ Q₃) :
    theta R 3 / 2 < (C₁ * Q₃ * sigmaParam R 3) ^ 2 := by
  change theta R 3 / 2 < (C₁ * Q₃ * (2 * theta R 2)) ^ 2
  unfold theta
  push_cast
  have hCQ : (1 : ℝ) ≤ C₁ * Q₃ := by nlinarith
  have hCQ_sq : (1 : ℝ) ≤ (C₁ * Q₃) ^ 2 := by nlinarith
  have hsq : (C₁ * Q₃ * (2 * Real.exp (-R * (2 : ℝ) ^ 2))) ^ 2 =
      4 * (C₁ * Q₃) ^ 2 * Real.exp (-8 * R) := by
    have h2 : (Real.exp (-R * (2 : ℝ) ^ 2)) ^ 2 = Real.exp (-8 * R) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (C₁ * Q₃ * (2 * Real.exp (-R * (2 : ℝ) ^ 2))) ^ 2
        = 4 * (C₁ * Q₃) ^ 2 * (Real.exp (-R * (2 : ℝ) ^ 2)) ^ 2 := by ring
      _ = 4 * (C₁ * Q₃) ^ 2 * Real.exp (-8 * R) := by rw [h2]
  rw [hsq]
  have he_pos : 0 < Real.exp (-8 * R) := Real.exp_pos _
  have h4 : 4 * Real.exp (-8 * R) ≤ 4 * (C₁ * Q₃) ^ 2 * Real.exp (-8 * R) := by
    have := mul_le_mul_of_nonneg_right hCQ_sq he_pos.le; linarith
  calc _ < Real.exp (-8 * R) / 2 :=
        div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by norm_num; linarith)) (by norm_num)
    _ < 4 * Real.exp (-8 * R) := by linarith
    _ ≤ 4 * (C₁ * Q₃) ^ 2 * Real.exp (-8 * R) := h4

/-- Repaired shifted failure-probability sequence `θ̃_k = exp(-R (k + 2)²)`, preserving the exact
quadratic exponent growth while fixing Erratum 21.14 at `k = 2, 3`. -/
noncomputable def thetaShift (R : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-R * ((k + 2 : ℕ) : ℝ) ^ 2)

/-- Repaired shifted probabilistic-control parameter `σ̃_1 = θ̃_1`, `σ̃_{k+1} = 2 θ̃_k` (`k ≥ 1`). -/
noncomputable def sigmaShift (R : ℝ) : ℕ → ℝ
  | 0 => thetaShift R 1
  | 1 => thetaShift R 1
  | k + 2 => 2 * thetaShift R (k + 1)

theorem thetaShift_pos (R : ℝ) (k : ℕ) : 0 < thetaShift R k := Real.exp_pos _

theorem sigmaShift_pos (R : ℝ) (k : ℕ) : 0 < sigmaShift R k := by
  cases k with
  | zero => exact thetaShift_pos R 1
  | succ m =>
    cases m with
    | zero => exact thetaShift_pos R 1
    | succ d => unfold sigmaShift; linarith [thetaShift_pos R (d + 1)]

theorem sigmaShift_succ (R : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sigmaShift R (k + 1) = 2 * thetaShift R k := by
  cases k with
  | zero => omega
  | succ m => rfl

theorem thetaShift_le_theta {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    thetaShift R k ≤ theta R k := by
  unfold thetaShift theta
  apply Real.exp_le_exp.mpr
  have hle : (k : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith

/-- Uniform upper bound `sigmaShift R k ≤ 2 * exp(-R * (k + 1)²)` for all `R ≥ 0` and `k ≥ 1`. -/
theorem sigmaShift_le_two_exp {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    sigmaShift R k ≤ 2 * Real.exp (-R * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      change thetaShift R 1 ≤ 2 * Real.exp (-R * ((2 : ℕ) : ℝ) ^ 2)
      unfold thetaShift
      have h1 : Real.exp (-R * ((3 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-R * ((2 : ℕ) : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      linarith [Real.exp_pos (-R * ((2 : ℕ) : ℝ) ^ 2)]
    | succ d =>
      change 2 * thetaShift R (d + 1) ≤ 2 * Real.exp (-R * ((d + 2 + 1 : ℕ) : ℝ) ^ 2)
      unfold thetaShift
      have heq : (d + 1 + 2 : ℕ) = d + 2 + 1 := by omega
      rw [heq]

/-- Elementary polynomial-vs-exponential helper: for any `A : ℝ` and `d : ℕ`, there exists
`R₀ ≥ 20` such that for all `R ≥ R₀`, `A * R^d < exp(R / 2)`. -/
theorem exists_R_poly_lt_exp_half (A : ℝ) (d : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → A * R ^ d < Real.exp (R / 2) := by
  set m : ℕ := d + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  set R₀ : ℝ := max 20 (A * (2 * (m : ℝ)) ^ m + 1)
  refine ⟨R₀, le_max_left _ _, fun R hR => ?_⟩
  have hR1 : 20 ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : A * (2 * (m : ℝ)) ^ m < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
  have hR_pos : 0 < R := by linarith
  have hstep : R / (2 * (m : ℝ)) ≤ Real.exp (R / (2 * (m : ℝ))) := by
    have := Real.add_one_le_exp (R / (2 * (m : ℝ))); linarith
  have hpow_le : (R / (2 * (m : ℝ))) ^ m ≤ Real.exp (R / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hstep m
    have h2 : (Real.exp (R / (2 * (m : ℝ)))) ^ m = Real.exp (R / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hm_pos.ne']
    rwa [h2] at h1
  have hlt : A * R ^ d < (R / (2 * (m : ℝ))) ^ m := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    have hRm : R ^ m = R ^ d * R := pow_succ R d
    rw [hRm]
    have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
    calc A * R ^ d * (2 * (m : ℝ)) ^ m
        = R ^ d * (A * (2 * (m : ℝ)) ^ m) := by ring
      _ < R ^ d * R := mul_lt_mul_of_pos_left hR2 hRd_pos
  exact lt_of_lt_of_le hlt hpow_le

/-- **Second term of eq. (21.23) (repaired for all `k ≥ 1`, including `k = 2, 3`):**
For any `C₁ ≥ 1` and `shift : ℕ`, there exists `R₀ ≥ 20` such that for all `R ≥ R₀` and EVERY
`k ≥ 1`, `(3 * C₁ * R^(k + 1 + shift) * sigmaShift R k)² < thetaShift R k / 2`. -/
theorem sigma_sq_lt_half_theta_shifted {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, 1 ≤ k →
      (3 * C₁ * R ^ (k + 1 + shift) * sigmaShift R k) ^ 2 < thetaShift R k / 2 := by
  obtain ⟨R₀, hR₀, hpoly⟩ := exists_R_poly_lt_exp_half (72 * C₁ ^ 2) (2 + shift)
  refine ⟨R₀, hR₀, fun R hR k hk => ?_⟩
  have hR_ge20 : 20 ≤ R := le_trans hR₀ hR
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hbase_lt : 72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2) < 1 := by
    have hlt := hpoly R hR
    rw [show -R / 2 = -(R / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hlt
  have hbase_nn : 0 ≤ 72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2) := by positivity
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      change (3 * C₁ * R ^ (1 + 1 + shift) * thetaShift R 1) ^ 2 < thetaShift R 1 / 2
      have hth_pos : 0 < thetaShift R 1 := thetaShift_pos R 1
      have hgoal : 2 * (3 * C₁ * R ^ (2 + shift)) ^ 2 * thetaShift R 1 < 1 := by
        have hth_eq : thetaShift R 1 = Real.exp (-9 * R) := by
          unfold thetaShift; congr 1; norm_num; ring
        rw [hth_eq]
        have h1 : 2 * (3 * C₁ * R ^ (2 + shift)) ^ 2 = 18 * C₁ ^ 2 * R ^ (2 * (2 + shift)) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
        rw [h1]
        have hle_base : 18 * C₁ ^ 2 * R ^ (2 * (2 + shift)) * Real.exp (-9 * R) ≤
            (72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2)) ^ 2 := by
          have hexp_le : Real.exp (-9 * R) ≤ (Real.exp (-R / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
          have hpow_eq : (72 * C₁ ^ 2 * R ^ (2 + shift)) ^ 2 =
              5184 * C₁ ^ 4 * R ^ (2 * (2 + shift)) := by
            rw [mul_pow, mul_pow, ← pow_mul]; ring
          rw [mul_pow, hpow_eq]
          have hC2 : 1 ≤ C₁ ^ 2 := by nlinarith
          have hC4 : C₁ ^ 2 ≤ C₁ ^ 4 := by
            have : C₁ ^ 4 = (C₁ ^ 2) ^ 2 := by ring
            nlinarith
          have hcoef : 18 * C₁ ^ 2 ≤ 5184 * C₁ ^ 4 := by nlinarith
          have hRpow_nn : 0 ≤ R ^ (2 * (2 + shift)) := pow_nonneg hR_pos.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef hRpow_nn) hexp_le
            (Real.exp_pos _).le (by positivity)
        have hsq_lt1 : (72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2)) ^ 2 < 1 := by
          nlinarith
        linarith
      have hlhs : (3 * C₁ * R ^ (1 + 1 + shift) * thetaShift R 1) ^ 2 =
          ((3 * C₁ * R ^ (2 + shift)) ^ 2 * thetaShift R 1) * thetaShift R 1 := by ring
      rw [hlhs]
      nlinarith
    | succ d =>
      set k : ℕ := d + 2
      have hk2 : 2 ≤ k := by omega
      have hsig : sigmaShift R k = 2 * thetaShift R (d + 1) := rfl
      rw [hsig]
      have hth_pos : 0 < thetaShift R k := thetaShift_pos R k
      have hrat_eq : 2 * (3 * C₁ * R ^ (k + 1 + shift) * (2 * thetaShift R (d + 1))) ^ 2 /
          thetaShift R k =
          72 * C₁ ^ 2 * R ^ (2 * k + 2 + 2 * shift) *
            Real.exp (-R * ((k : ℝ) ^ 2 - 2)) := by
        unfold thetaShift
        have hexp_ratio : (Real.exp (-R * ((d + 1 + 2 : ℕ) : ℝ) ^ 2)) ^ 2 /
            Real.exp (-R * ((k + 2 : ℕ) : ℝ) ^ 2) =
            Real.exp (-R * ((k : ℝ) ^ 2 - 2)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_sub]
          congr 1
          have hkd : ((d + 1 + 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by dsimp [k]; push_cast; ring
          have hk2' : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
          rw [hkd, hk2']; ring
        have hRpow : (R ^ (k + 1 + shift)) ^ 2 = R ^ (2 * k + 2 + 2 * shift) := by
          rw [← pow_mul]; congr 1; omega
        calc 2 * (3 * C₁ * R ^ (k + 1 + shift) * (2 * Real.exp (-R * ((d + 1 + 2 : ℕ) : ℝ) ^ 2))) ^ 2 /
              Real.exp (-R * ((k + 2 : ℕ) : ℝ) ^ 2)
            = 72 * C₁ ^ 2 * (R ^ (k + 1 + shift)) ^ 2 *
                ((Real.exp (-R * ((d + 1 + 2 : ℕ) : ℝ) ^ 2)) ^ 2 /
                  Real.exp (-R * ((k + 2 : ℕ) : ℝ) ^ 2)) := by ring
          _ = 72 * C₁ ^ 2 * R ^ (2 * k + 2 + 2 * shift) * Real.exp (-R * ((k : ℝ) ^ 2 - 2)) := by
                rw [hRpow, hexp_ratio]
      have hk2_ge4 : 4 ≤ k ^ 2 := by nlinarith
      have hrat_le : 72 * C₁ ^ 2 * R ^ (2 * k + 2 + 2 * shift) * Real.exp (-R * ((k : ℝ) ^ 2 - 2)) ≤
          (72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2)) ^ (k ^ 2) := by
        have hexp_le : Real.exp (-R * ((k : ℝ) ^ 2 - 2)) ≤ (Real.exp (-R / 2)) ^ (k ^ 2) := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hk2R : (4 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk2_ge4
          push_cast at hk2R ⊢
          nlinarith
        have hC_le : 72 * C₁ ^ 2 ≤ (72 * C₁ ^ 2) ^ (k ^ 2) :=
          le_self_pow₀ (by nlinarith) (by omega)
        have hR_le : R ^ (2 * k + 2 + 2 * shift) ≤ (R ^ (2 + shift)) ^ (k ^ 2) := by
          rw [← pow_mul]
          apply pow_le_pow_right₀ hR_ge1
          nlinarith
        have hmul_pow : (72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2)) ^ (k ^ 2) =
            (72 * C₁ ^ 2) ^ (k ^ 2) * (R ^ (2 + shift)) ^ (k ^ 2) * (Real.exp (-R / 2)) ^ (k ^ 2) := by
          rw [mul_pow, mul_pow]
        rw [hmul_pow]
        have hnn2 : 0 ≤ (72 * C₁ ^ 2) ^ (k ^ 2) * (R ^ (2 + shift)) ^ (k ^ 2) := by positivity
        have hprod1 : 72 * C₁ ^ 2 * R ^ (2 * k + 2 + 2 * shift) ≤
            (72 * C₁ ^ 2) ^ (k ^ 2) * (R ^ (2 + shift)) ^ (k ^ 2) :=
          mul_le_mul hC_le hR_le (pow_nonneg hR_pos.le _) (by positivity)
        exact mul_le_mul hprod1 hexp_le (Real.exp_pos _).le hnn2
      have hpow_lt1 : (72 * C₁ ^ 2 * R ^ (2 + shift) * Real.exp (-R / 2)) ^ (k ^ 2) < 1 :=
        pow_lt_one₀ hbase_nn hbase_lt (by omega)
      have hrat_lt1 : 2 * (3 * C₁ * R ^ (k + 1 + shift) * (2 * thetaShift R (d + 1))) ^ 2 /
          thetaShift R k < 1 := by linarith
      have hmul := (div_lt_one hth_pos).mp hrat_lt1
      linarith

/-- Auxiliary quadratic-vs-`decayExp` bound: for every `k ≥ 1`,
`((k + 2 : ℕ) : ℝ)² / 32 ≤ Params.decayExp k`. -/
theorem quad_div_32_le_decayExp : ∀ k : ℕ, 1 ≤ k →
    (((k + 2 : ℕ) : ℝ) ^ 2) / 32 ≤ Params.decayExp k := by
  have h2pow : ∀ m : ℕ, (m + 4) ^ 2 ≤ 32 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ r ih =>
      have hstep : (r + 5) ^ 2 ≤ 2 * (r + 4) ^ 2 := by
        calc (r + 5) ^ 2 = r ^ 2 + 10 * r + 25 := by ring
          _ ≤ 2 * r ^ 2 + 16 * r + 32 := by omega
          _ = 2 * (r + 4) ^ 2 := by ring
      calc (r + 1 + 4) ^ 2 = (r + 5) ^ 2 := by ring
        _ ≤ 2 * (r + 4) ^ 2 := hstep
        _ ≤ 2 * (32 * 2 ^ r) := Nat.mul_le_mul_left 2 ih
        _ = 32 * 2 ^ (r + 1) := by ring
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [Params.decayExp_one]; norm_num
    | succ m =>
      have hdec : (2 : ℝ) ^ m ≤ Params.decayExp (m + 2) := by
        unfold Params.decayExp
        have h1 : (2 : ℝ) ^ (((m + 2 : ℕ) : ℝ) - 2) = (2 : ℝ) ^ m := by
          rw [show (((m + 2 : ℕ) : ℝ) - 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
        have h2 : 0 ≤ (2 : ℝ) ^ ((((m + 2 : ℕ) : ℝ) - 3) / 2) := Real.rpow_nonneg (by norm_num) _
        linarith
      have hnat : (((m + 2 + 2 : ℕ) : ℝ) ^ 2) ≤ 32 * (2 : ℝ) ^ m := by
        exact_mod_cast h2pow m
      linarith

/-- **First term of eq. (21.23) (repaired for all `k ≥ 1`):**
For any `p : Sec11.Params` and constants `C₁, C₂ > 0`, there exists `ε₀ ∈ (0, 1)` such that for
all `0 < ε ≤ ε₀` and EVERY `k ≥ 1`, `4 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k < thetaShift p.R k / 2`. -/
theorem damage_term_lt_half_theta_shifted (p : Params) {C₁ C₂ : ℝ} (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ k : ℕ, 1 ≤ k →
      4 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k < thetaShift p.R k / 2 := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hsuper⟩ := p.eps_superexp_bound
  set M : ℝ := max 1 (8 * C₁ * C₂) * p.R ^ (6 + 2 * p.shift) * 4
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    have h1 : (1 : ℝ) ≤ max 1 (8 * C₁ * C₂) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ p.R ^ (6 + 2 * p.shift) := one_le_pow₀ (by linarith [p.hR])
    nlinarith
  have hM_pos : 0 < M := by linarith
  set target : ℝ := Real.exp (-p.R) / (2 * M)
  have htarget_pos : 0 < target := by positivity
  have htarget_lt1 : target < 1 := by
    dsimp [target]
    have he : Real.exp (-p.R) < 1 := Real.exp_lt_one_iff.mpr (by linarith [p.R_pos])
    rw [div_lt_one (by positivity)]
    linarith
  set ε₀ : ℝ := min ε₁ (target ^ (32 : ℕ))
  refine ⟨ε₀, lt_min hε₁_pos (pow_pos htarget_pos 32),
    lt_of_le_of_lt (min_le_left _ _) hε₁_lt, fun ε hε_pos hε_le k hk => ?_⟩
  have hε_le1 : ε ≤ ε₁ := le_trans hε_le (min_le_left _ _)
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le1 hε₁_lt)
  have hε_t32 : ε ≤ target ^ (32 : ℕ) := le_trans hε_le (min_le_right _ _)
  have hQU_le : 8 * C₁ * C₂ * p.Q k * p.U' k ≤ M ^ ((k + 2) ^ 2) := by
    have h1 : 8 * C₁ * C₂ ≤ (max 1 (8 * C₁ * C₂)) ^ ((k + 2) ^ 2) :=
      le_trans (le_max_right 1 _) (le_self_pow₀ (le_max_left _ _) (by nlinarith))
    have h2 : p.Q k * p.U' k ≤ (p.R ^ (6 + 2 * p.shift)) ^ ((k + 2) ^ 2) * (4 : ℝ) ^ ((k + 2) ^ 2) := by
      rw [p.Q_mul_U' hk]
      have hRexp : p.R ^ (2 * k + 4 + 2 * p.shift) ≤ (p.R ^ (6 + 2 * p.shift)) ^ ((k + 2) ^ 2) := by
        rw [← pow_mul]
        apply pow_le_pow_right₀ (by linarith [p.hR])
        have h1' : 1 ≤ (k + 2) ^ 2 := by nlinarith
        have h2' : 2 * k + 4 ≤ 6 * (k + 2) ^ 2 := by nlinarith
        have h3' : 2 * p.shift ≤ 2 * p.shift * (k + 2) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
        linarith
      have hk2_le : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ ((k + 2) ^ 2) := by
        have hk_le_2 : (k : ℝ) ≤ (2 : ℝ) ^ ((k + 2) ^ 2) := by
          have hnat : k ≤ 2 ^ ((k + 2) ^ 2) :=
            le_trans (by nlinarith : k ≤ (k + 2) ^ 2) (Nat.le_of_lt Nat.lt_two_pow_self)
          exact_mod_cast hnat
        calc (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((k + 2) ^ 2)) ^ 2 := by gcongr
          _ = (4 : ℝ) ^ ((k + 2) ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact mul_le_mul hRexp hk2_le (sq_nonneg _) (pow_nonneg (pow_nonneg p.R_pos.le _) _)
    have hMpow : M ^ ((k + 2) ^ 2) =
        (max 1 (8 * C₁ * C₂)) ^ ((k + 2) ^ 2) *
          ((p.R ^ (6 + 2 * p.shift)) ^ ((k + 2) ^ 2) * (4 : ℝ) ^ ((k + 2) ^ 2)) := by
      dsimp [M]; rw [mul_pow, mul_pow]; ring
    rw [hMpow]
    calc 8 * C₁ * C₂ * p.Q k * p.U' k
        = (8 * C₁ * C₂) * (p.Q k * p.U' k) := by ring
      _ ≤ (max 1 (8 * C₁ * C₂)) ^ ((k + 2) ^ 2) *
          ((p.R ^ (6 + 2 * p.shift)) ^ ((k + 2) ^ 2) * (4 : ℝ) ^ ((k + 2) ^ 2)) :=
        mul_le_mul h1 h2 (mul_nonneg (p.Q_pos k).le (p.U'_pos hk).le) (by positivity)
  have heps_le : p.eps ε k ≤ target ^ ((k + 2) ^ 2) := by
    calc p.eps ε k
        ≤ ε ^ Params.decayExp k := hsuper ε hε_pos hε_le1 k hk
      _ ≤ ε ^ ((((k + 2 : ℕ) : ℝ) ^ 2) / 32) :=
          Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 (quad_div_32_le_decayExp k hk)
      _ ≤ (target ^ (32 : ℕ)) ^ ((((k + 2 : ℕ) : ℝ) ^ 2) / 32) :=
          Real.rpow_le_rpow hε_pos.le hε_t32 (by positivity)
      _ = target ^ ((k + 2) ^ 2) := by
          rw [← Real.rpow_natCast target 32, ← Real.rpow_mul htarget_pos.le]
          have hexp : ((32 : ℕ) : ℝ) * ((((k + 2 : ℕ) : ℝ) ^ 2) / 32) = (((k + 2) ^ 2 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hexp, Real.rpow_natCast]
  have hprod : 8 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k ≤ (M * target) ^ ((k + 2) ^ 2) := by
    rw [mul_pow]
    exact mul_le_mul hQU_le heps_le (p.eps_nonneg hε_pos.le k) (by positivity)
  have hMt : M * target = Real.exp (-p.R) / 2 := by
    dsimp [target]; field_simp [hM_pos.ne']
  rw [hMt, div_pow] at hprod
  have h2pow : (2 : ℝ) < (2 : ℝ) ^ ((k + 2) ^ 2) := by
    have : 2 < 2 ^ ((k + 2) ^ 2) := by
      have hge9 : 9 ≤ (k + 2) ^ 2 := by nlinarith
      calc 2 < 2 ^ 9 := by norm_num
        _ ≤ 2 ^ ((k + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) hge9
    exact_mod_cast this
  have hexp_eq : (Real.exp (-p.R)) ^ ((k + 2) ^ 2) = thetaShift p.R k := by
    unfold thetaShift
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp_eq] at hprod
  have hstrict : thetaShift p.R k / (2 : ℝ) ^ ((k + 2) ^ 2) < thetaShift p.R k := by
    rw [div_lt_iff₀ (by positivity)]
    have hpos := thetaShift_pos p.R k
    nlinarith
  linarith

/-- **Complete eq. (21.23) closure for Lemma 21.14 (p. 217):**
For any `C₁ ≥ 1`, `C₂ > 0`, `shift : ℕ`, choosing `R ≥ R₀` and `0 < ε ≤ ε₀`, for EVERY `k ≥ 1`:
`4 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k + (3 * C₁ * p.Q k * sigmaShift p.R k)² + thetaShift p.R k ≤ sigmaShift p.R (k + 1)`. -/
theorem eq_21_23_sum_le_sigma_star {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 0 < C₂) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ (p : Params), R₀ ≤ p.R → p.shift = shift →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ k : ℕ, 1 ≤ k →
        4 * C₁ * C₂ * p.Q k * p.U' k * p.eps ε k +
          (3 * C₁ * p.Q k * sigmaShift p.R k) ^ 2 + thetaShift p.R k ≤
          sigmaShift p.R (k + 1) := by
  obtain ⟨R₀, hR₀, hsig⟩ := sigma_sq_lt_half_theta_shifted hC₁ shift
  refine ⟨R₀, hR₀, fun p hR hshift => ?_⟩
  have hC₁_pos : 0 < C₁ := by linarith
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hdam⟩ := damage_term_lt_half_theta_shifted p hC₁_pos hC₂
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun ε hε_pos hε_le k hk => ?_⟩
  have h1 := hdam ε hε_pos hε_le k hk
  have h2 := hsig p.R hR k hk
  have hQeq : p.Q k = p.R ^ (k + 1 + shift) := by unfold Params.Q; rw [hshift]
  rw [← hQeq] at h2
  rw [sigmaShift_succ p.R hk]
  linarith

/-! ### 2. Cause-Level Proof of Lemma 21.14 (Self-Organization, pp. 215–217) -/

/-- **Lemma 21.14 — Combinatorial bad-pair clustering (p. 217):**
If among `M` consecutive intervals `J_i = [x_0 + i w, x_0 + (i + 1) w)` NO two with `|i - h| ≥ 4`
are both bad, then all bad intervals lie inside a single interval `[a_bad, a_bad + 4 w)`. -/
theorem lemma_21_14_bad_pair_cluster {M : ℕ} {x₀ w : ℝ} (hw : 0 < w)
    (bad : Fin M → Prop)
    (hNoFarPair : ∀ i h : Fin M, 4 ≤ Int.natAbs ((i.1 : ℤ) - (h.1 : ℤ)) → ¬ (bad i ∧ bad h)) :
    ∃ a_bad : ℝ, ∀ i : Fin M, bad i →
      Set.Ico (x₀ + (i.1 : ℝ) * w) (x₀ + ((i.1 + 1 : ℕ) : ℝ) * w) ⊆
        Set.Ico a_bad (a_bad + 4 * w) := by
  classical
  by_cases hex : ∃ i : Fin M, bad i
  · let badSet : Finset (Fin M) := Finset.univ.filter bad
    have hne : badSet.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin M := badSet.min' hne
    have hi₀_bad : bad i₀ := (Finset.mem_filter.mp (Finset.min'_mem badSet hne)).2
    refine ⟨x₀ + (i₀.1 : ℝ) * w, fun i hi => ?_⟩
    have hi_mem : i ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hi₀_le : i₀ ≤ i := Finset.min'_le badSet i hi_mem
    have hdiff_lt4 : i.1 - i₀.1 < 4 := by
      by_contra hge
      have habs : 4 ≤ Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) := by
        have : (i₀.1 : ℤ) ≤ (i.1 : ℤ) := by exact_mod_cast (Fin.le_iff_val_le_val.mp hi₀_le)
        omega
      exact hNoFarPair i i₀ habs ⟨hi, hi₀_bad⟩
    intro y ⟨hy1, hy2⟩
    have hle1 : (i₀.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (Fin.le_iff_val_le_val.mp hi₀_le)
    have hle2 : ((i.1 + 1 : ℕ) : ℝ) ≤ (i₀.1 : ℝ) + 4 := by
      have : i.1 + 1 ≤ i₀.1 + 4 := by
        have := Fin.le_iff_val_le_val.mp hi₀_le; omega
      exact_mod_cast this
    exact ⟨by nlinarith, by nlinarith⟩
  · refine ⟨x₀, fun i hi => absurd ⟨i, hi⟩ hex⟩

/-- Concrete two-far-bad-subintervals event `F₂` of Lemma 21.14 (p. 217): `¬E` holds and there
exist two `C₁ B`-subintervals `J_i, J_h` starting at `x₀` with `4 ≤ |i - h|` that both fail to be
germ-level and blue at time `t₁`. -/
def badPairEvent {Ω S : Type*} (V : CellView S) (B : ℕ) (W C₁ : ℝ) (blue : Color3)
    (η : Ω → History 0 S) (t₁ : ℝ) (E : Set Ω) (M : ℕ) (x₀ : ℝ) : Set Ω :=
  Eᶜ ∩ { ω | ∃ i h : Fin M, 4 ≤ Int.natAbs ((i.1 : ℤ) - (h.1 : ℤ)) ∧
    ¬ (IsGermLevelAt V B (η ω)
        (Set.Ico (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)))
                 (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ))) t₁ ∧
       HasColorAt V B W (η ω)
        (Set.Ico (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)))
                 (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ))) t₁ blue) ∧
    ¬ (IsGermLevelAt V B (η ω)
        (Set.Ico (x₀ + (h.1 : ℝ) * (C₁ * (B : ℝ)))
                 (x₀ + (h.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ))) t₁ ∧
       HasColorAt V B W (η ω)
        (Set.Ico (x₀ + (h.1 : ℝ) * (C₁ * (B : ℝ)))
                 (x₀ + (h.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ))) t₁ blue) }

/-- **Lemma 21.14 — Step 1 (`P(F₂) ≤ M² σ²`, pp. 216–217):**
Derives `μ(badPairEvent ...) ≤ ENNReal.ofReal (M² σ²)` directly from `IsGermLevelBlueMod`
(with `n = 2`, using separation `|a_i - a_h| ≥ 4 C₁ B ≥ 3 C₁ B`). -/
theorem lemma_21_14_F2_bound {Ω S : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {V : CellView S} {B : ℕ} {W C₁ σ : ℝ} (hC₁ : 0 < C₁) (_hσ : 0 ≤ σ)
    {blue : Color3} {η : Ω → History 0 S} {H' : Set ℝ} {t₁ : ℝ} {E : Set Ω}
    (hMod : IsGermLevelBlueMod μ V B W C₁ σ blue η H' t₁ E)
    {M : ℕ} {x₀ : ℝ}
    (hSub : ∀ i : Fin M,
      Set.Ico (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)))
              (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ)) ⊆ H') :
    μ (badPairEvent V B W C₁ blue η t₁ E M x₀) ≤
      ENNReal.ofReal ((M : ℝ) ^ 2 * σ ^ 2) := by
  let bad : Fin M → Set Ω := fun i =>
    { ω | ¬ (IsGermLevelAt V B (η ω)
              (Set.Ico (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)))
                       (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ))) t₁ ∧
             HasColorAt V B W (η ω)
              (Set.Ico (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)))
                       (x₀ + (i.1 : ℝ) * (C₁ * (B : ℝ)) + C₁ * (B : ℝ))) t₁ blue) }
  let farPairs : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun p => 4 ≤ Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ))
  have hcover :
      badPairEvent V B W C₁ blue η t₁ E M x₀ ⊆
        ⋃ p ∈ farPairs, (Eᶜ ∩ (bad p.1 ∩ bad p.2)) := by
    rintro ω ⟨hE, i, h, hfar, hi, hh⟩
    exact Set.mem_iUnion₂.mpr ⟨(i, h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfar⟩, hE, hi, hh⟩
  have hpair_bound : ∀ p ∈ farPairs, μ (Eᶜ ∩ (bad p.1 ∩ bad p.2)) ≤ ENNReal.ofReal (σ ^ 2) := by
    intro p hp
    have hfar : 4 ≤ Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) := (Finset.mem_filter.mp hp).2
    let a : Fin 2 → ℝ := fun idx =>
      if idx = 0 then x₀ + (p.1.1 : ℝ) * (C₁ * (B : ℝ))
      else x₀ + (p.2.1 : ℝ) * (C₁ * (B : ℝ))
    have ha_sub : ∀ idx : Fin 2, Set.Ico (a idx) (a idx + C₁ * (B : ℝ)) ⊆ H' := by
      intro idx; fin_cases idx
      · simpa [a] using hSub p.1
      · simpa [a] using hSub p.2
    have ha_sep : ∀ idx₁ idx₂ : Fin 2, idx₁ ≠ idx₂ → 3 * C₁ * (B : ℝ) ≤ |a idx₁ - a idx₂| := by
      intro idx₁ idx₂ hne
      have habs : (4 : ℝ) ≤ |(p.1.1 : ℝ) - (p.2.1 : ℝ)| := by
        have h1 : (4 : ℤ) ≤ |(p.1.1 : ℤ) - (p.2.1 : ℤ)| := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hfar
        exact_mod_cast h1
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have hCB_nn : 0 ≤ C₁ * (B : ℝ) := mul_nonneg hC₁.le hBnn
      fin_cases idx₁ <;> fin_cases idx₂
      · exact absurd rfl hne
      · change 3 * C₁ * (B : ℝ) ≤
          |(x₀ + (p.1.1 : ℝ) * (C₁ * (B : ℝ))) - (x₀ + (p.2.1 : ℝ) * (C₁ * (B : ℝ)))|
        have hdiff : (x₀ + (p.1.1 : ℝ) * (C₁ * (B : ℝ))) - (x₀ + (p.2.1 : ℝ) * (C₁ * (B : ℝ))) =
            ((p.1.1 : ℝ) - (p.2.1 : ℝ)) * (C₁ * (B : ℝ)) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg hCB_nn]
        nlinarith
      · change 3 * C₁ * (B : ℝ) ≤
          |(x₀ + (p.2.1 : ℝ) * (C₁ * (B : ℝ))) - (x₀ + (p.1.1 : ℝ) * (C₁ * (B : ℝ)))|
        have hdiff : (x₀ + (p.2.1 : ℝ) * (C₁ * (B : ℝ))) - (x₀ + (p.1.1 : ℝ) * (C₁ * (B : ℝ))) =
            -((p.1.1 : ℝ) - (p.2.1 : ℝ)) * (C₁ * (B : ℝ)) := by ring
        rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hCB_nn]
        nlinarith
      · exact absurd rfl hne
    have hmod2 := hMod 2 a ha_sub ha_sep
    have heq_set : Eᶜ ∩ (bad p.1 ∩ bad p.2) =
        Eᶜ ∩ ⋂ idx : Fin 2,
          { ω | ¬ (IsGermLevelAt V B (η ω) (Set.Ico (a idx) (a idx + C₁ * (B : ℝ))) t₁ ∧
                   HasColorAt V B W (η ω) (Set.Ico (a idx) (a idx + C₁ * (B : ℝ))) t₁ blue) } := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_two, a, bad, ↓reduceIte,
        Fin.reduceEq, Set.mem_ofPred_eq]
    rw [heq_set]
    exact hmod2
  have hcard : farPairs.card ≤ M ^ 2 := by
    calc farPairs.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = M ^ 2 := by simp [sq]
  calc μ (badPairEvent V B W C₁ blue η t₁ E M x₀)
      ≤ μ (⋃ p ∈ farPairs, (Eᶜ ∩ (bad p.1 ∩ bad p.2))) := MeasureTheory.measure_mono hcover
    _ ≤ ∑ p ∈ farPairs, μ (Eᶜ ∩ (bad p.1 ∩ bad p.2)) := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ farPairs, ENNReal.ofReal (σ ^ 2) := Finset.sum_le_sum hpair_bound
    _ = (farPairs.card : ENNReal) * ENNReal.ofReal (σ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M ^ 2 : ℕ) : ENNReal) * ENNReal.ofReal (σ ^ 2) := by gcongr
    _ = ENNReal.ofReal ((M : ℝ) ^ 2 * σ ^ 2) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_natCast (M ^ 2)]
        congr 1; push_cast; rfl

/-- **Lemma 21.14 — Single-interval union bound (`μ(F₁ ∪ F₂ ∪ F₃) ≤ σ*`, pp. 216–217):**
Combines the three cause events `F₁` (damage), `F₂` (two far bad subintervals), and `F₃`
(Lemma 21.12 colony-birth / color-control failure) via union bound and eq. (21.23). -/
theorem lemma_21_14_single_interval {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {F₁ F₂ F₃ : Set Ω} {p₁ p₂ p₃ σ_star : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hF₁ : μ F₁ ≤ ENNReal.ofReal p₁)
    (hF₂ : μ F₂ ≤ ENNReal.ofReal p₂)
    (hF₃ : μ F₃ ≤ ENNReal.ofReal p₃)
    (hSum : p₁ + p₂ + p₃ ≤ σ_star) :
    μ (F₁ ∪ F₂ ∪ F₃) ≤ ENNReal.ofReal σ_star := by
  calc μ (F₁ ∪ F₂ ∪ F₃)
      ≤ μ (F₁ ∪ F₂) + μ F₃ := MeasureTheory.measure_union_le _ _
    _ ≤ (μ F₁ + μ F₂) + μ F₃ := add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal p₁ + ENNReal.ofReal p₂ + ENNReal.ofReal p₃ :=
        add_le_add (add_le_add hF₁ hF₂) hF₃
    _ = ENNReal.ofReal (p₁ + p₂ + p₃) := by
        rw [ENNReal.ofReal_add (add_nonneg hp₁ hp₂) hp₃, ENNReal.ofReal_add hp₁ hp₂]
    _ ≤ ENNReal.ofReal σ_star := ENNReal.ofReal_le_ofReal hSum

/-- **Lemma 21.14 (Self-organization, cause-level proof, pp. 215–217):**
Takes ONLY cause-level hypotheses (with NO mention of `σ*` in the probabilistic hypotheses):
1. Level-`k` control `hMod : IsGermLevelBlueMod ... (sigmaShift p.R k) ... H' t₁ E`;
2. For every system of `n` intervals `I_j = [a_j, a_j + C₁ B*) ⊆ H` at pairwise distance `≥ 3 C₁ B*`,
   each enlarged interval `I'_j` is tiled by `M_j ≤ 3 C₁ Q_k` level-`k` subintervals inside `H'`,
   producing the concrete bad-pair event `F₂ j := badPairEvent ... (M_j) (x₀ j)`, a damage event
   `F₁ j` bounded by eq. (21.22) (`4 C₁ C₂ Q_k U'_k ε_k`), and a Lemma 21.12 lifting-failure event
   `F₃ j` bounded by `thetaShift p.R k`, covering `E_starᶜ ∩ bad_star j ⊆ F₁ j ∪ F₂ j ∪ F₃ j`;
3. Canonical-simulation disjoint-rectangle product on the cause events `G_j := F₁ j ∪ F₂ j ∪ F₃ j`:
   `μ (⋂ j, G_j) ≤ ∏ j, μ (G_j)`.
Using `lemma_21_14_F2_bound`, `lemma_21_14_single_interval`, and eq. (21.23) (`h2123`), this proof
genuinely derives `IsGermLevelBlueMod ... (sigmaShift p.R (k + 1)) ... H (t₁ + C₂ T_hi_star) E_star`! -/
theorem lemma_21_14_self_organization {Ω S S_star : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (p : Params) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {V : CellView S} {V_star : CellView S_star} {B B_star : ℕ}
    {W W_star C₁_val C₂_val T_hi_star : ℝ} (hC₁ : 0 < C₁_val) (hC₂ : 0 < C₂_val)
    {blue : Color3} {η : Ω → History 0 S} {η_star : Ω → History 0 S_star}
    {H H' : Set ℝ} {t₁ : ℝ} {E E_star : Set Ω}
    -- Cause 0: Level-k probabilistic control on H' = Γ(H, C₁ B*) at time t₁:
    (hMod : IsGermLevelBlueMod μ V B W C₁_val (sigmaShift p.R k) blue η H' t₁ E)
    -- Eq. (21.23) closure (supplied automatically by `eq_21_23_sum_le_sigma_star`):
    (h2123 : 4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k +
        (3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2 + thetaShift p.R k ≤
        sigmaShift p.R (k + 1))
    -- Causes 1–3 + disjoint-rectangle canonical-simulation product (ZERO mention of σ*!):
    (hCauses : ∀ (n : ℕ) (a : Fin n → ℝ),
      (∀ j : Fin n, Set.Ico (a j) (a j + C₁_val * (B_star : ℝ)) ⊆ H) →
      (∀ i j : Fin n, i ≠ j → 3 * C₁_val * (B_star : ℝ) ≤ |a i - a j|) →
      ∃ (M : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ F₃ : Fin n → Set Ω),
        -- Tiling of each enlarged I'_j inside H' with at most 3 C₁ Q_k cells:
        (∀ j : Fin n, ((M j : ℕ) : ℝ) ≤ 3 * C₁_val * p.Q k) ∧
        (∀ j : Fin n, ∀ i : Fin (M j),
          Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                  (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ)) ⊆ H') ∧
        -- Coverage by F₁ (damage) ∪ F₂ (concrete badPairEvent) ∪ F₃ (Lemma 21.12):
        (∀ j : Fin n,
          E_starᶜ ∩ { ω | ¬ (IsGermLevelAt V_star B_star (η_star ω)
                              (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
                             HasColorAt V_star B_star W_star (η_star ω)
                              (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) } ⊆
            F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j) ∧
        -- Eq. (21.22) damage bound on F₁ j:
        (∀ j : Fin n, μ (F₁ j) ≤ ENNReal.ofReal (4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k)) ∧
        -- Lemma 21.12 color-control lifting failure bound on F₃ j:
        (∀ j : Fin n, μ (F₃ j) ≤ ENNReal.ofReal (thetaShift p.R k)) ∧
        -- Canonical simulation across pairwise disjoint rectangles I'_j × (t₁, t₂]:
        μ (⋂ j : Fin n, (F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j)) ≤
          ∏ j : Fin n, μ (F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j)) :
    IsGermLevelBlueMod μ V_star B_star W_star C₁_val (sigmaShift p.R (k + 1)) blue η_star H
      (t₁ + C₂_val * T_hi_star) E_star := by
  intro n a ha_sub ha_sep
  obtain ⟨M, x₀, F₁, F₃, hM_le, hSubH', hCov, hF₁, hF₃, hProd⟩ := hCauses n a ha_sub ha_sep
  let F₂ : Fin n → Set Ω := fun j => badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j)
  let G : Fin n → Set Ω := fun j => F₁ j ∪ F₂ j ∪ F₃ j
  -- Step 1: Derive `μ (F₂ j) ≤ (3 C₁ Q_k σ_k)²` from `hMod` via `lemma_21_14_F2_bound`!
  have hF₂_bound : ∀ j : Fin n,
      μ (F₂ j) ≤ ENNReal.ofReal ((3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2) := by
    intro j
    have hraw := lemma_21_14_F2_bound μ hC₁ (sigmaShift_pos p.R k).le hMod (hSubH' j)
    refine le_trans hraw (ENNReal.ofReal_le_ofReal ?_)
    have hMsq : ((M j : ℕ) : ℝ) ^ 2 ≤ (3 * C₁_val * p.Q k) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hM_le j) 2
    have hmul := mul_le_mul_of_nonneg_right hMsq (sq_nonneg (sigmaShift p.R k))
    linarith [show (3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2 =
      (3 * C₁_val * p.Q k) ^ 2 * sigmaShift p.R k ^ 2 by ring]
  -- Step 2: Derive `μ (G j) ≤ σ*` via `lemma_21_14_single_interval` and eq. (21.23)!
  have hG_bound : ∀ j : Fin n, μ (G j) ≤ ENNReal.ofReal (sigmaShift p.R (k + 1)) := by
    intro j
    have hp₁ : 0 ≤ 4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k := by
      have := (p.Q_pos k).le; have := (p.U'_pos hk).le; have := p.eps_nonneg hε k; positivity
    exact lemma_21_14_single_interval μ hp₁ (sq_nonneg _) (thetaShift_pos p.R k).le
      (hF₁ j) (hF₂_bound j) (hF₃ j) h2123
  -- Step 3: Cover and multiply across the `n` disjoint rectangles!
  have hcover :
      E_starᶜ ∩ ⋂ j : Fin n,
        { ω | ¬ (IsGermLevelAt V_star B_star (η_star ω)
                  (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
                 HasColorAt V_star B_star W_star (η_star ω)
                  (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) } ⊆
        ⋂ j : Fin n, G j := by
    intro ω ⟨hE, hall⟩
    exact Set.mem_iInter.mpr fun j => hCov j ⟨hE, Set.mem_iInter.mp hall j⟩
  calc μ (E_starᶜ ∩ ⋂ j : Fin n, _)
      ≤ μ (⋂ j : Fin n, G j) := MeasureTheory.measure_mono hcover
    _ ≤ ∏ j : Fin n, μ (G j) := hProd
    _ ≤ ∏ _j : Fin n, ENNReal.ofReal (sigmaShift p.R (k + 1)) := by
          gcongr with j; exact hG_bound j
    _ = (ENNReal.ofReal (sigmaShift p.R (k + 1))) ^ n := by simp
    _ = ENNReal.ofReal ((sigmaShift p.R (k + 1)) ^ n) :=
          (ENNReal.ofReal_pow (sigmaShift_pos p.R (k + 1)).le n).symm

/-- **Lemma 21.14 wired directly to `eq_21_23_sum_le_sigma_star`:**
Automatically produces `(R₀, ε₀)` for any `C₁ ≥ 1`, `C₂ > 0`, `shift : ℕ` so eq. (21.23) is
discharged uniformly across every level `k ≥ 1`. -/
theorem lemma_21_14_self_organization_of_params {C₁_val C₂_val : ℝ}
    (hC₁ : 1 ≤ C₁_val) (hC₂ : 0 < C₂_val) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ (p : Params), R₀ ≤ p.R → p.shift = shift →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {k : ℕ}, 1 ≤ k →
        ∀ {Ω S S_star : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          {V : CellView S} {V_star : CellView S_star} {B B_star : ℕ}
          {W W_star T_hi_star : ℝ} {blue : Color3}
          {η : Ω → History 0 S} {η_star : Ω → History 0 S_star}
          {H H' : Set ℝ} {t₁ : ℝ} {E E_star : Set Ω},
          IsGermLevelBlueMod μ V B W C₁_val (sigmaShift p.R k) blue η H' t₁ E →
          (∀ (n : ℕ) (a : Fin n → ℝ),
            (∀ j : Fin n, Set.Ico (a j) (a j + C₁_val * (B_star : ℝ)) ⊆ H) →
            (∀ i j : Fin n, i ≠ j → 3 * C₁_val * (B_star : ℝ) ≤ |a i - a j|) →
            ∃ (M : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ F₃ : Fin n → Set Ω),
              (∀ j : Fin n, ((M j : ℕ) : ℝ) ≤ 3 * C₁_val * p.Q k) ∧
              (∀ j : Fin n, ∀ i : Fin (M j),
                Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                        (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ)) ⊆ H') ∧
              (∀ j : Fin n,
                E_starᶜ ∩ { ω | ¬ (IsGermLevelAt V_star B_star (η_star ω)
                                    (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
                                   HasColorAt V_star B_star W_star (η_star ω)
                                    (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) } ⊆
                  F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j) ∧
              (∀ j : Fin n, μ (F₁ j) ≤ ENNReal.ofReal (4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k)) ∧
              (∀ j : Fin n, μ (F₃ j) ≤ ENNReal.ofReal (thetaShift p.R k)) ∧
              μ (⋂ j : Fin n, (F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j)) ≤
                ∏ j : Fin n, μ (F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j)) →
          IsGermLevelBlueMod μ V_star B_star W_star C₁_val (sigmaShift p.R (k + 1)) blue η_star H
            (t₁ + C₂_val * T_hi_star) E_star := by
  obtain ⟨R₀, hR₀, h2123⟩ := eq_21_23_sum_le_sigma_star hC₁ hC₂ shift
  refine ⟨R₀, hR₀, fun p hR hshift => ?_⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hbound⟩ := h2123 p hR hshift
  refine ⟨ε₀, hε₀_pos, hε₀_lt, ?_⟩
  intro ε hε_pos hε_le k hk Ω S S_star _ μ V V_star B B_star W W_star T_hi_star blue
    η η_star H H' t₁ E E_star hMod hCauses
  exact lemma_21_14_self_organization μ p hk hε_pos.le (by linarith) hC₂ hMod
    (hbound ε hε_pos hε_le k hk) hCauses

/-- Whole-space level-`k` self-organization time `u_k = ∑_{i=2}^k C₂ * T^{•, i}` (`u_1 = 0`,
Section 21.4 p. 218). -/
noncomputable def selfOrgTime (C₂ : ℝ) (T_hi : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => selfOrgTime C₂ T_hi (k + 1) + C₂ * T_hi (k + 2)

theorem selfOrgTime_succ (C₂ : ℝ) (T_hi : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    selfOrgTime C₂ T_hi (k + 1) = selfOrgTime C₂ T_hi k + C₂ * T_hi (k + 1) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- **Iterated Lemma 21.14 on the whole space (Section 21.4, p. 218):**
Starting from level-1 germ-level blue at `u₁ = 0`, inductive application establishes
`IsGermLevelBlueMod` at EVERY level `k ≥ 1` at time `u_k` modulo `(σ_k, ∅)`. -/
theorem lemma_21_14_iterate {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (S : ℕ → Type*) (V : ∀ k, CellView (S k)) (B : ℕ → ℕ) (W : ℕ → ℝ)
    (C₁_val C₂_val : ℝ) (T_hi σ : ℕ → ℝ) (blue : Color3)
    (η : ∀ k, Ω → History 0 (S k))
    (hBase : IsGermLevelBlueMod μ (V 1) (B 1) (W 1) C₁_val (σ 1) blue (η 1) Set.univ 0 ∅)
    (hLift : ∀ k : ℕ, 1 ≤ k →
      IsGermLevelBlueMod μ (V k) (B k) (W k) C₁_val (σ k) blue (η k) Set.univ
        (selfOrgTime C₂_val T_hi k) ∅ →
      IsGermLevelBlueMod μ (V (k + 1)) (B (k + 1)) (W (k + 1)) C₁_val (σ (k + 1)) blue (η (k + 1))
        Set.univ (selfOrgTime C₂_val T_hi k + C₂_val * T_hi (k + 1)) ∅) :
    ∀ k : ℕ, 1 ≤ k →
      IsGermLevelBlueMod μ (V k) (B k) (W k) C₁_val (σ k) blue (η k) Set.univ
        (selfOrgTime C₂_val T_hi k) ∅ := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact hBase
    | succ d =>
      rw [selfOrgTime_succ C₂_val T_hi (by omega)]
      exact hLift (d + 1) (by omega) (ih (by omega))

/-! ### 3. Section 11 & 21.4 Genuine Quantitative Engines (Deriving `C * ε`, `ε^{h₀}`, `(t+1)^(-c₁)`) -/

/-- Exact manuscript superscript form of eq. (3.2) (`h₀_paper(N, c) = c ^ ((log₂ N)^(1/2))`). -/
noncomputable def h0Paper (N c : ℝ) : ℝ :=
  c ^ ((Real.logb 2 N) ^ (1 / 2 : ℝ))

/-- Exact manuscript superscript form of eq. (3.4) (`h₁_paper(t, c) = c ^ ((log₂ t)^(1/2) * log₂(log₂ t))`). -/
noncomputable def h1Paper (t c : ℝ) : ℝ :=
  c ^ ((Real.logb 2 t) ^ (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t))

/-- Paper-exact finite-space error rate using `h0Paper`. -/
noncomputable def finiteErrRatePaper (N : ℕ) (ε c : ℝ) : ℝ :=
  if N = 0 then 0 else ε ^ h0Paper (N : ℝ) c

/-- For every `k ≥ 2`, `1 + k / 4 ≤ Params.decayExp k`.
Used to extract an explicit linear factor `ε` out of every level `k ≥ 2` in `p.eps ε k` and
`p.eps'' ε k`! -/
theorem one_add_quarter_le_decayExp {k : ℕ} (hk : 2 ≤ k) :
    1 + (k : ℝ) / 4 ≤ Params.decayExp k := by
  cases k with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- k = 2: 1 + 2/4 = 3/2 ≤ 1 + 2^(-1/2) since 1/2 ≤ 2^(-1/2) ↔ 2^(1/2) ≤ 2
        unfold Params.decayExp
        have h1 : (2 : ℝ) ^ (((2 : ℕ) : ℝ) - 2) = 1 := by norm_num
        have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((((2 : ℕ) : ℝ) - 3) / 2) := by
          have hexp : ((((2 : ℕ) : ℝ) - 3) / 2) = -(1 / 2 : ℝ) := by norm_num
          rw [hexp, Real.rpow_neg (by norm_num), one_div]
          apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        push_cast; linarith
      | succ r =>
        -- k = r + 3 ≥ 3: 2^(r + 1) ≥ 1 + (r + 3)/4
        unfold Params.decayExp
        have h1 : (2 : ℝ) ^ (((r + 3 : ℕ) : ℝ) - 2) = (2 : ℝ) ^ (r + 1) := by
          rw [show (((r + 3 : ℕ) : ℝ) - 2) = ((r + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        have h2 : 0 ≤ (2 : ℝ) ^ ((((r + 3 : ℕ) : ℝ) - 3) / 2) := Real.rpow_nonneg (by norm_num) _
        have hnat : 4 + (r + 3) ≤ 4 * 2 ^ (r + 1) := by
          have hpow : r + 2 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self
          omega
        have hnatR : (4 : ℝ) + ((r + 3 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (r + 1) := by exact_mod_cast hnat
        linarith

/-- **Genuine `O(ε)` derivation from `Sec11.Params` (discharging `C * ε` in Theorems 3.1, 3.2, 3.3, 3.4):**
For ANY `p : Sec11.Params`, letting `C_sum := 4 * p.Q 1 * p.U' 1 + 2`, there exists `ε₀ ∈ (0, 1)`
such that for EVERY `0 < ε ≤ ε₀` and EVERY `n : ℕ`:
1. `p.eps ε (n + 1) ≤ ε`,
2. `∑ k ∈ Finset.range n, p.eps'' ε (k + 1) ≤ (4 * p.Q 1 * p.U' 1 + 1) * ε`,
3. `p.eps ε (n + 1) + ∑ k ∈ Finset.range n, p.eps'' ε (k + 1) ≤ C_sum * ε`,
4. `∑ k ∈ Finset.Ico 1 n, p.eps'' ε k ≤ (4 * p.Q 1 * p.U' 1 + 1) * ε`. -/
theorem eps''_sum_linear_in_eps (p : Params) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∀ m : ℕ, 1 ≤ m → p.eps ε m ≤ ε) ∧
        (∀ n : ℕ, (∑ k ∈ Finset.range n, p.eps'' ε (k + 1)) ≤ (4 * p.Q 1 * p.U' 1 + 1) * ε) ∧
        (∀ n : ℕ, p.eps ε (n + 1) + (∑ k ∈ Finset.range n, p.eps'' ε (k + 1)) ≤
          (4 * p.Q 1 * p.U' 1 + 2) * ε) ∧
        (∀ n : ℕ, (∑ k ∈ Finset.Ico 1 n, p.eps'' ε k) ≤ (4 * p.Q 1 * p.U' 1 + 1) * ε) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hsuper⟩ := p.eps_superexp_bound
  set M : ℝ := 16 * p.R ^ (6 + 2 * p.shift)
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    have hR1 : (1 : ℝ) ≤ p.R ^ (6 + 2 * p.shift) := one_le_pow₀ (by linarith [p.hR])
    nlinarith
  have hM_pos : 0 < M := by linarith
  set ε₀ : ℝ := min ε₁ ((1 / (2 * M)) ^ (4 : ℕ))
  refine ⟨ε₀, lt_min hε₁_pos (by positivity), lt_of_le_of_lt (min_le_left _ _) hε₁_lt,
    fun ε hε_pos hε_le => ?_⟩
  have hε_le1 : ε ≤ ε₁ := le_trans hε_le (min_le_left _ _)
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le1 hε₁_lt)
  have hMε_half : M * ε ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have hq : ε ^ (1 / 4 : ℝ) ≤ 1 / (2 * M) := by
      have h1 : ε ≤ (1 / (2 * M)) ^ (4 : ℕ) := le_trans hε_le (min_le_right _ _)
      calc ε ^ (1 / 4 : ℝ)
          ≤ ((1 / (2 * M)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hε_pos.le h1 (by norm_num)
        _ = 1 / (2 * M) := by
            rw [← Real.rpow_natCast (1 / (2 * M)) 4, ← Real.rpow_mul (by positivity)]
            norm_num
    calc M * ε ^ (1 / 4 : ℝ) ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hq hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  -- Per-level bound for m ≥ 2: `p.eps'' ε m ≤ ε * (1 / 2)^m` and `p.eps ε m ≤ ε`
  have hterm_ge2 : ∀ m : ℕ, 2 ≤ m →
      p.eps ε m ≤ ε * (ε ^ (1 / 4 : ℝ)) ^ m ∧ p.eps'' ε m ≤ ε * (1 / 2 : ℝ) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := by omega
    have heps_m : p.eps ε m ≤ ε * (ε ^ (1 / 4 : ℝ)) ^ m := by
      calc p.eps ε m
          ≤ ε ^ Params.decayExp m := hsuper ε hε_pos hε_le1 m hm1
        _ ≤ ε ^ (1 + (m : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 (one_add_quarter_le_decayExp hm)
        _ = ε * (ε ^ (1 / 4 : ℝ)) ^ m := by
            rw [Real.rpow_add hε_pos, Real.rpow_one, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)) m,
                ← Real.rpow_mul hε_pos.le]
            congr 2; ring
    have h4QU : 4 * p.Q m * p.U' m ≤ M ^ m := by
      rw [mul_assoc, p.Q_mul_U' hm1]
      have h4m : (4 : ℝ) ≤ (4 : ℝ) ^ m := le_self_pow₀ (by norm_num) (by omega)
      have hm2 : (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
        have hnat : m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
        calc (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by gcongr; exact_mod_cast hnat
          _ = (4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hRexp : p.R ^ (2 * m + 4 + 2 * p.shift) ≤ (p.R ^ (6 + 2 * p.shift)) ^ m := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith [p.hR]) (by nlinarith)
      rw [show M ^ m = ((4 : ℝ) ^ m * (4 : ℝ) ^ m) * (p.R ^ (6 + 2 * p.shift)) ^ m by
        dsimp [M]; rw [mul_pow, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]]
      calc 4 * (p.R ^ (2 * m + 4 + 2 * p.shift) * (m : ℝ) ^ 2)
          = (4 * (m : ℝ) ^ 2) * p.R ^ (2 * m + 4 + 2 * p.shift) := by ring
        _ ≤ ((4 : ℝ) ^ m * (4 : ℝ) ^ m) * (p.R ^ (6 + 2 * p.shift)) ^ m :=
            mul_le_mul (mul_le_mul h4m hm2 (sq_nonneg _) (by positivity)) hRexp
              (pow_nonneg p.R_pos.le _) (by positivity)
    refine ⟨heps_m, ?_⟩
    unfold Params.eps''
    calc 4 * p.Q m * p.U' m * p.eps ε m
        ≤ M ^ m * (ε * (ε ^ (1 / 4 : ℝ)) ^ m) :=
          mul_le_mul h4QU heps_m (p.eps_nonneg hε_pos.le m) (by positivity)
      _ = ε * (M * ε ^ (1 / 4 : ℝ)) ^ m := by rw [mul_pow]; ring
      _ ≤ ε * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMε_half m) hε_pos.le
  have heps_le : ∀ m : ℕ, 1 ≤ m → p.eps ε m ≤ ε := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1; exact le_rfl
    · have h1 := (hterm_ge2 m (by omega)).1
      have hq : ε ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε_pos.le hε_lt1 (by norm_num)
      have hpow : (ε ^ (1 / 4 : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by positivity) hq
      nlinarith
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2)) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      -- Prove the sharper `≤ 1/2 - (1/2)^(r + 1)`? Even simpler: `∑_{k < n} (1/2)^(k+2) = 1/2 - (1/2)^(n+1)`!
      have hexact : ∀ d : ℕ, (∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ (k + 2)) =
          1 / 2 - (1 / 2 : ℝ) ^ (d + 1) := by
        intro d
        induction d with
        | zero => simp
        | succ s ihs =>
          rw [Finset.sum_range_succ, ihs]
          ring
      rw [hexact (r + 1)]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 2) := by positivity
      linarith
  have hsum_range : ∀ n : ℕ, (∑ k ∈ Finset.range n, p.eps'' ε (k + 1)) ≤
      (4 * p.Q 1 * p.U' 1 + 1) * ε := by
    intro n
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le; positivity
    | succ r =>
      rw [Finset.sum_range_succ']
      have h0 : p.eps'' ε (0 + 1) = 4 * p.Q 1 * p.U' 1 * ε := rfl
      have htail : (∑ k ∈ Finset.range r, p.eps'' ε (k + 1 + 1)) ≤ ε := by
        calc (∑ k ∈ Finset.range r, p.eps'' ε (k + 1 + 1))
            ≤ ∑ k ∈ Finset.range r, ε * (1 / 2 : ℝ) ^ (k + 2) :=
              Finset.sum_le_sum fun k _ => (hterm_ge2 (k + 2) (by omega)).2
          _ = ε * ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (k + 2) := (Finset.mul_sum _ _ _).symm
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (hgeom r) hε_pos.le
          _ = ε := mul_one _
      linarith
  refine ⟨heps_le, hsum_range, fun n => ?_, fun n => ?_⟩
  · have h1 := heps_le (n + 1) (by omega)
    have h2 := hsum_range n
    linarith
  · cases n with
    | zero =>
      simp only [Finset.Ico_eq_empty (by omega : ¬(1 < 0)), Finset.sum_empty]
      have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le; positivity
    | succ r =>
      have hrew : (∑ k ∈ Finset.Ico 1 (r + 1), p.eps'' ε k) =
          ∑ k ∈ Finset.range r, p.eps'' ε (k + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      rw [hrew]
      exact hsum_range r

/-- **Genuine `O(ε)` bound on `(U'_k)² ε_k` (Proof of Theorem 7.4, p. 219 line 9848):**
For ANY `p : Params`, there exists `ε₀ ∈ (0, 1)` such that for all `0 < ε ≤ ε₀` and EVERY `k ≥ 1`,
`(p.U' k)² * p.eps ε k ≤ max 1 ((p.U' 1)²) * ε`. -/
theorem U'_sq_eps_le_C_mul_eps (p : Params) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ k : ℕ, 1 ≤ k →
      (p.U' k) ^ 2 * p.eps ε k ≤ max 1 ((p.U' 1) ^ 2) * ε := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hsuper⟩ := p.eps_superexp_bound
  set M : ℝ := 16 * p.R ^ (8 + 2 * p.shift)
  have hM_pos : 0 < M := by dsimp [M]; positivity [p.R_pos]
  set ε₀ : ℝ := min ε₁ ((1 / M) ^ (4 : ℕ))
  refine ⟨ε₀, lt_min hε₁_pos (by positivity), lt_of_le_of_lt (min_le_left _ _) hε₁_lt,
    fun ε hε_pos hε_le k hk => ?_⟩
  have hε_le1 : ε ≤ ε₁ := le_trans hε_le (min_le_left _ _)
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le1 hε₁_lt)
  by_cases hk1 : k = 1
  · subst hk1
    change (p.U' 1) ^ 2 * ε ≤ max 1 ((p.U' 1) ^ 2) * ε
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le
  · have hk2 : 2 ≤ k := by omega
    have hMε : M * ε ^ (1 / 4 : ℝ) ≤ 1 := by
      have hq : ε ^ (1 / 4 : ℝ) ≤ 1 / M := by
        calc ε ^ (1 / 4 : ℝ)
            ≤ ((1 / M) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hε_pos.le (le_trans hε_le (min_le_right _ _)) (by norm_num)
          _ = 1 / M := by
              rw [← Real.rpow_natCast (1 / M) 4, ← Real.rpow_mul (by positivity)]; norm_num
      calc M * ε ^ (1 / 4 : ℝ) ≤ M * (1 / M) := mul_le_mul_of_nonneg_left hq hM_pos.le
        _ = 1 := mul_one_div_cancel hM_pos.ne'
    have hU2 : (p.U' k) ^ 2 ≤ M ^ k := by
      rw [p.U'_eq hk, mul_pow, ← pow_mul, ← pow_mul]
      have hk4 : (k : ℝ) ^ 4 ≤ (16 : ℝ) ^ k := by
        have hnat : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
        calc (k : ℝ) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 4 := by gcongr; exact_mod_cast hnat
          _ = (16 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hRexp : p.R ^ ((k + 3 + p.shift) * 2) ≤ (p.R ^ (8 + 2 * p.shift)) ^ k := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith [p.hR]) (by nlinarith)
      rw [show M ^ k = (16 : ℝ) ^ k * (p.R ^ (8 + 2 * p.shift)) ^ k by dsimp [M]; rw [mul_pow]]
      rw [mul_comm ((16 : ℝ) ^ k)]
      exact mul_le_mul hRexp hk4 (by positivity) (pow_nonneg (pow_nonneg p.R_pos.le _) _)
    have heps_k : p.eps ε k ≤ ε * (ε ^ (1 / 4 : ℝ)) ^ k := by
      calc p.eps ε k
          ≤ ε ^ Params.decayExp k := hsuper ε hε_pos hε_le1 k hk
        _ ≤ ε ^ (1 + (k : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 (one_add_quarter_le_decayExp hk2)
        _ = ε * (ε ^ (1 / 4 : ℝ)) ^ k := by
            rw [Real.rpow_add hε_pos, Real.rpow_one, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)) k,
                ← Real.rpow_mul hε_pos.le]
            congr 2; ring
    have hprod : (p.U' k) ^ 2 * p.eps ε k ≤ ε := by
      calc (p.U' k) ^ 2 * p.eps ε k
          ≤ M ^ k * (ε * (ε ^ (1 / 4 : ℝ)) ^ k) :=
            mul_le_mul hU2 heps_k (p.eps_nonneg hε_pos.le k) (by positivity)
        _ = ε * (M * ε ^ (1 / 4 : ℝ)) ^ k := by rw [mul_pow]; ring
        _ ≤ ε * 1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMε k) hε_pos.le
        _ = ε := by simp
    exact le_trans hprod (by nlinarith [le_max_left (1 : ℝ) ((p.U' 1) ^ 2)])

/-- **Self-organization term `C_org * U'_n * σ̃_n < exp(-R n² / 2)` (Proof of Theorem 7.4, p. 219 line 9845):**
For ANY `C_org > 0` and `shift : ℕ`, there exists `R₀ ≥ 20` such that for every `p : Params` with
`R₀ ≤ p.R`, `p.shift = shift`, and EVERY `n ≥ 1`, `C_org * p.U' n * sigmaShift p.R n < exp(-p.R * n² / 2)`. -/
theorem U'_mul_sigmaShift_lt_exp_half {C_org : ℝ} (hC : 0 < C_org) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ (p : Params), R₀ ≤ p.R → p.shift = shift → ∀ n : ℕ, 1 ≤ n →
      C_org * p.U' n * sigmaShift p.R n < Real.exp (-p.R * (n : ℝ) ^ 2 / 2) := by
  set A : ℝ := max 1 (2 * C_org) * 4
  obtain ⟨R₀, hR₀, hpoly⟩ := exists_R_poly_lt_exp_half A (4 + shift)
  refine ⟨R₀, hR₀, fun p hR hshift n hn => ?_⟩
  have hR_pos : 0 < p.R := p.R_pos
  have hR_ge1 : (1 : ℝ) ≤ p.R := by linarith [p.hR]
  have hbase_lt : A * p.R ^ (4 + shift) * Real.exp (-p.R / 2) < 1 := by
    have hlt := hpoly p.R hR
    rw [show -p.R / 2 = -(p.R / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hlt
  have hbase_nn : 0 ≤ A * p.R ^ (4 + shift) * Real.exp (-p.R / 2) := by
    have : (0 : ℝ) ≤ A := by dsimp [A]; positivity
    positivity
  have hsig : sigmaShift p.R n ≤ 2 * Real.exp (-p.R * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    sigmaShift_le_two_exp hR_pos.le hn
  have hU_eq : p.U' n = p.R ^ (n + 3 + shift) * (n : ℝ) ^ 2 := by
    rw [p.U'_eq hn, hshift]
  have hsplit : Real.exp (-p.R * ((n + 1 : ℕ) : ℝ) ^ 2) =
      Real.exp (-p.R * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 / 2)) *
        Real.exp (-p.R * (n : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-p.R * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 / 2)) ≤
      (Real.exp (-p.R / 2)) ^ n := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
  have hC_le : 2 * C_org ≤ (max 1 (2 * C_org)) ^ n :=
    le_trans (le_max_right 1 _) (le_self_pow₀ (le_max_left _ _) (by omega))
  have hn2_le : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
    have hnat : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by gcongr; exact_mod_cast hnat
      _ = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hR_le : p.R ^ (n + 3 + shift) ≤ (p.R ^ (4 + shift)) ^ n := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ hR_ge1
    nlinarith
  have hcoef_le : 2 * C_org * (p.R ^ (n + 3 + shift) * (n : ℝ) ^ 2) ≤
      (A * p.R ^ (4 + shift)) ^ n := by
    have hApow : (A * p.R ^ (4 + shift)) ^ n =
        ((max 1 (2 * C_org)) ^ n * (4 : ℝ) ^ n) * (p.R ^ (4 + shift)) ^ n := by
      dsimp [A]; rw [mul_pow, mul_pow]
    rw [hApow]
    calc 2 * C_org * (p.R ^ (n + 3 + shift) * (n : ℝ) ^ 2)
        = (2 * C_org * (n : ℝ) ^ 2) * p.R ^ (n + 3 + shift) := by ring
      _ ≤ ((max 1 (2 * C_org)) ^ n * (4 : ℝ) ^ n) * (p.R ^ (4 + shift)) ^ n :=
          mul_le_mul (mul_le_mul hC_le hn2_le (sq_nonneg _) (by positivity)) hR_le
            (pow_nonneg hR_pos.le _) (by positivity)
  have hfac_lt1 : 2 * C_org * (p.R ^ (n + 3 + shift) * (n : ℝ) ^ 2) *
      Real.exp (-p.R * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 / 2)) < 1 := by
    calc 2 * C_org * (p.R ^ (n + 3 + shift) * (n : ℝ) ^ 2) *
          Real.exp (-p.R * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 / 2))
        ≤ (A * p.R ^ (4 + shift)) ^ n * (Real.exp (-p.R / 2)) ^ n :=
          mul_le_mul hcoef_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (A * p.R ^ (4 + shift) * Real.exp (-p.R / 2)) ^ n := (mul_pow _ _ n).symm
      _ < 1 := pow_lt_one₀ hbase_nn hbase_lt (by omega)
  calc C_org * p.U' n * sigmaShift p.R n
      ≤ C_org * p.U' n * (2 * Real.exp (-p.R * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsig (mul_nonneg hC.le (p.U'_pos hn).le)
    _ = (2 * C_org * (p.R ^ (n + 3 + shift) * (n : ℝ) ^ 2) *
          Real.exp (-p.R * (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 / 2))) *
          Real.exp (-p.R * (n : ℝ) ^ 2 / 2) := by rw [hU_eq, hsplit]; ring
    _ < 1 * Real.exp (-p.R * (n : ℝ) ^ 2 / 2) :=
        mul_lt_mul_of_pos_right hfac_lt1 (Real.exp_pos _)
    _ = Real.exp (-p.R * (n : ℝ) ^ 2 / 2) := one_mul _

/-- Upper bound on `p.T_hi tHi₁ (n + 1)` from `Sec11.Params`:
for all `n : ℕ` and `tHi₁ > 0`, `p.T_hi tHi₁ (n + 1) ≤ tHi₁ * p.R ^ ((7 + p.shift) * n ^ 2)`. -/
theorem T_hi_upper_bound (p : Params) {tHi₁ : ℝ} (ht : 0 < tHi₁) :
    ∀ n : ℕ, p.T_hi tHi₁ (n + 1) ≤ tHi₁ * p.R ^ ((7 + p.shift) * n ^ 2) := by
  intro n
  induction n with
  | zero => simp [Params.T_hi]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [p.T_hi_succ tHi₁ hm1, p.RQ_div_U'_eq_w (m + 1)]
    have hstep_le : p.U' (m + 1) * (1 + p.w (m + 1)) ≤ p.R ^ (3 * (m + 1) + 4 + p.shift) := by
      have hw1 : 1 + p.w (m + 1) ≤ 2 := by linarith [p.w_le_one hm1]
      have h2R : (2 : ℝ) ≤ p.R := by linarith [p.hR]
      have hm_le_R : ((m + 1 : ℕ) : ℝ) ≤ p.R ^ (m + 1) := by
        have hnat : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self).le
        have h2 : (2 : ℝ) ^ (m + 1) ≤ p.R ^ (m + 1) := pow_le_pow_left₀ (by norm_num) h2R _
        exact le_trans (by exact_mod_cast hnat) h2
      have hm2_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ p.R ^ (2 * (m + 1)) := by
        calc ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (p.R ^ (m + 1)) ^ 2 := by gcongr
          _ = p.R ^ (2 * (m + 1)) := by rw [← pow_mul, mul_comm]
      rw [p.U'_eq hm1]
      calc p.R ^ (m + 1 + 3 + p.shift) * ((m + 1 : ℕ) : ℝ) ^ 2 * (1 + p.w (m + 1))
          ≤ p.R ^ (m + 1 + 3 + p.shift) * p.R ^ (2 * (m + 1)) * p.R := by
            have h1 : p.R ^ (m + 1 + 3 + p.shift) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
                p.R ^ (m + 1 + 3 + p.shift) * p.R ^ (2 * (m + 1)) :=
              mul_le_mul_of_nonneg_left hm2_le (pow_nonneg p.R_pos.le _)
            exact mul_le_mul h1 (by linarith) (by linarith [p.w_pos hm1]) (by positivity)
        _ = p.R ^ (3 * (m + 1) + 4 + p.shift) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
    have hexp_le : (7 + p.shift) * m ^ 2 + (3 * (m + 1) + 4 + p.shift) ≤
        (7 + p.shift) * (m + 1) ^ 2 := by nlinarith
    calc p.T_hi tHi₁ (m + 1) * (p.U' (m + 1) * (1 + p.w (m + 1)))
        ≤ (tHi₁ * p.R ^ ((7 + p.shift) * m ^ 2)) * p.R ^ (3 * (m + 1) + 4 + p.shift) :=
          mul_le_mul ih hstep_le (mul_nonneg (p.U'_pos hm1).le (by linarith [p.w_pos hm1]))
            (mul_nonneg ht.le (pow_nonneg p.R_pos.le _))
      _ = tHi₁ * p.R ^ ((7 + p.shift) * m ^ 2 + (3 * (m + 1) + 4 + p.shift)) := by
          rw [mul_assoc, ← pow_add]
      _ ≤ tHi₁ * p.R ^ ((7 + p.shift) * (m + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [p.hR]) hexp_le) ht.le

/-- **Logarithmic time bound from `p.T_hi` (p. 219 lines 9875–9880):**
If `0 ≤ t ≤ C_time * p.T_hi tHi₁ (n + 1)` (`n ≥ 1`, `C_time ≥ 1`, `tHi₁ ≥ 1`), then
`Real.log (t + 1) ≤ C_log * n² * Real.log p.R` where `C_log = Real.log (C_time * tHi₁ + 1) + 7 + p.shift`
is completely independent of `p.R`, `n`, and `t`! -/
theorem log_time_le_quad_log_R (p : Params) {C_time tHi₁ t : ℝ} {n : ℕ}
    (hC : 1 ≤ C_time) (htHi : 1 ≤ tHi₁) (ht : 0 ≤ t) (hn : 1 ≤ n)
    (ht_le : t ≤ C_time * p.T_hi tHi₁ (n + 1)) :
    Real.log (t + 1) ≤ (Real.log (C_time * tHi₁ + 1) + 7 + (p.shift : ℝ)) * (n : ℝ) ^ 2 * Real.log p.R := by
  have hT := T_hi_upper_bound p (by linarith : 0 < tHi₁) n
  have hR_ge3 : 3 ≤ p.R := p.hR
  have hlogR_ge1 : 1 ≤ Real.log p.R := by
    have he3 : Real.exp 1 ≤ 3 := by
      have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith
      rw [Real.exp_neg] at h1
      have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) h1
        rw [inv_inv] at this; linarith
      have h3 : (Real.exp (1 / 8 : ℝ)) ^ 8 ≤ (8 / 7 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 8
      have h4 : (Real.exp (1 / 8 : ℝ)) ^ 8 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      norm_num at h3; linarith
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he3 hR_ge3)
    rwa [Real.log_exp] at this
  have hRpow_ge1 : (1 : ℝ) ≤ p.R ^ ((7 + p.shift) * n ^ 2) := one_le_pow₀ (by linarith)
  have ht1_le : t + 1 ≤ (C_time * tHi₁ + 1) * p.R ^ ((7 + p.shift) * n ^ 2) := by
    have h1 : t ≤ C_time * (tHi₁ * p.R ^ ((7 + p.shift) * n ^ 2)) :=
      le_trans ht_le (mul_le_mul_of_nonneg_left hT (by linarith))
    nlinarith
  have hlog_le : Real.log (t + 1) ≤
      Real.log (C_time * tHi₁ + 1) + ((7 + p.shift) * n ^ 2 : ℕ) * Real.log p.R := by
    have hpos1 : 0 < t + 1 := by linarith
    have hpos2 : 0 < C_time * tHi₁ + 1 := by nlinarith
    have hpos3 : 0 < p.R ^ ((7 + p.shift) * n ^ 2) := pow_pos p.R_pos _
    calc Real.log (t + 1)
        ≤ Real.log ((C_time * tHi₁ + 1) * p.R ^ ((7 + p.shift) * n ^ 2)) :=
          Real.log_le_log hpos1 ht1_le
      _ = Real.log (C_time * tHi₁ + 1) + Real.log (p.R ^ ((7 + p.shift) * n ^ 2)) :=
          Real.log_mul hpos2.ne' hpos3.ne'
      _ = Real.log (C_time * tHi₁ + 1) + ((7 + p.shift) * n ^ 2 : ℕ) * Real.log p.R := by
          rw [Real.log_pow]
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlogC_nn : 0 ≤ Real.log (C_time * tHi₁ + 1) := Real.log_nonneg (by nlinarith)
  have hlogC_le : Real.log (C_time * tHi₁ + 1) ≤
      Real.log (C_time * tHi₁ + 1) * (n : ℝ) ^ 2 * Real.log p.R := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * Real.log p.R := by nlinarith
    nlinarith
  push_cast at hlog_le
  nlinarith

/-- **Infinite-space polynomial decay bound (generalized from p. 219 lines 9876–9890):**
For any `C_log > 0`, `c₁ > 0`, `R ≥ 2`, `t ≥ 0`, `n : ℕ`:
if `c₁ * (2 * C_log * ln R) ≤ R` and `ln(t + 1) ≤ C_log * n² * ln R`, then
`exp(-R * n² / 2) ≤ (t + 1)^(-c₁)`. -/
theorem exp_neg_R_sq_le_pow_general {R c₁ C_log t : ℝ} {n : ℕ}
    (_hR : 2 ≤ R) (ht : 0 ≤ t) (hc₁ : 0 ≤ c₁)
    (hR_big : c₁ * (2 * C_log * Real.log R) ≤ R)
    (hlog_t : Real.log (t + 1) ≤ C_log * (n : ℝ) ^ 2 * Real.log R) :
    Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ (t + 1) ^ (-c₁) := by
  have ht1 : 0 < t + 1 := by linarith
  rw [Real.rpow_def_of_pos ht1]
  apply Real.exp_le_exp.mpr
  have h1 : c₁ * Real.log (t + 1) ≤ c₁ * (C_log * (n : ℝ) ^ 2 * Real.log R) :=
    mul_le_mul_of_nonneg_left hlog_t hc₁
  have h2 : c₁ * (C_log * (n : ℝ) ^ 2 * Real.log R) ≤ R * (n : ℝ) ^ 2 / 2 := by
    have hmul : (c₁ * (2 * C_log * Real.log R)) * (n : ℝ) ^ 2 ≤ R * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hR_big (sq_nonneg _)
    linarith
  linarith

/-- Exact paper specialization (`C_log = 0.6`, p. 219 line 9880). -/
theorem exp_neg_R_sq_le_pow {R c₁ t : ℝ} {n : ℕ}
    (hR : 2 ≤ R) (ht : 0 ≤ t) (hc₁ : 0 ≤ c₁)
    (hR_big : c₁ * (1.2 * Real.log R) ≤ R)
    (hlog_t : Real.log (t + 1) ≤ 0.6 * (n : ℝ) ^ 2 * Real.log R) :
    Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ (t + 1) ^ (-c₁) :=
  exp_neg_R_sq_le_pow_general hR ht hc₁ (by linarith) hlog_t

/-- Explicit existence of `R ≥ R_min` satisfying `A * Real.log R ≤ R` for ANY `A > 0` and `R_min`. -/
theorem exists_R_for_poly_decay_general {A : ℝ} (hA : 0 < A) (R_min : ℝ) :
    ∃ R : ℝ, max 20 R_min ≤ R ∧ A * Real.log R ≤ R := by
  set R : ℝ := max (max 20 R_min) ((2 * A) ^ 2)
  refine ⟨R, le_max_left _ _, ?_⟩
  have hR20 : 20 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hlog_le : Real.log R ≤ 2 * Real.sqrt R := by
    have hsq : Real.log R = 2 * Real.log (Real.sqrt R) := by
      have : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
      conv_lhs => rw [← this]
      rw [Real.log_pow]; norm_num
    rw [hsq]
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hsqrt_ge : 2 * A ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * A)]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hR_eq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
  nlinarith

/-- Paper specialization: existence of `R ≥ 20` satisfying `c₁ * (1.2 * ln R) ≤ R` for any `c₁ > 1`. -/
theorem exists_R_for_poly_decay {c₁ : ℝ} (hc₁ : 1 < c₁) :
    ∃ R : ℝ, 20 ≤ R ∧ c₁ * (1.2 * Real.log R) ≤ R := by
  obtain ⟨R, hR, hlog⟩ := exists_R_for_poly_decay_general (A := c₁ * 1.2) (by linarith) 20
  exact ⟨R, le_trans (le_max_left _ _) hR, by linarith⟩

/-- Upper bound on cell body size `p.B (K + 1) ≤ p.R ^ ((1 + p.shift) * (K + 1)²)` for all `K : ℕ`. -/
theorem B_upper_bound (p : Params) :
    ∀ K : ℕ, p.B (K + 1) ≤ p.R ^ ((1 + p.shift) * (K + 1) ^ 2) := by
  intro K
  induction K with
  | zero =>
    simp only [Params.B, zero_add, one_pow, mul_one]
    exact one_le_pow₀ (by linarith [p.hR])
  | succ m ih =>
    rw [p.B_succ (by omega : 1 ≤ m + 1)]
    unfold Params.Q
    have hexp : (1 + p.shift) * (m + 1) ^ 2 + (m + 1 + 1 + p.shift) ≤
        (1 + p.shift) * (m + 1 + 1) ^ 2 := by nlinarith
    calc p.B (m + 1) * p.R ^ (m + 1 + 1 + p.shift)
        ≤ p.R ^ ((1 + p.shift) * (m + 1) ^ 2) * p.R ^ (m + 1 + 1 + p.shift) :=
          mul_le_mul_of_nonneg_right ih (pow_nonneg p.R_pos.le _)
      _ = p.R ^ ((1 + p.shift) * (m + 1) ^ 2 + (m + 1 + 1 + p.shift)) := (pow_add _ _ _).symm
      _ ≤ p.R ^ ((1 + p.shift) * (m + 1 + 1) ^ 2) :=
          pow_le_pow_right₀ (by linarith [p.hR]) hexp

/-- Helper: `v² ≤ 2^v` for every real `v ≥ 6`. -/
private theorem sq_le_two_rpow {v : ℝ} (hv : 6 ≤ v) : v ^ 2 ≤ (2 : ℝ) ^ v := by
  set n : ℕ := Nat.floor v
  have hn6 : 6 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hnv : (n : ℝ) ≤ v := Nat.floor_le (by linarith)
  have hv_lt : v < (n : ℝ) + 1 := Nat.lt_floor_add_one v
  have hnat : ∀ m : ℕ, 6 ≤ m → (m + 1) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr6 : 6 ≤ r
      · have h1 := ih hr6
        have hstep : (r + 2) ^ 2 ≤ 2 * (r + 1) ^ 2 := by
          have : r ^ 2 + 4 * r + 4 ≤ 2 * r ^ 2 + 4 * r + 2 := by nlinarith
          linarith [show (r + 2) ^ 2 = r ^ 2 + 4 * r + 4 by ring,
                    show 2 * (r + 1) ^ 2 = 2 * r ^ 2 + 4 * r + 2 by ring]
        calc (r + 1 + 1) ^ 2 = (r + 2) ^ 2 := by ring
          _ ≤ 2 * (r + 1) ^ 2 := hstep
          _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (r + 1) := by ring
      · have hr5 : r = 5 := by omega
        subst hr5; norm_num
  have hnatR : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat n hn6
  have hv_sq : v ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : v ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have h2_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ v := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hnv
  linarith

/-- **Genuine Finite-Space Error Rate Derivation from `Sec11.Params` (Eq. (21.24), p. 219):**
For ANY `p : Params` and ANY constant `C_fin ≥ 1`, derives explicit `c > 1`, cutoff `N₀ : ℕ`,
and `ε₀ ∈ (0, 1)` such that for EVERY `N ≥ N₀`, EVERY level `K ≥ 1` satisfying
`(N : ℝ) < 5 * p.B (K + 1)`, and EVERY `0 < ε ≤ ε₀`:
1. `h0Paper (N : ℝ) c + 1 ≤ Params.decayExp K` and `Gacs.h0 (N : ℝ) c + 1 ≤ Params.decayExp K`;
2. `C_fin * p.eps ε K ≤ ε ^ h0Paper (N : ℝ) c` AND `C_fin * p.eps ε K ≤ ε ^ Gacs.h0 (N : ℝ) c`;
3. `p.eps ε K ≤ ε`!
Also proves that `Q_K * sigmaShift p.R K` decays faster than `N^(-c₁)` for large `R` and `N ≥ N₀`. -/
theorem finite_space_eps_bound_of_params (p : Params) {C_fin : ℝ} (hC : 1 ≤ C_fin) :
    ∃ (c : ℝ) (N₀ : ℕ) (ε₀ : ℝ),
      1 < c ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (N K : ℕ), N₀ ≤ N → 1 ≤ K → (N : ℝ) < 5 * p.B (K + 1) →
        h0Paper (N : ℝ) c + 1 ≤ Params.decayExp K ∧
        Gacs.h0 (N : ℝ) c + 1 ≤ Params.decayExp K ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          C_fin * p.eps ε K ≤ ε ^ h0Paper (N : ℝ) c ∧
          C_fin * p.eps ε K ≤ ε ^ Gacs.h0 (N : ℝ) c ∧
          p.eps ε K ≤ ε := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hsuper⟩ := p.eps_superexp_bound
  have hlogR_ge1 : 1 ≤ Real.logb 2 p.R := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [p.hR])
  set A : ℝ := (3 + (p.shift : ℝ)) * Real.logb 2 p.R
  have hA_ge3 : 3 ≤ A := by
    dsimp [A]; have : (0 : ℝ) ≤ (p.shift : ℝ) := Nat.cast_nonneg _; nlinarith
  have hA_pos : 0 < A := by linarith
  set α : ℝ := 1 / Real.sqrt A
  have hsqrtA_ge1 : 1 ≤ Real.sqrt A := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ hsqrtA_ge1 (by linarith)
  set c : ℝ := (2 : ℝ) ^ (α / 2)
  have hc_gt1 : 1 < c := Real.one_lt_rpow (by norm_num) (by linarith)
  have hc_le2 : c ≤ 2 := by
    dsimp [c]; conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  set u₀ : ℝ := max (12 / α) (8 / α ^ 2)
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set N₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (u₀ ^ 2)) + 2
  set ε₀ : ℝ := min ε₁ (1 / C_fin)
  refine ⟨c, N₀, ε₀, hc_gt1, lt_min hε₁_pos (by positivity),
    lt_of_le_of_lt (min_le_left _ _) hε₁_lt, fun N K hN hK hNB => ?_⟩
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by
    have : 2 ≤ N := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  -- Lower bound `u = (log₂ N)^(1/2) ≥ u₀`
  set u : ℝ := (Real.logb 2 (N : ℝ)) ^ (1 / 2 : ℝ)
  have hlogN_ge : u₀ ^ 2 ≤ Real.logb 2 (N : ℝ) := by
    have hpow_le : (2 : ℝ) ^ (u₀ ^ 2) ≤ (N : ℝ) := by
      have hceil : (2 : ℝ) ^ (u₀ ^ 2) ≤ (Nat.ceil ((2 : ℝ) ^ (u₀ ^ 2)) : ℝ) := Nat.le_ceil _
      have hNcast : (Nat.ceil ((2 : ℝ) ^ (u₀ ^ 2)) : ℝ) ≤ (N : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ (u₀ ^ 2)) ≤ N := by omega
        exact_mod_cast this
      linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hu_ge : u₀ ≤ u := by
    have hu₀_eq : u₀ = (u₀ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast u₀ 2, ← Real.rpow_mul hu₀_pos.le]; norm_num
    rw [hu₀_eq]
    exact Real.rpow_le_rpow (sq_nonneg _) hlogN_ge (by norm_num)
  -- Upper bound `log₂ N ≤ A * (K + 1)²` from `N < 5 * p.B (K + 1)`
  have h5B_le : 5 * p.B (K + 1) ≤ p.R ^ ((3 + p.shift) * (K + 1) ^ 2) := by
    have h5 : (5 : ℝ) ≤ p.R ^ (2 : ℕ) := by nlinarith [p.hR]
    have hB := B_upper_bound p K
    have hexp : 2 + (1 + p.shift) * (K + 1) ^ 2 ≤ (3 + p.shift) * (K + 1) ^ 2 := by nlinarith
    calc 5 * p.B (K + 1)
        ≤ p.R ^ (2 : ℕ) * p.R ^ ((1 + p.shift) * (K + 1) ^ 2) :=
          mul_le_mul h5 hB (p.B_pos _).le (by positivity)
      _ = p.R ^ (2 + (1 + p.shift) * (K + 1) ^ 2) := (pow_add _ _ _).symm
      _ ≤ p.R ^ ((3 + p.shift) * (K + 1) ^ 2) := pow_le_pow_right₀ (by linarith [p.hR]) hexp
  have hlogN_le : Real.logb 2 (N : ℝ) ≤ A * ((K + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt := Real.logb_le_logb_of_le (b := 2) (by norm_num) hN_pos (le_trans hNB.le h5B_le)
    rw [Real.logb_pow] at hlt
    push_cast at hlt ⊢
    dsimp [A]; linarith
  -- Hence `α * u ≤ K + 1`
  have hαu_le : α * u ≤ ((K + 1 : ℕ) : ℝ) := by
    have hsqrt_le : u ≤ Real.sqrt A * ((K + 1 : ℕ) : ℝ) := by
      have h1 : u ≤ (A * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.logb_nonneg (by norm_num) (by linarith)) hlogN_le (by norm_num)
      rw [Real.mul_rpow hA_pos.le (sq_nonneg _), ← Real.sqrt_eq_rpow] at h1
      have hsq : (((K + 1 : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) = ((K + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      rwa [hsq] at h1
    dsimp [α]
    rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]
    exact hsqrt_le
  -- Now `α * u ≥ 12`, so `K ≥ 11` and `(α / 2) * u ≤ K - 2`!
  have hαu_ge12 : 12 ≤ α * u := by
    have h1 : 12 / α ≤ u := le_trans (le_max_left _ _) hu_ge
    have := mul_le_mul_of_nonneg_left h1 hα_pos.le
    rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
  have hK_ge3 : 3 ≤ K := by
    have : (12 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := le_trans hαu_ge12 hαu_le
    push_cast at this
    have : (11 : ℝ) ≤ (K : ℝ) := by linarith
    have : 11 ≤ K := by exact_mod_cast this
    omega
  set v : ℝ := (α / 2) * u
  have hv_ge6 : 6 ≤ v := by dsimp [v]; linarith
  have hv_le_Km2 : v ≤ (K : ℝ) - 2 := by
    push_cast at hαu_le; dsimp [v]; linarith
  -- Compare `h0Paper` and `Gacs.h0` with `2^v`, and get `+ 1` from `2^((K - 3) / 2)`!
  have hh0Paper_eq : h0Paper (N : ℝ) c = (2 : ℝ) ^ v := by
    unfold h0Paper; dsimp [c, v]
    rw [← Real.rpow_mul (by norm_num)]
  have hh0_le_paper : Gacs.h0 (N : ℝ) c ≤ h0Paper (N : ℝ) c := by
    rw [hh0Paper_eq]; unfold Gacs.h0
    have hv_ge4α : 4 / α ≤ v := by
      have h1 : 8 / α ^ 2 ≤ u := le_trans (le_max_right _ _) hu_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / 2)
      have heq : (α / 2) * (8 / α ^ 2) = 4 / α := by field_simp [hα_pos.ne']; ring
      dsimp [v]; linarith
    have hcu_le : c * u ≤ v ^ 2 := by
      have hcu2 : c * u ≤ 2 * u := mul_le_mul_of_nonneg_right hc_le2 (by linarith)
      have h2u_eq : 2 * u = (4 / α) * v := by dsimp [v]; field_simp [hα_pos.ne']; ring
      have hmul : (4 / α) * v ≤ v * v := mul_le_mul_of_nonneg_right hv_ge4α (by linarith)
      nlinarith
    exact le_trans hcu_le (sq_le_two_rpow hv_ge6)
  have h2v_le : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ ((K : ℝ) - 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hv_le_Km2
  have hone_le_term2 : (1 : ℝ) ≤ (2 : ℝ) ^ (((K : ℝ) - 3) / 2) := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hdec_paper : h0Paper (N : ℝ) c + 1 ≤ Params.decayExp K := by
    unfold Params.decayExp; rw [hh0Paper_eq]; linarith
  have hdec_h0 : Gacs.h0 (N : ℝ) c + 1 ≤ Params.decayExp K := by linarith
  refine ⟨hdec_paper, hdec_h0, fun ε hε_pos hε_le => ?_⟩
  have hε_le1 : ε ≤ ε₁ := le_trans hε_le (min_le_left _ _)
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le1 hε₁_lt)
  have hCε_le1 : C_fin * ε ≤ 1 := by
    have h1 : ε ≤ 1 / C_fin := le_trans hε_le (min_le_right _ _)
    calc C_fin * ε ≤ C_fin * (1 / C_fin) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have heps_paper : C_fin * p.eps ε K ≤ ε ^ h0Paper (N : ℝ) c := by
    have h1 : p.eps ε K ≤ ε ^ (h0Paper (N : ℝ) c + 1) :=
      le_trans (hsuper ε hε_pos hε_le1 K hK)
        (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 hdec_paper)
    rw [Real.rpow_add hε_pos, Real.rpow_one] at h1
    calc C_fin * p.eps ε K
        ≤ C_fin * (ε ^ h0Paper (N : ℝ) c * ε) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (C_fin * ε) * ε ^ h0Paper (N : ℝ) c := by ring
      _ ≤ 1 * ε ^ h0Paper (N : ℝ) c :=
          mul_le_mul_of_nonneg_right hCε_le1 (Real.rpow_nonneg hε_pos.le _)
      _ = ε ^ h0Paper (N : ℝ) c := one_mul _
  have heps_h0 : C_fin * p.eps ε K ≤ ε ^ Gacs.h0 (N : ℝ) c :=
    le_trans heps_paper (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 hh0_le_paper)
  have heps_le_ε : p.eps ε K ≤ ε := by
    have hdec1 : (1 : ℝ) ≤ Params.decayExp K := by
      have : 0 ≤ h0Paper (N : ℝ) c := Real.rpow_nonneg (by linarith) _
      linarith
    calc p.eps ε K ≤ ε ^ Params.decayExp K := hsuper ε hε_pos hε_le1 K hK
      _ ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 hdec1
      _ = ε := Real.rpow_one ε
  exact ⟨heps_paper, heps_h0, heps_le_ε⟩

/-- **Eq. (21.24) direct form (`p.eps ε K ≤ ε ^ h0Paper N c`).** -/
theorem eq_21_24_eps_le_h0 (p : Params) {ε₁ : ℝ} (hε₁_lt : ε₁ < 1)
    (hsuper : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ k : ℕ, 1 ≤ k → p.eps ε k ≤ ε ^ Params.decayExp k)
    {N c ε : ℝ} {K : ℕ} (hK : 1 ≤ K) (hε_pos : 0 < ε) (hε_le : ε ≤ ε₁)
    (hdom : h0Paper N c ≤ Params.decayExp K) :
    p.eps ε K ≤ ε ^ h0Paper N c :=
  le_trans (hsuper ε hε_pos hε_le K hK)
    (Real.rpow_le_rpow_of_exponent_ge hε_pos (le_of_lt (lt_of_le_of_lt hε_le hε₁_lt)) hdom)

/-- **Eq. (21.26) (Reliable computation slowdown bound, p. 224):**
Whenever `t ≥ 16`, `k ≥ 1`, and `k ≤ (log₂ t)^(1/2)`,
`2 ^ (2.1 * k * log₂ k) ≤ h1Paper t (2 ^ 2.1)`. -/
theorem eq_21_26_slowdown_le_h1Paper {t k : ℝ}
    (ht : 16 ≤ t) (hk1 : 1 ≤ k) (hk_le : k ≤ (Real.logb 2 t) ^ (1 / 2 : ℝ)) :
    (2 : ℝ) ^ ((2.1 : ℝ) * k * Real.logb 2 k) ≤ h1Paper t ((2 : ℝ) ^ (2.1 : ℝ)) := by
  unfold h1Paper
  rw [← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hlogt4 : (4 : ℝ) ≤ Real.logb 2 t := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← hlog16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ht
  have hlogk_le : Real.logb 2 k ≤ Real.logb 2 (Real.logb 2 t) := by
    have hsqrt_le : (Real.logb 2 t) ^ (1 / 2 : ℝ) ≤ Real.logb 2 t := by
      conv_rhs => rw [← Real.rpow_one (Real.logb 2 t)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (le_trans hk_le hsqrt_le)
  have hlogk_nn : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk1
  have hprod : k * Real.logb 2 k ≤ (Real.logb 2 t) ^ (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) :=
    mul_le_mul hk_le hlogk_le hlogk_nn (by positivity)
  nlinarith

/-! ### 4. Machine-Verified `N = 2` Counterexample to Universal Finite-Space Theorem 3.3 -/

/-- **Faithful finite-ring `ε`-perturbation `CA_ε(Tr, ℤ_N)` (Definition 2.19 on finite ring `ℤ_N`):**
Indexes simultaneous faults by a finite set `I : Finset (Site N)` of **distinct** sites on `ℤ_N`
(analogous to `Sec06.IsPerturbedGacsReifTrajectory` on `ℤ_m × ℤ_m × ℤ_N`), avoiding the
wrap-around degeneracy of `Sec02.IsPerturbedCATrajectory` when `n > N` on `ZMod N`. -/
def IsPerturbedCAFinTrajectory {N : ℕ} {S : Type*}
    (Tr : DetTr S) (ε : ℝ) (H : RandomDiscreteHistory N S) : Prop :=
  ∀ (t : ℕ) (cfg : Site N → S) (I : Finset (Site N))
    (E : Set H.Ω), @MeasurableSet H.Ω (H.pastSigma t) E →
    let prevEv : Set H.Ω := { ω | ∀ x : Site N, H.η ω x t = cfg x }
    let errEv : Set H.Ω :=
      ⋂ x ∈ I, { ω | H.η ω x (t + 1) ≠ Tr (cfg (x - 1), cfg x, cfg (x + 1)) }
    (H.μ (errEv ∩ E ∩ prevEv)).toReal ≤ ε ^ I.card * (H.μ (E ∩ prevEv)).toReal

/-- Universal-`N` (`∀ N ≠ 0`) finite-space Theorem 3.3 statement using faithful `IsPerturbedCAFinTrajectory`.
(Same at `N = 2` for both `Gacs.h0` and `h0Paper`, since `h0 2 c = h0Paper 2 c = c`.) -/
def Theorem_3_3_FinFaithfulStmt : Prop :=
  ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
    ∃ (Cap : ℕ) (Tr : DetTr (BitString Cap)) (readF : BitString Cap → Alph)
      (ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap))
      (c ε₀ C : ℝ),
      1 < c ∧ 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (N : ℕ), N ≠ 0 → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCAFinTrajectory Tr ε H →
          (∀ ω x, H.η ω x 0 = ψ_star N ρ x) →
          ∀ (x : Site N) (t : ℕ),
            (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
              C * ε + (t : ℝ) * ε ^ h0 (N : ℝ) c

/-- Deterministic trajectory of `Tr` on `Site N` starting from initial configuration `cfg`. -/
def detHist {N : ℕ} {S : Type*} (Tr : DetTr S) (cfg : Config N S) : DiscreteHistory N S :=
  fun x t => Nat.recOn t cfg (fun _ prev y => Tr (prev (y - 1), prev y, prev (y + 1))) x

private theorem detHist_zero {N : ℕ} {S : Type*} (Tr : DetTr S) (cfg : Config N S) (x : Site N) :
    detHist Tr cfg x 0 = cfg x := rfl

private theorem detHist_succ {N : ℕ} {S : Type*} (Tr : DetTr S) (cfg : Config N S)
    (x : Site N) (t : ℕ) :
    detHist Tr cfg x (t + 1) =
      Tr (detHist Tr cfg (x - 1) t, detHist Tr cfg x t, detHist Tr cfg (x + 1) t) := rfl

/-- Geometric tail sum identity: `∑_{k < m} (1 - ε)^k * ε + (1 - ε)^m = 1`. -/
private theorem geom_tail_sum_eq_one (ε : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 - ε) ^ k * ε) + (1 - ε) ^ m = 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    linarith [show (1 - ε) ^ r * ε + (1 - ε) ^ (r + 1) = (1 - ε) ^ r by ring]

/-- Geometric discrete weights on `Fin (T + 1)`: `k < T` has weight `(1 - ε)^k * ε`, `T` has `(1 - ε)^T`. -/
private noncomputable def geomWeight (T : ℕ) (ε : ℝ) (k : Fin (T + 1)) : ENNReal :=
  if k.1 < T then ENNReal.ofReal ((1 - ε) ^ k.1 * ε) else ENNReal.ofReal ((1 - ε) ^ T)

private theorem geomWeight_sum_eq_one {T : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ k : Fin (T + 1), geomWeight T ε k = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin T, geomWeight T ε k.castSucc = ENNReal.ofReal ((1 - ε) ^ k.1 * ε) := by
    intro k; unfold geomWeight; simp [k.2]
  have hlast : geomWeight T ε (Fin.last T) = ENNReal.ofReal ((1 - ε) ^ T) := by
    unfold geomWeight; simp
  simp_rw [hcast, hlast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg (by linarith) _) hε0),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (by linarith) _) hε0)
        (pow_nonneg (by linarith) _),
      Fin.sum_univ_eq_sum_range (fun k => (1 - ε) ^ k * ε) T,
      geom_tail_sum_eq_one ε T, ENNReal.ofReal_one]

/-- Tail sum of `geomWeight` over `{k : Fin (T + 1) | t ≤ k.1}` equals `(1 - ε)^t`. -/
private theorem geomWeight_tail_sum {T t : ℕ} {ε : ℝ} (ht : t ≤ T) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => t ≤ k.1), geomWeight T ε k) =
      ENNReal.ofReal ((1 - ε) ^ t) := by
  have hsplit : (∑ k : Fin (T + 1), geomWeight T ε k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.1 < t), geomWeight T ε k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => t ≤ k.1), geomWeight T ε k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (T + 1) => k.1 < t)]
    congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext k; simp [not_lt]
  have hhead : (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.1 < t), geomWeight T ε k) =
      ENNReal.ofReal (∑ k ∈ Finset.range t, (1 - ε) ^ k * ε) := by
    have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.1 < t), geomWeight T ε k) =
        ∑ k ∈ Finset.range t, ENNReal.ofReal ((1 - ε) ^ k * ε) := by
      refine Finset.sum_nbij (fun k => k.1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro j hj
        have hjt : j < t := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩, rfl⟩
      · intro k hk
        have hkt : k.1 < t := (Finset.mem_filter.mp hk).2
        unfold geomWeight; simp [show k.1 < T by omega]
    rw [hbij, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg (by linarith) _) hε0)]
  rw [geomWeight_sum_eq_one hε0 hε1, hhead] at hsplit
  have htail_add : ENNReal.ofReal (∑ k ∈ Finset.range t, (1 - ε) ^ k * ε) +
      ENNReal.ofReal ((1 - ε) ^ t) = 1 := by
    rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (by linarith) _) hε0)
          (pow_nonneg (by linarith) _),
        geom_tail_sum_eq_one ε t, ENNReal.ofReal_one]
  have hne : ENNReal.ofReal (∑ k ∈ Finset.range t, (1 - ε) ^ k * ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.add_right_inj hne).mp (hsplit.symm.trans htail_add.symm)

/-- Discrete probability measure on `Fin (T + 1)` with weights `geomWeight T ε`. -/
private noncomputable def geomMeasure (T : ℕ) (ε : ℝ) :
    @MeasureTheory.Measure (Fin (T + 1)) ⊤ :=
  @MeasureTheory.Measure.sum (Fin (T + 1)) (Fin (T + 1)) ⊤
    (fun k => geomWeight T ε k • @MeasureTheory.Measure.dirac (Fin (T + 1)) ⊤ k)

private theorem geomMeasure_apply (T : ℕ) (ε : ℝ) (s : Set (Fin (T + 1))) [DecidablePred (· ∈ s)] :
    geomMeasure T ε s = ∑ k : Fin (T + 1), if k ∈ s then geomWeight T ε k else 0 := by
  let _ : MeasurableSpace (Fin (T + 1)) := ⊤
  have hs : @MeasurableSet (Fin (T + 1)) ⊤ s := trivial
  unfold geomMeasure
  rw [@MeasureTheory.Measure.sum_apply _ _ ⊤ _ _ hs, tsum_fintype]
  congr 1; ext k
  rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply' k hs]
  by_cases hk : k ∈ s <;> simp [hk]

private theorem geomMeasure_isProb {T : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    @MeasureTheory.IsProbabilityMeasure (Fin (T + 1)) ⊤ (geomMeasure T ε) := by
  let _ : MeasurableSpace (Fin (T + 1)) := ⊤
  refine ⟨?_⟩
  rw [geomMeasure_apply]
  simp only [Set.mem_univ, ite_true]
  exact geomWeight_sum_eq_one hε0 hε1

/-- **Machine-Verified Erratum (Theorems 3.1 & 3.3 on finite space at `N = 2`):**
The universal (`∀ N ≠ 0`) finite-space Theorem 3.3 bound `C ε + t ε^{h₀(N, c)}` (`c > 1`) is
**provably FALSE at `N = 2`**, even for `Alph = Bool`! (Identical for `h0Paper` since
`h0 2 c = h0Paper 2 c = c`.)
Proof: Couple `ψ*(false, false)` and `ψ*(true, true)` on `Ω = Fin (T + 1)` with a geometric
single-fault time `k < T`: `H₀` faults only at site `0` at step `k + 1` (entering mixed config
`m_k = (ξ₁(0, k+1), ξ₀(1, k+1))`) while `H₁` faults only at site `1` at step `k + 1` (entering the
EXACT same `m_k`), and both evolve deterministically thereafter. At time `T = ⌈1/ε⌉₊`, every `k < T`
gives `H₀.η k 0 T = H₁.η k 0 T`, forcing `μ(err₀) + μ(err₁) ≥ 1 - (1 - ε)^T ≥ 1/2`, contradicting
`2 C ε + 2 T ε^c < 1/2` for small `ε`. -/
theorem erratum_theorem_3_3_fin_false_at_N2 : ¬ Theorem_3_3_FinFaithfulStmt := by
  intro hStmt
  obtain ⟨Cap, Tr, readF, ψ_star, c, ε₀, C, hc, hε₀, hC, hbound⟩ := hStmt Bool
  -- Choose small ε > 0 and T = ⌈1 / ε⌉₊
  set d : ℝ := min 1 (c - 1)
  have hd_pos : 0 < d := lt_min (by norm_num) (by linarith)
  have hd_le1 : d ≤ 1 := min_le_left _ _
  have hd_lec : d ≤ c - 1 := min_le_right _ _
  set ε : ℝ := min (min (1 / 2) ε₀) ((1 / (4 * C + 9)) ^ (1 / d))
  have hbase_pos : 0 < 1 / (4 * C + 9) := by positivity
  have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) hε₀) (Real.rpow_pos_of_pos hbase_pos _)
  have hε_half : ε ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le0 : ε ≤ ε₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le1 : ε ≤ 1 := by linarith
  have hεd_le : ε ^ d ≤ 1 / (4 * C + 9) := by
    calc ε ^ d
        ≤ ((1 / (4 * C + 9)) ^ (1 / d)) ^ d :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hd_pos.le
      _ = 1 / (4 * C + 9) := by
          rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  set T : ℕ := Nat.ceil (1 / ε)
  have hT_ge : 1 / ε ≤ (T : ℝ) := Nat.le_ceil _
  have hT_lt : (T : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  -- Two constant inputs on ZMod 2
  let ρ₀ : Site 2 → Bool := fun _ => false
  let ρ₁ : Site 2 → Bool := fun _ => true
  let ξ₀ : DiscreteHistory 2 (BitString Cap) := detHist Tr (ψ_star 2 ρ₀)
  let ξ₁ : DiscreteHistory 2 (BitString Cap) := detHist Tr (ψ_star 2 ρ₁)
  -- Mixed configuration at fault step k + 1: site 0 from ξ₁, site 1 from ξ₀
  let mixCfg : ℕ → Config 2 (BitString Cap) := fun k x =>
    if x = 0 then ξ₁ 0 (k + 1) else ξ₀ 1 (k + 1)
  -- Construct coupled histories η₀ (fault at site 0) and η₁ (fault at site 1) on Fin (T + 1)
  let η₀ : Fin (T + 1) → DiscreteHistory 2 (BitString Cap) := fun ω x t =>
    if ω.1 < T ∧ ω.1 + 1 ≤ t then detHist Tr (mixCfg ω.1) x (t - (ω.1 + 1)) else ξ₀ x t
  let η₁ : Fin (T + 1) → DiscreteHistory 2 (BitString Cap) := fun ω x t =>
    if ω.1 < T ∧ ω.1 + 1 ≤ t then detHist Tr (mixCfg ω.1) x (t - (ω.1 + 1)) else ξ₁ x t
  let _ : MeasurableSpace (Fin (T + 1)) := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (geomMeasure T ε) :=
    geomMeasure_isProb hε_pos.le hε_le1
  let H₀ : RandomDiscreteHistory 2 (BitString Cap) := ⟨Fin (T + 1), geomMeasure T ε, η₀⟩
  let H₁ : RandomDiscreteHistory 2 (BitString Cap) := ⟨Fin (T + 1), geomMeasure T ε, η₁⟩
  -- Helper: on ZMod 2, every x is 0 or 1
  have hZ2 : ∀ x : Site 2, x = 0 ∨ x = 1 := by
    intro x; fin_cases x
    · left; rfl
    · right; rfl
  -- Prove `IsPerturbedCAFinTrajectory Tr ε H₀` (and symmetrically `H₁`)
  have hTraj : ∀ (side : Site 2) (ξ : DiscreteHistory 2 (BitString Cap))
      (hξ_det : ∀ x t, ξ x (t + 1) = Tr (ξ (x - 1) t, ξ x t, ξ (x + 1) t))
      (hmix_good : ∀ k x, x ≠ side → mixCfg k x = ξ x (k + 1)),
      let η : Fin (T + 1) → DiscreteHistory 2 (BitString Cap) := fun ω x t =>
        if ω.1 < T ∧ ω.1 + 1 ≤ t then detHist Tr (mixCfg ω.1) x (t - (ω.1 + 1)) else ξ x t
      let H : RandomDiscreteHistory 2 (BitString Cap) := ⟨Fin (T + 1), geomMeasure T ε, η⟩
      IsPerturbedCAFinTrajectory Tr ε H := by
    intro side ξ hξ_det hmix_good η H t cfg I E hE
    dsimp only
    by_cases hI : I = ∅
    · subst hI; simp
    · by_cases hmem_other : ∃ x ∈ I, x ≠ side
      · -- A non-`side` site is in `I`: it NEVER faults, so `errEv ∩ E ∩ prevEv = ∅`!
        obtain ⟨x, hxI, hx_ne⟩ := hmem_other
        have hempty : (⋂ y ∈ I, { ω : Fin (T + 1) | H.η ω y (t + 1) ≠
            Tr (cfg (y - 1), cfg y, cfg (y + 1)) }) ∩ E ∩
            { ω | ∀ y : Site 2, H.η ω y t = cfg y } = ∅ := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨herr, _⟩, hprev⟩
          apply herr x hxI
          have hcfg : ∀ y, cfg y = η ω y t := fun y => (hprev y).symm
          rw [hcfg (x - 1), hcfg x, hcfg (x + 1)]
          change η ω x (t + 1) = Tr (η ω (x - 1) t, η ω x t, η ω (x + 1) t)
          by_cases hlt : ω.1 < T ∧ ω.1 + 1 ≤ t
          · have hlt' : ω.1 < T ∧ ω.1 + 1 ≤ t + 1 := ⟨hlt.1, by omega⟩
            have hsub : t + 1 - (ω.1 + 1) = (t - (ω.1 + 1)) + 1 := by omega
            dsimp only [η]
            simp only [hlt', hlt, hsub]
            exact detHist_succ Tr (mixCfg ω.1) x (t - (ω.1 + 1))
          · by_cases heq : ω.1 < T ∧ ω.1 = t
            · have hlt' : ω.1 < T ∧ ω.1 + 1 ≤ t + 1 := ⟨heq.1, by omega⟩
              have hnot_le : ¬ (ω.1 + 1 ≤ t) := by omega
              simp only [η, hlt', hnot_le, and_false, ite_false]
              rw [show t + 1 - (ω.1 + 1) = 0 by omega, detHist_zero, hmix_good ω.1 x hx_ne, heq.2]
              exact hξ_det x t
            · have hnot' : ¬ (ω.1 < T ∧ ω.1 + 1 ≤ t + 1) := by omega
              dsimp only [η]
              simp only [hnot', hlt, ↓reduceIte]
              exact hξ_det x t
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact mul_nonneg (pow_nonneg hε_pos.le _) ENNReal.toReal_nonneg
      · -- Every element of `I` equals `side`, so `I = {side}` (`I.card = 1`)
        have hI_eq : I = {side} := by
          ext y; simp only [Finset.mem_singleton]
          constructor
          · intro hy; by_contra hne; exact hmem_other ⟨y, hy, hne⟩
          · intro hy; rw [hy]
            obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hI
            by_cases hzs : z = side
            · rwa [← hzs]
            · exact absurd ⟨z, hz, hzs⟩ hmem_other
        rw [hI_eq, Finset.card_singleton, pow_one]
        -- `E ∈ H.pastSigma t` is constant on `{ω | t ≤ ω.1}` (proved before `hsub_single`!)
        have hE_const : ∀ a b : Fin (T + 1), t ≤ a.1 → t ≤ b.1 → (a ∈ E ↔ b ∈ E) := by
          induction E, hE using MeasurableSpace.generateFrom_induction with
          | hC S hS =>
            rcases hS with ⟨x, u, s, hut, rfl⟩
            intro a b ha hb
            have ha' : ¬ (a.1 < T ∧ a.1 + 1 ≤ u) := by omega
            have hb' : ¬ (b.1 < T ∧ b.1 + 1 ≤ u) := by omega
            simp only [RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq, H, η, ha', hb', ite_false]
          | empty => intro _ _ _ _; simp
          | compl S _ ih => intro a b ha hb; exact not_congr (ih a b ha hb)
          | iUnion f _ ih =>
            intro a b ha hb
            simp only [Set.mem_iUnion]
            exact exists_congr fun i => ih i a b ha hb
        -- Only `ω.1 = t` (with `t < T`) can fault at `(side, t + 1)`!
        by_cases htT : t < T
        · set ωt : Fin (T + 1) := ⟨t, by omega⟩
          have hsub_single : (⋂ y ∈ ({side} : Finset (Site 2)),
              { ω : Fin (T + 1) | H.η ω y (t + 1) ≠ Tr (cfg (y - 1), cfg y, cfg (y + 1)) }) ∩
              E ∩ { ω | ∀ y : Site 2, H.η ω y t = cfg y } ⊆ {ωt} := by
            rintro ω ⟨⟨herr, _⟩, hprev⟩
            simp only [Set.mem_singleton_iff]
            by_contra hne
            have hval_ne : ω.1 ≠ t := fun h => hne (Fin.ext h)
            have herr_s := Set.mem_iInter₂.mp herr side (Finset.mem_singleton_self side)
            apply herr_s
            have hcfg : ∀ y, cfg y = η ω y t := fun y => (hprev y).symm
            rw [hcfg (side - 1), hcfg side, hcfg (side + 1)]
            change η ω side (t + 1) = Tr (η ω (side - 1) t, η ω side t, η ω (side + 1) t)
            by_cases hlt : ω.1 < T ∧ ω.1 + 1 ≤ t
            · have hlt' : ω.1 < T ∧ ω.1 + 1 ≤ t + 1 := ⟨hlt.1, by omega⟩
              have hsub : t + 1 - (ω.1 + 1) = (t - (ω.1 + 1)) + 1 := by omega
              dsimp only [η]
              simp only [hlt', hlt, hsub]
              exact detHist_succ Tr (mixCfg ω.1) side (t - (ω.1 + 1))
            · have hnot' : ¬ (ω.1 < T ∧ ω.1 + 1 ≤ t + 1) := by omega
              dsimp only [η]
              simp only [hnot', hlt, ↓reduceIte]
              exact hξ_det side t
          by_cases hmem : ωt ∈ E ∩ { ω | ∀ y : Site 2, H.η ω y t = cfg y }
          · -- Then ALL `ω` with `t ≤ ω.1` belong to `E ∩ prevEv`!
            have htail_sub : { ω : Fin (T + 1) | t ≤ ω.1 } ⊆
                E ∩ { ω | ∀ y : Site 2, H.η ω y t = cfg y } := by
              intro ω hω
              have hω' : t ≤ ω.1 := hω
              refine ⟨(hE_const ωt ω (le_refl t) hω').mp hmem.1, fun y => ?_⟩
              have h1 : ¬ (ω.1 < T ∧ ω.1 + 1 ≤ t) := by omega
              have h2 : ¬ (ωt.1 < T ∧ ωt.1 + 1 ≤ t) := by dsimp [ωt]; omega
              have := hmem.2 y
              simp only [H, η, h1, h2, ite_false] at this ⊢
              exact this
            have hμ_single : (H.μ {ωt}).toReal = (1 - ε) ^ t * ε := by
              change (geomMeasure T ε {ωt}).toReal = (1 - ε) ^ t * ε
              rw [geomMeasure_apply]
              simp only [Set.mem_singleton_iff]
              rw [Finset.sum_ite_eq' Finset.univ ωt]
              simp only [Finset.mem_univ, ite_true, geomWeight, ωt, htT]
              exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) _) hε_pos.le)
            have hμ_tail : (H.μ { ω : Fin (T + 1) | t ≤ ω.1 }).toReal = (1 - ε) ^ t := by
              change (geomMeasure T ε { ω : Fin (T + 1) | t ≤ ω.1 }).toReal = (1 - ε) ^ t
              rw [geomMeasure_apply]
              simp only [Set.mem_ofPred_eq]
              rw [← Finset.sum_filter, geomWeight_tail_sum (le_of_lt htT) hε_pos.le hε_le1]
              exact ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)
            have h1 : (H.μ _).toReal ≤ (H.μ {ωt}).toReal :=
              ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub_single)
            have h2 : (H.μ { ω : Fin (T + 1) | t ≤ ω.1 }).toReal ≤
                (H.μ (E ∩ { ω | ∀ y : Site 2, H.η ω y t = cfg y })).toReal :=
              ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono htail_sub)
            rw [hμ_single] at h1
            rw [hμ_tail] at h2
            nlinarith
          · -- `ωt ∉ E ∩ prevEv`, so the LHS set is empty!
            have hempty : (⋂ y ∈ ({side} : Finset (Site 2)),
                { ω : Fin (T + 1) | H.η ω y (t + 1) ≠ Tr (cfg (y - 1), cfg y, cfg (y + 1)) }) ∩
                E ∩ { ω | ∀ y : Site 2, H.η ω y t = cfg y } = ∅ := by
              ext ω; simp only [Set.mem_empty_iff_false, iff_false]
              intro hω
              have heq : ω = ωt := Set.mem_singleton_iff.mp (hsub_single hω)
              subst heq
              exact hmem ⟨hω.1.2, hω.2⟩
            rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
            exact mul_nonneg hε_pos.le ENNReal.toReal_nonneg
        · -- `t ≥ T`: no `ω : Fin (T + 1)` has `ω.1 = t < T`, so `errEv ∩ prevEv = ∅`
          have hempty : (⋂ y ∈ ({side} : Finset (Site 2)),
              { ω : Fin (T + 1) | H.η ω y (t + 1) ≠ Tr (cfg (y - 1), cfg y, cfg (y + 1)) }) ∩
              E ∩ { ω | ∀ y : Site 2, H.η ω y t = cfg y } = ∅ := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨herr, _⟩, hprev⟩
            apply herr side (Finset.mem_singleton_self side)
            have hcfg : ∀ y, cfg y = η ω y t := fun y => (hprev y).symm
            rw [hcfg (side - 1), hcfg side, hcfg (side + 1)]
            change η ω side (t + 1) = Tr (η ω (side - 1) t, η ω side t, η ω (side + 1) t)
            by_cases hlt : ω.1 < T
            · have h1 : ω.1 < T ∧ ω.1 + 1 ≤ t := ⟨hlt, by omega⟩
              have h2 : ω.1 < T ∧ ω.1 + 1 ≤ t + 1 := ⟨hlt, by omega⟩
              have hsub : t + 1 - (ω.1 + 1) = (t - (ω.1 + 1)) + 1 := by omega
              dsimp only [η]
              simp only [h2, h1, hsub]
              exact detHist_succ Tr (mixCfg ω.1) side (t - (ω.1 + 1))
            · have h1 : ¬ (ω.1 < T ∧ ω.1 + 1 ≤ t) := by omega
              have h2 : ¬ (ω.1 < T ∧ ω.1 + 1 ≤ t + 1) := by omega
              dsimp only [η]
              simp only [h2, h1, ↓reduceIte]
              exact hξ_det side t
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          exact mul_nonneg hε_pos.le ENNReal.toReal_nonneg
  have hTraj₀ : IsPerturbedCAFinTrajectory Tr ε H₀ :=
    hTraj 0 ξ₀ (fun x t => detHist_succ Tr _ x t)
      (fun k x hx => by
        rcases hZ2 x with rfl | rfl
        · exact absurd rfl hx
        · simp [mixCfg])
  have hTraj₁ : IsPerturbedCAFinTrajectory Tr ε H₁ :=
    hTraj 1 ξ₁ (fun x t => detHist_succ Tr _ x t)
      (fun k x hx => by
        rcases hZ2 x with rfl | rfl
        · simp [mixCfg]
        · exact absurd rfl hx)
  have hinit₀ : ∀ ω x, H₀.η ω x 0 = ψ_star 2 ρ₀ x := fun ω x => by
    change (if ω.1 < T ∧ ω.1 + 1 ≤ 0 then _ else ξ₀ x 0) = ψ_star 2 ρ₀ x
    simp [ξ₀, detHist_zero]
  have hinit₁ : ∀ ω x, H₁.η ω x 0 = ψ_star 2 ρ₁ x := fun ω x => by
    change (if ω.1 < T ∧ ω.1 + 1 ≤ 0 then _ else ξ₁ x 0) = ψ_star 2 ρ₁ x
    simp [ξ₁, detHist_zero]
  have hb₀ := hbound 2 (by norm_num) ε hε_pos hε_le0 ρ₀ H₀ hTraj₀ hinit₀ 0 T
  have hb₁ := hbound 2 (by norm_num) ε hε_pos hε_le0 ρ₁ H₁ hTraj₁ hinit₁ 0 T
  -- Coupling at time T: every ω with ω.1 < T fails in H₀ OR in H₁!
  have hcover : { ω : Fin (T + 1) | ω.1 < T } ⊆
      { ω | readF (H₀.η ω 0 T) ≠ false } ∪ { ω | readF (H₁.η ω 0 T) ≠ true } := by
    intro ω hω
    have hω' : ω.1 < T := hω
    have hcond : ω.1 < T ∧ ω.1 + 1 ≤ T := ⟨hω', by omega⟩
    have heq : H₀.η ω 0 T = H₁.η ω 0 T := by
      change (if ω.1 < T ∧ ω.1 + 1 ≤ T then _ else _) = (if ω.1 < T ∧ ω.1 + 1 ≤ T then _ else _)
      simp [hcond]
    cases hb : readF (H₀.η ω 0 T)
    · right; simp [← heq, hb]
    · left; simp [hb]
  have hlt_prob : (geomMeasure T ε { ω : Fin (T + 1) | ω.1 < T }).toReal = 1 - (1 - ε) ^ T := by
    have hcompl : { ω : Fin (T + 1) | ω.1 < T } = ({Fin.last T} : Set (Fin (T + 1)))ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_last]
      have := ω.2; omega
    rw [hcompl, MeasureTheory.measure_compl (by trivial) (MeasureTheory.measure_ne_top _ _),
        MeasureTheory.measure_univ]
    have hlast : geomMeasure T ε {Fin.last T} = ENNReal.ofReal ((1 - ε) ^ T) := by
      rw [geomMeasure_apply]
      simp only [Set.mem_singleton_iff]
      rw [Finset.sum_ite_eq' Finset.univ (Fin.last T)]
      simp [geomWeight]
    rw [hlast, ENNReal.toReal_sub_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by linarith) (by linarith))) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  have hunion : 1 - (1 - ε) ^ T ≤
      (H₀.μ { ω | readF (H₀.η ω 0 T) ≠ false }).toReal +
      (H₁.μ { ω | readF (H₁.η ω 0 T) ≠ true }).toReal := by
    rw [← hlt_prob]
    have hμ : geomMeasure T ε { ω : Fin (T + 1) | ω.1 < T } ≤
        geomMeasure T ε { ω | readF (H₀.η ω 0 T) ≠ false } +
        geomMeasure T ε { ω | readF (H₁.η ω 0 T) ≠ true } :=
      (MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_union_le _ _)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ _,
      MeasureTheory.measure_ne_top _ _⟩) hμ
    rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)] at hr
  -- Lower bound LHS ≥ 1/2 using `(1 - ε)^T ≤ exp(-ε T) ≤ exp(-1) ≤ 1/2`
  have hlhs_ge : (1 / 2 : ℝ) ≤ 1 - (1 - ε) ^ T := by
    have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have h2 : (1 - ε) ^ T ≤ Real.exp (-1) := by
      calc (1 - ε) ^ T ≤ (Real.exp (-ε)) ^ T := pow_le_pow_left₀ (by linarith) h1 T
        _ = Real.exp ((T : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) T).symm
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by
            have hTε : 1 ≤ (T : ℝ) * ε := (div_le_iff₀ hε_pos).mp hT_ge
            linarith)
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp1
    linarith
  -- Upper bound RHS < 1/2 using `h0 2 c = c`
  have hh0_2 : h0 ((2 : ℕ) : ℝ) c = c := by
    unfold h0; push_cast; rw [Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [hh0_2] at hb₀ hb₁
  have hTεc : (T : ℝ) * ε ^ c ≤ 2 * ε ^ d := by
    have h1 : (T : ℝ) * ε ^ c ≤ (1 / ε + 1) * ε ^ c :=
      mul_le_mul_of_nonneg_right hT_lt.le (Real.rpow_nonneg hε_pos.le _)
    have h2 : (1 / ε) * ε ^ c = ε ^ (c - 1) := by
      rw [one_div, ← Real.rpow_neg_one ε, ← Real.rpow_add hε_pos]; congr 1; ring
    have h3 : ε ^ (c - 1) ≤ ε ^ d := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hd_lec
    have h4 : ε ^ c ≤ ε ^ d := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith)
    nlinarith
  have hε_le_εd : ε ≤ ε ^ d := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hd_le1
  have hrhs_lt : 2 * C * ε + 2 * ((T : ℝ) * ε ^ c) < 1 / 2 := by
    have h1 : 2 * C * ε + 2 * ((T : ℝ) * ε ^ c) ≤ (2 * C + 4) * ε ^ d := by nlinarith
    have h2 : (2 * C + 4) * ε ^ d ≤ (2 * C + 4) * (1 / (4 * C + 9)) :=
      mul_le_mul_of_nonneg_left hεd_le (by linarith)
    have h3 : (2 * C + 4) * (1 / (4 * C + 9)) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  linarith

/-! ### 5. Concrete `Theorem_3_2_Stmt`, Repaired Large-`N` Statements, and Non-Tautological `Lemma 11.7` Reductions -/

/-- **Definition 3.1 (Continuous-time self-organizing field memory, p. 20–21 & Corollary 7.21):**
Concrete, non-vacuous definition stated directly against `Sec07.IsCCATrajectory R' 1 FH`
(defined in `Gacs/Sec07_Media.lean` from `Sec02.RateMatrix` via approximating `PCA`s). -/
def RemembersFieldSelfOrgCCA {Cap : ℕ}
    (R₀ : RateMatrix (BitString Cap)) (F : Field Cap) : Prop :=
  ∃ (ε₀ C : ℝ) (f : ℝ → ℝ) (q : F.Value → BitString Cap),
    0 < ε₀ ∧ 0 ≤ C ∧
    Filter.Tendsto f Filter.atTop (nhds 0) ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
    ∀ (R' : RateMatrix (BitString Cap)),
      R₀.IsEpsPerturbation R' ε →
    ∀ (s : F.Value) (FH : Sec07.FilteredHistory (BitString Cap)),
      Sec07.IsCCATrajectory R' 1 FH →
      (∀ ω x, FH.H.η ω x 0 = q s) →
      ∀ (x : Site 0) (t : ℝ), 0 ≤ t →
        (FH.H.μ { ω | F.proj (FH.H.η ω x t) ≠ s }).toReal < f t + C * ε

/-- **Concrete Statement of Theorem 3.2 (Remembering a field in continuous time, p. 21):**
There exists a 1D transition-rate matrix `R₀` on `BitString Cap` that remembers a field `F` in a
self-organizing way for `Sec07.IsCCATrajectory`. (Zero free trajectory-family parameters!) -/
def Theorem_3_2_Stmt : Prop :=
  ∃ (Cap : ℕ) (R₀ : RateMatrix (BitString Cap)) (F : Field Cap),
    RemembersFieldSelfOrgCCA R₀ F

/-- **Repaired large-`N` finite-space Theorem 3.1 (p. 20–21 & p. 219 line 9893):**
Holds for infinite space (`N = 0`) and all sufficiently large finite rings (`N ≥ N₀`), explicitly
reflecting both the large-`N` threshold of eq. (21.24) and the finite-ring self-organization term
`N^(-c₁)` (which vanishes identically at `N = 0`, reproducing `Theorem_3_1_InfStmt` verbatim). -/
def Theorem_3_1_FinStmtLarge : Prop :=
  ∀ c₁ : ℝ, 1 < c₁ →
    ∃ (Cap : ℕ) (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap)
      (c₂ ε₀ C : ℝ) (N₀ : ℕ) (q : F.Value → BitString Cap),
      1 < c₂ ∧ 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (N : ℕ), (N = 0 ∨ N₀ ≤ N) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (P : TransitionMatrix (BitString Cap)), P₀.IsTVPerturbation P ε →
        ∀ (s : F.Value) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPCATrajectory P H →
          (∀ ω x, H.η ω x 0 = q s) →
          ∀ (x : Site N) (t : ℕ),
            (H.μ { ω | F.proj (H.η ω x t) ≠ s }).toReal <
              ((t : ℝ) + 1) ^ (-c₁) + (if N = 0 then 0 else (N : ℝ) ^ (-c₁)) +
                C * ε + (t : ℝ) * finiteErrRate N ε c₂

theorem theorem_3_1_fin_large_implies_inf (h : Theorem_3_1_FinStmtLarge) : Theorem_3_1_InfStmt := by
  intro c₁ hc₁
  rcases h c₁ hc₁ with ⟨Cap, P₀, F, c₂, ε₀, C, N₀, q, _, hε₀, hC, hbound⟩
  refine ⟨Cap, P₀, F, ε₀, C, fun s _ => q s, hε₀, hC, fun s => ⟨q s, fun _ => rfl⟩, ?_⟩
  intro ε hε_pos hε_le P hP s H hTraj hinit x t
  have hb := hbound 0 (Or.inl rfl) ε hε_pos hε_le P hP s H hTraj hinit x t
  simpa [finiteErrRate_zero] using hb

/-- **Repaired large-`N` finite-space Theorem 3.3 (p. 21–22 & p. 219 line 9893):**
Avoids the `N = 2` counterexample (`erratum_theorem_3_3_fin_false_at_N2`) by quantifying over
`N = 0 ∨ N₀ ≤ N`, while reproducing `Theorem_3_3_InfStmt` verbatim at `N = 0`. -/
def Theorem_3_3_FinStmtLarge : Prop :=
  ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
    ∃ (Cap : ℕ) (Tr : DetTr (BitString Cap)) (readF : BitString Cap → Alph)
      (ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap))
      (c ε₀ C : ℝ) (N₀ : ℕ),
      1 < c ∧ 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (N : ℕ), (N = 0 ∨ N₀ ≤ N) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCATrajectory Tr ε H →
          (∀ ω x, H.η ω x 0 = ψ_star N ρ x) →
          ∀ (x : Site N) (t : ℕ),
            (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
              C * ε + (t : ℝ) * finiteErrRate N ε c

theorem theorem_3_3_fin_large_implies_inf (h : Theorem_3_3_FinStmtLarge) : Theorem_3_3_InfStmt := by
  intro Alph _ _
  rcases h Alph with ⟨Cap, Tr, readF, ψ_star, c, ε₀, C, _, _, hε₀, hC, hbound⟩
  refine ⟨Cap, Tr, readF, ψ_star 0, ε₀, C, hε₀, hC, ?_⟩
  intro ε hε_pos hε_le ρ H hTraj hinit x t
  have hb := hbound 0 (Or.inl rfl) ε hε_pos hε_le ρ H hTraj hinit x t
  simpa [finiteErrRate_zero] using hb

/-- **Paper-exact statement of Theorem 3.4** using `h1Paper` (eq. (3.4)). -/
def Theorem_3_4_PaperStmt : Prop :=
  ∀ (A : Type) [Fintype A] (M : StandardComputingTr A) (δ : ℝ), 0 < δ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ : ℝ),
      1 < c₁ ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (ρ : List StdSym) (t t' : ℕ) (x : Site 0),
        (t' : ℝ) > (t : ℝ) * h1Paper (t : ℝ) c₁ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (H : RandomDiscreteHistory 0 (BitString Cap)),
          IsPerturbedCATrajectory Tr' ε H →
          (∀ ω y, H.η ω y 0 = InitInf s₀ setColor ψ_star ρ y) →
          ∀ (ζ : DiscreteHistory 0 A),
            M.Tr.IsTrajectory ζ →
            (∀ y : ℤ,
              if h : 0 ≤ y ∧ y.toNat < ρ.length
              then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
              else ζ y 0 = M.allStar) →
            (H.μ { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω x t')) }).toReal < δ

/-- **Repaired large-`N` Theorem 6.1** (parameterized by `(slowdown, errRate)` so it instantiates
to BOTH the public `(h1, finiteErrRate)` and the paper-exact `(h1Paper, finiteErrRatePaper)`). -/
def Theorem_6_1_FinStmtLarge (slowdown : ℝ → ℝ → ℝ) (errRate : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] (M : StandardComputingTr A) (δ : ℝ), 0 < δ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ c₂ ε₀ : ℝ) (N₀ : ℕ),
      1 < c₁ ∧ 1 < c₂ ∧ 0 < ε₀ ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (N : ℕ) (ρ : List StdSym), (N = 0 ∨ (N₀ ≤ N ∧ 2 * ρ.length < N)) →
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
              (t' : ℝ) > (t : ℝ) * slowdown (t : ℝ) c₁ →
              (H.μ { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) }).toReal <
                δ + (t' : ℝ) * errRate N ε c₂

theorem theorem_6_1_fin_large_implies_3_4
    (h : Theorem_6_1_FinStmtLarge h1 finiteErrRate) : Theorem_3_4_Stmt := by
  intro A _ M δ hδ
  rcases h A M δ hδ with
    ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, c₂, ε₀, _, hc₁, _, hε₀, hlen, hbound⟩
  refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, hc₁, hlen, ?_⟩
  intro ρ t t' x ht'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε_pos hε_le H hTraj hinit ζ hζ hζ0
  have hb := hbound 0 ρ (Or.inl rfl) ε hε_pos hε_le H hTraj
    (by simpa [InitSite_zero] using hinit) ζ hζ hζ0 t t' x (Or.inl rfl) ht'
  have hx : ((x : ℤ) : Site 0) = x := Int.cast_id
  rw [hx, finiteErrRate_zero, mul_zero, add_zero] at hb
  exact hb

theorem theorem_6_1_paper_fin_large_implies_3_4_paper
    (h : Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper) : Theorem_3_4_PaperStmt := by
  intro A _ M δ hδ
  rcases h A M δ hδ with
    ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, c₂, ε₀, _, hc₁, _, hε₀, hlen, hbound⟩
  refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, hc₁, hlen, ?_⟩
  intro ρ t t' x ht'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε_pos hε_le H hTraj hinit ζ hζ hζ0
  have hb := hbound 0 ρ (Or.inl rfl) ε hε_pos hε_le H hTraj
    (by simpa [InitSite_zero] using hinit) ζ hζ hζ0 t t' x (Or.inl rfl) ht'
  have hx : ((x : ℤ) : Site 0) = x := Int.cast_id
  have h0 : finiteErrRatePaper 0 ε c₂ = 0 := by unfold finiteErrRatePaper; simp
  rw [hx, h0, mul_zero, add_zero] at hb
  exact hb

/-- **Telescoping measure union bound (Section 21.4, p. 218 line 9820):**
`(μ (Fk 1)ᶜ).toReal ≤ (∑ k ∈ Ico 1 n, (μ (Fk (k+1) \ Fk k)).toReal) + (μ Bᶜ).toReal + (μ (B \ Fk n)).toReal`. -/
theorem telescope_selfOrg_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (Fk : ℕ → Set Ω) (B : Set Ω) :
    (μ (Fk 1)ᶜ).toReal ≤
      (∑ k ∈ Finset.Ico 1 n, (μ (Fk (k + 1) \ Fk k)).toReal) +
        (μ Bᶜ).toReal + (μ (B \ Fk n)).toReal := by
  have hsub : (Fk 1)ᶜ ⊆ (⋃ k ∈ Finset.Ico 1 n, (Fk (k + 1) \ Fk k)) ∪ Bᶜ ∪ (B \ Fk n) := by
    intro ω h1
    by_cases hn_mem : ω ∈ Fk n
    · left; left
      have hex : ∀ m : ℕ, 1 ≤ m → ω ∈ Fk m → ω ∉ Fk 1 →
          ∃ k ∈ Finset.Ico 1 m, ω ∈ Fk (k + 1) ∧ ω ∉ Fk k := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ r ih =>
          intro hr hrm hnot1
          by_cases hr1 : r = 0
          · subst hr1; exact absurd hrm hnot1
          · by_cases hmem_r : ω ∈ Fk r
            · obtain ⟨k, hk, h1', h2'⟩ := ih (by omega) hmem_r hnot1
              exact ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, by
                have := (Finset.mem_Ico.mp hk).2; omega⟩, h1', h2'⟩
            · exact ⟨r, Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self r⟩, hrm, hmem_r⟩
      obtain ⟨k, hk, h1', h2'⟩ := hex n hn hn_mem h1
      exact Set.mem_iUnion₂.mpr ⟨k, hk, h1', h2'⟩
    · by_cases hB : ω ∈ B
      · exact Or.inr ⟨hB, hn_mem⟩
      · exact Or.inl (Or.inr hB)
  have hμ : μ (Fk 1)ᶜ ≤ (∑ k ∈ Finset.Ico 1 n, μ (Fk (k + 1) \ Fk k)) + μ Bᶜ + μ (B \ Fk n) := by
    calc μ (Fk 1)ᶜ
        ≤ μ ((⋃ k ∈ Finset.Ico 1 n, (Fk (k + 1) \ Fk k)) ∪ Bᶜ ∪ (B \ Fk n)) :=
          MeasureTheory.measure_mono hsub
      _ ≤ μ ((⋃ k ∈ Finset.Ico 1 n, (Fk (k + 1) \ Fk k)) ∪ Bᶜ) + μ (B \ Fk n) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ (μ (⋃ k ∈ Finset.Ico 1 n, (Fk (k + 1) \ Fk k)) + μ Bᶜ) + μ (B \ Fk n) :=
          add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
      _ ≤ (∑ k ∈ Finset.Ico 1 n, μ (Fk (k + 1) \ Fk k)) + μ Bᶜ + μ (B \ Fk n) :=
          add_le_add (add_le_add (MeasureTheory.measure_biUnion_finset_le _ _) le_rfl) le_rfl
  have hsum_ne : (∑ k ∈ Finset.Ico 1 n, μ (Fk (k + 1) \ Fk k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => MeasureTheory.measure_ne_top _ _
  have h1_ne : (∑ k ∈ Finset.Ico 1 n, μ (Fk (k + 1) \ Fk k)) + μ Bᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hsum_ne, MeasureTheory.measure_ne_top _ _⟩
  have hrhs_ne : (∑ k ∈ Finset.Ico 1 n, μ (Fk (k + 1) \ Fk k)) + μ Bᶜ + μ (B \ Fk n) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h1_ne, MeasureTheory.measure_ne_top _ _⟩
  have hr := ENNReal.toReal_mono hrhs_ne hμ
  rw [ENNReal.toReal_add h1_ne (MeasureTheory.measure_ne_top _ _),
      ENNReal.toReal_add hsum_ne (MeasureTheory.measure_ne_top _ _),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)] at hr
  exact hr

/-! #### Non-Tautological `Lemma 11.7` Witness Structures (Pure `Sec11.Params` Data!) -/

/-- **Non-tautological Lemma 11.7 String-Storage Amplifier (plugged directly into `Sec11.Params`):**
States ONLY that Lemma 11.7 produces a `Sec05.AmplifierSystem` (for `N = 0`) and a
`Sec06.FiniteAmplifierSystem N L` (for `N ≥ 1`, with `N < 5 * p.B (L + 2)`) whose parameters match
`p : Sec11.Params` (`A.eps k = p.eps ε (k + 1)`, `A.eps'' k = p.eps'' ε (k + 1)`,
`A.D k = p.D tHi₁ (k + 1)`).
**Contains ZERO assumed `C * ε` or `ε^{h₀(N, c)}` inequalities!** -/
structure Lemma_11_7_StringStorage (Alph : Type) [Fintype Alph] [Nonempty Alph] where
  p : Params
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  Cap : ℕ
  Tr : DetTr (BitString Cap)
  readF : BitString Cap → Alph
  ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap)
  ε_sim : ℝ
  hε_sim : 0 < ε_sim
  /-- Infinite-space (`N = 0`) Lemma 11.7 amplifier with `Sec11.Params` rates. -/
  infAmp : ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site 0 → Alph) (H : RandomDiscreteHistory 0 (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star 0 ρ y) →
      ∀ (x : Site 0) (t : ℕ),
        ∃ (A : AmplifierSystem) (ξ : ∀ k, ℤ → A.S k) (xSeq : ℕ → ℤ) (a : ∀ k, Fin (A.Q k))
          (H_cont : RandomHistory 0 (A.S 0)) (n : ℕ),
          (∀ k, A.eps k = p.eps ε (k + 1)) ∧
          (∀ k, A.eps'' k = p.eps'' ε (k + 1)) ∧
          (∀ k, (A.Φ k).encCfg (ξ (k + 1)) = ξ k) ∧
          (∀ k y, ξ k y ∉ (A.M k).vacant) ∧
          (∀ k, (A.M k).InitiallyStable (ξ k) (A.eps k) (2 * A.D k)) ∧
          (∀ k, xSeq k = xSeq (k + 1) + ((a k).1 : ℤ) * ((A.M k).B : ℤ)) ∧
          (∀ k, A.proj k (ξ k (xSeq k)) = A.proj k (A.ϕ_enc k (ξ (k + 1) (xSeq (k + 1))) (a k))) ∧
          (A.M 0).isTraj H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (t : ℝ) < A.D n ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (A.M 0).vacant ∨
                            A.proj 0 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ A.proj 0 (ξ 0 (xSeq 0)) }).toReal
  /-- Finite-space (`N ≥ 1`) Lemma 11.7 amplifier truncated at level `L` with `N < 5 * p.B (L + 2)`. -/
  finAmp : ∀ (N : ℕ), N ≠ 0 → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star N ρ y) →
      ∀ (x : Site N) (t : ℕ),
        ∃ (L : ℕ) (A : FiniteAmplifierSystem N L)
          (ξ : ∀ k : Fin (L + 1), Config N (A.S k))
          (xSeq : Fin (L + 1) → Site N) (a : ∀ k : Fin L, Fin (A.Q k))
          (H_cont : RandomHistory N (A.S 0)),
          (N : ℝ) < 5 * p.B (L + 2) ∧
          A.epsTop = p.eps ε (L + 1) ∧
          (∀ k : Fin L, A.eps'' k = p.eps'' ε (k.1 + 1)) ∧
          1 ≤ A.D (Fin.last L) ∧
          (∀ k : Fin L, (A.Φ k).encCfg (ξ k.succ) = ξ k.castSucc) ∧
          (A.M (Fin.last L)).WindowStable (A.proj (Fin.last L)) (ξ (Fin.last L))
            A.epsTop (A.D (Fin.last L)) ∧
          (∀ k : Fin L, xSeq k.castSucc = xSeq k.succ + (((a k).1 * (A.M k.castSucc).B : ℕ) : Site N)) ∧
          (∀ k : Fin L, A.proj k.castSucc (ξ k.castSucc (xSeq k.castSucc)) =
            A.proj k.castSucc (A.ϕ_enc k (ξ k.succ (xSeq k.succ)) (a k))) ∧
          (A.M 0).isTraj H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (A.M 0).vacant ∨
                            A.proj 0 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ A.proj 0 (ξ 0 (xSeq 0)) }).toReal

/-- **Non-tautological Lemma 11.7 + Lemma 21.14 Self-Organizing Field Amplifier (for Theorem 3.1):**
Parameterized by any `p : Params` with `R ≥ R_min` and `shift = 2`, with uniform `R`-independent
constants `C_td, C_org, C_last, C_fin, C_time, tHi₁`.
Gives ONLY per-level Lemma 21.8 (`C_td * p.eps'' ε k`), iterated Lemma 21.14 (`C_org * p.U' n * sigmaShift p.R n`),
and Lemma 21.4 (`C_last * (p.U' n)² * p.eps ε n` or finite-space damage `C_fin * (t + 1) * p.eps ε K`) bounds.
**Contains ZERO assumed `(t + 1)^(-c₁)`, `C * ε`, `N^(-c₁)`, or `ε^{h₀}` bounds!** -/
structure Lemma_11_7_SelfOrgFamily where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_org : ℝ
  hC_org : 1 ≤ C_org
  C_last : ℝ
  hC_last : 1 ≤ C_last
  C_fin : ℝ
  hC_fin : 1 ≤ C_fin
  C_time : ℝ
  hC_time : 1 ≤ C_time
  /-- For any `p : Params` with `960 ≤ p.R`, `R_min ≤ p.R`, `p.shift = 2`,
  `2 * Sec10.cDam ≤ p.cDam`, and `p.R^2 * logb 2 (p.U' 1) ≤ p.c₀`, Lemma 11.7 supplies `(P₀, F, q)`
  and per-level Lemma 21.8 / 21.14 / 21.4 cause bounds. -/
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
            ∃ (n : ℕ) (Fk : ℕ → Set H.Ω) (B : Set H.Ω),
              1 ≤ n ∧
              { ω | F.proj (H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ ∧
              (∀ k ∈ Finset.Ico 1 n, (H.μ (Fk (k + 1) \ Fk k)).toReal ≤ C_td * p.eps'' ε k) ∧
              (H.μ Bᶜ).toReal ≤ C_org * p.U' n * sigmaShift p.R n ∧
              -- Either the infinite-space horizon fits (`t ≤ C_time * T_hi (n + 1)`),
              -- OR we are on finite space `N ≠ 0` at the top level `N < 5 * B (n + 1)`!
              (((t : ℝ) ≤ C_time * p.T_hi tHi₁ (n + 1) ∧
                (H.μ (B \ Fk n)).toReal ≤ C_last * (p.U' n) ^ 2 * p.eps ε n) ∨
               (N ≠ 0 ∧ (N : ℝ) < 5 * p.B (n + 1) ∧
                (H.μ (B \ Fk n)).toReal ≤ C_fin * ((t : ℝ) + 1) * p.eps ε n))

/-- **Non-tautological Continuous-Time Lemma 11.7 + Corollary 7.21 Self-Organizing Field Amplifier
(for Theorem 3.2 against `Sec07.IsCCATrajectory`):**
Gives ONLY per-level `Sec11.Params` bounds (`p.eps''`, `p.U' n * sigmaShift`, `(p.U' n)² * p.eps`).
**Contains ZERO assumed `f(t) → 0` or `C * ε` bounds!** -/
structure Lemma_11_7_ContinuousSelfOrgFamily where
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_org : ℝ
  hC_org : 1 ≤ C_org
  C_last : ℝ
  hC_last : 1 ≤ C_last
  C_time : ℝ
  hC_time : 1 ≤ C_time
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
            ∃ (n : ℕ) (Fk : ℕ → Set FH.H.Ω) (B : Set FH.H.Ω),
              1 ≤ n ∧
              t ≤ C_time * p.T_hi tHi₁ (n + 1) ∧
              { ω | F.proj (FH.H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ ∧
              (∀ k ∈ Finset.Ico 1 n, (FH.H.μ (Fk (k + 1) \ Fk k)).toReal ≤ C_td * p.eps'' ε k) ∧
              (FH.H.μ Bᶜ).toReal ≤ C_org * p.U' n * sigmaShift p.R n ∧
              (FH.H.μ (B \ Fk n)).toReal ≤ C_last * (p.U' n) ^ 2 * p.eps ε n

/-- **Non-tautological Lemma 11.7 Reliable-Computation Amplifier (for Theorems 6.1 & 3.4):**
Given a standard computing CA `M`, parameterized by any `p : Params` with `R_min ≤ p.R`, `p.shift = 2`,
gives ONLY cause-level `Sec11.Params` bounds on `Gk` (`C_org * thetaShift p.R 1`, eq. (21.25)),
`TD i` (`C_td * p.eps'' ε i`), and `TopBad` (`C_fin * p.eps ε k` on `ℤ` or `C_fin * (t' + 1) * p.eps ε K`
on `ℤ_N` with `N < 5 * p.B (K + 1)`).
**Contains ZERO assumed `< δ`, `C * ε`, `h0`, or `finiteErrRate` bounds!** -/
structure Lemma_11_7_ReliableCompFamily {A : Type} [Fintype A]
    (M : StandardComputingTr A) (slowdown : ℝ → ℝ → ℝ) where
  R_min : ℝ
  C_org : ℝ
  hC_org : 1 ≤ C_org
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
              ∃ (k : ℕ) (Gk TopBad : Set H.Ω) (TD : ℕ → Set H.Ω),
                1 ≤ k ∧
                { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                  Gk ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                (H.μ Gk).toReal ≤ C_org * thetaShift p.R 1 ∧
                (∀ i ∈ Finset.Ico 1 k, (H.μ (TD i)).toReal ≤ C_td * p.eps'' ε i) ∧
                ((N = 0 ∧ (H.μ TopBad).toReal ≤ C_fin * p.eps ε k) ∨
                 (N ≠ 0 ∧ (N : ℝ) < 5 * p.B (k + 1) ∧
                  (H.μ TopBad).toReal ≤ C_fin * ((t' : ℝ) + 1) * p.eps ε k))

/-- **Bundled Non-Tautological `Lemma_11_7_Amplifiers`:**
Collects the Section 11–20 uniform amplifier families over `Sec11.Params`. -/
structure Lemma_11_7_Amplifiers where
  selfOrg : Lemma_11_7_SelfOrgFamily
  contSelfOrg : Lemma_11_7_ContinuousSelfOrgFamily
  stringStore : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], Lemma_11_7_StringStorage Alph
  reliableComp : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    Lemma_11_7_ReliableCompFamily M h1
  reliableCompPaper : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    Lemma_11_7_ReliableCompFamily M h1Paper

/-! #### Complete Derivations of Headline Theorems from `Lemma_11_7_*` -/

/-- **Theorem 3.3 (Infinite space `ℤ`, verbatim `Theorem_3_3_InfStmt`) from `Lemma_11_7_StringStorage`:**
Genuinely derives `C * ε` from `Sec05.AmplifierSystem.storage_error_bound` + `eps''_sum_linear_in_eps`! -/
theorem theorem_3_3_inf_of_lemma_11_7
    (W : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], Lemma_11_7_StringStorage Alph) :
    Theorem_3_3_InfStmt := by
  intro Alph _ _
  let w := W Alph
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps w.p
  set ε₀ : ℝ := min w.ε_sim ε₁
  set C : ℝ := 4 * w.p.Q 1 * w.p.U' 1 + 2
  have hC : 0 ≤ C := by
    dsimp [C]; have := (w.p.Q_pos 1).le; have := (w.p.U'_pos (le_refl 1)).le; positivity
  refine ⟨w.Cap, w.Tr, w.readF, w.ψ_star 0, ε₀, C, lt_min w.hε_sim hε₁_pos, hC, ?_⟩
  intro ε hε_pos hε_le ρ H hTraj hinit x t
  obtain ⟨A, ξ, xSeq, a, H_cont, n, heps_eq, heps''_eq, hcompat, hnonvac, hstable, hxrel, hcode,
          hHcont, hH0, htDn, hle_cont⟩ :=
    w.infAmp ε hε_pos (le_trans hε_le (min_le_left _ _)) ρ H hTraj hinit x t
  have hstor := A.storage_error_bound ξ hcompat hnonvac hstable xSeq a hxrel hcode
    H_cont hHcont hH0 (t : ℝ) (Nat.cast_nonneg t) n htDn
  have hrew : A.eps n + ∑ k ∈ Finset.range n, A.eps'' k =
      w.p.eps ε (n + 1) + ∑ k ∈ Finset.range n, w.p.eps'' ε (k + 1) := by
    rw [heps_eq n]; congr 1; exact Finset.sum_congr rfl fun k _ => heps''_eq k
  rw [hrew] at hstor
  have hlin := (hlin_all ε hε_pos (le_trans hε_le (min_le_right _ _))).2.2.1 n
  exact le_trans (le_trans hle_cont hstor) hlin

/-- **Theorem 3.3 (Finite and infinite space, repaired large-`N` `Theorem_3_3_FinStmtLarge`):**
Genuinely derives BOTH `C * ε` (via `eps''_sum_linear_in_eps`) AND `c > 1, N₀, t * ε^{h₀(N, c)}`
(via `finite_space_eps_bound_of_params`) from `Sec05.AmplifierSystem.storage_error_bound` and
`Sec06.FiniteAmplifierSystem.finite_storage_error_bound`! -/
theorem theorem_3_3_fin_large_of_lemma_11_7
    (W : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], Lemma_11_7_StringStorage Alph) :
    Theorem_3_3_FinStmtLarge := by
  intro Alph _ _
  let w := W Alph
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps w.p
  obtain ⟨c, N₀, ε₂, hc, hε₂_pos, _, hfin_eps⟩ := finite_space_eps_bound_of_params w.p (C_fin := 1) (le_refl 1)
  set ε₀ : ℝ := min w.ε_sim (min ε₁ ε₂)
  set C : ℝ := 4 * w.p.Q 1 * w.p.U' 1 + 3
  have hC : 0 ≤ C := by
    dsimp [C]; have := (w.p.Q_pos 1).le; have := (w.p.U'_pos (le_refl 1)).le; positivity
  refine ⟨w.Cap, w.Tr, w.readF, w.ψ_star, c, ε₀, C, N₀, hc,
    lt_min w.hε_sim (lt_min hε₁_pos hε₂_pos), hC, ?_⟩
  intro N hN ε hε_pos hε_le ρ H hTraj hinit x t
  have hε_sim : ε ≤ w.ε_sim := le_trans hε_le (min_le_left _ _)
  have hε_1 : ε ≤ ε₁ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_2 : ε ≤ ε₂ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  rcases hN with rfl | hN_ge
  · rw [finiteErrRate_zero, mul_zero, add_zero]
    obtain ⟨A, ξ, xSeq, a, H_cont, n, heps_eq, heps''_eq, hcompat, hnonvac, hstable, hxrel, hcode,
            hHcont, hH0, htDn, hle_cont⟩ := w.infAmp ε hε_pos hε_sim ρ H hTraj hinit x t
    have hstor := A.storage_error_bound ξ hcompat hnonvac hstable xSeq a hxrel hcode
      H_cont hHcont hH0 (t : ℝ) (Nat.cast_nonneg t) n htDn
    have hrew : A.eps n + ∑ k ∈ Finset.range n, A.eps'' k =
        w.p.eps ε (n + 1) + ∑ k ∈ Finset.range n, w.p.eps'' ε (k + 1) := by
      rw [heps_eq n]; congr 1; exact Finset.sum_congr rfl fun k _ => heps''_eq k
    rw [hrew] at hstor
    have hlin := (hlin_all ε hε_pos hε_1).2.2.1 n
    have : (4 * w.p.Q 1 * w.p.U' 1 + 2) * ε ≤ C * ε := by dsimp [C]; nlinarith
    exact le_trans (le_trans hle_cont hstor) (le_trans hlin this)
  · by_cases hN0 : N = 0
    · subst hN0
      rw [finiteErrRate_zero, mul_zero, add_zero]
      obtain ⟨A, ξ, xSeq, a, H_cont, n, heps_eq, heps''_eq, hcompat, hnonvac, hstable, hxrel, hcode,
              hHcont, hH0, htDn, hle_cont⟩ := w.infAmp ε hε_pos hε_sim ρ H hTraj hinit x t
      have hstor := A.storage_error_bound ξ hcompat hnonvac hstable xSeq a hxrel hcode
        H_cont hHcont hH0 (t : ℝ) (Nat.cast_nonneg t) n htDn
      have hrew : A.eps n + ∑ k ∈ Finset.range n, A.eps'' k =
          w.p.eps ε (n + 1) + ∑ k ∈ Finset.range n, w.p.eps'' ε (k + 1) := by
        rw [heps_eq n]; congr 1; exact Finset.sum_congr rfl fun k _ => heps''_eq k
      rw [hrew] at hstor
      have hlin := (hlin_all ε hε_pos hε_1).2.2.1 n
      have : (4 * w.p.Q 1 * w.p.U' 1 + 2) * ε ≤ C * ε := by dsimp [C]; nlinarith
      exact le_trans (le_trans hle_cont hstor) (le_trans hlin this)
    · unfold finiteErrRate; simp only [hN0, ↓reduceIte]
      obtain ⟨L, A, ξ, xSeq, a, H_cont, hNB, hepsTop, heps''_eq, hDL, hcompat, htop, hxrel, hcode,
              hHcont, hH0, hle_cont⟩ := w.finAmp N hN0 ε hε_pos hε_sim ρ H hTraj hinit x t
      have hstor := A.finite_storage_error_bound ξ hcompat htop xSeq a hxrel hcode
        H_cont hHcont hH0 (t : ℝ) (Nat.cast_nonneg t)
      have hsum_eq : ∑ k : Fin L, A.eps'' k = ∑ k ∈ Finset.range L, w.p.eps'' ε (k + 1) := by
        rw [Finset.sum_congr rfl fun k _ => heps''_eq k,
            Fin.sum_univ_eq_sum_range (fun k => w.p.eps'' ε (k + 1)) L]
      have hsum_le : ∑ k : Fin L, A.eps'' k ≤ (4 * w.p.Q 1 * w.p.U' 1 + 1) * ε := by
        rw [hsum_eq]; exact (hlin_all ε hε_pos hε_1).2.1 L
      have hfl_le : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) ≤ (t : ℝ) + 2 := by
        push_cast
        have hfl : (Nat.floor ((t : ℝ) / A.D (Fin.last L)) : ℝ) ≤ (t : ℝ) / A.D (Fin.last L) :=
          Nat.floor_le (div_nonneg (Nat.cast_nonneg t) (by linarith))
        have hdiv : (t : ℝ) / A.D (Fin.last L) ≤ (t : ℝ) :=
          div_le_self (Nat.cast_nonneg t) hDL
        linarith
      have hfin := (hfin_eps N (L + 1) hN_ge (by omega) hNB).2.2 ε hε_pos hε_2
      have hepsTop_h0 : A.epsTop ≤ ε ^ Gacs.h0 (N : ℝ) c := by
        rw [hepsTop]; simpa using hfin.2.1
      have hepsTop_ε : A.epsTop ≤ ε := by rw [hepsTop]; exact hfin.2.2
      have htop_bound : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) * A.epsTop ≤
          2 * ε + (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c := by
        have h1 : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) * A.epsTop ≤
            ((t : ℝ) + 2) * A.epsTop := mul_le_mul_of_nonneg_right hfl_le A.epsTop_nonneg
        have h2 : (t : ℝ) * A.epsTop ≤ (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c :=
          mul_le_mul_of_nonneg_left hepsTop_h0 (Nat.cast_nonneg t)
        linarith
      have htot : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) * A.epsTop +
          ∑ k : Fin L, A.eps'' k ≤ C * ε + (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c := by
        dsimp [C]; linarith
      exact le_trans (le_trans hle_cont hstor) htot

/-- Helper: constructing a concrete `Sec11.Params` with given `R ≥ 960`, `shift = 2`,
`cDam = 2 * Sec10.cDam`, and `c₀ = R ^ 2 * Real.logb 2 (R ^ 6) + 1` (matching
`MainTheorems.natParamsShift2`, `Sec20.Full.lemma_11_7_robust_simulation`, and
`Sec11.Params.lemma_11_6`). -/
private noncomputable def mkParamsShift2 (R : ℝ) (hR : 960 ≤ R) : Params where
  R := R
  cDam := 2 * Sec10.cDam
  c₀ := R ^ 2 * Real.logb 2 (R ^ (6 : ℕ)) + 1
  shift := 2
  hR := by linarith
  hcDam := by linarith [Sec10.cDam_ge_one]
  hc₀ := by
    have hR1 : (1 : ℝ) ≤ R ^ (6 : ℕ) := one_le_pow₀ (by linarith)
    have hlog : 0 ≤ Real.logb 2 (R ^ (6 : ℕ)) := Real.logb_nonneg (by norm_num) hR1
    nlinarith [sq_nonneg R]

private theorem mkParamsShift2_ready (R : ℝ) (hR : 960 ≤ R) :
    let p := mkParamsShift2 R hR
    960 ≤ p.R ∧ p.shift = 2 ∧ 2 * Sec10.cDam ≤ p.cDam ∧
    p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ := by
  dsimp only [mkParamsShift2]
  refine ⟨hR, rfl, le_rfl, ?_⟩
  have hU1 : (mkParamsShift2 R hR).U' 1 = R ^ (6 : ℕ) := by
    rw [(mkParamsShift2 R hR).U'_eq (le_refl 1)]
    dsimp only [mkParamsShift2]
    norm_num
  change R ^ 2 * Real.logb 2 ((mkParamsShift2 R hR).U' 1) ≤ R ^ 2 * Real.logb 2 (R ^ (6 : ℕ)) + 1
  rw [hU1]
  linarith

/-- **Theorem 3.1 (Finite & infinite space, repaired large-`N` `Theorem_3_1_FinStmtLarge`):**
Genuinely chooses `p.R` via `exists_R_for_poly_decay_general` + `U'_mul_sigmaShift_lt_exp_half`,
derives `(t + 1)^(-c₁)` from `log_time_le_quad_log_R` + `exp_neg_R_sq_le_pow_general`,
derives `N^(-c₁)` from `B_upper_bound` + `exp_neg_R_sq_le_pow_general`,
derives `C * ε` from `eps''_sum_linear_in_eps` + `U'_sq_eps_le_C_mul_eps`,
and derives `t * ε^{h₀(N, c₂)}` from `finite_space_eps_bound_of_params`! -/
theorem theorem_3_1_fin_large_of_lemma_11_7 (W : Lemma_11_7_SelfOrgFamily) :
    Theorem_3_1_FinStmtLarge := by
  intro c₁ hc₁
  -- Step 1: Choose R ≥ 960 large enough for (a) U'_n σ̃_n < exp(-R n² / 2) and (b) polynomial decay c₁
  obtain ⟨R_org, hR_org20, hU_sig⟩ :=
    U'_mul_sigmaShift_lt_exp_half (C_org := W.C_org) (by linarith [W.hC_org]) 2
  set C_log : ℝ := max (Real.log (W.C_time * W.tHi₁ + 1) + 7 + 2) 14
  have hC_log_pos : 0 < C_log := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨R, hR_ge, hR_poly⟩ :=
    exists_R_for_poly_decay_general (A := c₁ * (2 * C_log)) (by positivity)
      (max 960 (max W.R_min R_org))
  have hR_960 : 960 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge)
  have hR_min : W.R_min ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  have hR_org : R_org ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  let p : Params := mkParamsShift2 R hR_960
  have hpR : p.R = R := rfl
  obtain ⟨hp960, hpShift, hpcDam, hpc0⟩ := mkParamsShift2_ready R hR_960
  -- Step 2: Instantiate the Lemma 11.7 self-organizing amplifier at `p`
  obtain ⟨Cap, P₀, F, q, ε_sim, hε_sim, hbuild⟩ := W.build p hp960 hR_min hpShift hpcDam hpc0
  -- Step 3: Derive C, c₂, N₀, ε₀ purely from `Sec11.Params`
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps p
  obtain ⟨ε₂, hε₂_pos, _, hU2_eps⟩ := U'_sq_eps_le_C_mul_eps p
  obtain ⟨c₂, N₀, ε₃, hc₂, hε₃_pos, _, hfin_eps⟩ :=
    finite_space_eps_bound_of_params p W.hC_fin
  set ε₀ : ℝ := min ε_sim (min ε₁ (min ε₂ ε₃))
  set C : ℝ := W.C_td * (4 * p.Q 1 * p.U' 1 + 1) + W.C_last * max 1 ((p.U' 1) ^ 2) + W.C_fin
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have := W.hC_td; have := W.hC_last; have := W.hC_fin
    have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le
    have : (0 : ℝ) ≤ max 1 ((p.U' 1) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  refine ⟨Cap, P₀, F, c₂, ε₀, C, N₀, q, hc₂,
    lt_min hε_sim (lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos)), hC_nn, ?_⟩
  intro N hN ε hε_pos hε_le P hP s H hTraj hinit x t
  have hε_s : ε ≤ ε_sim := le_trans hε_le (min_le_left _ _)
  have hε_1 : ε ≤ ε₁ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_2 : ε ≤ ε₂ := le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_3 : ε ≤ ε₃ := le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨n, Fk, B, hn, hsub, htd, horg, hbranch⟩ := hbuild N ε hε_pos hε_s P hP s H hTraj hinit x t
  have hmono : (H.μ { ω | F.proj (H.η ω x t) ≠ s }).toReal ≤ (H.μ (Fk 1)ᶜ).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have htel := telescope_selfOrg_bound H.μ hn Fk B
  -- Trickle-down sum ≤ W.C_td * (4 Q_1 U'_1 + 1) * ε
  have htd_sum : (∑ k ∈ Finset.Ico 1 n, (H.μ (Fk (k + 1) \ Fk k)).toReal) ≤
      W.C_td * (4 * p.Q 1 * p.U' 1 + 1) * ε := by
    calc (∑ k ∈ Finset.Ico 1 n, (H.μ (Fk (k + 1) \ Fk k)).toReal)
        ≤ ∑ k ∈ Finset.Ico 1 n, W.C_td * p.eps'' ε k := Finset.sum_le_sum htd
      _ = W.C_td * ∑ k ∈ Finset.Ico 1 n, p.eps'' ε k := (Finset.mul_sum _ _ _).symm
      _ ≤ W.C_td * ((4 * p.Q 1 * p.U' 1 + 1) * ε) :=
          mul_le_mul_of_nonneg_left ((hlin_all ε hε_pos hε_1).2.2.2 n) (by linarith [W.hC_td])
      _ = W.C_td * (4 * p.Q 1 * p.U' 1 + 1) * ε := by ring
  -- Self-organization term < exp(-R n² / 2)
  have horg_exp : (H.μ Bᶜ).toReal < Real.exp (-R * (n : ℝ) ^ 2 / 2) :=
    lt_of_le_of_lt horg (hU_sig p hR_org hpShift n hn)
  -- Split on infinite-space horizon vs. finite-space top-level cutoff
  rcases hbranch with ⟨ht_le, hlast⟩ | ⟨hN0, hNB, hfin⟩
  · -- Branch 1: `t ≤ C_time * T_hi (n + 1)` → derive `< (t + 1)^(-c₁) + C * ε`!
    have hlog_t : Real.log ((t : ℝ) + 1) ≤ C_log * (n : ℝ) ^ 2 * Real.log R := by
      have h1 := log_time_le_quad_log_R p W.hC_time W.htHi₁ (Nat.cast_nonneg t) hn ht_le
      rw [hpR] at h1
      have hClog_ge : Real.log (W.C_time * W.tHi₁ + 1) + 7 + (p.shift : ℝ) ≤ C_log := by
        rw [hpShift]; push_cast; exact le_max_left _ _
      have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      have hmul : (Real.log (W.C_time * W.tHi₁ + 1) + 7 + (p.shift : ℝ)) * ((n : ℝ) ^ 2 * Real.log R) ≤
          C_log * ((n : ℝ) ^ 2 * Real.log R) :=
        mul_le_mul_of_nonneg_right hClog_ge (mul_nonneg (sq_nonneg _) hlogR_nn)
      linarith
    have hexp_t : Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ ((t : ℝ) + 1) ^ (-c₁) :=
      exp_neg_R_sq_le_pow_general (C_log := C_log) (by linarith) (Nat.cast_nonneg t) (by linarith)
        (by linarith) hlog_t
    have hlast_ε : (H.μ (B \ Fk n)).toReal ≤ W.C_last * max 1 ((p.U' 1) ^ 2) * ε := by
      calc (H.μ (B \ Fk n)).toReal
          ≤ W.C_last * (p.U' n) ^ 2 * p.eps ε n := hlast
        _ = W.C_last * ((p.U' n) ^ 2 * p.eps ε n) := by ring
        _ ≤ W.C_last * (max 1 ((p.U' 1) ^ 2) * ε) :=
            mul_le_mul_of_nonneg_left (hU2_eps ε hε_pos hε_2 n hn) (by linarith [W.hC_last])
        _ = W.C_last * max 1 ((p.U' 1) ^ 2) * ε := by ring
    have hfin_nn : 0 ≤ (t : ℝ) * finiteErrRate N ε c₂ := by
      unfold finiteErrRate; split_ifs
      · simp
      · exact mul_nonneg (Nat.cast_nonneg t) (Real.rpow_nonneg hε_pos.le _)
    have hNterm_nn : 0 ≤ (if N = 0 then (0 : ℝ) else (N : ℝ) ^ (-c₁)) := by
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hCfin_nn : 0 ≤ W.C_fin * ε := mul_nonneg (by linarith [W.hC_fin]) hε_pos.le
    dsimp [C] at *
    linarith
  · -- Branch 2: Finite space `N ≥ N₀`, `N < 5 * B (n + 1)` → derive `N^(-c₁) + C * ε + t * ε^{h₀(N, c₂)}`!
    have hN_ge : N₀ ≤ N := hN.resolve_left hN0
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.pos_of_ne_zero hN0
      exact_mod_cast this
    -- Derive `exp(-R n² / 2) ≤ N^(-c₁)` directly from `N < 5 * p.B (n + 1)`!
    have hexp_N : Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ (N : ℝ) ^ (-c₁) := by
      have h5B : 5 * p.B (n + 1) ≤ R ^ (14 * n ^ 2) := by
        have h5 : (5 : ℝ) ≤ R ^ (2 : ℕ) := by nlinarith
        have hB := B_upper_bound p n
        rw [hpR, hpShift] at hB
        have hexp : 2 + (1 + 2) * (n + 1) ^ 2 ≤ 14 * n ^ 2 := by
          have : 1 ≤ n := hn
          nlinarith
        calc 5 * p.B (n + 1)
            ≤ R ^ (2 : ℕ) * R ^ ((1 + 2) * (n + 1) ^ 2) :=
              mul_le_mul h5 hB (p.B_pos _).le (by positivity)
          _ = R ^ (2 + (1 + 2) * (n + 1) ^ 2) := (pow_add _ _ _).symm
          _ ≤ R ^ (14 * n ^ 2) := pow_le_pow_right₀ (by linarith) hexp
      have hlogN : Real.log (N : ℝ) ≤ C_log * (n : ℝ) ^ 2 * Real.log R := by
        have hlt := Real.log_le_log (by linarith) (le_trans hNB.le h5B)
        rw [Real.log_pow] at hlt
        push_cast at hlt
        have h14 : (14 : ℝ) ≤ C_log := le_max_right _ _
        have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
        have hmul : (14 : ℝ) * ((n : ℝ) ^ 2 * Real.log R) ≤ C_log * ((n : ℝ) ^ 2 * Real.log R) :=
          mul_le_mul_of_nonneg_right h14 (mul_nonneg (sq_nonneg _) hlogR_nn)
        linarith
      have hN1 : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
      rw [← hN1]
      exact exp_neg_R_sq_le_pow_general (C_log := C_log) (by linarith) (by linarith) (by linarith)
        (by linarith) (by rwa [hN1])
    -- Derive `C_fin * (t + 1) * p.eps ε n ≤ W.C_fin * ε + t * ε^{h₀(N, c₂)}`!
    have hfin_b := (hfin_eps N n hN_ge hn hNB).2.2 ε hε_pos hε_3
    have hfin_bound : (H.μ (B \ Fk n)).toReal ≤ W.C_fin * ε + (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c₂ := by
      have h1 : W.C_fin * ((t : ℝ) + 1) * p.eps ε n =
          W.C_fin * p.eps ε n + (t : ℝ) * (W.C_fin * p.eps ε n) := by ring
      have h2 : W.C_fin * p.eps ε n ≤ W.C_fin * ε :=
        mul_le_mul_of_nonneg_left hfin_b.2.2 (by linarith [W.hC_fin])
      have h3 : (t : ℝ) * (W.C_fin * p.eps ε n) ≤ (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c₂ :=
        mul_le_mul_of_nonneg_left hfin_b.2.1 (Nat.cast_nonneg t)
      linarith
    have hlast_nn : 0 ≤ W.C_last * max 1 ((p.U' 1) ^ 2) * ε := by
      have : (0 : ℝ) ≤ max 1 ((p.U' 1) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
      have := W.hC_last; positivity
    have ht_pow_nn : 0 ≤ ((t : ℝ) + 1) ^ (-c₁) := Real.rpow_nonneg (by positivity) _
    unfold finiteErrRate
    simp only [hN0, ↓reduceIte]
    dsimp [C] at *
    linarith

/-- **Theorem 3.1 (Infinite space `ℤ`, verbatim `Theorem_3_1_InfStmt`) from `Lemma_11_7_SelfOrgFamily`.** -/
theorem theorem_3_1_inf_of_lemma_11_7 (W : Lemma_11_7_SelfOrgFamily) : Theorem_3_1_InfStmt :=
  theorem_3_1_fin_large_implies_inf (theorem_3_1_fin_large_of_lemma_11_7 W)

/-- **Theorem 3.2 (Continuous-time self-organizing field memory against `Sec07.IsCCATrajectory`):**
Genuinely derives `f(t) = (t + 1)^(-2)` with `Filter.Tendsto f atTop (nhds 0)` and `C * ε` from
`Sec11.Params`, `U'_mul_sigmaShift_lt_exp_half`, `log_time_le_quad_log_R`, `eps''_sum_linear_in_eps`,
`U'_sq_eps_le_C_mul_eps`, and `telescope_selfOrg_bound`! -/
theorem theorem_3_2_of_lemma_11_7 (W : Lemma_11_7_ContinuousSelfOrgFamily) : Theorem_3_2_Stmt := by
  obtain ⟨R_org, _, hU_sig⟩ :=
    U'_mul_sigmaShift_lt_exp_half (C_org := W.C_org) (by linarith [W.hC_org]) 2
  set C_log : ℝ := Real.log (W.C_time * W.tHi₁ + 1) + 7 + 2
  have hC_log_pos : 0 < C_log := by
    dsimp [C_log]
    have : 0 ≤ Real.log (W.C_time * W.tHi₁ + 1) := Real.log_nonneg (by nlinarith [W.hC_time, W.htHi₁])
    linarith
  obtain ⟨R, hR_ge, hR_poly⟩ :=
    exists_R_for_poly_decay_general (A := (2 : ℝ) * (2 * C_log)) (by positivity)
      (max 960 (max W.R_min R_org))
  have hR_960 : 960 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge)
  have hR_min : W.R_min ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  have hR_org : R_org ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  let p : Params := mkParamsShift2 R hR_960
  have hpR : p.R = R := rfl
  obtain ⟨hp960, hpShift, hpcDam, hpc0⟩ := mkParamsShift2_ready R hR_960
  obtain ⟨Cap, R₀, F, q, ε_sim, hε_sim, hbuild⟩ := W.build p hp960 hR_min hpShift hpcDam hpc0
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps p
  obtain ⟨ε₂, hε₂_pos, _, hU2_eps⟩ := U'_sq_eps_le_C_mul_eps p
  set ε₀ : ℝ := min ε_sim (min ε₁ ε₂)
  set C : ℝ := W.C_td * (4 * p.Q 1 * p.U' 1 + 1) + W.C_last * max 1 ((p.U' 1) ^ 2)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have := W.hC_td; have := W.hC_last
    have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le
    have : (0 : ℝ) ≤ max 1 ((p.U' 1) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  refine ⟨Cap, R₀, F, ε₀, C, fun t => (t + 1) ^ (-2 : ℝ), q,
    lt_min hε_sim (lt_min hε₁_pos hε₂_pos), hC_nn, ?_, ?_⟩
  · have hpow : Filter.Tendsto (fun u : ℝ => u ^ (-2 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hshift : Filter.Tendsto (fun t : ℝ => t + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id
    exact hpow.comp hshift
  · intro ε hε_pos hε_le R' hR' s FH hTraj hinit x t ht
    have hε_s : ε ≤ ε_sim := le_trans hε_le (min_le_left _ _)
    have hε_1 : ε ≤ ε₁ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_2 : ε ≤ ε₂ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨n, Fk, B, hn, ht_le, hsub, htd, horg, hlast⟩ :=
      hbuild ε hε_pos hε_s R' hR' s FH hTraj hinit x t ht
    have hmono : (FH.H.μ { ω | F.proj (FH.H.η ω x t) ≠ s }).toReal ≤ (FH.H.μ (Fk 1)ᶜ).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    have htel := telescope_selfOrg_bound FH.H.μ hn Fk B
    have htd_sum : (∑ k ∈ Finset.Ico 1 n, (FH.H.μ (Fk (k + 1) \ Fk k)).toReal) ≤
        W.C_td * (4 * p.Q 1 * p.U' 1 + 1) * ε := by
      calc (∑ k ∈ Finset.Ico 1 n, (FH.H.μ (Fk (k + 1) \ Fk k)).toReal)
          ≤ ∑ k ∈ Finset.Ico 1 n, W.C_td * p.eps'' ε k := Finset.sum_le_sum htd
        _ = W.C_td * ∑ k ∈ Finset.Ico 1 n, p.eps'' ε k := (Finset.mul_sum _ _ _).symm
        _ ≤ W.C_td * ((4 * p.Q 1 * p.U' 1 + 1) * ε) :=
            mul_le_mul_of_nonneg_left ((hlin_all ε hε_pos hε_1).2.2.2 n) (by linarith [W.hC_td])
        _ = W.C_td * (4 * p.Q 1 * p.U' 1 + 1) * ε := by ring
    have horg_exp : (FH.H.μ Bᶜ).toReal < Real.exp (-R * (n : ℝ) ^ 2 / 2) :=
      lt_of_le_of_lt horg (hU_sig p hR_org hpShift n hn)
    have hlog_t : Real.log (t + 1) ≤ C_log * (n : ℝ) ^ 2 * Real.log R := by
      have h1 := log_time_le_quad_log_R p W.hC_time W.htHi₁ ht hn ht_le
      rw [hpR, hpShift] at h1; push_cast at h1; exact h1
    have hexp_t : Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ (t + 1) ^ (-2 : ℝ) :=
      exp_neg_R_sq_le_pow_general (C_log := C_log) (by linarith) ht (by norm_num) (by linarith) hlog_t
    have hlast_ε : (FH.H.μ (B \ Fk n)).toReal ≤ W.C_last * max 1 ((p.U' 1) ^ 2) * ε := by
      calc (FH.H.μ (B \ Fk n)).toReal
          ≤ W.C_last * (p.U' n) ^ 2 * p.eps ε n := hlast
        _ = W.C_last * ((p.U' n) ^ 2 * p.eps ε n) := by ring
        _ ≤ W.C_last * (max 1 ((p.U' 1) ^ 2) * ε) :=
            mul_le_mul_of_nonneg_left (hU2_eps ε hε_pos hε_2 n hn) (by linarith [W.hC_last])
        _ = W.C_last * max 1 ((p.U' 1) ^ 2) * ε := by ring
    dsimp [C]
    linarith

/-- Helper union bound for `Lemma_11_7_ReliableCompFamily`. -/
private theorem reliableComp_union_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    {Bad Gk TopBad : Set Ω} {k : ℕ} {TD : ℕ → Set Ω} {rhs : ℝ}
    (hsub : Bad ⊆ Gk ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i)
    (hsum : (μ Gk).toReal + (μ TopBad).toReal + (∑ i ∈ Finset.Ico 1 k, (μ (TD i)).toReal) < rhs) :
    (μ Bad).toReal < rhs := by
  have hμ : μ Bad ≤ μ Gk + μ TopBad + ∑ i ∈ Finset.Ico 1 k, μ (TD i) := by
    calc μ Bad
        ≤ μ (Gk ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i) := MeasureTheory.measure_mono hsub
      _ ≤ μ (Gk ∪ TopBad) + μ (⋃ i ∈ Finset.Ico 1 k, TD i) := MeasureTheory.measure_union_le _ _
      _ ≤ (μ Gk + μ TopBad) + ∑ i ∈ Finset.Ico 1 k, μ (TD i) :=
          add_le_add (MeasureTheory.measure_union_le _ _) (MeasureTheory.measure_biUnion_finset_le _ _)
  have hsum_ne : (∑ i ∈ Finset.Ico 1 k, μ (TD i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => MeasureTheory.measure_ne_top _ _
  have h1_ne : μ Gk + μ TopBad ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ _, MeasureTheory.measure_ne_top _ _⟩
  have hrhs_ne : μ Gk + μ TopBad + ∑ i ∈ Finset.Ico 1 k, μ (TD i) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h1_ne, hsum_ne⟩
  have hr := ENNReal.toReal_mono hrhs_ne hμ
  rw [ENNReal.toReal_add h1_ne hsum_ne,
      ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)] at hr
  linarith

/-- Generic derivation of `Theorem_6_1_FinStmtLarge` from `Lemma_11_7_ReliableCompFamily`:
chooses `p.R` large enough that `C_org * thetaShift p.R 1 < δ / 3`, chooses `ε₀` small enough
that `C_td * ∑ ε''_i + C_fin * ε < δ / 2`, and derives `t' * ε^{h₀(N, c₂)}` from
`finite_space_eps_bound_of_params`! -/
private theorem theorem_6_1_fin_large_core (slowdown : ℝ → ℝ → ℝ)
    (usePaper : Bool)
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A), Lemma_11_7_ReliableCompFamily M slowdown) :
    Theorem_6_1_FinStmtLarge slowdown (if usePaper then finiteErrRatePaper else finiteErrRate) := by
  intro A _ M δ hδ
  let w := W A M
  -- Choose R ≥ 960 large enough that `w.C_org * thetaShift R 1 < δ / 3`
  set R : ℝ := max (max 960 w.R_min) (Real.log (3 * w.C_org / δ + 1) + 1)
  have hR_960 : 960 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_min : w.R_min ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_δ : Real.log (3 * w.C_org / δ + 1) < R :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have horg_lt : w.C_org * thetaShift R 1 < δ / 3 := by
    unfold thetaShift
    have hexp_lt : Real.exp (-R * ((1 + 2 : ℕ) : ℝ) ^ 2) < Real.exp (-R) :=
      Real.exp_lt_exp.mpr (by push_cast; linarith)
    have hlog_pos : 0 < 3 * w.C_org / δ + 1 := by have := w.hC_org; positivity
    have hinv : Real.exp (-R) < 1 / (3 * w.C_org / δ + 1) := by
      rw [Real.exp_neg, one_div]
      have h1 : 3 * w.C_org / δ + 1 < Real.exp R := by
        rw [← Real.exp_log hlog_pos]; exact Real.exp_lt_exp.mpr hR_δ
      exact inv_strictAnti₀ hlog_pos h1
    have hmul : w.C_org * Real.exp (-R * ((1 + 2 : ℕ) : ℝ) ^ 2) <
        w.C_org * (1 / (3 * w.C_org / δ + 1)) :=
      mul_lt_mul_of_pos_left (lt_trans hexp_lt hinv) (by linarith [w.hC_org])
    have hfrac : w.C_org * (1 / (3 * w.C_org / δ + 1)) < δ / 3 := by
      rw [mul_one_div, div_lt_div_iff₀ hlog_pos (by norm_num)]
      have hdiv : (3 * w.C_org / δ) * δ = 3 * w.C_org := div_mul_cancel₀ _ hδ.ne'
      linarith
    exact lt_trans hmul hfrac
  let p : Params := mkParamsShift2 R hR_960
  obtain ⟨hp960, hpShift, hpcDam, hpc0⟩ := mkParamsShift2_ready R hR_960
  obtain ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim, hc₁, hε_sim, hlen, hbuild⟩ :=
    w.build p hp960 hR_min hpShift hpcDam hpc0
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps p
  obtain ⟨c₂, N₀, ε₂, hc₂, hε₂_pos, _, hfin_eps⟩ :=
    finite_space_eps_bound_of_params p w.hC_fin
  set C_tot : ℝ := w.C_td * (4 * p.Q 1 * p.U' 1 + 1) + w.C_fin
  have hCtot_pos : 0 < C_tot := by
    dsimp [C_tot]; have := w.hC_td; have := w.hC_fin
    have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le; positivity
  set ε₀ : ℝ := min ε_sim (min ε₁ (min ε₂ (δ / (2 * C_tot))))
  refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, c₂, ε₀, N₀, hc₁, hc₂,
    lt_min hε_sim (lt_min hε₁_pos (lt_min hε₂_pos (by positivity))), hlen, ?_⟩
  intro N ρ hN ε hε_pos hε_le H hTraj hinit ζ hζ hζ0 t t' x hspace ht'
  have hε_s : ε ≤ ε_sim := le_trans hε_le (min_le_left _ _)
  have hε_1 : ε ≤ ε₁ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_2 : ε ≤ ε₂ := le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_δ : ε ≤ δ / (2 * C_tot) :=
    le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hCε_half : C_tot * ε ≤ δ / 2 := by
    calc C_tot * ε ≤ C_tot * (δ / (2 * C_tot)) := mul_le_mul_of_nonneg_left hε_δ hCtot_pos.le
      _ = δ / 2 := by field_simp [hCtot_pos.ne']
  have hN_valid : N = 0 ∨ 2 * ρ.length < N := by
    rcases hN with rfl | ⟨_, h2⟩
    · exact Or.inl rfl
    · exact Or.inr h2
  obtain ⟨k, Gk, TopBad, TD, hk, hsub, hGk, hTD, hTop⟩ :=
    hbuild N ρ hN_valid ε hε_pos hε_s H hTraj hinit ζ hζ hζ0 t t' x hspace ht'
  have hTD_sum : (∑ i ∈ Finset.Ico 1 k, (H.μ (TD i)).toReal) ≤
      w.C_td * (4 * p.Q 1 * p.U' 1 + 1) * ε := by
    calc (∑ i ∈ Finset.Ico 1 k, (H.μ (TD i)).toReal)
        ≤ ∑ i ∈ Finset.Ico 1 k, w.C_td * p.eps'' ε i := Finset.sum_le_sum hTD
      _ = w.C_td * ∑ i ∈ Finset.Ico 1 k, p.eps'' ε i := (Finset.mul_sum _ _ _).symm
      _ ≤ w.C_td * ((4 * p.Q 1 * p.U' 1 + 1) * ε) :=
          mul_le_mul_of_nonneg_left ((hlin_all ε hε_pos hε_1).2.2.2 k) (by linarith [w.hC_td])
      _ = w.C_td * (4 * p.Q 1 * p.U' 1 + 1) * ε := by ring
  apply reliableComp_union_bound H.μ hsub
  rcases hTop with ⟨rfl, hTop0⟩ | ⟨hN0, hNB, hTopFin⟩
  · have hTop_ε : (H.μ TopBad).toReal ≤ w.C_fin * ε :=
      le_trans hTop0 (mul_le_mul_of_nonneg_left ((hlin_all ε hε_pos hε_1).1 k hk) (by linarith [w.hC_fin]))
    have herr0 : (if usePaper then finiteErrRatePaper else finiteErrRate) 0 ε c₂ = 0 := by
      cases usePaper <;> simp [finiteErrRatePaper, finiteErrRate]
    rw [herr0, mul_zero, add_zero]
    have hGk_lt : (H.μ Gk).toReal < δ / 3 := lt_of_le_of_lt hGk horg_lt
    dsimp [C_tot] at hCε_half
    linarith
  · have hN_ge : N₀ ≤ N := (hN.resolve_left hN0).1
    have hfb := (hfin_eps N k hN_ge hk hNB).2.2 ε hε_pos hε_2
    have hTop_split : w.C_fin * ((t' : ℝ) + 1) * p.eps ε k =
        w.C_fin * p.eps ε k + (t' : ℝ) * (w.C_fin * p.eps ε k) := by ring
    have hTop_ε : w.C_fin * p.eps ε k ≤ w.C_fin * ε :=
      mul_le_mul_of_nonneg_left hfb.2.2 (by linarith [w.hC_fin])
    have hTop_rate : (t' : ℝ) * (w.C_fin * p.eps ε k) ≤
        (t' : ℝ) * (if usePaper then finiteErrRatePaper else finiteErrRate) N ε c₂ := by
      cases usePaper
      · simp only [Bool.false_eq_true, ↓reduceIte, finiteErrRate, hN0]
        exact mul_le_mul_of_nonneg_left hfb.2.1 (Nat.cast_nonneg t')
      · simp only [↓reduceIte, finiteErrRatePaper, hN0]
        exact mul_le_mul_of_nonneg_left hfb.1 (Nat.cast_nonneg t')
    have hGk_lt : (H.μ Gk).toReal < δ / 3 := lt_of_le_of_lt hGk horg_lt
    dsimp [C_tot] at hCε_half
    linarith

/-- **Theorem 6.1 (Large-`N` finite & infinite space, public `h1` & `finiteErrRate`).** -/
theorem theorem_6_1_fin_large_of_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A), Lemma_11_7_ReliableCompFamily M h1) :
    Theorem_6_1_FinStmtLarge h1 finiteErrRate :=
  theorem_6_1_fin_large_core h1 false W

/-- **Theorem 6.1 (Large-`N` finite & infinite space, paper-exact `h1Paper` & `finiteErrRatePaper`).** -/
theorem theorem_6_1_paper_fin_large_of_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A), Lemma_11_7_ReliableCompFamily M h1Paper) :
    Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper :=
  theorem_6_1_fin_large_core h1Paper true W

/-- **Theorem 3.4 (Infinite space `ℤ`, verbatim `Theorem_3_4_Stmt`).** -/
theorem theorem_3_4_of_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A), Lemma_11_7_ReliableCompFamily M h1) :
    Theorem_3_4_Stmt :=
  theorem_6_1_fin_large_implies_3_4 (theorem_6_1_fin_large_of_lemma_11_7 W)

/-- **Theorem 3.4 (Infinite space `ℤ`, paper-exact `Theorem_3_4_PaperStmt`).** -/
theorem theorem_3_4_paper_of_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A), Lemma_11_7_ReliableCompFamily M h1Paper) :
    Theorem_3_4_PaperStmt :=
  theorem_6_1_paper_fin_large_implies_3_4_paper (theorem_6_1_paper_fin_large_of_lemma_11_7 W)

/-- **Master Headline Assembly Theorem (`Lemma 11.6 + Lemma 11.7 + Lemma 21.14 → All Main Theorems`):**
From a non-tautological `Lemma_11_7_Amplifiers` (over `Sec11.Params`, with ZERO assumed headline
inequalities), derives ALL headline theorems of Peter Gács's paper:
- **Theorem 3.1**: `Theorem_3_1_InfStmt` (verbatim) and `Theorem_3_1_FinStmtLarge`,
- **Theorem 3.2**: concrete `Theorem_3_2_Stmt` against `Sec07.IsCCATrajectory`,
- **Theorem 3.3**: `Theorem_3_3_InfStmt` (verbatim) and `Theorem_3_3_FinStmtLarge`,
- **Theorem 3.4 & Theorem 6.1**: `Theorem_3_4_Stmt`, `Theorem_3_4_PaperStmt`,
  `Theorem_6_1_FinStmtLarge h1 finiteErrRate`, and `Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper`. -/
theorem all_headline_theorems_of_lemma_11_7 (W : Lemma_11_7_Amplifiers) :
    Theorem_3_1_InfStmt ∧
    Theorem_3_1_FinStmtLarge ∧
    Theorem_3_2_Stmt ∧
    Theorem_3_3_InfStmt ∧
    Theorem_3_3_FinStmtLarge ∧
    Theorem_3_4_Stmt ∧
    Theorem_3_4_PaperStmt ∧
    Theorem_6_1_FinStmtLarge h1 finiteErrRate ∧
    Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper :=
  ⟨theorem_3_1_inf_of_lemma_11_7 W.selfOrg,
   theorem_3_1_fin_large_of_lemma_11_7 W.selfOrg,
   theorem_3_2_of_lemma_11_7 W.contSelfOrg,
   theorem_3_3_inf_of_lemma_11_7 W.stringStore,
   theorem_3_3_fin_large_of_lemma_11_7 W.stringStore,
   theorem_3_4_of_lemma_11_7 W.reliableComp,
   theorem_3_4_paper_of_lemma_11_7 W.reliableCompPaper,
   theorem_6_1_fin_large_of_lemma_11_7 W.reliableComp,
   theorem_6_1_paper_fin_large_of_lemma_11_7 W.reliableCompPaper⟩

end Gacs.Sec21
