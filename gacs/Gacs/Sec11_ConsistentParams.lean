import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec12_ProgramOutline
import Gacs.Sec16_SharpProgress
import Gacs.Sec20_RobustSimulation
import Gacs.Sec09_ColonyRuleProg
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Section 11 (Consistent Parameters): Resolving Erratum A4 (`U'_k = p₁ · U_k`)

Resolves **Erratum A4** (`AUDIT_Lemma_11_7.md`, Step E.3): the paper-level inconsistency between
Section 11 eq. (11.9) (`U'_k = R · Q_k / w_k = R² k² Q_k`) and Section 12 eqs. (12.2)–(12.3) +
Definition 19.2 (`U'_k = p₁ · U_k`, with `p₁ = 20 λ²` and
`U_k = (2 K + 1) R P* Q_k + ⌈6 Q_k λ⌉ + 4 Q_k`, `P* = 1 / w_{k+1} = R (k + 1)²`).

## Contents
1. **Machine-Verified Erratum A4 (`erratum_11_9_vs_12_2_U'_inconsistent`,
   `erratum_11_9_vs_12_2_factor_320`):**
   Proves that for EVERY `Sec11.Params` `p`, EVERY level `k ≥ 1`, and EVERY `Sec12.ProgramConfig`
   `c` matching `(R, Q_k, P* = 1 / w_{k+1})`, `Sec20.Uprime c` strictly exceeds `p.U' k` by a factor
   strictly greater than `40 K λ² (k + 1)² / k²` (at least `320` for `K ≥ 8, λ ≥ 1`), so
   `p.U' k = Sec20.Uprime c` is mathematically impossible under eq. (11.9).
2. **Repaired Amplifier Parameter Family (`ConsistentParams`):**
   Defines `programConfig k : Sec12.ProgramConfig` with `B_k, Q_k, R, P*_k = R (k + 1)² = 1 / w_{k+1},
   K, Δ, λ`, and defines **`U' k := Sec20.Uprime (p.programConfig k) = p₁ · U_k`** directly so that
   **`p.U' k = Sec20.Uprime (p.programConfig k)` holds identically (`rfl`) at EVERY level `k ≥ 1`**!
3. **Complete Re-Verification of Lemma 11.6 (`ConsistentParams.lemma_11_6`):**
   Re-proves ALL inequalities `(11.10)–(11.17)`, `λ < 2` (`T_hi k / T_lo k ≤ 60 / 31 < 2`),
   `T_hi k ≤ (programConfig k).lam * T_lo k` (for `60 / 31 ≤ lam < 2`), and summable tail bounds
   `∑' k, ε''_{k+1} < 1 / R² < 1 / 6` for `ConsistentParams`.
4. **Canonical `mkConsistentParams` (`R ≥ 960, K ≥ 8, 1 ≤ Δ ≤ 5, shift = 2, λ = 60 / 31, cDam = 2 · Sec10.cDam`)
   & Downstream Bridges:**
   - **Section 16 Sharp Progress & Section 20 Dwell Bounds:** `12 p₁ ≤ R`, `part3` lower-bound
     threshold `2 p₁ + (p₁ + 1) Δ + 2 p₁ + 1 ≤ R`, exact `TloStar` / `ThiStar` identities
     (with NO external `hU'` hypothesis!), and closed dwell upper bound `σ₂ - σ₁ ≤ p.T_hi tHi₁ (k + 1)`.
   - **Section 10 Scale Separation & Lemma 10.5 Preconditions:** `2 β B_k ≤ B_{k+1}`,
     `2 β T^•_k ≤ T^•_{k+1}`, `Sec10.cDam * ((B_{k+1}/B_k) * (T^•_{k+1}/T^•_k) * ε_k)² ≤ ε_{k+1}`,
     and unbounded delay `D_k = 2 T^•_k`.
   - **Section 9 Colony Rule Program Fit (`consistent_colony_satisfies_cond9_20_and_lemma_11_6`):**
     Simultaneously proves `Sec09.Cond9_20`, `colonyStateBits ≤ consistentLevelCellCap ≤ p.Cap k`,
     and the Theorem 9.2 space & word-packed time budgets
     `3 Q_k + interprCoe · (colonyProgLen + 1)² · (Cap_{k+1} / (w_k Cap_k)) ≤ U_k ≤ U'_k`
     at EVERY level `k ≥ 1`!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Gacs.Sec11.Consistent

open Gacs Gacs.Sec11 Gacs.Sec12 Gacs.Sec16.Sharp Gacs.Sec20 Gacs.Sec09 Gacs.Sec09.ColonyRuleProg

/-! ### 1. Machine-Verified Erratum A4: Eq. (11.9) vs. Eqs. (12.2)–(12.3) -/

/-- **Erratum A4 (Paper-level inconsistency between §11 eq. (11.9) and §12 eqs. (12.2)–(12.3)):**
Under eq. (11.9), `p.U' k = R * Q_k / w_k = R² k² Q_k`. Under eqs. (12.2)–(12.3) and Def. 19.2
(`P* = 1 / w_{k+1} = R (k + 1)²`), `Sec20.Uprime c = p₁ · U_k` exceeds `p.U' k` by a factor
strictly greater than `40 K λ² (k + 1)² / k²` for EVERY `Sec11.Params` `p`, EVERY `k ≥ 1`, and
EVERY matching `Sec12.ProgramConfig` `c`. In particular, `p.U' k ≠ Sec20.Uprime c`! -/
theorem erratum_11_9_vs_12_2_U'_inconsistent
    (p : Sec11.Params) (c : Sec12.ProgramConfig) {k : ℕ} (hk : 1 ≤ k)
    (hR : (c.R : ℝ) = p.R) (hQ : (c.Q : ℝ) = p.Q k)
    (hP : (c.P_star : ℝ) = 1 / p.w (k + 1)) :
    40 * (c.K : ℝ) * c.lam ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) * p.U' k <
      Sec20.Uprime c ∧
    p.U' k < Sec20.Uprime c := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hR_pos : 0 < p.R := p.R_pos
  have hQ_pos : 0 < p.Q k := p.Q_pos k
  have hP_eq : (c.P_star : ℝ) = p.R * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hP, Sec11.Params.w, one_div_one_div]
  have hU_gt : (2 * c.K * c.R * c.P_star * c.Q : ℕ) < c.U := by
    have hgs := c.growStart_eq
    have hgl := c.growLen_pos
    unfold Sec12.ProgramConfig.U Sec12.ProgramConfig.growEnd
    have hRPQ_pos : 0 < c.R * c.P_star * c.Q := by
      have := c.hR; have := c.hP; have := c.hQ; positivity
    have h2 : 2 * c.K * c.R * c.P_star * c.Q < (2 * c.K + 1) * c.R * c.P_star * c.Q := by
      nlinarith
    omega
  have hU_gt_R : 2 * (c.K : ℝ) * p.R * (p.R * ((k + 1 : ℕ) : ℝ) ^ 2) * p.Q k < (c.U : ℝ) := by
    have hcast : ((2 * c.K * c.R * c.P_star * c.Q : ℕ) : ℝ) < (c.U : ℝ) := by
      exact_mod_cast hU_gt
    push_cast at hcast
    rwa [hR, hQ, hP_eq] at hcast
  have hU'_id : p.U' k = p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k := by
    rw [p.U'_eq hk, Sec11.Params.Q]; ring
  have hLHS_eq :
      40 * (c.K : ℝ) * c.lam ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) * p.U' k =
      c.p1 * (2 * (c.K : ℝ) * p.R * (p.R * ((k + 1 : ℕ) : ℝ) ^ 2) * p.Q k) := by
    rw [c.p1_eq, hU'_id]
    field_simp [hk2_pos.ne']
  have hp1_pos : 0 < c.p1 := Sec20.p1_pos c
  have hstrict :
      40 * (c.K : ℝ) * c.lam ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) * p.U' k <
        Sec20.Uprime c := by
    rw [hLHS_eq, Sec20.Uprime]
    exact mul_lt_mul_of_pos_left hU_gt_R hp1_pos
  have hfac_ge : (1 : ℝ) ≤ 40 * (c.K : ℝ) * c.lam ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    have hK1 : (1 : ℝ) ≤ (c.K : ℝ) := by exact_mod_cast c.hK
    have hlam1 : (1 : ℝ) ≤ c.lam ^ 2 := by nlinarith [c.hlam_ge]
    have hrat1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [one_le_div hk2_pos]
      push_cast; nlinarith
    have h40 : (40 : ℝ) ≤ 40 * (c.K : ℝ) * c.lam ^ 2 := by nlinarith
    nlinarith
  have hU'_pos : 0 < p.U' k := p.U'_pos hk
  exact ⟨hstrict, lt_of_le_of_lt (by nlinarith) hstrict⟩

/-- **Erratum A4 Corollary (Factor `> 320` for `K ≥ 8`):**
Whenever `c.K ≥ 8` (required by Lemma 20.7), `Sec20.Uprime c > 320 * p.U' k` and hence
`p.U' k ≠ Sec20.Uprime c` for every `k ≥ 1`. -/
theorem erratum_11_9_vs_12_2_factor_320
    (p : Sec11.Params) (c : Sec12.ProgramConfig) {k : ℕ} (hk : 1 ≤ k)
    (hK8 : 8 ≤ c.K) (hR : (c.R : ℝ) = p.R) (hQ : (c.Q : ℝ) = p.Q k)
    (hP : (c.P_star : ℝ) = 1 / p.w (k + 1)) :
    320 * p.U' k < Sec20.Uprime c ∧ p.U' k ≠ Sec20.Uprime c := by
  have ⟨h1, h2⟩ := erratum_11_9_vs_12_2_U'_inconsistent p c hk hR hQ hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hK : (8 : ℝ) ≤ (c.K : ℝ) := by exact_mod_cast hK8
  have hlam : (1 : ℝ) ≤ c.lam ^ 2 := by nlinarith [c.hlam_ge]
  have hrat : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    rw [one_le_div hk2_pos]; push_cast; nlinarith
  have h320 : (320 : ℝ) ≤ 40 * (c.K : ℝ) * c.lam ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    have h320a : (320 : ℝ) ≤ 40 * (c.K : ℝ) * c.lam ^ 2 := by nlinarith
    nlinarith
  have hU'_pos : 0 < p.U' k := p.U'_pos hk
  exact ⟨lt_of_le_of_lt (by nlinarith) h1, ne_of_lt h2⟩

/-! ### 2. Repaired Amplifier Parameter Family (`ConsistentParams`) -/

/-- **Repaired Section 11 Amplifier Parameters (`ConsistentParams`):**
Bundles integer `(R_nat, K_nat, Delta_nat)`, design dwell ratio `lam ∈ [1, 2)`, damage constant
`cDam ≥ 1`, base capacity `c₀ > 0`, and shift `shift` (with `shift = 2` repairing eq. (11.15) at
`k = 1, 2`). Unlike `Sec11.Params` (eq. (11.9)), this family defines
`U' k := Sec20.Uprime (p.programConfig k) = p₁ · U_k`, matching Section 12 eqs. (12.2)–(12.3)
and Definition 19.2 (`P*_k = 1 / w_{k+1} = R (k + 1)²`) **identically** at every level `k ≥ 1`. -/
structure ConsistentParams where
  R_nat     : ℕ
  K_nat     : ℕ
  Delta_nat : ℕ
  lam       : ℝ
  cDam      : ℝ
  c₀        : ℝ
  shift     : ℕ
  hR        : 3 ≤ R_nat
  hK        : 1 ≤ K_nat
  hDelta    : 1 ≤ Delta_nat
  hlam_ge   : 1 ≤ lam
  hlam_lt   : lam < 2
  hcDam     : 1 ≤ cDam
  hc₀       : 0 < c₀

namespace ConsistentParams

/-- Real amplifier constant `R = (R_nat : ℝ)`. -/
def R (p : ConsistentParams) : ℝ := (p.R_nat : ℝ)

/-- Bandwidth rate `w_k = 1 / (R · k²)` (eq. (11.9)). -/
noncomputable def w (p : ConsistentParams) (k : ℕ) : ℝ :=
  1 / (p.R * (k : ℝ) ^ 2)

/-- Natural-number colony size `Q_k = R_nat^(k + 1 + shift)`. -/
def Q_nat (p : ConsistentParams) (k : ℕ) : ℕ :=
  p.R_nat ^ (k + 1 + p.shift)

/-- Real colony size `Q_k = (Q_nat k : ℝ) = R^(k + 1 + shift)`. -/
noncomputable def Q (p : ConsistentParams) (k : ℕ) : ℝ :=
  (p.Q_nat k : ℝ)

/-- Natural-number inverse next-level bandwidth `P*_k = R_nat · (k + 1)² = 1 / w_{k+1}` (Def. 19.2). -/
def P_star_nat (p : ConsistentParams) (k : ℕ) : ℕ :=
  p.R_nat * (k + 1) ^ 2

/-- Natural-number body size `B_k = ∏_{1 ≤ i < k} Q_i` (`B_1 = 1`, `B_{k+1} = B_k · Q_k`). -/
def B_nat (p : ConsistentParams) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 1 => p.B_nat k * p.Q_nat k

/-- Real body size `B_k = (B_nat k : ℝ)`. -/
noncomputable def B (p : ConsistentParams) (k : ℕ) : ℝ :=
  (p.B_nat k : ℝ)

theorem R_ge_three (p : ConsistentParams) : 3 ≤ p.R := by
  unfold R; exact_mod_cast p.hR

theorem R_pos (p : ConsistentParams) : 0 < p.R := by linarith [p.R_ge_three]

theorem Q_nat_ge_three (p : ConsistentParams) (k : ℕ) : 3 ≤ p.Q_nat k := by
  unfold Q_nat
  calc 3 ≤ p.R_nat := p.hR
    _ = p.R_nat ^ 1 := (pow_one _).symm
    _ ≤ p.R_nat ^ (k + 1 + p.shift) := Nat.pow_le_pow_right (by omega) (by omega)

theorem Q_nat_pos (p : ConsistentParams) (k : ℕ) : 0 < p.Q_nat k := by
  have := p.Q_nat_ge_three k; omega

theorem B_nat_pos (p : ConsistentParams) (k : ℕ) : 0 < p.B_nat k := by
  induction k with
  | zero => simp [B_nat]
  | succ n ih =>
    cases n with
    | zero => simp [B_nat]
    | succ m => exact Nat.mul_pos ih (p.Q_nat_pos (m + 1))

theorem P_star_nat_pos (p : ConsistentParams) (k : ℕ) : 1 ≤ p.P_star_nat k := by
  unfold P_star_nat
  have h1 : 1 ≤ p.R_nat := by omega
  have h2 : 1 ≤ (k + 1) ^ 2 := by nlinarith
  exact Nat.mul_le_mul h1 h2

/-- **Exact Level-`k` Section 12 `ProgramConfig` (`programConfig k`):**
Matches `B_k, Q_k, R, P*_k = 1 / w_{k+1}, K, Δ, λ` identically for every level `k`. -/
def programConfig (p : ConsistentParams) (k : ℕ) : Sec12.ProgramConfig where
  B       := p.B_nat k
  Q       := p.Q_nat k
  R       := p.R_nat
  P_star  := p.P_star_nat k
  K       := p.K_nat
  Delta   := p.Delta_nat
  lam     := p.lam
  hB      := p.B_nat_pos k
  hQ      := by have := p.Q_nat_ge_three k; omega
  hR      := by have := p.hR; omega
  hP      := p.P_star_nat_pos k
  hK      := p.hK
  hDelta  := p.hDelta
  hlam_ge := p.hlam_ge
  hlam_lt := p.hlam_lt

/-- Exact integer colony work period `U_k = (p.programConfig k).U` (eq. (12.3)). -/
noncomputable def U_nat (p : ConsistentParams) (k : ℕ) : ℕ :=
  (p.programConfig k).U

/-- Level-independent computation delay `p₁ = 20 λ²` (eq. (12.7)). -/
def p1 (p : ConsistentParams) : ℝ := 20 * p.lam ^ 2

/-- **Repaired approximate work period `U'_k := Sec20.Uprime (p.programConfig k) = p₁ · U_k`**
(eq. (12.2)), resolving Erratum A4 with exact equality at every level `k ≥ 1`! -/
noncomputable def U' (p : ConsistentParams) (k : ℕ) : ℝ :=
  Sec20.Uprime (p.programConfig k)

/-- Redundancy ratio `δ_k = R · w_k / Q_k` (p. 109–110). -/
noncomputable def delta (p : ConsistentParams) (k : ℕ) : ℝ :=
  p.R * p.w k / p.Q k

/-- Cell capacity `Cap_k = c₀ · B_k · (1 + δ_k)` (eq. (11.9)). -/
noncomputable def Cap (p : ConsistentParams) (k : ℕ) : ℝ :=
  p.c₀ * p.B k * (1 + p.delta k)

/-- Damage probability recursion `ε_{k+1} = cDam · (Q_k · U'_k · ε_k)²` (eq. (11.8)), `ε_1 = ε`. -/
noncomputable def eps (p : ConsistentParams) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | 1 => ε
  | k + 1 => p.cDam * (p.Q k * p.U' k * p.eps ε k) ^ 2

/-- Colony work-period damage bound `ε''_k = 4 · Q_k · U'_k · ε_k` (eq. (11.8)). -/
noncomputable def eps'' (p : ConsistentParams) (ε : ℝ) (k : ℕ) : ℝ :=
  4 * p.Q k * p.U' k * p.eps ε k

/-- Coin-bias error parameter `ε'_k = ε'_1 + ∑_{1 ≤ i < k} ε''_i` (eq. (11.8)). -/
noncomputable def eps' (p : ConsistentParams) (ε ε'₁ : ℝ) (k : ℕ) : ℝ :=
  ε'₁ + ∑ i ∈ Finset.Ico 1 k, p.eps'' ε i

/-- Lower dwell-period bound `T_•^k` (eq. (11.5)), with `T_•^1 = tLo₁`. -/
noncomputable def T_lo (p : ConsistentParams) (tLo₁ : ℝ) : ℕ → ℝ
  | 0 => tLo₁
  | 1 => tLo₁
  | k + 1 => p.T_lo tLo₁ k * (p.U' k * (1 - p.R * p.Q k / p.U' k))

/-- Upper dwell-period bound `T^{•,k}` (eq. (11.5)), with `T^{•,1} = tHi₁`. -/
noncomputable def T_hi (p : ConsistentParams) (tHi₁ : ℝ) : ℕ → ℝ
  | 0 => tHi₁
  | 1 => tHi₁
  | k + 1 => p.T_hi tHi₁ k * (p.U' k * (1 + p.R * p.Q k / p.U' k))

/-- Trickle-down delay bound `D_k = 2 · T^{•,k}` (eq. (11.1)). -/
noncomputable def D (p : ConsistentParams) (tHi₁ : ℝ) (k : ℕ) : ℝ :=
  2 * p.T_hi tHi₁ k

/-- Dwell-period ratio supremum `λ_eff = ⨆ k, T^{•, k+1} / T_•^{k+1}` (eq. (11.2)). -/
noncomputable def lambda (p : ConsistentParams) (tLo₁ tHi₁ : ℝ) : ℝ :=
  ⨆ k : ℕ, p.T_hi tHi₁ (k + 1) / p.T_lo tLo₁ (k + 1)

/-! ### 3. Exact Identities and Tight Two-Sided Bounds on `U_nat` and `U'` -/

theorem U'_eq_Uprime (p : ConsistentParams) (k : ℕ) :
    p.U' k = Sec20.Uprime (p.programConfig k) := rfl

theorem programConfig_p1_eq (p : ConsistentParams) (k : ℕ) :
    (p.programConfig k).p1 = p.p1 :=
  (p.programConfig k).p1_eq

theorem U'_eq_p1_mul_U (p : ConsistentParams) (k : ℕ) :
    p.U' k = p.p1 * (p.U_nat k : ℝ) := by
  unfold U' Sec20.Uprime U_nat
  rw [p.programConfig_p1_eq]

theorem p1_bounds (p : ConsistentParams) : 20 ≤ p.p1 ∧ p.p1 < 80 := by
  rw [← p.programConfig_p1_eq 1]
  exact (p.programConfig 1).p1_bounds

theorem Q_eq (p : ConsistentParams) (k : ℕ) :
    p.Q k = p.R ^ (k + 1 + p.shift) := by
  unfold Q Q_nat R; push_cast; rfl

theorem Q_pos (p : ConsistentParams) (k : ℕ) : 0 < p.Q k := by
  rw [p.Q_eq]; exact pow_pos p.R_pos _

theorem P_star_cast_eq_inv_w (p : ConsistentParams) (k : ℕ) :
    (p.P_star_nat k : ℝ) = 1 / p.w (k + 1) := by
  unfold P_star_nat w R
  rw [one_div_one_div]
  push_cast; ring

theorem w_pos (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) : 0 < p.w k := by
  unfold w
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity [p.R_pos]

theorem w_le_one (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) : p.w k ≤ 1 := by
  unfold w
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_le_one_of_le₀ (by nlinarith [p.R_ge_three]) (by nlinarith [p.R_ge_three])

theorem B_nat_succ (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.B_nat (k + 1) = p.B_nat k * p.Q_nat k := by
  cases k with
  | zero => omega
  | succ _ => rfl

theorem B_succ (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.B (k + 1) = p.B k * p.Q k := by
  unfold B Q
  rw [p.B_nat_succ hk]
  push_cast; rfl

theorem B_pos (p : ConsistentParams) (k : ℕ) : 0 < p.B k := by
  unfold B; exact_mod_cast p.B_nat_pos k

theorem U_nat_gt_main (p : ConsistentParams) (k : ℕ) :
    (2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k < p.U_nat k := by
  unfold U_nat
  have hgs : (p.programConfig k).growStart =
      (2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k := by
    rw [(p.programConfig k).growStart_eq]
    change (2 * p.K_nat + 1) * p.R_nat * (p.R_nat * (k + 1) ^ 2) * p.Q_nat k = _
    ring
  have hgl := (p.programConfig k).growLen_pos
  unfold Sec12.ProgramConfig.U Sec12.ProgramConfig.growEnd
  omega

theorem U_nat_le_main (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.U_nat k ≤ (2 * p.K_nat + 2) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k := by
  unfold U_nat
  have hgs : (p.programConfig k).growStart =
      (2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k := by
    rw [(p.programConfig k).growStart_eq]
    change (2 * p.K_nat + 1) * p.R_nat * (p.R_nat * (k + 1) ^ 2) * p.Q_nat k = _
    ring
  have hgl : (p.programConfig k).growLen ≤ 12 * p.Q_nat k := (p.programConfig k).growLen_bounds.2
  have h36 : 16 ≤ p.R_nat ^ 2 * (k + 1) ^ 2 := by
    have hR2 : 9 ≤ p.R_nat ^ 2 := by have := p.hR; nlinarith
    have hk2 : 4 ≤ (k + 1) ^ 2 := by nlinarith
    nlinarith
  have h16Q : 16 * p.Q_nat k ≤ p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k :=
    Nat.mul_le_mul_right _ h36
  unfold Sec12.ProgramConfig.U Sec12.ProgramConfig.growEnd
  change (p.programConfig k).growStart + (p.programConfig k).growLen + 4 * p.Q_nat k ≤ _
  have hsplit : (2 * p.K_nat + 2) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k =
      (2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k +
        p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k := by ring
  omega

theorem U_nat_pos (p : ConsistentParams) (k : ℕ) : 0 < p.U_nat k :=
  Sec20.U_pos (p.programConfig k)

theorem U'_pos (p : ConsistentParams) (k : ℕ) : 0 < p.U' k :=
  Sec20.Uprime_pos (p.programConfig k)

/-- Sharp lower bound on `p.U' k`:
`p.p1 * (2 * K + 1) * R² * (k + 1)² * Q_k < p.U' k`. -/
theorem U'_gt_main (p : ConsistentParams) (k : ℕ) :
    p.p1 * (((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) < p.U' k := by
  rw [p.U'_eq_p1_mul_U]
  have hp1_pos : 0 < p.p1 := by linarith [p.p1_bounds.1]
  have hcast : (((2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k : ℕ) : ℝ) <
      (p.U_nat k : ℝ) := by exact_mod_cast p.U_nat_gt_main k
  have heq : (((2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k : ℕ) : ℝ) =
      ((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
    unfold R Q; push_cast; ring
  rw [heq] at hcast
  exact mul_lt_mul_of_pos_left hcast hp1_pos

/-- Tight upper bound on `p.U' k` in terms of `p.p1`:
`p.U' k ≤ p.p1 * (2 * K + 2) * R² * (k + 1)² * Q_k`. -/
theorem U'_le_p1_main (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.U' k ≤ p.p1 * (((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) := by
  rw [p.U'_eq_p1_mul_U]
  have hp1_nn : 0 ≤ p.p1 := by linarith [p.p1_bounds.1]
  have hcast : (p.U_nat k : ℝ) ≤
      (((2 * p.K_nat + 2) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k : ℕ) : ℝ) := by
    exact_mod_cast p.U_nat_le_main hk
  have heq : (((2 * p.K_nat + 2) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k : ℕ) : ℝ) =
      ((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
    unfold R Q; push_cast; ring
  rw [heq] at hcast
  exact mul_le_mul_of_nonneg_left hcast hp1_nn

/-- Polynomial upper constant `cU = 640 * (K + 1)` comparing `U'_k` to eq. (11.9)'s `R^(k+3+shift) k²`. -/
def cU (p : ConsistentParams) : ℝ := 640 * ((p.K_nat + 1 : ℕ) : ℝ)

theorem cU_ge_one (p : ConsistentParams) : 1 ≤ p.cU := by
  unfold cU
  have : (1 : ℝ) ≤ ((p.K_nat + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.K_nat + 1)
  linarith

theorem cU_pos (p : ConsistentParams) : 0 < p.cU := by linarith [p.cU_ge_one]

/-- Uniform closed-form upper bound on `p.U' k`:
`p.U' k ≤ cU * R^(k + 3 + shift) * k²` for every `k ≥ 1`. -/
theorem U'_le_cU (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.U' k ≤ p.cU * p.R ^ (k + 3 + p.shift) * (k : ℝ) ^ 2 := by
  have h1 := p.U'_le_p1_main hk
  have hp1_lt : p.p1 ≤ 80 := p.p1_bounds.2.le
  have hk1_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; nlinarith
  have hQ_eq := p.Q_eq k
  have hpow : p.R ^ 2 * p.Q k = p.R ^ (k + 3 + p.shift) := by
    rw [hQ_eq]; ring
  have hK2 : ((2 * p.K_nat + 2 : ℕ) : ℝ) = 2 * ((p.K_nat + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hR2Q_nn : 0 ≤ p.R ^ 2 * p.Q k := by positivity [p.R_pos, p.Q_pos k]
  have hK_nn : 0 ≤ ((2 * p.K_nat + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc p.U' k
      ≤ p.p1 * (((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) := h1
    _ ≤ 80 * (((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * (4 * (k : ℝ) ^ 2) * p.Q k) := by
        have hstep1 : ((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k ≤
            ((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * (4 * (k : ℝ) ^ 2) * p.Q k := by
          have : 0 ≤ ((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 := by positivity [p.R_pos]
          have := (p.Q_pos k).le
          nlinarith
        have hnn : 0 ≤ ((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
          positivity [p.R_pos, p.Q_pos k]
        nlinarith [p.p1_bounds.1]
    _ = p.cU * (p.R ^ 2 * p.Q k) * (k : ℝ) ^ 2 := by unfold cU; rw [hK2]; ring
    _ = p.cU * p.R ^ (k + 3 + p.shift) * (k : ℝ) ^ 2 := by rw [hpow]

theorem Q_mul_U'_le (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.Q k * p.U' k ≤ p.cU * p.R ^ (2 * k + 4 + 2 * p.shift) * (k : ℝ) ^ 2 := by
  calc p.Q k * p.U' k
      ≤ p.Q k * (p.cU * p.R ^ (k + 3 + p.shift) * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (p.U'_le_cU hk) (p.Q_pos k).le
    _ = p.cU * p.R ^ (2 * k + 4 + 2 * p.shift) * (k : ℝ) ^ 2 := by
        rw [p.Q_eq k]; ring

/-- **Eq. (11.16) of Lemma 11.6 (`U'_k ≥ R · Q_k / w_k`):**
Holds with a factor `> 60` of slack for every `k ≥ 1`! -/
theorem work_period_11_16 (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.U' k ≥ p.R * p.Q k / p.w k := by
  have hRHS : p.R * p.Q k / p.w k = p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k := by
    unfold w; rw [div_div_eq_mul_div, div_one]; ring
  rw [ge_iff_le, hRHS]
  have hgt := p.U'_gt_main k
  have hp1 : 20 ≤ p.p1 := p.p1_bounds.1
  have hK : (3 : ℝ) ≤ ((2 * p.K_nat + 1 : ℕ) : ℝ) := by
    have := p.hK; exact_mod_cast (by omega : 3 ≤ 2 * p.K_nat + 1)
  have hk_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hR2Q : 0 ≤ p.R ^ 2 * p.Q k := by positivity [p.R_pos, p.Q_pos k]
  have hcore : p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k ≤
      p.p1 * (((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) := by
    have h1 : p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k ≤ p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
      nlinarith
    have h2 : (1 : ℝ) ≤ p.p1 * ((2 * p.K_nat + 1 : ℕ) : ℝ) := by nlinarith
    have h3 : 0 ≤ p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by positivity [p.R_pos, p.Q_pos k]
    nlinarith
  linarith

/-- Key dwell-ratio slack bound: `R · Q_k / U'_k ≤ w_k` for every `k ≥ 1`. -/
theorem RQ_div_U'_le_w (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.R * p.Q k / p.U' k ≤ p.w k := by
  have hw := p.w_pos hk
  have hU' := p.U'_pos k
  have h16 := p.work_period_11_16 hk
  rw [ge_iff_le, div_le_iff₀ hw] at h16
  rw [div_le_iff₀ hU']
  linarith

theorem RQ_div_U'_pos (p : ConsistentParams) (k : ℕ) :
    0 < p.R * p.Q k / p.U' k :=
  div_pos (mul_pos p.R_pos (p.Q_pos k)) (p.U'_pos k)

/-! ### 4. Redundancy Ratio `δ_k` and Eqs. (11.12), (11.14), (11.15) -/

theorem delta_eq (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.delta k = 1 / ((k : ℝ) ^ 2 * p.R ^ (k + 1 + p.shift)) := by
  unfold delta w
  rw [p.Q_eq k]
  have hR : p.R ≠ 0 := p.R_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem delta_pos (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) : 0 < p.delta k := by
  rw [p.delta_eq hk]
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity [p.R_pos]

theorem delta_le_one (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) : p.delta k ≤ 1 := by
  rw [p.delta_eq hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (1 : ℝ) ≤ p.R ^ (k + 1 + p.shift) := one_le_pow₀ (by linarith [p.R_ge_three])
  have hden : (1 : ℝ) ≤ (k : ℝ) ^ 2 * p.R ^ (k + 1 + p.shift) := by nlinarith
  exact div_le_one_of_le₀ hden (by linarith)

theorem delta_ratio (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.delta (k + 1) / p.delta k = (k : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * p.R) := by
  rw [p.delta_eq (by omega), p.delta_eq hk]
  have hR : p.R ≠ 0 := p.R_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1' : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : k + 1 + 1 + p.shift = (k + 1 + p.shift) + 1 := by omega
  rw [hexp, pow_succ]
  field_simp
  ring

theorem delta_succ_lt (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.delta (k + 1) < p.delta k := by
  have hd : 0 < p.delta k := p.delta_pos hk
  have hrat : p.delta (k + 1) / p.delta k < 1 := by
    rw [p.delta_ratio hk]
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hR : (1 : ℝ) < p.R := by linarith [p.R_ge_three]
    exact (div_lt_one (by positivity [p.R_pos])).mpr (by nlinarith)
  exact (div_lt_one hd).mp hrat

theorem Cap_pos (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) : 0 < p.Cap k :=
  mul_pos (mul_pos p.hc₀ (p.B_pos k)) (by linarith [p.delta_pos hk])

/-- **Eq. (11.12) of Lemma 11.6:** `Q_k * Cap_k ≥ Cap_{k+1} * (1 + δ_{k+1})`. -/
theorem capacity_redundancy_11_12 (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.Q k * p.Cap k ≥ p.Cap (k + 1) * (1 + p.delta (k + 1)) := by
  unfold Cap
  rw [p.B_succ hk]
  have hpos : 0 < p.c₀ * (p.B k * p.Q k) := mul_pos p.hc₀ (mul_pos (p.B_pos k) (p.Q_pos k))
  have hcore : (1 + p.delta (k + 1)) * (1 + p.delta (k + 1)) ≤ 1 + p.delta k := by
    have hd_pos : 0 < p.delta k := p.delta_pos hk
    have hd1_le : p.delta (k + 1) ≤ 1 := p.delta_le_one (by omega)
    have hd1_eq : p.delta (k + 1) =
        p.delta k * ((k : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * p.R)) := by
      rw [← p.delta_ratio hk]
      field_simp [hd_pos.ne']
    have hfrac : (k : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * p.R) ≤ 1 / 3 := by
      have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hR : (3 : ℝ) ≤ p.R := p.R_ge_three
      rw [div_le_div_iff₀ (by positivity [p.R_pos]) (by norm_num)]
      nlinarith
    have hdp : 0 < p.delta (k + 1) := p.delta_pos (by omega)
    have hstep : p.delta (k + 1) ≤ p.delta k * (1 / 3) := by
      rw [hd1_eq]
      exact mul_le_mul_of_nonneg_left hfrac hd_pos.le
    nlinarith
  nlinarith

/-- **Eq. (11.14) of Lemma 11.6:** `w_k * Q_k * Cap_k > w_{k+1} * Cap_{k+1}`. -/
theorem bandwidth_11_14 (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) := by
  unfold Cap
  rw [p.B_succ hk]
  have hw : p.w (k + 1) < p.w k := by
    unfold w
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    apply one_div_lt_one_div_of_lt (by positivity [p.R_pos])
    exact mul_lt_mul_of_pos_left (by nlinarith) p.R_pos
  have hd : p.delta (k + 1) < p.delta k := p.delta_succ_lt hk
  have hw1 : 0 < p.w (k + 1) := p.w_pos (by omega)
  have hd1 : 0 < 1 + p.delta (k + 1) := by linarith [p.delta_pos (by omega : 1 ≤ k + 1)]
  have hpos : 0 < p.c₀ * p.B k * p.Q k := mul_pos (mul_pos p.hc₀ (p.B_pos k)) (p.Q_pos k)
  have hcore : p.w (k + 1) * (1 + p.delta (k + 1)) < p.w k * (1 + p.delta k) := by nlinarith
  have hL : p.w k * p.Q k * (p.c₀ * p.B k * (1 + p.delta k)) =
      (p.w k * (1 + p.delta k)) * (p.c₀ * p.B k * p.Q k) := by ring
  have hR' : p.w (k + 1) * (p.c₀ * (p.B k * p.Q k) * (1 + p.delta (k + 1))) =
      (p.w (k + 1) * (1 + p.delta (k + 1))) * (p.c₀ * p.B k * p.Q k) := by ring
  rw [gt_iff_lt, hL, hR']
  exact mul_lt_mul_of_pos_right hcore hpos

/-- **Eq. (11.15) of Lemma 11.6 (with `shift = 2` and `R ≥ 20`):**
`w_{k+1} * Q_k ≥ R * (1 / w_k + 1 / w_{k+1})`. -/
theorem bandwidth_11_15_shifted (p : ConsistentParams) (hshift : p.shift = 2) (hR : 20 ≤ p.R)
    {k : ℕ} (hk : 1 ≤ k) :
    p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) := by
  let q : Sec11.Params :=
    { R := p.R, cDam := p.cDam, c₀ := p.c₀, shift := p.shift,
      hR := p.R_ge_three, hcDam := p.hcDam, hc₀ := p.hc₀ }
  have h := q.bandwidth_11_15_shifted hshift hR hk
  have hw1 : p.w k = q.w k := rfl
  have hw2 : p.w (k + 1) = q.w (k + 1) := rfl
  have hQ : p.Q k = q.Q k := p.Q_eq k
  rw [hw1, hw2, hQ]
  exact h

/-! ### 5. Capacity & Bandwidth Logarithmic Bounds (Eqs. (11.11) and (11.13)) -/

private lemma succ_sq_le_three_pow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 3 ^ (k + 1)
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have ih := succ_sq_le_three_pow (n + 1)
    have hstep : (n + 3) ^ 2 ≤ 3 * (n + 2) ^ 2 := by nlinarith
    calc (n + 3) ^ 2 ≤ 3 * (n + 2) ^ 2 := hstep
      _ ≤ 3 * 3 ^ (n + 2) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 3) := by ring

private lemma cube_le_B (p : ConsistentParams) {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ p.B k := by
  induction k with
  | zero => omega
  | succ n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      have hB3 : p.B 3 = p.R ^ (5 + 2 * p.shift) := by
        unfold B B_nat Q_nat R; push_cast; ring
      have hpow : (3 : ℝ) ^ 5 ≤ p.R ^ (5 + 2 * p.shift) :=
        le_trans (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_left₀ (by norm_num) p.R_ge_three _)
      rw [hB3]; norm_num at hpow ⊢; linarith
    | e + 3 =>
      set j : ℕ := e + 3
      have hih : (j : ℝ) ^ 2 * ((j : ℝ) + 1) ≤ p.B j := ih (by omega)
      have hQ3 : (3 : ℝ) ≤ p.Q j := by
        unfold Q; exact_mod_cast p.Q_nat_ge_three j
      have hpoly : ((j + 1 : ℕ) : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) + 1) ≤
          3 * ((j : ℝ) ^ 2 * ((j : ℝ) + 1)) := by
        push_cast; have : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
        nlinarith [sq_nonneg ((j : ℝ) - 3)]
      rw [p.B_succ (by omega : 1 ≤ j)]
      have hBnn := (p.B_pos j).le
      nlinarith

theorem R_pow4_le_U'_one (p : ConsistentParams) : p.R ^ 4 ≤ p.U' 1 := by
  have h1 := p.U'_gt_main 1
  have hp1 : 20 ≤ p.p1 := p.p1_bounds.1
  have hK : (3 : ℝ) ≤ ((2 * p.K_nat + 1 : ℕ) : ℝ) := by
    have := p.hK; exact_mod_cast (by omega : 3 ≤ 2 * p.K_nat + 1)
  have hQ1 : p.R ^ 2 ≤ p.Q 1 := by
    rw [p.Q_eq 1]
    exact pow_le_pow_right₀ (by linarith [p.R_ge_three]) (by omega)
  have hR2_nn : 0 ≤ p.R ^ 2 := sq_nonneg p.R
  have hstep : p.R ^ 4 ≤ p.R ^ 2 * p.Q 1 := by
    calc p.R ^ 4 = p.R ^ 2 * p.R ^ 2 := by ring
      _ ≤ p.R ^ 2 * p.Q 1 := mul_le_mul_of_nonneg_left hQ1 hR2_nn
  have hcoeff : (1 : ℝ) ≤ p.p1 * ((2 * p.K_nat + 1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) ^ 2 := by
    norm_num; nlinarith
  have hcore : p.R ^ 2 * p.Q 1 ≤
      p.p1 * (((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((1 + 1 : ℕ) : ℝ) ^ 2 * p.Q 1) := by
    have hrew : p.p1 * (((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((1 + 1 : ℕ) : ℝ) ^ 2 * p.Q 1) =
        (p.p1 * ((2 * p.K_nat + 1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) ^ 2) * (p.R ^ 2 * p.Q 1) := by ring
    rw [hrew]
    nlinarith [mul_nonneg hR2_nn (p.Q_pos 1).le]
  linarith

/-- Key comparison between `U'_k` and `U'_1`:
`p.U' k ≤ p.U' 1 * (((k + 1)² / 2) * R^(k - 1))` for all `k ≥ 1`. -/
theorem U'_le_U'_one_mul (p : ConsistentParams) {k : ℕ} (hk : 1 ≤ k) :
    p.U' k ≤ p.U' 1 * ((((k + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (k - 1)) := by
  have h1 := p.U'_gt_main 1
  have hk_ub := p.U'_le_p1_main hk
  have hK_le : ((2 * p.K_nat + 2 : ℕ) : ℝ) ≤ 2 * ((2 * p.K_nat + 1 : ℕ) : ℝ) := by
    have := p.hK; exact_mod_cast (by omega : 2 * p.K_nat + 2 ≤ 2 * (2 * p.K_nat + 1))
  have hQ_rel : p.Q k = p.Q 1 * p.R ^ (k - 1) := by
    rw [p.Q_eq k, p.Q_eq 1, ← pow_add]
    congr 1; omega
  have h1_rew :
      p.p1 * (((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((1 + 1 : ℕ) : ℝ) ^ 2 * p.Q 1) =
      4 * (p.p1 * ((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * p.Q 1) := by
    norm_num; ring
  have hbase_le : 4 * (p.p1 * ((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * p.Q 1) ≤ p.U' 1 := by
    linarith
  have hfac_nn : 0 ≤ (((k + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (k - 1) := by positivity [p.R_pos]
  have hprod_nn : 0 ≤ p.p1 * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
    have := p.p1_bounds.1; positivity [p.R_pos, p.Q_pos k]
  calc p.U' k
      ≤ p.p1 * (((2 * p.K_nat + 2 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) := hk_ub
    _ = ((2 * p.K_nat + 2 : ℕ) : ℝ) * (p.p1 * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) := by ring
    _ ≤ (2 * ((2 * p.K_nat + 1 : ℕ) : ℝ)) * (p.p1 * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k) :=
        mul_le_mul_of_nonneg_right hK_le hprod_nn
    _ = (4 * (p.p1 * ((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * p.Q 1)) *
          ((((k + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (k - 1)) := by rw [hQ_rel]; ring
    _ ≤ p.U' 1 * ((((k + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (k - 1)) :=
        mul_le_mul_of_nonneg_right hbase_le hfac_nn

/-- **Eq. (11.13) of Lemma 11.6 (`w_k * Cap_k ≥ R * log_2(U'_k)`):**
Holds for ALL `k ≥ 1` once `c₀ ≥ R² * log_2(U'_1)`! -/
theorem bandwidth_capacity_11_13 (p : ConsistentParams)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀) {k : ℕ} (hk : 1 ≤ k) :
    p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) := by
  have hU1_ge : (81 : ℝ) ≤ p.U' 1 := by
    have h34 : (81 : ℝ) ≤ p.R ^ 4 := by
      calc (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
        _ ≤ p.R ^ 4 := pow_le_pow_left₀ (by norm_num) p.R_ge_three 4
    linarith [p.R_pow4_le_U'_one]
  have hlogU1_nn : 0 ≤ Real.logb 2 (p.U' 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hkey : (k : ℝ) ^ 2 * Real.logb 2 (p.U' k) ≤ p.B k * Real.logb 2 (p.U' 1) := by
    match k with
    | 0 => omega
    | 1 => simp [B, B_nat]
    | 2 =>
      have hU2_le : p.U' 2 ≤ (p.U' 1) ^ 2 := by
        have hstep := p.U'_le_U'_one_mul (k := 2) (by omega)
        have hfac : (((2 + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (2 - 1) ≤ p.R ^ 4 := by
          norm_num
          have hR3 : (27 : ℝ) ≤ p.R ^ 3 := by
            calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
              _ ≤ p.R ^ 3 := pow_le_pow_left₀ (by norm_num) p.R_ge_three 3
          nlinarith [p.R_pos]
        have hfac' : (((2 + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (2 - 1) ≤ p.U' 1 :=
          le_trans hfac p.R_pow4_le_U'_one
        calc p.U' 2 ≤ p.U' 1 * ((((2 + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (2 - 1)) := hstep
          _ ≤ p.U' 1 * p.U' 1 := mul_le_mul_of_nonneg_left hfac' (p.U'_pos 1).le
          _ = (p.U' 1) ^ 2 := by ring
      have hlog2 : Real.logb 2 (p.U' 2) ≤ 2 * Real.logb 2 (p.U' 1) := by
        calc Real.logb 2 (p.U' 2)
            ≤ Real.logb 2 ((p.U' 1) ^ 2) :=
              Real.logb_le_logb_of_le (by norm_num) (p.U'_pos 2) hU2_le
          _ = 2 * Real.logb 2 (p.U' 1) := by rw [Real.logb_pow]; norm_num
      have hB2 : (9 : ℝ) ≤ p.B 2 := by
        have hB2_eq : p.B 2 = p.R ^ (2 + p.shift) := by
          unfold B B_nat Q_nat R; push_cast; ring
        rw [hB2_eq]
        exact le_trans (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ 2)
          (le_trans (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_left₀ (by norm_num) p.R_ge_three _))
      norm_num at hlog2 ⊢
      nlinarith
    | n + 3 =>
      set j : ℕ := n + 3
      have hj : 3 ≤ j := by omega
      have hUj_le : p.U' j ≤ (p.U' 1) ^ (j + 1) := by
        have hstep := p.U'_le_U'_one_mul (k := j) (by omega)
        have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ p.R ^ (j + 1) := by
          have h1 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (3 : ℝ) ^ (j + 1) := by
            exact_mod_cast succ_sq_le_three_pow j
          exact le_trans h1 (pow_le_pow_left₀ (by norm_num) p.R_ge_three _)
        have hfac : (((j + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (j - 1) ≤ (p.U' 1) ^ j := by
          calc (((j + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (j - 1)
              ≤ p.R ^ (j + 1) * p.R ^ (j - 1) := by
                have hhalf : ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ p.R ^ (j + 1) := by linarith [sq_nonneg ((j + 1 : ℕ) : ℝ)]
                exact mul_le_mul_of_nonneg_right hhalf (pow_nonneg p.R_pos.le _)
            _ = p.R ^ (2 * j) := by rw [← pow_add]; congr 1; omega
            _ ≤ p.R ^ (4 * j) := pow_le_pow_right₀ (by linarith [p.R_ge_three]) (by omega)
            _ = (p.R ^ 4) ^ j := by rw [← pow_mul]
            _ ≤ (p.U' 1) ^ j := pow_le_pow_left₀ (pow_nonneg p.R_pos.le 4) p.R_pow4_le_U'_one j
        calc p.U' j ≤ p.U' 1 * ((((j + 1 : ℕ) : ℝ) ^ 2 / 2) * p.R ^ (j - 1)) := hstep
          _ ≤ p.U' 1 * (p.U' 1) ^ j := mul_le_mul_of_nonneg_left hfac (p.U'_pos 1).le
          _ = (p.U' 1) ^ (j + 1) := (pow_succ' _ j).symm
      have hlogj : Real.logb 2 (p.U' j) ≤ ((j : ℝ) + 1) * Real.logb 2 (p.U' 1) := by
        calc Real.logb 2 (p.U' j)
            ≤ Real.logb 2 ((p.U' 1) ^ (j + 1)) :=
              Real.logb_le_logb_of_le (by norm_num) (p.U'_pos j) hUj_le
          _ = ((j + 1 : ℕ) : ℝ) * Real.logb 2 (p.U' 1) := Real.logb_pow _ _
          _ = ((j : ℝ) + 1) * Real.logb 2 (p.U' 1) := by push_cast; ring
      have hB := p.cube_le_B hj
      calc (j : ℝ) ^ 2 * Real.logb 2 (p.U' j)
          ≤ (j : ℝ) ^ 2 * (((j : ℝ) + 1) * Real.logb 2 (p.U' 1)) :=
            mul_le_mul_of_nonneg_left hlogj (sq_nonneg _)
        _ = ((j : ℝ) ^ 2 * ((j : ℝ) + 1)) * Real.logb 2 (p.U' 1) := by ring
        _ ≤ p.B j * Real.logb 2 (p.U' 1) := mul_le_mul_of_nonneg_right hB hlogU1_nn
  have hCap_ge : p.c₀ * p.B k ≤ p.Cap k := by
    unfold Cap; nlinarith [p.delta_pos hk, mul_pos p.hc₀ (p.B_pos k)]
  have hRk2_pos : 0 < p.R * (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity [p.R_pos]
  rw [ge_iff_le]
  calc p.R * Real.logb 2 (p.U' k)
      = (1 / (p.R * (k : ℝ) ^ 2)) * (p.R ^ 2 * ((k : ℝ) ^ 2 * Real.logb 2 (p.U' k))) := by
        field_simp [hRk2_pos.ne']
    _ ≤ (1 / (p.R * (k : ℝ) ^ 2)) * (p.R ^ 2 * (p.B k * Real.logb 2 (p.U' 1))) := by gcongr
    _ = p.w k * ((p.R ^ 2 * Real.logb 2 (p.U' 1)) * p.B k) := by unfold w; ring
    _ ≤ p.w k * (p.c₀ * p.B k) := by
        have := (p.B_pos k).le; have := (p.w_pos hk).le; gcongr
    _ ≤ p.w k * p.Cap k := mul_le_mul_of_nonneg_left hCap_ge (p.w_pos hk).le

/-- **Eq. (11.11) of Lemma 11.6 (`Cap_k ≥ R * log_2(U'_k)`):**
Follows immediately from eq. (11.13) since `w_k ≤ 1`. -/
theorem capacity_11_11 (p : ConsistentParams)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀) {k : ℕ} (hk : 1 ≤ k) :
    p.Cap k ≥ p.R * Real.logb 2 (p.U' k) := by
  nlinarith [p.bandwidth_capacity_11_13 hc₀ hk, p.w_le_one hk, p.Cap_pos hk]

/-! ### 6. Super-Exponential Error Decay (Eq. (11.10)), Eq. (11.17), and `ε''` Tail Bounds -/

theorem eps_succ (p : ConsistentParams) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.eps ε (k + 1) = p.cDam * (p.Q k * p.U' k * p.eps ε k) ^ 2 := by
  cases k with
  | zero => omega
  | succ _ => rfl

theorem eps_nonneg (p : ConsistentParams) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) : 0 ≤ p.eps ε k := by
  induction k with
  | zero => exact hε
  | succ n ih =>
    cases n with
    | zero => exact hε
    | succ m =>
      rw [p.eps_succ ε (by omega)]
      have hc : 0 ≤ p.cDam := by linarith [p.hcDam]
      positivity

theorem eps''_nonneg (p : ConsistentParams) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    0 ≤ p.eps'' ε k := by
  unfold eps''
  have := (p.Q_pos k).le; have := (p.U'_pos k).le; have := p.eps_nonneg hε k; positivity

private lemma nat_pow4_le_16_pow : ∀ j : ℕ, 1 ≤ j → j ^ 4 ≤ 16 ^ j
  | 0, hj => by omega
  | 1, _ => by norm_num
  | s + 2, _ => by
    have ih := nat_pow4_le_16_pow (s + 1) (by omega)
    have hmul : (s + 2) ^ 4 ≤ 16 * (s + 1) ^ 4 := by
      have h1 : s + 2 ≤ 2 * (s + 1) := by omega
      have h2 : (s + 2) ^ 4 ≤ (2 * (s + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
      linarith [show (2 * (s + 1)) ^ 4 = 16 * (s + 1) ^ 4 by ring]
    calc (s + 2) ^ 4 ≤ 16 * (s + 1) ^ 4 := hmul
      _ ≤ 16 * 16 ^ (s + 1) := Nat.mul_le_mul_left 16 ih
      _ = 16 ^ (s + 2) := by ring

private lemma nat_sq_le_4_pow (m : ℕ) : (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
  have hnat : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  calc (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by gcongr
    _ = (4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **Eq. (11.10) of Section 11 (Super-Exponential Error Decay for `ConsistentParams`):**
There exists `ε₀ ∈ (0, 1)` (depending only on `p`) such that for all `0 < ε ≤ ε₀` and all `k ≥ 1`,
`p.eps ε k ≤ ε ^ (Sec11.Params.decayExp k)`. -/
theorem eps_superexp_bound (p : ConsistentParams) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ k : ℕ, 1 ≤ k → p.eps ε k ≤ ε ^ (Sec11.Params.decayExp k) := by
  let A : ℝ := p.cDam * p.cU ^ 2 * p.R ^ (12 + 4 * p.shift) * 16
  have hA_ge : 16 ≤ A := by
    have hR1 : (1 : ℝ) ≤ p.R ^ (12 + 4 * p.shift) := one_le_pow₀ (by linarith [p.R_ge_three])
    have hc1 : 1 ≤ p.cDam := p.hcDam
    have hcU1 : 1 ≤ p.cU ^ 2 := by nlinarith [p.cU_ge_one]
    dsimp [A]
    nlinarith
  have hA_pos : 0 < A := by linarith
  have hA_neg_lt : A ^ (-16 : ℝ) < 1 := by
    rw [Real.rpow_neg hA_pos.le, inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by linarith) (by norm_num)
  refine ⟨A ^ (-16 : ℝ), Real.rpow_pos_of_pos hA_pos _, hA_neg_lt, ?_⟩
  intro ε hε_pos hε_le k hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [Sec11.Params.decayExp_one, Real.rpow_one]
      rfl
    | succ m =>
      set j : ℕ := m + 1
      have hj : 1 ≤ j := by omega
      have hih : p.eps ε j ≤ ε ^ Sec11.Params.decayExp j := ih hj
      rw [p.eps_succ ε hj]
      have hQU_nn : 0 ≤ p.Q j * p.U' j := mul_nonneg (p.Q_pos j).le (p.U'_pos j).le
      have heps_nn : 0 ≤ p.eps ε j := p.eps_nonneg hε_pos.le j
      have h1 : p.cDam * (p.Q j * p.U' j * p.eps ε j) ^ 2 ≤
          (p.cDam * (p.Q j * p.U' j) ^ 2) * (ε ^ Sec11.Params.decayExp j) ^ 2 := by
        have hsq : (p.Q j * p.U' j * p.eps ε j) ^ 2 ≤
            (p.Q j * p.U' j * ε ^ Sec11.Params.decayExp j) ^ 2 := by gcongr
        calc p.cDam * (p.Q j * p.U' j * p.eps ε j) ^ 2
            ≤ p.cDam * (p.Q j * p.U' j * ε ^ Sec11.Params.decayExp j) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by linarith [p.hcDam])
          _ = (p.cDam * (p.Q j * p.U' j) ^ 2) * (ε ^ Sec11.Params.decayExp j) ^ 2 := by ring
      have h2 : (ε ^ Sec11.Params.decayExp j) ^ 2 =
          ε ^ Sec11.Params.decayExp (j + 1) *
            ε ^ (2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1)) := by
        rw [← Real.rpow_add hε_pos]
        have hsq2 : (ε ^ Sec11.Params.decayExp j) ^ 2 = ε ^ (2 * Sec11.Params.decayExp j) := by
          rw [← Real.rpow_natCast (ε ^ Sec11.Params.decayExp j) 2, ← Real.rpow_mul hε_pos.le]
          congr 1; push_cast; ring
        rw [hsq2]; congr 1; ring
      have hfac_le : p.cDam * (p.Q j * p.U' j) ^ 2 ≤ A ^ j := by
        have hQU_sq : (p.Q j * p.U' j) ^ 2 ≤
            p.cU ^ 2 * p.R ^ (4 * j + 8 + 4 * p.shift) * (j : ℝ) ^ 4 := by
          have hq := p.Q_mul_U'_le hj
          calc (p.Q j * p.U' j) ^ 2
              ≤ (p.cU * p.R ^ (2 * j + 4 + 2 * p.shift) * (j : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ hQU_nn hq 2
            _ = p.cU ^ 2 * p.R ^ (4 * j + 8 + 4 * p.shift) * (j : ℝ) ^ 4 := by ring
        have h4 : (j : ℝ) ^ 4 ≤ (16 : ℝ) ^ j := by exact_mod_cast nat_pow4_le_16_pow j hj
        have hR_exp : p.R ^ (4 * j + 8 + 4 * p.shift) ≤ (p.R ^ (12 + 4 * p.shift)) ^ j := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by linarith [p.R_ge_three]) (by nlinarith)
        have hc_pow : p.cDam ≤ p.cDam ^ j := le_self_pow₀ p.hcDam (by omega)
        have hcU_pow : p.cU ^ 2 ≤ (p.cU ^ 2) ^ j :=
          le_self_pow₀ (by nlinarith [p.cU_ge_one]) (by omega)
        have hApow : A ^ j =
            p.cDam ^ j * (p.cU ^ 2) ^ j * (p.R ^ (12 + 4 * p.shift)) ^ j * (16 : ℝ) ^ j := by
          dsimp [A]; ring
        rw [hApow]
        have hc_nn : 0 ≤ p.cDam := by linarith [p.hcDam]
        have hR_nn : 0 ≤ p.R ^ (4 * j + 8 + 4 * p.shift) := pow_nonneg p.R_pos.le _
        calc p.cDam * (p.Q j * p.U' j) ^ 2
            ≤ p.cDam * (p.cU ^ 2 * p.R ^ (4 * j + 8 + 4 * p.shift) * (j : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hQU_sq hc_nn
          _ = (p.cDam * p.cU ^ 2 * p.R ^ (4 * j + 8 + 4 * p.shift)) * (j : ℝ) ^ 4 := by ring
          _ ≤ (p.cDam ^ j * (p.cU ^ 2) ^ j * (p.R ^ (12 + 4 * p.shift)) ^ j) * (16 : ℝ) ^ j := by
              have h12 : p.cDam * p.cU ^ 2 ≤ p.cDam ^ j * (p.cU ^ 2) ^ j :=
                mul_le_mul hc_pow hcU_pow (sq_nonneg _) (pow_nonneg hc_nn _)
              have h123 : p.cDam * p.cU ^ 2 * p.R ^ (4 * j + 8 + 4 * p.shift) ≤
                  p.cDam ^ j * (p.cU ^ 2) ^ j * (p.R ^ (12 + 4 * p.shift)) ^ j :=
                mul_le_mul h12 hR_exp hR_nn (by positivity)
              exact mul_le_mul h123 h4 (by positivity) (by positivity)
      have hex_pos : (j : ℝ) / 16 ≤
          2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1) := by
        rw [Sec11.Params.decayExp_excess]
        exact Sec11.Params.excess_lower_bound j
      have hε_lt1 : ε ≤ 1 := by linarith
      have hε_ex :
          ε ^ (2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1)) ≤ (A ^ j)⁻¹ := by
        have hstep1 := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 hex_pos
        have hstep2 := Real.rpow_le_rpow hε_pos.le hε_le (by positivity : (0 : ℝ) ≤ (j : ℝ) / 16)
        have hstep3 : (A ^ (-16 : ℝ)) ^ ((j : ℝ) / 16) = (A ^ j)⁻¹ := by
          rw [← Real.rpow_mul hA_pos.le,
              show (-16 : ℝ) * ((j : ℝ) / 16) = -(j : ℝ) by ring,
              Real.rpow_neg hA_pos.le, Real.rpow_natCast]
        linarith
      have hprod_le : (p.cDam * (p.Q j * p.U' j) ^ 2) *
          ε ^ (2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1)) ≤ 1 := by
        have hAj_pos : 0 < A ^ j := pow_pos hA_pos j
        calc (p.cDam * (p.Q j * p.U' j) ^ 2) *
              ε ^ (2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1))
            ≤ A ^ j * (A ^ j)⁻¹ := by
              have hnn : 0 ≤ ε ^ (2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1)) :=
                Real.rpow_nonneg hε_pos.le _
              gcongr
          _ = 1 := mul_inv_cancel₀ hAj_pos.ne'
      have hbase_nn : 0 ≤ ε ^ Sec11.Params.decayExp (j + 1) := Real.rpow_nonneg hε_pos.le _
      calc p.cDam * (p.Q j * p.U' j * p.eps ε j) ^ 2
          ≤ (p.cDam * (p.Q j * p.U' j) ^ 2) * (ε ^ Sec11.Params.decayExp j) ^ 2 := h1
        _ = ((p.cDam * (p.Q j * p.U' j) ^ 2) *
              ε ^ (2 * Sec11.Params.decayExp j - Sec11.Params.decayExp (j + 1))) *
              ε ^ Sec11.Params.decayExp (j + 1) := by rw [h2]; ring
        _ ≤ 1 * ε ^ Sec11.Params.decayExp (j + 1) := by gcongr
        _ = ε ^ Sec11.Params.decayExp (j + 1) := one_mul _

/-- **Eq. (11.17) of Lemma 11.6 (`(ε_k)^(0.2) ≤ 1 / (R · Q_k · U'_k)`):**
Holds for all `k ≥ 1` whenever `0 < ε ≤ ε₀`. -/
theorem error_bound_11_17 (p : ConsistentParams) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ k : ℕ, 1 ≤ k → (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := p.eps_superexp_bound
  let C : ℝ := 4 * p.cU * p.R ^ (7 + 2 * p.shift)
  have hC_pos : 0 < C := by dsimp [C]; positivity [p.cU_pos, p.R_pos]
  let ε₀ : ℝ := min ε₁ (C ^ (-10 : ℝ))
  refine ⟨ε₀, lt_min hε₁_pos (Real.rpow_pos_of_pos hC_pos _),
      lt_of_le_of_lt (min_le_left _ _) hε₁_lt, ?_⟩
  intro ε hε_pos hε_le k hk
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le (lt_of_le_of_lt (min_le_left _ _) hε₁_lt))
  have hRQU_le : p.R * p.Q k * p.U' k ≤ C ^ k := by
    have hstep : p.R * p.Q k * p.U' k ≤ (k : ℝ) ^ 2 * p.cU * p.R ^ (2 * k + 5 + 2 * p.shift) := by
      have hq := p.Q_mul_U'_le hk
      calc p.R * p.Q k * p.U' k = p.R * (p.Q k * p.U' k) := by ring
        _ ≤ p.R * (p.cU * p.R ^ (2 * k + 4 + 2 * p.shift) * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hq p.R_pos.le
        _ = (k : ℝ) ^ 2 * p.cU * p.R ^ (2 * k + 5 + 2 * p.shift) := by ring
    have hRexp : p.R ^ (2 * k + 5 + 2 * p.shift) ≤ (p.R ^ (7 + 2 * p.shift)) ^ k := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith [p.R_ge_three]) (by nlinarith)
    have hk2 : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := nat_sq_le_4_pow k
    have hcU_pow : p.cU ≤ p.cU ^ k := le_self_pow₀ p.cU_ge_one (by omega)
    rw [show C ^ k = ((4 : ℝ) ^ k * p.cU ^ k) * (p.R ^ (7 + 2 * p.shift)) ^ k by dsimp [C]; ring]
    exact le_trans hstep
      (mul_le_mul (mul_le_mul hk2 hcU_pow p.cU_pos.le (by positivity)) hRexp
        (pow_nonneg p.R_pos.le _) (by positivity [p.cU_pos]))
  have hRQU_pos : 0 < p.R * p.Q k * p.U' k := mul_pos (mul_pos p.R_pos (p.Q_pos k)) (p.U'_pos k)
  calc (p.eps ε k) ^ (0.2 : ℝ)
      ≤ (ε ^ Sec11.Params.decayExp k) ^ (0.2 : ℝ) :=
        Real.rpow_le_rpow (p.eps_nonneg hε_pos.le k)
          (hε₁ ε hε_pos (le_trans hε_le (min_le_left _ _)) k hk) (by norm_num)
    _ = ε ^ (Sec11.Params.decayExp k * (0.2 : ℝ)) := (Real.rpow_mul hε_pos.le _ _).symm
    _ ≤ ε ^ ((k : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1
          (by linarith [Sec11.Params.half_le_decayExp hk])
    _ ≤ (C ^ (-10 : ℝ)) ^ ((k : ℝ) / 10) :=
        Real.rpow_le_rpow hε_pos.le (le_trans hε_le (min_le_right _ _)) (by positivity)
    _ = (C ^ k)⁻¹ := by
        rw [← Real.rpow_mul hC_pos.le,
            show (-10 : ℝ) * ((k : ℝ) / 10) = -(k : ℝ) by ring,
            Real.rpow_neg hC_pos.le, Real.rpow_natCast]
    _ ≤ 1 / (p.R * p.Q k * p.U' k) := by rw [one_div]; exact inv_anti₀ hRQU_pos hRQU_le

/-- Summability and arbitrary tail bound `∑' k, ε''_{k+1} < δ` for `ConsistentParams`. -/
theorem eps''_summable_and_tsum_lt (p : ConsistentParams) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
          (∑' k : ℕ, p.eps'' ε (k + 1)) < δ := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := p.eps_superexp_bound
  let M : ℝ := 16 * p.cU * p.R ^ (6 + 2 * p.shift)
  have hM_pos : 0 < M := by dsimp [M]; positivity [p.cU_pos, p.R_pos]
  let r₀ : ℝ := min (1 / 2) (δ / 3)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by linarith)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_lt_one : r₀ < 1 := by linarith
  let ε₀ : ℝ := min ε₁ ((r₀ / M) ^ 2)
  refine ⟨ε₀, lt_min hε₁_pos (by positivity), lt_of_le_of_lt (min_le_left _ _) hε₁_lt, ?_⟩
  intro ε hε_pos hε_le
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le (lt_of_le_of_lt (min_le_left _ _) hε₁_lt))
  have hMr_le : M * Real.sqrt ε ≤ r₀ := by
    have hsqrt : Real.sqrt ε ≤ r₀ / M := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r₀ / M)]
      exact Real.sqrt_le_sqrt (le_trans hε_le (min_le_right _ _))
    calc M * Real.sqrt ε ≤ M * (r₀ / M) := mul_le_mul_of_nonneg_left hsqrt hM_pos.le
      _ = r₀ := mul_div_cancel₀ r₀ hM_pos.ne'
  have hterm_le : ∀ k : ℕ, p.eps'' ε (k + 1) ≤ r₀ ^ (k + 1) := by
    intro k; set m : ℕ := k + 1; have hm : 1 ≤ m := by omega
    have h4QU : 4 * p.Q m * p.U' m ≤ M ^ m := by
      have hstep : 4 * p.Q m * p.U' m ≤
          4 * (m : ℝ) ^ 2 * p.cU * p.R ^ (2 * m + 4 + 2 * p.shift) := by
        have hq := p.Q_mul_U'_le hm
        calc 4 * p.Q m * p.U' m = 4 * (p.Q m * p.U' m) := by ring
          _ ≤ 4 * (p.cU * p.R ^ (2 * m + 4 + 2 * p.shift) * (m : ℝ) ^ 2) := by linarith
          _ = 4 * (m : ℝ) ^ 2 * p.cU * p.R ^ (2 * m + 4 + 2 * p.shift) := by ring
      have h4m : (4 : ℝ) ≤ (4 : ℝ) ^ m := le_self_pow₀ (by norm_num) (by omega)
      have hm2 : (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := nat_sq_le_4_pow m
      have hcU_m : p.cU ≤ p.cU ^ m := le_self_pow₀ p.cU_ge_one (by omega)
      have hRexp : p.R ^ (2 * m + 4 + 2 * p.shift) ≤ (p.R ^ (6 + 2 * p.shift)) ^ m := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith [p.R_ge_three]) (by nlinarith)
      have hMm : M ^ m =
          (((4 : ℝ) ^ m * (4 : ℝ) ^ m) * p.cU ^ m) * (p.R ^ (6 + 2 * p.shift)) ^ m := by
        dsimp [M]
        rw [mul_pow, mul_pow, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]
      rw [hMm]
      have h12 : 4 * (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m * (4 : ℝ) ^ m :=
        mul_le_mul h4m hm2 (sq_nonneg _) (by positivity)
      have h123 : 4 * (m : ℝ) ^ 2 * p.cU ≤ ((4 : ℝ) ^ m * (4 : ℝ) ^ m) * p.cU ^ m :=
        mul_le_mul h12 hcU_m p.cU_pos.le (by positivity)
      exact le_trans hstep
        (mul_le_mul h123 hRexp (pow_nonneg p.R_pos.le _) (by positivity [p.cU_pos]))
    have heps_le : p.eps ε m ≤ (Real.sqrt ε) ^ m := by
      calc p.eps ε m ≤ ε ^ Sec11.Params.decayExp m :=
            hε₁ ε hε_pos (le_trans hε_le (min_le_left _ _)) m hm
        _ ≤ ε ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 (Sec11.Params.half_le_decayExp hm)
        _ = (Real.sqrt ε) ^ m := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (1 / 2 : ℝ)) m,
                ← Real.rpow_mul hε_pos.le]
            congr 1; ring
    unfold eps''
    calc 4 * p.Q m * p.U' m * p.eps ε m
        ≤ M ^ m * (Real.sqrt ε) ^ m :=
          mul_le_mul h4QU heps_le (p.eps_nonneg hε_pos.le m) (by positivity)
      _ = (M * Real.sqrt ε) ^ m := (mul_pow M (Real.sqrt ε) m).symm
      _ ≤ r₀ ^ m := pow_le_pow_left₀ (by positivity) hMr_le m
  have hgeom_sum : Summable (fun k : ℕ => r₀ ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr₀_pos.le hr₀_lt_one).mul_left r₀
  have hsum : Summable (fun k : ℕ => p.eps'' ε (k + 1)) :=
    Summable.of_nonneg_of_le (fun k => p.eps''_nonneg hε_pos.le (k + 1)) hterm_le hgeom_sum
  refine ⟨hsum, ?_⟩
  have htsum_le := hsum.tsum_le_tsum hterm_le hgeom_sum
  have hgeom_val : (∑' k : ℕ, r₀ ^ (k + 1)) = r₀ * (1 - r₀)⁻¹ := by
    rw [show (fun k : ℕ => r₀ ^ (k + 1)) = (fun k : ℕ => r₀ * r₀ ^ k) by
          ext k; exact pow_succ' r₀ k,
        tsum_mul_left, tsum_geometric_of_lt_one hr₀_pos.le hr₀_lt_one]
  have hinv : (1 - r₀)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hr₀_d3 : r₀ ≤ δ / 3 := min_le_right _ _
  nlinarith

theorem eps''_tsum_lt_inv_R_sq (p : ConsistentParams) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
          (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 :=
  p.eps''_summable_and_tsum_lt (by positivity [p.R_pos])

theorem eps''_tsum_lt_one_sixth (p : ConsistentParams) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
          (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 :=
  p.eps''_summable_and_tsum_lt (by norm_num)

/-! ### 7. Dwell-Period Bounds, `λ < 2`, and `T_hi k ≤ lam * T_lo k` -/

theorem T_lo_succ (p : ConsistentParams) (tLo₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.T_lo tLo₁ (k + 1) = p.T_lo tLo₁ k * (p.U' k * (1 - p.R * p.Q k / p.U' k)) := by
  cases k with | zero => omega | succ _ => rfl

theorem T_hi_succ (p : ConsistentParams) (tHi₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ (k + 1) = p.T_hi tHi₁ k * (p.U' k * (1 + p.R * p.Q k / p.U' k)) := by
  cases k with | zero => omega | succ _ => rfl

/-- Exact bridge to `Sec20.TloStar` (NO external `hU'` needed: `p.U' k = Sec20.Uprime (p.programConfig k)`!). -/
theorem T_lo_succ_eq_TloStar (p : ConsistentParams) (tLo₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.T_lo tLo₁ (k + 1) = Sec20.TloStar (p.programConfig k) (p.T_lo tLo₁ k) := by
  rw [p.T_lo_succ tLo₁ hk]
  rfl

/-- Exact bridge to `Sec20.ThiStar` (NO external `hU'` needed!). -/
theorem T_hi_succ_eq_ThiStar (p : ConsistentParams) (tHi₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ (k + 1) = Sec20.ThiStar (p.programConfig k) (p.T_hi tHi₁ k) := by
  rw [p.T_hi_succ tHi₁ hk]
  rfl

theorem T_lo_pos (p : ConsistentParams) {tLo₁ : ℝ} (ht : 0 < tLo₁) (k : ℕ) :
    0 < p.T_lo tLo₁ k := by
  induction k with
  | zero => exact ht
  | succ n ih =>
    cases n with
    | zero => exact ht
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [p.T_lo_succ tLo₁ hm]
      have hw_lt : p.w (m + 1) < 1 := by
        unfold w
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        exact (div_lt_one (by nlinarith [p.R_ge_three])).mpr (by nlinarith [p.R_ge_three])
      have hr_lt : p.R * p.Q (m + 1) / p.U' (m + 1) < 1 :=
        lt_of_le_of_lt (p.RQ_div_U'_le_w hm) hw_lt
      exact mul_pos ih (mul_pos (p.U'_pos (m + 1)) (by linarith))

theorem T_hi_pos (p : ConsistentParams) {tHi₁ : ℝ} (ht : 0 < tHi₁) (k : ℕ) :
    0 < p.T_hi tHi₁ k := by
  induction k with
  | zero => exact ht
  | succ n ih =>
    cases n with
    | zero => exact ht
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [p.T_hi_succ tHi₁ hm]
      exact mul_pos ih (mul_pos (p.U'_pos (m + 1)) (by linarith [p.RQ_div_U'_pos (m + 1)]))

theorem T_lo_le_T_hi (p : ConsistentParams) {tLo₁ tHi₁ : ℝ} (htLo : 0 < tLo₁) (hle : tLo₁ ≤ tHi₁) :
    ∀ k : ℕ, p.T_lo tLo₁ k ≤ p.T_hi tHi₁ k := by
  intro k
  induction k with
  | zero => exact hle
  | succ n ih =>
    cases n with
    | zero => exact hle
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [p.T_lo_succ tLo₁ hm, p.T_hi_succ tHi₁ hm]
      have hU := p.U'_pos (m + 1)
      have hr := p.RQ_div_U'_pos (m + 1)
      have hT := (p.T_lo_pos htLo (m + 1)).le
      exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hT)
        (mul_le_mul_of_nonneg_right ih (by positivity))

private lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    suffices h : ∑ i ∈ Finset.Ico 1 (m + 2), (1 : ℝ) / (i : ℝ) ^ 2 ≤
        2 - 1 / ((m + 1 : ℕ) : ℝ) by
      linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
    induction m with
    | zero => rw [show Finset.Ico 1 2 = {1} by decide]; norm_num
    | succ r ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 2)]
      have hstep : 1 / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith

/-- **Uniform dwell-period ratio bound for `ConsistentParams`:**
For `R ≥ 20` and `0 < T_•^1`, `T^{•,1} ≤ 1.5 · T_•^1`, EVERY level `k ≥ 1` satisfies
`T^{•,k} / T_•^k ≤ 60 / 31 < 2`! (Because `R Q_k / U'_k ≤ w_k` is strictly smaller than eq. (11.9)'s `w_k`!) -/
theorem T_ratio_le_bound (p : ConsistentParams) (hR : 20 ≤ p.R) {tLo₁ tHi₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ k / p.T_lo tLo₁ k ≤ 60 / 31 := by
  have hprod : p.T_hi tHi₁ k / p.T_lo tLo₁ k ≤
      (3 / 2 : ℝ) * Real.exp ((9 / 4 : ℝ) * ∑ i ∈ Finset.Ico 1 k, p.w i) := by
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
        exact (div_le_iff₀ htLo).mpr htHi
      | succ m =>
        set j : ℕ := m + 1
        have hj : 1 ≤ j := by omega
        set r : ℝ := p.R * p.Q j / p.U' j
        have hr_pos : 0 < r := p.RQ_div_U'_pos j
        have hr_le_w : r ≤ p.w j := p.RQ_div_U'_le_w hj
        have hw_le : p.w j ≤ 1 / 20 := by
          unfold w; have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        have hstep_eq : p.T_hi tHi₁ (j + 1) / p.T_lo tLo₁ (j + 1) =
            (p.T_hi tHi₁ j / p.T_lo tLo₁ j) * ((1 + r) / (1 - r)) := by
          rw [p.T_hi_succ tHi₁ hj, p.T_lo_succ tLo₁ hj]
          have h1 : p.T_lo tLo₁ j ≠ 0 := (p.T_lo_pos htLo j).ne'
          have h2 : p.U' j ≠ 0 := (p.U'_pos j).ne'
          have h3 : 1 - r ≠ 0 := by linarith
          dsimp only [r]
          field_simp
        have hfac_mono : (1 + r) / (1 - r) ≤ (1 + p.w j) / (1 - p.w j) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have hfac_le : (1 + r) / (1 - r) ≤ Real.exp ((9 / 4 : ℝ) * p.w j) := by
          have hlin : (1 + p.w j) / (1 - p.w j) ≤ 1 + (9 / 4 : ℝ) * p.w j := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith [Real.add_one_le_exp ((9 / 4 : ℝ) * p.w j)]
        rw [hstep_eq, Finset.sum_Ico_succ_top hj, mul_add, Real.exp_add]
        calc (p.T_hi tHi₁ j / p.T_lo tLo₁ j) * ((1 + r) / (1 - r))
            ≤ ((3 / 2 : ℝ) * Real.exp ((9 / 4 : ℝ) * ∑ i ∈ Finset.Ico 1 j, p.w i)) *
                Real.exp ((9 / 4 : ℝ) * p.w j) :=
              mul_le_mul (ih hj) hfac_le (div_nonneg (by linarith) (by linarith)) (by positivity)
          _ = (3 / 2 : ℝ) * (Real.exp ((9 / 4 : ℝ) * ∑ i ∈ Finset.Ico 1 j, p.w i) *
                Real.exp ((9 / 4 : ℝ) * p.w j)) := by ring
  have hsum_w : ∑ i ∈ Finset.Ico 1 k, p.w i ≤ 1 / 10 := by
    have hrew : ∑ i ∈ Finset.Ico 1 k, p.w i =
        (1 / p.R) * ∑ i ∈ Finset.Ico 1 k, (1 : ℝ) / (i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by unfold w; ring
    rw [hrew]
    have hinv2 : ∑ i ∈ Finset.Ico 1 k, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 := by
      rw [show k = (k - 1) + 1 by omega]; exact sum_inv_sq_le_two (k - 1)
    calc (1 / p.R) * ∑ i ∈ Finset.Ico 1 k, (1 : ℝ) / (i : ℝ) ^ 2
        ≤ (1 / 20) * 2 :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hR) hinv2
            (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 1 / 10 := by norm_num
  have hexp_le : Real.exp ((9 / 4 : ℝ) * ∑ i ∈ Finset.Ico 1 k, p.w i) ≤ 40 / 31 := by
    have h1 := Real.exp_le_exp.mpr
      (by linarith : (9 / 4 : ℝ) * ∑ i ∈ Finset.Ico 1 k, p.w i ≤ 9 / 40)
    have hneg := Real.add_one_le_exp (-(9 / 40 : ℝ))
    rw [Real.exp_neg] at hneg
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 31 / 40)
      (by linarith : (31 / 40 : ℝ) ≤ (Real.exp (9 / 40 : ℝ))⁻¹)
    rw [inv_inv] at hinv; linarith
  linarith

theorem T_ratio_le_lambda (p : ConsistentParams) (hR : 20 ≤ p.R) {tLo₁ tHi₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ k / p.T_lo tLo₁ k ≤ p.lambda tLo₁ tHi₁ := by
  have hbdd : BddAbove (Set.range fun n : ℕ => p.T_hi tHi₁ (n + 1) / p.T_lo tLo₁ (n + 1)) :=
    ⟨60 / 31, by rintro _ ⟨n, rfl⟩; exact p.T_ratio_le_bound hR htLo htHi (by omega)⟩
  rw [show k = (k - 1) + 1 by omega]; exact le_ciSup hbdd (k - 1)

/-- **Eq. (11.2) of Section 11 (`λ < 2`) for `ConsistentParams`.** -/
theorem lambda_lt_two (p : ConsistentParams) (hR : 20 ≤ p.R) {tLo₁ tHi₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) : p.lambda tLo₁ tHi₁ < 2 := by
  have hle : p.lambda tLo₁ tHi₁ ≤ 60 / 31 :=
    ciSup_le fun n => p.T_ratio_le_bound hR htLo htHi (by omega)
  linarith

/-- **Non-circular dwell-ratio self-consistency (`hRatio_k` of Lemma 11.7):**
Whenever `60 / 31 ≤ p.lam` (e.g. `p.lam = 60 / 31`), the design parameter `(p.programConfig k).lam`
uniformly dominates `p.T_hi tHi₁ k / p.T_lo tLo₁ k` at EVERY level `k ≥ 1`! -/
theorem T_hi_le_lam_mul_T_lo (p : ConsistentParams) (hR : 20 ≤ p.R)
    (hlam : 60 / 31 ≤ p.lam) {tLo₁ tHi₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ k ≤ (p.programConfig k).lam * p.T_lo tLo₁ k := by
  have h := le_trans (p.T_ratio_le_bound hR htLo htHi hk) hlam
  exact (div_le_iff₀ (p.T_lo_pos htLo k)).mp h

/-- `D_k = 2 * T^{•, k}` is unbounded (`∀ T, ∃ k ≥ 1, T < D_k`). -/
theorem D_unbounded (p : ConsistentParams) {tHi₁ : ℝ} (ht : 0 < tHi₁) (T : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ T < p.D tHi₁ k := by
  have hgrow : ∀ n : ℕ, 2 ^ n * tHi₁ ≤ p.T_hi tHi₁ (n + 1) := by
    intro n
    induction n with
    | zero => simp [T_hi]
    | succ m ih =>
      rw [p.T_hi_succ tHi₁ (by omega : 1 ≤ m + 1)]
      have hU2 : (2 : ℝ) ≤ p.U' (m + 1) := by
        have h16 := p.work_period_11_16 (k := m + 1) (by omega)
        have h1 : p.R * p.Q (m + 1) / p.w (m + 1) =
            p.R ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * p.Q (m + 1) := by
          unfold w; rw [div_div_eq_mul_div, div_one]; ring
        have hQ3 : (3 : ℝ) ≤ p.Q (m + 1) := by unfold Q; exact_mod_cast p.Q_nat_ge_three (m + 1)
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          nlinarith
        have hR2 : (9 : ℝ) ≤ p.R ^ 2 := by nlinarith [p.R_ge_three]
        linarith [show (2 : ℝ) ≤ p.R ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * p.Q (m + 1) by nlinarith]
      have hfac : (2 : ℝ) ≤ p.U' (m + 1) * (1 + p.R * p.Q (m + 1) / p.U' (m + 1)) := by
        nlinarith [p.RQ_div_U'_pos (m + 1)]
      have hT_nn := (p.T_hi_pos ht (m + 1)).le
      calc 2 ^ (m + 1) * tHi₁ = 2 * (2 ^ m * tHi₁) := by ring
        _ ≤ 2 * p.T_hi tHi₁ (m + 1) := by linarith
        _ ≤ p.T_hi tHi₁ (m + 1) * (p.U' (m + 1) * (1 + p.R * p.Q (m + 1) / p.U' (m + 1))) := by
            nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (2 * tHi₁))
  refine ⟨n + 1, by omega, ?_⟩
  unfold D
  have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have hmul : T < (n : ℝ) * (2 * tHi₁) := (div_lt_iff₀ (by linarith)).mp hn
  have h1 := hgrow n
  nlinarith

/-! ### 8. Bundled Lemma 11.6 for `ConsistentParams` -/

/-- **Lemma 11.6 (Complete Parameter Verification for `ConsistentParams`):**
With `shift = 2`, `R ≥ 20`, `c₀ ≥ R² · log_2(U'_1)`, and `0 < T_•^1`, `T^{•,1} ≤ 1.5 · T_•^1`:
- `p.U' k = Sec20.Uprime (p.programConfig k)` identically at every level `k ≥ 1`,
- `λ < 2` (and `T_hi k ≤ lam * T_lo k` when `60 / 31 ≤ p.lam`),
- `∑' k, ε''_{k+1} < 1 / R² < 1 / 6`, AND
- ALL eight inequalities `(11.10)–(11.17)` hold for EVERY level `k ≥ 1`! -/
theorem lemma_11_6 (p : ConsistentParams)
    (hshift : p.shift = 2) (hR : 20 ≤ p.R)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀)
    {tLo₁ tHi₁ : ℝ} (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      p.lambda tLo₁ tHi₁ < 2 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
        (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 ∧
        (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 ∧
        ∀ k : ℕ, 1 ≤ k →
          p.U' k = Sec20.Uprime (p.programConfig k) ∧
          p.eps ε k ≤ ε ^ Sec11.Params.decayExp k ∧
          p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
          p.Q k * p.Cap k ≥ p.Cap (k + 1) * (1 + p.delta (k + 1)) ∧
          p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
          p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) ∧
          p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) ∧
          p.U' k ≥ p.R * p.Q k / p.w k ∧
          (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, h10⟩ := p.eps_superexp_bound
  obtain ⟨ε₂, hε₂_pos, _, h17⟩ := p.error_bound_11_17
  obtain ⟨ε₃, hε₃_pos, _, hsum⟩ := p.eps''_tsum_lt_inv_R_sq
  let ε₀ : ℝ := min ε₁ (min ε₂ ε₃)
  refine ⟨ε₀, lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos),
      lt_of_le_of_lt (min_le_left _ _) hε₁_lt, p.lambda_lt_two hR htLo htHi, ?_⟩
  intro ε hε_pos hε_le
  have hle1 := le_trans hε_le (min_le_left _ _)
  have hle2 := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hle3 := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hsummable, htsum_R⟩ := hsum ε hε_pos hle3
  have hinv_lt : 1 / p.R ^ 2 < 1 / 6 :=
    one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  refine ⟨hsummable, htsum_R, lt_trans htsum_R hinv_lt, fun k hk => ?_⟩
  exact ⟨rfl, h10 ε hε_pos hle1 k hk, p.capacity_11_11 hc₀ hk, p.capacity_redundancy_11_12 hk,
         p.bandwidth_capacity_11_13 hc₀ hk, p.bandwidth_11_14 hk,
         p.bandwidth_11_15_shifted hshift hR hk, p.work_period_11_16 hk,
         h17 ε hε_pos hle2 k hk⟩

/-! ### 9. Section 16 Sharp Progress, Section 20 Dwell Bounds & Section 10 Scale Separation -/

/-- **Section 16 Sharp Progress (`12 p₁ ≤ R`) and Closed Dwell Upper Bound (`σ₂ - σ₁ ≤ T^{•, k+1}`):**
Holds uniformly across ALL levels `k ≥ 1` whenever `960 ≤ p.R_nat`! -/
theorem sharp_dwell_ub_consistent (p : ConsistentParams) (hR960 : 960 ≤ p.R_nat)
    {tLo₁ tHi₁ σ₁ σ₂ prog : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (htLo : 0 < tLo₁) (htHi_pos : 0 < tHi₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁)
    (hLower : (σ₂ - σ₁) / ((p.programConfig k).p1 * p.T_hi tHi₁ k) - 10 * (p.Q k) ≤ prog)
    (hProgUB : prog ≤ (p.U_nat k : ℝ) + 2 * (p.Q k)) :
    12 * (p.programConfig k).p1 ≤ p.R ∧
    σ₂ - σ₁ ≤ p.T_hi tHi₁ (k + 1) ∧
    p.lambda tLo₁ tHi₁ < 2 := by
  have hp1_lt : (p.programConfig k).p1 < 80 := (p.programConfig k).p1_bounds.2
  have hR_real : (960 : ℝ) ≤ p.R := by unfold R; exact_mod_cast hR960
  have h12 : 12 * (p.programConfig k).p1 ≤ p.R := by linarith
  have hThi_k : 0 < p.T_hi tHi₁ k := p.T_hi_pos htHi_pos k
  have hsub := Sec16.Sharp.sharp_lemma_20_2_part4_dwell_ub (p.programConfig k) hThi_k
    hLower hProgUB hR960
  have hT_eq : p.T_hi tHi₁ (k + 1) =
      p.T_hi tHi₁ k * ((p.programConfig k).p1 * (p.U_nat k : ℝ) + p.R * p.Q k) := by
    rw [p.T_hi_succ_eq_ThiStar tHi₁ hk, Sec20.ThiStar_eq]
    rfl
  exact ⟨h12, by rwa [hT_eq], p.lambda_lt_two (by linarith) htLo htHi⟩

/-- **Lemma 20.2(b) Lower-Bound Large-`R` Condition:**
For `960 ≤ p.R_nat` and `p.Delta_nat ≤ 5`, `2 p₁ + (p₁ + 1) Δ + 2 p₁ + 1 ≤ R` holds uniformly at
every level `k` (since `4 · 80 + 81 · 5 + 1 = 726 ≤ 960`)! -/
theorem part3_R_large_consistent (p : ConsistentParams) (hR960 : 960 ≤ p.R_nat)
    (hDelta5 : p.Delta_nat ≤ 5) (k : ℕ) :
    2 * (p.programConfig k).p1 + ((p.programConfig k).p1 + 1) * ((p.programConfig k).Delta : ℝ) +
      2 * (p.programConfig k).p1 + 1 ≤ ((p.programConfig k).R : ℝ) := by
  have hp1_lt : (p.programConfig k).p1 < 80 := (p.programConfig k).p1_bounds.2
  have hp1_pos : 0 < (p.programConfig k).p1 := by linarith [(p.programConfig k).p1_bounds.1]
  have hD : ((p.programConfig k).Delta : ℝ) ≤ 5 := by exact_mod_cast hDelta5
  have hR : (960 : ℝ) ≤ ((p.programConfig k).R : ℝ) := by exact_mod_cast hR960
  nlinarith

/-- **Section 10 Scale Separation & Lemma 10.5 Damage-Squaring Preconditions (`2 · Sec10.cDam`):**
For `960 ≤ p.R_nat` and `2 * Sec10.cDam ≤ p.cDam`, EVERY level `k ≥ 1` satisfies:
1. Spatial scale separation `2 * Sec10.beta * B_k ≤ B_{k+1}`,
2. Temporal scale separation `2 * Sec10.beta * T^{•, k} ≤ T^{•, k+1}`,
3. Exact Lemma 10.5 damage-squaring inequality
   `Sec10.cDam * ((B_{k+1} / B_k) * (T^{•, k+1} / T^{•, k}) * ε_k)² ≤ ε_{k+1}`! -/
theorem sec10_scale_and_cDam_consistent (p : ConsistentParams) (hR960 : 960 ≤ p.R_nat)
    (hcDam : 2 * Sec10.cDam ≤ p.cDam) {tHi₁ ε : ℝ} (htHi : 0 < tHi₁) (hε : 0 ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * Sec10.beta * p.B k ≤ p.B (k + 1) ∧
    2 * Sec10.beta * p.T_hi tHi₁ k ≤ p.T_hi tHi₁ (k + 1) ∧
    Sec10.cDam * ((p.B (k + 1) / p.B k) * (p.T_hi tHi₁ (k + 1) / p.T_hi tHi₁ k) * p.eps ε k) ^ 2 ≤
      p.eps ε (k + 1) := by
  have hR_real : (960 : ℝ) ≤ p.R := by unfold R; exact_mod_cast hR960
  have hQ_ge : (960 : ℝ) ≤ p.Q k := by
    rw [p.Q_eq k]
    calc (960 : ℝ) ≤ p.R := hR_real
      _ = p.R ^ 1 := (pow_one _).symm
      _ ≤ p.R ^ (k + 1 + p.shift) := pow_le_pow_right₀ (by linarith) (by omega)
  have hB_pos := p.B_pos k
  have hThi_pos := p.T_hi_pos htHi k
  have hU'_ge : (960 : ℝ) ≤ p.U' k := by
    have h16 := p.work_period_11_16 hk
    have h1 : p.R * p.Q k / p.w k = p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k := by
      unfold w; rw [div_div_eq_mul_div, div_one]; ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hR2 : (960 : ℝ) ≤ p.R ^ 2 := by nlinarith
    have hcore : (960 : ℝ) ≤ p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k := by nlinarith
    linarith
  have hbeta : 2 * Sec10.beta = 30 := by unfold Sec10.beta Sec10.gamma; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hbeta, p.B_succ hk]
    nlinarith
  · rw [hbeta, p.T_hi_succ tHi₁ hk]
    have hfac : (30 : ℝ) ≤ p.U' k * (1 + p.R * p.Q k / p.U' k) := by
      nlinarith [p.RQ_div_U'_pos k]
    nlinarith
  · rw [p.B_succ hk, p.T_hi_succ tHi₁ hk, p.eps_succ ε hk]
    rw [mul_div_cancel_left₀ _ hB_pos.ne', mul_div_cancel_left₀ _ hThi_pos.ne']
    have hr_le : p.R * p.Q k / p.U' k ≤ 1 / 4 := by
      have hw : p.w k ≤ 1 / 4 := by
        unfold w
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
        nlinarith
      exact le_trans (p.RQ_div_U'_le_w hk) hw
    have hr_pos := p.RQ_div_U'_pos k
    have hsq_le : (1 + p.R * p.Q k / p.U' k) ^ 2 ≤ 2 := by nlinarith
    have hrew : (p.Q k * (p.U' k * (1 + p.R * p.Q k / p.U' k)) * p.eps ε k) ^ 2 =
        (1 + p.R * p.Q k / p.U' k) ^ 2 * (p.Q k * p.U' k * p.eps ε k) ^ 2 := by ring
    rw [hrew]
    have hcDam_nn : 0 ≤ Sec10.cDam := by linarith [Sec10.cDam_ge_one]
    have hsq_nn : 0 ≤ (p.Q k * p.U' k * p.eps ε k) ^ 2 := sq_nonneg _
    have hmul : Sec10.cDam * (1 + p.R * p.Q k / p.U' k) ^ 2 ≤ p.cDam := by nlinarith
    calc Sec10.cDam * ((1 + p.R * p.Q k / p.U' k) ^ 2 * (p.Q k * p.U' k * p.eps ε k) ^ 2)
        = (Sec10.cDam * (1 + p.R * p.Q k / p.U' k) ^ 2) * (p.Q k * p.U' k * p.eps ε k) ^ 2 := by
          ring
      _ ≤ p.cDam * (p.Q k * p.U' k * p.eps ε k) ^ 2 :=
          mul_le_mul_of_nonneg_right hmul hsq_nn

end ConsistentParams

/-! ### 10. Canonical Constructor `mkConsistentParams` & Section 9 Colony Rule Program Fit -/

/-- **Canonical Ready-to-Use `ConsistentParams` (`mkConsistentParams`):**
Fixes `shift = 2`, `lam = 60 / 31` (`1 ≤ lam < 2` and `T^{•, k} / T_•^k ≤ 60 / 31 = lam`),
`cDam = 2 * Sec10.cDam`, and `c₀ = R² · log_2(640 · (K + 1) · R^6) + 1`, automatically satisfying
ALL preconditions of `ConsistentParams.lemma_11_6`, `Sec16.Sharp`, `Sec20`, and `Sec10`! -/
noncomputable def mkConsistentParams (R_nat K_nat Delta_nat : ℕ)
    (hR : 960 ≤ R_nat) (hK : 8 ≤ K_nat) (hDelta : 1 ≤ Delta_nat) : ConsistentParams where
  R_nat     := R_nat
  K_nat     := K_nat
  Delta_nat := Delta_nat
  lam       := 60 / 31
  cDam      := 2 * Sec10.cDam
  c₀        := (R_nat : ℝ) ^ 2 *
      Real.logb 2 (640 * ((K_nat + 1 : ℕ) : ℝ) * (R_nat : ℝ) ^ (6 : ℕ)) + 1
  shift     := 2
  hR        := by omega
  hK        := by omega
  hDelta    := hDelta
  hlam_ge   := by norm_num
  hlam_lt   := by norm_num
  hcDam     := by linarith [Sec10.cDam_ge_one]
  hc₀       := by
    have hK1 : (1 : ℝ) ≤ ((K_nat + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_nat + 1)
    have hR1 : (1 : ℝ) ≤ (R_nat : ℝ) ^ (6 : ℕ) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ R_nat))
    have harg : (1 : ℝ) ≤ 640 * ((K_nat + 1 : ℕ) : ℝ) * (R_nat : ℝ) ^ (6 : ℕ) := by nlinarith
    have hlog : 0 ≤ Real.logb 2 (640 * ((K_nat + 1 : ℕ) : ℝ) * (R_nat : ℝ) ^ (6 : ℕ)) :=
      Real.logb_nonneg (by norm_num) harg
    nlinarith [sq_nonneg (R_nat : ℝ)]

/-- `mkConsistentParams` automatically satisfies `shift = 2`, `960 ≤ R`, `lam = 60 / 31`,
`2 * Sec10.cDam ≤ cDam`, and `R² · log_2(U'_1) ≤ c₀`. -/
theorem mkConsistentParams_ready (R_nat K_nat Delta_nat : ℕ)
    (hR : 960 ≤ R_nat) (hK : 8 ≤ K_nat) (hDelta : 1 ≤ Delta_nat) :
    let p := mkConsistentParams R_nat K_nat Delta_nat hR hK hDelta
    p.shift = 2 ∧
    960 ≤ p.R_nat ∧
    (960 : ℝ) ≤ p.R ∧
    p.lam = 60 / 31 ∧
    2 * Sec10.cDam ≤ p.cDam ∧
    p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ := by
  dsimp only
  set p := mkConsistentParams R_nat K_nat Delta_nat hR hK hDelta
  refine ⟨rfl, hR, by exact_mod_cast hR, rfl, le_rfl, ?_⟩
  have hU1_le : p.U' 1 ≤ 640 * ((K_nat + 1 : ℕ) : ℝ) * (R_nat : ℝ) ^ (6 : ℕ) := by
    have h := p.U'_le_cU (k := 1) (le_refl 1)
    simpa [ConsistentParams.cU, ConsistentParams.R, p, mkConsistentParams] using h
  have hlog : Real.logb 2 (p.U' 1) ≤
      Real.logb 2 (640 * ((K_nat + 1 : ℕ) : ℝ) * (R_nat : ℝ) ^ (6 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (p.U'_pos 1) hU1_le
  have hR2_nn : 0 ≤ (R_nat : ℝ) ^ 2 := sq_nonneg _
  change (R_nat : ℝ) ^ 2 * Real.logb 2 (p.U' 1) ≤
    (R_nat : ℝ) ^ 2 * Real.logb 2 (640 * ((K_nat + 1 : ℕ) : ℝ) * (R_nat : ℝ) ^ (6 : ℕ)) + 1
  nlinarith

/-- Per-level cell capacity for `ConsistentParams`, matching `Sec09.Cond9_20.cap_lb`:
`consistentLevelCellCap c₁ c₂ CapUniv p k = c₁ * Nat.clog 2 (p.U_nat k) + CapUniv + c₂`. -/
noncomputable def consistentLevelCellCap (c₁ c₂ CapUniv : ℕ) (p : ConsistentParams) (k : ℕ) : ℕ :=
  c₁ * Nat.clog 2 (p.U_nat k) + CapUniv + c₂

private lemma nat_le_pow_self {R : ℕ} (hR : 2 ≤ R) : ∀ k : ℕ, k ≤ R ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := nat_le_pow_self hR k
    rw [pow_succ]
    have hp : 1 ≤ R ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- `Nat.clog 2` bound for `p.U_nat k` with `shift = 2`:
`Nat.clog 2 (p.U_nat k) ≤ Nat.clog 2 (8 * (K + 1)) + (k + 5) * Nat.clog 2 R + 2 * k`. -/
theorem clog_two_U_nat_le (p : ConsistentParams) (hshift : p.shift = 2) {k : ℕ} (hk : 1 ≤ k) :
    Nat.clog 2 (p.U_nat k) ≤
      Nat.clog 2 (8 * (p.K_nat + 1)) + (k + 5) * Nat.clog 2 p.R_nat + 2 * k := by
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  have hUb := p.U_nat_le_main hk
  have hQ : p.Q_nat k = p.R_nat ^ (k + 3) := by unfold ConsistentParams.Q_nat; rw [hshift]
  have hk1 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hU_le : p.U_nat k ≤ (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 5) * k ^ 2 := by
    have hstep1 : (2 * p.K_nat + 2) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k ≤
        (2 * p.K_nat + 2) * p.R_nat ^ 2 * (4 * k ^ 2) * p.R_nat ^ (k + 3) := by
      rw [hQ]
      have h1 : (2 * p.K_nat + 2) * p.R_nat ^ 2 * (k + 1) ^ 2 ≤
          (2 * p.K_nat + 2) * p.R_nat ^ 2 * (4 * k ^ 2) :=
        Nat.mul_le_mul_left _ hk1
      exact Nat.mul_le_mul_right _ h1
    have hrew : (2 * p.K_nat + 2) * p.R_nat ^ 2 * (4 * k ^ 2) * p.R_nat ^ (k + 3) =
        (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 5) * k ^ 2 := by
      have hexp : k + 5 = 2 + (k + 3) := by omega
      rw [hexp, pow_add]; ring
    omega
  have h1 : 8 * (p.K_nat + 1) ≤ 2 ^ Nat.clog 2 (8 * (p.K_nat + 1)) :=
    Nat.le_pow_clog (by norm_num : 1 < 2) _
  have h2 : p.R_nat ≤ 2 ^ Nat.clog 2 p.R_nat := Nat.le_pow_clog (by norm_num : 1 < 2) _
  have h3 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hpow2 : p.R_nat ^ (k + 5) ≤ (2 ^ Nat.clog 2 p.R_nat) ^ (k + 5) := Nat.pow_le_pow_left h2 _
  have hpow3 : k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left h3 2
  calc p.U_nat k
      ≤ (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 5) * k ^ 2 := hU_le
    _ ≤ 2 ^ Nat.clog 2 (8 * (p.K_nat + 1)) * (2 ^ Nat.clog 2 p.R_nat) ^ (k + 5) * (2 ^ k) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 hpow2) hpow3
    _ = 2 ^ (Nat.clog 2 (8 * (p.K_nat + 1)) + (k + 5) * Nat.clog 2 p.R_nat + 2 * k) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
            mul_comm (Nat.clog 2 p.R_nat) (k + 5), mul_comm k 2]

/-- Coarse `Nat.clog 2 (p.U_nat k)` bound in powers of `R_nat`. -/
theorem clog_two_U_nat_le_pow (p : ConsistentParams) (hshift : p.shift = 2) {k : ℕ} (hk : 1 ≤ k) :
    Nat.clog 2 (p.U_nat k) ≤ (Nat.clog 2 (8 * (p.K_nat + 1)) + 8) * p.R_nat ^ (k + 1) := by
  have h1 := clog_two_U_nat_le p hshift hk
  have hR2 : 2 ≤ p.R_nat := by have := p.hR; omega
  have hclogR : Nat.clog 2 p.R_nat ≤ p.R_nat :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hkpow : k ≤ p.R_nat ^ k := nat_le_pow_self hR2 k
  have hpow1 : 1 ≤ p.R_nat ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hstep1 : (k + 5) * Nat.clog 2 p.R_nat + 2 * k ≤ 8 * k * p.R_nat := by
    have hmul : (k + 5) * Nat.clog 2 p.R_nat ≤ (k + 5) * p.R_nat := Nat.mul_le_mul_left _ hclogR
    nlinarith
  have hstep2 : 8 * k * p.R_nat ≤ 8 * p.R_nat ^ (k + 1) := by
    rw [pow_succ]; nlinarith
  have hstep0 : Nat.clog 2 (8 * (p.K_nat + 1)) ≤
      Nat.clog 2 (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 1) :=
    Nat.le_mul_of_pos_right _ hpow1
  have hadd : Nat.clog 2 (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 1) + 8 * p.R_nat ^ (k + 1) =
      (Nat.clog 2 (8 * (p.K_nat + 1)) + 8) * p.R_nat ^ (k + 1) := by ring
  omega

/-- Coarse `Nat.clog 2 (p.U_nat (k + 1))` bound in `R_nat ^ (k + 1)`. -/
theorem clog_two_U_nat_succ_le_pow (p : ConsistentParams) (hshift : p.shift = 2)
    {k : ℕ} (hk : 1 ≤ k) :
    Nat.clog 2 (p.U_nat (k + 1)) ≤ (Nat.clog 2 (8 * (p.K_nat + 1)) + 16) * p.R_nat ^ (k + 1) := by
  have h1 := clog_two_U_nat_le p hshift (k := k + 1) (by omega)
  have hR2 : 2 ≤ p.R_nat := by have := p.hR; omega
  have hclogR : Nat.clog 2 p.R_nat ≤ p.R_nat :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hkpow : k ≤ p.R_nat ^ k := nat_le_pow_self hR2 k
  have hpow1 : 1 ≤ p.R_nat ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hstep1 : (k + 1 + 5) * Nat.clog 2 p.R_nat + 2 * (k + 1) ≤ 16 * k * p.R_nat := by
    have hmul : (k + 1 + 5) * Nat.clog 2 p.R_nat ≤ (k + 1 + 5) * p.R_nat :=
      Nat.mul_le_mul_left _ hclogR
    nlinarith
  have hstep2 : 16 * k * p.R_nat ≤ 16 * p.R_nat ^ (k + 1) := by
    rw [pow_succ]; nlinarith
  have hstep0 : Nat.clog 2 (8 * (p.K_nat + 1)) ≤
      Nat.clog 2 (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 1) :=
    Nat.le_mul_of_pos_right _ hpow1
  have hadd : Nat.clog 2 (8 * (p.K_nat + 1)) * p.R_nat ^ (k + 1) + 16 * p.R_nat ^ (k + 1) =
      (Nat.clog 2 (8 * (p.K_nat + 1)) + 16) * p.R_nat ^ (k + 1) := by ring
  omega

/-- Concrete `colonyStateBits` fits inside `consistentLevelCellCap` at every level `k ≥ 1`. -/
theorem colonyStateBits_le_consistentLevelCellCap
    {c₁ c₂ CapUniv wUtil wPkt : ℕ} (hc₁ : 2 ≤ c₁) (hc₂ : 51 + 2 * wUtil + 4 * wPkt ≤ c₂)
    (p : ConsistentParams) (k : ℕ) :
    colonyStateBits (p.Q_nat k) (p.U_nat k) wUtil wPkt ≤
      consistentLevelCellCap c₁ c₂ CapUniv p k := by
  have hQU : p.Q_nat k ≤ p.U_nat k := by
    have h1 := p.U_nat_gt_main k
    have hcoeff : 1 ≤ (2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 := by
      have := p.hK; have := p.hR; nlinarith
    have hmul : p.Q_nat k ≤ (2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k :=
      Nat.le_mul_of_pos_left _ hcoeff
    omega
  have h1 := colonyStateBits_le hQU wUtil wPkt
  unfold consistentLevelCellCap
  have hmul : 2 * Nat.clog 2 (p.U_nat k) ≤ c₁ * Nat.clog 2 (p.U_nat k) :=
    Nat.mul_le_mul_right _ hc₁
  omega

/-- **Master Quantitative Theorem for Repaired `ConsistentParams`:**
For ANY fixed Section 9 interpreter constants `(c₁, c₂, CapUniv, interprCoe, wUtil, wPkt)` with
`2 ≤ c₁` and `51 + 2 * wUtil + 4 * wPkt ≤ c₂`, and ANY `K_nat ≥ 8`, `1 ≤ Delta_nat ≤ 5`, there
exists an explicit threshold `R_min ≥ 960` such that for EVERY `R_nat ≥ R_min`, letting
`p := mkConsistentParams R_nat K_nat Delta_nat hR960 hK hDelta`, and EVERY initial dwell pair
`0 < tLo₁`, `tHi₁ ≤ (3 / 2) * tLo₁`:
1. **Exact consistency (`Erratum A4` closed):** `p.U' k = Sec20.Uprime (p.programConfig k)` at
   EVERY level `k ≥ 1`;
2. **Complete Lemma 11.6 (`(11.10)–(11.17)`):** `λ < 2`, `T_hi k ≤ lam * T_lo k`,
   `∑' k, ε''_{k+1} < 1 / R² < 1 / 6`, and all 8 parameter bounds at EVERY level `k ≥ 1`;
3. **Section 16 Sharp Progress & Section 20 Dwell Conditions:** `12 p₁ ≤ R` and
   `2 p₁ + (p₁ + 1) Δ + 2 p₁ + 1 ≤ R`;
4. **Section 10 Scale Separation & Lemma 10.5 (`2 · Sec10.cDam`):**
   `2 β B_k ≤ B_{k+1}`, `2 β T^{•, k} ≤ T^{•, k+1}`, and
   `Sec10.cDam * ((B_{k+1} / B_k) * (T^{•, k+1} / T^{•, k}) * ε_k)² ≤ ε_{k+1}`;
5. **Section 9 Colony Rule Program Fit (`Cond9_20`, state capacity & Theorem 9.2 budget):**
   - `Sec09.Cond9_20 c₁ c₂ CapUniv interprCoe colonyProgLen (Cap_cell k) (Cap_cell (k + 1)) (Q_k) (U_k)`,
   - `colonyStateBits Q_k U_k wUtil wPkt ≤ Cap_cell k` and `(Cap_cell k : ℝ) ≤ p.Cap k`,
   - Space budget: `interprCoe * (colonyProgLen + 1) ≤ p.Q k / 2`,
   - Time budget: `3 * p.Q k + interprCoe * (colonyProgLen + 1)² * (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ (p.U_nat k : ℝ)`
     AND `≤ p.U' k`! -/
theorem consistent_colony_satisfies_all_budgets
    (c₁ c₂ CapUniv interprCoe wUtil wPkt K_nat Delta_nat : ℕ)
    (hc₁ : 2 ≤ c₁) (hc₂ : 51 + 2 * wUtil + 4 * wPkt ≤ c₂)
    (hK : 8 ≤ K_nat) (hDelta : 1 ≤ Delta_nat) (hDelta5 : Delta_nat ≤ 5) :
    ∃ (R_min : ℕ) (hMin : 960 ≤ R_min),
      ∀ (R_nat : ℕ) (hR : R_min ≤ R_nat),
        let hR960 : 960 ≤ R_nat := le_trans hMin hR
        let p := mkConsistentParams R_nat K_nat Delta_nat hR960 hK hDelta
        ∀ {tLo₁ tHi₁ : ℝ}, 0 < tLo₁ → 0 < tHi₁ → tHi₁ ≤ (3 / 2) * tLo₁ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
            p.lambda tLo₁ tHi₁ < 2 ∧
            ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
              Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
              (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 ∧
              (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 ∧
              ∀ k : ℕ, 1 ≤ k →
                -- (1) Exact Sec12/Sec20 consistency & all of Lemma 11.6:
                (p.U' k = Sec20.Uprime (p.programConfig k) ∧
                 p.eps ε k ≤ ε ^ Sec11.Params.decayExp k ∧
                 p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
                 p.Q k * p.Cap k ≥ p.Cap (k + 1) * (1 + p.delta (k + 1)) ∧
                 p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
                 p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) ∧
                 p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) ∧
                 p.U' k ≥ p.R * p.Q k / p.w k ∧
                 (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k)) ∧
                -- (2) Non-circular dwell ratio & Sec16/Sec20 thresholds:
                (p.T_hi tHi₁ k ≤ (p.programConfig k).lam * p.T_lo tLo₁ k ∧
                 12 * (p.programConfig k).p1 ≤ p.R ∧
                 2 * (p.programConfig k).p1 +
                   ((p.programConfig k).p1 + 1) * ((p.programConfig k).Delta : ℝ) +
                   2 * (p.programConfig k).p1 + 1 ≤ ((p.programConfig k).R : ℝ)) ∧
                -- (3) Sec10 scale separation & 2 * Sec10.cDam squaring:
                (2 * Sec10.beta * p.B k ≤ p.B (k + 1) ∧
                 2 * Sec10.beta * p.T_hi tHi₁ k ≤ p.T_hi tHi₁ (k + 1) ∧
                 Sec10.cDam *
                   ((p.B (k + 1) / p.B k) * (p.T_hi tHi₁ (k + 1) / p.T_hi tHi₁ k) * p.eps ε k) ^ 2 ≤
                   p.eps ε (k + 1)) ∧
                -- (4) Sec09 Cond9_20, state-bit fit, and Theorem 9.2 space & time budgets:
                (Cond9_20 c₁ c₂ CapUniv interprCoe colonyProgLen
                   (consistentLevelCellCap c₁ c₂ CapUniv p k)
                   (consistentLevelCellCap c₁ c₂ CapUniv p (k + 1))
                   (p.Q_nat k) (p.U_nat k) ∧
                 colonyStateBits (p.Q_nat k) (p.U_nat k) wUtil wPkt ≤
                   consistentLevelCellCap c₁ c₂ CapUniv p k ∧
                 ((consistentLevelCellCap c₁ c₂ CapUniv p k : ℕ) : ℝ) ≤ p.Cap k ∧
                 (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ≤ p.Q k / 2 ∧
                 3 * p.Q k + (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
                   (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ (p.U_nat k : ℝ) ∧
                 3 * p.Q k + (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
                   (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ p.U' k) := by
  let M_K : ℕ := Nat.clog 2 (8 * (K_nat + 1))
  let A : ℕ := (M_K + 16) * c₁ + CapUniv + c₂ + colonyProgLen + (M_K + 9)
  let R_min : ℕ := max 960 (max (max (interprCoe * A) (2 * interprCoe * (colonyProgLen + 1) ^ 2 * A))
    (max (2 * c₁ + CapUniv + c₂) (2 * interprCoe * (colonyProgLen + 1) ^ 2)))
  have hMin : 960 ≤ R_min := le_max_left _ _
  refine ⟨R_min, hMin, ?_⟩
  intro R_nat hR
  dsimp only
  set hR960 : 960 ≤ R_nat := le_trans hMin hR
  set p := mkConsistentParams R_nat K_nat Delta_nat hR960 hK hDelta
  intro tLo₁ tHi₁ htLo htHi_pos htHi
  have hready := mkConsistentParams_ready R_nat K_nat Delta_nat hR960 hK hDelta
  have hR20 : 20 ≤ p.R := by linarith [hready.2.2.1]
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hlam, h116⟩ :=
    p.lemma_11_6 hready.1 hR20 hready.2.2.2.2.2 htLo htHi
  refine ⟨ε₀, hε₀_pos, hε₀_lt, hlam, ?_⟩
  intro ε hε_pos hε_le
  obtain ⟨hsum, htsum1, htsum2, hlevels⟩ := h116 ε hε_pos hε_le
  refine ⟨hsum, htsum1, htsum2, fun k hk => ?_⟩
  have hL := hlevels k hk
  have hR_col : interprCoe * A ≤ R_nat :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hR
  have hR_per : 2 * interprCoe * (colonyProgLen + 1) ^ 2 * A ≤ R_nat :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hR
  have hR_cap : 2 * c₁ + CapUniv + c₂ ≤ R_nat :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hR
  have hR_t92 : 2 * interprCoe * (colonyProgLen + 1) ^ 2 ≤ R_nat :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hR
  -- (2) Dwell ratio & Sec16/Sec20 thresholds
  have hRatio : p.T_hi tHi₁ k ≤ (p.programConfig k).lam * p.T_lo tLo₁ k :=
    p.T_hi_le_lam_mul_T_lo hR20 (by rw [hready.2.2.2.1]) htLo htHi hk
  have h12p1 : 12 * (p.programConfig k).p1 ≤ p.R := by
    have := (p.programConfig k).p1_bounds.2; linarith [hready.2.2.1]
  have hpart3 := p.part3_R_large_consistent hR960 hDelta5 k
  -- (3) Sec10 scale separation & cDam squaring
  have hsec10 := p.sec10_scale_and_cDam_consistent hR960 hready.2.2.2.2.1 htHi_pos hε_pos.le hk
  -- (4) Sec09 Cond9_20, state bits, capacity, and Theorem 9.2 space & time budgets
  have hpow_pos : 1 ≤ R_nat ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hclog_k : Nat.clog 2 (p.U_nat k) ≤ (M_K + 8) * R_nat ^ (k + 1) :=
    clog_two_U_nat_le_pow p hready.1 hk
  have hclog_k1 : Nat.clog 2 (p.U_nat (k + 1)) ≤ (M_K + 16) * R_nat ^ (k + 1) :=
    clog_two_U_nat_succ_le_pow p hready.1 hk
  have hCap2_le : consistentLevelCellCap c₁ c₂ CapUniv p (k + 1) ≤
      ((M_K + 16) * c₁ + CapUniv + c₂) * R_nat ^ (k + 1) := by
    unfold consistentLevelCellCap
    have hmul : c₁ * Nat.clog 2 (p.U_nat (k + 1)) ≤ c₁ * ((M_K + 16) * R_nat ^ (k + 1)) :=
      Nat.mul_le_mul_left c₁ hclog_k1
    nlinarith
  have hSum_le :
      consistentLevelCellCap c₁ c₂ CapUniv p (k + 1) + colonyProgLen +
        Nat.clog 2 (p.U_nat k) + 1 ≤ A * R_nat ^ (k + 1) := by
    dsimp only [A]
    nlinarith
  have hQ_eq : p.Q_nat k = R_nat ^ 2 * R_nat ^ (k + 1) := by
    change R_nat ^ (k + 1 + 2) = R_nat ^ 2 * R_nat ^ (k + 1)
    rw [show k + 1 + 2 = (k + 1) + 2 by omega, pow_add]; ring
  have hU_ge_R2Q : R_nat ^ 2 * p.Q_nat k ≤ p.U_nat k := by
    have hgt := p.U_nat_gt_main k
    have h1 : 1 ≤ (2 * K_nat + 1) * (k + 1) ^ 2 := by nlinarith
    have h2 : R_nat ^ 2 * p.Q_nat k ≤
        (2 * K_nat + 1) * R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k := by
      have : R_nat ^ 2 * p.Q_nat k = 1 * (R_nat ^ 2 * p.Q_nat k) := by ring
      have : (2 * K_nat + 1) * R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k =
          ((2 * K_nat + 1) * (k + 1) ^ 2) * (R_nat ^ 2 * p.Q_nat k) := by ring
      nlinarith
    change _ ≤ p.U_nat k
    have hgt' : (2 * K_nat + 1) * R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k < p.U_nat k := hgt
    omega
  have hCond920 : Cond9_20 c₁ c₂ CapUniv interprCoe colonyProgLen
      (consistentLevelCellCap c₁ c₂ CapUniv p k)
      (consistentLevelCellCap c₁ c₂ CapUniv p (k + 1))
      (p.Q_nat k) (p.U_nat k) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · -- `col_lb`
      calc interprCoe * (consistentLevelCellCap c₁ c₂ CapUniv p (k + 1) + colonyProgLen +
              Nat.clog 2 (p.U_nat k) + 1)
          ≤ interprCoe * (A * R_nat ^ (k + 1)) := Nat.mul_le_mul_left interprCoe hSum_le
        _ = (interprCoe * A) * R_nat ^ (k + 1) := by ring
        _ ≤ R_nat * R_nat ^ (k + 1) := Nat.mul_le_mul_right _ hR_col
        _ ≤ R_nat ^ 2 * R_nat ^ (k + 1) := by nlinarith
        _ = p.Q_nat k := hQ_eq.symm
    · -- `per_lb`
      have h3Q : 6 * p.Q_nat k ≤ p.U_nat k := by
        have hR2 : 6 ≤ R_nat ^ 2 := by nlinarith
        have h1 : 6 * p.Q_nat k ≤ R_nat ^ 2 * p.Q_nat k := Nat.mul_le_mul_right _ hR2
        omega
      have hCap2_A : consistentLevelCellCap c₁ c₂ CapUniv p (k + 1) ≤ A * R_nat ^ (k + 1) := by
        dsimp only [A]; nlinarith
      have hterm2 : 2 * (interprCoe * (colonyProgLen + 1) ^ 2 *
          consistentLevelCellCap c₁ c₂ CapUniv p (k + 1)) ≤ p.U_nat k := by
        have hU_pow : R_nat ^ 4 * R_nat ^ (k + 1) ≤ p.U_nat k := by
          have : R_nat ^ 4 * R_nat ^ (k + 1) = R_nat ^ 2 * p.Q_nat k := by rw [hQ_eq]; ring
          omega
        calc 2 * (interprCoe * (colonyProgLen + 1) ^ 2 *
                consistentLevelCellCap c₁ c₂ CapUniv p (k + 1))
            ≤ 2 * (interprCoe * (colonyProgLen + 1) ^ 2 * (A * R_nat ^ (k + 1))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hCap2_A)
          _ = (2 * interprCoe * (colonyProgLen + 1) ^ 2 * A) * R_nat ^ (k + 1) := by ring
          _ ≤ R_nat * R_nat ^ (k + 1) := Nat.mul_le_mul_right _ hR_per
          _ ≤ R_nat ^ 4 * R_nat ^ (k + 1) := by nlinarith [pow_pos (by omega : 0 < R_nat) 3]
          _ ≤ p.U_nat k := hU_pow
      omega
  have hBits := colonyStateBits_le_consistentLevelCellCap hc₁ hc₂ p k
  have hCapCell_le : ((consistentLevelCellCap c₁ c₂ CapUniv p k : ℕ) : ℝ) ≤ p.Cap k := by
    have hU_le_U' : (p.U_nat k : ℝ) ≤ p.U' k := by
      rw [p.U'_eq_p1_mul_U]
      have hp1 : 20 ≤ p.p1 := p.p1_bounds.1
      have hU_nn : (0 : ℝ) ≤ (p.U_nat k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hU_ge2 : (2 : ℝ) ≤ p.U' k := by
      have h16 := p.work_period_11_16 hk
      have h1 : p.R * p.Q k / p.w k = p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k := by
        unfold ConsistentParams.w; rw [div_div_eq_mul_div, div_one]; ring
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hQ3 : (3 : ℝ) ≤ p.Q k := by unfold ConsistentParams.Q; exact_mod_cast p.Q_nat_ge_three k
      have hR2 : (9 : ℝ) ≤ p.R ^ 2 := by nlinarith [p.R_ge_three]
      linarith [show (2 : ℝ) ≤ p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k by nlinarith]
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (p.U' k) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hU_ge2
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hclog_le : ((Nat.clog 2 (p.U_nat k) : ℕ) : ℝ) ≤ Real.logb 2 (p.U' k) + 1 := by
      have h1 := nat_clog_two_le_logb_add_one (p.U_nat_pos k)
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast p.U_nat_pos k) hU_le_U'
      linarith
    have hR_cap_real : ((2 * c₁ + CapUniv + c₂ : ℕ) : ℝ) ≤ p.R := by
      change ((2 * c₁ + CapUniv + c₂ : ℕ) : ℝ) ≤ (R_nat : ℝ)
      exact_mod_cast hR_cap
    have hcap_bound : ((consistentLevelCellCap c₁ c₂ CapUniv p k : ℕ) : ℝ) ≤
        p.R * Real.logb 2 (p.U' k) := by
      unfold consistentLevelCellCap
      push_cast at hR_cap_real ⊢
      have hc1_nn : (0 : ℝ) ≤ (c₁ : ℝ) := Nat.cast_nonneg c₁
      have hCU_nn : (0 : ℝ) ≤ (CapUniv : ℝ) := Nat.cast_nonneg CapUniv
      have hc2_nn : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg c₂
      nlinarith
    linarith [hL.2.2.1]
  have hSpace : (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ≤ p.Q k / 2 := by
    have hQ_ge_R : p.R ≤ p.Q k := by
      rw [p.Q_eq k]
      calc p.R = p.R ^ 1 := (pow_one _).symm
        _ ≤ p.R ^ (k + 1 + p.shift) := pow_le_pow_right₀ (by linarith [p.R_ge_three]) (by omega)
    have hle_nat : 2 * (interprCoe * (colonyProgLen + 1)) ≤ R_nat := by
      have hsq : colonyProgLen + 1 ≤ (colonyProgLen + 1) ^ 2 := by nlinarith
      calc 2 * (interprCoe * (colonyProgLen + 1))
          = 2 * interprCoe * (colonyProgLen + 1) := by ring
        _ ≤ 2 * interprCoe * (colonyProgLen + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
        _ ≤ R_nat := hR_t92
    have hcast : ((2 * (interprCoe * (colonyProgLen + 1)) : ℕ) : ℝ) ≤ p.R := by
      change _ ≤ (R_nat : ℝ); exact_mod_cast hle_nat
    push_cast at hcast ⊢
    linarith
  have hTime_U : 3 * p.Q k + (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
      (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ (p.U_nat k : ℝ) := by
    have hw_pos : 0 < p.w k := p.w_pos hk
    have hCap_pos : 0 < p.Cap k := p.Cap_pos hk
    have hCap_ratio : p.Cap (k + 1) / (p.w k * p.Cap k) ≤ p.Q k / p.w k := by
      have h112 : p.Cap (k + 1) ≤ p.Q k * p.Cap k := by
        have hd : 0 < p.delta (k + 1) := p.delta_pos (by omega)
        have hCap1_nn : 0 ≤ p.Cap (k + 1) := (p.Cap_pos (by omega)).le
        nlinarith [hL.2.2.2.1]
      rw [div_le_div_iff₀ (mul_pos hw_pos hCap_pos) hw_pos]
      nlinarith
    have hRQw_le_U : p.R * (p.Q k / p.w k) ≤ (p.U_nat k : ℝ) := by
      have hLHS : p.R * (p.Q k / p.w k) = p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k := by
        unfold ConsistentParams.w; rw [div_div_eq_mul_div, div_one]; ring
      rw [hLHS]
      have hgt := p.U_nat_gt_main k
      have hcast : (((2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k : ℕ) : ℝ) <
          (p.U_nat k : ℝ) := by exact_mod_cast hgt
      have hrew : (((2 * p.K_nat + 1) * p.R_nat ^ 2 * (k + 1) ^ 2 * p.Q_nat k : ℕ) : ℝ) =
          ((2 * p.K_nat + 1 : ℕ) : ℝ) * p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
        unfold ConsistentParams.R ConsistentParams.Q; push_cast; ring
      rw [hrew] at hcast
      have hK3 : (1 : ℝ) ≤ ((2 * p.K_nat + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * p.K_nat + 1)
      have hk_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hR2Q : 0 ≤ p.R ^ 2 * p.Q k := by positivity [p.R_pos, p.Q_pos k]
      have h1 : p.R ^ 2 * (k : ℝ) ^ 2 * p.Q k ≤ p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by
        nlinarith
      have h2 : 0 ≤ p.R ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * p.Q k := by positivity [p.R_pos, p.Q_pos k]
      nlinarith
    have h3Q : 3 * p.Q k ≤ (p.U_nat k : ℝ) / 2 := by
      have h6Q_nat : 6 * p.Q_nat k ≤ p.U_nat k := by
        have hR2 : 6 ≤ R_nat ^ 2 := by nlinarith
        have h1 : 6 * p.Q_nat k ≤ R_nat ^ 2 * p.Q_nat k := Nat.mul_le_mul_right _ hR2
        omega
      have h6Q : 6 * p.Q k ≤ (p.U_nat k : ℝ) := by
        unfold ConsistentParams.Q; exact_mod_cast h6Q_nat
      linarith
    have hT92_real : 2 * ((interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2) ≤ p.R := by
      have hcast : ((2 * interprCoe * (colonyProgLen + 1) ^ 2 : ℕ) : ℝ) ≤ (R_nat : ℝ) := by
        exact_mod_cast hR_t92
      push_cast at hcast ⊢
      change _ ≤ (R_nat : ℝ)
      linarith
    have hterm2 : (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
        (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ (p.U_nat k : ℝ) / 2 := by
      have hQw_pos : 0 < p.Q k / p.w k := div_pos (p.Q_pos k) hw_pos
      have hcoeff_nn : 0 ≤ (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 := by positivity
      calc (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
            (p.Cap (k + 1) / (p.w k * p.Cap k))
          ≤ (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 * (p.Q k / p.w k) :=
            mul_le_mul_of_nonneg_left hCap_ratio hcoeff_nn
        _ ≤ (p.R / 2) * (p.Q k / p.w k) :=
            mul_le_mul_of_nonneg_right (by linarith) hQw_pos.le
        _ = (p.R * (p.Q k / p.w k)) / 2 := by ring
        _ ≤ (p.U_nat k : ℝ) / 2 := by linarith
    linarith
  have hTime_U' : 3 * p.Q k + (interprCoe : ℝ) * ((colonyProgLen + 1 : ℕ) : ℝ) ^ 2 *
      (p.Cap (k + 1) / (p.w k * p.Cap k)) ≤ p.U' k := by
    have hU_le_U' : (p.U_nat k : ℝ) ≤ p.U' k := by
      rw [p.U'_eq_p1_mul_U]
      have hp1 : 20 ≤ p.p1 := p.p1_bounds.1
      have hU_nn : (0 : ℝ) ≤ (p.U_nat k : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  exact ⟨hL, ⟨hRatio, h12p1, hpart3⟩, hsec10,
    ⟨hCond920, hBits, hCapCell_le, hSpace, hTime_U, hTime_U'⟩⟩

end Gacs.Sec11.Consistent
