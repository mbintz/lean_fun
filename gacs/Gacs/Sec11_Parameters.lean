import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Section 11: Amplifier Parameters and Lemma 11.6

Faithful Lean 4 formalization of the parameter definitions (11.1)–(11.10),
the super-exponential error decay bound (11.10), and all parameter inequalities
(11.11)–(11.17) of **Lemma 11.6** in Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024).

## Errata verified in this file (see `ERRATA.md`)
1. `erratum_11_15_k1` and `erratum_11_15_k2`: For Gács's raw `Q_k = R^(k+1)`,
   eq. (11.15) fails at `k = 1` and `k = 2` for every `R > 0`.
2. `bandwidth_bound_11_15_ge3`: For `k ≥ 3` and `R ≥ 400`, Gács's raw `Q_k = R^(k+1)`
   satisfies (11.15); and with shifted `Q_k = R^(k+3)`, (11.15) holds for all `k ≥ 1`
   and `R ≥ 20`.
3. `redundancy_bound_11_12`: Holds for all `k ≥ 1` and `R ≥ 3` (using the corrected ratio
   `δ_{k+1}/δ_k = k² / ((k+1)² R)` rather than the inverted ratio printed on p. 111).
4. `eps_superexp_bound`: Eq. (11.10), `ε_k ≤ ε^(2^(k-2) + 2^((k-3)/2))`, holds by induction
   for ALL `k ≥ 1` (including `k = 1 → 2`) for sufficiently small `ε > 0`.
-/

namespace Gacs.Sec11

/-- Gács's amplifier parameter family (eqs. (11.9) with optional shift `shift : ℕ` on `Q_k`
and base capacity scale `c₀ > 0`; Gács's literal formulas correspond to `shift = 0, c₀ = 1`,
while `shift = 2` fixes eq. (11.15) at `k = 1, 2` and `c₀` large fixes (11.11)/(11.13)
at `k = 1, 2`). Indices are `k ≥ 1`. -/
structure Params where
  R : ℝ
  cDam : ℝ
  c₀ : ℝ
  shift : ℕ
  hR : 3 ≤ R
  hcDam : 1 ≤ cDam
  hc₀ : 0 < c₀

namespace Params

/-- Bandwidth rate `w_k = 1 / (R * k^2)` (eq. (11.9)). -/
noncomputable def w (p : Params) (k : ℕ) : ℝ :=
  1 / (p.R * (k : ℝ) ^ 2)

/-- Colony size `Q_k = R^(k + 1 + shift)` (eq. (11.9) has `shift = 0`). -/
noncomputable def Q (p : Params) (k : ℕ) : ℝ :=
  p.R ^ (k + 1 + p.shift)

/-- Approximate work period `U'_k = R * Q_k / w_k` (eq. (11.9)). -/
noncomputable def U' (p : Params) (k : ℕ) : ℝ :=
  p.R * p.Q k / p.w k

/-- Redundancy ratio `δ_k = R * w_k / Q_k` (p. 109–110). -/
noncomputable def delta (p : Params) (k : ℕ) : ℝ :=
  p.R * p.w k / p.Q k

/-- Body size `B_k = ∏_{1 ≤ i < k} Q_i` (p. 108 & eq. (11.18)), so `B_1 = 1`
and `B_{k+1} = B_k * Q_k`. -/
noncomputable def B (p : Params) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 1 => p.B k * p.Q k

/-- Cell capacity `Cap_k = c₀ * B_k * (1 + δ_k)` (eq. (11.9)). -/
noncomputable def Cap (p : Params) (k : ℕ) : ℝ :=
  p.c₀ * p.B k * (1 + p.delta k)

/-- Damage probability recursion `ε_{k+1} = cDam * (Q_k * U'_k * ε_k)^2` (eq. (11.8)),
with `ε_1 = ε`. -/
noncomputable def eps (p : Params) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | 1 => ε
  | k + 1 => p.cDam * (p.Q k * p.U' k * p.eps ε k) ^ 2

/-- Colony work-period damage bound `ε''_k = 4 * Q_k * U'_k * ε_k` (eq. (11.8)). -/
noncomputable def eps'' (p : Params) (ε : ℝ) (k : ℕ) : ℝ :=
  4 * p.Q k * p.U' k * p.eps ε k

/-! ### Basic Positivity and Closed-Form Identities -/

theorem R_pos (p : Params) : 0 < p.R := by linarith [p.hR]

theorem w_pos (p : Params) {k : ℕ} (hk : 1 ≤ k) : 0 < p.w k := by
  unfold w
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  positivity [p.R_pos]

theorem Q_pos (p : Params) (k : ℕ) : 0 < p.Q k := by
  unfold Q
  exact pow_pos p.R_pos _

theorem U'_eq (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.U' k = p.R ^ (k + 3 + p.shift) * (k : ℝ) ^ 2 := by
  unfold U' Q w
  have hR : p.R ≠ 0 := p.R_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_div_eq_mul_div, div_one]
  ring

theorem U'_pos (p : Params) {k : ℕ} (hk : 1 ≤ k) : 0 < p.U' k := by
  rw [p.U'_eq hk]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  positivity [p.R_pos]

theorem delta_eq (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.delta k = 1 / ((k : ℝ) ^ 2 * p.R ^ (k + 1 + p.shift)) := by
  unfold delta w Q
  have hR : p.R ≠ 0 := p.R_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem delta_pos (p : Params) {k : ℕ} (hk : 1 ≤ k) : 0 < p.delta k := by
  rw [p.delta_eq hk]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  positivity [p.R_pos]

theorem delta_le_one (p : Params) {k : ℕ} (hk : 1 ≤ k) : p.delta k ≤ 1 := by
  rw [p.delta_eq hk]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1 : ℝ) ≤ p.R := by linarith [p.hR]
  have hpow : (1 : ℝ) ≤ p.R ^ (k + 1 + p.shift) := one_le_pow₀ hR1
  have hden : (1 : ℝ) ≤ (k : ℝ) ^ 2 * p.R ^ (k + 1 + p.shift) := by nlinarith
  exact div_le_one_of_le₀ hden (by linarith)

theorem B_succ (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.B (k + 1) = p.B k * p.Q k := by
  cases k with
  | zero => omega
  | succ m => rfl

theorem B_pos (p : Params) (k : ℕ) : 0 < p.B k := by
  induction k with
  | zero => simp [B]
  | succ n ih =>
    cases n with
    | zero => simp [B]
    | succ m =>
      rw [p.B_succ (by omega)]
      exact mul_pos ih (p.Q_pos _)

theorem Q_mul_U' (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.Q k * p.U' k = p.R ^ (2 * k + 4 + 2 * p.shift) * (k : ℝ) ^ 2 := by
  rw [p.U'_eq hk, Q]
  ring

theorem eps_succ (p : Params) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.eps ε (k + 1) = p.cDam * (p.Q k * p.U' k * p.eps ε k) ^ 2 := by
  cases k with
  | zero => omega
  | succ m => rfl

theorem eps_nonneg (p : Params) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) : 0 ≤ p.eps ε k := by
  induction k with
  | zero => exact hε
  | succ n ih =>
    cases n with
    | zero => exact hε
    | succ m =>
      rw [p.eps_succ ε (by omega)]
      have hc : 0 ≤ p.cDam := by linarith [p.hcDam]
      positivity

/-! ### Exact Ratio for `δ_{k+1} / δ_k` (Erratum #1) and Inequality (11.12) -/

/-- Exact ratio `δ_{k+1} / δ_k = k^2 / ((k+1)^2 * R)` (correcting the inverted
ratio printed on p. 111 of `0003117v2`). -/
theorem delta_ratio (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.delta (k + 1) / p.delta k = (k : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * p.R) := by
  rw [p.delta_eq (by omega), p.delta_eq hk]
  have hR : p.R ≠ 0 := p.R_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1' : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : k + 1 + 1 + p.shift = (k + 1 + p.shift) + 1 := by omega
  rw [hexp, pow_succ]
  field_simp
  ring

theorem delta_succ_lt (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.delta (k + 1) < p.delta k := by
  have hd : 0 < p.delta k := p.delta_pos hk
  have hrat : p.delta (k + 1) / p.delta k < 1 := by
    rw [p.delta_ratio hk]
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hR : (1 : ℝ) < p.R := by linarith [p.hR]
    have hnum : (k : ℝ) ^ 2 < ((k + 1 : ℕ) : ℝ) ^ 2 * p.R := by nlinarith
    exact (div_lt_one (by positivity [p.R_pos])).mpr hnum
  exact (div_lt_one hd).mp hrat

/-- **Eq. (11.12) of Lemma 11.6:** `Q_k * Cap_k ≥ Cap_{k+1} * (1 + δ_{k+1})`
holds for ALL `k ≥ 1` and ALL `R ≥ 3` (regardless of `c₀` and `shift`). -/
theorem capacity_redundancy_11_12 (p : Params) {k : ℕ} (hk : 1 ≤ k) :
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
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hR : (3 : ℝ) ≤ p.R := p.hR
      rw [div_le_div_iff₀ (by positivity [p.R_pos]) (by norm_num)]
      nlinarith
    have hmult : p.delta (k + 1) * (2 + p.delta (k + 1)) ≤ p.delta k := by
      have h2 : 2 + p.delta (k + 1) ≤ 3 := by linarith
      have hdp : 0 < p.delta (k + 1) := p.delta_pos (by omega)
      have hstep : p.delta (k + 1) ≤ p.delta k * (1 / 3) := by
        rw [hd1_eq]
        exact mul_le_mul_of_nonneg_left hfrac hd_pos.le
      nlinarith
    nlinarith
  nlinarith

/-- **Eq. (11.14) of Lemma 11.6:** `w_k * Q_k * Cap_k > w_{k+1} * Cap_{k+1}`
holds for ALL `k ≥ 1` and ALL `R ≥ 3`. -/
theorem bandwidth_11_14 (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) := by
  unfold Cap
  rw [p.B_succ hk]
  have hw : p.w (k + 1) < p.w k := by
    unfold w
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hR : 0 < p.R := p.R_pos
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_left (by nlinarith) hR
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

/-- **Eq. (11.16) of Lemma 11.6:** `U'_k ≥ R * Q_k / w_k` holds with equality by definition. -/
theorem work_period_11_16 (p : Params) (k : ℕ) :
    p.U' k ≥ p.R * p.Q k / p.w k := le_rfl

/-! ### Machine-Verified Erratum #3 and Repaired Eq. (11.15) -/

end Params

/-- **Erratum #3a (verified):** For `R ≥ 1`, Gács's unshifted `Q_k = R^(k+1)` violates
eq. (11.15) at `k = 1`. -/
theorem erratum_11_15_k1 {R : ℝ} (hR : 1 ≤ R) :
    (1 / (R * (2 : ℝ) ^ 2)) * R ^ 2 < R * (R * (1 : ℝ) ^ 2 + R * (2 : ℝ) ^ 2) := by
  have hR0 : R ≠ 0 := by linarith
  have h1 : (1 / (R * (2 : ℝ) ^ 2)) * R ^ 2 = R / 4 := by field_simp; ring
  rw [h1]
  nlinarith

/-- **Erratum #3b (verified):** For EVERY `R > 0`, Gács's unshifted `Q_k = R^(k+1)` violates
eq. (11.15) at `k = 2`. -/
theorem erratum_11_15_k2 {R : ℝ} (hR : 0 < R) :
    (1 / (R * (3 : ℝ) ^ 2)) * R ^ 3 < R * (R * (2 : ℝ) ^ 2 + R * (3 : ℝ) ^ 2) := by
  have hR0 : R ≠ 0 := hR.ne'
  have h1 : (1 / (R * (3 : ℝ) ^ 2)) * R ^ 3 = R ^ 2 / 9 := by field_simp; ring
  rw [h1]
  nlinarith

namespace Params

/-- Auxiliary elementary bound: for `R ≥ 20` and `m ≥ 1`, `(m + 1)^2 * (m^2 + (m + 1)^2) ≤ R^m`. -/
lemma poly_le_pow_of_ge_20 {R : ℝ} (hR : 20 ≤ R) :
    ∀ m : ℕ, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) ≤ R ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      norm_num
      linarith
    | succ d =>
      have hih := ih (by omega)
      have hstep : ((d + 2 + 1 : ℕ) : ℝ) ^ 2 *
          (((d + 2 : ℕ) : ℝ) ^ 2 + ((d + 2 + 1 : ℕ) : ℝ) ^ 2) ≤
          20 * (((d + 1 + 1 : ℕ) : ℝ) ^ 2 *
          (((d + 1 : ℕ) : ℝ) ^ 2 + ((d + 1 + 1 : ℕ) : ℝ) ^ 2)) := by
        push_cast
        have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith [sq_nonneg ((d : ℝ) + 1), sq_nonneg ((d : ℝ) + 2)]
      have hpow : 20 * R ^ (d + 1) ≤ R ^ (d + 1 + 1) := by
        rw [pow_succ R (d + 1)]
        have hp : 0 ≤ R ^ (d + 1) := pow_nonneg (by linarith) _
        nlinarith
      calc ((d + 2 + 1 : ℕ) : ℝ) ^ 2 * (((d + 2 : ℕ) : ℝ) ^ 2 + ((d + 2 + 1 : ℕ) : ℝ) ^ 2)
          ≤ 20 * (((d + 1 + 1 : ℕ) : ℝ) ^ 2 * (((d + 1 : ℕ) : ℝ) ^ 2 + ((d + 1 + 1 : ℕ) : ℝ) ^ 2)) := hstep
        _ ≤ 20 * R ^ (d + 1) := by nlinarith
        _ ≤ R ^ (d + 1 + 1) := hpow

/-- **Eq. (11.15) of Lemma 11.6 (repaired with `shift = 2`, i.e. `Q_k = R^(k+3)`):**
Holds for ALL `k ≥ 1` whenever `R ≥ 20`. -/
theorem bandwidth_11_15_shifted (p : Params) (hshift : p.shift = 2) (hR : 20 ≤ p.R)
    {k : ℕ} (hk : 1 ≤ k) :
    p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) := by
  unfold w Q
  rw [hshift]
  have hR0 : p.R ≠ 0 := p.R_pos.ne'
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hLHS : 1 / (p.R * ((k + 1 : ℕ) : ℝ) ^ 2) * p.R ^ (k + 1 + 2) =
      p.R ^ (k + 2) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have hexp : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp
    ring
  have hRHS : p.R * (1 / (1 / (p.R * (k : ℝ) ^ 2)) + 1 / (1 / (p.R * ((k + 1 : ℕ) : ℝ) ^ 2))) =
      p.R ^ 2 * ((k : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by
    field_simp
  rw [hLHS, hRHS, ge_iff_le, le_div_iff₀ hk1]
  have hpow : p.R ^ (k + 2) = p.R ^ 2 * p.R ^ k := by ring
  rw [hpow]
  have hpoly := poly_le_pow_of_ge_20 hR k hk
  have hR2 : 0 ≤ p.R ^ 2 := sq_nonneg p.R
  nlinarith

/-! ### Super-Exponential Error Decay (Eq. (11.10)) -/

/-- The exponent `α_k = 2^(k - 2) + 2^((k - 3)/2)` in eq. (11.10). -/
noncomputable def decayExp (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((k : ℝ) - 2) + (2 : ℝ) ^ (((k : ℝ) - 3) / 2)

/-- At `k = 1`, `decayExp 1 = 1/2 + 1/2 = 1`, giving `ε_1 ≤ ε^1 = ε`. -/
theorem decayExp_one : decayExp 1 = 1 := by
  unfold decayExp
  have h1 : ((1 : ℕ) : ℝ) - 2 = (-1 : ℝ) := by norm_num
  have h2 : (((1 : ℕ) : ℝ) - 3) / 2 = (-1 : ℝ) := by norm_num
  rw [h1, h2]
  norm_num

/-- Key algebraic identity for the inductive step of (11.10):
`2 * decayExp k - decayExp (k + 1) = 2^((k - 2)/2) * (√2 - 1)`. -/
theorem decayExp_excess (k : ℕ) :
    2 * decayExp k - decayExp (k + 1) =
      (2 : ℝ) ^ (((k : ℝ) - 2) / 2) * (Real.sqrt 2 - 1) := by
  unfold decayExp
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have ha : (2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) - 2) = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2) := by
    have : (((k + 1 : ℕ) : ℝ) - 2) = 1 + ((k : ℝ) - 2) := by push_cast; ring
    rw [this, Real.rpow_add h2pos, Real.rpow_one]
  have hb : (2 : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 3) / 2) =
      (2 : ℝ) ^ (((k : ℝ) - 2) / 2) * Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 3) / 2) =
        (2 : ℝ) ^ (1 + ((k : ℝ) - 3) / 2) := by
      rw [Real.rpow_add h2pos, Real.rpow_one]
    have h2 : (2 : ℝ) ^ (((k : ℝ) - 2) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ ((((k : ℝ) - 2) / 2) + 1 / 2) := by
      rw [← Real.rpow_add h2pos]
    rw [h1, h2]
    congr 1; ring
  have hc : (((k + 1 : ℕ) : ℝ) - 3) / 2 = ((k : ℝ) - 2) / 2 := by push_cast; ring
  rw [hc]
  linarith

/-- Lower bound on `2^((k - 2)/2)`: linear growth `2^((k - 2)/2) ≥ (k : ℝ) / 2`?
Even simpler: for all `k ≥ 1`, `2^((k - 2)/2) ≥ (k : ℝ) / 4` (in fact exponential!).
First prove a clean lower bound `2^((k - 2)/2) ≥ (1 / 2) * (k : ℝ) / 2` for `k ≥ 1` via
`1 + (k - 1)/4`? Actually `2^((k - 2)/2)` for `k = 1` is `1/√2 ≥ 1/2`, and each `+2` doubles it!
Let's prove the elementary bound `(k : ℝ) / 2 ≤ 2 ^ ((k : ℝ) / 2)` for all `k : ℕ`,
which immediately gives `(k : ℝ) / 4 ≤ 2 ^ (((k : ℝ) - 2) / 2)`. -/
lemma half_nat_le_rpow_half : ∀ k : ℕ, (k : ℝ) / 2 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
  intro k
  -- Use induction in steps of 2, or prove `k^2 / 4 ≤ 2^k` and take sqrt!
  have hsq : ((k : ℝ) / 2) ^ 2 ≤ (2 : ℝ) ^ k := by
    have hnat : k ^ 2 ≤ 4 * 2 ^ k := by
      induction k with
      | zero => norm_num
      | succ n ih =>
        cases n with
        | zero => norm_num
        | succ m =>
          cases m with
          | zero => norm_num
          | succ d =>
            cases d with
            | zero => norm_num
            | succ e =>
              have h1 : (e + 4) ^ 2 ≤ 2 * (e + 3) ^ 2 := by
                have : (e + 4) * (e + 4) ≤ 2 * ((e + 3) * (e + 3)) := by nlinarith
                simpa [sq] using this
              calc (e + 4) ^ 2 ≤ 2 * (e + 3) ^ 2 := h1
                _ ≤ 2 * (4 * 2 ^ (e + 3)) := Nat.mul_le_mul_left 2 ih
                _ = 4 * 2 ^ (e + 4) := by ring
    have hcast : ((k ^ 2 : ℕ) : ℝ) ≤ ((4 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hrpow : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hpos : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  nlinarith [sq_nonneg ((2 : ℝ) ^ ((k : ℝ) / 2) - (k : ℝ) / 2)]

lemma excess_lower_bound (k : ℕ) :
    (k : ℝ) / 16 ≤ (2 : ℝ) ^ (((k : ℝ) - 2) / 2) * (Real.sqrt 2 - 1) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsplit : (2 : ℝ) ^ (((k : ℝ) - 2) / 2) = (2 : ℝ) ^ ((k : ℝ) / 2) / 2 := by
    have : (((k : ℝ) - 2) / 2) = ((k : ℝ) / 2) + (-1 : ℝ) := by ring
    rw [this, Real.rpow_add h2pos]
    norm_num [div_eq_mul_inv]
  have hsqrt : (1 / 4 : ℝ) ≤ Real.sqrt 2 - 1 := by
    have : ((5 / 4 : ℝ) ^ 2) ≤ 2 := by norm_num
    have h54 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt this
    linarith
  have hk := half_nat_le_rpow_half k
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  rw [hsplit]
  nlinarith

/-- **Eq. (11.10) of Section 11 (Super-Exponential Error Decay):**
There exists `ε₀ > 0` (depending only on `p`) such that for all `0 < ε ≤ ε₀` and all `k ≥ 1`,
`ε_k ≤ ε^(2^(k-2) + 2^((k-3)/2))`. -/
theorem eps_superexp_bound (p : Params) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ k : ℕ, 1 ≤ k → p.eps ε k ≤ ε ^ (decayExp k) := by
  -- Choose `A = cDam * R^(12 + 4 * shift) * 16` so `cDam * (Q_k * U'_k)^2 ≤ A^k` for all `k ≥ 1`.
  -- Then choose `ε₀ = min (1/2) (A^(-16))`.
  let A : ℝ := p.cDam * p.R ^ (12 + 4 * p.shift) * 16
  have hA_ge : 16 ≤ A := by
    have hR1 : (1 : ℝ) ≤ p.R ^ (12 + 4 * p.shift) := one_le_pow₀ (by linarith [p.hR])
    have hc1 : 1 ≤ p.cDam := p.hcDam
    dsimp [A]
    nlinarith
  have hA_pos : 0 < A := by linarith
  have hA_neg_lt : A ^ (-16 : ℝ) < 1 := by
    rw [Real.rpow_neg hA_pos.le, inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by linarith) (by norm_num)
  refine ⟨A ^ (-16 : ℝ), Real.rpow_pos_of_pos hA_pos _, hA_neg_lt, ?_⟩
  · intro ε hε_pos hε_le k hk
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        -- Base case k = 1: eps ε 1 = ε = ε^1 = ε^(decayExp 1)
        rw [decayExp_one, Real.rpow_one]
        rfl
      | succ m =>
        -- Inductive step from k = m + 1 ≥ 1 to k + 1 = m + 2
        set j : ℕ := m + 1 with hj_def
        have hj : 1 ≤ j := by omega
        have hih : p.eps ε j ≤ ε ^ decayExp j := ih hj
        rw [p.eps_succ ε hj]
        have hQU_pos : 0 ≤ p.Q j * p.U' j := mul_nonneg (p.Q_pos j).le (p.U'_pos hj).le
        have heps_nn : 0 ≤ p.eps ε j := p.eps_nonneg hε_pos.le j
        have h1 : p.cDam * (p.Q j * p.U' j * p.eps ε j) ^ 2 ≤
            (p.cDam * (p.Q j * p.U' j) ^ 2) * (ε ^ decayExp j) ^ 2 := by
          have hsq : (p.Q j * p.U' j * p.eps ε j) ^ 2 ≤ (p.Q j * p.U' j * ε ^ decayExp j) ^ 2 := by
            gcongr
          calc p.cDam * (p.Q j * p.U' j * p.eps ε j) ^ 2
              ≤ p.cDam * (p.Q j * p.U' j * ε ^ decayExp j) ^ 2 := by
                exact mul_le_mul_of_nonneg_left hsq (by linarith [p.hcDam])
            _ = (p.cDam * (p.Q j * p.U' j) ^ 2) * (ε ^ decayExp j) ^ 2 := by ring
        -- Rewrite `(ε ^ decayExp j)^2 = ε ^ (decayExp (j+1)) * ε ^ (excess)`
        have h2 : (ε ^ decayExp j) ^ 2 =
            ε ^ decayExp (j + 1) * ε ^ (2 * decayExp j - decayExp (j + 1)) := by
          rw [← Real.rpow_add hε_pos]
          have hsq2 : (ε ^ decayExp j) ^ 2 = ε ^ (2 * decayExp j) := by
            rw [← Real.rpow_natCast (ε ^ decayExp j) 2, ← Real.rpow_mul hε_pos.le]
            congr 1; push_cast; ring
          rw [hsq2]; congr 1; ring
        -- Bound `cDam * (Q_j * U'_j)^2 ≤ A^j`
        have hfac_le : p.cDam * (p.Q j * p.U' j) ^ 2 ≤ A ^ j := by
          rw [p.Q_mul_U' hj]
          have h4 : (j : ℝ) ^ 4 ≤ (16 : ℝ) ^ j := by
            have hnat : j ^ 4 ≤ 16 ^ j := by
              clear * - hj
              induction j with
              | zero => omega
              | succ r ihr =>
                cases r with
                | zero => norm_num
                | succ s =>
                  have hs := ihr
                  have hmul : (s + 2) ^ 4 ≤ 16 * (s + 1) ^ 4 := by
                    have : (s + 2) ≤ 2 * (s + 1) := by omega
                    have h16 : (s + 2) ^ 4 ≤ (2 * (s + 1)) ^ 4 := Nat.pow_le_pow_left this 4
                    linarith [show (2 * (s + 1)) ^ 4 = 16 * (s + 1) ^ 4 by ring]
                  calc (s + 2) ^ 4 ≤ 16 * (s + 1) ^ 4 := hmul
                    _ ≤ 16 * 16 ^ (s + 1) := Nat.mul_le_mul_left 16 hs
                    _ = 16 ^ (s + 2) := by ring
            exact_mod_cast hnat
          have hR_exp : p.R ^ (4 * j + 8 + 4 * p.shift) ≤ (p.R ^ (12 + 4 * p.shift)) ^ j := by
            rw [← pow_mul]
            apply pow_le_pow_right₀ (by linarith [p.hR])
            have : 4 * j + 8 + 4 * p.shift ≤ (12 + 4 * p.shift) * j := by nlinarith
            exact this
          have hc_pow : p.cDam ≤ p.cDam ^ j := by
            exact le_self_pow₀ p.hcDam (by omega)
          have hrew : (p.R ^ (2 * j + 4 + 2 * p.shift) * (j : ℝ) ^ 2) ^ 2 =
              p.R ^ (4 * j + 8 + 4 * p.shift) * (j : ℝ) ^ 4 := by ring
          rw [hrew]
          have hApow : A ^ j = p.cDam ^ j * (p.R ^ (12 + 4 * p.shift)) ^ j * (16 : ℝ) ^ j := by
            dsimp [A]; ring
          rw [hApow]
          have hc_nn : 0 ≤ p.cDam := by linarith [p.hcDam]
          have hR_nn : 0 ≤ p.R ^ (4 * j + 8 + 4 * p.shift) := pow_nonneg p.R_pos.le _
          have hj_nn : 0 ≤ (j : ℝ) ^ 4 := by positivity
          calc p.cDam * (p.R ^ (4 * j + 8 + 4 * p.shift) * (j : ℝ) ^ 4)
              = p.cDam * p.R ^ (4 * j + 8 + 4 * p.shift) * (j : ℝ) ^ 4 := by ring
            _ ≤ p.cDam ^ j * (p.R ^ (12 + 4 * p.shift)) ^ j * (16 : ℝ) ^ j := by
                have hpow_nn : 0 ≤ p.cDam ^ j * (p.R ^ (12 + 4 * p.shift)) ^ j :=
                  mul_nonneg (pow_nonneg hc_nn _) (pow_nonneg (pow_nonneg p.R_pos.le _) _)
                gcongr
        -- Bound `ε ^ excess ≤ A ^ (-j)`
        have hex_pos : (j : ℝ) / 16 ≤ 2 * decayExp j - decayExp (j + 1) := by
          rw [decayExp_excess]
          exact excess_lower_bound j
        have hε_lt1 : ε ≤ 1 := by linarith
        have hε_ex : ε ^ (2 * decayExp j - decayExp (j + 1)) ≤ (A ^ j)⁻¹ := by
          have hstep1 : ε ^ (2 * decayExp j - decayExp (j + 1)) ≤ ε ^ ((j : ℝ) / 16) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 hex_pos
          have hstep2 : ε ^ ((j : ℝ) / 16) ≤ (A ^ (-16 : ℝ)) ^ ((j : ℝ) / 16) :=
            Real.rpow_le_rpow hε_pos.le hε_le (by positivity)
          have hstep3 : (A ^ (-16 : ℝ)) ^ ((j : ℝ) / 16) = (A ^ j)⁻¹ := by
            rw [← Real.rpow_mul hA_pos.le]
            have : (-16 : ℝ) * ((j : ℝ) / 16) = -(j : ℝ) := by ring
            rw [this, Real.rpow_neg hA_pos.le, Real.rpow_natCast]
          linarith
        -- Combine: factor * ε^excess ≤ A^j * (A^j)⁻¹ = 1
        have hprod_le : (p.cDam * (p.Q j * p.U' j) ^ 2) *
            ε ^ (2 * decayExp j - decayExp (j + 1)) ≤ 1 := by
          have hAj_pos : 0 < A ^ j := pow_pos hA_pos j
          calc (p.cDam * (p.Q j * p.U' j) ^ 2) * ε ^ (2 * decayExp j - decayExp (j + 1))
              ≤ A ^ j * (A ^ j)⁻¹ := by
                have hnn : 0 ≤ ε ^ (2 * decayExp j - decayExp (j + 1)) := Real.rpow_nonneg hε_pos.le _
                gcongr
            _ = 1 := mul_inv_cancel₀ hAj_pos.ne'
        have hbase_nn : 0 ≤ ε ^ decayExp (j + 1) := Real.rpow_nonneg hε_pos.le _
        calc p.cDam * (p.Q j * p.U' j * p.eps ε j) ^ 2
            ≤ (p.cDam * (p.Q j * p.U' j) ^ 2) * (ε ^ decayExp j) ^ 2 := h1
          _ = ((p.cDam * (p.Q j * p.U' j) ^ 2) * ε ^ (2 * decayExp j - decayExp (j + 1))) *
                ε ^ decayExp (j + 1) := by rw [h2]; ring
          _ ≤ 1 * ε ^ decayExp (j + 1) := by gcongr
          _ = ε ^ decayExp (j + 1) := one_mul _

/-! ### Capacity and Bandwidth Logarithmic Bounds (Eqs. (11.11) and (11.13)) -/

theorem Cap_pos (p : Params) {k : ℕ} (hk : 1 ≤ k) : 0 < p.Cap k :=
  mul_pos (mul_pos p.hc₀ (p.B_pos k)) (by linarith [p.delta_pos hk])

theorem w_le_one (p : Params) {k : ℕ} (hk : 1 ≤ k) : p.w k ≤ 1 := by
  unfold w
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_one_of_le₀ (by nlinarith [p.hR]) (by nlinarith [p.hR])

private lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

private lemma logb_two_nat_le {k : ℕ} (hk : 1 ≤ k) : Real.logb 2 (k : ℝ) ≤ (k : ℝ) := by
  calc Real.logb 2 (k : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by omega)) (nat_le_two_pow k)
    _ = (k : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma logb_two_U'_eq (p : Params) {k : ℕ} (hk : 1 ≤ k) :
    Real.logb 2 (p.U' k) =
      ((k + 3 + p.shift : ℕ) : ℝ) * Real.logb 2 p.R + 2 * Real.logb 2 (k : ℝ) := by
  rw [p.U'_eq hk, Real.logb_mul (pow_pos p.R_pos _).ne'
      (pow_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k) 2).ne',
      Real.logb_pow, Real.logb_pow]
  push_cast; ring

private lemma logb_two_U'_one (p : Params) :
    Real.logb 2 (p.U' 1) = ((4 + p.shift : ℕ) : ℝ) * Real.logb 2 p.R := by
  rw [p.logb_two_U'_eq (le_refl 1)]; simp

private lemma cube_le_B (p : Params) {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ p.B k := by
  induction k with
  | zero => omega
  | succ n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      have hB3 : p.B 3 = p.R ^ (5 + 2 * p.shift) := by simp only [B, Q]; ring
      have hpow : (3 : ℝ) ^ 5 ≤ p.R ^ (5 + 2 * p.shift) :=
        le_trans (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_left₀ (by norm_num) p.hR _)
      rw [hB3]; norm_num at hpow ⊢; linarith
    | e + 3 =>
      set j : ℕ := e + 3
      have hih : (j : ℝ) ^ 2 * ((j : ℝ) + 1) ≤ p.B j := ih (by omega)
      have hQ3 : (3 : ℝ) ≤ p.Q j :=
        le_trans (show (3 : ℝ) ≤ p.R ^ 1 by simpa using p.hR)
          (pow_le_pow_right₀ (by linarith [p.hR]) (by omega))
      have hpoly : ((j + 1 : ℕ) : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) + 1) ≤
          3 * ((j : ℝ) ^ 2 * ((j : ℝ) + 1)) := by
        push_cast; have : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
        nlinarith [sq_nonneg ((j : ℝ) - 3)]
      rw [p.B_succ (by omega : 1 ≤ j)]
      have hBnn := (p.B_pos j).le
      nlinarith

/-- **Eq. (11.13) of Lemma 11.6:** `w_k * Cap_k ≥ R * log_2(U'_k)` holds for ALL `k ≥ 1`
once the base-cell capacity satisfies `c₀ ≥ R^2 * log_2(U'_1)` (Erratum #4). -/
theorem bandwidth_capacity_11_13 (p : Params)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀) {k : ℕ} (hk : 1 ≤ k) :
    p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) := by
  have hlogR : 1 ≤ Real.logb 2 p.R := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [p.hR])
  have hkey : (k : ℝ) ^ 2 * Real.logb 2 (p.U' k) ≤ p.B k * Real.logb 2 (p.U' 1) := by
    rw [p.logb_two_U'_eq hk, p.logb_two_U'_one]
    match k with
    | 0 => omega
    | 1 => simp [B]
    | 2 =>
      have hB2 : (9 : ℝ) ≤ p.B 2 := by
        have hB2_eq : p.B 2 = p.R ^ (2 + p.shift) := by simp [B, Q]
        rw [hB2_eq]
        exact le_trans (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ 2)
          (le_trans (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_left₀ (by norm_num) p.hR _))
      have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by norm_num [Real.logb_self_eq_one]
      rw [hlog2]; push_cast
      have hs : (0 : ℝ) ≤ p.shift := Nat.cast_nonneg _
      have h1 : (2 : ℝ) ^ 2 * ((5 + (p.shift : ℝ)) * Real.logb 2 p.R + 2 * 1) ≤
          9 * ((4 + (p.shift : ℝ)) * Real.logb 2 p.R) := by
        have hcoeff : (4 : ℝ) * (7 + (p.shift : ℝ)) ≤ 9 * (4 + (p.shift : ℝ)) := by linarith
        have h2 : (4 : ℝ) * (7 + (p.shift : ℝ)) * Real.logb 2 p.R ≤
            9 * (4 + (p.shift : ℝ)) * Real.logb 2 p.R :=
          mul_le_mul_of_nonneg_right hcoeff (by linarith)
        nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hB2 (by positivity))
    | n + 3 =>
      set j : ℕ := n + 3
      have hB := p.cube_le_B (by omega : 3 ≤ j)
      have hlogj : Real.logb 2 (j : ℝ) ≤ (j : ℝ) := logb_two_nat_le (by omega)
      have hs : (0 : ℝ) ≤ p.shift := Nat.cast_nonneg _
      have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h1 : ((j + 3 + p.shift : ℕ) : ℝ) * Real.logb 2 p.R + 2 * Real.logb 2 (j : ℝ) ≤
          (((j : ℝ) + 1) * ((4 + p.shift : ℕ) : ℝ)) * Real.logb 2 p.R := by
        push_cast
        have hlin : (j : ℝ) + 3 + (p.shift : ℝ) + 2 * (j : ℝ) ≤ ((j : ℝ) + 1) * (4 + (p.shift : ℝ)) := by
          nlinarith
        have hm := mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℝ) ≤ Real.logb 2 p.R)
        nlinarith
      calc (j : ℝ) ^ 2 * (((j + 3 + p.shift : ℕ) : ℝ) * Real.logb 2 p.R + 2 * Real.logb 2 (j : ℝ))
          ≤ (j : ℝ) ^ 2 * ((((j : ℝ) + 1) * ((4 + p.shift : ℕ) : ℝ)) * Real.logb 2 p.R) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ((j : ℝ) ^ 2 * ((j : ℝ) + 1)) * (((4 + p.shift : ℕ) : ℝ) * Real.logb 2 p.R) := by ring
        _ ≤ p.B j * (((4 + p.shift : ℕ) : ℝ) * Real.logb 2 p.R) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
  have hCap_ge : p.c₀ * p.B k ≤ p.Cap k := by
    unfold Cap; nlinarith [p.delta_pos hk, mul_pos p.hc₀ (p.B_pos k)]
  have hRk2_pos : 0 < p.R * (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); positivity [p.R_pos]
  rw [ge_iff_le]
  calc p.R * Real.logb 2 (p.U' k)
      = (1 / (p.R * (k : ℝ) ^ 2)) * (p.R ^ 2 * ((k : ℝ) ^ 2 * Real.logb 2 (p.U' k))) := by
        field_simp [hRk2_pos.ne']
    _ ≤ (1 / (p.R * (k : ℝ) ^ 2)) * (p.R ^ 2 * (p.B k * Real.logb 2 (p.U' 1))) := by gcongr
    _ = p.w k * ((p.R ^ 2 * Real.logb 2 (p.U' 1)) * p.B k) := by unfold w; ring
    _ ≤ p.w k * (p.c₀ * p.B k) := by have := (p.B_pos k).le; have := (p.w_pos hk).le; gcongr
    _ ≤ p.w k * p.Cap k := mul_le_mul_of_nonneg_left hCap_ge (p.w_pos hk).le

/-- **Eq. (11.11) of Lemma 11.6:** `Cap_k ≥ R * log_2(U'_k)` follows immediately from (11.13)
since `w_k ≤ 1`. -/
theorem capacity_11_11 (p : Params)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀) {k : ℕ} (hk : 1 ≤ k) :
    p.Cap k ≥ p.R * Real.logb 2 (p.U' k) := by
  nlinarith [p.bandwidth_capacity_11_13 hc₀ hk, p.w_le_one hk, p.Cap_pos hk]

/-! ### Error Upper Bound (Eq. (11.17)) -/

/-- Linear lower bound on the super-exponential decay exponent: `k / 2 ≤ decayExp k` for `k ≥ 1`. -/
theorem half_le_decayExp {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) / 2 ≤ decayExp k := by
  match k with
  | 0 => omega
  | 1 => rw [decayExp_one]; norm_num
  | m + 2 =>
    unfold decayExp
    have h2nn : 0 ≤ (2 : ℝ) ^ (((((m + 2 : ℕ) : ℝ) - 3) / 2)) := Real.rpow_nonneg (by norm_num) _
    have hexp : (((m + 2 : ℕ) : ℝ) - 2) = (m : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    have hnat : m + 2 ≤ 2 * 2 ^ m := by
      have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hcast : ((m + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by exact_mod_cast hnat
    linarith

/-- **Eq. (11.17) of Lemma 11.6:** For sufficiently small `ε > 0`,
`ε_k^(0.2) ≤ 1 / (R * Q_k * U'_k)` holds for all `k ≥ 1`. -/
theorem error_bound_11_17 (p : Params) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ k : ℕ, 1 ≤ k → (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := p.eps_superexp_bound
  let C : ℝ := 4 * p.R ^ (7 + 2 * p.shift)
  have hC_pos : 0 < C := by dsimp [C]; positivity [p.R_pos]
  let ε₀ : ℝ := min ε₁ (C ^ (-10 : ℝ))
  refine ⟨ε₀, lt_min hε₁_pos (Real.rpow_pos_of_pos hC_pos _),
      lt_of_le_of_lt (min_le_left _ _) hε₁_lt, ?_⟩
  intro ε hε_pos hε_le k hk
  have hε_lt1 : ε ≤ 1 := le_of_lt (lt_of_le_of_lt hε_le (lt_of_le_of_lt (min_le_left _ _) hε₁_lt))
  have hRQU_le : p.R * p.Q k * p.U' k ≤ C ^ k := by
    have hrew : p.R * p.Q k * p.U' k = (k : ℝ) ^ 2 * p.R ^ (2 * k + 5 + 2 * p.shift) := by
      calc p.R * p.Q k * p.U' k = p.R * (p.Q k * p.U' k) := by ring
        _ = p.R * (p.R ^ (2 * k + 4 + 2 * p.shift) * (k : ℝ) ^ 2) := by rw [p.Q_mul_U' hk]
        _ = (k : ℝ) ^ 2 * p.R ^ (2 * k + 5 + 2 * p.shift) := by ring
    have hRexp : p.R ^ (2 * k + 5 + 2 * p.shift) ≤ (p.R ^ (7 + 2 * p.shift)) ^ k := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith [p.hR]) (by nlinarith)
    have hk2 : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
      calc (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by gcongr; exact nat_le_two_pow k
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hrew, show C ^ k = (4 : ℝ) ^ k * (p.R ^ (7 + 2 * p.shift)) ^ k by dsimp [C]; ring]
    exact mul_le_mul hk2 hRexp (pow_nonneg p.R_pos.le _) (by positivity)
  have hRQU_pos : 0 < p.R * p.Q k * p.U' k := mul_pos (mul_pos p.R_pos (p.Q_pos k)) (p.U'_pos hk)
  calc (p.eps ε k) ^ (0.2 : ℝ)
      ≤ (ε ^ decayExp k) ^ (0.2 : ℝ) :=
        Real.rpow_le_rpow (p.eps_nonneg hε_pos.le k)
          (hε₁ ε hε_pos (le_trans hε_le (min_le_left _ _)) k hk) (by norm_num)
    _ = ε ^ (decayExp k * (0.2 : ℝ)) := (Real.rpow_mul hε_pos.le _ _).symm
    _ ≤ ε ^ ((k : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 (by linarith [half_le_decayExp hk])
    _ ≤ (C ^ (-10 : ℝ)) ^ ((k : ℝ) / 10) :=
        Real.rpow_le_rpow hε_pos.le (le_trans hε_le (min_le_right _ _)) (by positivity)
    _ = (C ^ k)⁻¹ := by
        rw [← Real.rpow_mul hC_pos.le,
            show (-10 : ℝ) * ((k : ℝ) / 10) = -(k : ℝ) by ring,
            Real.rpow_neg hC_pos.le, Real.rpow_natCast]
    _ ≤ 1 / (p.R * p.Q k * p.U' k) := by rw [one_div]; exact inv_anti₀ hRQU_pos hRQU_le

/-! ### Dwell-Period Bounds and `λ < 2` (Eqs. (11.1)–(11.5)) -/

/-- Lower dwell-period bound `T_•^k` (eq. (11.5)), with `T_•^1 = tLo₁`. -/
noncomputable def T_lo (p : Params) (tLo₁ : ℝ) : ℕ → ℝ
  | 0 => tLo₁
  | 1 => tLo₁
  | k + 1 => p.T_lo tLo₁ k * (p.U' k * (1 - p.R * p.Q k / p.U' k))

/-- Upper dwell-period bound `T^{•,k}` (eq. (11.5)), with `T^{•,1} = tHi₁`. -/
noncomputable def T_hi (p : Params) (tHi₁ : ℝ) : ℕ → ℝ
  | 0 => tHi₁
  | 1 => tHi₁
  | k + 1 => p.T_hi tHi₁ k * (p.U' k * (1 + p.R * p.Q k / p.U' k))

/-- Trickle-down delay bound `D_k = 2 * T^{•,k}` (eq. (11.1)). -/
noncomputable def D (p : Params) (tHi₁ : ℝ) (k : ℕ) : ℝ := 2 * p.T_hi tHi₁ k

/-- Dwell-period ratio supremum `λ = sup_{k ≥ 1} (T^{•,k} / T_•^k)` (eq. (11.2)). -/
noncomputable def lambda (p : Params) (tLo₁ tHi₁ : ℝ) : ℝ :=
  ⨆ k : ℕ, p.T_hi tHi₁ (k + 1) / p.T_lo tLo₁ (k + 1)

theorem RQ_div_U'_eq_w (p : Params) (k : ℕ) : p.R * p.Q k / p.U' k = p.w k := by
  unfold U'
  have hRQ : p.R * p.Q k ≠ 0 := (mul_pos p.R_pos (p.Q_pos k)).ne'
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hRQ]

theorem T_lo_succ (p : Params) (tLo₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.T_lo tLo₁ (k + 1) = p.T_lo tLo₁ k * (p.U' k * (1 - p.R * p.Q k / p.U' k)) := by
  cases k with | zero => omega | succ _ => rfl

theorem T_hi_succ (p : Params) (tHi₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ (k + 1) = p.T_hi tHi₁ k * (p.U' k * (1 + p.R * p.Q k / p.U' k)) := by
  cases k with | zero => omega | succ _ => rfl

theorem T_lo_pos (p : Params) {tLo₁ : ℝ} (ht : 0 < tLo₁) (k : ℕ) : 0 < p.T_lo tLo₁ k := by
  induction k with
  | zero => exact ht
  | succ n ih =>
    cases n with
    | zero => exact ht
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [p.T_lo_succ tLo₁ hm, p.RQ_div_U'_eq_w (m + 1)]
      have hw_lt : p.w (m + 1) < 1 := by
        unfold w
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        exact (div_lt_one (by nlinarith [p.hR])).mpr (by nlinarith [p.hR])
      exact mul_pos ih (mul_pos (p.U'_pos hm) (by linarith))

theorem T_hi_pos (p : Params) {tHi₁ : ℝ} (ht : 0 < tHi₁) (k : ℕ) : 0 < p.T_hi tHi₁ k := by
  induction k with
  | zero => exact ht
  | succ n ih =>
    cases n with
    | zero => exact ht
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [p.T_hi_succ tHi₁ hm, p.RQ_div_U'_eq_w (m + 1)]
      exact mul_pos ih (mul_pos (p.U'_pos hm) (by linarith [p.w_pos hm]))

/-- **Eq. (11.5) (lower):** `T_•^{k+1} / T_•^k = U'_k * (1 - R * Q_k / U'_k)`. -/
theorem T_lo_ratio (p : Params) {tLo₁ : ℝ} (ht : 0 < tLo₁) {k : ℕ} (hk : 1 ≤ k) :
    p.T_lo tLo₁ (k + 1) / p.T_lo tLo₁ k = p.U' k * (1 - p.R * p.Q k / p.U' k) := by
  rw [p.T_lo_succ tLo₁ hk]; exact mul_div_cancel_left₀ _ (p.T_lo_pos ht k).ne'

/-- **Eq. (11.5) (upper):** `T^{•,k+1} / T^{•,k} = U'_k * (1 + R * Q_k / U'_k)`. -/
theorem T_hi_ratio (p : Params) {tHi₁ : ℝ} (ht : 0 < tHi₁) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ (k + 1) / p.T_hi tHi₁ k = p.U' k * (1 + p.R * p.Q k / p.U' k) := by
  rw [p.T_hi_succ tHi₁ hk]; exact mul_div_cancel_left₀ _ (p.T_hi_pos ht k).ne'

theorem T_lo_le_T_hi (p : Params) {tLo₁ tHi₁ : ℝ} (htLo : 0 < tLo₁) (hle : tLo₁ ≤ tHi₁) :
    ∀ k : ℕ, p.T_lo tLo₁ k ≤ p.T_hi tHi₁ k := by
  intro k
  induction k with
  | zero => exact hle
  | succ n ih =>
    cases n with
    | zero => exact hle
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [p.T_lo_succ tLo₁ hm, p.T_hi_succ tHi₁ hm, p.RQ_div_U'_eq_w (m + 1)]
      have hU := p.U'_pos hm
      have hw := p.w_pos hm
      have hT := (p.T_lo_pos htLo (m + 1)).le
      exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hT)
        (mul_le_mul_of_nonneg_right ih (by positivity))

theorem D_mono (p : Params) {tHi₁ : ℝ} (ht : 0 < tHi₁) {k : ℕ} (hk : 1 ≤ k) :
    p.D tHi₁ k ≤ p.D tHi₁ (k + 1) := by
  unfold D; rw [p.T_hi_succ tHi₁ hk, p.RQ_div_U'_eq_w k]
  have hT := p.T_hi_pos ht k
  have hU1 : 1 ≤ p.U' k := by
    rw [p.U'_eq hk]
    have hR1 : (1 : ℝ) ≤ p.R ^ (k + 3 + p.shift) := one_le_pow₀ (by linarith [p.hR])
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hfac : 1 ≤ p.U' k * (1 + p.w k) := by nlinarith [p.w_pos hk]
  nlinarith

private lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    suffices h : ∑ i ∈ Finset.Ico 1 (m + 2), (1 : ℝ) / (i : ℝ) ^ 2 ≤
        2 - 1 / ((m + 1 : ℕ) : ℝ) by linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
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

/-- Uniform dwell-period ratio bound: for `R ≥ 20` and `T^{•,1} ≤ 1.5 * T_•^1`,
every level satisfies `T^{•,k} / T_•^k ≤ 60 / 31 < 2`. -/
theorem T_ratio_le_bound (p : Params) (hR : 20 ≤ p.R) {tLo₁ tHi₁ : ℝ}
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
        have hw_le : p.w j ≤ 1 / 20 := by
          unfold w; have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        have hw_pos := p.w_pos hj
        have hstep_eq : p.T_hi tHi₁ (j + 1) / p.T_lo tLo₁ (j + 1) =
            (p.T_hi tHi₁ j / p.T_lo tLo₁ j) * ((1 + p.w j) / (1 - p.w j)) := by
          rw [p.T_hi_succ tHi₁ hj, p.T_lo_succ tLo₁ hj, p.RQ_div_U'_eq_w j]
          have h1 : p.T_lo tLo₁ j ≠ 0 := (p.T_lo_pos htLo j).ne'
          have h2 : p.U' j ≠ 0 := (p.U'_pos hj).ne'
          have h3 : 1 - p.w j ≠ 0 := by linarith
          field_simp
        have hfac_le : (1 + p.w j) / (1 - p.w j) ≤ Real.exp ((9 / 4 : ℝ) * p.w j) := by
          have hlin : (1 + p.w j) / (1 - p.w j) ≤ 1 + (9 / 4 : ℝ) * p.w j := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith [Real.add_one_le_exp ((9 / 4 : ℝ) * p.w j)]
        rw [hstep_eq, Finset.sum_Ico_succ_top hj, mul_add, Real.exp_add]
        calc (p.T_hi tHi₁ j / p.T_lo tLo₁ j) * ((1 + p.w j) / (1 - p.w j))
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
    have h1 := Real.exp_le_exp.mpr (by linarith : (9 / 4 : ℝ) * ∑ i ∈ Finset.Ico 1 k, p.w i ≤ 9 / 40)
    have hneg := Real.add_one_le_exp (-(9 / 40 : ℝ))
    rw [Real.exp_neg] at hneg
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 31 / 40) (by linarith : (31 / 40 : ℝ) ≤ (Real.exp (9 / 40 : ℝ))⁻¹)
    rw [inv_inv] at hinv; linarith
  linarith

theorem T_ratio_le_lambda (p : Params) (hR : 20 ≤ p.R) {tLo₁ tHi₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) {k : ℕ} (hk : 1 ≤ k) :
    p.T_hi tHi₁ k / p.T_lo tLo₁ k ≤ p.lambda tLo₁ tHi₁ := by
  have hbdd : BddAbove (Set.range fun n : ℕ => p.T_hi tHi₁ (n + 1) / p.T_lo tLo₁ (n + 1)) :=
    ⟨60 / 31, by rintro _ ⟨n, rfl⟩; exact p.T_ratio_le_bound hR htLo htHi (by omega)⟩
  rw [show k = (k - 1) + 1 by omega]; exact le_ciSup hbdd (k - 1)

/-- **Eq. (11.2) of Section 11:** For `R ≥ 20` and `0 < T_•^1`, `T^{•,1} ≤ 1.5 * T_•^1`,
the dwell-period ratio supremum satisfies `λ < 2`. -/
theorem lambda_lt_two (p : Params) (hR : 20 ≤ p.R) {tLo₁ tHi₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) : p.lambda tLo₁ tHi₁ < 2 := by
  have hle : p.lambda tLo₁ tHi₁ ≤ 60 / 31 :=
    ciSup_le fun n => p.T_ratio_le_bound hR htLo htHi (by omega)
  linarith

/-! ### Summability and Tail Bounds on `ε''_k` (Eq. (11.8)) -/

/-- Coin-bias error parameter `ε'_k = ε'_1 + ∑_{1 ≤ i < k} ε''_i` (eq. (11.8)). -/
noncomputable def eps' (p : Params) (ε ε'₁ : ℝ) (k : ℕ) : ℝ :=
  ε'₁ + ∑ i ∈ Finset.Ico 1 k, p.eps'' ε i

theorem eps''_nonneg (p : Params) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ p.eps'' ε k := by
  unfold eps''
  have := (p.Q_pos k).le; have := (p.U'_pos hk).le; have := p.eps_nonneg hε k; positivity

/-- For any target `δ > 0`, choosing `ε > 0` sufficiently small makes `k ↦ ε''_{k+1}`
summable with total sum strictly less than `δ`. -/
theorem eps''_summable_and_tsum_lt (p : Params) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
          (∑' k : ℕ, p.eps'' ε (k + 1)) < δ := by
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := p.eps_superexp_bound
  let M : ℝ := 16 * p.R ^ (6 + 2 * p.shift)
  have hM_pos : 0 < M := by dsimp [M]; positivity [p.R_pos]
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
      rw [mul_assoc, p.Q_mul_U' hm]
      have h4m : (4 : ℝ) ≤ (4 : ℝ) ^ m := le_self_pow₀ (by norm_num) (by omega)
      have hm2 : (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
        calc (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by gcongr; exact nat_le_two_pow m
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
    have heps_le : p.eps ε m ≤ (Real.sqrt ε) ^ m := by
      calc p.eps ε m ≤ ε ^ decayExp m := hε₁ ε hε_pos (le_trans hε_le (min_le_left _ _)) m hm
        _ ≤ ε ^ ((m : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1 (half_le_decayExp hm)
        _ = (Real.sqrt ε) ^ m := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul hε_pos.le]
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
    Summable.of_nonneg_of_le (fun k => p.eps''_nonneg hε_pos.le (by omega)) hterm_le hgeom_sum
  refine ⟨hsum, ?_⟩
  have htsum_le := hsum.tsum_le_tsum hterm_le hgeom_sum
  have hgeom_val : (∑' k : ℕ, r₀ ^ (k + 1)) = r₀ * (1 - r₀)⁻¹ := by
    rw [show (fun k : ℕ => r₀ ^ (k + 1)) = (fun k : ℕ => r₀ * r₀ ^ k) by ext k; exact pow_succ' r₀ k,
        tsum_mul_left, tsum_geometric_of_lt_one hr₀_pos.le hr₀_lt_one]
  have hinv : (1 - r₀)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hr₀_d3 : r₀ ≤ δ / 3 := min_le_right _ _
  nlinarith

/-- For sufficiently small `ε > 0`, `∑' k, ε''_{k+1} < 1 / R^2`. -/
theorem eps''_tsum_lt_inv_R_sq (p : Params) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
          (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 :=
  p.eps''_summable_and_tsum_lt (by positivity [p.R_pos])

/-- For sufficiently small `ε > 0`, `∑' k, ε''_{k+1} < 1 / 6`. -/
theorem eps''_tsum_lt_one_sixth (p : Params) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
          (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 :=
  p.eps''_summable_and_tsum_lt (by norm_num)

/-! ### Bundled Lemma 11.6 -/

/-- **Lemma 11.6 (Complete Parameter Verification):**
Under `shift = 2` (Erratum #3), `R ≥ 20`, `c₀ ≥ R^2 * log_2(U'_1)` (Erratum #4),
and initial dwell-period bounds `0 < T_•^1 ≤ T^{•,1} ≤ 1.5 * T_•^1`, there exists
`ε₀ ∈ (0, 1)` such that `λ < 2` and, for every `0 < ε ≤ ε₀`, `k ↦ ε''_{k+1}` is
summable with `∑' k, ε''_{k+1} < 1 / R^2 < 1 / 6` and ALL inequalities (11.10)–(11.17)
hold for every level `k ≥ 1`. -/
theorem lemma_11_6 (p : Params)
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
          p.eps ε k ≤ ε ^ decayExp k ∧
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
  have hinv_lt : 1 / p.R ^ 2 < 1 / 6 := one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  refine ⟨hsummable, htsum_R, lt_trans htsum_R hinv_lt, fun k hk => ?_⟩
  exact ⟨h10 ε hε_pos hle1 k hk, p.capacity_11_11 hc₀ hk, p.capacity_redundancy_11_12 hk,
         p.bandwidth_capacity_11_13 hc₀ hk, p.bandwidth_11_14 hk,
         p.bandwidth_11_15_shifted hshift hR hk, p.work_period_11_16 k,
         h17 ε hε_pos hle2 k hk⟩

end Params

end Gacs.Sec11
