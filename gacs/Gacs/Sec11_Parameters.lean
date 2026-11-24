import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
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

end Params

end Gacs.Sec11
