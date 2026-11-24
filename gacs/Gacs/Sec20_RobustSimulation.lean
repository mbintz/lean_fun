/-
# Section 20: The Simulated Medium is Robust (Lemmas 20.1–20.8) & Lemma 11.7 Hooks

Formalization of the quantitative, combinatorial and probabilistic cores of Section 20 of
Peter Gács, *Reliable Cellular Automata with Self-Organization* (`arXiv:math/0003117v2`,
pp. 194–204), wired to the exact parameter recursions of Lemma 11.7 / eq. (11.5) in `Sec11`.

## Proved here (no conclusions of Lemmas 20.x / 11.7 are assumed)
- Big-cell dwell bounds `T_•* = T_• U'(1 - RQ/U')`, `T^•* = T^• U'(1 + RQ/U')` with `U' = p₁ U`
  (eqs. (11.5), (12.2)) and exact bridges to `Sec11.Params.T_lo` / `T_hi` (`TloStar_eq_sec11`,
  `ThiStar_eq_sec11`).
- **Lemma 20.2(b), lower half (part 3, p. 196):** from a trace-back path with the hypotheses of
  Lemma 15.8 (no parental links, `≤ Δ + 1` non-steep links, age progress `≥ U - 2Q`), the dwell
  period satisfies `σ₂ - σ₁ ≥ T_•(p₁U - (2p₁Q + (p₁+1)Δ + 2p₁ + 1)) ≥ T_•*`
  (`lemma_20_2_part3_dwell_lb`), proved by actually invoking `lemma_15_8_b` and `lemma_15_8_c`;
  and its Lemma 11.7 form `σ₂ - σ₁ ≥ T_•^{k+1}` (`lemma_11_7_dwell_lb_level`).
- **Lemma 20.2(b), upper half (part 4):** the paper's route via Corollary 16.5 yields only
  `σ₂ - σ₁ ≤ 4(U + 8Q) p₁ T^•` (`lemma_20_2_part4_paper_route`), which is STRICTLY larger than
  `T^•*` for every configuration (`erratum_20_2_part4_factor4`, `erratum_11_7_Thi_succ_unreachable`).
  A sharp (factor-1) progress lower bound closes the gap (`lemma_20_2_part4_repaired`).
- **Lemma 20.2(a) error budget (part 2):** `2` errors at the island + `2` at the mail destination
  are corrected by the `4`-error-correcting colony code (`lemma_20_2_island_decodes`, via
  `Sec19.decodeColony_stable_under_bounded_errors`).
- **Lemma 20.2(c) / §20.3 coin bias:** `|P(Rand* = j) - 1/2| ≤ ε'_k + ε''_k = ε'_{k+1}`
  (`lemma_20_2_c_coin_bias`, `eps'_succ`, `lemma_20_2_c_level`), measure-theoretically.
- **Lemma 20.6 timing:** `destr-t · Q < compute-start · p₁ T_•` (`lemma_20_6_destr_lt_computeStart`).
- **Healing wake (eq. (20.1)):** `4 τ₂ < heal-t` at `Δ = 5, λ = 1` (`erratum_20_1_healing_wake_short`),
  so the wake does not cover Lemma 17.2's healing horizon; `heal-t + island-size·T^• ≤ 5 τ₂` holds
  for every configuration (`healing_wake_repaired`).
- **Lemma 20.7 retrieval time:** with `K ≥ 8`, a simultaneously safe retrieval time exists in `J₁`
  (`lemma_20_7_retrieval_time_exists`, via `Sec19.exists_simultaneous_safe_time`).

## Remaining obligations (NOT proved here; stated honestly)
Cond. 10.16(c)–(f) for big cells (Lemma 20.2(a) legality, Lemma 20.3, the attribution part of
Lemma 20.7, Lemma 20.8) and the existence of the trace-back paths used above require the colony
program dynamics of §§13–19 as a single assembled transition function, which does not yet exist
in the repository. Lemma 20.2(b)'s upper half is additionally blocked by the erratum above.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec17_Healing
import Gacs.Sec19_Computation
import Mathlib.Tactic

namespace Gacs.Sec20

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16 Gacs.Sec17 MeasureTheory

/-! ### Big-cell dwell bounds (eqs. (11.5), (12.2)) -/

theorem U_pos (c : ProgramConfig) : 0 < c.U := by
  unfold ProgramConfig.U; have := c.hQ; omega

/-- `R Q ≤ U`, since `U ≥ grow-start ≥ R P* Q` (eq. (12.3)). -/
theorem RQ_le_U (c : ProgramConfig) : c.R * c.Q ≤ c.U := by
  have h1 : c.R * c.Q ≤ c.R * c.P_star * c.Q := by
    have hP := c.hP
    calc c.R * c.Q = c.R * 1 * c.Q := by ring
      _ ≤ c.R * c.P_star * c.Q := by gcongr
  unfold ProgramConfig.U ProgramConfig.growEnd ProgramConfig.growStart
  omega

theorem p1_pos (c : ProgramConfig) : 0 < c.p1 := by
  have := c.delay_strict_mono; linarith

theorem p1_ge_20 (c : ProgramConfig) : 20 ≤ c.p1 := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  unfold ProgramConfig.p1; nlinarith

/-- `U' = p₁ U` (eq. (12.2)). -/
noncomputable def Uprime (c : ProgramConfig) : ℝ := c.p1 * (c.U : ℝ)

theorem Uprime_pos (c : ProgramConfig) : 0 < Uprime c :=
  mul_pos (p1_pos c) (by exact_mod_cast U_pos c)

/-- Lower big-cell dwell bound `T_•* = T_• U'(1 - RQ/U')` (eq. (11.5)). -/
noncomputable def TloStar (c : ProgramConfig) (T_lo : ℝ) : ℝ :=
  T_lo * (Uprime c * (1 - (c.R : ℝ) * (c.Q : ℝ) / Uprime c))

/-- Upper big-cell dwell bound `T^•* = T^• U'(1 + RQ/U')` (eq. (11.5)). -/
noncomputable def ThiStar (c : ProgramConfig) (T_hi : ℝ) : ℝ :=
  T_hi * (Uprime c * (1 + (c.R : ℝ) * (c.Q : ℝ) / Uprime c))

theorem TloStar_eq (c : ProgramConfig) (T_lo : ℝ) :
    TloStar c T_lo = T_lo * (Uprime c - (c.R : ℝ) * (c.Q : ℝ)) := by
  unfold TloStar
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (Uprime_pos c).ne']

theorem ThiStar_eq (c : ProgramConfig) (T_hi : ℝ) :
    ThiStar c T_hi = T_hi * (Uprime c + (c.R : ℝ) * (c.Q : ℝ)) := by
  unfold ThiStar
  rw [mul_add, mul_one, mul_div_cancel₀ _ (Uprime_pos c).ne']

/-- Bridge to `Sec11`: when level `k`'s parameters match the program configuration,
`T_•^{k+1} = T_•*` exactly (eq. (11.5)). -/
theorem TloStar_eq_sec11 (p : Gacs.Sec11.Params) (c : ProgramConfig) (tLo₁ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = Uprime c) (hR : p.R = (c.R : ℝ)) (hQ : p.Q k = (c.Q : ℝ)) :
    p.T_lo tLo₁ (k + 1) = TloStar c (p.T_lo tLo₁ k) := by
  simp only [p.T_lo_succ tLo₁ hk, hU', hR, hQ, TloStar]

theorem ThiStar_eq_sec11 (p : Gacs.Sec11.Params) (c : ProgramConfig) (tHi₁ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = Uprime c) (hR : p.R = (c.R : ℝ)) (hQ : p.Q k = (c.Q : ℝ)) :
    p.T_hi tHi₁ (k + 1) = ThiStar c (p.T_hi tHi₁ k) := by
  simp only [p.T_hi_succ tHi₁ hk, hU', hR, hQ, ThiStar]

/-! ### Lemma 20.2(b): dwell-period bounds for big cells -/

/-- The "large `R`" condition of Lemma 20.2 part 3 holds as soon as
`2p₁ + (p₁ + 1)Δ + 2p₁ + 1 ≤ R` (using `Q ≥ 1`). -/
theorem part3_condition_of_R_large (c : ProgramConfig)
    (hR : 2 * c.p1 + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1 ≤ (c.R : ℝ)) :
    2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1 ≤ (c.R : ℝ) * c.Q := by
  have hQ : (1 : ℝ) ≤ c.Q := by have := c.hQ; exact_mod_cast (by omega : 1 ≤ c.Q)
  have hp1 := p1_pos c
  have hΔ : (0 : ℝ) ≤ c.Delta := Nat.cast_nonneg _
  have hrest : 0 ≤ (c.p1 + 1) * c.Delta + 2 * c.p1 + 1 := by positivity
  have h1 : ((c.p1 + 1) * c.Delta + 2 * c.p1 + 1) * 1 ≤
      ((c.p1 + 1) * c.Delta + 2 * c.p1 + 1) * c.Q := mul_le_mul_of_nonneg_left hQ hrest
  have h2 := mul_le_mul_of_nonneg_right hR (by linarith : (0 : ℝ) ≤ c.Q)
  nlinarith

/-- **Lemma 20.2, part 3 (`T_•* ≤ σ₂ - σ₁`, p. 196):**
Let `P` be a trace-back path from `(y, σ₂)` back to time `σ₁` (listed forwards) with no parental
links, at most `Δ + 1` non-steep links, steep vertical links of duration `≥ T_•`, satisfying the
age hypotheses of Lemma 15.8(c), and with age progress `≥ U - 2Q` (all cells have age `≥ U - 2Q`
at `σ_j -`). Then
`σ₂ - σ₁ ≥ T_•(p₁U - (2p₁Q + (p₁ + 1)Δ + 2p₁ + 1))`, and if `2p₁Q + (p₁+1)Δ + 2p₁ + 1 ≤ RQ`,
also `σ₂ - σ₁ ≥ T_•*`. -/
theorem lemma_20_2_part3_dwell_lb {c : ProgramConfig} {n : ℕ} (P : STPath c.B n)
    {T_lo σ₁ σ₂ : ℝ} (hTlo : 0 < T_lo)
    (hσ₁ : P.time 0 = σ₁) (hσ₂ : P.time (Fin.last n) = σ₂)
    (ageAt : Fin (n + 1) → ℕ)
    (hNoPar : P.parentalCount = 0)
    (hNonSteep : P.nonSteepCount ≤ c.Delta + 1)
    (hHoriz_le : P.horizontalCount ≤ c.Delta)
    (hVertDur : ∀ i : Fin n, P.link i = .vertical false →
      T_lo ≤ P.time i.succ - P.time i.castSucc)
    (hPar_nonpos : ∀ i : Fin n, P.link i = .parental →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0)
    (hHoriz_step : ∀ i : Fin n, P.link i = .horizontal →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        (n : ℝ) / c.p1 + 2)
    (hProg : (c.U : ℝ) - 2 * (c.Q : ℝ) ≤ (STPath.ageProgress c.U ageAt : ℝ))
    (hR : 2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1 ≤ (c.R : ℝ) * c.Q) :
    T_lo * (c.p1 * c.U - (2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1)) ≤ σ₂ - σ₁ ∧
    TloStar c T_lo ≤ σ₂ - σ₁ := by
  have hp1 := p1_pos c
  have h8b := (lemma_15_8_b P (stepP := 0) le_rfl hTlo.le hNonSteep hVertDur
    (fun i _ => sub_nonneg.mpr (P.time_step_le i))).2 hNoPar
  have h8c := lemma_15_8_c P ageAt hHoriz_le hPar_nonpos hHoriz_step hVert_step hVert_pos_card
  rw [hσ₁, hσ₂] at h8b
  push_cast at h8b
  have hn : c.p1 * ((c.U : ℝ) - 2 * c.Q - c.Delta - 2) ≤ (n : ℝ) := by
    have h1 : (c.U : ℝ) - 2 * c.Q - c.Delta - 2 ≤ (n : ℝ) / c.p1 := by linarith
    rw [le_div_iff₀ hp1] at h1
    linarith
  have hkey : T_lo * (c.p1 * c.U - (2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1)) ≤
      σ₂ - σ₁ := by
    have h2 : c.p1 * c.U - (2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1) ≤
        (n : ℝ) - c.Delta - 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hTlo.le
    linarith
  refine ⟨hkey, ?_⟩
  rw [TloStar_eq]
  unfold Uprime
  have h4 := mul_le_mul_of_nonneg_left
    (show c.p1 * c.U - (c.R : ℝ) * c.Q ≤
      c.p1 * c.U - (2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1) by linarith) hTlo.le
  linarith

/-- **Lemma 20.2(b), lower half, at level `k + 1` of Lemma 11.7:** the dwell period of the
simulated big cell is at least `T_•^{k+1}` of `Sec11` (eq. (11.5)). -/
theorem lemma_11_7_dwell_lb_level (p : Gacs.Sec11.Params) (c : ProgramConfig) (tLo₁ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = Uprime c) (hRp : p.R = (c.R : ℝ)) (hQp : p.Q k = (c.Q : ℝ))
    {n : ℕ} (P : STPath c.B n) {σ₁ σ₂ : ℝ} (hTlo : 0 < p.T_lo tLo₁ k)
    (hσ₁ : P.time 0 = σ₁) (hσ₂ : P.time (Fin.last n) = σ₂)
    (ageAt : Fin (n + 1) → ℕ)
    (hNoPar : P.parentalCount = 0)
    (hNonSteep : P.nonSteepCount ≤ c.Delta + 1)
    (hHoriz_le : P.horizontalCount ≤ c.Delta)
    (hVertDur : ∀ i : Fin n, P.link i = .vertical false →
      p.T_lo tLo₁ k ≤ P.time i.succ - P.time i.castSucc)
    (hPar_nonpos : ∀ i : Fin n, P.link i = .parental →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0)
    (hHoriz_step : ∀ i : Fin n, P.link i = .horizontal →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        (n : ℝ) / c.p1 + 2)
    (hProg : (c.U : ℝ) - 2 * (c.Q : ℝ) ≤ (STPath.ageProgress c.U ageAt : ℝ))
    (hR : 2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1 ≤ (c.R : ℝ) * c.Q) :
    p.T_lo tLo₁ (k + 1) ≤ σ₂ - σ₁ := by
  rw [TloStar_eq_sec11 p c tLo₁ hk hU' hRp hQp]
  exact (lemma_20_2_part3_dwell_lb P hTlo hσ₁ hσ₂ ageAt hNoPar hNonSteep hHoriz_le hVertDur
    hPar_nonpos hHoriz_step hVert_step hVert_pos_card hProg hR).2

/-- **Lemma 20.2, part 4 — what the paper's route actually yields (p. 197):**
Inverting Lemma 16.4(c) via Corollary 16.5, with age progress at most `U + 2Q` along the
trace-back path from `σ₂` to `σ₁`, gives only `σ₂ - σ₁ ≤ 4(U + 8Q) p₁ T^•`. -/
theorem lemma_20_2_part4_paper_route (c : ProgramConfig) {T_lo T_hi σ₁ σ₂ prog : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi)
    (hLower : (σ₂ - σ₁) / (4 * c.p1 * T_hi) - 6 * (c.Q : ℝ) ≤ prog)
    (hUpper : prog ≤ (σ₂ - σ₁) / (c.p1 * T_lo) + (c.Delta : ℝ) + 3)
    (hProgUB : prog ≤ (c.U : ℝ) + 2 * c.Q) :
    σ₂ - σ₁ ≤ 4 * ((c.U : ℝ) + 8 * c.Q) * (c.p1 * T_hi) := by
  have h := (corollary_16_5_progress c hTlo hThi hLower hUpper).2
  have h2 : 4 * (prog + 6 * (c.Q : ℝ)) * (c.p1 * T_hi) ≤
      4 * ((c.U : ℝ) + 8 * c.Q) * (c.p1 * T_hi) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_pos (p1_pos c) hThi).le
  linarith

/-- **Erratum (Lemma 20.2(b) upper half, p. 197, lines 8823–8825):**
For EVERY configuration and every admissible age progress `prog ≥ U - 2Q`, the upper bound
`4(prog + 6Q) p₁ T^•` obtainable from Corollary 16.5 strictly exceeds `T^•* = T^• U'(1 + RQ/U')`
(because `RQ ≤ U < 3 p₁ U`). Hence "finished similarly to part 3" cannot establish
`σ₂ - σ₁ ≤ T^•*` (Condition 10.16(b)) from Lemma 16.4: the factor `4` in Lemma 16.4(c) is fatal. -/
theorem erratum_20_2_part4_factor4 (c : ProgramConfig) {T_hi prog : ℝ} (hThi : 0 < T_hi)
    (hprog : (c.U : ℝ) - 2 * c.Q ≤ prog) :
    ThiStar c T_hi < 4 * (prog + 6 * (c.Q : ℝ)) * (c.p1 * T_hi) := by
  rw [ThiStar_eq]
  unfold Uprime
  have hp1 := p1_ge_20 c
  have hRQ : (c.R : ℝ) * c.Q ≤ c.U := by exact_mod_cast RQ_le_U c
  have hU : (0 : ℝ) < c.U := by exact_mod_cast U_pos c
  have hQ : (0 : ℝ) ≤ c.Q := Nat.cast_nonneg _
  have hA : ((c.U : ℝ) - 2 * c.Q) * c.p1 ≤ prog * c.p1 :=
    mul_le_mul_of_nonneg_right hprog (by linarith)
  have hB : 20 * (c.U : ℝ) ≤ c.p1 * c.U := mul_le_mul_of_nonneg_right hp1 hU.le
  have hC : 0 ≤ c.p1 * (c.Q : ℝ) := mul_nonneg (by linarith) hQ
  have h1 : c.p1 * c.U + (c.R : ℝ) * c.Q < 4 * (prog + 6 * (c.Q : ℝ)) * c.p1 := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hThi
  linarith

/-- The same erratum stated at the `Sec11` level: `T^{•,k+1}` (eq. (11.5)) is strictly below every
bound derivable from Corollary 16.5, so Lemma 11.7(a)'s dwell upper bound is not established. -/
theorem erratum_11_7_Thi_succ_unreachable (p : Gacs.Sec11.Params) (c : ProgramConfig) (tHi₁ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hU' : p.U' k = Uprime c) (hRp : p.R = (c.R : ℝ))
    (hQp : p.Q k = (c.Q : ℝ)) (hThi : 0 < p.T_hi tHi₁ k) {prog : ℝ}
    (hprog : (c.U : ℝ) - 2 * c.Q ≤ prog) :
    p.T_hi tHi₁ (k + 1) < 4 * (prog + 6 * (c.Q : ℝ)) * (c.p1 * p.T_hi tHi₁ k) := by
  rw [ThiStar_eq_sec11 p c tHi₁ hk hU' hRp hQp]
  exact erratum_20_2_part4_factor4 c hThi hprog

/-- **Repaired Lemma 20.2, part 4:** with a SHARP progress lower bound
`prog ≥ (σ₂ - σ₁)/(p₁ T^•) - c₀ Q` (factor `1` instead of Lemma 16.4(c)'s `1/4`), progress
`≤ U + 2Q`, and `(2 + c₀) p₁ ≤ R`, the dwell period satisfies `σ₂ - σ₁ ≤ T^•*`. -/
theorem lemma_20_2_part4_repaired (c : ProgramConfig) {T_hi σ₁ σ₂ prog c₀ : ℝ}
    (hThi : 0 < T_hi)
    (hLowerSharp : (σ₂ - σ₁) / (c.p1 * T_hi) - c₀ * c.Q ≤ prog)
    (hProgUB : prog ≤ (c.U : ℝ) + 2 * c.Q)
    (hR : (2 + c₀) * c.p1 ≤ (c.R : ℝ)) :
    σ₂ - σ₁ ≤ ThiStar c T_hi := by
  have hden : 0 < c.p1 * T_hi := mul_pos (p1_pos c) hThi
  have h1 : (σ₂ - σ₁) / (c.p1 * T_hi) ≤ (c.U : ℝ) + (2 + c₀) * c.Q := by linarith
  rw [div_le_iff₀ hden] at h1
  rw [ThiStar_eq]
  unfold Uprime
  have hQ : (0 : ℝ) ≤ c.Q := Nat.cast_nonneg _
  have h2 : (2 + c₀) * c.p1 * c.Q ≤ (c.R : ℝ) * c.Q := mul_le_mul_of_nonneg_right hR hQ
  have h3 := mul_le_mul_of_nonneg_right h2 hThi.le
  linarith

/-! ### Lemma 20.2(a): error budget of a single island (part 2) -/

/-- **Lemma 20.2, part 2 (p. 196):** an island causes at most `2` errors where it occurs and at
most `2` more where `Move-mail` carries the corrupted segment; the colony code corrects `4`
errors, so the encoded big-cell state is decoded verbatim. -/
theorem lemma_20_2_island_decodes {UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : Gacs.Sec19.BurstECC UtilMsg Sym N_util)
    (C_pkt : Gacs.Sec19.BurstECC PktMsg Sym N_pkt)
    (ht_u : 4 ≤ C_util.t) (ht_p : 4 ≤ C_pkt.t)
    {ut : UtilMsg} (hne : ut ≠ C_util.vac) (pl : Fin P_star → PktMsg)
    {tr : Gacs.Sec19.ColonyEncodedTracks Sym N_util N_pkt P_star}
    {eu_occ eu_dest : ℕ} {ep_occ ep_dest : Fin P_star → ℕ}
    (hu_occ : eu_occ ≤ 2) (hu_dest : eu_dest ≤ 2)
    (hp_occ : ∀ i, ep_occ i ≤ 2) (hp_dest : ∀ i, ep_dest i ≤ 2)
    (hdu : Gacs.Sec19.symDist tr.util (C_util.enc ut) ≤ eu_occ + eu_dest)
    (hdp : ∀ i, Gacs.Sec19.symDist (tr.payload i) (C_pkt.enc (pl i)) ≤ ep_occ i + ep_dest i) :
    Gacs.Sec19.decodeColony C_util C_pkt 4 tr = some (ut, pl) :=
  Gacs.Sec19.decodeColony_stable_under_bounded_errors C_util C_pkt ht_u ht_p hne pl
    (by omega) (fun i => by have := hdp i; have := hp_occ i; have := hp_dest i; omega)

/-! ### Lemma 20.2(c) and §20.3: coin-bias recursion `ε'_{k+1} = ε'_k + ε''_k` -/

/-- **Lemma 20.2(c) core (pp. 197, 204):** if outside the damage event `D` the big-cell coin
`Rand*` equals the base-cell coin `X` (`A ⊆ X ∪ D`, `X ⊆ A ∪ D`), `|P(X) - 1/2| ≤ ε'` and
`P(D) ≤ ε''`, then `|P(A) - 1/2| ≤ ε' + ε''`. -/
theorem lemma_20_2_c_coin_bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A X D : Set Ω} (hAX : A ⊆ X ∪ D) (hXA : X ⊆ A ∪ D) {ε' ε'' : ℝ}
    (hX_hi : (μ X).toReal ≤ 1 / 2 + ε') (hX_lo : 1 / 2 - ε' ≤ (μ X).toReal)
    (hD : (μ D).toReal ≤ ε'') :
    1 / 2 - (ε' + ε'') ≤ (μ A).toReal ∧ (μ A).toReal ≤ 1 / 2 + (ε' + ε'') := by
  have hsum : ∀ S T : Set Ω, (μ (S ∪ T)).toReal ≤ (μ S).toReal + (μ T).toReal := by
    intro S T
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_union_le S T)
  have hmono : ∀ S T : Set Ω, S ⊆ T → (μ S).toReal ≤ (μ T).toReal :=
    fun S T h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)
  have h1 := (hmono _ _ hAX).trans (hsum X D)
  have h2 := (hmono _ _ hXA).trans (hsum A D)
  constructor <;> linarith

/-- `ε'_{k+1} = ε'_k + ε''_k` for `k ≥ 1` (eq. (11.8)). -/
theorem eps'_succ (p : Gacs.Sec11.Params) (ε ε'₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    p.eps' ε ε'₁ (k + 1) = p.eps' ε ε'₁ k + p.eps'' ε k := by
  unfold Gacs.Sec11.Params.eps'
  rw [Finset.sum_Ico_succ_top hk]
  ring

/-- **§20.3 (p. 204):** the level-`(k+1)` coin bias is within `ε'_{k+1}` of `1/2`. -/
theorem lemma_20_2_c_level (p : Gacs.Sec11.Params) {ε ε'₁ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {A X D : Set Ω}
    (hAX : A ⊆ X ∪ D) (hXA : X ⊆ A ∪ D)
    (hX_hi : (μ X).toReal ≤ 1 / 2 + p.eps' ε ε'₁ k)
    (hX_lo : 1 / 2 - p.eps' ε ε'₁ k ≤ (μ X).toReal)
    (hD : (μ D).toReal ≤ p.eps'' ε k) :
    1 / 2 - p.eps' ε ε'₁ (k + 1) ≤ (μ A).toReal ∧
      (μ A).toReal ≤ 1 / 2 + p.eps' ε ε'₁ (k + 1) := by
  rw [eps'_succ p ε ε'₁ hk]
  exact lemma_20_2_c_coin_bias μ hAX hXA hX_hi hX_lo hD

/-! ### Healing wake (eq. (20.1)) and Lemma 20.6 timing -/

/-- Length `4 τ₂` of the healing wake `[a₀, a₁) × (u₀, u₀ + 4τ₂]` of an island (eq. (20.1)). -/
def healingWakeLen (c : ProgramConfig) (T_hi : ℝ) : ℝ := 4 * c.tau T_hi .decay

/-- **Erratum (eq. (20.1), p. 198):** at `Δ = 5`, `λ = 1` the healing wake is SHORTER than the
healing horizon of Lemma 17.2: `4 τ₂ = 444 T^• < 456 T^• = heal-t`, even before adding the island
duration `u₁ - u₀`. So Lemma 20.6's hypothesis "outside every healing wake" does not guarantee
that Lemma 17.2's healing has completed. -/
theorem erratum_20_1_healing_wake_short (c : ProgramConfig) (hΔ : c.Delta = 5) (hlam : c.lam = 1)
    {T_hi : ℝ} (hThi : 0 < T_hi) : healingWakeLen c T_hi < healT c T_hi := by
  have hhs : c.healSpan = 11 := by unfold ProgramConfig.healSpan; omega
  have hp0 : c.p0 = 5 := by unfold ProgramConfig.p0; rw [hlam]; norm_num
  have hp1 : c.p1 = 20 := by unfold ProgramConfig.p1; rw [hlam, hp0]; norm_num
  have hp2 : c.p2 = 110 := by unfold ProgramConfig.p2; rw [hhs, hlam, hp0]; norm_num
  unfold healingWakeLen healT purgeT ProgramConfig.tau ProgramConfig.delayConst
  dsimp only
  rw [hp0, hp1, hp2, hΔ]
  push_cast
  linarith

/-- **Repaired healing wake:** for EVERY configuration, `heal-t + island-size · T^• ≤ 5 τ₂`, so the
wake `(u₀, u₀ + 5τ₂]` covers the full healing horizon `u₁ + heal-t` of Lemma 17.2. -/
theorem healing_wake_repaired (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    healT c T_hi + islandSize * T_hi ≤ 5 * c.tau T_hi .decay := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hΔ : (0 : ℝ) ≤ c.Delta := Nat.cast_nonneg _
  have hh : (c.healSpan : ℝ) = 2 * c.Delta + 1 := by
    have : c.healSpan = 2 * c.Delta + 1 := rfl
    exact_mod_cast this
  have hY : c.p0 ≤ c.lam * c.p0 := le_mul_of_one_le_left (by linarith) hlam
  have hp1 : c.p1 = 4 * (c.lam * c.p0) := by unfold ProgramConfig.p1; ring
  have hp2 : c.p2 = 2 * (2 * (c.Delta : ℝ) + 1) * (c.lam * c.p0) := by
    unfold ProgramConfig.p2; rw [hh]; ring
  have key : ((c.Delta : ℝ) + 1) * (c.p0 + 1) + 4 * c.Delta * (4 * (c.lam * c.p0) + 1) + 5 / 2 ≤
      5 * (2 * (2 * (c.Delta : ℝ) + 1) * (c.lam * c.p0) + 1) := by
    have h1 := mul_nonneg hΔ (sub_nonneg.mpr hY)
    have h2 := mul_nonneg hΔ (sub_nonneg.mpr hp0)
    nlinarith
  unfold healT purgeT islandSize ProgramConfig.tau ProgramConfig.delayConst
  dsimp only
  rw [hp1, hp2]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right key hThi.le]

/-- **Lemma 20.6 timing (p. 200, lines 8946–8947):** `destr-t · Q` is smaller than the minimal
time `compute-start · p₁ T_•` needed for a colony to reach `compute-start`, provided
`10 heal-span + 1 ≤ K R P*`. -/
theorem lemma_20_6_destr_lt_computeStart (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo)
    (hKRP : 10 * c.healSpan + 1 ≤ c.K * c.R * c.P_star) :
    destrT c T_hi * (c.Q : ℝ) < (c.computeStart : ℝ) * c.p1 * T_lo := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam1 : 1 ≤ c.lam := c.hlam_ge
  have hlam2 : c.lam < 2 := c.hlam_lt
  have hp1 := p1_ge_20 c
  have hp2_eq : c.p2 = (c.healSpan : ℝ) / 2 * c.p1 := by
    unfold ProgramConfig.p2 ProgramConfig.p1; ring
  have hh : (3 : ℝ) ≤ c.healSpan := by exact_mod_cast c.healSpan_ge_three
  have hQ : (0 : ℝ) < c.Q := by have := c.hQ; exact_mod_cast (by omega : 0 < c.Q)
  have hKRP' : 10 * (c.healSpan : ℝ) + 1 ≤ (c.K : ℝ) * c.R * c.P_star := by exact_mod_cast hKRP
  have hcs : (c.computeStart : ℝ) = (c.K : ℝ) * c.R * c.P_star * c.Q := by
    unfold ProgramConfig.computeStart; push_cast; ring
  have hp2_nn : 0 ≤ c.p2 := by rw [hp2_eq]; positivity
  have hhp : 0 < 5 * (c.healSpan : ℝ) * c.p1 := by positivity
  have hcoef : 10 * (c.p2 + 1) * c.lam < (c.K : ℝ) * c.R * c.P_star * c.p1 := by
    rw [hp2_eq]
    have a1 := mul_lt_mul_of_pos_left hlam2 hhp
    have a2 := mul_le_mul_of_nonneg_right hKRP' (by linarith : (0 : ℝ) ≤ c.p1)
    nlinarith
  unfold destrT ProgramConfig.tau ProgramConfig.delayConst
  dsimp only
  rw [hcs]
  have hstep1 : 10 * ((c.p2 + 1) * T_hi) * c.Q ≤ 10 * (c.p2 + 1) * c.Q * (c.lam * T_lo) := by
    have hnn : 0 ≤ 10 * (c.p2 + 1) * (c.Q : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hRatio hnn
    linarith
  have hstep2 := mul_lt_mul_of_pos_right hcoef (mul_pos hQ hTlo)
  nlinarith

/-! ### Lemma 20.7: existence of a simultaneously safe retrieval time -/

/-- **Lemma 20.7 core (pp. 200–202):** if the retrieval window `J₁ = (a₁, b₁]` has length
`≥ 1.5 K R P* Q T_•` (eq. (19.7)) and the unsafe ages of the two neighbors meet `J₁` in at most
`4` intervals (at most two dwell periods per neighbor), each of length `≤ 1.5 R P* Q T^•`
(`Sec19.unsafe_time_ub_19_7`), then for `K ≥ 8` there is a time in `J₁` that is safe for both
neighbors, at which `Retrieve` succeeds. -/
theorem lemma_20_7_retrieval_time_exists (c : ProgramConfig) {T_lo T_hi a₁ b₁ : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) (hK : 8 ≤ c.K)
    (hJ1 : (3 / 2 : ℝ) * c.K * c.R * c.P_star * c.Q * T_lo ≤ b₁ - a₁)
    (lo hi : Fin 4 → ℝ)
    (hunsafe : ∀ i, max 0 (hi i - lo i) ≤ (3 / 2 : ℝ) * c.R * c.P_star * c.Q * T_hi) :
    ∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ ∀ i, t < lo i ∨ hi i < t := by
  apply Gacs.Sec19.exists_simultaneous_safe_time lo hi
  have hsum : ∑ i : Fin 4, max 0 (hi i - lo i) ≤
      4 * ((3 / 2 : ℝ) * c.R * c.P_star * c.Q * T_hi) := by
    calc ∑ i : Fin 4, max 0 (hi i - lo i)
        ≤ ∑ _i : Fin 4, ((3 / 2 : ℝ) * c.R * c.P_star * c.Q * T_hi) :=
          Finset.sum_le_sum fun i _ => hunsafe i
      _ = 4 * ((3 / 2 : ℝ) * c.R * c.P_star * c.Q * T_hi) := by simp
  have hRPQ : (0 : ℝ) < c.R * c.P_star * c.Q := by
    have : 0 < c.R * c.P_star * c.Q :=
      Nat.mul_pos (Nat.mul_pos c.hR c.hP) (by have := c.hQ; omega)
    exact_mod_cast this
  have h1 : T_hi < 2 * T_lo := by
    have := mul_lt_mul_of_pos_right c.hlam_lt hTlo
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 hRPQ
  have hK' : (8 : ℝ) ≤ c.K := by exact_mod_cast hK
  have h3 := mul_le_mul_of_nonneg_right hK' (mul_pos hRPQ hTlo).le
  nlinarith

end Gacs.Sec20
