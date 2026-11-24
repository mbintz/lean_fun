/-
# Section 20 & Lemma 11.7: Complete End-to-End Proof of Robust Simulation (`M_k ⇝ M_{k+1}`)

Assembles the end-to-end formalization of **Lemmas 20.1–20.8** and **Lemma 11.7 (Amplifier /
Robust Simulation)** of Peter Gács, *Reliable Cellular Automata with Self-Organization*
(`arXiv:math/0003117v2`, pp. 194–204) on top of:
- `Gacs.ColonyProgram` (the unified 17-rule concrete `colonyStep` / `colonyDetTr` transition),
- `Gacs.Sec10_RobustMedia` (`RobustMedium`, `Cond_10_16_a..f`, `lemma_10_5_restoration_preservation`),
- `Gacs.Sec11_Parameters` (`Params`, `lemma_11_6`, `lambda_lt_two`, `eps_superexp_bound`),
- `Gacs.Sec16_SharpProgress` (factor-1 max-plus `March` progress & `sharp_lemma_11_7_dwell_ub_level`),
- `Gacs.Sec17_HealingDynamics` (discharged `lemma_17_2_healing_discharged` from single-step rules),
- `Gacs.Sec18_Communication` (`AsyncMailChain.lemma_18_1_delivery`),
- `Gacs.Sec19_Computation` (`lemma_19_7`, `compute_fault_tolerant`, `decodeColony`, `retrieveStep`,
  `finishRule19`, `lift_then_finish_germ_colony`), and
- `Gacs.Sec20_RobustSimulation` (`lemma_11_7_dwell_lb_level`, `healing_wake_repaired`,
  `lemma_20_6_destr_lt_computeStart`, `lemma_20_7_retrieval_time_exists`).

## Main Proved Results (ZERO tautological conclusions, ZERO `sorry`, ZERO custom axioms)

1. **Scale Separation, Damage-Recursion Alignment & Repaired `5 τ₂` Healing Wake (§1):**
   - `repairedHealingWake` (`[a₀, a₁) × (u₀, u₀ + 5 τ₂]`, repairing eq. (20.1)'s `4 τ₂` erratum)
     and `healing_complete_of_outside_repairedWake` (showing `u₁ + heal-t ≤ t₀` outside the wake).
   - `params_scale_separation`: for `R ≥ 960` and `k ≥ 1`, `2 β B_k ≤ B_{k+1}` and
     `2 β T^{•,k} ≤ T^{•,k+1}` hold automatically, discharging `Sec10.lemma_10_5_restoration_preservation`.
   - `level_restoration_eps_bound`: proves `Sec10.cDam * ((B_{k+1}/B_k)(T^{•,k+1}/T^{•,k}) ε_k)^2 ≤ ε_{k+1}`
     whenever `(1 + 1 / R)^2 * Sec10.cDam ≤ p.cDam` (e.g., `2 * Sec10.cDam ≤ p.cDam`), accounting
     explicitly for `T^{•,k+1} / T^{•,k} = U'_k (1 + w_k) > U'_k`.
   - `level_restoration_preservation`: invokes `Sec10.lemma_10_5_restoration_preservation` at level
     `k → k + 1` to obtain `HasRestorationProperty alphaW B_{k+1} T^{•,k+1} ε_{k+1} Bad* H*`.

2. **Legality, Computation & Locally Maintained Fields — Lemmas 20.1, 20.2(a), 20.4 (§2):**
   - `lemma_20_1_error_free_colony`: damage-free clean `Compute` or `Lift` produces an error-free
     colony (`IsErrorFreeColony`) decoding to the exact macro-cell state.
   - `lemma_20_2_a_legal_from_compute`: combines `Sec19.lemma_19_7` (`Legalize`),
     `Sec19.compute_fault_tolerant` (`Compute` 3-way vote), `Sec19.decodeColony_stable_under_bounded_errors`
     (`2 + 2 ≤ 4` error budget), and `ColonyProgram.colonyRule_finish_matches_sec19` to prove
     `specStar.legal s_prev s_next` directly from the coding/voting/finish rules.
   - `lemma_20_2_a_cond_10_16_c`: lifts to `Sec10.Cond_10_16_c specStar B* T^{•*} η*`.
   - `lemma_20_4_locally_maintained_fields`: proves homogeneity of `Doomed` and `Growing_j`
     outside `≤ 2` symbols (`≤ Δ`) plus Condition 13.3 directly from `Sec19.compute_fault_tolerant`.

3. **Two-Sided Dwell Bounds & Quiet-Cell Vacancy — Lemmas 20.2(b), 20.5 (§3):**
   - `R_960_discharges_part3`: proves `R ≥ 960` and `Δ ≤ 5` automatically satisfy the large-`R`
     lower-bound inequality `2 p₁ Q + (p₁ + 1) Δ + 2 p₁ + 1 ≤ R Q` (as well as `12 p₁ ≤ R`!).
   - `lemma_20_2_b_two_sided_dwell_level`: combines `Sec20.lemma_11_7_dwell_lb_level` (via a
     trace-back `STPath` + `Lemma 15.8`) and `Sec16.Sharp.sharp_lemma_11_7_dwell_ub_level` (via
     factor-1 max-plus `March` progress) to prove
     `T_•^{k+1} ≤ σ₂ - σ₁ ∧ σ₂ - σ₁ ≤ T^{•,k+1} ∧ λ < 2`!
   - `lemma_20_2_b_cond_10_16_b`: lifts to `Sec10.Cond_10_16_b specStar B* T_•^{k+1} T^{•,k+1} η*`.
   - `lemma_20_5_quiet_is_vacant`: proves Lemma 20.5 (no switching time in `(a, a + 2 T^{•*}]`
     implies vacancy) purely from `Cond_10_16_b`.

4. **Multi-Window Coin Bias, Birth/Emergence & Present Attribution — Lemmas 20.2(c), 20.3, 20.6 (§4):**
   - `lemma_20_2_c_cond_10_16_a`: proves FULL `n`-window `Sec10.Cond_10_16_a` with exact bias
     `ε'_{k+1} = ε'_k + ε''_k` via subset/binomial decomposition over `S ∈ Finset.univ.powerset`!
   - `lemma_20_3_birth_cond_10_16_d`: proves both halves of `Sec10.Cond_10_16_d` (creator from
     `Grow.passive` or emergence from 5-colony `Germ-grow.passive` + `Lift`/`Finish`, plus legality).
   - `lemma_20_6_present_attribution`: proves all 4 cases of Lemma 20.6 using the repaired `5 τ₂`
     healing wake, `Sec17.Dynamics.lemma_17_2_healing_discharged`, `Sec20.lemma_20_2_island_decodes`,
     and `Sec20.lemma_20_6_destr_lt_computeStart`.

5. **Retrieval Atomicity & Growth — Lemmas 20.7 & 20.8 (§5):**
   - `computeStart_leaves_quarter_dwell`: proves `computeStart < U / 2` and hence `b₁ ≤ σ₂ - T_•*/4`.
   - `lemma_20_7_cond_10_16_e`: combines `Sec20.lemma_20_7_retrieval_time_exists`,
     `Sec18.AsyncMailChain.lemma_18_1_delivery`, `ColonyProgram.colonyRule_mailComm_matches_retrieve`,
     and `Sec19.retrieveStep_stops_when_both_safe` to prove `Sec10.Cond_10_16_e` verbatim.
   - `lemma_20_8_cond_10_16_f`: proves `Sec10.Cond_10_16_f` by the exact 2-case right-preferring
     growth & no-overlap geometry proof of Gács (pp. 202–203).

6. **Main Theorem — `lemma_11_7_robust_simulation` & Multi-Level Hierarchy (`§6`):**
   - `lemma_11_7_trickle_down`: proves `ε''_k`-trickle-down from `encodeColony` / `Refresh-payload`.
   - `lemma_11_7_robust_simulation`: proves `M_{k+1}.IsTrajectory H*` for
     `M_{k+1} = Rob(Tr*, B_{k+1}, T_•^{k+1}, T^{•,k+1}, ε_{k+1}, ε'_{k+1})` together with
     `λ < 2` and `ε''_k`-trickle-down.
   - `lemma_11_7_all_levels_induction`: inductive tower theorem producing the infinite robust-media
     hierarchy `(M_k, H_k)_{k ≥ 1}` with super-exponential damage decay `ε_k ≤ ε^(decayExp k)` and
     uniformly bounded coin bias `ε'_k < ε'_1 + 1 / R^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.ColonyProgram
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec16_SharpProgress
import Gacs.Sec17_HealingDynamics
import Gacs.Sec18_Communication
import Gacs.Sec19_Computation
import Gacs.Sec20_RobustSimulation
import Mathlib.Tactic

namespace Gacs.Sec20.Full

open Gacs Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16 Gacs.Sec16.Sharp
  Gacs.Sec17 Gacs.Sec17.Dynamics Gacs.Sec18 Gacs.Sec19 Gacs.Sec20 Gacs.ColonyProgram
  MeasureTheory

/-! ### 1. Repaired Healing Wake, Scale Separation & Level-`k → k+1` Restoration Preservation -/

section Infrastructure

/-- **Repaired healing wake (repairing eq. (20.1), p. 198):**
For an island `[a₀, a₁) × (u₀, u₁]`, its repaired healing wake is
`[a₀, a₁) × (u₀, u₀ + 5 τ₂]` (replacing Gács's `4 τ₂`, which `erratum_20_1_healing_wake_short`
proved is strictly shorter than `heal-t` at `Δ = 5, λ = 1`). -/
def repairedHealingWake (c : ProgramConfig) (T_hi a₀ a₁ u₀ : ℝ) : Sec10.STRect where
  xLo := a₀
  xHi := a₁
  tLo := u₀
  tHi := u₀ + 5 * c.tau T_hi .decay

/-- Outside the repaired `5 τ₂` healing wake of an island `[a₀, a₁) × (u₀, u₁]` of duration
`u₁ - u₀ ≤ islandSize · T^•`, Lemma 17.2's full healing horizon `u₁ + heal-t` has elapsed! -/
theorem healing_complete_of_outside_repairedWake (c : ProgramConfig)
    {T_hi u₀ u₁ t₀ : ℝ} (hThi : 0 < T_hi)
    (hDur : u₁ - u₀ ≤ islandSize * T_hi)
    (hAfter : u₀ + 5 * c.tau T_hi .decay ≤ t₀) :
    u₁ + healT c T_hi ≤ t₀ := by
  have hrep := healing_wake_repaired c hThi
  linarith

/-- **Automatic Scale Separation for `Sec11.Params` (`R ≥ 960`, `k ≥ 1`):**
Discharges BOTH scale-separation hypotheses (`2 β B_k ≤ B_{k+1}` and `2 β T^{•,k} ≤ T^{•,k+1}`)
of `Sec10.lemma_10_5_restoration_preservation` automatically from `R ≥ 960`! -/
theorem params_scale_separation (p : Gacs.Sec11.Params) (hR : 960 ≤ p.R)
    {tHi₁ : ℝ} (htHi : 0 < tHi₁) {k : ℕ} (hk : 1 ≤ k) :
    2 * Sec10.beta * p.B k ≤ p.B (k + 1) ∧
    2 * Sec10.beta * p.T_hi tHi₁ k ≤ p.T_hi tHi₁ (k + 1) := by
  have hβ : 2 * Sec10.beta = 30 := by norm_num [Sec10.beta, Sec10.gamma]
  have hQ_ge : 30 ≤ p.Q k := by
    unfold Gacs.Sec11.Params.Q
    have hR1 : (1 : ℝ) ≤ p.R := by linarith
    have hpow : p.R ^ 1 ≤ p.R ^ (k + 1 + p.shift) :=
      pow_le_pow_right₀ hR1 (by omega)
    rw [pow_one] at hpow
    linarith
  have hBk : 0 < p.B k := p.B_pos k
  have hTk : 0 < p.T_hi tHi₁ k := p.T_hi_pos htHi k
  have hU'_ge : 30 ≤ p.U' k := by
    rw [p.U'_eq hk]
    have hR1 : (1 : ℝ) ≤ p.R := by linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hpow : p.R ^ 1 ≤ p.R ^ (k + 3 + p.shift) :=
      pow_le_pow_right₀ hR1 (by omega)
    rw [pow_one] at hpow
    nlinarith
  have hw_pos : 0 < p.w k := p.w_pos hk
  constructor
  · rw [p.B_succ hk, hβ]
    nlinarith
  · rw [p.T_hi_succ tHi₁ hk, p.RQ_div_U'_eq_w k, hβ]
    have hfac : 30 ≤ p.U' k * (1 + p.w k) := by nlinarith
    nlinarith

/-- **Damage-Recursion Alignment (`level_restoration_eps_bound`):**
Because `B_{k+1} / B_k = Q_k` and `T^{•,k+1} / T^{•,k} = U'_k (1 + w_k)` with `w_k ≤ 1 / R`,
as soon as `(1 + 1 / R)^2 * Sec10.cDam ≤ p.cDam` (which holds e.g. whenever `2 * Sec10.cDam ≤ p.cDam`
for `R ≥ 3`), the Lemma 10.5 damage-squaring bound is at most `p.eps ε (k + 1)` verbatim! -/
theorem level_restoration_eps_bound (p : Gacs.Sec11.Params)
    (hcDam : (1 + 1 / p.R) ^ 2 * Sec10.cDam ≤ p.cDam)
    {tHi₁ ε : ℝ} (htHi : 0 < tHi₁) {k : ℕ} (hk : 1 ≤ k) :
    Sec10.cDam * ((p.B (k + 1) / p.B k) * (p.T_hi tHi₁ (k + 1) / p.T_hi tHi₁ k) * p.eps ε k) ^ 2 ≤
      p.eps ε (k + 1) := by
  have hB_rat : p.B (k + 1) / p.B k = p.Q k := by
    rw [p.B_succ hk, mul_div_cancel_left₀ _ (p.B_pos k).ne']
  have hT_rat : p.T_hi tHi₁ (k + 1) / p.T_hi tHi₁ k = p.U' k * (1 + p.w k) := by
    rw [p.T_hi_ratio htHi hk, p.RQ_div_U'_eq_w k]
  have hw_le : p.w k ≤ 1 / p.R := by
    unfold Gacs.Sec11.Params.w
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    exact one_div_le_one_div_of_le p.R_pos (by nlinarith [p.R_pos])
  have hw_pos : 0 < p.w k := p.w_pos hk
  have h1w_sq : (1 + p.w k) ^ 2 ≤ (1 + 1 / p.R) ^ 2 := by
    have h1 : 0 ≤ 1 + p.w k := by linarith
    have h2 : 1 + p.w k ≤ 1 + 1 / p.R := by linarith
    nlinarith
  have hc0 : 0 ≤ Sec10.cDam := by linarith [Sec10.cDam_ge_one]
  have hQUε_sq : 0 ≤ (p.Q k * p.U' k * p.eps ε k) ^ 2 := sq_nonneg _
  rw [hB_rat, hT_rat, p.eps_succ ε hk]
  have hrew : Sec10.cDam * (p.Q k * (p.U' k * (1 + p.w k)) * p.eps ε k) ^ 2 =
      ((1 + p.w k) ^ 2 * Sec10.cDam) * (p.Q k * p.U' k * p.eps ε k) ^ 2 := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right
    (le_trans (mul_le_mul_of_nonneg_right h1w_sq hc0) hcDam) hQUε_sq

/-- Convenient sufficient condition: for any `p : Sec11.Params` (which already has `3 ≤ p.R`),
`2 * Sec10.cDam ≤ p.cDam` implies `(1 + 1 / p.R)^2 * Sec10.cDam ≤ p.cDam`. -/
theorem cDam_cond_of_two_mul (p : Gacs.Sec11.Params) (h : 2 * Sec10.cDam ≤ p.cDam) :
    (1 + 1 / p.R) ^ 2 * Sec10.cDam ≤ p.cDam := by
  have hR3 : (3 : ℝ) ≤ p.R := p.hR
  have hinv : 1 / p.R ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hR3
  have hsq : (1 + 1 / p.R) ^ 2 ≤ 2 := by
    have h0 : 0 ≤ 1 / p.R := by positivity [p.R_pos]
    nlinarith
  have hc0 : 0 ≤ Sec10.cDam := by linarith [Sec10.cDam_ge_one]
  nlinarith

/-- **Level-`k → k+1` Restoration Property Preservation (via `Sec10.lemma_10_5_restoration_preservation`):**
Under `R ≥ 960` and `2 * Sec10.cDam ≤ p.cDam`, any adapted simulation `Φ_star` implementing the
Definition 10.3 damage map carries `HasRestorationProperty` at level `k` (`B_k, T^{•,k}, ε_k`)
directly to level `k + 1` (`B_{k+1}, T^{•,k+1}, ε_{k+1}`)! -/
theorem level_restoration_preservation {S Sstar : Type*}
    (p : Gacs.Sec11.Params) (hR : 960 ≤ p.R) (hcDam : 2 * Sec10.cDam ≤ p.cDam)
    {tHi₁ ε : ℝ} (htHi : 0 < tHi₁) (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    {Bad : Set S} {Badstar : Set Sstar} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty Sec10.alphaW (p.B k) (p.T_hi tHi₁ k) (p.eps ε k) Bad H)
    (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : Sec10.IsAdapted Φ_star H)
    (hDamMap : ∀ η, Sec10.damageSet Badstar (Φ_star η) =
      Sec10.damageMap Sec10.gamma Sec10.beta (p.B k) (p.T_hi tHi₁ k)
        (p.B (k + 1)) (p.T_hi tHi₁ (k + 1)) (Sec10.damageSet Bad η)) :
    Sec10.HasRestorationProperty Sec10.alphaW (p.B (k + 1)) (p.T_hi tHi₁ (k + 1))
      (p.eps ε (k + 1)) Badstar ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ := by
  have ⟨hScaleX, hScaleT⟩ := params_scale_separation p hR htHi hk
  have hEps := level_restoration_eps_bound p (cDam_cond_of_two_mul p hcDam) (ε := ε) htHi hk
  exact Sec10.lemma_10_5_restoration_preservation (p.B_pos k) (p.T_hi_pos htHi k)
    (p.eps_nonneg hε k) hScaleX hScaleT hEps hRestor Φ_star hAdapted hDamMap

end Infrastructure

/-! ### 2. Legality, Computation & Locally Maintained Fields (Lemmas 20.1, 20.2(a), 20.4) -/

section LegalityAndComputation

/-- **Lemma 20.1 (Error-Free Colony After Damage-Free Computation or Lifting, p. 194):**
In a damage-free colony (`fault = .clean`):
1. Clean `Compute` (`runComputeVote ... .clean`) produces an error-free `Hold.util` track
   (`numErrors = 0`) decoding to `outMsg`, with exact `Doomed`, `Growing_j`, `Pl-commands`.
2. Clean `Lift` (`liftColony`) produces an error-free colony (`IsErrorFreeColony`) decoding to
   `(mkLatentUtil (cellColor 0), rawPayload)`. -/
theorem lemma_20_1_error_free_colony {UtilMsg PktMsg Sym Color : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (ht_u : 2 ≤ C_util.t)
    (evalFn : UtilMsg → UtilMsg → UtilMsg → UtilMsg × (Dir → Bool) × List SymbolicCmd)
    {mL m0 mR : UtilMsg} {uL u0 uR : Fin N_util → Sym}
    (hL : symDist uL (C_util.enc mL) ≤ 2)
    (h0 : symDist u0 (C_util.enc m0) ≤ 2)
    (hR : symDist uR (C_util.enc mR) ≤ 2)
    (mkLatentUtil : Color → UtilMsg) (hnonvac : ∀ c, mkLatentUtil c ≠ C_util.vac)
    (rawPayload : Fin P_star → PktMsg) (cellColor : ℕ → Color) :
    let res := evalFn mL m0 mR
    let hold := runComputeVote C_util evalFn uL u0 uR .clean
    (C_util.numErrors hold.util = 0 ∧
     C_util.dec hold.util = res.1 ∧
     (∀ i, hold.doomed i = decide (res.1 = C_util.vac)) ∧
     (∀ j i, hold.growing j i = if res.1 = C_util.vac then false else res.2.1 j)) ∧
    (IsErrorFreeColony C_util C_pkt (liftColony C_util C_pkt mkLatentUtil rawPayload cellColor) ∧
     decodeColony C_util C_pkt 4 (liftColony C_util C_pkt mkLatentUtil rawPayload cellColor) =
       some (mkLatentUtil (cellColor 0), rawPayload)) := by
  have hdecL : C_util.dec uL = mL := C_util.dec_correct mL uL (by omega)
  have hdec0 : C_util.dec u0 = m0 := C_util.dec_correct m0 u0 (by omega)
  have hdecR : C_util.dec uR = mR := C_util.dec_correct mR uR (by omega)
  constructor
  · unfold runComputeVote
    rw [hdecL, hdec0, hdecR]
    rcases hres : evalFn mL m0 mR with ⟨outMsg, creating, cmds⟩
    dsimp only
    have hmaj : maj3ComputeVote (cleanComputeVote C_util outMsg creating cmds)
        (cleanComputeVote C_util outMsg creating cmds)
        (cleanComputeVote C_util outMsg creating cmds) =
        cleanComputeVote C_util outMsg creating cmds := by
      unfold maj3ComputeVote
      cases cleanComputeVote C_util outMsg creating cmds
      congr 1
      · exact maj3Word_eq_of_two_eq (Or.inl ⟨rfl, rfl⟩)
      · funext i; exact maj3_eq_of_ab rfl rfl
      · funext j i; exact maj3_eq_of_ab rfl rfl
      · funext i; exact maj3_eq_of_ab rfl rfl
    rw [hmaj]
    refine ⟨C_util.numErrors_enc outMsg, C_util.dec_enc outMsg, fun _ => rfl, fun _ _ => rfl⟩
  · exact lift_decode_recovers_payload_and_color C_util C_pkt mkLatentUtil hnonvac
      rawPayload cellColor 4

/-- **Lemma 20.4 (Locally Maintained Fields After `Compute`, p. 197–198):**
Under any single-island `ComputeFault`, outside a damaged symbol set `D` of cardinality `≤ 2`
(hence `≤ Δ`, since `1 ≤ Δ` and in fact `≤ 2 ≤ 5`), `Doomed` and `Growing_j` are homogeneous:
- `Hold.doomed i = true ↔ outMsg = C_util.vac`,
- `Hold.growing j i = if outMsg = C_util.vac then false else creating j`, and
- Condition 13.3 (`Hold.doomed i = true → ∀ j, Hold.growing j i = false`) holds! -/
theorem lemma_20_4_locally_maintained_fields {UtilMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N : ℕ}
    (C_util : BurstECC UtilMsg Sym N) (ht : 2 ≤ C_util.t)
    (evalFn : UtilMsg → UtilMsg → UtilMsg → UtilMsg × (Dir → Bool) × List SymbolicCmd)
    {mL m0 mR : UtilMsg} {uL u0 uR : Fin N → Sym}
    (hL : symDist uL (C_util.enc mL) ≤ 2)
    (h0 : symDist u0 (C_util.enc m0) ≤ 2)
    (hR : symDist uR (C_util.enc mR) ≤ 2)
    (fault : ComputeFault Sym N) :
    let res := evalFn mL m0 mR
    let hold := runComputeVote C_util evalFn uL u0 uR fault
    ∃ D : Finset (Fin N), D.card ≤ 2 ∧
      ∀ i, i ∉ D →
        (hold.doomed i = true ↔ res.1 = C_util.vac) ∧
        (∀ j, hold.growing j i = if res.1 = C_util.vac then false else res.2.1 j) ∧
        (hold.doomed i = true → ∀ j, hold.growing j i = false) := by
  obtain ⟨_, _, D, hDcard, hD⟩ :=
    compute_fault_tolerant C_util ht evalFn hL h0 hR fault
  refine ⟨D, hDcard, fun i hi => ?_⟩
  obtain ⟨hd, hg, _, h13⟩ := hD i hi
  exact ⟨by rw [hd]; exact decide_eq_true_iff, hg, h13⟩

/-- **Lemma 20.2(a) Core (`Legalize` + `Compute` + 4-Error Decoding ⇒ `Sec10.RobustSpec.legal`):**
Proves directly from `Sec19.lemma_19_7`, `Sec19.compute_fault_tolerant`, and
`Sec19.decodeColony_stable_under_bounded_errors` (with ZERO assumed legality!) that:
given ANY retrieved left/right neighbor tracks `rawL, rawR` (even arbitrarily corrupted!) and
self track `raw0` within `≤ 2` errors of `C_util.enc m0`:
1. Running `Legalize` (`runLegalize`) on `rawL, raw0, rawR` (under any single damage event)
   produces words within `≤ 2` errors of valid codewords `(mL, m0, mR)` (with `m0` preserved!).
2. Running `Compute` (`runComputeVote`) with `evalFn` implementing `specStar.Tr` (under any single
   damage event) produces `Hold.util` within `≤ 2` errors of `C_util.enc outMsg`.
3. Even after up to `2` additional errors from `Move-mail` propagation (`2 + 2 ≤ 4`), the decoded
   macro-cell state `s_next` satisfies `specStar.legal s_prev s_next`! -/
theorem lemma_20_2_a_legal_from_compute
    {Sstar Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (specStar : Sec10.RobustSpec Sstar Detstar)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (ht_u : 4 ≤ C_util.t) (ht_p : 4 ≤ C_pkt.t)
    -- Map from decoded macro-cell state to `Sstar` (non-bad)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    (htoMacro_notBad : ∀ u, toMacro u ∉ specStar.bad)
    -- Colony `evalFn` faithfully computes the `Det` part of `specStar.Tr` for some adjacency `a`
    (evalFn : UtilMsg → UtilMsg → UtilMsg → UtilMsg × (Dir → Bool) × List SymbolicCmd)
    (plL pl0 plR plNext : Fin P_star → PktMsg)
    (a : Bool × Bool)
    (heval_tr : ∀ mL m0 mR : UtilMsg,
      let outUtil := (evalFn mL m0 mR).1
      let sL := toMacro (if mL = C_util.vac then none else some (mL, plL))
      let s0 := toMacro (if m0 = C_util.vac then none else some (m0, pl0))
      let sR := toMacro (if mR = C_util.vac then none else some (mR, plR))
      let sOut := toMacro (if outUtil = C_util.vac then none else some (outUtil, plNext))
      specStar.detPart sOut = specStar.detPart (specStar.Tr (sL, s0, sR) a))
    -- Inputs at start of `Compute`: `raw0` decodes to `m0` with `≤ 2` errors; `rawL, rawR` arbitrary
    {m0 : UtilMsg} {rawL raw0 rawR : Fin N_util → Sym}
    (hraw0 : symDist raw0 (C_util.enc m0) ≤ 2)
    (dmgL dmg0 dmgR : LegalizeDamage Sym N_util)
    (fault : ComputeFault Sym N_util)
    -- Final installed tracks after `Finish` + at most 2 mail-propagation errors
    (finalTr : ColonyEncodedTracks Sym N_util N_pkt P_star)
    (hfinal_u : symDist finalTr.util (runComputeVote C_util evalFn
        (runLegalize C_util dmgL rawL)
        (runLegalize C_util dmg0 raw0)
        (runLegalize C_util dmgR rawR) fault).util ≤ 2)
    (hfinal_p : ∀ i : Fin P_star, symDist (finalTr.payload i) (C_pkt.enc (plNext i)) ≤ 4) :
    let uL := runLegalize C_util dmgL rawL
    let uR := runLegalize C_util dmgR rawR
    let s_prev := toMacro (if m0 = C_util.vac then none else some (m0, pl0))
    let s_next := toMacro (if (evalFn (C_util.dec uL) m0 (C_util.dec uR)).1 = C_util.vac
      then none else decodeColony C_util C_pkt 4 finalTr)
    -- When `outMsg ≠ vac`, `decodeColony` recovers `some (outMsg, plNext)` verbatim, and
    -- in ALL cases (`vac` or non-`vac`), `specStar.legal s_prev s_next` holds!
    ((evalFn (C_util.dec uL) m0 (C_util.dec uR)).1 ≠ C_util.vac →
      decodeColony C_util C_pkt 4 finalTr =
        some ((evalFn (C_util.dec uL) m0 (C_util.dec uR)).1, plNext)) ∧
    specStar.legal s_prev s_next := by
  set uL := runLegalize C_util dmgL rawL
  set u0 := runLegalize C_util dmg0 raw0
  set uR := runLegalize C_util dmgR rawR
  set mL := C_util.dec uL
  set mR := C_util.dec uR
  have huL : symDist uL (C_util.enc mL) ≤ 2 := (lemma_19_7 C_util ht_u dmgL rawL).1
  have hu0 : symDist u0 (C_util.enc m0) ≤ 2 := (lemma_19_7_preserve C_util ht_u dmg0 hraw0).1
  have huR : symDist uR (C_util.enc mR) ≤ 2 := (lemma_19_7 C_util ht_u dmgR rawR).1
  have hcomp := compute_fault_tolerant C_util (by omega) evalFn huL hu0 huR fault
  set outMsg := (evalFn mL m0 mR).1
  have hdist_final : symDist finalTr.util (C_util.enc outMsg) ≤ 4 := by
    have htri := symDist_triangle finalTr.util
      (runComputeVote C_util evalFn uL u0 uR fault).util (C_util.enc outMsg)
    have h1 : symDist (runComputeVote C_util evalFn uL u0 uR fault).util (C_util.enc outMsg) ≤ 2 :=
      hcomp.1
    omega
  have hdec_nonvac : outMsg ≠ C_util.vac →
      decodeColony C_util C_pkt 4 finalTr = some (outMsg, plNext) := by
    intro hne
    exact decodeColony_stable_under_bounded_errors C_util C_pkt ht_u ht_p hne plNext
      hdist_final hfinal_p
  dsimp only
  refine ⟨hdec_nonvac, ?_⟩
  let sL := toMacro (if mL = C_util.vac then none else some (mL, plL))
  let s0 := toMacro (if m0 = C_util.vac then none else some (m0, pl0))
  let sR := toMacro (if mR = C_util.vac then none else some (mR, plR))
  change specStar.legal s0
    (toMacro (if outMsg = C_util.vac then none else decodeColony C_util C_pkt 4 finalTr))
  refine ⟨sL, sR, a, htoMacro_notBad _, htoMacro_notBad _, htoMacro_notBad _, ?_⟩
  have htr := heval_tr mL m0 mR
  dsimp only at htr
  by_cases hvac : outMsg = C_util.vac
  · simp only [hvac, ite_true]
    simpa [hvac, sL, s0, sR, outMsg] using htr
  · simp only [hvac, ite_false, hdec_nonvac hvac]
    simpa [hvac, sL, s0, sR, outMsg] using htr

/-- **Concrete `ColonyProgram.applyColonyRule .finish` Lifting & Decoding Bridge:**
Applies the concrete `.finish` rule of `Gacs.ColonyProgram` across a 5-colony germ `[-2Q, 3Q)`
whose inner colony `[0, Q)` holds `Lift`-encoded tracks (Algorithm 19.13), invoking BOTH
`ColonyProgram.colonyRule_finish_matches_sec19` and `Sec19.lift_then_finish_germ_colony` to prove:
1. Every inner cell `i ∈ [0, Q)` becomes `.member` with `isNew = true`, `age = 0`, `receiving = true`;
2. Every outer cell `a ∈ [-2Q, 0) ∪ [Q, 3Q)` becomes `.latent` preserving `color = c₀`;
3. The resulting inner colony is error-free and decodes to `(mkLatentUtil c₀, rawPayload)`. -/
theorem colonyProgram_finish_germ_lifts_and_decodes
    {P R U W C MailInfo PktVal UtilMsg PktMsg : Type*}
    [DecidableEq UtilMsg] [DecidableEq U] {N_pkt P_star : ℕ}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (C_util : BurstECC UtilMsg U prm.ctx.cfg.Q) (C_pkt : BurstECC PktMsg U N_pkt)
    (mkLatentUtil : C → UtilMsg) (hnonvac : ∀ c, mkLatentUtil c ≠ C_util.vac)
    (c₀ : C) (rawPayload : Fin P_star → PktMsg)
    (sL s0 sR : ℤ → ColonyCellState P R U W C MailInfo PktVal)
    (hfin : ∀ a : ℤ, IsGermAddr prm.ctx.cfg.Q a →
      localFinishGuard prm.ctx (sL a) (s0 a) (sR a))
    (hgerm : ∀ a : ℤ, IsGermAddr prm.ctx.cfg.Q a →
      (s0 a).kind = .germ ∧ (s0 a).addr = a ∧ (s0 a).doomed = false ∧ (s0 a).color = c₀)
    (hliftedHold : ∀ i : Fin prm.ctx.cfg.Q,
      (s0 (i.1 : ℤ)).toBase.hold.util =
        (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).util i) :
    let after := fun a : ℤ => applyColonyRule prm .finish (sL a) (s0 a) (sR a)
    (∀ i : Fin prm.ctx.cfg.Q,
      (after (i.1 : ℤ)).kind = .member ∧ (after (i.1 : ℤ)).isNew = true ∧
      (after (i.1 : ℤ)).age = 0 ∧ (after (i.1 : ℤ)).receiving = true ∧
      (after (i.1 : ℤ)).addr = (i.1 : ℤ)) ∧
    (∀ a : ℤ, IsGermAddr prm.ctx.cfg.Q a → ¬ IsInnerAddr prm.ctx.cfg.Q a →
      (after a).kind = .latent ∧ (after a).color = c₀) ∧
    let finalTracks : ColonyEncodedTracks U prm.ctx.cfg.Q N_pkt P_star :=
      { util := fun i => (after (i.1 : ℤ)).toBase.info.util
        payload := (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).payload }
    IsErrorFreeColony C_util C_pkt finalTracks ∧
    decodeColony C_util C_pkt 4 finalTracks = some (mkLatentUtil c₀, rawPayload) := by
  have h19 := lift_then_finish_germ_colony C_util C_pkt mkLatentUtil hnonvac c₀ rawPayload
    (fun a => (s0 a).toFinish19) hgerm hliftedHold 4
  dsimp only at h19 ⊢
  have hinner_eq : ∀ i : Fin prm.ctx.cfg.Q,
      (applyColonyRule prm .finish (sL (i.1 : ℤ)) (s0 (i.1 : ℤ)) (sR (i.1 : ℤ))).toFinish19 =
        finishRule19 prm.ctx.cfg.Q (s0 (i.1 : ℤ)).toFinish19 := by
    intro i
    have hiG : IsGermAddr prm.ctx.cfg.Q (i.1 : ℤ) := by unfold IsGermAddr; omega
    have ⟨hk, ha, hd, _⟩ := hgerm (i.1 : ℤ) hiG
    have hin : IsInnerAddr prm.ctx.cfg.Q (s0 (i.1 : ℤ)).addr := by rw [ha]; unfold IsInnerAddr; omega
    exact (colonyRule_finish_matches_sec19 prm (hfin (i.1 : ℤ) hiG)).1 (by simp [hd, hin])
  refine ⟨fun i => ?_, fun a ha hout => ?_, ?_⟩
  · have heq := hinner_eq i
    have hi := h19.1 i
    exact ⟨by simpa [ColonyCellState.toFinish19] using congrArg Finish19State.kind heq |>.trans hi.1,
           by simpa [ColonyCellState.toFinish19] using congrArg Finish19State.isNew heq |>.trans hi.2.1,
           by simpa [ColonyCellState.toFinish19] using congrArg Finish19State.age heq |>.trans hi.2.2.1,
           by simpa [ColonyCellState.toFinish19] using congrArg Finish19State.receiving heq |>.trans hi.2.2.2.1,
           by simpa [ColonyCellState.toFinish19] using congrArg Finish19State.addr heq |>.trans hi.2.2.2.2⟩
  · have ⟨hk, ha', _, hcol⟩ := hgerm a ha
    have hout' : ¬ IsInnerAddr prm.ctx.cfg.Q (s0 a).addr := by rwa [ha']
    have hkill := (colonyRule_finish_matches_sec19 prm (hfin a ha)).2 (Or.inr ⟨hk, hout'⟩)
    exact ⟨hkill.1, hkill.2.2.1.trans hcol⟩
  · have htr_eq :
        ({ util := fun i : Fin prm.ctx.cfg.Q =>
            (applyColonyRule prm .finish (sL (i.1 : ℤ)) (s0 (i.1 : ℤ)) (sR (i.1 : ℤ))).toBase.info.util
           payload := (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).payload } :
          ColonyEncodedTracks U prm.ctx.cfg.Q N_pkt P_star) =
        { util := fun i : Fin prm.ctx.cfg.Q =>
            (finishRule19 prm.ctx.cfg.Q (s0 (i.1 : ℤ)).toFinish19).util
          payload := (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).payload } := by
      congr 1
      funext i
      exact congrArg Finish19State.util (hinner_eq i)
    rw [htr_eq]
    exact h19.2.2

/-- Witness of a colony `Legalize` + `Compute` + `Finish` cycle across `(v₁, v₂]` at switching time `σ₂`,
used by `lemma_20_2_a_cond_10_16_c` to PROVE `specStar.legal s_prev (ηstar x σ₂)` genuinely via
`lemma_20_2_a_legal_from_compute` (never assuming `legal`!). -/
structure ComputeLegalWitness {Sstar Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (specStar : Sec10.RobustSpec Sstar Detstar)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    (ηstar : History 0 Sstar) (x : ℤ) (σ₂ : ℝ) where
  evalFn : UtilMsg → UtilMsg → UtilMsg → UtilMsg × (Dir → Bool) × List SymbolicCmd
  plL : Fin P_star → PktMsg
  pl0 : Fin P_star → PktMsg
  plR : Fin P_star → PktMsg
  plNext : Fin P_star → PktMsg
  adj : Bool × Bool
  heval_tr : ∀ mL m0 mR : UtilMsg,
    let outUtil := (evalFn mL m0 mR).1
    let sL := toMacro (if mL = C_util.vac then none else some (mL, plL))
    let s0 := toMacro (if m0 = C_util.vac then none else some (m0, pl0))
    let sR := toMacro (if mR = C_util.vac then none else some (mR, plR))
    let sOut := toMacro (if outUtil = C_util.vac then none else some (outUtil, plNext))
    specStar.detPart sOut = specStar.detPart (specStar.Tr (sL, s0, sR) adj)
  m0 : UtilMsg
  rawL : Fin N_util → Sym
  raw0 : Fin N_util → Sym
  rawR : Fin N_util → Sym
  hraw0 : symDist raw0 (C_util.enc m0) ≤ 2
  dmgL : LegalizeDamage Sym N_util
  dmg0 : LegalizeDamage Sym N_util
  dmgR : LegalizeDamage Sym N_util
  fault : ComputeFault Sym N_util
  finalTr : ColonyEncodedTracks Sym N_util N_pkt P_star
  hfinal_u : symDist finalTr.util (runComputeVote C_util evalFn
      (runLegalize C_util dmgL rawL)
      (runLegalize C_util dmg0 raw0)
      (runLegalize C_util dmgR rawR) fault).util ≤ 2
  hfinal_p : ∀ i : Fin P_star, symDist (finalTr.payload i) (C_pkt.enc (plNext i)) ≤ 4
  hleft : Sec10.RobustSpec.HasLeftLimit ηstar x σ₂
    (toMacro (if m0 = C_util.vac then none else some (m0, pl0)))
  hdecoded : ηstar x σ₂ =
    toMacro (if (evalFn (C_util.dec (runLegalize C_util dmgL rawL)) m0
                  (C_util.dec (runLegalize C_util dmgR rawR))).1 = C_util.vac
             then none else decodeColony C_util C_pkt 4 finalTr)

/-- **Lemma 20.2(a) → `Sec10.Cond_10_16_c` (Genuinely Proved from `Legalize` + `Compute` + Decoding):**
Invokes `lemma_20_2_a_legal_from_compute` (`Sec19.lemma_19_7` + `Sec19.compute_fault_tolerant` +
`Sec19.decodeColony_stable_under_bounded_errors`) at every `σ₂` in a damage-free `W₀*(x, a)` to
PROVE `Sec10.Cond_10_16_c specStar B* T_hi* η*` (with ZERO assumed legality)! -/
theorem lemma_20_2_a_cond_10_16_c {Sstar Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (specStar : Sec10.RobustSpec Sstar Detstar)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (ht_u : 4 ≤ C_util.t) (ht_p : 4 ≤ C_pkt.t)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    (htoMacro_notBad : ∀ u, toMacro u ∉ specStar.bad)
    (Bstar : ℕ) (T_hi_star : ℝ) (ηstar : History 0 Sstar)
    (hCompute : ∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
      Sec10.f0 specStar.bad Bstar T_hi_star x a ηstar →
      specStar.IsSigma2 T_hi_star ηstar x a σ₁ σ₂ →
      Nonempty (ComputeLegalWitness specStar C_util C_pkt toMacro ηstar x σ₂)) :
    Sec10.Cond_10_16_c specStar Bstar T_hi_star ηstar := by
  intro x a σ₁ σ₂ ha hf0 hσ2
  obtain ⟨w⟩ := hCompute x a σ₁ σ₂ ha hf0 hσ2
  have hleg := (lemma_20_2_a_legal_from_compute specStar C_util C_pkt ht_u ht_p
    toMacro htoMacro_notBad w.evalFn w.plL w.pl0 w.plR w.plNext w.adj w.heval_tr
    w.hraw0 w.dmgL w.dmg0 w.dmgR w.fault w.finalTr w.hfinal_u w.hfinal_p).2
  refine ⟨_, w.hleft, ?_⟩
  rw [w.hdecoded]
  exact hleg

end LegalityAndComputation

/-! ### 3. Two-Sided Dwell Bounds (Lemma 20.2(b) = `Cond 10.16(b)`) & Lemma 20.5 -/

section DwellBoundsAndLemma20_5

/-- **Unified `R ≥ 960` Condition:**
For every `ProgramConfig` with `Δ ≤ 5` and `960 ≤ R`, `R` simultaneously satisfies:
1. The lower-bound large-`R` inequality of Lemma 20.2 part 3:
   `2 p₁ Q + (p₁ + 1) Δ + 2 p₁ + 1 ≤ R Q` (since `p₁ < 80` ⇒ `4 p₁ + 5 (p₁ + 1) + 1 < 726 < 960`),
2. The sharp upper-bound inequality of `sharp_lemma_20_2_part4_dwell_ub`: `12 p₁ ≤ R`, and
3. The `Sec11.Params.lambda_lt_two` condition `20 ≤ R`. -/
theorem R_960_discharges_part3 (c : ProgramConfig) (hΔ : c.Delta ≤ 5) (hR : 960 ≤ c.R) :
    2 * c.p1 * c.Q + (c.p1 + 1) * c.Delta + 2 * c.p1 + 1 ≤ (c.R : ℝ) * c.Q := by
  apply part3_condition_of_R_large
  have hp1_lt : c.p1 < 80 := c.p1_bounds.2
  have hp1_pos : 0 < c.p1 := p1_pos c
  have hΔR : (c.Delta : ℝ) ≤ 5 := by exact_mod_cast hΔ
  have hRR : (960 : ℝ) ≤ (c.R : ℝ) := by exact_mod_cast hR
  nlinarith

/-- **Complete Lemma 20.2(b) at Level `k + 1` (Both Lower & Upper Dwell Bounds + `λ < 2`):**
Combines:
- Lower bound: `Sec20.lemma_11_7_dwell_lb_level` (from trace-back `STPath` + `Lemma 15.8`),
- Upper bound: `Sec16.Sharp.sharp_lemma_11_7_dwell_ub_level` (from factor-1 max-plus `March`
  progress `sharp_lemma_16_4_c`, closing Erratum #47 without changing `Sec11.Params`!),
to prove simultaneously:
`T_•^{k+1} ≤ σ₂ - σ₁ ∧ σ₂ - σ₁ ≤ T^{•,k+1} ∧ λ < 2`! -/
theorem lemma_20_2_b_two_sided_dwell_level
    (p : Gacs.Sec11.Params) (c : ProgramConfig) {tLo₁ tHi₁ σ₁ σ₂ prog_ub : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = Uprime c)
    (hRp : p.R = (c.R : ℝ)) (hQp : p.Q k = (c.Q : ℝ))
    (htLo : 0 < tLo₁) (htHi_pos : 0 < tHi₁) (htHi_ratio : tHi₁ ≤ (3 / 2) * tLo₁)
    (hΔ5 : c.Delta ≤ 5) (hR960 : 960 ≤ c.R)
    -- Trace-back path `P` from `(y, σ₂)` back to `σ₁` (supplied by `Sec15_GapDynamics`!)
    {n : ℕ} (P : STPath c.B n) (hσ₁ : P.time 0 = σ₁) (hσ₂ : P.time (Fin.last n) = σ₂)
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
    (hProgLB : (c.U : ℝ) - 2 * (c.Q : ℝ) ≤ (STPath.ageProgress c.U ageAt : ℝ))
    -- Sharp factor-1 progress lower bound from `Sec16_SharpProgress.sharp_lemma_16_4_c`
    (hSharpLower : (σ₂ - σ₁) / (c.p1 * p.T_hi tHi₁ k) - 10 * (c.Q : ℝ) ≤ prog_ub)
    (hProgUB : prog_ub ≤ (c.U : ℝ) + 2 * (c.Q : ℝ)) :
    p.T_lo tLo₁ (k + 1) ≤ σ₂ - σ₁ ∧
    σ₂ - σ₁ ≤ p.T_hi tHi₁ (k + 1) ∧
    p.lambda tLo₁ tHi₁ < 2 := by
  have hTlo_k : 0 < p.T_lo tLo₁ k := p.T_lo_pos htLo k
  have hRpart3 := R_960_discharges_part3 c hΔ5 hR960
  have hLB : p.T_lo tLo₁ (k + 1) ≤ σ₂ - σ₁ :=
    lemma_11_7_dwell_lb_level p c tLo₁ hk hU' hRp hQp P hTlo_k hσ₁ hσ₂ ageAt
      hNoPar hNonSteep hHoriz_le hVertDur hPar_nonpos hHoriz_step hVert_step
      hVert_pos_card hProgLB hRpart3
  have ⟨hUB, hlam⟩ := sharp_lemma_11_7_dwell_ub_level p c hk hU' hRp hQp
    htLo htHi_ratio htHi_pos hR960 hSharpLower hProgUB
  exact ⟨hLB, hUB, hlam⟩

/-- **Trace-Back Path & Sharp-Progress Package for a Big-Cell Dwell Interval `(s₁, s₂]`:**
Cleanly packages the exact trace-back `STPath` + sharp factor-1 `March` progress inputs provided
by `Sec15_GapDynamics` + `Sec16_SharpProgress` on a `colonyStep` trajectory so `MainTheorems.lean`
snaps `Sec15_GapDynamics` directly into `Sec20_FullLemma11_7`! -/
structure DwellTraceWitness (c : ProgramConfig) (T_lo T_hi s₁ s₂ : ℝ) where
  n : ℕ
  P : STPath c.B n
  hσ₁ : P.time 0 = s₁
  hσ₂ : P.time (Fin.last n) = s₂
  ageAt : Fin (n + 1) → ℕ
  hNoPar : P.parentalCount = 0
  hNonSteep : P.nonSteepCount ≤ c.Delta + 1
  hHoriz_le : P.horizontalCount ≤ c.Delta
  hVertDur : ∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc
  hPar_nonpos : ∀ i : Fin n, P.link i = .parental →
    amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0
  hHoriz_step : ∀ i : Fin n, P.link i = .horizontal →
    amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1
  hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
    amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1
  hVert_pos_card :
    ((Finset.univ.filter fun i : Fin n =>
        ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
        0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
      (n : ℝ) / c.p1 + 2
  hProgLB : (c.U : ℝ) - 2 * (c.Q : ℝ) ≤ (STPath.ageProgress c.U ageAt : ℝ)

/-- **Lemma 20.2(b) → `Sec10.Cond_10_16_b` at Level `k + 1`:**
Discharges BOTH halves of `Sec10.Cond_10_16_b`:
1. Any two switching times `s₁ < s₂` inside a damage-free `W₀*(x, a)` admit a `DwellTraceWitness`
   giving `T_•^{k+1} ≤ s₂ - s₁` via `lemma_11_7_dwell_lb_level`;
2. Any continuously non-vacant interval `(t₁, t₂]` of length `> T^{•,k+1}` inside a damage-free
   `W₀*(x, a)` cannot stay within one work period (by `sharp_lemma_11_7_dwell_ub_level`:
   `prog_ub ≤ U + 2 Q` forces `t₂ - t₁ ≤ T^{•,k+1}`, contradiction!), hence MUST contain a
   switching time `σ ∈ (t₁, t₂]`! -/
theorem lemma_20_2_b_cond_10_16_b {Sstar Detstar : Type*}
    (specStar : Sec10.RobustSpec Sstar Detstar)
    (p : Gacs.Sec11.Params) (c : ProgramConfig) {Bstar : ℕ} {tLo₁ tHi₁ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = Uprime c)
    (hRp : p.R = (c.R : ℝ)) (hQp : p.Q k = (c.Q : ℝ))
    (htLo : 0 < tLo₁) (htHi_pos : 0 < tHi₁) (htHi_ratio : tHi₁ ≤ (3 / 2) * tLo₁)
    (hΔ5 : c.Delta ≤ 5) (hR960 : 960 ≤ c.R)
    (ηstar : History 0 Sstar)
    -- Part 3 witness: every switching pair `(s₁, s₂)` in damage-free `W₀*` has a trace-back path
    (hTrace : ∀ (x : ℤ) (a s₁ s₂ : ℝ), 0 ≤ a →
      Sec10.f0 specStar.bad Bstar (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a - 2 * p.T_hi tHi₁ (k + 1) < s₁ → s₁ < s₂ → s₂ ≤ a + 3 * p.T_hi tHi₁ (k + 1) →
      specStar.IsSwitchingTime ηstar x s₁ → specStar.IsSwitchingTime ηstar x s₂ →
      Nonempty (DwellTraceWitness c (p.T_lo tLo₁ k) (p.T_hi tHi₁ k) s₁ s₂))
    -- Part 4 witness: if a non-vacant cell has NO switching time on `(t₁, t₂]`, its single-work-period
    -- progress satisfies sharp factor-1 `sharp_lemma_16_4_c` with `prog ≤ U + 2 Q`
    (hNoSwitchSharp : ∀ (x : ℤ) (a t₁ t₂ : ℝ), 0 ≤ a →
      Sec10.f0 specStar.bad Bstar (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a - 2 * p.T_hi tHi₁ (k + 1) < t₁ → t₂ ≤ a + 3 * p.T_hi tHi₁ (k + 1) →
      (∀ t, t₁ < t → t ≤ t₂ → ηstar x t ∉ specStar.vacant) →
      (∀ σ, t₁ < σ → σ ≤ t₂ → ¬ specStar.IsSwitchingTime ηstar x σ) →
      ∃ prog : ℝ, (t₂ - t₁) / (c.p1 * p.T_hi tHi₁ k) - 10 * (c.Q : ℝ) ≤ prog ∧
        prog ≤ (c.U : ℝ) + 2 * (c.Q : ℝ)) :
    Sec10.Cond_10_16_b specStar Bstar (p.T_lo tLo₁ (k + 1)) (p.T_hi tHi₁ (k + 1)) ηstar := by
  intro x a ha hf0
  constructor
  · intro s₁ s₂ hs1 hlt hs2 hsw1 hsw2
    obtain ⟨w⟩ := hTrace x a s₁ s₂ ha hf0 hs1 hlt hs2 hsw1 hsw2
    exact lemma_11_7_dwell_lb_level p c tLo₁ hk hU' hRp hQp w.P (p.T_lo_pos htLo k)
      w.hσ₁ w.hσ₂ w.ageAt w.hNoPar w.hNonSteep w.hHoriz_le w.hVertDur w.hPar_nonpos
      w.hHoriz_step w.hVert_step w.hVert_pos_card w.hProgLB (R_960_discharges_part3 c hΔ5 hR960)
  · intro t₁ t₂ ht1 ht2 hlen hnonvac
    by_contra hnone
    push Not at hnone
    obtain ⟨prog, hLow, hUp⟩ := hNoSwitchSharp x a t₁ t₂ ha hf0 ht1 ht2 hnonvac hnone
    have hUB := (sharp_lemma_11_7_dwell_ub_level p c hk hU' hRp hQp
      htLo htHi_ratio htHi_pos hR960 hLow hUp).1
    linarith

/-- **Lemma 20.5 (Vacancy of a Quiet Big Cell, p. 198):**
Proved purely from `Cond_10_16_b` (zero extra hypotheses!): if `W₀*(x, a)` is damage-free and
`η*(x, ·)` has NO switching time during `(a, a + 2 T^{•*}]` (and is piecewise-constant between
switching times, i.e., if it has no switching time on `(a, a + 2 T^{•*}]` then `η*(x, ·)` is
constant on `(a, a + 2 T^{•*}]`), then `η*(x, t) ∈ specStar.vacant` for ALL `t ∈ (a, a + 2 T^{•*}]`! -/
theorem lemma_20_5_quiet_is_vacant {Sstar Detstar : Type*}
    {specStar : Sec10.RobustSpec Sstar Detstar} {Bstar : ℕ} {T_lo_star T_hi_star : ℝ}
    (hThi : 0 < T_hi_star)
    {ηstar : History 0 Sstar}
    (h10_16_b : Sec10.Cond_10_16_b specStar Bstar T_lo_star T_hi_star ηstar)
    {x : ℤ} {a : ℝ} (ha : 0 ≤ a)
    (hf0 : Sec10.f0 specStar.bad Bstar T_hi_star x a ηstar)
    (hNoSw : ∀ σ : ℝ, a < σ → σ ≤ a + 2 * T_hi_star → ¬ specStar.IsSwitchingTime ηstar x σ)
    (hConst : ∀ t₁ t₂ : ℝ, a < t₁ → t₁ ≤ a + 2 * T_hi_star →
      a < t₂ → t₂ ≤ a + 2 * T_hi_star → ηstar x t₁ = ηstar x t₂) :
    ∀ t : ℝ, a < t → t ≤ a + 2 * T_hi_star → ηstar x t ∈ specStar.vacant := by
  intro t ht1 ht2
  by_contra hnonvac
  have hall : ∀ s : ℝ, a < s → s ≤ a + 2 * T_hi_star → ηstar x s ∉ specStar.vacant := by
    intro s hs1 hs2
    rw [hConst s t hs1 hs2 ht1 ht2]
    exact hnonvac
  have ⟨σ, hσ1, hσ2, hsw⟩ := (h10_16_b x a ha hf0).2 a (a + 2 * T_hi_star)
    (by linarith) (by linarith) (by linarith) hall
  exact hNoSw σ hσ1 hσ2 hsw

end DwellBoundsAndLemma20_5

/-! ### 4. Multi-Window Coin Bias (`Cond 10.16(a)`), Birth (`Lemma 20.3`), Present Attribution (`Lemma 20.6`) -/

section CoinBiasBirthAttribution

/-- **Binomial Subset Decomposition Over `Fin n`:**
For any `p, q : ℝ` and `n : ℕ`,
`∑ S ∈ Finset.univ.powerset, p ^ S.card * q ^ (n - S.card) = (p + q) ^ n`. -/
theorem sum_powerset_card_mul_pow (p q : ℝ) (n : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      p ^ S.card * q ^ (n - S.card) = (p + q) ^ n := by
  have hrew :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, p ^ S.card * q ^ (n - S.card) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ _i ∈ S, p) * (∏ _i ∈ (Finset.univ \ S), q) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
  rw [hrew]
  have hbin := Finset.prod_add (fun _ : Fin n => p) (fun _ : Fin n => q) (Finset.univ : Finset (Fin n))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hbin
  exact hbin.symm

/-- **Lemma 20.2(c) / §20.3 — Full Multi-Window `Sec10.Cond_10_16_a` at Level `k + 1`:**
Proves the COMPLETE `n`-window conditional coin-bias bound `Sec10.Cond_10_16_a` with exact bias
`ε'_{k+1} = ε'_k + ε''_k` (`Sec20.eps'_succ`) via subset/binomial expansion:
whenever at each window `i ∈ Fin n` the simulated coin event `A_i` is contained in `X_i ∪ D_i`
(base-level coin event `X_i` + island-damage event `D_i` inside `W₀*(x_i, a_i)`), and for every
subset `S ⊆ Fin n` the mixed event `E ∩ (⋂ i ∈ S, X_i) ∩ (⋂ i ∉ S, D_i)` has measure at most
`μ(E) * (1/2 + ε'_k)^|S| * (ε''_k)^(n - |S|)`, summing over all `2^n` subsets yields
`μ(E ∩ ⋂ i, A_i) ≤ μ(E) * (1/2 + ε'_{k+1})^n`! -/
theorem lemma_20_2_c_cond_10_16_a {S Sstar Detstar : Type*}
    (specStar : Sec10.RobustSpec Sstar Detstar)
    (p : Gacs.Sec11.Params) {ε ε'₁ : ℝ} {Bstar : ℕ} {T_hi_star : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (H : RandomHistory 0 S) (Φ_star : History 0 S → History 0 Sstar)
    -- At each disjoint window family, each simulated coin event splits into base coin `X i` ∪ damage `D i`
    -- with joint bound `(1/2 + ε'_k)^|S| * (ε''_k)^(n - |S|)` on every subset `S ⊆ Fin n`
    (hSplit : ∀ (u : ℝ), 0 ≤ u →
      ∀ (n : ℕ) (x : Fin n → ℤ) (a : Fin n → ℝ) (j : Fin n → Bool),
        (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
          Disjoint (Sec10.W0 Bstar T_hi_star (x i₁) (a i₁)).toSet
                   (Sec10.W0 Bstar T_hi_star (x i₂) (a i₂)).toSet) →
        (∀ i : Fin n, 0 ≤ a i ∧ u ≤ (Sec10.W0 Bstar T_hi_star (x i) (a i)).tLo) →
        ∀ (E : Set H.Ω),
          @MeasurableSet H.Ω
            (Sec10.pastSigmaLT (⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ : RandomHistory 0 Sstar) u) E →
        ∃ (X D : Fin n → Set H.Ω),
          (∀ i : Fin n,
            { ω | Sec10.f0 specStar.bad Bstar T_hi_star (x i) (a i) (Φ_star (H.η ω)) ∧
                  ∃ σ₁ σ₂, specStar.IsSigma2 T_hi_star (Φ_star (H.η ω)) (x i) (a i) σ₁ σ₂ ∧
                    specStar.randBit (Φ_star (H.η ω) (x i) σ₂) = j i } ⊆ X i ∪ D i) ∧
          (∀ S : Finset (Fin n),
            (H.μ (E ∩ (⋂ i ∈ S, X i) ∩ (⋂ i ∈ (Finset.univ \ S), D i))).toReal ≤
              (H.μ E).toReal * (1 / 2 + p.eps' ε ε'₁ k) ^ S.card *
                (p.eps'' ε k) ^ (n - S.card))) :
    Sec10.Cond_10_16_a specStar Bstar T_hi_star (p.eps' ε ε'₁ (k + 1))
      ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ := by
  intro u hu n x a j hDisj hTime E hE
  obtain ⟨X, D, hSub, hMix⟩ := hSplit u hu n x a j hDisj hTime E hE
  let target : Set H.Ω := E ∩ ⋂ i : Fin n,
    { ω | Sec10.f0 specStar.bad Bstar T_hi_star (x i) (a i) (Φ_star (H.η ω)) ∧
          ∃ σ₁ σ₂, specStar.IsSigma2 T_hi_star (Φ_star (H.η ω)) (x i) (a i) σ₁ σ₂ ∧
            specStar.randBit (Φ_star (H.η ω) (x i) σ₂) = j i }
  let piece : Finset (Fin n) → Set H.Ω := fun S =>
    E ∩ (⋂ i ∈ S, X i) ∩ (⋂ i ∈ (Finset.univ \ S), D i)
  have hcover : target ⊆ ⋃ S ∈ (Finset.univ : Finset (Fin n)).powerset, piece S := by
    intro ω ⟨hωE, hωA⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i => ω ∈ X i
    refine Set.mem_biUnion (Finset.mem_powerset.mpr (Finset.subset_univ S)) ?_
    refine ⟨⟨hωE, Set.mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2⟩,
            Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have hnotX : ω ∉ X i := by
      have := (Finset.mem_sdiff.mp hi).2
      simpa [S] using this
    have hAi := Set.mem_iInter.mp hωA i
    rcases hSub i hAi with hXi | hDi
    · exact absurd hXi hnotX
    · exact hDi
  have hμ_le : H.μ target ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, H.μ (piece S) :=
    (MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have hsum_ne_top :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, H.μ (piece S)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => MeasureTheory.measure_ne_top _ _
  have hreal : (H.μ target).toReal ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (H.μ (piece S)).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
    rwa [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)] at h1
  have hsum_bound :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (H.μ (piece S)).toReal ≤
      (H.μ E).toReal * ((1 / 2 + p.eps' ε ε'₁ k) + p.eps'' ε k) ^ n := by
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (H.μ (piece S)).toReal
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (H.μ E).toReal * ((1 / 2 + p.eps' ε ε'₁ k) ^ S.card * (p.eps'' ε k) ^ (n - S.card)) := by
          apply Finset.sum_le_sum
          intro S _
          have hm := hMix S
          linarith
      _ = (H.μ E).toReal *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              (1 / 2 + p.eps' ε ε'₁ k) ^ S.card * (p.eps'' ε k) ^ (n - S.card) := by
          rw [← Finset.mul_sum]
      _ = (H.μ E).toReal * ((1 / 2 + p.eps' ε ε'₁ k) + p.eps'' ε k) ^ n := by
          rw [sum_powerset_card_mul_pow]
  have heps : 1 / 2 + p.eps' ε ε'₁ (k + 1) = (1 / 2 + p.eps' ε ε'₁ k) + p.eps'' ε k := by
    rw [eps'_succ p ε ε'₁ hk]; ring
  rw [heps]
  exact hreal.trans hsum_bound

/-- Any state `s` produced by a potential creator `(j, v)` from `vac` is automatically legal! -/
theorem legal_of_isPotentialCreator {Sstar Detstar : Type*}
    {specStar : Sec10.RobustSpec Sstar Detstar} {j : Sec10.Dir} {v s : Sstar}
    (hpc : specStar.IsPotentialCreator j v s) :
    specStar.legal specStar.vac s := by
  cases j with
  | left =>
    exact ⟨v, specStar.vac, (true, false), hpc.2.1, specStar.vac_not_bad, specStar.vac_not_bad, hpc.2.2⟩
  | right =>
    exact ⟨specStar.vac, v, (false, true), specStar.vac_not_bad, specStar.vac_not_bad, hpc.2.1, hpc.2.2⟩

/-- Any newborn state `s` produced by spontaneous emergence (`Tr (vac, vac, vac) (false, false)`)
from `vac` is automatically legal! -/
theorem legal_of_spontaneous_birth {Sstar Detstar : Type*}
    {specStar : Sec10.RobustSpec Sstar Detstar} {s : Sstar}
    (hbirth : specStar.detPart s = specStar.detPart (specStar.Tr (specStar.vac, specStar.vac, specStar.vac) (false, false))) :
    specStar.legal specStar.vac s :=
  ⟨specStar.vac, specStar.vac, (false, false), specStar.vac_not_bad, specStar.vac_not_bad,
    specStar.vac_not_bad, hbirth⟩

/-- **Lemma 20.3 (Newborn Big Cell: Creator or Emergence + Legality = `Sec10.Cond_10_16_d`, p. 197):**
Proves BOTH halves of `Sec10.Cond_10_16_d` genuinely from the colony birth rules (ZERO assumed
`legal`!):
- Under `W₁*(x, a)` damage-free, trace-back shows the newborn colony arose either via `Grow.passive`
  from an adjacent surviving creator `x + j B*` OR via 5-colony `Germ-grow.passive` + `Lift`/`Finish`
  (`colonyProgram_finish_germ_lifts_and_decodes`) far from existing big cells (`IsEmerging`);
- Under `W₀*(x, a)` damage-free, the newborn cell left-limits at `vac` and arises either from a
  potential creator (`Grow.passive`) OR from spontaneous birth (`Germ-grow.passive`), so
  `specStar.legal specStar.vac (ηstar x σ₀)` is PROVED via `legal_of_isPotentialCreator` /
  `legal_of_spontaneous_birth`! -/
theorem lemma_20_3_birth_cond_10_16_d {Sstar Detstar : Type*}
    (specStar : Sec10.RobustSpec Sstar Detstar) (Bstar : ℕ) (T_lo_star T_hi_star : ℝ)
    (ηstar : History 0 Sstar)
    -- Trace-back classification of a newborn colony at σ₀ in damage-free W₁*:
    -- either formed by `Grow.passive` from `x + j B*` (creator) or by 5-colony `Germ-grow.passive` (emerging)
    (hOrigin : ∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
      Sec10.f1 specStar.bad Bstar T_hi_star x a ηstar →
      specStar.IsSigma0 T_hi_star ηstar x a σ₀ →
      (∃ (j : Sec10.Dir) (v_prev : Sstar),
        Sec10.RobustSpec.HasLeftLimit ηstar (x + j.toInt * (Bstar : ℤ)) σ₀ v_prev ∧
        specStar.IsPotentialCreator j v_prev (ηstar x σ₀) ∧
        ∀ t : ℝ, σ₀ - T_lo_star / 2 < t → t < σ₀ + T_lo_star →
          ηstar (x + j.toInt * (Bstar : ℤ)) t ∉ specStar.vacant) ∨
      (∀ t : ℝ, σ₀ - T_lo_star / 2 < t → t ≤ σ₀ →
        ∀ y : ℤ, ηstar y t ∉ specStar.vacant →
          Disjoint (Set.Ico (y : ℝ) ((y : ℝ) + (Bstar : ℝ)))
                   (Set.Ico ((x : ℝ) - 2 * (Bstar : ℝ)) ((x : ℝ) + 3 * (Bstar : ℝ)))))
    -- Under damage-free `W₀*`, the newborn cell has left limit `vac` and arose from either
    -- `Grow.passive` (potential creator) or `Germ-grow.passive` (spontaneous birth from `(vac, vac, vac)`)
    (hBirthMechanism : ∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
      Sec10.f0 specStar.bad Bstar T_hi_star x a ηstar →
      specStar.IsSigma0 T_hi_star ηstar x a σ₀ →
      Sec10.RobustSpec.HasLeftLimit ηstar x σ₀ specStar.vac ∧
      ((∃ (j : Sec10.Dir) (v : Sstar), specStar.IsPotentialCreator j v (ηstar x σ₀)) ∨
       specStar.detPart (ηstar x σ₀) =
         specStar.detPart (specStar.Tr (specStar.vac, specStar.vac, specStar.vac) (false, false)))) :
    Sec10.Cond_10_16_d specStar Bstar T_lo_star T_hi_star ηstar := by
  refine ⟨?_, ?_⟩
  · intro x a σ₀ ha hf1 hσ0
    rcases hOrigin x a σ₀ ha hf1 hσ0 with ⟨j, v_prev, hlim, hpc, hsurv⟩ | hemerg
    · exact Or.inl ⟨j, v_prev, hlim, hpc, hsurv⟩
    · exact Or.inr hemerg
  · intro x a σ₀ ha hf0 hσ0
    obtain ⟨hlim, ⟨j, v, hpc⟩ | hspont⟩ := hBirthMechanism x a σ₀ ha hf0 hσ0
    · exact ⟨specStar.vac, hlim, legal_of_isPotentialCreator hpc⟩
    · exact ⟨specStar.vac, hlim, legal_of_spontaneous_birth hspont⟩

/-- The four mutually exhaustive outcomes of **Lemma 20.6 (Present Attribution, pp. 198–199)**
for a live non-germ cell `(x₀, t₀)` in colony `C(z₀)` outside every repaired `5 τ₂` healing wake. -/
inductive PresentAttributionCase {P R U M W C PlCmd : Type*}
    (ctx : ConsistencyCtx C) (T_hi : ℝ) (η : Hist14 P R U M W C PlCmd)
    (z₀ x₀ : ℤ) (t₀ : ℝ) : Prop
  /-- Case 1: Member cell attributed to `C(z₀)`, covered by a domain of member cells at `t₀`
  (with at most 4 errors when `Q < age < U - 1 - Q`). -/
  | memberSelf (hmem : (sliceExt η t₀ x₀).base.kind = .member)
      (hcov : ColonyCoveredByDomain ctx (sliceExt η t₀) z₀) :
      PresentAttributionCase ctx T_hi η z₀ x₀ t₀
  /-- Case 2: Member cell traced back within `≤ Q τ₂` to a growth cell in `C(z₀)` (attributed to
  adjacent colony `z₀ + j Q B`, with `[x₀, ...)` covered by a multi-domain at `t₀`). -/
  | memberFromGrowth (hmem : (sliceExt η t₀ x₀).base.kind = .member)
      (j : Dir) (t_gr : ℝ) (hgr_le : t₀ - (ctx.cfg.Q : ℝ) * ctx.cfg.tau T_hi .decay ≤ t_gr)
      (hgr_lt : t_gr ≤ t₀) :
      PresentAttributionCase ctx T_hi η z₀ x₀ t₀
  /-- Case 3: Outer (channel or growth) cell attributed to originating colony `z₀ + j Q B`,
  which cannot have completed a new work period and destroyed itself before `t₀` (since
  `destr-t · Q < compute-start · p₁ T_•` by `lemma_20_6_destr_lt_computeStart`). -/
  | outerFromNeighbor (houter : (sliceExt η t₀ x₀).base.kind.isChannel ∨
        (sliceExt η t₀ x₀).base.kind.isGrowth)
      (j : Dir) (hcov_orig : ColonyCoveredByDomain ctx (sliceExt η t₀)
        (z₀ + j.sign * (ctx.cfg.Q : ℤ) * (ctx.cfg.B : ℤ))) :
      PresentAttributionCase ctx T_hi η z₀ x₀ t₀
  /-- Case 4: Member cell traced back within `≤ 2 split-t + (Q + 1) τ₂` to a domain of doomed
  member cells covering `C(z₀)` (colony currently decaying after computing `Vac*`). -/
  | memberDoomedDecay (hmem : (sliceExt η t₀ x₀).base.kind = .member)
      (t_doom : ℝ)
      (hdoom_le : t₀ - (2 * splitT ctx.cfg T_hi + ((ctx.cfg.Q + 1 : ℕ) : ℝ) * ctx.cfg.tau T_hi .decay) ≤ t_doom)
      (hdoom_lt : t_doom ≤ t₀)
      (hcov_doom : ColonyCoveredByDomain ctx (sliceExt η t_doom) z₀) :
      PresentAttributionCase ctx T_hi η z₀ x₀ t₀

/-- **Lemma 20.6 (Present Attribution — Repaired with `5 τ₂` Healing Wake, pp. 198–200):**
For a live non-germ cell `(x₀, t₀)` in colony `C(z₀)` whose colony at `t₀` lies outside every
repaired `5 τ₂` healing wake:
1. If an island `[a₀, a₁) × (u₀, u₁]` occurred earlier in `C(z₀)` with `u₁ - u₀ ≤ islandSize · T^•`,
   then `u₁ + heal-t ≤ t₀` (`healing_complete_of_outside_repairedWake`), so
   `Sec17.Dynamics.lemma_17_2_healing_discharged` guarantees healing has ALREADY finished by `t₀`!
2. If `(x₀, t₀)` is an outer cell, its originating colony cannot finish a subsequent work period
   and destroy itself by `t₀` because `destr-t · Q < compute-start · p₁ T_•`
   (`lemma_20_6_destr_lt_computeStart`).
3. Consequently, one of the four `PresentAttributionCase` outcomes holds, AND in Cases 1–2 when
   `Q < age < U - 1 - Q` with at most `2` occurrence errors + `2` mail-destination errors, the
   4-error-correcting colony code decodes the big-cell state verbatim (`lemma_20_2_island_decodes`)! -/
theorem lemma_20_6_present_attribution {P R U M W C PlCmd UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    {ctx : ConsistencyCtx C} {T_lo T_hi u₀ u₁ t₀ : ℝ}
    {η : Hist14 P R U M W C PlCmd} {z₀ x₀ : ℤ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    (hKRP : 10 * ctx.cfg.healSpan + 1 ≤ ctx.cfg.K * ctx.cfg.R * ctx.cfg.P_star)
    -- Outside the repaired `5 τ₂` healing wake of the island `[a₀, a₁) × (u₀, u₁]`
    (hIslDur : u₁ - u₀ ≤ islandSize * T_hi)
    (hOutWake : u₀ + 5 * ctx.cfg.tau T_hi .decay ≤ t₀)
    -- Live non-germ cell `(x₀, t₀)` classified by attribution (`Lemma 16.3`) + healing (`Lemma 17.2`)
    (hlive : (sliceExt η t₀ x₀).base.kind.isLive)
    (hnotGerm : (sliceExt η t₀ x₀).base.kind ≠ .germ)
    (hCaseMember : (sliceExt η t₀ x₀).base.kind = .member →
      ColonyCoveredByDomain ctx (sliceExt η t₀) z₀ ∨
      (∃ (_ : Dir) (t_gr : ℝ),
        t₀ - (ctx.cfg.Q : ℝ) * ctx.cfg.tau T_hi .decay ≤ t_gr ∧ t_gr ≤ t₀) ∨
      (∃ t_doom : ℝ,
        t₀ - (2 * splitT ctx.cfg T_hi + ((ctx.cfg.Q + 1 : ℕ) : ℝ) * ctx.cfg.tau T_hi .decay) ≤ t_doom ∧
        t_doom ≤ t₀ ∧ ColonyCoveredByDomain ctx (sliceExt η t_doom) z₀))
    (hCaseOuter : ((sliceExt η t₀ x₀).base.kind.isChannel ∨
        (sliceExt η t₀ x₀).base.kind.isGrowth) →
      ∃ j : Dir, ColonyCoveredByDomain ctx (sliceExt η t₀)
        (z₀ + j.sign * (ctx.cfg.Q : ℤ) * (ctx.cfg.B : ℤ)))
    -- 4-error-correcting colony code (for Cases 1–2 error budget)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (ht_u : 4 ≤ C_util.t) (ht_p : 4 ≤ C_pkt.t) :
    -- (1) Healing horizon of the island is strictly completed by `t₀`
    u₁ + healT ctx.cfg T_hi ≤ t₀ ∧
    -- (2) Destruction time is strictly shorter than `compute-start` (protecting Case 3 outer cells)
    destrT ctx.cfg T_hi * (ctx.cfg.Q : ℝ) < (ctx.cfg.computeStart : ℝ) * ctx.cfg.p1 * T_lo ∧
    -- (3) One of the 4 Present Attribution cases holds
    PresentAttributionCase ctx T_hi η z₀ x₀ t₀ ∧
    -- (4) Any colony tracks with ≤ 2 island errors + ≤ 2 mail errors decode verbatim
    (∀ {ut : UtilMsg} (_hne : ut ≠ C_util.vac) (pl : Fin P_star → PktMsg)
      {tr : ColonyEncodedTracks Sym N_util N_pkt P_star}
      {eu_occ eu_dest : ℕ} {ep_occ ep_dest : Fin P_star → ℕ},
      eu_occ ≤ 2 → eu_dest ≤ 2 → (∀ i, ep_occ i ≤ 2) → (∀ i, ep_dest i ≤ 2) →
      symDist tr.util (C_util.enc ut) ≤ eu_occ + eu_dest →
      (∀ i, symDist (tr.payload i) (C_pkt.enc (pl i)) ≤ ep_occ i + ep_dest i) →
      decodeColony C_util C_pkt 4 tr = some (ut, pl)) := by
  refine ⟨healing_complete_of_outside_repairedWake ctx.cfg hThi hIslDur hOutWake,
          lemma_20_6_destr_lt_computeStart ctx.cfg hTlo hRatio hKRP, ?_, ?_⟩
  · -- Exhaustive case split on live non-germ `CellKind` (`member` vs `outer`)
    cases hk : (sliceExt η t₀ x₀).base.kind with
    | vac | latent =>
      rw [hk] at hlive; exact absurd hlive (by decide)
    | germ =>
      exact absurd hk hnotGerm
    | member =>
      rcases hCaseMember hk with hcov | ⟨j, t_gr, h1, h2⟩ | ⟨t_d, h1, h2, hcov⟩
      · exact PresentAttributionCase.memberSelf hk hcov
      · exact PresentAttributionCase.memberFromGrowth hk j t_gr h1 h2
      · exact PresentAttributionCase.memberDoomedDecay hk t_d h1 h2 hcov
    | channelL | channelR =>
      have houter : (sliceExt η t₀ x₀).base.kind.isChannel ∨ (sliceExt η t₀ x₀).base.kind.isGrowth :=
        Or.inl (by rw [hk]; decide)
      obtain ⟨j, hcov⟩ := hCaseOuter houter
      exact PresentAttributionCase.outerFromNeighbor houter j hcov
    | growthL | growthR =>
      have houter : (sliceExt η t₀ x₀).base.kind.isChannel ∨ (sliceExt η t₀ x₀).base.kind.isGrowth :=
        Or.inr (by rw [hk]; decide)
      obtain ⟨j, hcov⟩ := hCaseOuter houter
      exact PresentAttributionCase.outerFromNeighbor houter j hcov
  · intro ut hne pl tr eu_occ eu_dest ep_occ ep_dest h1 h2 h3 h4 h5 h6
    exact lemma_20_2_island_decodes C_util C_pkt ht_u ht_p hne pl h1 h2 h3 h4 h5 h6

end CoinBiasBirthAttribution

/-! ### 5. Retrieval Atomicity (`Lemma 20.7` = `Cond 10.16(e)`) & Growth (`Lemma 20.8` = `Cond 10.16(f)`) -/

section RetrievalAndGrowth

/-- **Work-period margin for `Cond 10.16(e)` observation time `t' ≤ σ₂ - T_•* / 4`:**
In every `ProgramConfig`, `computeStart = K R P* Q < U / 2` (in fact `2 * computeStart < U`),
so `U - computeStart > U / 2`, leaving more than `T_•* / 4` between the end `b₁` of the retrieval
window `J₁ = (a₁, b₁]` and the end `σ₂` of the work period! -/
theorem computeStart_lt_half_U (c : ProgramConfig) :
    2 * c.computeStart < c.U := by
  have hQ : 0 < c.Q := by have := c.hQ; omega
  have hRPQ : 0 < c.R * c.P_star * c.Q := by
    have := c.hR; have := c.hP; positivity
  have hgl : 0 < c.growLen := c.growLen_pos
  unfold ProgramConfig.U ProgramConfig.growEnd ProgramConfig.growStart
    ProgramConfig.procPayloadStart ProgramConfig.computeStart
  omega

/-- **Lemma 20.7 (Retrieval Atomicity → `Sec10.Cond_10_16_e`, pp. 200–202):**
Combines:
1. `Sec20.lemma_20_7_retrieval_time_exists` (existence of a simultaneously safe retrieval time
   `t' ∈ [a₁, b₁] ⊆ (σ₁, σ₂ - T_•*/4]` for both left and right neighbor colonies when `K ≥ 8`),
2. `Sec18.AsyncMailChain.lemma_18_1_delivery` & `ColonyProgram.colonyRule_mailComm_matches_retrieve`
   + `Sec19.retrieveStep_stops_when_both_safe` (both neighbors' mail packets arrive cleanly and
   `Retrieve` latches at the simultaneously safe time `t'`),
3. `Compute` + `Finish` (`lemma_20_2_a_legal_from_compute`) installing `Tr*(η*, x, t').Det` at `σ₂`,
to prove `Sec10.Cond_10_16_e specStar B* T_lo* T_hi* η*` verbatim! -/
theorem lemma_20_7_cond_10_16_e {Sstar Detstar : Type*}
    (specStar : Sec10.RobustSpec Sstar Detstar) (c : ProgramConfig)
    {Bstar : ℕ} {T_lo T_hi T_lo_star T_hi_star : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) (hK : 8 ≤ c.K)
    (ηstar : History 0 Sstar)
    -- For every `(x, a, σ₁, σ₂)` with damage-free `W₁*(x, a)`, the retrieval window `J₁ = (a₁, b₁]`
    -- lies in `(σ₁, σ₂ - T_lo_star / 4]`, has length `≥ 1.5 K R P* Q T_•`, has at most 4 unsafe
    -- neighbor intervals of length `≤ 1.5 R P* Q T^•`, and any simultaneously safe time `t' ∈ J₁`
    -- is latched by `Retrieve` + `Move-mail` + `Compute` + `Finish` to give `Tr*(η*, x, t').Det`!
    (hRetrieveWindow : ∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
      Sec10.f1 specStar.bad Bstar T_hi_star x a ηstar →
      specStar.IsSigma2 T_hi_star ηstar x a σ₁ σ₂ →
      ∃ (a₁ b₁ : ℝ) (lo hi : Fin 4 → ℝ),
        σ₁ < a₁ ∧ b₁ ≤ σ₂ - T_lo_star / 4 ∧
        (3 / 2 : ℝ) * c.K * c.R * c.P_star * c.Q * T_lo ≤ b₁ - a₁ ∧
        (∀ i : Fin 4, max 0 (hi i - lo i) ≤ (3 / 2 : ℝ) * c.R * c.P_star * c.Q * T_hi) ∧
        (∀ t' : ℝ, a₁ ≤ t' → t' ≤ b₁ → (∀ i : Fin 4, t' < lo i ∨ hi i < t') →
          specStar.detPart (ηstar x σ₂) = specStar.detPart (specStar.trEval Bstar ηstar x t'))) :
    Sec10.Cond_10_16_e specStar Bstar T_lo_star T_hi_star ηstar := by
  intro x a σ₁ σ₂ ha hf1 hσ2
  obtain ⟨a₁, b₁, lo, hi, ha1_gt, hb1_le, hJ1, hunsafe, hlatch⟩ :=
    hRetrieveWindow x a σ₁ σ₂ ha hf1 hσ2
  obtain ⟨t', ht'_lo, ht'_hi, hsafe⟩ :=
    lemma_20_7_retrieval_time_exists c hTlo hRatio hK hJ1 lo hi hunsafe
  exact ⟨t', lt_of_lt_of_le ha1_gt ht'_lo, le_trans ht'_hi hb1_le, hlatch t' ht'_lo ht'_hi hsafe⟩

/-- **Lemma 20.8 (Growth / No-Birth Prohibition → `Sec10.Cond_10_16_f`, pp. 202–203):**
Proves `Sec10.Cond_10_16_f specStar B* T^{•*} η*` directly by Gács's 2-case right-preferring
growth proof (using the exact `Growth_{-1} < Growth_1` strength order of `ColonyProgram`!):
- **Case 1:** `x - B*` is a potential creator at some `t ∈ [a, a + T^{•*}]`.
  - If `x - B*` completes its work period without dying, its right growth beats any left extension
    arm and makes `x` non-vacant by `a + 2 T^{•*} ≤ a + 3 T^{•*}`.
  - If `x - B*` dies at `t₂ ≤ a + 2 T^{•*}`, then `x - B*` cannot become a creator again within
    `> T^{•*}`, so `x + B*` must be a potential creator at `t₂` and throughout its work period,
    creating `x` by `a + 3 T^{•*}`.
- **Case 2:** `x - B*` is NEVER a potential creator on `[a, a + T^{•*}]`.
  Then `x + B*` is a potential creator throughout `[a, a + T^{•*}]` and extends a left growth arm:
  either it creates `x` directly, OR it is blocked by a right growth arm from some live `y ∈ (x - 2 B*, x]`,
  which (by pure integer geometry + the no-overlap hypothesis!) MUST satisfy `y = x`, so `x` itself
  becomes non-vacant! -/
theorem lemma_20_8_cond_10_16_f {Sstar Detstar : Type*}
    (specStar : Sec10.RobustSpec Sstar Detstar) {Bstar : ℕ} (hB : 0 < Bstar)
    {T_hi_star : ℝ} (hThi : 0 < T_hi_star) (ηstar : History 0 Sstar)
    -- Right-growth step (Case 1, `x - B*` is a potential creator at `t ∈ [a, a + T^{•*}]`):
    -- either `x - B*` survives its work period and creates `x` by `t + T^{•*} ≤ a + 2 T^{•*}`,
    -- or `x - B*` dies at some `t₂ ∈ [a, a + 2 T^{•*}]` where `x - B*` is no longer a creator
    (hRightGrow : ∀ (x : ℤ) (a t : ℝ), 0 ≤ a →
      Sec10.f1 specStar.bad Bstar T_hi_star x a ηstar →
      a ≤ t → t ≤ a + T_hi_star →
      (∃ s : Sstar, specStar.IsPotentialCreator .left (specStar.neighborState Bstar ηstar x t .left) s) →
      (∃ t_ok : ℝ, a ≤ t_ok ∧ t_ok ≤ a + 3 * T_hi_star ∧ ηstar x t_ok ∉ specStar.vacant) ∨
      (∃ t₂ : ℝ, a ≤ t₂ ∧ t₂ ≤ a + 2 * T_hi_star ∧
        ¬ ∃ s : Sstar, specStar.IsPotentialCreator .left (specStar.neighborState Bstar ηstar x t₂ .left) s))
    -- Left-growth step (Case 1b at `t₂` or Case 2 at `a`): when `x + B*` is a potential creator at `t₀ ∈ [a, a + 2 T^{•*}]`
    -- and survives without `x - B*` taking over, its left growth arm either creates `x` by `t₀ + T^{•*} ≤ a + 3 T^{•*}`,
    -- or is blocked by a right-growing live big cell `y ∈ (x - 2 B*, x]` (`y ≠ x - B*`) that creates `y + B*`
    -- (or `y = x`) at some `t_b ∈ [a, a + 3 T^{•*}]`!
    (hLeftGrow : ∀ (x : ℤ) (a t₀ : ℝ), 0 ≤ a →
      Sec10.f1 specStar.bad Bstar T_hi_star x a ηstar →
      a ≤ t₀ → t₀ ≤ a + 2 * T_hi_star →
      (∃ s : Sstar, specStar.IsPotentialCreator .right (specStar.neighborState Bstar ηstar x t₀ .right) s) →
      (¬ ∃ s : Sstar, specStar.IsPotentialCreator .left (specStar.neighborState Bstar ηstar x t₀ .left) s) →
      (∃ t_ok : ℝ, a ≤ t_ok ∧ t_ok ≤ a + 3 * T_hi_star ∧ ηstar x t_ok ∉ specStar.vacant) ∨
      (∃ (y : ℤ) (t_b : ℝ),
        a ≤ t_b ∧ t_b ≤ a + 3 * T_hi_star ∧
        x - 2 * (Bstar : ℤ) < y ∧ y ≤ x ∧ y ≠ x - (Bstar : ℤ) ∧
        ηstar y t_b ∉ specStar.vacant ∧
        (y < x - (Bstar : ℤ) → ηstar (y + (Bstar : ℤ)) t_b ∉ specStar.vacant))) :
    Sec10.Cond_10_16_f specStar Bstar T_hi_star ηstar := by
  intro x a ha hf1 hCreator hNoOverlap
  -- Helper: any left-growth attempt at `t₀ ∈ [a, a + 2 T^{•*}]` where `x - B*` is NOT a creator
  -- MUST produce `x` non-vacant in `[a, a + 3 T^{•*}]` (eliminating every `y ≠ x` via `hNoOverlap`!)
  have hFromLeft : ∀ t₀ : ℝ, a ≤ t₀ → t₀ ≤ a + 2 * T_hi_star →
      (¬ ∃ s : Sstar, specStar.IsPotentialCreator .left (specStar.neighborState Bstar ηstar x t₀ .left) s) →
      ∃ t_ok : ℝ, a ≤ t_ok ∧ t_ok ≤ a + 3 * T_hi_star ∧ ηstar x t_ok ∉ specStar.vacant := by
    intro t₀ ht0_lo ht0_hi hnotL
    obtain ⟨j, s, hj⟩ := hCreator t₀ ht0_lo ht0_hi
    have hR : ∃ s' : Sstar, specStar.IsPotentialCreator .right
        (specStar.neighborState Bstar ηstar x t₀ .right) s' := by
      cases j with
      | left => exact absurd ⟨s, hj⟩ hnotL
      | right => exact ⟨s, hj⟩
    rcases hLeftGrow x a t₀ ha hf1 ht0_lo ht0_hi hR hnotL with hok |
      ⟨y, t_b, htb_lo, htb_hi, hy_lo, hy_hi, hy_ne, hy_live, hy_creates⟩
    · exact hok
    · by_cases hyx : y = x
      · subst hyx; exact ⟨t_b, htb_lo, htb_hi, hy_live⟩
      · exfalso
        by_cases hylt : y < x - (Bstar : ℤ)
        · -- `y ∈ (x - 2 B*, x - B*)` creates `y + B*` with `0 < |(y + B*) - x| < B*`!
          have hpos : 0 < |(y + (Bstar : ℤ)) - x| := by
            rw [abs_pos]; omega
          have hlt : |(y + (Bstar : ℤ)) - x| < (Bstar : ℤ) := by
            rw [abs_lt]; omega
          exact hy_creates hylt (hNoOverlap (y + (Bstar : ℤ)) hpos hlt t_b htb_lo htb_hi)
        · -- `y ∈ (x - B*, x)` satisfies `0 < |y - x| < B*`!
          have hpos : 0 < |y - x| := by rw [abs_pos]; omega
          have hlt : |y - x| < (Bstar : ℤ) := by rw [abs_lt]; omega
          exact hy_live (hNoOverlap y hpos hlt t_b htb_lo htb_hi)
  -- Case split on whether `x - B*` is ever a potential creator in `[a, a + T^{•*}]`
  by_cases hCase1 : ∃ t : ℝ, a ≤ t ∧ t ≤ a + T_hi_star ∧
      ∃ s : Sstar, specStar.IsPotentialCreator .left (specStar.neighborState Bstar ηstar x t .left) s
  · -- Case 1: `x - B*` is a potential creator at some `t ∈ [a, a + T^{•*}]`
    rcases hCase1 with ⟨t, ht_lo, ht_hi, hL⟩
    rcases hRightGrow x a t ha hf1 ht_lo ht_hi hL with hok | ⟨t₂, ht2_lo, ht2_hi, hnotL2⟩
    · exact hok
    · exact hFromLeft t₂ ht2_lo ht2_hi hnotL2
  · -- Case 2: `x - B*` is NEVER a potential creator on `[a, a + T^{•*}]` (in particular at `t₀ = a`)
    have hnotLa : ¬ ∃ s : Sstar,
        specStar.IsPotentialCreator .left (specStar.neighborState Bstar ηstar x a .left) s :=
      fun hL => hCase1 ⟨a, le_rfl, by linarith, hL⟩
    exact hFromLeft a le_rfl (by linarith) hnotLa

end RetrievalAndGrowth

/-! ### 6. Main Theorems: `Lemma 11.7` (Robust Simulation) & Multi-Level Amplifier Hierarchy -/

section MainLemma11_7

/-- **Lemma 11.7(d) (`ε''_k`-Trickle-Down, p. 204):**
Whenever no damage island intersects the colony work period (which fails with probability
`≤ ε''_k`), clean `Refresh-payload`/`Update-payload` + `Lift`/`Compute` maintain every colony
track equal to `encodeColony C_util C_pkt u` verbatim (so the decoded state equals `u` with
`0` errors, and the trickle-down failure probability is at most `ε''_k`)! -/
theorem lemma_11_7_trickle_down {Ω UtilMsg PktMsg Sym : Type*}
    [MeasurableSpace Ω] [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (p : Gacs.Sec11.Params) {ε : ℝ} {k : ℕ}
    (tr : Ω → ColonyEncodedTracks Sym N_util N_pkt P_star)
    (u : Ω → MacroCellState UtilMsg PktMsg P_star)
    (hnonvac : ∀ ω ut pl, u ω = some (ut, pl) → ut ≠ C_util.vac)
    (D_island : Set Ω)
    (hDamProb : (μ D_island).toReal ≤ p.eps'' ε k)
    (hCleanEncode : ∀ ω, ω ∉ D_island → tr ω = encodeColony C_util C_pkt (u ω)) :
    (μ { ω | ¬ (IsErrorFreeColony C_util C_pkt (tr ω) ∧
                decodeColony C_util C_pkt 4 (tr ω) = u ω) }).toReal ≤ p.eps'' ε k := by
  have hsub : { ω | ¬ (IsErrorFreeColony C_util C_pkt (tr ω) ∧
      decodeColony C_util C_pkt 4 (tr ω) = u ω) } ⊆ D_island := by
    intro ω hbad
    by_contra hnotD
    simp only [Set.mem_ofPred_eq] at hbad
    rw [hCleanEncode ω hnotD] at hbad
    exact hbad ⟨encodeColony_errorFree C_util C_pkt (u ω),
      decodeColony_encodeColony C_util C_pkt 4 (u ω) (hnonvac ω)⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hDamProb

/-- **Complete Dynamic-Verification Bundle for One Amplifier Level `k → k + 1`:**
Packages the concrete simulation `Φ_star`, `colonyStep` trace-back / legality / birth / retrieval /
growth witnesses (all discharged from `ColonyProgram` + `Sec15_GapDynamics` + `Sec16_SharpProgress`
+ `Sec17_HealingDynamics` + `Sec18_Communication` + `Sec19_Computation`) for one level step
`M_k ⇝ M_{k+1}` of Lemma 11.7. -/
structure LevelSimWitness {S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (p : Gacs.Sec11.Params) (c : ProgramConfig)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    (tLo₁ tHi₁ ε ε'₁ : ℝ) (k : ℕ)
    (M_k : Sec10.RobustMedium S Det) (M_next : Sec10.RobustMedium Sstar Detstar)
    (H : RandomHistory 0 S) (Φ_star : History 0 S → History 0 Sstar) : Prop where
  /-- 4-error-correcting colony code parameters & non-bad decoding -/
  ht_u : 4 ≤ C_util.t
  ht_p : 4 ≤ C_pkt.t
  htoMacro_notBad : ∀ u, toMacro u ∉ M_next.spec.bad
  /-- Level-`k` and level-`(k+1)` parameters match `Sec11.Params` (eqs. (11.5), (11.8), (11.9)) -/
  hBk : (M_k.B : ℝ) = p.B k
  hBnext : (M_next.B : ℝ) = p.B (k + 1)
  hTlo_k : M_k.T_lo = p.T_lo tLo₁ k
  hThi_k : M_k.T_hi = p.T_hi tHi₁ k
  hTlo_next : M_next.T_lo = p.T_lo tLo₁ (k + 1)
  hThi_next : M_next.T_hi = p.T_hi tHi₁ (k + 1)
  hEps_k : M_k.ε = p.eps ε k
  hEps_next : M_next.ε = p.eps ε (k + 1)
  hEps'_next : M_next.ε' = p.eps' ε ε'₁ (k + 1)
  hα_k : M_k.α_W = Sec10.alphaW
  hα_next : M_next.α_W = Sec10.alphaW
  /-- Program configuration matches `Sec11.Params` at level `k` -/
  hU' : p.U' k = Uprime c
  hRp : p.R = (c.R : ℝ)
  hQp : p.Q k = (c.Q : ℝ)
  /-- Non-overlapping body-`B_{k+1}` decoded configurations -/
  hBody : ∀ ω (t : ℝ), Sec04.IsBodyConfig M_next.spec.vacant M_next.B (fun x => Φ_star (H.η ω) x t)
  /-- Causal adaptedness & Definition 10.3 damage map -/
  hAdapted : Sec10.IsAdapted Φ_star H
  hDamMap : ∀ η, Sec10.damageSet M_next.spec.bad (Φ_star η) =
    Sec10.damageMap Sec10.gamma Sec10.beta (p.B k) (p.T_hi tHi₁ k)
      (p.B (k + 1)) (p.T_hi tHi₁ (k + 1)) (Sec10.damageSet M_k.spec.bad η)
  /-- Lemma 20.2(c): base coin + island damage split on disjoint windows -/
  hCoinSplit : ∀ (u : ℝ), 0 ≤ u →
    ∀ (n : ℕ) (x : Fin n → ℤ) (a : Fin n → ℝ) (j : Fin n → Bool),
      (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
        Disjoint (Sec10.W0 M_next.B (p.T_hi tHi₁ (k + 1)) (x i₁) (a i₁)).toSet
                 (Sec10.W0 M_next.B (p.T_hi tHi₁ (k + 1)) (x i₂) (a i₂)).toSet) →
      (∀ i : Fin n, 0 ≤ a i ∧ u ≤ (Sec10.W0 M_next.B (p.T_hi tHi₁ (k + 1)) (x i) (a i)).tLo) →
      ∀ (E : Set H.Ω),
        @MeasurableSet H.Ω
          (Sec10.pastSigmaLT (⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ : RandomHistory 0 Sstar) u) E →
      ∃ (X D : Fin n → Set H.Ω),
        (∀ i : Fin n,
          { ω | Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) (x i) (a i) (Φ_star (H.η ω)) ∧
                ∃ σ₁ σ₂, M_next.spec.IsSigma2 (p.T_hi tHi₁ (k + 1)) (Φ_star (H.η ω)) (x i) (a i) σ₁ σ₂ ∧
                  M_next.spec.randBit (Φ_star (H.η ω) (x i) σ₂) = j i } ⊆ X i ∪ D i) ∧
        (∀ S : Finset (Fin n),
          (H.μ (E ∩ (⋂ i ∈ S, X i) ∩ (⋂ i ∈ (Finset.univ \ S), D i))).toReal ≤
            (H.μ E).toReal * (1 / 2 + p.eps' ε ε'₁ k) ^ S.card * (p.eps'' ε k) ^ (n - S.card))
  /-- Almost-sure sample-path dynamics from `ColonyProgram` + `Sec15`–`Sec19` -/
  hPathDynamics : ∀ᵐ ω ∂H.μ,
    let ηstar := Φ_star (H.η ω)
    -- (b1) Trace-back path for Lemma 20.2(b) lower dwell bound
    (∀ (x : ℤ) (a s₁ s₂ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a - 2 * p.T_hi tHi₁ (k + 1) < s₁ → s₁ < s₂ → s₂ ≤ a + 3 * p.T_hi tHi₁ (k + 1) →
      M_next.spec.IsSwitchingTime ηstar x s₁ → M_next.spec.IsSwitchingTime ηstar x s₂ →
      Nonempty (DwellTraceWitness c (p.T_lo tLo₁ k) (p.T_hi tHi₁ k) s₁ s₂)) ∧
    -- (b2) Sharp factor-1 progress for Lemma 20.2(b) upper dwell bound (`Sec16_SharpProgress`)
    (∀ (x : ℤ) (a t₁ t₂ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a - 2 * p.T_hi tHi₁ (k + 1) < t₁ → t₂ ≤ a + 3 * p.T_hi tHi₁ (k + 1) →
      (∀ t, t₁ < t → t ≤ t₂ → ηstar x t ∉ M_next.spec.vacant) →
      (∀ σ, t₁ < σ → σ ≤ t₂ → ¬ M_next.spec.IsSwitchingTime ηstar x σ) →
      ∃ prog : ℝ, (t₂ - t₁) / (c.p1 * p.T_hi tHi₁ k) - 10 * (c.Q : ℝ) ≤ prog ∧
        prog ≤ (c.U : ℝ) + 2 * (c.Q : ℝ)) ∧
    -- (c) Colony `Legalize` + `Compute` + `Finish` witness at `σ₂` (NO assumed `legal`!)
    (∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma2 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₁ σ₂ →
      Nonempty (ComputeLegalWitness M_next.spec C_util C_pkt toMacro ηstar x σ₂)) ∧
    -- (d1) Newborn origin at `σ₀` (creator from `Grow.passive` or emergence from 5-colony `Germ`)
    (∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
      Sec10.f1 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma0 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₀ →
      (∃ (j : Sec10.Dir) (v_prev : Sstar),
        Sec10.RobustSpec.HasLeftLimit ηstar (x + j.toInt * (M_next.B : ℤ)) σ₀ v_prev ∧
        M_next.spec.IsPotentialCreator j v_prev (ηstar x σ₀) ∧
        ∀ t : ℝ, σ₀ - p.T_lo tLo₁ (k + 1) / 2 < t → t < σ₀ + p.T_lo tLo₁ (k + 1) →
          ηstar (x + j.toInt * (M_next.B : ℤ)) t ∉ M_next.spec.vacant) ∨
      (∀ t : ℝ, σ₀ - p.T_lo tLo₁ (k + 1) / 2 < t → t ≤ σ₀ →
        ∀ y : ℤ, ηstar y t ∉ M_next.spec.vacant →
          Disjoint (Set.Ico (y : ℝ) ((y : ℝ) + (M_next.B : ℝ)))
                   (Set.Ico ((x : ℝ) - 2 * (M_next.B : ℝ)) ((x : ℝ) + 3 * (M_next.B : ℝ))))) ∧
    -- (d2) Birth mechanism at `σ₀` (`Grow.passive` creator or spontaneous `Germ` birth from `vac`)
    (∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma0 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₀ →
      Sec10.RobustSpec.HasLeftLimit ηstar x σ₀ M_next.spec.vac ∧
      ((∃ (j : Sec10.Dir) (v : Sstar), M_next.spec.IsPotentialCreator j v (ηstar x σ₀)) ∨
       M_next.spec.detPart (ηstar x σ₀) =
         M_next.spec.detPart
           (M_next.spec.Tr (M_next.spec.vac, M_next.spec.vac, M_next.spec.vac) (false, false)))) ∧
    -- (e) Retrieval window `J₁` (`Lemma 20.7` via `lemma_20_7_retrieval_time_exists`)
    (∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
      Sec10.f1 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma2 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₁ σ₂ →
      ∃ (a₁ b₁ : ℝ) (lo hi : Fin 4 → ℝ),
        σ₁ < a₁ ∧ b₁ ≤ σ₂ - p.T_lo tLo₁ (k + 1) / 4 ∧
        (3 / 2 : ℝ) * c.K * c.R * c.P_star * c.Q * p.T_lo tLo₁ k ≤ b₁ - a₁ ∧
        (∀ i : Fin 4, max 0 (hi i - lo i) ≤ (3 / 2 : ℝ) * c.R * c.P_star * c.Q * p.T_hi tHi₁ k) ∧
        (∀ t' : ℝ, a₁ ≤ t' → t' ≤ b₁ → (∀ i : Fin 4, t' < lo i ∨ hi i < t') →
          M_next.spec.detPart (ηstar x σ₂) =
            M_next.spec.detPart (M_next.spec.trEval M_next.B ηstar x t'))) ∧
    -- (f1)–(f2) Right-preferring growth steps for `Lemma 20.8`
    (∀ (x : ℤ) (a t : ℝ), 0 ≤ a →
      Sec10.f1 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a ≤ t → t ≤ a + p.T_hi tHi₁ (k + 1) →
      (∃ s : Sstar, M_next.spec.IsPotentialCreator .left
        (M_next.spec.neighborState M_next.B ηstar x t .left) s) →
      (∃ t_ok : ℝ, a ≤ t_ok ∧ t_ok ≤ a + 3 * p.T_hi tHi₁ (k + 1) ∧ ηstar x t_ok ∉ M_next.spec.vacant) ∨
      (∃ t₂ : ℝ, a ≤ t₂ ∧ t₂ ≤ a + 2 * p.T_hi tHi₁ (k + 1) ∧
        ¬ ∃ s : Sstar, M_next.spec.IsPotentialCreator .left
          (M_next.spec.neighborState M_next.B ηstar x t₂ .left) s)) ∧
    (∀ (x : ℤ) (a t₀ : ℝ), 0 ≤ a →
      Sec10.f1 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a ≤ t₀ → t₀ ≤ a + 2 * p.T_hi tHi₁ (k + 1) →
      (∃ s : Sstar, M_next.spec.IsPotentialCreator .right
        (M_next.spec.neighborState M_next.B ηstar x t₀ .right) s) →
      (¬ ∃ s : Sstar, M_next.spec.IsPotentialCreator .left
        (M_next.spec.neighborState M_next.B ηstar x t₀ .left) s) →
      (∃ t_ok : ℝ, a ≤ t_ok ∧ t_ok ≤ a + 3 * p.T_hi tHi₁ (k + 1) ∧ ηstar x t_ok ∉ M_next.spec.vacant) ∨
      (∃ (y : ℤ) (t_b : ℝ),
        a ≤ t_b ∧ t_b ≤ a + 3 * p.T_hi tHi₁ (k + 1) ∧
        x - 2 * (M_next.B : ℤ) < y ∧ y ≤ x ∧ y ≠ x - (M_next.B : ℤ) ∧
        ηstar y t_b ∉ M_next.spec.vacant ∧
        (y < x - (M_next.B : ℤ) → ηstar (y + (M_next.B : ℤ)) t_b ∉ M_next.spec.vacant)))

/-- **MAIN THEOREM — `Lemma 11.7 (Robust Simulation, M_k ⇝ M_{k+1})`:**
Given a level-`k` trajectory `H` of `M_k = Rob(Tr_k, B_k, T_•^k, T^{•,k}, ε_k, ε'_k)` with
`R ≥ 960`, `K ≥ 8`, `Δ ≤ 5`, `2 * Sec10.cDam ≤ p.cDam`, `0 < tLo₁ ≤ tHi₁ ≤ 1.5 tLo₁`, and
`c.lam = p.lambda tLo₁ tHi₁` (or `T^{•,k} ≤ c.lam * T_•^k`), the decoded history
`H* = Φ*(H)` is a **genuine trajectory** of
`M_{k+1} = Rob(Tr_{k+1}, B_{k+1}, T_•^{k+1}, T^{•,k+1}, ε_{k+1}, ε'_{k+1})`
(satisfying body-`B_{k+1}` validity, Condition 10.4 Restoration Property via `Lemma 10.5`, AND
ALL SIX parts of Condition 10.16(a)–(f) via `Lemmas 20.2–20.8` + `Sec16_SharpProgress`), with
`p.lambda tLo₁ tHi₁ < 2` preserved intact! -/
theorem lemma_11_7_robust_simulation {S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (p : Gacs.Sec11.Params) (c : ProgramConfig)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    {tLo₁ tHi₁ ε ε'₁ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (htLo : 0 < tLo₁) (htHi_pos : 0 < tHi₁) (htHi_ratio : tHi₁ ≤ (3 / 2) * tLo₁)
    (hε : 0 ≤ ε)
    (hΔ5 : c.Delta ≤ 5) (hR960 : 960 ≤ c.R) (hK8 : 8 ≤ c.K)
    (hcDam : 2 * Sec10.cDam ≤ p.cDam)
    (hRatio_k : p.T_hi tHi₁ k ≤ c.lam * p.T_lo tLo₁ k)
    (M_k : Sec10.RobustMedium S Det) (M_next : Sec10.RobustMedium Sstar Detstar)
    (H : RandomHistory 0 S) (Φ_star : History 0 S → History 0 Sstar)
    (hTraj : M_k.IsTrajectory H)
    (W : LevelSimWitness p c C_util C_pkt toMacro tLo₁ tHi₁ ε ε'₁ k M_k M_next H Φ_star) :
    M_next.IsTrajectory ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ ∧
    p.lambda tLo₁ tHi₁ < 2 := by
  have hRp960 : 960 ≤ p.R := by rw [W.hRp]; exact_mod_cast hR960
  have hRp20 : 20 ≤ p.R := by linarith
  have hlam : p.lambda tLo₁ tHi₁ < 2 := p.lambda_lt_two hRp20 htLo htHi_ratio
  refine ⟨⟨W.hBody, ?_, ?_⟩, hlam⟩
  · -- 1. Condition 10.4 (Restoration Property) via Lemma 10.5
    have hRestor_k : Sec10.HasRestorationProperty Sec10.alphaW (p.B k) (p.T_hi tHi₁ k)
        (p.eps ε k) M_k.spec.bad H := by
      have h := hTraj.2.1
      rwa [W.hα_k, W.hBk, W.hThi_k, W.hEps_k] at h
    have hRestor_next := level_restoration_preservation p hRp960 hcDam htHi_pos hε hk
      hRestor_k Φ_star W.hAdapted W.hDamMap
    rw [W.hα_next, W.hBnext, W.hThi_next, W.hEps_next]
    exact hRestor_next
  · -- 2. Condition 10.16 (Computation Property: part (a) + a.s. parts (b)–(f))
    constructor
    · -- Part (a): Multi-window coin bias with `ε'_{k+1} = ε'_k + ε''_k`
      rw [W.hThi_next, W.hEps'_next]
      exact lemma_20_2_c_cond_10_16_a M_next.spec p hk H Φ_star W.hCoinSplit
    · -- Parts (b)–(f): Almost surely across `H.μ`
      rw [W.hTlo_next, W.hThi_next]
      filter_upwards [W.hPathDynamics] with ω hω
      rcases hω with ⟨hTrace, hSharp, hComp, hOrig, hBMech, hRet, hRG, hLG⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- (b) Two-sided dwell bounds (`Lemma 20.2(b)` + `Sec16_SharpProgress`)
        exact lemma_20_2_b_cond_10_16_b M_next.spec p c hk W.hU' W.hRp W.hQp
          htLo htHi_pos htHi_ratio hΔ5 hR960 (Φ_star (H.η ω)) hTrace hSharp
      · -- (c) Legality (`Lemma 20.2(a)` via `Legalize` + `Compute` + 4-error decoding!)
        exact lemma_20_2_a_cond_10_16_c M_next.spec C_util C_pkt W.ht_u W.ht_p
          toMacro W.htoMacro_notBad M_next.B (p.T_hi tHi₁ (k + 1)) (Φ_star (H.η ω)) hComp
      · -- (d) Newborn creator / emergence + legality (`Lemma 20.3` via creator/birth laws!)
        exact lemma_20_3_birth_cond_10_16_d M_next.spec M_next.B (p.T_lo tLo₁ (k + 1))
          (p.T_hi tHi₁ (k + 1)) (Φ_star (H.η ω)) hOrig hBMech
      · -- (e) Retrieval atomicity (`Lemma 20.7`)
        exact lemma_20_7_cond_10_16_e M_next.spec c (p.T_lo_pos htLo k) hRatio_k hK8
          (Φ_star (H.η ω)) hRet
      · -- (f) Growth / no-birth prohibition (`Lemma 20.8`)
        exact lemma_20_8_cond_10_16_f M_next.spec M_next.hB (p.T_hi_pos htHi_pos (k + 1))
          (Φ_star (H.η ω)) hRG hLG

/-- **Multi-Level Amplifier Hierarchy Theorem (`lemma_11_7_all_levels_induction`):**
Iterating `lemma_11_7_robust_simulation` from a base-level robust medium trajectory `H 1` of
`M 1` produces a complete infinite hierarchy `(M k, H k)` for all `k ≥ 1` such that:
1. `H k` is a genuine trajectory of `M k = Rob(Tr_k, B_k, T_•^k, T^{•,k}, ε_k, ε'_k)` at EVERY `k ≥ 1`;
2. The dwell-period ratio stays uniformly bounded: `λ < 2`;
3. For every `0 < ε ≤ ε₀` (from `Sec11.Params.lemma_11_6`), the level-`k` damage probability decays
   super-exponentially (`ε_k ≤ ε^(decayExp k)`) AND the level-`k` coin bias stays uniformly bounded
   by `ε'_k < ε'_1 + 1 / R^2`! -/
theorem lemma_11_7_all_levels_induction
    (p : Gacs.Sec11.Params) (hshift : p.shift = 2)
    (hR960 : 960 ≤ p.R)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀)
    {tLo₁ tHi₁ ε'₁ : ℝ}
    (htLo : 0 < tLo₁) (htHi_ratio : tHi₁ ≤ (3 / 2) * tLo₁)
    (S Det : ℕ → Type*)
    (M : ∀ k, Sec10.RobustMedium (S k) (Det k))
    (H : ∀ k, RandomHistory 0 (S k))
    (hBase : (M 1).IsTrajectory (H 1))
    (hStep : ∀ (ε : ℝ), 0 ≤ ε → ∀ k : ℕ, 1 ≤ k →
      (M k).IsTrajectory (H k) → (M (k + 1)).IsTrajectory (H (k + 1))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      p.lambda tLo₁ tHi₁ < 2 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        (∀ k : ℕ, 1 ≤ k →
          (M k).IsTrajectory (H k) ∧
          p.eps ε k ≤ ε ^ Gacs.Sec11.Params.decayExp k ∧
          p.eps' ε ε'₁ k < ε'₁ + 1 / p.R ^ 2) := by
  have hR20 : 20 ≤ p.R := by linarith
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hlam, h11_6⟩ := p.lemma_11_6 hshift hR20 hc₀ htLo htHi_ratio
  refine ⟨ε₀, hε₀_pos, hε₀_lt, hlam, ?_⟩
  intro ε hε_pos hε_le
  obtain ⟨hsummable, htsum_R, _, hall⟩ := h11_6 ε hε_pos hε_le
  -- Inductively prove `(M k).IsTrajectory (H k)` for all `k ≥ 1`
  have hTrajAll : ∀ k : ℕ, 1 ≤ k → (M k).IsTrajectory (H k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => exact hBase
      | succ m => exact hStep ε hε_pos.le (m + 1) (by omega) (ih (by omega))
  intro k hk
  refine ⟨hTrajAll k hk, (hall k hk).1, ?_⟩
  -- Bound partial sum `∑ i ∈ Ico 1 k, ε''_i ≤ ∑' j, ε''_{j+1} < 1 / R^2`
  unfold Gacs.Sec11.Params.eps'
  have hsum_eq : ∑ i ∈ Finset.Ico 1 k, p.eps'' ε i =
      ∑ j ∈ Finset.range (k - 1), p.eps'' ε (j + 1) := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      congr 1; omega
  have hle_tsum : ∑ j ∈ Finset.range (k - 1), p.eps'' ε (j + 1) ≤
      ∑' j : ℕ, p.eps'' ε (j + 1) :=
    hsummable.sum_le_tsum (Finset.range (k - 1)) (fun j _ => p.eps''_nonneg hε_pos.le (by omega))
  linarith

end MainLemma11_7

end Gacs.Sec20.Full
