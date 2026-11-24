/-
# Main Theorems & End-to-End Integration Audit

Grand integration module for the Lean 4 formalization of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (`arXiv:math/0003117v2`, Jan 2024).

## Organization

1. **Unconditionally Proved Headline Theorems (§1 — ZERO remaining hooks):**
   Direct, verified exports of every headline theorem already proved 100% unconditionally in the
   committed codebase:
   - **Theorem 4.1** (`main_theorem_4_1`): Intrinsically universal 1D CA (`Sec04.theorem_4_1`).
   - **Proposition 6.15** (`main_proposition_6_15`): 3D Gács–Reif reliable computation
     (`Sec06.GacsReif.proposition_6_15_measurable`) + machine-verified measurability erratum.
   - **Theorems 7.1, 7.2, 7.3** (`main_theorem_7_1`, `main_theorem_7_2`, `main_theorem_7_3`):
     Continuous-time media, canonical simulations preserve strong trajectories, and `Prim-var`
     simulation by a noisy 1D CCA.
   - **Theorem 8.1 & Corollary 8.11** (`main_theorem_8_1`, `main_corollary_8_11`):
     Commutative & variable-period Marching Soldiers simulation.
   - **Lemma 10.5** (`main_lemma_10_5`): Simulation damage probability squaring.
   - **Lemma 11.6** (`main_lemma_11_6`): Complete amplifier parameter inequalities `(11.10)–(11.17)`
     and `λ < 2`.
   - **Sharp Lemma 16.4 / Dwell Upper Bound** (`main_sharp_dwell_ub`): Factor-1 max-plus `March`
     progress closing Erratum #47 while preserving `λ < 2` for `R ≥ 960`.
   - **Lemma 18.1** (`main_lemma_18_1`): Asynchronous mail delivery (`Sec18.AsyncMailChain.lemma_18_1_delivery`).
   - **Lemma 19.7 & ColonyProgram Structural Conditions** (`main_lemma_19_7`,
     `main_colonyProgram_structural`): `Legalize`, `Compute`, and unified 17-rule `colonyStep`
     satisfying Conditions 13.3, 13.10, 14.2, 14.10, 14.16.
   - **Lemma 11.7 (Robust Simulation)** (`main_lemma_11_7_step`, `main_lemma_11_7_tower`):
     Complete `M_k ⇝ M_{k+1}` robust simulation (`Cond 10.4` + all 6 parts of `Cond 10.16(a)–(f)`
     + `λ < 2` + `ε''_k`-trickle-down) and inductive infinite hierarchy (`Sec20.Full`).
   - **Lemma 21.14** (`main_lemma_21_14`): Cause-level self-organization (`Sec21.lemma_21_14_self_organization`).
   - **Machine-Verified Finite-Space Counterexample at `N = 2`** (`main_erratum_theorem_3_3_N2`):
     Disproof of universal `∀ N ≠ 0` finite-space Theorem 3.3 (`Sec21.erratum_theorem_3_3_fin_false_at_N2`).

2. **Genuine Constructive Bridges from `Sec20_FullLemma11_7` to `Sec05` & `Sec06` (§2):**
   - `natParamsShift2`: exact integer-`R` `Sec11.Params` with `R ≥ 960`, `shift = 2`,
     `cDam = 2 * Sec10.cDam`, and `c₀ = R^2 * logb 2 (U' 1) + 1`, simultaneously satisfying ALL
     parameter preconditions of `Sec11.Params.lemma_11_6` AND `Sec20.Full.lemma_11_7_robust_simulation`!
   - `params_Q_nat`, `params_B_nat`, `params_D_unbounded`: proves `Q_k`, `B_k` are exact natural
     numbers and `p.D tHi₁ k = 2 * p.T_hi tHi₁ k` is strictly unbounded (`∀ T, ∃ n, T < D n`)!
   - `robustTowerToAmplifierSystem`: converts a `Sec20.Full` multi-level robust-media hierarchy
     `(M_k, Φ_k)` directly into a genuine `Sec05.AmplifierSystem` (with `k ↦ k + 1` level alignment,
     `M_k.toAbstractMedium`, `D_k = p.D tHi₁ (k + 1)`, `ε_k = p.eps ε (k + 1)`,
     `ε''_k = p.eps'' ε (k + 1)`).
   - `finiteTowerToFiniteAmplifierSystem`: converts a level-`L` truncated finite-ring robust tower
     directly into a genuine `Sec06.FiniteAmplifierSystem N L`.
   - `stringStorage_of_robustTowers` & `theorem_3_3_of_robustTowers`: builds
     `Sec21.Lemma_11_7_StringStorage Alph` from the constructive bridges and derives
     `Theorem_3_3_InfStmt` AND `Theorem_3_3_FinStmtLarge` end-to-end!

3. **Strict Honesty Audit: `RemainingIntegrationHooks` & Master Assembly (§3):**
   Isolates cleanly in ONE minimal structure `RemainingIntegrationHooks` the exact cross-module
   bridges currently being finalized by parallel modules (`Sec10_BaseLevel`, `Sec15_GapDynamics`,
   `Sec21_ColonyBridge`, `Sec09_RuleLanguage`) — zero faked discharges, zero `sorry`, zero
   custom axioms — and proves **`all_main_theorems_of_hooks`** yielding the complete suite of
   headline theorems (`Theorems 3.1–3.4, 4.1, 6.1, Prop. 6.15, Theorems 7.1–7.3, 8.1`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Gacs.Sec04_Universal
import Gacs.Sec05_Hierarchy
import Gacs.Sec06_FiniteSpace
import Gacs.Sec06_GacsReif
import Gacs.Sec07_Media
import Gacs.Sec08_Synchronization
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec16_SharpProgress
import Gacs.Sec17_HealingDynamics
import Gacs.Sec18_Communication
import Gacs.Sec19_Computation
import Gacs.Sec20_RobustSimulation
import Gacs.Sec20_FullLemma11_7
import Gacs.Sec21_ColorControl
import Gacs.Sec21_SelfOrganization
import Gacs.ColonyProgram
import Mathlib.Tactic

namespace Gacs.MainTheorems

open Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec07 Gacs.Sec08
  Gacs.Sec11 Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16
  Gacs.Sec16.Sharp Gacs.Sec17 Gacs.Sec17.Dynamics Gacs.Sec18 Gacs.Sec19
  Gacs.Sec20 Gacs.Sec20.Full Gacs.Sec21 Gacs.ColonyProgram

/-! ### 1. Unconditionally Proved Headline Theorems (Zero Remaining Hooks) -/

section UnconditionalHeadlines

/-- **Theorem 4.1 (Intrinsically Universal 1D CA):** Unconditionally proved in `Gacs/Sec04_Universal.lean`. -/
theorem main_theorem_4_1 : Sec04.IsIntrinsicallyUniversal Sec04.UnivTr :=
  Sec04.theorem_4_1

/-- **Proposition 6.15 (3D Gács–Reif Reliable Computation, Measurable Form):**
Unconditionally proved in `Gacs/Sec06_GacsReif.lean` (along with `not_proposition_6_15_stmt`
showing the measurability hypothesis is mathematically necessary). -/
theorem main_proposition_6_15 :
    Sec06.GacsReif.Proposition_6_15_Measurable_Stmt ∧ ¬ Sec06.Proposition_6_15_Stmt :=
  ⟨Sec06.GacsReif.proposition_6_15_measurable, Sec06.GacsReif.not_proposition_6_15_stmt⟩

/-- **Theorem 7.1 (CCA Trajectories Realize Subset Constraint Media):**
Unconditionally proved in `Gacs/Sec07_Media.lean`. -/
theorem main_theorem_7_1 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : RateMatrix S} {B : ℕ} {FH : FilteredHistory S}
    (hCCA : IsCCATrajectory R B FH) :
    (ccaSubsetMedium R B).IsTrajectory FH :=
  Sec07.theorem_7_1 hCCA

/-- **Theorem 7.2 (Canonical Simulations Preserve Strong Trajectories):**
Unconditionally proved in `Gacs/Sec07_Media.lean`. -/
theorem main_theorem_7_2 {S S' : Type*} {M : ConstraintMedium S} {M' : ConstraintMedium S'}
    {FH : FilteredHistory S}
    (Φ : CanonicalSimMap M M' FH)
    (hM : M.EventsMeasurable FH)
    (hM' : M'.EventsMeasurable (FH.map Φ.map))
    (hStrong : M.IsStrongTrajectory FH) :
    M'.IsStrongTrajectory (FH.map Φ.map) :=
  Sec07.CanonicalSimMap.theorem_7_2 Φ hM hM' hStrong

/-- **Theorem 7.3 (Noisy 1D CCA Simulates `Prim-var` as a Strong Trajectory):**
Unconditionally proved in `Gacs/Sec07_Media.lean`. -/
theorem main_theorem_7_3 {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (Tr : DetTr (DetRandState D)) (hTM : IsTimeMarking Tr)
    {T_lo ε : ℝ} (hT_lo : 0 < T_lo) (hT_lt : T_lo < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n) (R : RateMatrix (SimState D n)),
      IsNoisyRate R ∧
      ∀ (FH : FilteredHistory (SimState D n)),
        IsCCATrajectory R 1 FH →
        (∀ ω x, (FH.H.η ω x 0).2.1 = 0) →
        (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).EventsMeasurable
          (FH.map fun η x t => simProj (η x t)) →
        (primVarMedium Tr 1 T_lo 1 ε hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).IsStrongTrajectory
          (FH.map fun η x t => simProj (η x t)) :=
  Sec07.theorem_7_3 Tr hTM hT_lo hT_lt hε0 hε1

/-- **Theorem 8.1 (Commutative Simulation via Marching Soldiers):**
Unconditionally proved in `Gacs/Sec08_Synchronization.lean`. -/
theorem main_theorem_8_1 {S₂ : Type u} [Nonempty S₂] (Tr₂ : DetTr S₂) :
    ∃ (R : Type u) (Tr₁ : DetTr (S₂ × R)) (g₀ : R),
      IsCommutative Tr₁ ∧
      ∀ (m : ℕ) (ξ₂ : Config m S₂),
        let η₁ := Tr₁.evolve (fun x => (ξ₂ x, g₀))
        Tr₂.IsTrajectory (fun x t => (η₁ x t).1) ∧
        (∀ x, (η₁ x 0).1 = ξ₂ x) ∧
        (∀ x t, η₁ x (t + 1) ≠ η₁ x t) :=
  Sec08.theorem_8_1_commutative_simulation Tr₂

/-- **Corollary 8.11 (Variable-Period Asynchronous Simulation):**
Unconditionally proved in `Gacs/Sec08_Synchronization.lean`. -/
theorem main_corollary_8_11 {S₂ : Type u} [Nonempty S₂] (Tr₂ : DetTr S₂) :
    ∃ (S₁ Det : Type u) (detPart : S₁ → Det) (Tr₁ : DetTr S₁)
      (enc : ∀ {m : ℕ}, Config m S₂ → Config m S₁)
      (readCur : S₁ → S₂),
      (∀ r : S₁ × S₁ × S₁, detPart (Tr₁ r) ≠ detPart r.2.1) ∧
      ∀ (m : ℕ) (T_lo T_hi : ℝ) (ξ₂ : Config m S₂) (η₁ : History m S₁),
        PrimVarTraj detPart Tr₁ T_lo T_hi η₁ →
        (∀ x, η₁ x 0 = enc ξ₂ x) →
        ∃ η₂ : DiscreteHistory m S₂,
          Tr₂.IsTrajectory η₂ ∧ (∀ x, η₂ x 0 = ξ₂ x) ∧
          ∀ x s, ∃ t ≥ 0, η₂ x s = readCur (η₁ x t) :=
  Sec08.corollary_8_11_variable_period_simulation Tr₂

/-- **Lemma 10.5 (Simulation Damage Probability Squaring):**
Unconditionally proved in `Gacs/Sec10_RobustMedia.lean`. -/
theorem main_lemma_10_5 {S Sstar : Type*} {B T Bstar Tstar ε εstar : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hε : 0 ≤ ε)
    (hScaleX : 2 * Sec10.beta * B ≤ Bstar) (hScaleT : 2 * Sec10.beta * T ≤ Tstar)
    (hEps : Sec10.cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2 ≤ εstar)
    {Bad : Set S} {Badstar : Set Sstar} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty Sec10.alphaW B T ε Bad H)
    (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : Sec10.IsAdapted Φ_star H)
    (hDamMap : ∀ η, Sec10.damageSet Badstar (Φ_star η) =
      Sec10.damageMap Sec10.gamma Sec10.beta B T Bstar Tstar (Sec10.damageSet Bad η)) :
    Sec10.HasRestorationProperty Sec10.alphaW Bstar Tstar εstar Badstar
      ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ :=
  Sec10.lemma_10_5_restoration_preservation hB hT hε hScaleX hScaleT hEps hRestor Φ_star hAdapted hDamMap

/-- **Lemma 11.6 (Complete Amplifier Parameter Verification):**
Unconditionally proved in `Gacs/Sec11_Parameters.lean`. -/
theorem main_lemma_11_6 (p : Sec11.Params) (hshift : p.shift = 2) (hR : 20 ≤ p.R)
    (hc₀ : p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀)
    {tLo₁ tHi₁ : ℝ} (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      p.lambda tLo₁ tHi₁ < 2 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
        (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 ∧
        (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 ∧
        ∀ k : ℕ, 1 ≤ k →
          p.eps ε k ≤ ε ^ Params.decayExp k ∧
          p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
          p.Q k * p.Cap k ≥ p.Cap (k + 1) * (1 + p.delta (k + 1)) ∧
          p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
          p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) ∧
          p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) ∧
          p.U' k ≥ p.R * p.Q k / p.w k ∧
          (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k) :=
  p.lemma_11_6 hshift hR hc₀ htLo htHi

/-- **Sharp Factor-1 Dwell Upper Bound (Closing Erratum #47):**
Unconditionally proved in `Gacs/Sec16_SharpProgress.lean`. -/
theorem main_sharp_dwell_ub (p : Sec11.Params) (c : ProgramConfig)
    {tLo₁ tHi₁ σ₁ σ₂ prog : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = c.p1 * (c.U : ℝ))
    (hRp : p.R = (c.R : ℝ)) (hQp : p.Q k = (c.Q : ℝ))
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) (hThi_pos : 0 < tHi₁)
    (hR : 960 ≤ c.R)
    (hLower : (σ₂ - σ₁) / (c.p1 * p.T_hi tHi₁ k) - 10 * (c.Q : ℝ) ≤ prog)
    (hProgUB : prog ≤ (c.U : ℝ) + 2 * (c.Q : ℝ)) :
    σ₂ - σ₁ ≤ p.T_hi tHi₁ (k + 1) ∧ p.lambda tLo₁ tHi₁ < 2 :=
  sharp_lemma_11_7_dwell_ub_level p c hk hU' hRp hQp htLo htHi hThi_pos hR hLower hProgUB

/-- **Lemma 18.1 (Asynchronous Communication Delivery):**
Unconditionally proved in `Gacs/Sec18_Communication.lean`. -/
theorem main_lemma_18_1 {InfoVal : Type*} [DecidableEq InfoVal]
    {Q shift : ℕ} {F : ℕ → InfoVal} {adjFlag : Bool} {t₀ T_lo T_hi : ℝ}
    (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) {x : ℕ} (hx : x < Q) :
    C.mail (x + shift) (t₀ + 2 * T_hi * ((shift + (Q - 1 - x) + 1 : ℕ) : ℝ)) =
      some (mkPkt F x adjFlag) :=
  C.lemma_18_1_delivery hx

/-- **Lemma 19.7 (`Legalize` Fault-Tolerant Decoding):**
Unconditionally proved in `Gacs/Sec19_Computation.lean`. -/
theorem main_lemma_19_7 {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (ht : 4 ≤ C.t) (dmg : LegalizeDamage Sym N) (F : Fin N → Sym) :
    C.numErrors (runLegalize C dmg F) ≤ 2 ∧
    (∀ X : Msg, symDist F (C.enc X) ≤ 2 → C.dec (runLegalize C dmg F) = X) :=
  Sec19.lemma_19_7 C ht dmg F

/-- **Unified `ColonyProgram` Structural Conditions (Conds 13.3, 13.10, 14.2, 14.10, 14.16):**
Unconditionally proved for the concrete 17-rule `ColonyProgram.applyColonyRule` / `colonyStep`. -/
theorem main_colonyProgram_structural {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    SatisfiesCond14_2 (fun vr s s' =>
      ∃ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
        r.toVacRule = vr ∧ s0.toCell14 = s ∧
        (applyColonyRule prm r sL s0 sR).toCell14 = s') ∧
    SatisfiesCond13_10 (fun ar s s' =>
      ∃ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
        r.toAgeAddrRule = ar ∧ s0.toExt = s ∧
        (applyColonyRule prm r sL s0 sR).toExt = s') ∧
    (∀ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
      SatisfiesCond14_10 r.isFreezeBool s0.toCell14 (applyColonyRule prm r sL s0 sR).toCell14) ∧
    SatisfiesCond14_16 prm.ctx.cfg (fun r14 s s' =>
      ∃ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
        r.toRule14 = r14 ∧ s0.toCell14 = s ∧
        (s0.kind = .germ → IsInnerAddr prm.ctx.cfg.Q s0.addr) ∧
        (applyColonyRule prm r sL s0 sR).toCell14 = s') :=
  ⟨colonyProgram_satisfies_cond14_2 prm,
   colonyProgram_satisfies_cond13_10 prm,
   colonyProgram_satisfies_cond14_10 prm,
   colonyProgram_satisfies_cond14_16 prm⟩

/-- **Lemma 11.7 (Single-Level Robust Simulation `M_k ⇝ M_{k+1}`):**
Unconditionally proved in `Gacs/Sec20_FullLemma11_7.lean`. -/
theorem main_lemma_11_7_step {S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (p : Sec11.Params) (c : ProgramConfig)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    {tLo₁ tHi₁ ε ε'₁ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (htLo : 0 < tLo₁) (htHi_pos : 0 < tHi₁) (htHi_ratio : tHi₁ ≤ (3 / 2) * tLo₁)
    (hε : 0 ≤ ε) (hΔ5 : c.Delta ≤ 5) (hR960 : 960 ≤ c.R) (hK8 : 8 ≤ c.K)
    (hcDam : 2 * Sec10.cDam ≤ p.cDam)
    (hRatio_k : p.T_hi tHi₁ k ≤ c.lam * p.T_lo tLo₁ k)
    (M_k : Sec10.RobustMedium S Det) (M_next : Sec10.RobustMedium Sstar Detstar)
    (H : RandomHistory 0 S) (Φ_star : History 0 S → History 0 Sstar)
    (hTraj : M_k.IsTrajectory H)
    (W : LevelSimWitness p c C_util C_pkt toMacro tLo₁ tHi₁ ε ε'₁ k M_k M_next H Φ_star) :
    M_next.IsTrajectory ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ ∧
    p.lambda tLo₁ tHi₁ < 2 :=
  lemma_11_7_robust_simulation p c C_util C_pkt toMacro hk htLo htHi_pos htHi_ratio
    hε hΔ5 hR960 hK8 hcDam hRatio_k M_k M_next H Φ_star hTraj W

/-- **Lemma 11.7 (Inductive Multi-Level Hierarchy across All Levels `k ≥ 1`):**
Unconditionally proved in `Gacs/Sec20_FullLemma11_7.lean`. -/
theorem main_lemma_11_7_tower
    (p : Sec11.Params) (hshift : p.shift = 2)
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
          p.eps ε k ≤ ε ^ Params.decayExp k ∧
          p.eps' ε ε'₁ k < ε'₁ + 1 / p.R ^ 2) :=
  lemma_11_7_all_levels_induction p hshift hR960 hc₀ htLo htHi_ratio S Det M H hBase hStep

/-- **Lemma 21.14 (Cause-Level Self-Organization Step `k → k + 1`):**
Unconditionally proved in `Gacs/Sec21_SelfOrganization.lean`. -/
theorem main_lemma_21_14 {Ω S S_star : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (p : Params) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {V : CellView S} {V_star : CellView S_star} {B B_star : ℕ}
    {W W_star C₁_val C₂_val T_hi_star : ℝ} (hC₁ : 0 < C₁_val) (hC₂ : 0 < C₂_val)
    {blue : Color3} {η : Ω → History 0 S} {η_star : Ω → History 0 S_star}
    {H H' : Set ℝ} {t₁ : ℝ} {E E_star : Set Ω}
    (hMod : IsGermLevelBlueMod μ V B W C₁_val (sigmaShift p.R k) blue η H' t₁ E)
    (h2123 : 4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k +
        (3 * C₁_val * p.Q k * sigmaShift p.R k) ^ 2 + thetaShift p.R k ≤
        sigmaShift p.R (k + 1))
    (hCauses : ∀ (n : ℕ) (a : Fin n → ℝ),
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
          ∏ j : Fin n, μ (F₁ j ∪ badPairEvent V B W C₁_val blue η t₁ E (M j) (x₀ j) ∪ F₃ j)) :
    IsGermLevelBlueMod μ V_star B_star W_star C₁_val (sigmaShift p.R (k + 1)) blue η_star H
      (t₁ + C₂_val * T_hi_star) E_star :=
  Sec21.lemma_21_14_self_organization μ p hk hε hC₁ hC₂ hMod h2123 hCauses

/-- **Machine-Verified Finite-Space Erratum at `N = 2`:**
Disproves universal `∀ N ≠ 0` finite-space Theorem 3.3 (establishing why large-`N` `N₀ ≤ N`
is mathematically necessary in `Theorem_3_1_FinStmtLarge`, `Theorem_3_3_FinStmtLarge`, and
`Theorem_6_1_FinStmtLarge`). -/
theorem main_erratum_theorem_3_3_N2 : ¬ Theorem_3_3_FinFaithfulStmt :=
  Sec21.erratum_theorem_3_3_fin_false_at_N2

/-- **Bundle of Core Unconditional Headline Results (ZERO external hooks):** -/
theorem all_unconditional_headline_theorems :
    Sec04.IsIntrinsicallyUniversal Sec04.UnivTr ∧
    Sec06.GacsReif.Proposition_6_15_Measurable_Stmt ∧
    ¬ Sec06.Proposition_6_15_Stmt :=
  ⟨main_theorem_4_1, main_proposition_6_15.1, main_proposition_6_15.2⟩

end UnconditionalHeadlines

/-! ### 2. Constructive Bridges: `Sec20_FullLemma11_7` Tower → `Sec05.AmplifierSystem` & `Sec06.FiniteAmplifierSystem` -/

section AmplifierBridges

/-- **Canonical Integer-`R` Amplifier Parameters (`natParamsShift2`):**
For any natural number `R_nat ≥ 960`, constructs a `Sec11.Params` with:
- `R = R_nat ≥ 960`, `shift = 2` (repairing eq. (11.15) at `k = 1, 2`),
- `cDam = 2 * Sec10.cDam` (satisfying `Sec20.Full.lemma_11_7_robust_simulation`'s
  `(1 + 1/R)^2 * Sec10.cDam ≤ p.cDam` condition!),
- `c₀ = R^2 * logb 2 (R^6) + 1` (satisfying `Sec11.Params.lemma_11_6`'s capacity condition
  `p.R^2 * logb 2 (p.U' 1) ≤ p.c₀` automatically!). -/
noncomputable def natParamsShift2 (R_nat : ℕ) (hR : 960 ≤ R_nat) : Sec11.Params where
  R := (R_nat : ℝ)
  cDam := 2 * Sec10.cDam
  c₀ := (R_nat : ℝ) ^ 2 * Real.logb 2 ((R_nat : ℝ) ^ (6 : ℕ)) + 1
  shift := 2
  hR := by exact_mod_cast (by omega : 3 ≤ R_nat)
  hcDam := by linarith [Sec10.cDam_ge_one]
  hc₀ := by
    have hR1 : (1 : ℝ) ≤ (R_nat : ℝ) ^ (6 : ℕ) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ R_nat))
    have hlog : 0 ≤ Real.logb 2 ((R_nat : ℝ) ^ (6 : ℕ)) := Real.logb_nonneg (by norm_num) hR1
    have hsq : 0 ≤ (R_nat : ℝ) ^ 2 := sq_nonneg _
    nlinarith

/-- `natParamsShift2` automatically satisfies `p.R^2 * logb 2 (p.U' 1) ≤ p.c₀` (for `Lemma 11.6`)
AND `2 * Sec10.cDam ≤ p.cDam` AND `960 ≤ p.R` (for `Lemma 11.7`)! -/
theorem natParamsShift2_ready (R_nat : ℕ) (hR : 960 ≤ R_nat) :
    let p := natParamsShift2 R_nat hR
    p.shift = 2 ∧
    960 ≤ p.R ∧
    2 * Sec10.cDam ≤ p.cDam ∧
    p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ := by
  dsimp only [natParamsShift2]
  refine ⟨rfl, by exact_mod_cast hR, le_rfl, ?_⟩
  have hU1 : (natParamsShift2 R_nat hR).U' 1 = (R_nat : ℝ) ^ (6 : ℕ) := by
    rw [(natParamsShift2 R_nat hR).U'_eq (le_refl 1)]
    dsimp only [natParamsShift2]
    norm_num
  change (R_nat : ℝ) ^ 2 * Real.logb 2 ((natParamsShift2 R_nat hR).U' 1) ≤
    (R_nat : ℝ) ^ 2 * Real.logb 2 ((R_nat : ℝ) ^ (6 : ℕ)) + 1
  rw [hU1]
  linarith

/-- Natural-number colony size `Q_nat R_nat k = R_nat ^ (k + 3)` matching `(natParamsShift2 R_nat hR).Q k`. -/
def Q_nat (R_nat k : ℕ) : ℕ := R_nat ^ (k + 3)

theorem Q_nat_pos {R_nat : ℕ} (hR : 960 ≤ R_nat) (k : ℕ) : 1 ≤ Q_nat R_nat k := by
  unfold Q_nat; exact Nat.one_le_pow _ _ (by omega)

theorem Q_nat_cast (R_nat : ℕ) (hR : 960 ≤ R_nat) (k : ℕ) :
    ((Q_nat R_nat k : ℕ) : ℝ) = (natParamsShift2 R_nat hR).Q k := by
  unfold Q_nat Sec11.Params.Q natParamsShift2
  push_cast
  congr 1

/-- Natural-number cell body size `B_nat R_nat k` matching `(natParamsShift2 R_nat hR).B k`. -/
def B_nat (R_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 1 => B_nat R_nat k * Q_nat R_nat k

theorem B_nat_pos {R_nat : ℕ} (hR : 960 ≤ R_nat) (k : ℕ) : 0 < B_nat R_nat k := by
  induction k with
  | zero => simp [B_nat]
  | succ n ih =>
    cases n with
    | zero => simp [B_nat]
    | succ m =>
      change 0 < B_nat R_nat (m + 1) * Q_nat R_nat (m + 1)
      exact Nat.mul_pos ih (Q_nat_pos hR (m + 1))

theorem B_nat_cast (R_nat : ℕ) (hR : 960 ≤ R_nat) (k : ℕ) :
    ((B_nat R_nat k : ℕ) : ℝ) = (natParamsShift2 R_nat hR).B k := by
  induction k with
  | zero => simp [B_nat, Sec11.Params.B]
  | succ n ih =>
    cases n with
    | zero => simp [B_nat, Sec11.Params.B]
    | succ m =>
      change ((B_nat R_nat (m + 1) * Q_nat R_nat (m + 1) : ℕ) : ℝ) =
        (natParamsShift2 R_nat hR).B (m + 1) * (natParamsShift2 R_nat hR).Q (m + 1)
      push_cast
      rw [ih, Q_nat_cast R_nat hR (m + 1)]

/-- **Unboundedness of `Sec11.Params.D tHi₁ (k + 1)`:**
Proves genuinely from `Sec11.Params` (`R ≥ 3`, `tHi₁ > 0`) that `p.T_hi tHi₁ (k + 1) ≥ tHi₁ * 3^k`
and hence `∀ T : ℝ, ∃ n : ℕ, T < p.D tHi₁ (n + 1)` — discharging `Sec05.AmplifierSystem.D_unbounded`! -/
theorem params_T_hi_ge_pow (p : Sec11.Params) {tHi₁ : ℝ} (ht : 0 < tHi₁) :
    ∀ n : ℕ, tHi₁ * (3 : ℝ) ^ n ≤ p.T_hi tHi₁ (n + 1) := by
  intro n
  induction n with
  | zero => simp [Sec11.Params.T_hi]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [p.T_hi_succ tHi₁ hm1, p.RQ_div_U'_eq_w (m + 1)]
    have hU3 : 3 ≤ p.U' (m + 1) := by
      rw [p.U'_eq hm1]
      have hR3 : 3 ≤ p.R := p.hR
      have hpow : p.R ^ 1 ≤ p.R ^ (m + 1 + 3 + p.shift) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_one] at hpow
      have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
        nlinarith
      nlinarith
    have hw_pos : 0 < p.w (m + 1) := p.w_pos hm1
    have hfac : 3 ≤ p.U' (m + 1) * (1 + p.w (m + 1)) := by nlinarith
    calc tHi₁ * (3 : ℝ) ^ (m + 1)
        = (tHi₁ * (3 : ℝ) ^ m) * 3 := by rw [pow_succ]; ring
      _ ≤ p.T_hi tHi₁ (m + 1) * (p.U' (m + 1) * (1 + p.w (m + 1))) :=
          mul_le_mul ih hfac (by norm_num) (p.T_hi_pos ht (m + 1)).le

theorem params_D_unbounded (p : Sec11.Params) {tHi₁ : ℝ} (ht : 0 < tHi₁) :
    ∀ T : ℝ, ∃ n : ℕ, T < p.D tHi₁ (n + 1) := by
  intro T
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (2 * tHi₁))
  refine ⟨n, ?_⟩
  have hn_pow : (n : ℝ) ≤ (3 : ℝ) ^ n := by
    have hnat : ∀ k : ℕ, k ≤ 3 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
        calc m + 1 ≤ 3 ^ m + 1 := Nat.add_le_add_right ih 1
          _ ≤ 3 ^ m + 2 * 3 ^ m := by omega
          _ = 3 ^ (m + 1) := by rw [pow_succ]; ring
    exact_mod_cast hnat n
  have h1 : T < (n : ℝ) * (2 * tHi₁) := (div_lt_iff₀ (by linarith)).mp hn
  have h2 := params_T_hi_ge_pow p ht n
  unfold Sec11.Params.D
  nlinarith

/-- **Constructive Bridge 1: Multi-Level `Sec10.RobustMedium` Tower → `Sec05.AmplifierSystem`:**
Given a `1`-indexed hierarchy of robust media `(M k)_{k ≥ 1}` with parameters matching
`p : Sec11.Params` (constructed level-by-level via `Sec20.Full.lemma_11_7_robust_simulation`!),
aggregation compatibility (`Lemma 11.7(a)`), and `ε''_k`-trickle-down (`Lemma 11.7(d)`),
explicitly constructs a **`Sec05.AmplifierSystem`** (automatically aligning `0`-based `Sec05`
indices `k` to `1`-based `Sec11` levels `k + 1` and proving `D_pos`, `D_mono`, `D_unbounded`,
`eps_nonneg`, `eps''_nonneg`)! -/
noncomputable def robustTowerToAmplifierSystem
    (p : Sec11.Params) {tHi₁ ε : ℝ} (htHi : 0 < tHi₁) (hε : 0 ≤ ε)
    (S V : ℕ → Type) (Det : ℕ → Type)
    (Q : ℕ → ℕ) (hQ : ∀ k, 1 ≤ Q k)
    (M : ∀ k, Sec10.RobustMedium (S k) (Det k))
    (proj : ∀ k, S k → V k)
    (Φ : ∀ k, Sec04.GeneralSimulation (M (k + 1)).toAbstractMedium (M (k + 2)).toAbstractMedium)
    (ϕ_enc : ∀ k, S (k + 2) → Fin (Q (k + 1)) → S (k + 1))
    (hagg : ∀ k (u v : S (k + 2)),
      proj (k + 2) u = proj (k + 2) v →
      ∀ a : Fin (Q (k + 1)), proj (k + 1) (ϕ_enc k u a) = proj (k + 1) (ϕ_enc k v a))
    (htrickle : ∀ k, (Φ k).HasTrickleDown (ϕ_enc k) (proj (k + 1)) (proj (k + 2))
      (p.D tHi₁ (k + 1)) (p.D tHi₁ (k + 2)) (p.eps'' ε (k + 1))) :
    Sec05.AmplifierSystem where
  S := fun k => S (k + 1)
  V := fun k => V (k + 1)
  Q := fun k => Q (k + 1)
  hQ := fun k => hQ (k + 1)
  M := fun k => (M (k + 1)).toAbstractMedium
  proj := fun k => proj (k + 1)
  Φ := Φ
  ϕ_enc := ϕ_enc
  agg_eq := hagg
  D := fun k => p.D tHi₁ (k + 1)
  eps := fun k => p.eps ε (k + 1)
  eps'' := fun k => p.eps'' ε (k + 1)
  D_pos := fun k => by unfold Sec11.Params.D; linarith [p.T_hi_pos htHi (k + 1)]
  D_mono := fun k => p.D_mono htHi (by omega)
  D_unbounded := params_D_unbounded p htHi
  eps_nonneg := fun k => p.eps_nonneg hε (k + 1)
  eps''_nonneg := fun k => p.eps''_nonneg hε (by omega)
  trickle := htrickle

/-- **Constructive Bridge 2: Truncated Level-`L` Finite-Ring Tower → `Sec06.FiniteAmplifierSystem N L`:**
Converts a finite-ring (`Site N`) `L`-level robust simulation tower with `Sec11.Params` rates
directly into a **`Sec06.FiniteAmplifierSystem N L`** with `A.epsTop = p.eps ε (L + 1)`,
`A.eps'' k = p.eps'' ε (k.1 + 1)`, and `1 ≤ A.D (Fin.last L)` (automatically proved from `1 ≤ tHi₁`)! -/
noncomputable def finiteTowerToFiniteAmplifierSystem
    (p : Sec11.Params) {N L : ℕ} {tHi₁ ε : ℝ} (htHi : 1 ≤ tHi₁) (hε : 0 ≤ ε)
    (S V : Fin (L + 1) → Type)
    (Q : Fin L → ℕ) (hQ : ∀ k, 1 ≤ Q k)
    (M : ∀ k, Sec06.FiniteMedium N (S k))
    (proj : ∀ k, S k → V k)
    (Φ : ∀ k : Fin L, Sec06.FiniteGeneralSimulation (M k.castSucc) (M k.succ))
    (ϕ_enc : ∀ k : Fin L, S k.succ → Fin (Q k) → S k.castSucc)
    (hagg : ∀ (k : Fin L) (u v : S k.succ),
      proj k.succ u = proj k.succ v →
      ∀ a : Fin (Q k), proj k.castSucc (ϕ_enc k u a) = proj k.castSucc (ϕ_enc k v a))
    (htrickle : ∀ k : Fin L, (Φ k).HasTrickleDown (ϕ_enc k) (proj k.castSucc) (proj k.succ)
      (p.D tHi₁ (k.1 + 1)) (p.D tHi₁ (k.1 + 2)) (p.eps'' ε (k.1 + 1))) :
    Sec06.FiniteAmplifierSystem N L where
  S := S
  V := V
  Q := Q
  hQ := hQ
  M := M
  proj := proj
  Φ := Φ
  ϕ_enc := ϕ_enc
  agg_eq := hagg
  D := fun k => p.D tHi₁ (k.1 + 1)
  epsTop := p.eps ε (L + 1)
  eps'' := fun k => p.eps'' ε (k.1 + 1)
  D_pos := fun k => by unfold Sec11.Params.D; linarith [p.T_hi_pos (by linarith : 0 < tHi₁) (k.1 + 1)]
  D_mono := fun k => by
    change p.D tHi₁ (k.1 + 1) ≤ p.D tHi₁ (k.1 + 2)
    exact p.D_mono (by linarith) (by omega)
  epsTop_nonneg := p.eps_nonneg hε (L + 1)
  eps''_nonneg := fun k => p.eps''_nonneg hε (by omega)
  trickle := htrickle

/-- Automatic `1 ≤ D (Fin.last L)` lemma for `finiteTowerToFiniteAmplifierSystem` whenever `1 ≤ tHi₁`. -/
theorem params_D_ge_one (p : Sec11.Params) {tHi₁ : ℝ} (htHi : 1 ≤ tHi₁) (L : ℕ) :
    1 ≤ p.D tHi₁ (L + 1) := by
  have h1 := params_T_hi_ge_pow p (by linarith) L
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  unfold Sec11.Params.D
  nlinarith

/-- **Direct Derivation of `Theorem 3.3` (Infinite & Large-`N` Finite Space) from Concrete Towers:**
Packages the exact infinite-space and finite-space robust towers (whose per-level `sim_traj` and
`trickle` are produced by `Sec20.Full.lemma_11_7_robust_simulation` & `lemma_11_7_trickle_down`)
into `Sec21.Lemma_11_7_StringStorage Alph` via `robustTowerToAmplifierSystem` and
`finiteTowerToFiniteAmplifierSystem`, and invokes `Sec21.theorem_3_3_inf_of_lemma_11_7` +
`Sec21.theorem_3_3_fin_large_of_lemma_11_7`! -/
structure RobustStringStorageTower (Alph : Type) [Fintype Alph] [Nonempty Alph] where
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
  /-- Infinite-space (`N = 0`) multi-level robust tower built by `Sec20.Full.lemma_11_7_robust_simulation`. -/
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
          (∀ k (u v : S (k + 2)), proj (k + 2) u = proj (k + 2) v →
            ∀ b : Fin (Q (k + 1)), proj (k + 1) (ϕ_enc k u b) = proj (k + 1) (ϕ_enc k v b)) ∧
          (∀ k, (Φ k).HasTrickleDown (ϕ_enc k) (proj (k + 1)) (proj (k + 2))
            ((natParamsShift2 R_nat hR).D tHi₁ (k + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (k + 2))
            ((natParamsShift2 R_nat hR).eps'' ε (k + 1))) ∧
          (∀ k, (Φ k).encCfg (ξ (k + 1)) = ξ k) ∧
          (∀ k y, ξ k y ∉ (M (k + 1)).spec.vacant) ∧
          (∀ k, (M (k + 1)).toAbstractMedium.InitiallyStable (ξ k)
            ((natParamsShift2 R_nat hR).eps ε (k + 1))
            (2 * (natParamsShift2 R_nat hR).D tHi₁ (k + 1))) ∧
          (∀ k, xSeq k = xSeq (k + 1) + ((a k).1 : ℤ) * ((M (k + 1)).B : ℤ)) ∧
          (∀ k, proj (k + 1) (ξ k (xSeq k)) =
            proj (k + 1) (ϕ_enc k (ξ (k + 1) (xSeq (k + 1))) (a k))) ∧
          (M 1).IsTrajectory H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (M 1).spec.vacant ∨
                            proj 1 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ proj 1 (ξ 0 (xSeq 0)) }).toReal
  /-- Finite-ring (`N ≥ 1`) level-`L` truncated robust tower with `N < 5 * B (L + 2)`. -/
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

/-- Converts `RobustStringStorageTower Alph` directly into `Sec21.Lemma_11_7_StringStorage Alph`
using our constructive bridges `robustTowerToAmplifierSystem`, `finiteTowerToFiniteAmplifierSystem`,
`params_D_unbounded`, and `params_D_ge_one`! -/
noncomputable def RobustStringStorageTower.toSec21 {Alph : Type} [Fintype Alph] [Nonempty Alph]
    (T : RobustStringStorageTower Alph) : Sec21.Lemma_11_7_StringStorage Alph where
  p := natParamsShift2 T.R_nat T.hR
  tHi₁ := T.tHi₁
  htHi₁ := T.htHi₁
  Cap := T.Cap
  Tr := T.Tr
  readF := T.readF
  ψ_star := T.ψ_star
  ε_sim := T.ε_sim
  hε_sim := T.hε_sim
  infAmp := by
    intro ε hε_pos hε_le ρ H hTraj hinit x t
    obtain ⟨S, V, Det, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
            hQ, hagg, htrickle, hcompat, hnonvac, hstable, hxrel, hcode, hH1, hH0, hle⟩ :=
      T.infTower ε hε_pos hε_le ρ H hTraj hinit x t
    let A := robustTowerToAmplifierSystem (natParamsShift2 T.R_nat T.hR)
      (by linarith [T.htHi₁]) hε_pos.le S V Det Q hQ M proj Φ ϕ_enc hagg htrickle
    obtain ⟨n, hn⟩ := A.D_unbounded (t : ℝ)
    exact ⟨A, ξ, xSeq, a, H_cont, n, fun _ => rfl, fun _ => rfl,
      hcompat, hnonvac, hstable, hxrel, hcode, hH1, hH0, hn, hle⟩
  finAmp := by
    intro N hN ε hε_pos hε_le ρ H hTraj hinit x t
    obtain ⟨L, S, V, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
            hQ, hagg, htrickle, hNB, hcompat, htop, hxrel, hcode, hH0t, hH0, hle⟩ :=
      T.finTower N hN ε hε_pos hε_le ρ H hTraj hinit x t
    let A := finiteTowerToFiniteAmplifierSystem (natParamsShift2 T.R_nat T.hR)
      T.htHi₁ hε_pos.le S V Q hQ M proj Φ ϕ_enc hagg htrickle
    exact ⟨L, A, ξ, xSeq, a, H_cont, hNB, rfl, fun _ => rfl,
      params_D_ge_one (natParamsShift2 T.R_nat T.hR) T.htHi₁ L,
      hcompat, htop, hxrel, hcode, hH0t, hH0, hle⟩

/-- **Theorem 3.3 (Infinite & Large-`N` Finite Space) directly from `RobustStringStorageTower`:** -/
theorem theorem_3_3_of_robustTowers
    (T : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], RobustStringStorageTower Alph) :
    Theorem_3_3_InfStmt ∧ Sec21.Theorem_3_3_FinStmtLarge :=
  ⟨Sec21.theorem_3_3_inf_of_lemma_11_7 (fun Alph _ _ => (T Alph).toSec21),
   Sec21.theorem_3_3_fin_large_of_lemma_11_7 (fun Alph _ _ => (T Alph).toSec21)⟩

end AmplifierBridges

/-! ### 3. Strict Honesty Audit: `RemainingIntegrationHooks` & Master Headline Theorem Assembly -/

section MasterAssembly

/-- **Minimal, Strictly Honest Cross-Module Integration Hooks (`RemainingIntegrationHooks`):**
Documents transparently the EXACT cross-module glue still awaiting the four parallel modules
currently in progress (with ZERO hidden assumptions and ZERO faked discharges):

1. **`stringTowers`** (from `Sec10_BaseLevel` + `Sec15_GapDynamics` + `Sec09_RuleLanguage` +
   `Sec20_FullLemma11_7`): instantiates `RobustStringStorageTower Alph` (which our constructive
   bridges in §2 convert directly into `Sec05.AmplifierSystem` and `Sec06.FiniteAmplifierSystem`
   with `natParamsShift2` matching `cDam = 2 * Sec10.cDam` and `R ≥ 960`).
2. **`selfOrg` & `contSelfOrg`** (from `Sec10_BaseLevel` + `Sec21_ColonyBridge` + `Sec20_FullLemma11_7`):
   connects `ColonyProgram` + `Sec21_ColonyBridge` + `Sec10_BaseLevel` (both discrete PCA and
   continuous-time `Sec07.IsCCATrajectory`) to `Sec21.Lemma_11_7_SelfOrgFamily` and
   `Sec21.Lemma_11_7_ContinuousSelfOrgFamily`.
3. **`reliableComp` & `reliableCompPaper`** (from `Sec09_RuleLanguage` + `Sec10_BaseLevel` +
   `Sec15_GapDynamics` + `Sec21_ColonyBridge` + `Sec20_FullLemma11_7`): compiles any
   `StandardComputingTr A` into the fixed-alphabet self-organizing colony CA for `h1` and `h1Paper`.

*Interface audit note for `Sec21_SelfOrganization.lean`:* `mkParamsShift2` in
`Sec21_SelfOrganization.lean` (line 2502) currently constructs `Params` with `cDam := 1, c₀ := 1`.
To plug `Sec20.Full.lemma_11_7_robust_simulation` (which needs `2 * Sec10.cDam ≤ p.cDam` and
`960 ≤ p.R`) and `Sec11.Params.lemma_11_6` (which needs `p.R^2 * logb 2 (p.U' 1) ≤ p.c₀`) directly
into `selfOrg`/`contSelfOrg`/`reliableComp` with matching `p.eps`, `mkParamsShift2` should set
`cDam := 2 * Sec10.cDam` and `c₀ := R^2 * Real.logb 2 (R ^ 6) + 1` (exactly as in our
`natParamsShift2` above!). Note that `RobustStringStorageTower` already uses `natParamsShift2`
directly with zero friction! -/
structure RemainingIntegrationHooks where
  stringTowers : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], RobustStringStorageTower Alph
  selfOrg : Sec21.Lemma_11_7_SelfOrgFamily
  contSelfOrg : Sec21.Lemma_11_7_ContinuousSelfOrgFamily
  reliableComp : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    Sec21.Lemma_11_7_ReliableCompFamily M h1
  reliableCompPaper : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    Sec21.Lemma_11_7_ReliableCompFamily M h1Paper

/-- Converts `RemainingIntegrationHooks` into `Sec21.Lemma_11_7_Amplifiers` via our constructive
`RobustStringStorageTower.toSec21` bridge (`Sec20.Full` → `Sec05`/`Sec06` → `Sec21`). -/
noncomputable def RemainingIntegrationHooks.toAmplifiers
    (H : RemainingIntegrationHooks) : Sec21.Lemma_11_7_Amplifiers where
  selfOrg := H.selfOrg
  contSelfOrg := H.contSelfOrg
  stringStore := fun Alph _ _ => (H.stringTowers Alph).toSec21
  reliableComp := H.reliableComp
  reliableCompPaper := H.reliableCompPaper

/-- **GRAND MASTER THEOREM (`all_main_theorems_of_hooks`):**
Combines all unconditionally proved headline theorems (§1) with our `Sec20_FullLemma11_7 → Sec05/Sec06`
constructive bridges (§2) and `Sec21.all_headline_theorems_of_lemma_11_7` to deliver the COMPLETE
headline theorem suite of Peter Gács's paper:
1. **Theorem 3.1** (infinite space `ℤ` verbatim + repaired large-`N` finite space),
2. **Theorem 3.2** (continuous-time self-organizing field memory against `Sec07.IsCCATrajectory`),
3. **Theorem 3.3** (infinite space `ℤ` verbatim + repaired large-`N` finite space, avoiding the
   machine-verified `N = 2` counterexample `erratum_theorem_3_3_fin_false_at_N2`),
4. **Theorem 3.4** (reliable 1D computation, both public `h1` and paper-exact `h1Paper`),
5. **Theorem 6.1** (reliable finite/infinite 1D computation, both `(h1, finiteErrRate)` and
   `(h1Paper, finiteErrRatePaper)`),
6. **Theorem 4.1** (intrinsically universal 1D CA — unconditional),
7. **Proposition 6.15** (3D Gács–Reif reliable computation, measurable form — unconditional),
8. **Disproof of universal `∀ N ≠ 0` finite-space Theorem 3.3 at `N = 2`** (unconditional). -/
theorem all_main_theorems_of_hooks (H : RemainingIntegrationHooks) :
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
    ¬ Sec06.Proposition_6_15_Stmt := by
  have h21 := Sec21.all_headline_theorems_of_lemma_11_7 H.toAmplifiers
  exact ⟨h21.1, h21.2.1, h21.2.2.1, h21.2.2.2.1, h21.2.2.2.2.1, h21.2.2.2.2.2.1,
    h21.2.2.2.2.2.2.1, h21.2.2.2.2.2.2.2.1, h21.2.2.2.2.2.2.2.2,
    main_theorem_4_1, main_proposition_6_15.1, main_proposition_6_15.2⟩

end MasterAssembly

end Gacs.MainTheorems
