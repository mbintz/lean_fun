/-
# Section 20 Colony Tower: Finite-Ring (`Site N`) Lifting, `WindowStable`, `HasTrickleDown`, & `Sec15 → Sec20` Trace-Back Wiring

Constructive integration module wiring `Gacs.Sec06_FiniteSpace`, `Gacs.Sec10_RobustMedia`,
`Gacs.Sec10_BaseLevel`, `Gacs.Sec15_GapDynamics`, `Gacs.Sec20_FullLemma11_7`,
`Gacs.Sec21_SelfOrgHooks`, and `Gacs.MainTheorems` to discharge:

1. **Part 1 — Periodic `Site N` ↔ `ℤ` Lifting, Translation-Invariant Quotient Descent, & Ring-Mod-`N` Restoration:**
   - `liftDiscreteHistory`, `liftHistory`, `liftConfig1D`, `liftRandomDiscreteHistory`,
     `liftRandomHistory`, `IsPeriodicHist`, `quotHistory`, `quotConfig`, `descendDecHist`,
     `descendEncCfg`, with exact round-trip theorems (`quotHistory_liftHistory`,
     `liftHistory_quotHistory`, `liftHistory_descendDecHist`, `liftConfig1D_descendEncCfg`).
   - `liftRandomDiscreteHistory_pastSigma_le`, `liftRandomDiscreteHistory_isPerturbedCATrajectory`,
     `finPerturbedCA_realizes_baseRobustMedium`, and `finDiscToBaseRandomHistory`: connects ANY
     finite-ring (`N ≠ 0`) `IsPerturbedCATrajectory Tr ε H` directly into `Sec10Base.baseRobustMedium`!
   - **Honest Ring-Mod-`N` Restoration Property (`HasRingRestorationProperty N`):**
     strengthens pairwise disjointness to torus disjointness modulo `N` (`RingDisjoint N`),
     proves `hasRingRestorationProperty_of_hasRestorationProperty`, `ring_restor_cover_prob_le`,
     **`ring_lemma_10_5_restoration_preservation`** (preserving `HasRingRestorationProperty N`
     whenever `alphaW * Bstar ≤ N`), and **`ring_level_restoration_preservation`**!

2. **Part 2 — Constructive `Sec06.FiniteMedium N` Tower, Truncation Level `L`, `WindowStable`, & `HasTrickleDown`:**
   - `exists_truncation_level` (exact top level `L` with `N < 5 * p.B (L + 2)`, and `5 * p.B (L + 1) ≤ N`
     whenever `5 * p.B 2 ≤ N`) and `exists_ring_safe_truncation_level` (`alphaW * p.B (L + 1) ≤ N < alphaW * p.B (L + 2)`).
   - `robustMediumToFiniteMedium` (`Sec10.RobustMedium → Sec06.FiniteMedium N`) and
     `finiteGeneralSim_of_levelSim` (invoking `Sec20.Full.lemma_11_7_robust_simulation` directly
     on periodic lifts to build genuine `Sec06.FiniteGeneralSimulation`!).
   - `finite_windowStable_of_restorCover` & `ring_windowStable_of_restorCover` (discharging
     `Sec06.FiniteMedium.WindowStable` directly from `HasRestorationProperty` / `HasRingRestorationProperty`).
   - `finite_hasTrickleDown_of_restorCover` & `finite_hasTrickleDown_of_lemma_11_7_trickle_down`
     (discharging `Sec06.FiniteGeneralSimulation.HasTrickleDown` with `p.eps'' ε (k + 1)` from
     `HasRestorationProperty` + `Sec20.Full.lemma_11_7_trickle_down`).
   - `buildFiniteColonyTower`: constructs a complete `Sec06.FiniteAmplifierSystem N L` and
     discharges ALL obligations of `Sec21.SelfOrgHooks.DiscreteStringStorageHierarchy.finTower`!

3. **Part 3 — Wiring `Sec15_GapDynamics` Directly into `Sec20.Full.lemma_11_7_robust_simulation`:**
   - `amodDiff_eq_sub_of_step_zero_or_one` & `ageProgress_eq_sub_of_step_zero_or_one` (exact
     telescoping of `STPath.ageProgress` from `Sec15.Dynamics.colonyRule_age_step_le_one`).
   - `march_count_le_div_p1_add_two` (combinatorial proof discharging `DwellTraceWitness.hVert_pos_card`
     purely from the `c.p1`-step waiting period between consecutive `.march` rules).
   - `exists_member_colony_traceback_path_with_age` & `dwellTraceWitness_of_colonySwitchTraj` &
     `dwellTraceWitness_of_member_traceback`: construct an actual `Sec20.Full.DwellTraceWitness`
     directly from `Sec15.Dynamics.ColonySwitchTraj` and `Sec15.Dynamics.exists_member_colony_traceback_path`
     (ZERO unverified path-existence assumption!).
   - `ColonyLevelSimWitness.toLevelSimWitness` & `lemma_11_7_robust_simulation_of_colonySwitchTraj`:
     plugs `ColonySwitchTraj` directly into `Sec20.Full.lemma_11_7_robust_simulation`!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec05_Hierarchy
import Gacs.Sec06_FiniteSpace
import Gacs.Sec10_RobustMedia
import Gacs.Sec10_BaseLevel
import Gacs.Sec15_GapDynamics
import Gacs.Sec20_FullLemma11_7
import Gacs.Sec21_SelfOrgHooks
import Gacs.MainTheorems
import Mathlib.Tactic

namespace Gacs.Sec20.ColonyTower

open scoped ENNReal BigOperators
open MeasureTheory Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec07 Gacs.Sec10 Gacs.Sec10Base
  Gacs.Sec11 Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec15.Dynamics
  Gacs.Sec19 Gacs.Sec20 Gacs.Sec20.Full Gacs.ColonyProgram Gacs.MainTheorems

/-! ### Part 1: Periodic `Site N` ↔ `ℤ` Lifting, Quotient Descent, & Ring-Mod-`N` Restoration -/

section PeriodicLifting

/-- Periodic lift of a 1D configuration on `Site N = ZMod N` to an `N`-periodic configuration on `ℤ`. -/
def liftConfig1D (N : ℕ) {S : Type*} (ξ : Config N S) : Config 0 S :=
  fun (x : ℤ) => ξ (x : Site N)

/-- Periodic lift of a discrete-time history on `Site N` to an `N`-periodic history on `ℤ`. -/
def liftDiscreteHistory (N : ℕ) {S : Type*} (η : DiscreteHistory N S) : DiscreteHistory 0 S :=
  fun (x : ℤ) t => η (x : Site N) t

/-- Periodic lift of a continuous-time history on `Site N` to an `N`-periodic history on `ℤ`. -/
def liftHistory (N : ℕ) {S : Type*} (η : History N S) : History 0 S :=
  fun (x : ℤ) t => η (x : Site N) t

/-- Periodic lift of a discrete-time random history on `Site N` to `ℤ` (same probability space). -/
abbrev liftRandomDiscreteHistory (N : ℕ) {S : Type*} (H : RandomDiscreteHistory N S) :
    RandomDiscreteHistory 0 S :=
  ⟨H.Ω, H.μ, fun ω => liftDiscreteHistory N (H.η ω)⟩

/-- Periodic lift of a continuous-time random history on `Site N` to `ℤ` (same probability space). -/
abbrev liftRandomHistory (N : ℕ) {S : Type*} (H : RandomHistory N S) :
    RandomHistory 0 S :=
  ⟨H.Ω, H.μ, fun ω => liftHistory N (H.η ω)⟩

/-- Spatial `N`-periodicity of a 1D configuration on `ℤ`. -/
def IsPeriodicConfig (N : ℕ) {S : Type*} (ξ : Config 0 S) : Prop :=
  ∀ x : ℤ, ξ (x + (N : ℤ)) = ξ x

/-- Spatial `N`-periodicity of a continuous-time history on `ℤ`. -/
def IsPeriodicHist (N : ℕ) {S : Type*} (η : History 0 S) : Prop :=
  ∀ (x : ℤ) (t : ℝ), η (x + (N : ℤ)) t = η x t

/-- Spatial shift of a configuration on `ℤ` by `k : ℤ`. -/
def shiftConfig (k : ℤ) {S : Type*} (ξ : Config 0 S) : Config 0 S :=
  fun (x : ℤ) => ξ (x + k)

/-- Spatial shift of a continuous-time history on `ℤ` by `k : ℤ`. -/
def shiftHist (k : ℤ) {S : Type*} (η : History 0 S) : History 0 S :=
  fun (x : ℤ) t => η (x + k) t

/-- Translation invariance of a configuration encoder `enc : Config 0 S₂ → Config 0 S₁`. -/
def IsTranslationInvariantCfg {S₁ S₂ : Type*} (enc : Config 0 S₂ → Config 0 S₁) : Prop :=
  ∀ (k : ℤ) (ξ : Config 0 S₂) (x : ℤ), enc (shiftConfig k ξ) x = enc ξ (x + k)

/-- Translation invariance of a history decoder `Φ : History 0 S₁ → History 0 S₂`. -/
def IsTranslationInvariantHist {S₁ S₂ : Type*} (Φ : History 0 S₁ → History 0 S₂) : Prop :=
  ∀ (k : ℤ) (η : History 0 S₁) (x : ℤ) (t : ℝ), Φ (shiftHist k η) x t = Φ η (x + k) t

/-- Canonical quotient of a configuration on `ℤ` to `Site N = ZMod N` (`N ≠ 0`). -/
def quotConfig (N : ℕ) [NeZero N] {S : Type*} (ξ : Config 0 S) : Config N S :=
  fun x => ξ (x.val : ℤ)

/-- Canonical quotient of a continuous-time history on `ℤ` to `Site N = ZMod N` (`N ≠ 0`). -/
def quotHistory (N : ℕ) [NeZero N] {S : Type*} (η : History 0 S) : History N S :=
  fun x t => η (x.val : ℤ) t

/-- Canonical descent of a `ℤ`-configuration encoder to `Site N`. -/
def descendEncCfg (N : ℕ) [NeZero N] {S₁ S₂ : Type*} (enc : Config 0 S₂ → Config 0 S₁) :
    Config N S₂ → Config N S₁ :=
  fun ξ => quotConfig N (enc (liftConfig1D N ξ))

/-- Canonical descent of a `ℤ`-history decoder to `Site N`. -/
def descendDecHist (N : ℕ) [NeZero N] {S₁ S₂ : Type*} (Φ : History 0 S₁ → History 0 S₂) :
    History N S₁ → History N S₂ :=
  fun η => quotHistory N (Φ (liftHistory N η))

theorem isPeriodicConfig_add_mul {N : ℕ} {S : Type*} {ξ : Config 0 S}
    (hper : IsPeriodicConfig N ξ) (x q : ℤ) :
    ξ (x + q * (N : ℤ)) = ξ x := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + ((n : ℤ) + 1) * (N : ℤ) = (x + (n : ℤ) * (N : ℤ)) + (N : ℤ) := by ring
    rw [h1, hper, ih]
  | pred n ih =>
    have h1 : x + (-(n : ℤ) - 1) * (N : ℤ) + (N : ℤ) = x + (-(n : ℤ)) * (N : ℤ) := by ring
    rw [← hper (x + (-(n : ℤ) - 1) * (N : ℤ)), h1, ih]

theorem isPeriodicHist_add_mul {N : ℕ} {S : Type*} {η : History 0 S}
    (hper : IsPeriodicHist N η) (x q : ℤ) (t : ℝ) :
    η (x + q * (N : ℤ)) t = η x t :=
  isPeriodicConfig_add_mul (ξ := fun (y : ℤ) => η y t) (fun y => hper y t) x q

theorem liftConfig1D_isPeriodic (N : ℕ) {S : Type*} (ξ : Config N S) :
    IsPeriodicConfig N (liftConfig1D N ξ) := by
  intro x
  simp [liftConfig1D]

theorem liftHistory_isPeriodic (N : ℕ) {S : Type*} (η : History N S) :
    IsPeriodicHist N (liftHistory N η) := by
  intro x t
  simp [liftHistory]

theorem quotConfig_liftConfig1D (N : ℕ) [NeZero N] {S : Type*} (ξ : Config N S) :
    quotConfig N (liftConfig1D N ξ) = ξ := by
  funext x
  simp [quotConfig, liftConfig1D]

theorem quotHistory_liftHistory (N : ℕ) [NeZero N] {S : Type*} (η : History N S) :
    quotHistory N (liftHistory N η) = η := by
  funext x t
  simp [quotHistory, liftHistory]

theorem liftConfig1D_quotConfig (N : ℕ) [NeZero N] {S : Type*} {ξ : Config 0 S}
    (hper : IsPeriodicConfig N ξ) :
    liftConfig1D N (quotConfig N ξ) = ξ := by
  funext (x : ℤ)
  dsimp [liftConfig1D, quotConfig]
  have hdvd : (N : ℤ) ∣ (x - ((x : ZMod N).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  rcases hdvd with ⟨q, hq⟩
  have hx : x = ((x : ZMod N).val : ℤ) + q * (N : ℤ) := by linarith
  conv_rhs => rw [hx]
  exact (isPeriodicConfig_add_mul hper _ q).symm

theorem liftHistory_quotHistory (N : ℕ) [NeZero N] {S : Type*} {η : History 0 S}
    (hper : IsPeriodicHist N η) :
    liftHistory N (quotHistory N η) = η := by
  funext (x : ℤ) t
  exact congrFun (liftConfig1D_quotConfig N (ξ := fun (y : ℤ) => η y t) (fun y => hper y t)) x

theorem isPeriodicConfig_map_of_translationInvariant {N : ℕ} {S₁ S₂ : Type*}
    {enc : Config 0 S₂ → Config 0 S₁} (hTI : IsTranslationInvariantCfg enc)
    {ξ : Config 0 S₂} (hper : IsPeriodicConfig N ξ) :
    IsPeriodicConfig N (enc ξ) := by
  intro x
  have hsh : shiftConfig (N : ℤ) ξ = ξ := funext fun (y : ℤ) => hper y
  rw [← hTI (N : ℤ) ξ x, hsh]

theorem isPeriodicHist_map_of_translationInvariant {N : ℕ} {S₁ S₂ : Type*}
    {Φ : History 0 S₁ → History 0 S₂} (hTI : IsTranslationInvariantHist Φ)
    {η : History 0 S₁} (hper : IsPeriodicHist N η) :
    IsPeriodicHist N (Φ η) := by
  intro x t
  have hsh : shiftHist (N : ℤ) η = η := funext fun (y : ℤ) => funext fun u => hper y u
  rw [← hTI (N : ℤ) η x t, hsh]

theorem liftConfig1D_descendEncCfg (N : ℕ) [NeZero N] {S₁ S₂ : Type*}
    {enc : Config 0 S₂ → Config 0 S₁} (hTI : IsTranslationInvariantCfg enc)
    (ξ : Config N S₂) :
    liftConfig1D N (descendEncCfg N enc ξ) = enc (liftConfig1D N ξ) :=
  liftConfig1D_quotConfig N (isPeriodicConfig_map_of_translationInvariant hTI (liftConfig1D_isPeriodic N ξ))

theorem liftHistory_descendDecHist (N : ℕ) [NeZero N] {S₁ S₂ : Type*}
    {Φ : History 0 S₁ → History 0 S₂} (hTI : IsTranslationInvariantHist Φ)
    (η : History N S₁) :
    liftHistory N (descendDecHist N Φ η) = Φ (liftHistory N η) :=
  liftHistory_quotHistory N (isPeriodicHist_map_of_translationInvariant hTI (liftHistory_isPeriodic N η))

/-! #### Discrete-Time `Site N` Perturbed-CA Lift → Base-Level `Sec10.RobustMedium` -/

/-- The past σ-algebra of `liftRandomDiscreteHistory N H` is contained in `H.pastSigma t`. -/
theorem liftRandomDiscreteHistory_pastSigma_le (N : ℕ) {S : Type*}
    (H : RandomDiscreteHistory N S) (t : ℕ) :
    (liftRandomDiscreteHistory N H).pastSigma t ≤ H.pastSigma t := by
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨x, u, s, hut, rfl⟩
  let xZ : ℤ := x
  exact MeasurableSpace.measurableSet_generateFrom ⟨(xZ : Site N), u, s, hut, rfl⟩

/-- Periodic lifting preserves `Sec02.IsPerturbedCATrajectory` verbatim! -/
theorem liftRandomDiscreteHistory_isPerturbedCATrajectory (N : ℕ) {S : Type*}
    {Tr : DetTr S} {ε : ℝ} {H : RandomDiscreteHistory N S}
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    IsPerturbedCATrajectory Tr ε (liftRandomDiscreteHistory N H) := by
  intro t x₀ n r I E hE
  have hE_N : @MeasurableSet H.Ω (H.pastSigma t) E :=
    liftRandomDiscreteHistory_pastSigma_le N H t E hE
  let x₀Z : ℤ := x₀
  have hstep := hPert t (x₀Z : Site N) n r I E hE_N
  dsimp only at hstep ⊢
  convert hstep using 5
  · ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, liftDiscreteHistory, x₀Z]
    congr! 5
    exact Int.cast_add (R := Site N) x₀ ((_ : ℕ) + (1 : ℤ))
  · ext i ω
    simp only [RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq, liftDiscreteHistory, x₀Z]
    congr! 3
    exact Int.cast_add (R := Site N) x₀ (i.1 : ℤ)
  · ext ω
    simp only [Set.mem_iInter, RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq,
      liftDiscreteHistory, x₀Z]
    congr! 4
    exact Int.cast_add (R := Site N) x₀ (_ : ℤ)

/-- `discToBaseHistory Tr` is translation-invariant, hence preserves `N`-periodicity on lifted
finite-ring discrete histories. -/
theorem discToBaseHistory_lift_isPeriodic (N : ℕ) {D : Type}
    (Tr : DetTr (DetRandState D)) (η : DiscreteHistory N (DetRandState D)) :
    IsPeriodicHist N (discToBaseHistory Tr (liftDiscreteHistory N η)) := by
  intro x t
  unfold discToBaseHistory
  split_ifs with ht
  · rfl
  · have hsite : ∀ d : ℤ, ((x + (N : ℤ) + d : ℤ) : Site N) = ((x + d : ℤ) : Site N) := by
      intro d; push_cast; simp
    have herr_iff :
        discStepErr Tr (liftDiscreteHistory N η) (x + (N : ℤ)) (Nat.floor t) ↔
        discStepErr Tr (liftDiscreteHistory N η) x (Nat.floor t) := by
      unfold discStepErr liftDiscreteHistory
      have h0 : ((x + (N : ℤ) : ℤ) : Site N) = (x : Site N) := by simp
      have hL : ((x + (N : ℤ) - 1 : ℤ) : Site N) = ((x - 1 : ℤ) : Site N) := by
        simp [sub_eq_add_neg]
      have hR : ((x + (N : ℤ) + 1 : ℤ) : Site N) = ((x + 1 : ℤ) : Site N) := hsite 1
      rw [h0, hL, hR]
    have hval : liftDiscreteHistory N η (x + (N : ℤ)) (Nat.floor t) =
        liftDiscreteHistory N η x (Nat.floor t) := by
      simp [liftDiscreteHistory]
    by_cases h : discStepErr Tr (liftDiscreteHistory N η) x (Nat.floor t)
    · have h' : discStepErr Tr (liftDiscreteHistory N η) (x + (N : ℤ)) (Nat.floor t) :=
        herr_iff.mpr h
      simp [h, h', hval]
    · have h' : ¬ discStepErr Tr (liftDiscreteHistory N η) (x + (N : ℤ)) (Nat.floor t) :=
        fun hc => h (herr_iff.mp hc)
      simp [h, h', hval]

/-- Finite-ring (`Site N`) causal base-level `RandomHistory N (BaseRobustState D)` obtained by
quotienting `discToBaseRandomHistory Tr (liftRandomDiscreteHistory N H)`. -/
noncomputable def finDiscToBaseRandomHistory (N : ℕ) [NeZero N] {D : Type}
    (Tr : DetTr (DetRandState D)) (H : RandomDiscreteHistory N (DetRandState D)) :
    RandomHistory N (BaseRobustState D) where
  Ω := H.Ω
  mΩ := H.mΩ
  μ := H.μ
  isProb := H.isProb
  η := fun ω => quotHistory N (discToBaseHistory Tr (liftDiscreteHistory N (H.η ω)))

theorem liftRandomHistory_finDiscToBase (N : ℕ) [NeZero N] {D : Type}
    (Tr : DetTr (DetRandState D)) (H : RandomDiscreteHistory N (DetRandState D)) :
    liftRandomHistory N (finDiscToBaseRandomHistory N Tr H) =
      discToBaseRandomHistory Tr (liftRandomDiscreteHistory N H) := by
  cases H with
  | mk Ω μ η =>
    dsimp [liftRandomHistory, finDiscToBaseRandomHistory, discToBaseRandomHistory,
      liftRandomDiscreteHistory]
    congr 1
    funext ω
    exact liftHistory_quotHistory N (discToBaseHistory_lift_isPeriodic N Tr (η ω))

/-- **Base-Level (`k = 1`) Realization on Any Finite Ring `Site N` (`N ≠ 0`):**
Given ANY measurable `IsPerturbedCATrajectory Tr ε H` on `Site N`, the periodic lift of
`finDiscToBaseRandomHistory N Tr H` is a trajectory of
`Sec10Base.baseRobustMedium Tr hTM 1 1 (2 * ε) (1 / 2)`! -/
theorem finPerturbedCA_realizes_baseRobustMedium (N : ℕ) [NeZero N]
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {ε : ℝ} (hε : 0 ≤ ε)
    {H : RandomDiscreteHistory N (DetRandState D)}
    (hMeas : ∀ (x : Site N) (t : ℕ) (s : DetRandState D), MeasurableSet (H.siteEq x t s))
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    (baseRobustMedium Tr hTM 1 1 (2 * ε) (1 / 2) one_pos le_rfl (by linarith) (by norm_num)).IsTrajectory
      (liftRandomHistory N (finDiscToBaseRandomHistory N Tr H)) := by
  rw [liftRandomHistory_finDiscToBase N Tr H]
  have hMeas0 : IsMeasurableDiscreteHistory (liftRandomDiscreteHistory N H) :=
    fun x t s => hMeas (x : Site N) t s
  exact discBase_realizes_robustMedium hTM hε hMeas0
    (liftRandomDiscreteHistory_isPerturbedCATrajectory N hPert)

/-! #### Honest Ring-Mod-`N` Restoration Property (`HasRingRestorationProperty N`) & Ring `Lemma 10.5` -/

/-- Horizontal shift of a space-time rectangle `R` by `dx : ℝ`. -/
def shiftRectX (dx : ℝ) (R : STRect) : STRect where
  xLo := R.xLo + dx
  xHi := R.xHi + dx
  tLo := R.tLo
  tHi := R.tHi

theorem mem_shiftRectX_iff {dx : ℝ} {R : STRect} {p : ℝ × ℝ} :
    p ∈ (shiftRectX dx R).toSet ↔ (p.1 - dx, p.2) ∈ R.toSet := by
  simp only [STRect.mem_toSet, shiftRectX]
  constructor
  · rintro ⟨⟨h1, h2⟩, ht⟩; exact ⟨⟨by linarith, by linarith⟩, ht⟩
  · rintro ⟨⟨h1, h2⟩, ht⟩; exact ⟨⟨by linarith, by linarith⟩, ht⟩

theorem shiftRectX_zero (R : STRect) : shiftRectX 0 R = R := by
  cases R; simp [shiftRectX]

theorem shiftRectX_mono {dx : ℝ} {R₁ R₂ : STRect} (hsub : R₁.toSet ⊆ R₂.toSet) :
    (shiftRectX dx R₁).toSet ⊆ (shiftRectX dx R₂).toSet := by
  intro p hp
  rw [mem_shiftRectX_iff] at hp ⊢
  exact hsub hp

/-- Two space-time rectangles are **ring-disjoint modulo `N`** if every `q * N` horizontal translate
of `R₂` is disjoint from `R₁` (i.e., their projections onto the torus `(ℝ / Nℤ) × ℝ` are disjoint). -/
def RingDisjoint (N : ℕ) (R₁ R₂ : STRect) : Prop :=
  ∀ q : ℤ, Disjoint R₁.toSet (shiftRectX ((q * (N : ℤ) : ℤ) : ℝ) R₂).toSet

theorem RingDisjoint.mono {N : ℕ} {R₁ R₂ S₁ S₂ : STRect}
    (h : RingDisjoint N S₁ S₂) (h1 : R₁.toSet ⊆ S₁.toSet) (h2 : R₂.toSet ⊆ S₂.toSet) :
    RingDisjoint N R₁ R₂ :=
  fun q => (h q).mono h1 (shiftRectX_mono h2)

/-- If two disjoint rectangles `R₁, R₂` both sit inside a common rectangle `S` of x-width `≤ N`,
then `R₁` and `R₂` are **automatically ring-disjoint modulo `N`**! -/
theorem ringDisjoint_of_subset_width_le {N : ℕ} {R₁ R₂ S : STRect}
    (hdisj : Disjoint R₁.toSet R₂.toSet)
    (hsub1 : R₁.toSet ⊆ S.toSet) (hsub2 : R₂.toSet ⊆ S.toSet)
    (hwidth : S.xHi - S.xLo ≤ (N : ℝ)) :
    RingDisjoint N R₁ R₂ := by
  intro q
  by_cases hq : q = 0
  · subst hq
    simpa [shiftRectX_zero] using hdisj
  · rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_shiftRectX_iff] at hp2
    have hS1 := (STRect.mem_toSet.mp (hsub1 hp1)).1
    have hS2 := (STRect.mem_toSet.mp (hsub2 hp2)).1
    have hq_cases : (1 : ℝ) ≤ (q : ℝ) ∨ (q : ℝ) ≤ -1 := by
      rcases lt_or_gt_of_ne hq with hlt | hgt
      · right; exact_mod_cast (by omega : q ≤ -1)
      · left; exact_mod_cast (by omega : 1 ≤ q)
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rcases hq_cases with hge | hle
    · have : (N : ℝ) ≤ (q : ℝ) * (N : ℝ) := by nlinarith
      push_cast at hS2; linarith
    · have : (q : ℝ) * (N : ℝ) ≤ -(N : ℝ) := by nlinarith
      push_cast at hS2; linarith

/-- **Ring-Mod-`N` Restoration Property (`HasRingRestorationProperty N`):**
Identical to `Sec10.HasRestorationProperty`, except the `n` windows `c l + α_W V(B, T)` are
required to be pairwise disjoint **modulo `N`** (`RingDisjoint N`) so only genuinely distinct
ring sites are queried simultaneously. -/
def HasRingRestorationProperty (N : ℕ) {S : Type*}
    (α_W B T ε : ℝ) (Bad : Set S) (H : RandomHistory 0 S) : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
  ∀ (n : ℕ) (c : Fin n → ℝ × ℝ),
    (∀ l₁ l₂ : Fin n, l₁ ≠ l₂ →
      RingDisjoint N (STRect.centered α_W B T (c l₁)) (STRect.centered α_W B T (c l₂))) →
    (∀ l : Fin n, u ≤ (STRect.centered α_W B T (c l)).tLo) →
    ∀ (A : Set H.Ω), @MeasurableSet H.Ω (Sec10.pastSigmaLT H u) A →
      (H.μ (A ∩ ⋂ l : Fin n, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c l) })).toReal ≤
        (H.μ A).toReal * ε ^ n

/-- Ordinary `Sec10.HasRestorationProperty` immediately implies `HasRingRestorationProperty N`. -/
theorem hasRingRestorationProperty_of_hasRestorationProperty (N : ℕ) {S : Type*}
    {α_W B T ε : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : Sec10.HasRestorationProperty α_W B T ε Bad H) :
    HasRingRestorationProperty N α_W B T ε Bad H := by
  intro u hu n c hRDisj hTime A hA
  refine hRestor u hu n c (fun l₁ l₂ hne => ?_) hTime A hA
  simpa [shiftRectX_zero] using hRDisj l₁ l₂ hne 0

/-- **Finite Restoration-Cover Union Bound from `HasRingRestorationProperty N`:**
Only ever invokes `n = 1` (zero multi-site wraparound needed!). -/
theorem ring_restor_cover_prob_le {N : ℕ} {S : Type*}
    {α_W B T ε : ℝ} {Bad : Set S} {H : RandomHistory 0 S}
    (hRestor : HasRingRestorationProperty N α_W B T ε Bad H)
    {K : ℕ} (c : Fin K → ℝ × ℝ)
    (hc_time : ∀ j : Fin K, 0 ≤ (STRect.centered α_W B T (c j)).tLo)
    {Bad_ev : Set H.Ω}
    (hCov : Bad_ev ⊆ ⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :
    (H.μ Bad_ev).toReal ≤ (K : ℝ) * ε := by
  have hsingle : ∀ j : Fin K,
      (H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }).toReal ≤ ε := by
    intro j
    have h1 := hRestor 0 le_rfl 1 (fun _ => c j)
      (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
      (fun _ => hc_time j) Set.univ (@MeasurableSet.univ H.Ω (Sec10.pastSigmaLT H 0))
    simpa [Set.iInter_const, pow_one] using h1
  have hμ : H.μ Bad_ev ≤ ∑ j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) } := by
    calc H.μ Bad_ev
        ≤ H.μ (⋃ j : Fin K, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) :=
          measure_mono hCov
      _ ≤ ∑' j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) } :=
          measure_iUnion_le _
      _ = ∑ j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) } :=
          tsum_fintype _
  have hsum_ne : (∑ j : Fin K, H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hsum_ne hμ
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hreal
  calc (H.μ Bad_ev).toReal
      ≤ ∑ j : Fin K, (H.μ { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c j) }).toReal := hreal
    _ ≤ ∑ _j : Fin K, ε := Finset.sum_le_sum fun j _ => hsingle j
    _ = (K : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Ring-Mod-`N` `Lemma 10.5` (Restoration Preservation on `Site N` up to `alphaW * B* ≤ N`):**
Whenever `alphaW * Bstar ≤ N` (`13 * B* ≤ N`), `2β B ≤ B*`, `2β T ≤ T*`, and
`cDam * ((B*/B)(T*/T)ε)^2 ≤ ε*`, ANY adapted simulation `Φ_star` implementing `damageMap`
preserves **`HasRingRestorationProperty N`** from `(B, T, ε)` to `(B*, T*, ε*)`! -/
theorem ring_lemma_10_5_restoration_preservation {N : ℕ} {S Sstar : Type*}
    {B T Bstar Tstar ε εstar : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hε : 0 ≤ ε)
    (hScaleX : 2 * Sec10.beta * B ≤ Bstar) (hScaleT : 2 * Sec10.beta * T ≤ Tstar)
    (hRingFit : Sec10.alphaW * Bstar ≤ (N : ℝ))
    (hEps : Sec10.cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2 ≤ εstar)
    {Bad : Set S} {Badstar : Set Sstar}
    {H : RandomHistory 0 S}
    (hRestor : HasRingRestorationProperty N Sec10.alphaW B T ε Bad H)
    (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : Sec10.IsAdapted Φ_star H)
    (hDamMap : ∀ η, damageSet Badstar (Φ_star η) =
      Sec10.damageMap Sec10.gamma Sec10.beta B T Bstar Tstar (damageSet Bad η)) :
    HasRingRestorationProperty N Sec10.alphaW Bstar Tstar εstar Badstar
      ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ := by
  have hBstar : 0 < Bstar := by norm_num [Sec10.beta, Sec10.gamma] at hScaleX; linarith
  have hTstar : 0 < Tstar := by norm_num [Sec10.beta, Sec10.gamma] at hScaleT; linarith
  have hBle : B ≤ Bstar := by norm_num [Sec10.beta, Sec10.gamma] at hScaleX; linarith
  have hTle : T ≤ Tstar := by norm_num [Sec10.beta, Sec10.gamma] at hScaleT; linarith
  intro u hu n c hRDisj hTime A hA_meas
  have hA_meas' : @MeasurableSet H.Ω (Sec10.pastSigmaLT H u) A := hAdapted u A hA_meas
  let E : Fin n → Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun l => Sec10.disjointPairs Sec10.alphaW Sec10.alphaIn B T Bstar Tstar (c l)
  let Choices : Finset (∀ l : Fin n, (ℤ × ℤ) × (ℤ × ℤ)) := Fintype.piFinset E
  let target : Set H.Ω :=
    A ∩ ⋂ l : Fin n, { ω | RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) (c l) }
  let branch : (∀ l : Fin n, (ℤ × ℤ) × (ℤ × ℤ)) → Set H.Ω := fun f =>
    A ∩ ⋂ k : Fin (n * 2),
      { ω | RestorEvent B T (damageSet Bad (H.η ω))
          (Sec10.gridCenter B T (let p := finProdFinEquiv.symm k; if p.2 = 0 then (f p.1).1 else (f p.1).2)) }
  have hsub : target ⊆ ⋃ f ∈ Choices, branch f := by
    intro ω ⟨hωA, hωInter⟩
    have hchoose : ∀ l : Fin n, ∃ e ∈ E l,
        RestorEvent B T (damageSet Bad (H.η ω)) (Sec10.gridCenter B T e.1) ∧
        RestorEvent B T (damageSet Bad (H.η ω)) (Sec10.gridCenter B T e.2) := by
      intro l
      have hl : RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) (c l) :=
        Set.mem_iInter.mp hωInter l
      rw [hDamMap (H.η ω)] at hl
      have hcan := (Sec10.lemma_10_5_canonical_sim hB hT hScaleX hScaleT hEps
        (damageSet Bad (H.η ω)) (c l)).2.1
      rw [show Sec10.gRestor Bstar Tstar
          (Sec10.damageMap Sec10.gamma Sec10.beta B T Bstar Tstar (damageSet Bad (H.η ω))) (c l) = 1
        by simp [Sec10.gRestor, hl]] at hcan
      by_contra hnone
      push Not at hnone
      have hzero : ∑ e ∈ E l,
          Sec10.gRestor B T (damageSet Bad (H.η ω)) (Sec10.gridCenter B T e.1) *
          Sec10.gRestor B T (damageSet Bad (H.η ω)) (Sec10.gridCenter B T e.2) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        by_cases h1 : RestorEvent B T (damageSet Bad (H.η ω)) (Sec10.gridCenter B T e.1)
        · have h2 : ¬ RestorEvent B T (damageSet Bad (H.η ω)) (Sec10.gridCenter B T e.2) :=
            hnone e he h1
          simp [Sec10.gRestor, h1, h2]
        · simp [Sec10.gRestor, h1]
      linarith
    choose f hf_mem hf_ev using hchoose
    refine Set.mem_biUnion (Fintype.mem_piFinset.mpr hf_mem) ?_
    refine ⟨hωA, Set.mem_iInter.mpr fun k => ?_⟩
    set p := finProdFinEquiv.symm k
    dsimp only
    split_ifs
    · exact (hf_ev p.1).1
    · exact (hf_ev p.1).2
  have hbranch_bound : ∀ f ∈ Choices,
      (H.μ (branch f)).toReal ≤ (H.μ A).toReal * ε ^ (n * 2) := by
    intro f hf
    have hfE : ∀ l : Fin n, f l ∈ E l := Fintype.mem_piFinset.mp hf
    let cf : Fin (n * 2) → ℝ × ℝ := fun k =>
      Sec10.gridCenter B T (let p := finProdFinEquiv.symm k; if p.2 = 0 then (f p.1).1 else (f p.1).2)
    have hcf_rdisj : ∀ k₁ k₂ : Fin (n * 2), k₁ ≠ k₂ →
        RingDisjoint N (STRect.centered Sec10.alphaW B T (cf k₁))
                       (STRect.centered Sec10.alphaW B T (cf k₂)) := by
      intro k₁ k₂ hne
      rcases hsymm1 : finProdFinEquiv.symm k₁ with ⟨l₁, b₁⟩
      rcases hsymm2 : finProdFinEquiv.symm k₂ with ⟨l₂, b₂⟩
      have hp_ne : (l₁, b₁) ≠ (l₂, b₂) :=
        fun h => hne (finProdFinEquiv.symm.injective (hsymm1.trans (h.trans hsymm2.symm)))
      have hspec1 := Sec10.mem_disjointPairs.mp (hfE l₁)
      have hspec2 := Sec10.mem_disjointPairs.mp (hfE l₂)
      have hsub1 : (STRect.centered Sec10.alphaW B T (cf k₁)).toSet ⊆
          (STRect.centered Sec10.alphaW Bstar Tstar (c l₁)).toSet := by
        dsimp only [cf]; rw [hsymm1]; dsimp only; split_ifs
        · exact hspec1.2.2.2.1
        · exact hspec1.2.2.2.2
      have hsub2 : (STRect.centered Sec10.alphaW B T (cf k₂)).toSet ⊆
          (STRect.centered Sec10.alphaW Bstar Tstar (c l₂)).toSet := by
        dsimp only [cf]; rw [hsymm2]; dsimp only; split_ifs
        · exact hspec2.2.2.2.1
        · exact hspec2.2.2.2.2
      by_cases hl : l₁ = l₂
      · subst hl
        have hb_ne : b₁ ≠ b₂ := fun hb => hp_ne (Prod.ext rfl hb)
        have hdisj0 : Disjoint (STRect.centered Sec10.alphaW B T (cf k₁)).toSet
                               (STRect.centered Sec10.alphaW B T (cf k₂)).toSet := by
          fin_cases b₁ <;> fin_cases b₂
          · exact absurd rfl hb_ne
          · dsimp only [cf]; rw [hsymm1, hsymm2]; simpa using hspec1.2.2.1
          · dsimp only [cf]; rw [hsymm1, hsymm2]; simpa using hspec1.2.2.1.symm
          · exact absurd rfl hb_ne
        have hwidth : (STRect.centered Sec10.alphaW Bstar Tstar (c l₁)).xHi -
            (STRect.centered Sec10.alphaW Bstar Tstar (c l₁)).xLo ≤ (N : ℝ) := by
          simp only [STRect.centered_xLo, STRect.centered_xHi]
          linarith
        exact ringDisjoint_of_subset_width_le hdisj0 hsub1 hsub2 hwidth
      · exact (hRDisj l₁ l₂ hl).mono hsub1 hsub2
    have hcf_time : ∀ k : Fin (n * 2), u ≤ (STRect.centered Sec10.alphaW B T (cf k)).tLo := by
      intro k
      set p := finProdFinEquiv.symm k
      have hspec := Sec10.mem_disjointPairs.mp (hfE p.1)
      have hsubk : (STRect.centered Sec10.alphaW B T (cf k)).toSet ⊆
          (STRect.centered Sec10.alphaW Bstar Tstar (c p.1)).toSet := by
        dsimp only [cf, p]; split_ifs
        · exact hspec.2.2.2.1
        · exact hspec.2.2.2.2
      have hxlt : (STRect.centered Sec10.alphaW B T (cf k)).xLo <
          (STRect.centered Sec10.alphaW B T (cf k)).xHi := by
        simp only [STRect.centered_xLo, STRect.centered_xHi]
        have : 0 < Sec10.alphaW * B := mul_pos (by norm_num [Sec10.alphaW, Sec10.gamma]) hB
        linarith
      have htlt : (STRect.centered Sec10.alphaW B T (cf k)).tLo <
          (STRect.centered Sec10.alphaW B T (cf k)).tHi := by
        simp only [STRect.centered_tLo, STRect.centered_tHi]
        have : 0 < Sec10.alphaW * T := mul_pos (by norm_num [Sec10.alphaW, Sec10.gamma]) hT
        linarith
      exact (hTime p.1).trans (STRect.tLo_le_of_subset hxlt htlt hsubk)
    exact hRestor u hu (n * 2) cf hcf_rdisj hcf_time A hA_meas'
  have hμ_le : H.μ target ≤ ∑ f ∈ Choices, H.μ (branch f) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hsum_ne_top : (∑ f ∈ Choices, H.μ (branch f)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have hreal : (H.μ target).toReal ≤ ∑ f ∈ Choices, (H.μ (branch f)).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
    rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1
  have hsum_le : ∑ f ∈ Choices, (H.μ (branch f)).toReal ≤
      (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2)) := by
    calc ∑ f ∈ Choices, (H.μ (branch f)).toReal
        ≤ ∑ _f ∈ Choices, ((H.μ A).toReal * ε ^ (n * 2)) := Finset.sum_le_sum hbranch_bound
      _ = (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_prod : (Choices.card : ℝ) ≤
      (Sec10.cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n := by
    rw [show Choices.card = ∏ l : Fin n, (E l).card from Fintype.card_piFinset E, Nat.cast_prod]
    calc ∏ l : Fin n, ((E l).card : ℝ)
        ≤ ∏ _l : Fin n, (Sec10.cDam * ((Bstar / B) * (Tstar / T)) ^ 2) := by
          gcongr with l _
          exact Sec10.card_disjointPairs_le (α_W := Sec10.alphaW) (α_in := Sec10.alphaIn)
            (by norm_num [Sec10.alphaIn, Sec10.gamma]) hB hT hBle hTle (c l)
      _ = (Sec10.cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA0 : 0 ≤ (H.μ A).toReal := ENNReal.toReal_nonneg
  have hε2n : 0 ≤ (H.μ A).toReal * ε ^ (n * 2) := mul_nonneg hA0 (pow_nonneg hε _)
  have hstep1 : (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2)) ≤
      (H.μ A).toReal * (Sec10.cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) ^ n := by
    calc (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2))
        ≤ (Sec10.cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n * ((H.μ A).toReal * ε ^ (n * 2)) :=
          mul_le_mul_of_nonneg_right hcard_prod hε2n
      _ = (H.μ A).toReal * ((Sec10.cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n * (ε ^ 2) ^ n) := by
          rw [show n * 2 = 2 * n by ring, pow_mul]; ring
      _ = (H.μ A).toReal * (Sec10.cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) ^ n := by
          rw [← mul_pow]; congr 2; ring
  have hstep2 : (H.μ A).toReal * (Sec10.cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) ^ n ≤
      (H.μ A).toReal * εstar ^ n := by
    apply mul_le_mul_of_nonneg_left _ hA0
    apply pow_le_pow_left₀ _ hEps n
    have hc : 0 ≤ Sec10.cDam := by linarith [Sec10.cDam_ge_one]
    positivity
  exact hreal.trans (hsum_le.trans (hstep1.trans hstep2))

/-- Level-`k → k+1` specialization of `ring_lemma_10_5_restoration_preservation` to `Sec11.Params`. -/
theorem ring_level_restoration_preservation {N : ℕ} {S Sstar : Type*}
    (p : Sec11.Params) (hR : 960 ≤ p.R) (hcDam : 2 * Sec10.cDam ≤ p.cDam)
    {tHi₁ ε : ℝ} (htHi : 0 < tHi₁) (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hFit : Sec10.alphaW * p.B (k + 1) ≤ (N : ℝ))
    {Bad : Set S} {Badstar : Set Sstar} {H : RandomHistory 0 S}
    (hRestor : HasRingRestorationProperty N Sec10.alphaW (p.B k) (p.T_hi tHi₁ k) (p.eps ε k) Bad H)
    (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : Sec10.IsAdapted Φ_star H)
    (hDamMap : ∀ η, damageSet Badstar (Φ_star η) =
      Sec10.damageMap Sec10.gamma Sec10.beta (p.B k) (p.T_hi tHi₁ k)
        (p.B (k + 1)) (p.T_hi tHi₁ (k + 1)) (damageSet Bad η)) :
    HasRingRestorationProperty N Sec10.alphaW (p.B (k + 1)) (p.T_hi tHi₁ (k + 1))
      (p.eps ε (k + 1)) Badstar ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ := by
  have ⟨hScaleX, hScaleT⟩ := params_scale_separation p hR htHi hk
  have hEps := level_restoration_eps_bound p (cDam_cond_of_two_mul p hcDam) (ε := ε) htHi hk
  exact ring_lemma_10_5_restoration_preservation (p.B_pos k) (p.T_hi_pos htHi k)
    (p.eps_nonneg hε k) hScaleX hScaleT hFit hEps hRestor Φ_star hAdapted hDamMap

end PeriodicLifting

/-! ### Part 2: Finite-Ring `Sec06.FiniteMedium N` Tower, `WindowStable`, & `HasTrickleDown` -/

section FiniteRingTower

/-- Exponential lower bound `3 ^ k ≤ p.B (k + 1)` for any `p : Sec11.Params`. -/
theorem params_B_ge_pow (p : Sec11.Params) : ∀ k : ℕ, (3 : ℝ) ^ k ≤ p.B (k + 1) := by
  intro k
  induction k with
  | zero => simp [Sec11.Params.B]
  | succ m ih =>
    rw [p.B_succ (by omega : 1 ≤ m + 1)]
    have hQ3 : 3 ≤ p.Q (m + 1) := by
      unfold Sec11.Params.Q
      have h1 : p.R ^ 1 ≤ p.R ^ (m + 1 + 1 + p.shift) :=
        pow_le_pow_right₀ (by linarith [p.hR]) (by omega)
      rw [pow_one] at h1
      linarith [p.hR]
    calc (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 := by rw [pow_succ]
      _ ≤ p.B (m + 1) * p.Q (m + 1) := mul_le_mul ih hQ3 (by norm_num) (p.B_pos _).le

/-- **Constructive Finite-Ring Truncation Level (`exists_truncation_level`):**
For ANY `p : Sec11.Params` and ANY ring size `N : ℕ`, constructively selects the smallest
top level `L : ℕ` with `(N : ℝ) < 5 * p.B (L + 2)` (which also satisfies `5 * p.B (L + 1) ≤ N`
whenever `5 * p.B 2 ≤ N`, i.e., `L > 0`!). -/
theorem exists_truncation_level (p : Sec11.Params) (N : ℕ) :
    ∃ L : ℕ, (N : ℝ) < 5 * p.B (L + 2) ∧ (0 < L → 5 * p.B (L + 1) ≤ (N : ℝ)) := by
  classical
  have hex : ∃ L : ℕ, (N : ℝ) < 5 * p.B (L + 2) := by
    refine ⟨N, ?_⟩
    have hnat : ∀ m : ℕ, m ≤ 3 ^ m := by
      intro m; induction m with
      | zero => norm_num
      | succ r ihr =>
        have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
        calc r + 1 ≤ 3 ^ r + 1 := Nat.add_le_add_right ihr 1
          _ ≤ 3 ^ r + 2 * 3 ^ r := by omega
          _ = 3 ^ (r + 1) := by rw [pow_succ]; ring
    have h1 : (N : ℝ) ≤ (3 : ℝ) ^ N := by exact_mod_cast hnat N
    have h2 : (3 : ℝ) ^ (N + 1) ≤ p.B (N + 2) := params_B_ge_pow p (N + 1)
    have h3 : (3 : ℝ) ^ N < (3 : ℝ) ^ (N + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
      linarith
    linarith
  let L : ℕ := Nat.find hex
  refine ⟨L, Nat.find_spec hex, fun hL_pos => ?_⟩
  have hnot : ¬ ((N : ℝ) < 5 * p.B ((L - 1) + 2)) := Nat.find_min hex (by omega)
  have heq : (L - 1) + 2 = L + 1 := by omega
  rw [heq] at hnot
  linarith

/-- **Ring-Safe Truncation Level (`alphaW * p.B (L + 1) ≤ N < alphaW * p.B (L + 2)`):**
For any `N ≥ 13` (`Sec10.alphaW = 13`), finds the exact top level `L` up to which
`ring_level_restoration_preservation` (`alphaW * B_{k+1} ≤ N`) applies at EVERY level `1 ≤ k ≤ L`! -/
theorem exists_ring_safe_truncation_level (p : Sec11.Params) {N : ℕ} (hN : 13 ≤ N) :
    ∃ L : ℕ, Sec10.alphaW * p.B (L + 1) ≤ (N : ℝ) ∧ (N : ℝ) < Sec10.alphaW * p.B (L + 2) := by
  classical
  have hex : ∃ L : ℕ, (N : ℝ) < Sec10.alphaW * p.B (L + 2) := by
    refine ⟨N, ?_⟩
    have hnat : ∀ m : ℕ, m ≤ 3 ^ m := by
      intro m; induction m with
      | zero => norm_num
      | succ r ihr =>
        have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
        calc r + 1 ≤ 3 ^ r + 1 := Nat.add_le_add_right ihr 1
          _ ≤ 3 ^ r + 2 * 3 ^ r := by omega
          _ = 3 ^ (r + 1) := by rw [pow_succ]; ring
    have h1 : (N : ℝ) ≤ (3 : ℝ) ^ N := by exact_mod_cast hnat N
    have h2 : (3 : ℝ) ^ (N + 1) ≤ p.B (N + 2) := params_B_ge_pow p (N + 1)
    have h3 : (3 : ℝ) ^ N < (3 : ℝ) ^ (N + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
      linarith
    have ha : Sec10.alphaW = 13 := by norm_num [Sec10.alphaW, Sec10.gamma]
    rw [ha]
    linarith
  let L : ℕ := Nat.find hex
  refine ⟨L, ?_, Nat.find_spec hex⟩
  cases hL : L with
  | zero =>
    simp only [zero_add, Sec11.Params.B, mul_one]
    have ha : Sec10.alphaW = 13 := by norm_num [Sec10.alphaW, Sec10.gamma]
    rw [ha]
    exact_mod_cast hN
  | succ d =>
    have hnot : ¬ ((N : ℝ) < Sec10.alphaW * p.B (d + 2)) := Nat.find_min hex (by omega)
    linarith

/-- **Canonical Finite-Ring Medium `Sec10.RobustMedium → Sec06.FiniteMedium N`:**
A finite-ring random history `H : RandomHistory N S` is a trajectory of `robustMediumToFiniteMedium N M`
iff its periodic `ℤ`-lift `liftRandomHistory N H` is a trajectory of `M`! -/
def robustMediumToFiniteMedium (N : ℕ) {S Det : Type*}
    (M : Sec10.RobustMedium S Det) : Sec06.FiniteMedium N S where
  B := M.B
  hB := M.hB
  vacant := M.spec.vacant
  vac := M.spec.vac
  vac_mem := M.spec.vac_mem
  isTraj := fun H => M.IsTrajectory (liftRandomHistory N H)

/-- **Constructive `Sec06.FiniteGeneralSimulation` from `Sec20.Full.lemma_11_7_robust_simulation`:**
Given translation-invariant encoder `encCfg_0` and decoder `decHist_0` (with `decHist_0 (η)` at `t = 0`
recovering `ξ` whenever `η · 0 = encCfg_0 ξ`) and `Sec20.Full.LevelSimWitness` on lifted trajectories,
constructs a genuine `Sec06.FiniteGeneralSimulation` between the two finite-ring media! -/
noncomputable def finiteGeneralSim_of_levelSim (N : ℕ) [NeZero N]
    {S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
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
    (encCfg_0 : Config 0 Sstar → Config 0 S)
    (decHist_0 : History 0 S → History 0 Sstar)
    (hEnc_TI : IsTranslationInvariantCfg encCfg_0)
    (hDec_TI : IsTranslationInvariantHist decHist_0)
    (hDec_init : ∀ (ξ : Config 0 Sstar) (η : History 0 S),
      (∀ x, η x 0 = encCfg_0 ξ x) → ∀ x, decHist_0 η x 0 = ξ x)
    (hWit : ∀ (ξ : Config N Sstar) (H : RandomHistory N S),
      M_k.IsTrajectory (liftRandomHistory N H) →
      (∀ ω x, H.η ω x 0 = descendEncCfg N encCfg_0 ξ x) →
      LevelSimWitness p c C_util C_pkt toMacro tLo₁ tHi₁ ε ε'₁ k M_k M_next
        (liftRandomHistory N H) decHist_0) :
    Sec06.FiniteGeneralSimulation
      (robustMediumToFiniteMedium N M_k)
      (robustMediumToFiniteMedium N M_next) where
  encCfg := descendEncCfg N encCfg_0
  decHist := descendDecHist N decHist_0
  sim_traj := by
    intro ξ H hTraj hInit
    have hW := hWit ξ H hTraj hInit
    have hSim := (lemma_11_7_robust_simulation p c C_util C_pkt toMacro hk htLo htHi_pos htHi_ratio
      hε hΔ5 hR960 hK8 hcDam hRatio_k M_k M_next (liftRandomHistory N H) decHist_0 hTraj hW).1
    have hLiftEq :
        liftRandomHistory N ⟨H.Ω, H.μ, fun ω => descendDecHist N decHist_0 (H.η ω)⟩ =
          ⟨H.Ω, H.μ, fun ω => decHist_0 ((liftRandomHistory N H).η ω)⟩ := by
      dsimp [liftRandomHistory]
      congr 1
      funext ω
      exact liftHistory_descendDecHist N hDec_TI (H.η ω)
    refine ⟨?_, ?_⟩
    · change M_next.IsTrajectory
        (liftRandomHistory N ⟨H.Ω, H.μ, fun ω => descendDecHist N decHist_0 (H.η ω)⟩)
      rw [hLiftEq]
      exact hSim
    · intro ω x
      have hInit0 : ∀ y : ℤ, liftHistory N (H.η ω) y 0 = encCfg_0 (liftConfig1D N ξ) y := by
        intro y
        have h1 := hInit ω (y : Site N)
        have h2 := congrFun (liftConfig1D_descendEncCfg N hEnc_TI ξ) y
        dsimp [liftHistory, liftConfig1D] at h2 ⊢
        exact h1.trans h2
      have h0 := hDec_init (liftConfig1D N ξ) (liftHistory N (H.η ω)) hInit0 (x.val : ℤ)
      simpa [descendDecHist, quotHistory, liftConfig1D] using h0

/-- **Discharging `Sec06.FiniteMedium.WindowStable` from `Sec10.HasRestorationProperty`:**
If deviating from `proj (ξ x)` or becoming vacant during `[j * D, (j + 1) * D]` implies a
restoration event at center `c x j` (with `0 ≤ tLo`), then `(robustMediumToFiniteMedium N M).WindowStable`
holds with `ε_top = M.ε`! -/
theorem finite_windowStable_of_restorCover {N : ℕ} {S Det V : Type*}
    (M : Sec10.RobustMedium S Det) (proj : S → V) (ξ : Config N S) (D : ℝ)
    (hCov : ∀ (H : RandomHistory N S),
      M.IsTrajectory (liftRandomHistory N H) →
      (∀ ω z, H.η ω z 0 = ξ z) →
      ∀ (x : Site N) (j : ℕ),
        ∃ c : ℝ × ℝ,
          0 ≤ (STRect.centered M.α_W (M.B : ℝ) M.T_hi c).tLo ∧
          { ω | ∃ t : ℝ, (j : ℝ) * D ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * D ∧
                (H.η ω x t ∈ M.spec.vacant ∨ proj (H.η ω x t) ≠ proj (ξ x)) } ⊆
            { ω | RestorEvent (M.B : ℝ) M.T_hi
              (damageSet M.spec.bad (liftHistory N (H.η ω))) c }) :
    (robustMediumToFiniteMedium N M).WindowStable proj ξ M.ε D := by
  intro H hTraj hInit x j
  obtain ⟨c, hc_time, hsub⟩ := hCov H hTraj hInit x j
  have hsub' : { ω : (liftRandomHistory N H).Ω | ∃ t : ℝ, (j : ℝ) * D ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * D ∧
        (H.η ω x t ∈ M.spec.vacant ∨ proj (H.η ω x t) ≠ proj (ξ x)) } ⊆
      ⋃ _ : Fin 1, { ω | RestorEvent (M.B : ℝ) M.T_hi
        (damageSet M.spec.bad ((liftRandomHistory N H).η ω)) c } := by
    simpa only [Set.iUnion_const, liftRandomHistory] using hsub
  have h1 := Sec21.SelfOrgHooks.restor_cover_prob_le_of_hasRestorationProperty
    hTraj.2.1 (fun _ : Fin 1 => c) (fun _ => hc_time) hsub'
  simpa [liftRandomHistory, robustMediumToFiniteMedium] using h1

/-- **Discharging `WindowStable` from `HasRingRestorationProperty N` (Only Uses `n = 1`!):**
Proves `WindowStable` cleanly even when ONLY torus-disjoint restoration holds on `Site N`. -/
theorem ring_windowStable_of_restorCover {N : ℕ} {S V : Type*}
    (M_fin : Sec06.FiniteMedium N S) (proj : S → V) (ξ : Config N S)
    {α_W T ε D : ℝ} {Bad : Set S}
    (hRingRestor : ∀ (H : RandomHistory N S), M_fin.isTraj H →
      HasRingRestorationProperty N α_W (M_fin.B : ℝ) T ε Bad (liftRandomHistory N H))
    (hCov : ∀ (H : RandomHistory N S), M_fin.isTraj H →
      (∀ ω z, H.η ω z 0 = ξ z) →
      ∀ (x : Site N) (j : ℕ),
        ∃ c : ℝ × ℝ,
          0 ≤ (STRect.centered α_W (M_fin.B : ℝ) T c).tLo ∧
          { ω | ∃ t : ℝ, (j : ℝ) * D ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * D ∧
                (H.η ω x t ∈ M_fin.vacant ∨ proj (H.η ω x t) ≠ proj (ξ x)) } ⊆
            { ω | RestorEvent (M_fin.B : ℝ) T
              (damageSet Bad (liftHistory N (H.η ω))) c }) :
    M_fin.WindowStable proj ξ ε D := by
  intro H hTraj hInit x j
  obtain ⟨c, hc_time, hsub⟩ := hCov H hTraj hInit x j
  have hsub' : { ω : (liftRandomHistory N H).Ω | ∃ t : ℝ, (j : ℝ) * D ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * D ∧
        (H.η ω x t ∈ M_fin.vacant ∨ proj (H.η ω x t) ≠ proj (ξ x)) } ⊆
      ⋃ _ : Fin 1, { ω | RestorEvent (M_fin.B : ℝ) T
        (damageSet Bad ((liftRandomHistory N H).η ω)) c } := by
    simpa only [Set.iUnion_const, liftRandomHistory] using hsub
  have h1 := ring_restor_cover_prob_le (hRingRestor H hTraj) (fun _ : Fin 1 => c)
    (fun _ => hc_time) hsub'
  simpa [liftRandomHistory] using h1

/-- **Discharging `Sec06.FiniteGeneralSimulation.HasTrickleDown` from `HasRestorationProperty`:**
If a trickle-down failure `E₂ \ E₁'` at level `k` (`1 ≤ k`) is covered by at most
`4 * p.Q k * p.U' k` restoration centers (with `0 ≤ tLo`), then `Φ.HasTrickleDown` holds with
exact rate `p.eps'' ε k`! -/
theorem finite_hasTrickleDown_of_restorCover {N : ℕ} {S₁ S₂ Det₁ Det₂ V₁ V₂ : Type*} {Q : ℕ}
    (p : Sec11.Params) {k : ℕ} {ε D₁ D₂ : ℝ} (hε : 0 ≤ ε)
    {M₁ : Sec10.RobustMedium S₁ Det₁} {M₂ : Sec10.RobustMedium S₂ Det₂}
    (hMeps : M₁.ε = p.eps ε k)
    (Φ : Sec06.FiniteGeneralSimulation
      (robustMediumToFiniteMedium N M₁) (robustMediumToFiniteMedium N M₂))
    (ϕ_enc : S₂ → Fin Q → S₁) (proj₁ : S₁ → V₁) (proj₂ : S₂ → V₂)
    (hCov : ∀ (ξ : Config N S₂) (H : RandomHistory N S₁),
      M₁.IsTrajectory (liftRandomHistory N H) →
      (∀ ω x, H.η ω x 0 = Φ.encCfg ξ x) →
      ∀ (x₂ : Site N) (a : Fin Q) (t₀ : ℝ),
        let x₁ : Site N := x₂ + ((a.1 * M₁.B : ℕ) : Site N)
        let η₂ : H.Ω → History N S₂ := fun ω => Φ.decHist (H.η ω)
        let E₂ : Set H.Ω :=
          { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₂ < t → t ≤ t₀ + D₂ →
                η₂ ω x₂ t ∉ M₂.spec.vacant ∧ proj₂ (η₂ ω x₂ t) = proj₂ (η₂ ω x₂ t₀) }
        let E₁' : Set H.Ω :=
          { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₁ < t → t ≤ t₀ + D₁ →
                H.η ω x₁ t ∉ M₁.spec.vacant ∧
                proj₁ (H.η ω x₁ t) = proj₁ (ϕ_enc (η₂ ω x₂ t) a) }
        ∃ (K : ℕ) (c : Fin K → ℝ × ℝ),
          (K : ℝ) ≤ 4 * p.Q k * p.U' k ∧
          (∀ j : Fin K, 0 ≤ (STRect.centered M₁.α_W (M₁.B : ℝ) M₁.T_hi (c j)).tLo) ∧
          (E₂ \ E₁') ⊆
            ⋃ j : Fin K, { ω | RestorEvent (M₁.B : ℝ) M₁.T_hi
              (damageSet M₁.spec.bad (liftHistory N (H.η ω))) (c j) }) :
    Φ.HasTrickleDown ϕ_enc proj₁ proj₂ D₁ D₂ (p.eps'' ε k) := by
  intro ξ H hTraj hInit x₂ a t₀
  obtain ⟨K, c, hK_le, hc_time, hsub⟩ := hCov ξ H hTraj hInit x₂ a t₀
  have hRestor : Sec10.HasRestorationProperty M₁.α_W (M₁.B : ℝ) M₁.T_hi (p.eps ε k)
      M₁.spec.bad (liftRandomHistory N H) := by
    rw [← hMeps]; exact hTraj.2.1
  have hK1 : (K : ℝ) ≤ 1 * (4 * p.Q k * p.U' k) := by linarith
  have h1 := Sec21.SelfOrgHooks.trickle_prob_le_of_restorCover p hε hRestor c hc_time hK1 hsub
  simpa [liftRandomHistory, robustMediumToFiniteMedium, one_mul] using h1

/-- **Discharging `Sec06.FiniteGeneralSimulation.HasTrickleDown` via `Sec20.Full.lemma_11_7_trickle_down`:**
Connects clean 4-error-correcting colony tracks (`C_util`, `C_pkt`) + restoration-cover island
probability bound directly into `Sec06.FiniteGeneralSimulation.HasTrickleDown` with `p.eps'' ε k`! -/
theorem finite_hasTrickleDown_of_lemma_11_7_trickle_down {N : ℕ}
    {S₁ S₂ Det₁ Det₂ V₁ V₂ UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star Q : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (p : Sec11.Params) {k : ℕ} {ε D₁ D₂ : ℝ} (hε : 0 ≤ ε)
    {M₁ : Sec10.RobustMedium S₁ Det₁} {M₂ : Sec10.RobustMedium S₂ Det₂}
    (hMeps : M₁.ε = p.eps ε k)
    (Φ : Sec06.FiniteGeneralSimulation
      (robustMediumToFiniteMedium N M₁) (robustMediumToFiniteMedium N M₂))
    (ϕ_enc : S₂ → Fin Q → S₁) (proj₁ : S₁ → V₁) (proj₂ : S₂ → V₂)
    (hColonyTrack : ∀ (ξ : Config N S₂) (H : RandomHistory N S₁),
      M₁.IsTrajectory (liftRandomHistory N H) →
      (∀ ω x, H.η ω x 0 = Φ.encCfg ξ x) →
      ∀ (x₂ : Site N) (a : Fin Q) (t₀ : ℝ),
        let x₁ : Site N := x₂ + ((a.1 * M₁.B : ℕ) : Site N)
        let η₂ : H.Ω → History N S₂ := fun ω => Φ.decHist (H.η ω)
        let E₂ : Set H.Ω :=
          { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₂ < t → t ≤ t₀ + D₂ →
                η₂ ω x₂ t ∉ M₂.spec.vacant ∧ proj₂ (η₂ ω x₂ t) = proj₂ (η₂ ω x₂ t₀) }
        let E₁' : Set H.Ω :=
          { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₁ < t → t ≤ t₀ + D₁ →
                H.η ω x₁ t ∉ M₁.spec.vacant ∧
                proj₁ (H.η ω x₁ t) = proj₁ (ϕ_enc (η₂ ω x₂ t) a) }
        ∃ (tr : H.Ω → ColonyEncodedTracks Sym N_util N_pkt P_star)
          (u : H.Ω → MacroCellState UtilMsg PktMsg P_star)
          (K : ℕ) (c : Fin K → ℝ × ℝ),
          (∀ ω ut pl, u ω = some (ut, pl) → ut ≠ C_util.vac) ∧
          (K : ℝ) ≤ 4 * p.Q k * p.U' k ∧
          (∀ j : Fin K, 0 ≤ (STRect.centered M₁.α_W (M₁.B : ℝ) M₁.T_hi (c j)).tLo) ∧
          (∀ ω, ω ∉ (⋃ j : Fin K, { ω | RestorEvent (M₁.B : ℝ) M₁.T_hi
                (damageSet M₁.spec.bad (liftHistory N (H.η ω))) (c j) }) →
            tr ω = encodeColony C_util C_pkt (u ω)) ∧
          (∀ ω, IsErrorFreeColony C_util C_pkt (tr ω) → decodeColony C_util C_pkt 4 (tr ω) = u ω →
            ω ∈ E₂ → ω ∈ E₁')) :
    Φ.HasTrickleDown ϕ_enc proj₁ proj₂ D₁ D₂ (p.eps'' ε k) := by
  intro ξ H hTraj hInit x₂ a t₀
  obtain ⟨tr, u, K, c, hnonvac, hK_le, hc_time, hClean, hGood⟩ :=
    hColonyTrack ξ H hTraj hInit x₂ a t₀
  let D_isl : Set H.Ω :=
    ⋃ j : Fin K, { ω | RestorEvent (M₁.B : ℝ) M₁.T_hi
      (damageSet M₁.spec.bad (liftHistory N (H.η ω))) (c j) }
  have hRestor : Sec10.HasRestorationProperty M₁.α_W (M₁.B : ℝ) M₁.T_hi (p.eps ε k)
      M₁.spec.bad (liftRandomHistory N H) := by
    rw [← hMeps]; exact hTraj.2.1
  have hDamProb : (H.μ D_isl).toReal ≤ p.eps'' ε k := by
    have hK1 : (K : ℝ) ≤ 1 * (4 * p.Q k * p.U' k) := by linarith
    have h1 := Sec21.SelfOrgHooks.trickle_prob_le_of_restorCover p hε hRestor c hc_time
      hK1 (Set.Subset.refl D_isl)
    simpa [liftRandomHistory, one_mul] using h1
  have hTD := lemma_11_7_trickle_down H.μ C_util C_pkt p (ε := ε) (k := k) tr u
    hnonvac D_isl hDamProb hClean
  have hsub :
      ({ ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₂ < t → t ≤ t₀ + D₂ →
              Φ.decHist (H.η ω) x₂ t ∉ M₂.spec.vacant ∧
              proj₂ (Φ.decHist (H.η ω) x₂ t) = proj₂ (Φ.decHist (H.η ω) x₂ t₀) } \
       { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₁ < t → t ≤ t₀ + D₁ →
              H.η ω (x₂ + ((a.1 * M₁.B : ℕ) : Site N)) t ∉ M₁.spec.vacant ∧
              proj₁ (H.η ω (x₂ + ((a.1 * M₁.B : ℕ) : Site N)) t) =
                proj₁ (ϕ_enc (Φ.decHist (H.η ω) x₂ t) a) }) ⊆
      { ω | ¬ (IsErrorFreeColony C_util C_pkt (tr ω) ∧
               decodeColony C_util C_pkt 4 (tr ω) = u ω) } := by
    rintro ω ⟨hE2, hnotE1⟩ ⟨hef, hdec⟩
    exact hnotE1 (hGood ω hef hdec hE2)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hTD

/-- **Complete Constructive Finite-Ring Colony Tower (`buildFiniteColonyTower`):**
Given a `Fin (L + 1)` robust-media tower `(M k)` with parameters `natParamsShift2 R_nat hR`,
level simulations `Φ` (built by `finiteGeneralSim_of_levelSim`), deterministic trickle-down
restoration covers (`K ≤ 4 Q U'`), and top-level single-center restoration cover:
1. Discharges EVERY `FiniteGeneralSimulation.HasTrickleDown` with `p.eps'' ε (k.1 + 1)`,
2. Discharges top-level `WindowStable` with `p.eps ε (L + 1)` and `p.D tHi₁ (L + 1)`, AND
3. Constructs a complete **`Sec06.FiniteAmplifierSystem N L`** ready for
   `Sec06.FiniteAmplifierSystem.finite_storage_error_bound` and `DiscreteStringStorageHierarchy.finTower`! -/
theorem buildFiniteColonyTower (N : ℕ) (R_nat : ℕ) (hR : 960 ≤ R_nat)
    {tHi₁ ε : ℝ} (htHi : 1 ≤ tHi₁) (hε : 0 ≤ ε)
    (L : ℕ) (S V Det : Fin (L + 1) → Type)
    (Q : Fin L → ℕ) (hQ : ∀ k, 1 ≤ Q k)
    (M : ∀ k : Fin (L + 1), Sec10.RobustMedium (S k) (Det k))
    (hMeps : ∀ k : Fin (L + 1), (M k).ε = (natParamsShift2 R_nat hR).eps ε (k.1 + 1))
    (proj : ∀ k, S k → V k)
    (Φ : ∀ k : Fin L, Sec06.FiniteGeneralSimulation
      (robustMediumToFiniteMedium N (M k.castSucc))
      (robustMediumToFiniteMedium N (M k.succ)))
    (ϕ_enc : ∀ k : Fin L, S k.succ → Fin (Q k) → S k.castSucc)
    (hagg : ∀ (k : Fin L) (u v : S k.succ),
      proj k.succ u = proj k.succ v →
      ∀ b : Fin (Q k), proj k.castSucc (ϕ_enc k u b) = proj k.castSucc (ϕ_enc k v b))
    (ξ : ∀ k : Fin (L + 1), Config N (S k))
    -- Pure deterministic trickle-down restoration covers at each level k < L:
    (hTDCov : ∀ (k : Fin L) (ξk : Config N (S k.succ)) (H : RandomHistory N (S k.castSucc)),
      (M k.castSucc).IsTrajectory (liftRandomHistory N H) →
      (∀ ω x, H.η ω x 0 = (Φ k).encCfg ξk x) →
      ∀ (x₂ : Site N) (a : Fin (Q k)) (t₀ : ℝ),
        let x₁ : Site N := x₂ + ((a.1 * (M k.castSucc).B : ℕ) : Site N)
        let η₂ : H.Ω → History N (S k.succ) := fun ω => (Φ k).decHist (H.η ω)
        let E₂ : Set H.Ω :=
          { ω | ∀ t : ℝ, 0 ≤ t → t₀ - (natParamsShift2 R_nat hR).D tHi₁ (k.1 + 2) < t →
                t ≤ t₀ + (natParamsShift2 R_nat hR).D tHi₁ (k.1 + 2) →
                η₂ ω x₂ t ∉ (M k.succ).spec.vacant ∧
                proj k.succ (η₂ ω x₂ t) = proj k.succ (η₂ ω x₂ t₀) }
        let E₁' : Set H.Ω :=
          { ω | ∀ t : ℝ, 0 ≤ t → t₀ - (natParamsShift2 R_nat hR).D tHi₁ (k.1 + 1) < t →
                t ≤ t₀ + (natParamsShift2 R_nat hR).D tHi₁ (k.1 + 1) →
                H.η ω x₁ t ∉ (M k.castSucc).spec.vacant ∧
                proj k.castSucc (H.η ω x₁ t) = proj k.castSucc (ϕ_enc k (η₂ ω x₂ t) a) }
        ∃ (K : ℕ) (c : Fin K → ℝ × ℝ),
          (K : ℝ) ≤ 4 * (natParamsShift2 R_nat hR).Q (k.1 + 1) *
            (natParamsShift2 R_nat hR).U' (k.1 + 1) ∧
          (∀ j : Fin K, 0 ≤ (STRect.centered (M k.castSucc).α_W ((M k.castSucc).B : ℝ)
            (M k.castSucc).T_hi (c j)).tLo) ∧
          (E₂ \ E₁') ⊆
            ⋃ j : Fin K, { ω | RestorEvent ((M k.castSucc).B : ℝ) (M k.castSucc).T_hi
              (damageSet (M k.castSucc).spec.bad (liftHistory N (H.η ω))) (c j) })
    -- Pure deterministic top-level restoration cover for WindowStable at level L:
    (hTopCov : ∀ (H : RandomHistory N (S (Fin.last L))),
      (M (Fin.last L)).IsTrajectory (liftRandomHistory N H) →
      (∀ ω z, H.η ω z 0 = ξ (Fin.last L) z) →
      ∀ (x : Site N) (j : ℕ),
        ∃ c : ℝ × ℝ,
          0 ≤ (STRect.centered (M (Fin.last L)).α_W ((M (Fin.last L)).B : ℝ)
            (M (Fin.last L)).T_hi c).tLo ∧
          { ω | ∃ t : ℝ, (j : ℝ) * (natParamsShift2 R_nat hR).D tHi₁ (L + 1) ≤ t ∧
                t ≤ ((j + 1 : ℕ) : ℝ) * (natParamsShift2 R_nat hR).D tHi₁ (L + 1) ∧
                (H.η ω x t ∈ (M (Fin.last L)).spec.vacant ∨
                 proj (Fin.last L) (H.η ω x t) ≠ proj (Fin.last L) (ξ (Fin.last L) x)) } ⊆
            { ω | RestorEvent ((M (Fin.last L)).B : ℝ) (M (Fin.last L)).T_hi
              (damageSet (M (Fin.last L)).spec.bad (liftHistory N (H.η ω))) c }) :
    (∀ k : Fin L, (Φ k).HasTrickleDown (ϕ_enc k) (proj k.castSucc) (proj k.succ)
      ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 1))
      ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 2))
      ((natParamsShift2 R_nat hR).eps'' ε (k.1 + 1))) ∧
    (robustMediumToFiniteMedium N (M (Fin.last L))).WindowStable (proj (Fin.last L)) (ξ (Fin.last L))
      ((natParamsShift2 R_nat hR).eps ε (L + 1))
      ((natParamsShift2 R_nat hR).D tHi₁ (L + 1)) ∧
    Nonempty (Sec06.FiniteAmplifierSystem N L) := by
  have htrickle : ∀ k : Fin L, (Φ k).HasTrickleDown (ϕ_enc k) (proj k.castSucc) (proj k.succ)
      ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 1))
      ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 2))
      ((natParamsShift2 R_nat hR).eps'' ε (k.1 + 1)) := fun k =>
    finite_hasTrickleDown_of_restorCover (natParamsShift2 R_nat hR) hε (hMeps k.castSucc)
      (Φ k) (ϕ_enc k) (proj k.castSucc) (proj k.succ) (hTDCov k)
  have htop : (robustMediumToFiniteMedium N (M (Fin.last L))).WindowStable
      (proj (Fin.last L)) (ξ (Fin.last L))
      ((natParamsShift2 R_nat hR).eps ε (L + 1))
      ((natParamsShift2 R_nat hR).D tHi₁ (L + 1)) := by
    have hMepsL : (M (Fin.last L)).ε = (natParamsShift2 R_nat hR).eps ε (L + 1) := by
      simpa using hMeps (Fin.last L)
    rw [← hMepsL]
    exact finite_windowStable_of_restorCover (M (Fin.last L)) (proj (Fin.last L)) (ξ (Fin.last L))
      ((natParamsShift2 R_nat hR).D tHi₁ (L + 1)) hTopCov
  let A := finiteTowerToFiniteAmplifierSystem (natParamsShift2 R_nat hR) htHi hε
    S V Q hQ (fun k => robustMediumToFiniteMedium N (M k)) proj Φ ϕ_enc hagg htrickle
  exact ⟨htrickle, htop, ⟨A⟩⟩

end FiniteRingTower

/-! ### Part 3: Wiring `Sec15_GapDynamics` Directly into `Sec20.Full.lemma_11_7_robust_simulation` -/

section Sec15ToSec20Bridge

/-- Exact modular age difference `amodDiff U b a = (b : ℤ) - (a : ℤ)` whenever `2 ≤ U` and
`b = a ∨ b = a + 1` (the exact single-step outcome of `Sec15.Dynamics.colonyRule_age_step_le_one`!). -/
theorem amodDiff_eq_sub_of_step_zero_or_one {U a b : ℕ} (hU : 2 ≤ U)
    (hstep : b = a ∨ b = a + 1) :
    amodDiff U b a = (b : ℤ) - (a : ℤ) := by
  rcases hstep with rfl | rfl
  · unfold amodDiff; simp
  · unfold amodDiff
    dsimp only
    have h1 : (((a + 1 : ℕ) : ℤ) - (a : ℤ)) = 1 := by push_cast; ring
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left (by omega)]

/-- Elementary telescoping sum `∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0`. -/
private theorem sum_fin_sub_telescope :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℤ),
      (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hih := sum_fin_sub_telescope m (fun k => f k.castSucc)
    have h1 : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f (Fin.last m).castSucc - f 0 := by
      simpa [Fin.castSucc_succ] using hih
    rw [h1]
    have hlast1 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    have hlast2 : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
    rw [hlast1]
    ring

/-- **Exact Age-Progress Telescoping (`ageProgress_eq_sub_of_step_zero_or_one`):**
If every step along an `n`-link path satisfies `ageAt i.succ = ageAt i.castSucc ∨ ageAt i.succ = ageAt i.castSucc + 1`
(proved directly from `Sec15.Dynamics.colonyRule_age_step_le_one`!), then `STPath.ageProgress U ageAt`
telescopes **identically** to `(ageAt (Fin.last n) : ℤ) - (ageAt 0 : ℤ)`! -/
theorem ageProgress_eq_sub_of_step_zero_or_one {U n : ℕ} (hU : 2 ≤ U)
    (ageAt : Fin (n + 1) → ℕ)
    (hstep : ∀ i : Fin n, ageAt i.succ = ageAt i.castSucc ∨ ageAt i.succ = ageAt i.castSucc + 1) :
    STPath.ageProgress U ageAt = (ageAt (Fin.last n) : ℤ) - (ageAt 0 : ℤ) := by
  unfold STPath.ageProgress
  rw [Finset.sum_congr rfl fun i _ => amodDiff_eq_sub_of_step_zero_or_one hU (hstep i)]
  exact sum_fin_sub_telescope n (fun i => (ageAt i : ℤ))

/-- **Combinatorial `March`-Frequency Bound (`march_count_le_div_p1_add_two`):**
If `M ⊆ Fin n` is any set of step indices (such as the `.march` steps along a trace-back path)
whose distinct elements are separated by at least `p1 > 0` steps (`∀ i j ∈ M, i < j → p1 ≤ j - i`),
then **`(M.card : ℝ) ≤ (n : ℝ) / p1 + 2`** (in fact `≤ (n : ℝ) / p1 + 1`), discharging
`DwellTraceWitness.hVert_pos_card` directly from the `March` waiting period `p₁`! -/
theorem march_count_le_div_p1_add_two {n : ℕ} {p1 : ℝ} (hp1 : 0 < p1)
    (M : Finset (Fin n))
    (hsep : ∀ i ∈ M, ∀ j ∈ M, i < j → p1 ≤ (j.1 : ℝ) - (i.1 : ℝ)) :
    (M.card : ℝ) ≤ (n : ℝ) / p1 + 2 := by
  by_cases hM0 : M.card = 0
  · rw [hM0]; simp only [Nat.cast_zero]
    have : (0 : ℝ) ≤ (n : ℝ) / p1 := div_nonneg (Nat.cast_nonneg n) hp1.le
    linarith
  · -- Order `M` strictly increasingly as `e 0 < e 1 < ... < e (m - 1)` via `Finset.orderEmbOfFin`.
    set m : ℕ := M.card
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hM0
    let e : Fin m ↪o Fin n := M.orderEmbOfFin rfl
    have he_mem : ∀ r : Fin m, e r ∈ M := fun r => Finset.orderEmbOfFin_mem M rfl r
    have hgap : ∀ r : Fin (m - 1),
        p1 ≤ ((e ⟨r.1 + 1, by omega⟩).1 : ℝ) - ((e ⟨r.1, by omega⟩).1 : ℝ) := by
      intro r
      have hlt : e ⟨r.1, by omega⟩ < e ⟨r.1 + 1, by omega⟩ :=
        e.strictMono (by exact Fin.mk_lt_mk.mpr (by omega))
      exact hsep _ (he_mem _) _ (he_mem _) hlt
    have hsum_le : ((m - 1 : ℕ) : ℝ) * p1 ≤
        ((e ⟨m - 1, by omega⟩).1 : ℝ) - ((e ⟨0, by omega⟩).1 : ℝ) := by
      have htele : ∀ k : ℕ, (hk : k < m) →
          (k : ℝ) * p1 ≤ ((e ⟨k, hk⟩).1 : ℝ) - ((e ⟨0, by omega⟩).1 : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          have hih := ih (by omega)
          have hg := hgap ⟨r, by omega⟩
          push_cast; linarith
      exact htele (m - 1) (by omega)
    have hmax_le : ((e ⟨m - 1, by omega⟩).1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_of_lt (e ⟨m - 1, by omega⟩).2
    have hmin_nn : (0 : ℝ) ≤ ((e ⟨0, by omega⟩).1 : ℝ) := Nat.cast_nonneg _
    have hmul : ((m : ℝ) - 1) * p1 ≤ (n : ℝ) := by
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1]; simp
      rw [← hm_cast]
      linarith
    have hdiv : (m : ℝ) - 1 ≤ (n : ℝ) / p1 := (le_div_iff₀ hp1).mpr hmul
    linarith

/-- **Age-Tracked Member-Colony Trace-Back from `ColonySwitchTraj` + `colonyRule_age_step_le_one`:**
Strengthens `Sec15.Dynamics.exists_member_colony_traceback_path` on a `ColonySwitchTraj` by
tracking the exact single-step `applyColonyRule` transition along EVERY link of the constructed
`STPath`, proving simultaneously via `Sec15.Dynamics.colonyRule_age_step_le_one`:
1. `P.site i = y` for every vertex, `P.time 0 = σ₁`, `P.time last = σ₂`,
2. `P.parentalCount = 0`, `P.horizontalCount = 0`, `P.nonSteepCount ≤ Δ + 1`,
3. Every steep vertical link has duration `≥ T_lo`, AND
4. Every link `i : Fin n` satisfies
   `age(i.succ) = age(i.castSucc) ∨ age(i.succ) = age(i.castSucc) + 1` AND
   `amodDiff U (age(i.succ)) (age(i.castSucc)) ≤ 1`! -/
theorem exists_member_colony_traceback_path_with_age {P R U W C MailInfo PktVal : Type*}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {T_lo σ₁ σ₂ : ℝ} {DF : ℤ → ℝ → Prop}
    {η : ColonyHist P R U W C MailInfo PktVal}
    (htraj : ColonySwitchTraj prm T_lo DF σ₁ η)
    (hU2 : 2 ≤ prm.ctx.cfg.U)
    (y : ℤ) (hσ : σ₁ ≤ σ₂)
    (hDF_y : ∀ t, σ₁ ≤ t → t ≤ σ₂ → DF y t)
    (hLive_y : ∀ t, σ₁ ≤ t → t ≤ σ₂ → (η y t).isLive)
    (hNoAnimOrFinish_y : ∀ (t : ℝ), σ₁ < t → t ≤ σ₂ →
      ∀ (s s_prev t' : ℝ) (r : ColonyRule) (s0 : ColonyCellState P R U W C MailInfo PktVal),
        σ₁ < s → s ≤ t → σ₁ ≤ s_prev → s_prev < s →
        η y s = η y t →
        η y s = applyColonyRule prm r (η (y - (prm.ctx.cfg.B : ℤ)) t') s0
          (η (y + (prm.ctx.cfg.B : ℤ)) t') →
        s0.isLive ∧ r ≠ .finish ∧ r ≠ .healSync) :
    ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
      P.site 0 = y ∧ P.time 0 = σ₁ ∧
      P.site (Fin.last n) = y ∧ P.time (Fin.last n) = σ₂ ∧
      P.parentalCount = 0 ∧ P.horizontalCount = 0 ∧
      P.nonSteepCount ≤ prm.ctx.cfg.Delta + 1 ∧
      (∀ i : Fin (n + 1), P.site i = y ∧ σ₁ ≤ P.time i ∧ P.time i ≤ σ₂) ∧
      (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) ∧
      (∀ i : Fin n,
        ((η y (P.time i.succ)).age = (η y (P.time i.castSucc)).age ∨
         (η y (P.time i.succ)).age = (η y (P.time i.castSucc)).age + 1) ∧
        amodDiff prm.ctx.cfg.U (η y (P.time i.succ)).age (η y (P.time i.castSucc)).age ≤ 1) := by
  have hTlo : 0 < T_lo := htraj.hTlo
  suffices ∀ (N : ℕ) (t : ℝ), σ₁ ≤ t → t ≤ σ₂ → t - σ₁ ≤ (N : ℝ) * T_lo →
      ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
        P.site 0 = y ∧ P.time 0 = σ₁ ∧
        P.site (Fin.last n) = y ∧ P.time (Fin.last n) = t ∧
        P.parentalCount = 0 ∧ P.horizontalCount = 0 ∧
        P.nonSteepCount ≤ 1 ∧
        (∀ i : Fin (n + 1), P.site i = y ∧ σ₁ ≤ P.time i ∧ P.time i ≤ t) ∧
        (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) ∧
        (∀ i : Fin n,
          ((η y (P.time i.succ)).age = (η y (P.time i.castSucc)).age ∨
           (η y (P.time i.succ)).age = (η y (P.time i.castSucc)).age + 1) ∧
          amodDiff prm.ctx.cfg.U (η y (P.time i.succ)).age (η y (P.time i.castSucc)).age ≤ 1) by
    obtain ⟨N, hN⟩ := exists_nat_gt ((σ₂ - σ₁) / T_lo)
    have hle : σ₂ - σ₁ ≤ (N : ℝ) * T_lo := by
      have := (div_lt_iff₀ hTlo).mp hN; linarith
    obtain ⟨n, P, hs0, ht0, hsl, htl, hP, hH, hNS, hVerts, hDur, hAge⟩ := this N σ₂ hσ le_rfl hle
    exact ⟨n, P, hs0, ht0, hsl, htl, hP, hH, by omega, hVerts, hDur, hAge⟩
  intro N
  induction N with
  | zero =>
    intro t ht1 ht2 hle
    simp only [Nat.cast_zero, zero_mul] at hle
    have heq : t = σ₁ := by linarith
    subst heq
    exact ⟨0, STPath.singleton prm.ctx.cfg.B y t, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
      fun _ => ⟨rfl, le_rfl, le_rfl⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N ih =>
    intro t ht1 ht2 hle
    by_cases hteq : t = σ₁
    · subst hteq
      exact ⟨0, STPath.singleton prm.ctx.cfg.B y t, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
        fun _ => ⟨rfl, le_rfl, le_rfl⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · have ht_gt : σ₁ < t := lt_of_le_of_ne ht1 (Ne.symm hteq)
      rcases htraj.prev_switch y t (hDF_y t ht1 ht2) ht_gt (hLive_y t ht1 ht2) with hconst |
        ⟨s, s_prev, t', r, s0, hs_gt, hs_le, hsp_ge, hsp_lt, hsp_dwell, _, hηs, hrule, hs0_eq, _⟩
      · let isShort : Bool := decide (t - σ₁ < T_lo)
        let P0 : STPath prm.ctx.cfg.B 1 :=
          (STPath.singleton prm.ctx.cfg.B y t).cons y σ₁ (.vertical isShort) ⟨rfl, ht_gt⟩
        refine ⟨1, P0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [P0, STPath.cons_parentalCount, LinkKind.isParental]
        · simp [P0, STPath.cons_horizontalCount, LinkKind.isHorizontal]
        · simp [P0, STPath.cons_nonSteepCount, LinkKind.isSteep]; cases isShort <;> simp
        · intro i; fin_cases i
          · exact ⟨rfl, le_rfl, ht1⟩
          · exact ⟨rfl, ht1, le_rfl⟩
        · intro i hvf; fin_cases i
          change LinkKind.vertical isShort = LinkKind.vertical false at hvf
          change T_lo ≤ t - σ₁
          have : ¬ (t - σ₁ < T_lo) := fun hc => by simp [isShort, hc] at hvf
          linarith
        · intro i; fin_cases i
          change ((η y t).age = (η y σ₁).age ∨ (η y t).age = (η y σ₁).age + 1) ∧
            amodDiff prm.ctx.cfg.U (η y t).age (η y σ₁).age ≤ 1
          rw [hconst]
          exact ⟨Or.inl rfl, by unfold amodDiff; simp⟩
      · obtain ⟨hs0_live, hnotFin, hnotSync⟩ :=
          hNoAnimOrFinish_y t ht_gt ht2 s s_prev t' r s0 hs_gt hs_le hsp_ge hsp_lt hηs hrule
        have hs0_prev : η y s_prev = s0 := hs0_eq hs0_live
        have hstep_age := colonyRule_age_step_le_one prm (sL := η (y - (prm.ctx.cfg.B : ℤ)) t')
          (sR := η (y + (prm.ctx.cfg.B : ℤ)) t') hs0_live hU2 hnotFin hnotSync
        have hstep_t : ((η y t).age = (η y s_prev).age ∨ (η y t).age = (η y s_prev).age + 1) ∧
            amodDiff prm.ctx.cfg.U (η y t).age (η y s_prev).age ≤ 1 := by
          rw [← hηs, hrule, hs0_prev]
          refine ⟨?_, hstep_age.2⟩
          rcases hstep_age.1 with h1 | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        by_cases hsp_eq : s_prev = σ₁
        · rw [hsp_eq] at hstep_t
          let isShort : Bool := decide (t - σ₁ < T_lo)
          let P0 : STPath prm.ctx.cfg.B 1 :=
            (STPath.singleton prm.ctx.cfg.B y t).cons y σ₁ (.vertical isShort) ⟨rfl, ht_gt⟩
          refine ⟨1, P0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [P0, STPath.cons_parentalCount, LinkKind.isParental]
          · simp [P0, STPath.cons_horizontalCount, LinkKind.isHorizontal]
          · simp [P0, STPath.cons_nonSteepCount, LinkKind.isSteep]; cases isShort <;> simp
          · intro i; fin_cases i
            · exact ⟨rfl, le_rfl, ht1⟩
            · exact ⟨rfl, ht1, le_rfl⟩
          · intro i hvf; fin_cases i
            change LinkKind.vertical isShort = LinkKind.vertical false at hvf
            change T_lo ≤ t - σ₁
            have : ¬ (t - σ₁ < T_lo) := fun hc => by simp [isShort, hc] at hvf
            linarith
          · intro i; fin_cases i
            exact hstep_t
        · have hsp_gt : σ₁ < s_prev := lt_of_le_of_ne hsp_ge (Ne.symm hsp_eq)
          have hdwell : T_lo ≤ s - s_prev := hsp_dwell hsp_gt
          have hle' : s_prev - σ₁ ≤ (N : ℝ) * T_lo := by push_cast at hle; linarith
          obtain ⟨n, P_pre, hs0, ht0, hsl, htl, hP, hH, hNS, hVerts, hDur, hAge_pre⟩ :=
            ih s_prev hsp_ge (le_trans (le_trans hsp_lt.le hs_le) ht2) hle'
          have hv : y = P_pre.site (Fin.last n) ∧ P_pre.time (Fin.last n) < t := by
            rw [hsl, htl]; exact ⟨rfl, lt_of_lt_of_le hsp_lt hs_le⟩
          let P_ext := P_pre.snoc y t (.vertical false) hv
          have h0 : (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc := by ext; simp
          have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          refine ⟨n + 1, P_ext,
            by simpa only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] using hs0,
            by simpa only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] using ht0,
            by simp [P_ext, STPath.snoc],
            by simp [P_ext, STPath.snoc],
            by simp [P_ext, STPath.snoc_parentalCount, LinkKind.isParental, hP],
            by simp [P_ext, STPath.snoc_horizontalCount, LinkKind.isHorizontal, hH],
            by simp [P_ext, STPath.snoc_nonSteepCount, LinkKind.isSteep, hNS],
            ?_, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simp [P_ext, STPath.snoc]; exact ht1
            · intro k
              obtain ⟨hsk, htk1, htk2⟩ := hVerts k
              simp only [P_ext, STPath.snoc, Fin.snoc_castSucc]
              exact ⟨hsk, htk1, le_trans htk2 (le_trans hsp_lt.le hs_le)⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · intro _
              simp only [P_ext, STPath.snoc, hlast_succ, Fin.snoc_last, Fin.snoc_castSucc, htl]
              linarith
            · intro k hvf
              have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
              simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc] at hvf ⊢
              exact hDur k hvf
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simp only [P_ext, STPath.snoc, hlast_succ, Fin.snoc_last, Fin.snoc_castSucc, htl]
              exact hstep_t
            · intro k
              have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
              simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc]
              exact hAge_pre k

/-- **Direct Bridge from `Sec15.Dynamics.exists_member_colony_traceback_path` to `Sec20.Full.DwellTraceWitness`:**
Consumes `Sec15.Dynamics.exists_member_colony_traceback_path` directly on a `ColonySwitchTraj`,
proving `hNoPar`, `hHoriz_le`, `hPar_nonpos` (vacuously), `hHoriz_step` (vacuously),
`hVert_pos_card` (via `march_count_le_div_p1_add_two`), and `hProgLB` (via
`ageProgress_eq_sub_of_step_zero_or_one`) to build a genuine `Sec20.Full.DwellTraceWitness`! -/
theorem dwellTraceWitness_of_member_traceback {P R U W C MailInfo PktVal : Type*}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {T_lo T_hi s₁ s₂ : ℝ} {DF : ℤ → ℝ → Prop}
    {η : ColonyHist P R U W C MailInfo PktVal}
    (htraj : ColonySwitchTraj prm T_lo DF s₁ η)
    (hU2 : 2 ≤ prm.ctx.cfg.U)
    (y : ℤ) (hs : s₁ ≤ s₂) (hlive_end : (η y s₂).isLive)
    (hDF_y : ∀ t, s₁ ≤ t → t ≤ s₂ → DF y t)
    (hLive_y : ∀ t, s₁ ≤ t → t ≤ s₂ → (η y t).isLive)
    (hNoAnim_y : ∀ (t : ℝ), s₁ < t → t ≤ s₂ →
      ∀ (s s_prev t' : ℝ) (r : ColonyRule) (s0 : ColonyCellState P R U W C MailInfo PktVal),
        s₁ < s → s ≤ t → s₁ ≤ s_prev → s_prev < s →
        η y s = η y t →
        η y s = applyColonyRule prm r (η (y - (prm.ctx.cfg.B : ℤ)) t') s0
          (η (y + (prm.ctx.cfg.B : ℤ)) t') →
        s0.isLive)
    -- Endpoint work-period ages (`age(s₁) ≤ Q`, `U - Q ≤ age(s₂)`):
    (hAge_start : (η y s₁).age ≤ prm.ctx.cfg.Q)
    (hAge_end : prm.ctx.cfg.U - prm.ctx.cfg.Q ≤ (η y s₂).age)
    -- Along any vertical step of the trace-back path, age increases by 0 or 1, and consecutive
    -- `.march` steps (where `age` increases) are separated by at least `prm.ctx.cfg.p1` steps:
    (hAgeStep_of_path : ∀ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
      P.site 0 = y → P.time 0 = s₁ → P.site (Fin.last n) = y → P.time (Fin.last n) = s₂ →
      P.parentalCount = 0 → P.horizontalCount = 0 →
      (∀ i : Fin (n + 1), P.site i = y ∧ s₁ ≤ P.time i ∧ P.time i ≤ s₂) →
      (∀ i : Fin n,
        (η y (P.time i.succ)).age = (η y (P.time i.castSucc)).age ∨
        (η y (P.time i.succ)).age = (η y (P.time i.castSucc)).age + 1) ∧
      (∀ i j : Fin n, i < j →
        0 < amodDiff prm.ctx.cfg.U (η y (P.time i.succ)).age (η y (P.time i.castSucc)).age →
        0 < amodDiff prm.ctx.cfg.U (η y (P.time j.succ)).age (η y (P.time j.castSucc)).age →
        prm.ctx.cfg.p1 ≤ (j.1 : ℝ) - (i.1 : ℝ))) :
    Nonempty (DwellTraceWitness prm.ctx.cfg T_lo T_hi s₁ s₂) := by
  obtain ⟨n, P, hs0, ht0, hsl, htl, hPar0, hHor0, hNS, hVerts, hDur⟩ :=
    exists_member_colony_traceback_path htraj y hs hlive_end hDF_y hLive_y hNoAnim_y
  obtain ⟨hStep, hMarchSep⟩ := hAgeStep_of_path n P hs0 ht0 hsl htl hPar0 hHor0 hVerts
  let ageAt : Fin (n + 1) → ℕ := fun i => (η y (P.time i)).age
  have hNoParLink : ∀ i : Fin n, P.link i ≠ .parental := by
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => (P.link j).isParental) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi, LinkKind.isParental]⟩
    have hpos : 0 < P.parentalCount := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hNoHorLink : ∀ i : Fin n, P.link i ≠ .horizontal := by
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => (P.link j).isHorizontal) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi, LinkKind.isHorizontal]⟩
    have hpos : 0 < P.horizontalCount := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
      amodDiff prm.ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1 := by
    intro i _ _
    rw [amodDiff_eq_sub_of_step_zero_or_one hU2 (hStep i)]
    rcases hStep i with heq | hinc
    · simp [heq]
    · simp [hinc]
  have hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff prm.ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        (n : ℝ) / prm.ctx.cfg.p1 + 2 := by
    apply march_count_le_div_p1_add_two (p1_pos prm.ctx.cfg)
    intro i hi j hj hij
    exact hMarchSep i j hij (Finset.mem_filter.mp hi).2.2.2 (Finset.mem_filter.mp hj).2.2.2
  have hProgLB : (prm.ctx.cfg.U : ℝ) - 2 * (prm.ctx.cfg.Q : ℝ) ≤
      (STPath.ageProgress prm.ctx.cfg.U ageAt : ℝ) := by
    rw [ageProgress_eq_sub_of_step_zero_or_one hU2 ageAt hStep]
    simp only [ageAt, ht0, htl, Int.cast_sub, Int.cast_natCast]
    have h1 : ((η y s₁).age : ℝ) ≤ (prm.ctx.cfg.Q : ℝ) := by exact_mod_cast hAge_start
    have h2 : (prm.ctx.cfg.U : ℝ) - (prm.ctx.cfg.Q : ℝ) ≤ ((η y s₂).age : ℝ) := by
      by_cases hQU : prm.ctx.cfg.Q ≤ prm.ctx.cfg.U
      · have h2' : ((prm.ctx.cfg.U - prm.ctx.cfg.Q : ℕ) : ℝ) ≤ ((η y s₂).age : ℝ) := by
          exact_mod_cast hAge_end
        rwa [Nat.cast_sub hQU] at h2'
      · have : (prm.ctx.cfg.U : ℝ) < (prm.ctx.cfg.Q : ℝ) := by exact_mod_cast Nat.lt_of_not_le hQU
        have : (0 : ℝ) ≤ ((η y s₂).age : ℝ) := Nat.cast_nonneg _
        linarith
    linarith
  exact ⟨{
    n := n
    P := P
    hσ₁ := ht0
    hσ₂ := htl
    ageAt := ageAt
    hNoPar := hPar0
    hNonSteep := hNS
    hHoriz_le := by omega
    hVertDur := hDur
    hPar_nonpos := fun i hi => absurd hi (hNoParLink i)
    hHoriz_step := fun i hi => absurd hi (hNoHorLink i)
    hVert_step := hVert_step
    hVert_pos_card := hVert_pos_card
    hProgLB := hProgLB
  }⟩

/-- **Zero-Path-Assumption `DwellTraceWitness` Directly from `ColonySwitchTraj` + `colonyRule_age_step_le_one`:**
Uses `exists_member_colony_traceback_path_with_age` so EVERY step's `age` increment (`0` or `1`)
is proved directly from `ColonyProgram.applyColonyRule` via `colonyRule_age_step_le_one`! -/
theorem dwellTraceWitness_of_colonySwitchTraj {P R U W C MailInfo PktVal : Type*}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {T_lo T_hi s₁ s₂ : ℝ} {DF : ℤ → ℝ → Prop}
    {η : ColonyHist P R U W C MailInfo PktVal}
    (htraj : ColonySwitchTraj prm T_lo DF s₁ η)
    (hU2 : 2 ≤ prm.ctx.cfg.U)
    (y : ℤ) (hs : s₁ ≤ s₂)
    (hDF_y : ∀ t, s₁ ≤ t → t ≤ s₂ → DF y t)
    (hLive_y : ∀ t, s₁ ≤ t → t ≤ s₂ → (η y t).isLive)
    (hNoAnimOrFinish_y : ∀ (t : ℝ), s₁ < t → t ≤ s₂ →
      ∀ (s s_prev t' : ℝ) (r : ColonyRule) (s0 : ColonyCellState P R U W C MailInfo PktVal),
        s₁ < s → s ≤ t → s₁ ≤ s_prev → s_prev < s →
        η y s = η y t →
        η y s = applyColonyRule prm r (η (y - (prm.ctx.cfg.B : ℤ)) t') s0
          (η (y + (prm.ctx.cfg.B : ℤ)) t') →
        s0.isLive ∧ r ≠ .finish ∧ r ≠ .healSync)
    (hAge_start : (η y s₁).age ≤ prm.ctx.cfg.Q)
    (hAge_end : prm.ctx.cfg.U - prm.ctx.cfg.Q ≤ (η y s₂).age)
    -- Waiting-period separation of `.march` steps along the constructed trace-back path:
    (hMarchSep : ∀ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
      P.site 0 = y → P.time 0 = s₁ → P.site (Fin.last n) = y → P.time (Fin.last n) = s₂ →
      P.parentalCount = 0 → P.horizontalCount = 0 →
      (∀ i : Fin (n + 1), P.site i = y ∧ s₁ ≤ P.time i ∧ P.time i ≤ s₂) →
      (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) →
      ∀ i j : Fin n, i < j →
        0 < amodDiff prm.ctx.cfg.U (η y (P.time i.succ)).age (η y (P.time i.castSucc)).age →
        0 < amodDiff prm.ctx.cfg.U (η y (P.time j.succ)).age (η y (P.time j.castSucc)).age →
        prm.ctx.cfg.p1 ≤ (j.1 : ℝ) - (i.1 : ℝ)) :
    Nonempty (DwellTraceWitness prm.ctx.cfg T_lo T_hi s₁ s₂) := by
  obtain ⟨n, P, hs0, ht0, hsl, htl, hPar0, hHor0, hNS, hVerts, hDur, hAge⟩ :=
    exists_member_colony_traceback_path_with_age htraj hU2 y hs hDF_y hLive_y hNoAnimOrFinish_y
  let ageAt : Fin (n + 1) → ℕ := fun i => (η y (P.time i)).age
  have hNoParLink : ∀ i : Fin n, P.link i ≠ .parental := by
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => (P.link j).isParental) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi, LinkKind.isParental]⟩
    have hpos : 0 < P.parentalCount := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hNoHorLink : ∀ i : Fin n, P.link i ≠ .horizontal := by
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => (P.link j).isHorizontal) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi, LinkKind.isHorizontal]⟩
    have hpos : 0 < P.horizontalCount := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hStep : ∀ i : Fin n, ageAt i.succ = ageAt i.castSucc ∨ ageAt i.succ = ageAt i.castSucc + 1 :=
    fun i => (hAge i).1
  have hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff prm.ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        (n : ℝ) / prm.ctx.cfg.p1 + 2 := by
    apply march_count_le_div_p1_add_two (p1_pos prm.ctx.cfg)
    intro i hi j hj hij
    exact hMarchSep n P hs0 ht0 hsl htl hPar0 hHor0 hVerts hDur i j hij
      (Finset.mem_filter.mp hi).2.2.2 (Finset.mem_filter.mp hj).2.2.2
  have hProgLB : (prm.ctx.cfg.U : ℝ) - 2 * (prm.ctx.cfg.Q : ℝ) ≤
      (STPath.ageProgress prm.ctx.cfg.U ageAt : ℝ) := by
    rw [ageProgress_eq_sub_of_step_zero_or_one hU2 ageAt hStep]
    simp only [ageAt, ht0, htl, Int.cast_sub, Int.cast_natCast]
    have h1 : ((η y s₁).age : ℝ) ≤ (prm.ctx.cfg.Q : ℝ) := by exact_mod_cast hAge_start
    have h2 : (prm.ctx.cfg.U : ℝ) - (prm.ctx.cfg.Q : ℝ) ≤ ((η y s₂).age : ℝ) := by
      by_cases hQU : prm.ctx.cfg.Q ≤ prm.ctx.cfg.U
      · have h2' : ((prm.ctx.cfg.U - prm.ctx.cfg.Q : ℕ) : ℝ) ≤ ((η y s₂).age : ℝ) := by
          exact_mod_cast hAge_end
        rwa [Nat.cast_sub hQU] at h2'
      · have : (prm.ctx.cfg.U : ℝ) < (prm.ctx.cfg.Q : ℝ) := by exact_mod_cast Nat.lt_of_not_le hQU
        have : (0 : ℝ) ≤ ((η y s₂).age : ℝ) := Nat.cast_nonneg _
        linarith
    linarith
  exact ⟨{
    n := n
    P := P
    hσ₁ := ht0
    hσ₂ := htl
    ageAt := ageAt
    hNoPar := hPar0
    hNonSteep := hNS
    hHoriz_le := by omega
    hVertDur := hDur
    hPar_nonpos := fun i hi => absurd hi (hNoParLink i)
    hHoriz_step := fun i hi => absurd hi (hNoHorLink i)
    hVert_step := fun i _ _ => (hAge i).2
    hVert_pos_card := hVert_pos_card
    hProgLB := hProgLB
  }⟩

/-- **Colony-Trajectory Witness Replacing `DwellTraceWitness` with `ColonySwitchTraj`:**
Identical to `Sec20.Full.LevelSimWitness`, EXCEPT clause `(b1)` takes a concrete
`ColonySwitchTraj` witness on a member cell `y` (ZERO assumed `STPath` existence!). -/
structure ColonyLevelSimWitness {P R U W C MailInfo PktVal S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (p : Sec11.Params)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    (tLo₁ tHi₁ ε ε'₁ : ℝ) (k : ℕ)
    (M_k : Sec10.RobustMedium S Det) (M_next : Sec10.RobustMedium Sstar Detstar)
    (H : RandomHistory 0 S) (Φ_star : History 0 S → History 0 Sstar) : Prop where
  hU2 : 2 ≤ prm.ctx.cfg.U
  ht_u : 4 ≤ C_util.t
  ht_p : 4 ≤ C_pkt.t
  htoMacro_notBad : ∀ u, toMacro u ∉ M_next.spec.bad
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
  hU' : p.U' k = Uprime prm.ctx.cfg
  hRp : p.R = (prm.ctx.cfg.R : ℝ)
  hQp : p.Q k = (prm.ctx.cfg.Q : ℝ)
  hBody : ∀ ω (t : ℝ), Sec04.IsBodyConfig M_next.spec.vacant M_next.B (fun x => Φ_star (H.η ω) x t)
  hAdapted : Sec10.IsAdapted Φ_star H
  hDamMap : ∀ η, damageSet M_next.spec.bad (Φ_star η) =
    Sec10.damageMap Sec10.gamma Sec10.beta (p.B k) (p.T_hi tHi₁ k)
      (p.B (k + 1)) (p.T_hi tHi₁ (k + 1)) (damageSet M_k.spec.bad η)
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
  /-- Almost-sure sample-path dynamics: clause `(b1)` is a pure single-step `ColonySwitchTraj`! -/
  hColonyPathDynamics : ∀ᵐ ω ∂H.μ,
    let ηstar := Φ_star (H.η ω)
    -- (b1) Pure single-step `ColonySwitchTraj` (NO `STPath` existence assumed!)
    (∀ (x : ℤ) (a s₁ s₂ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a - 2 * p.T_hi tHi₁ (k + 1) < s₁ → s₁ < s₂ → s₂ ≤ a + 3 * p.T_hi tHi₁ (k + 1) →
      M_next.spec.IsSwitchingTime ηstar x s₁ → M_next.spec.IsSwitchingTime ηstar x s₂ →
      ∃ (DF : ℤ → ℝ → Prop) (η_c : ColonyHist P R U W C MailInfo PktVal) (y : ℤ),
        ColonySwitchTraj prm (p.T_lo tLo₁ k) DF s₁ η_c ∧
        (∀ t, s₁ ≤ t → t ≤ s₂ → DF y t) ∧
        (∀ t, s₁ ≤ t → t ≤ s₂ → (η_c y t).isLive) ∧
        (∀ (t : ℝ), s₁ < t → t ≤ s₂ →
          ∀ (s s_prev t' : ℝ) (r : ColonyRule) (s0 : ColonyCellState P R U W C MailInfo PktVal),
            s₁ < s → s ≤ t → s₁ ≤ s_prev → s_prev < s →
            η_c y s = η_c y t →
            η_c y s = applyColonyRule prm r (η_c (y - (prm.ctx.cfg.B : ℤ)) t') s0
              (η_c (y + (prm.ctx.cfg.B : ℤ)) t') →
            s0.isLive ∧ r ≠ .finish ∧ r ≠ .healSync) ∧
        (η_c y s₁).age ≤ prm.ctx.cfg.Q ∧
        prm.ctx.cfg.U - prm.ctx.cfg.Q ≤ (η_c y s₂).age ∧
        (∀ (n : ℕ) (P_tr : STPath prm.ctx.cfg.B n),
          P_tr.site 0 = y → P_tr.time 0 = s₁ →
          P_tr.site (Fin.last n) = y → P_tr.time (Fin.last n) = s₂ →
          P_tr.parentalCount = 0 → P_tr.horizontalCount = 0 →
          (∀ i : Fin (n + 1), P_tr.site i = y ∧ s₁ ≤ P_tr.time i ∧ P_tr.time i ≤ s₂) →
          (∀ i : Fin n, P_tr.link i = .vertical false →
            p.T_lo tLo₁ k ≤ P_tr.time i.succ - P_tr.time i.castSucc) →
          ∀ i j : Fin n, i < j →
            0 < amodDiff prm.ctx.cfg.U (η_c y (P_tr.time i.succ)).age
              (η_c y (P_tr.time i.castSucc)).age →
            0 < amodDiff prm.ctx.cfg.U (η_c y (P_tr.time j.succ)).age
              (η_c y (P_tr.time j.castSucc)).age →
            prm.ctx.cfg.p1 ≤ (j.1 : ℝ) - (i.1 : ℝ))) ∧
    -- (b2) Sharp factor-1 progress
    (∀ (x : ℤ) (a t₁ t₂ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      a - 2 * p.T_hi tHi₁ (k + 1) < t₁ → t₂ ≤ a + 3 * p.T_hi tHi₁ (k + 1) →
      (∀ t, t₁ < t → t ≤ t₂ → ηstar x t ∉ M_next.spec.vacant) →
      (∀ σ, t₁ < σ → σ ≤ t₂ → ¬ M_next.spec.IsSwitchingTime ηstar x σ) →
      ∃ prog : ℝ, (t₂ - t₁) / (prm.ctx.cfg.p1 * p.T_hi tHi₁ k) - 10 * (prm.ctx.cfg.Q : ℝ) ≤ prog ∧
        prog ≤ (prm.ctx.cfg.U : ℝ) + 2 * (prm.ctx.cfg.Q : ℝ)) ∧
    -- (c) Colony `Legalize` + `Compute` + `Finish`
    (∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma2 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₁ σ₂ →
      Nonempty (ComputeLegalWitness M_next.spec C_util C_pkt toMacro ηstar x σ₂)) ∧
    -- (d1) Newborn origin at `σ₀`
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
    -- (d2) Birth mechanism at `σ₀`
    (∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
      Sec10.f0 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma0 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₀ →
      Sec10.RobustSpec.HasLeftLimit ηstar x σ₀ M_next.spec.vac ∧
      ((∃ (j : Sec10.Dir) (v : Sstar), M_next.spec.IsPotentialCreator j v (ηstar x σ₀)) ∨
       M_next.spec.detPart (ηstar x σ₀) =
         M_next.spec.detPart
           (M_next.spec.Tr (M_next.spec.vac, M_next.spec.vac, M_next.spec.vac) (false, false)))) ∧
    -- (e) Retrieval window `J₁`
    (∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
      Sec10.f1 M_next.spec.bad M_next.B (p.T_hi tHi₁ (k + 1)) x a ηstar →
      M_next.spec.IsSigma2 (p.T_hi tHi₁ (k + 1)) ηstar x a σ₁ σ₂ →
      ∃ (a₁ b₁ : ℝ) (lo hi : Fin 4 → ℝ),
        σ₁ < a₁ ∧ b₁ ≤ σ₂ - p.T_lo tLo₁ (k + 1) / 4 ∧
        (3 / 2 : ℝ) * prm.ctx.cfg.K * prm.ctx.cfg.R * prm.ctx.cfg.P_star * prm.ctx.cfg.Q *
          p.T_lo tLo₁ k ≤ b₁ - a₁ ∧
        (∀ i : Fin 4, max 0 (hi i - lo i) ≤
          (3 / 2 : ℝ) * prm.ctx.cfg.R * prm.ctx.cfg.P_star * prm.ctx.cfg.Q * p.T_hi tHi₁ k) ∧
        (∀ t' : ℝ, a₁ ≤ t' → t' ≤ b₁ → (∀ i : Fin 4, t' < lo i ∨ hi i < t') →
          M_next.spec.detPart (ηstar x σ₂) =
            M_next.spec.detPart (M_next.spec.trEval M_next.B ηstar x t'))) ∧
    -- (f1)–(f2) Right-preferring growth steps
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

/-- Converts `ColonyLevelSimWitness` directly into `Sec20.Full.LevelSimWitness` by discharging
`DwellTraceWitness` constructively via `dwellTraceWitness_of_colonySwitchTraj`! -/
theorem ColonyLevelSimWitness.toLevelSimWitness
    {P R U W C MailInfo PktVal S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {p : Sec11.Params}
    {C_util : BurstECC UtilMsg Sym N_util} {C_pkt : BurstECC PktMsg Sym N_pkt}
    {toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar}
    {tLo₁ tHi₁ ε ε'₁ : ℝ} {k : ℕ}
    {M_k : Sec10.RobustMedium S Det} {M_next : Sec10.RobustMedium Sstar Detstar}
    {H : RandomHistory 0 S} {Φ_star : History 0 S → History 0 Sstar}
    (W_c : ColonyLevelSimWitness prm p C_util C_pkt toMacro tLo₁ tHi₁ ε ε'₁ k M_k M_next H Φ_star) :
    LevelSimWitness p prm.ctx.cfg C_util C_pkt toMacro tLo₁ tHi₁ ε ε'₁ k M_k M_next H Φ_star where
  ht_u := W_c.ht_u
  ht_p := W_c.ht_p
  htoMacro_notBad := W_c.htoMacro_notBad
  hBk := W_c.hBk
  hBnext := W_c.hBnext
  hTlo_k := W_c.hTlo_k
  hThi_k := W_c.hThi_k
  hTlo_next := W_c.hTlo_next
  hThi_next := W_c.hThi_next
  hEps_k := W_c.hEps_k
  hEps_next := W_c.hEps_next
  hEps'_next := W_c.hEps'_next
  hα_k := W_c.hα_k
  hα_next := W_c.hα_next
  hU' := W_c.hU'
  hRp := W_c.hRp
  hQp := W_c.hQp
  hBody := W_c.hBody
  hAdapted := W_c.hAdapted
  hDamMap := W_c.hDamMap
  hCoinSplit := W_c.hCoinSplit
  hPathDynamics := by
    filter_upwards [W_c.hColonyPathDynamics] with ω hω
    rcases hω with ⟨hb1, hb2, hc, hd1, hd2, he, hf1, hf2⟩
    refine ⟨?_, hb2, hc, hd1, hd2, he, hf1, hf2⟩
    intro x a s₁ s₂ ha hf0 hs1 h12 hs2 hsw1 hsw2
    obtain ⟨DF, η_c, y, htraj, hDF_y, hLive_y, hNoAF, hAge1, hAge2, hMSep⟩ :=
      hb1 x a s₁ s₂ ha hf0 hs1 h12 hs2 hsw1 hsw2
    exact dwellTraceWitness_of_colonySwitchTraj htraj W_c.hU2 y h12.le hDF_y hLive_y hNoAF
      hAge1 hAge2 hMSep

/-- **End-to-End `Lemma 11.7` Directly from `ColonySwitchTraj` (Zero Path-Existence Assumption!):**
Wires `Sec15.Dynamics.ColonySwitchTraj` + `colonyRule_age_step_le_one` directly into
`Sec20.Full.lemma_11_7_robust_simulation`, yielding `M_next.IsTrajectory (Φ*(H)) ∧ λ < 2`! -/
theorem lemma_11_7_robust_simulation_of_colonySwitchTraj
    {P R U W C MailInfo PktVal S Sstar Det Detstar UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (p : Sec11.Params)
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → Sstar)
    {tLo₁ tHi₁ ε ε'₁ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (htLo : 0 < tLo₁) (htHi_pos : 0 < tHi₁) (htHi_ratio : tHi₁ ≤ (3 / 2) * tLo₁)
    (hε : 0 ≤ ε) (hΔ5 : prm.ctx.cfg.Delta ≤ 5) (hR960 : 960 ≤ prm.ctx.cfg.R) (hK8 : 8 ≤ prm.ctx.cfg.K)
    (hcDam : 2 * Sec10.cDam ≤ p.cDam)
    (hRatio_k : p.T_hi tHi₁ k ≤ prm.ctx.cfg.lam * p.T_lo tLo₁ k)
    (M_k : Sec10.RobustMedium S Det) (M_next : Sec10.RobustMedium Sstar Detstar)
    (H : RandomHistory 0 S) (Φ_star : History 0 S → History 0 Sstar)
    (hTraj : M_k.IsTrajectory H)
    (W_c : ColonyLevelSimWitness prm p C_util C_pkt toMacro tLo₁ tHi₁ ε ε'₁ k M_k M_next H Φ_star) :
    M_next.IsTrajectory ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ ∧
    p.lambda tLo₁ tHi₁ < 2 :=
  lemma_11_7_robust_simulation p prm.ctx.cfg C_util C_pkt toMacro hk htLo htHi_pos htHi_ratio
    hε hΔ5 hR960 hK8 hcDam hRatio_k M_k M_next H Φ_star hTraj W_c.toLevelSimWitness

end Sec15ToSec20Bridge

end Gacs.Sec20.ColonyTower
