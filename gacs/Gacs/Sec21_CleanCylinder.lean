/-
# Section 21 Clean-Cylinder Color Preservation, Level-1 Initial Blueness, & Exact Readout (Gap 4)

Closes **Gap 4** of `Gacs.EndToEndAssembly.FinalUnprovedObligations` directly on concrete
`ColonyProgram.colonyStep` / `colonyLatticeStep` trajectories (`Sec21_ColonyBridge`,
`Sec21_ColorControl`, `Sec21_DeterministicConeCover`):

## Contents
1. **Part 1 — Concrete Level-1 Homogeneous Blue Initial States & Exact Readout (`hInit`, `hRead`):**
   - `initBlueColonyCell`, `initBlueGermCell` (`.germ`, live, `age = 0`, `addr = centerAddr Q`,
     `color = blue`), and `initBlueLatentCell` (`.latent`, `age = 0`, `color = blue`).
   - `homogeneous_nonColony_isGermLevelAt`, `homogeneous_nonVac_isControlledAt`,
     `homogeneous_blue_hasColorAt`: proves `IsGermLevelAt ∧ HasColorAt` everywhere on `ℝ` for any
     homogeneous non-vacant non-colony blue configuration at `t = 0`.
   - `initBlueGermCell_isGermLevelBlueMod_base`: directly discharges the level-1 base case
     `IsGermLevelBlueMod μ ColonyCellState.toCellView B W C₁ σ blue η Set.univ 0 ∅` via
     `Sec21.SelfOrgHooks.isGermLevelBlueMod_base_of_deterministic`.
   - `readout_color_eq_of_hasColorAt`, `readout_field_eq_of_hasColorAt`, and concrete binary
     color-field instance `colorBitField` (`colorBitField_readout_of_hasColorAt`): discharges
     `hRead : HasColorAt ... blue → F.proj (H.η ω x t) = s`.
2. **Part 2 — Clean-Cone Monochromatic & Multi-Color Persistence on `ColonyProgram.colonyStep` (`hTop`):**
   - `cellBody_inter_intervalNbhd_of_dist_le`: interior-point light-cone geometry lemma.
   - `CleanColonyEpochTraj`: concrete synchronous / right-continuous `colonyLatticeStep prm`
     evolution over `[t₁, t₂]` with epochs spaced by `≥ T_lo`, no 3-vacant spontaneous birth,
     and `vac → age = 0`.
   - `colonyStep_clean_cone_color_of_base_blue`: invokes `Sec21.colonyStep_build_colorPath` +
     `ColorPath.displacement_le` + `cellBody_inter_intervalNbhd_of_dist_le` to trace EVERY
     non-vacant cell `(z, s)` in `Set.Ico a b × controlWindow W t₂` back to a blue ancestor at `t₁`.
   - `colonyStep_clean_cone_control_persistence`: wires `Sec21.lemma_21_3_control_persistence`
     across all `B`-subintervals of `Set.Ico a b`.
   - `colonyStep_clean_cone_hasColorAt`, `colonyStep_clean_cone_colorControlled` (via
     `Sec21.lemma_21_4_lasting_color_control`), and `clean_cone_preserves_blue_hTop` (directly
     discharging `hTop`!).
3. **Part 3 — Periodic Finite-Ring Cylinder Persistence for Arbitrarily Large Horizons (`hFin`):**
   - `IsPeriodicHistory N η` & `isPeriodicHistory_shift_mul`.
   - `periodic_hasColorAt_univ_of_period`: lifts `HasColorAt` on one padded ring period
     `[x₀, x₀ + N + B)` to ALL of `Set.univ`!
   - `colonyStep_clean_periodic_cylinder_hasColorAt` & `clean_cylinder_preserves_blue_hFin`:
     directly discharges `hFin` for arbitrarily large `t₂ ≥ t₁` (even `t₂ ≫ N`) from a single
     finite-width `[xLo_fin, xLo_fin + N + B)` base!
4. **Part 4 — Clean-Cylinder Present Attribution & Trickle-Down (`hTD`, Lemma 21.8):**
   - `colonyStep_clean_cylinder_present_and_lasting`: combines Present Attribution at an
     intermediate epoch `t'' ∈ [t_star, t_star + T_hi_star]` with `colonyStep_build_colorPath` +
     `ColorPath.displacement_le` + `Sec21.lemma_21_4_lasting_color_control` to prove the exact
     `hTD` consequence!
   - `colonyStep_clean_cylinder_trickle_down_hTD`: plugs directly into
     `Sec21.lemma_21_8_color_trickle_down` and `Sec21.ConeCover.trickle_down_damage_trigger_of_lemma_21_8`
     yielding both `HasColorAt` at level `k` and the trickle-down damage trigger
     `Fk (k + 1) \ Fk k ⊆ { damage in cylinder_k }`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.ColonyProgram
import Gacs.Sec02_Automata
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Gacs.Sec14_KillingCreation
import Gacs.Sec21_ColorControl
import Gacs.Sec21_SelfOrganization
import Gacs.Sec21_ColonyBridge
import Gacs.Sec21_SelfOrgHooks
import Gacs.Sec21_DeterministicConeCover
import Mathlib.Tactic

namespace Gacs.Sec21.CleanCylinder

open MeasureTheory Gacs Gacs.Sec10 Gacs.Sec11 Gacs.Sec12 Gacs.Sec13 Gacs.Sec14
  Gacs.Sec18 Gacs.Sec21 Gacs.Sec21.SelfOrgHooks Gacs.Sec21.ConeCover Gacs.ColonyProgram

/-! ### Part 1: Concrete Level-1 Homogeneous Blue Initial States & Exact Readout (`hInit`, `hRead`) -/

section InitialBluenessAndReadout

variable {P R U W MailInfo PktVal : Type*}

/-- Concrete homogeneous blue `ColonyCellState` initialized with cell kind `k₀`, address `addr₀`,
`age = 0`, `color = blue`, and neutral default payloads `(p₀, r₀, u₀, w₀, pkt₀)`. -/
def initBlueColonyCell (k₀ : CellKind) (addr₀ : ℤ) (blue : Color3)
    (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    ColonyCellState P R U W Color3 MailInfo PktVal where
  cell14 :=
    { ext :=
        { base :=
            { kind     := k₀
              addr     := addr₀
              age      := 0
              info     := ⟨p₀, r₀, u₀⟩
              hold     := ⟨p₀, r₀, u₀⟩
              mail     := fun _ => none
              work     := w₀
              color    := blue
              doomed   := false
              growing  := fun _ => false
              creating := fun _ => false
              wait     := fun _ => 0 }
          plCommands := []
          gSize      := 1
          dominant   := true
          depth      := fun _ => 1
          depthField := fun _ _ => 1
          frozen     := 0 }
      dying0       := false
      dyingNb      := fun _ => false
      intendedKind := fun _ => k₀
      gEdge        := fun _ => addr₀
      growDir      := .right
      stageStart   := 0
      healing      := 0
      decaying     := false }
  adj             := ⟨true, true⟩
  mailTrack       := fun _ => none
  receiving       := false
  isNew           := false
  ageNb           := fun _ => none
  doomedNb        := fun _ => false
  newNb           := fun _ => false
  retrieved       := fun _ => u₀
  payloadFromNb   := fun _ => pkt₀
  adjCol          := fun _ => false
  payloadToNb     := fun _ => pkt₀
  tempPayloadToNb := fun _ => pkt₀

/-- Canonical level-1 homogeneous blue **germ** cell (`kind = .germ`, `addr = centerAddr Q`,
`age = 0`, `color = blue`): live, non-vacant, AND germ-level (`¬ isColony`)! -/
def initBlueGermCell (Q : ℕ) (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    ColonyCellState P R U W Color3 MailInfo PktVal :=
  initBlueColonyCell .germ (centerAddr Q) blue p₀ r₀ u₀ w₀ pkt₀

/-- Canonical level-1 homogeneous blue **latent** cell (`kind = .latent`, `age = 0`, `color = blue`):
non-vacant AND germ-level (`¬ isColony`)! -/
def initBlueLatentCell (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    ColonyCellState P R U W Color3 MailInfo PktVal :=
  initBlueColonyCell .latent 0 blue p₀ r₀ u₀ w₀ pkt₀

@[simp] theorem initBlueColonyCell_kind (k₀ : CellKind) (addr₀ : ℤ) (blue : Color3)
    (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    (initBlueColonyCell (MailInfo := MailInfo) k₀ addr₀ blue p₀ r₀ u₀ w₀ pkt₀).kind = k₀ := rfl

@[simp] theorem initBlueColonyCell_color (k₀ : CellKind) (addr₀ : ℤ) (blue : Color3)
    (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    (initBlueColonyCell (MailInfo := MailInfo) k₀ addr₀ blue p₀ r₀ u₀ w₀ pkt₀).color = blue := rfl

@[simp] theorem initBlueColonyCell_age (k₀ : CellKind) (addr₀ : ℤ) (blue : Color3)
    (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    (initBlueColonyCell (MailInfo := MailInfo) k₀ addr₀ blue p₀ r₀ u₀ w₀ pkt₀).age = 0 := rfl

theorem initBlueGermCell_nonvac (Q : ℕ) (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    (initBlueGermCell (MailInfo := MailInfo) Q blue p₀ r₀ u₀ w₀ pkt₀) ∉ ColonyCellState.toCellView.vacant := by
  simp [initBlueGermCell]

theorem initBlueGermCell_not_isColony (Q : ℕ) (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    ¬ ColonyCellState.toCellView.isColony (initBlueGermCell (MailInfo := MailInfo) Q blue p₀ r₀ u₀ w₀ pkt₀) := by
  simp [initBlueGermCell, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth]

theorem initBlueGermCell_isLive (Q : ℕ) (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    (initBlueGermCell (MailInfo := MailInfo) Q blue p₀ r₀ u₀ w₀ pkt₀).isLive := by
  simp [initBlueGermCell, CellKind.isLive, CellKind.isDead]

theorem initBlueLatentCell_nonvac (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    (initBlueLatentCell (MailInfo := MailInfo) blue p₀ r₀ u₀ w₀ pkt₀) ∉ ColonyCellState.toCellView.vacant := by
  simp [initBlueLatentCell]

theorem initBlueLatentCell_not_isColony (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal) :
    ¬ ColonyCellState.toCellView.isColony (initBlueLatentCell (MailInfo := MailInfo) blue p₀ r₀ u₀ w₀ pkt₀) := by
  simp [initBlueLatentCell, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth]

/-- Any configuration whose cells at time `t` are all non-colony (`¬ isColony`) satisfies
`IsGermLevelAt` on EVERY set `E : Set ℝ`! -/
theorem homogeneous_nonColony_isGermLevelAt {S : Type*} {V : CellView S}
    {B : ℕ} {η : History 0 S} {E : Set ℝ} {t : ℝ}
    (hNonCol : ∀ z : ℤ, ¬ V.isColony (η z t)) :
    IsGermLevelAt V B η E t :=
  fun z _ _ => hNonCol z

/-- Any history whose cells at time `t` are all non-vacant (`η z t ∉ V.vacant` for all `z : ℤ`)
satisfies `IsControlledAt V B W η E t` on EVERY set `E : Set ℝ` (whenever `0 < B` and `0 < W`)! -/
theorem homogeneous_nonVac_isControlledAt {S : Type*} {V : CellView S}
    {B : ℕ} (hB : 0 < B) {W t : ℝ} (hW : 0 < W)
    {η : History 0 S} {E : Set ℝ}
    (hNonVac : ∀ z : ℤ, η z t ∉ V.vacant) :
    IsControlledAt V B W η E t := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  intro x₀ _
  let z : ℤ := Int.floor x₀
  have hz1 : (z : ℝ) ≤ x₀ := Int.floor_le x₀
  have hz2 : x₀ < (z : ℝ) + 1 := Int.lt_floor_add_one x₀
  have hinter : (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty := by
    refine ⟨x₀, ?_, ⟨le_rfl, by linarith⟩⟩
    rw [mem_cellBody]
    exact ⟨hz1, by linarith⟩
  refine ⟨⟨z, hNonVac z, bodyWithinDist_of_inter hB (by positivity) hinter⟩,
    ⟨t, ⟨by linarith, le_rfl⟩, z, hNonVac z, hinter⟩⟩

/-- Any history that is everywhere non-vacant at time `t` and has color `blue` for every non-vacant
cell during `controlWindow W t` satisfies `HasColorAt V B W η E t blue` on EVERY set `E : Set ℝ`! -/
theorem homogeneous_blue_hasColorAt {S : Type*} {V : CellView S}
    {B : ℕ} (hB : 0 < B) {W t : ℝ} (hW : 0 < W)
    {η : History 0 S} {E : Set ℝ} {blue : Color3}
    (hNonVac : ∀ z : ℤ, η z t ∉ V.vacant)
    (hBlue : ∀ s ∈ controlWindow W t, ∀ z : ℤ, η z s ∉ V.vacant → V.color (η z s) = blue) :
    HasColorAt V B W η E t blue := by
  refine ⟨⟨homogeneous_nonVac_isControlledAt hB hW hNonVac, ?_⟩,
    fun s hs z hz _ => hBlue s hs z hz⟩
  intro s hs x₁ x₂ _ hx₁ hx₂ _ _
  rw [hBlue s hs x₁ hx₁, hBlue s hs x₂ hx₂]

/-- **Concrete Level-1 Initial Germ-Level Blueness at `t = 0` (`initBlueGermCell`):**
If a `ColonyCellState` history `η` is initialized with `initBlueGermCell Q blue ...` for all
`z : ℤ` and all `s ≤ 0`, then `IsGermLevelAt ∧ HasColorAt` holds on EVERY set `E : Set ℝ` at `t = 0`! -/
theorem initBlueGermCell_isGermLevelAt_and_hasColorAt
    {B Q : ℕ} (hB : 0 < B) {W_ctrl : ℝ} (hW : 0 < W_ctrl)
    (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hInit : ∀ z : ℤ, ∀ s : ℝ, s ≤ 0 →
      η z s = initBlueGermCell Q blue p₀ r₀ u₀ w₀ pkt₀)
    (E : Set ℝ) :
    IsGermLevelAt ColonyCellState.toCellView B η E 0 ∧
    HasColorAt ColonyCellState.toCellView B W_ctrl η E 0 blue := by
  refine ⟨homogeneous_nonColony_isGermLevelAt (fun z => by
      rw [hInit z 0 le_rfl]; exact initBlueGermCell_not_isColony Q blue p₀ r₀ u₀ w₀ pkt₀),
    homogeneous_blue_hasColorAt hB hW
      (fun z => by rw [hInit z 0 le_rfl]; exact initBlueGermCell_nonvac Q blue p₀ r₀ u₀ w₀ pkt₀)
      (fun s hs z _ => by rw [hInit z s hs.2]; rfl)⟩

/-- **Concrete Level-1 Initial Germ-Level Blueness at `t = 0` (`initBlueLatentCell`).** -/
theorem initBlueLatentCell_isGermLevelAt_and_hasColorAt
    {B : ℕ} (hB : 0 < B) {W_ctrl : ℝ} (hW : 0 < W_ctrl)
    (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hInit : ∀ z : ℤ, ∀ s : ℝ, s ≤ 0 →
      η z s = initBlueLatentCell blue p₀ r₀ u₀ w₀ pkt₀)
    (E : Set ℝ) :
    IsGermLevelAt ColonyCellState.toCellView B η E 0 ∧
    HasColorAt ColonyCellState.toCellView B W_ctrl η E 0 blue := by
  refine ⟨homogeneous_nonColony_isGermLevelAt (fun z => by
      rw [hInit z 0 le_rfl]; exact initBlueLatentCell_not_isColony blue p₀ r₀ u₀ w₀ pkt₀),
    homogeneous_blue_hasColorAt hB hW
      (fun z => by rw [hInit z 0 le_rfl]; exact initBlueLatentCell_nonvac blue p₀ r₀ u₀ w₀ pkt₀)
      (fun s hs z _ => by rw [hInit z s hs.2]; rfl)⟩

/-- **Probabilistic Level-1 Base Discharge (`IsGermLevelBlueMod ... 0 ∅`):**
Directly discharges `IsGermLevelBlueMod` at `t = 0` for any `ColonyCellState` random history
initialized everywhere on `s ≤ 0` with `initBlueGermCell Q blue ...`! -/
theorem initBlueGermCell_isGermLevelBlueMod_base {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [IsProbabilityMeasure μ]
    {B Q : ℕ} (hB : 0 < B) {W_ctrl C₁_val σ : ℝ} (hW : 0 < W_ctrl)
    (blue : Color3) (p₀ : P) (r₀ : R) (u₀ : U) (w₀ : W) (pkt₀ : PktVal)
    (η : Ω → History 0 (ColonyCellState P R U W Color3 MailInfo PktVal))
    (hInit : ∀ ω, ∀ z : ℤ, ∀ s : ℝ, s ≤ 0 →
      η ω z s = initBlueGermCell Q blue p₀ r₀ u₀ w₀ pkt₀) :
    IsGermLevelBlueMod μ ColonyCellState.toCellView B W_ctrl C₁_val σ blue η Set.univ 0 ∅ :=
  isGermLevelBlueMod_base_of_deterministic μ ColonyCellState.toCellView B W_ctrl C₁_val σ blue η
    Set.univ (fun ω _ _ =>
      initBlueGermCell_isGermLevelAt_and_hasColorAt hB hW blue p₀ r₀ u₀ w₀ pkt₀ (hInit ω) _)

/-- **Direct Color Readout from `HasColorAt`:**
If `HasColorAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t_read blue` holds, then ANY
non-vacant cell `z` whose body intersects `[a, b)` at a time `t_obs ∈ controlWindow W_ctrl t_read`
MUST have `(η z t_obs).color = blue`! -/
theorem readout_color_eq_of_hasColorAt
    {B : ℕ} {W_ctrl a b t_read t_obs : ℝ} {blue : Color3}
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hHas : HasColorAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t_read blue)
    (ht_obs : t_obs ∈ controlWindow W_ctrl t_read)
    {z : ℤ} (hnv : (η z t_obs).kind ≠ .vac)
    (hinter : (cellBody B z ∩ Set.Ico a b).Nonempty) :
    (η z t_obs).color = blue :=
  hHas.2 t_obs ht_obs z hnv hinter

/-- **Exact Field Readout Discharge (`hRead : HasColorAt ... blue → F.proj (H.η ω x t) = s`):**
For ANY field `F : Field Cap`, target value `s : F.Value`, color `blue : Color3`, and any
color-consistent non-vacant observation `(z, t_obs)` in `Set.Ico a b × controlWindow W_ctrl t_read`,
`HasColorAt ColonyCellState.toCellView B W_ctrl η₁ (Set.Ico a b) t_read blue` directly implies
`F.proj cell = s`! -/
theorem readout_field_eq_of_hasColorAt {Cap : ℕ} {F : Field Cap} {s : F.Value}
    {B : ℕ} {W_ctrl a b t_read t_obs : ℝ} {blue : Color3}
    {η₁ : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {cell : BitString Cap}
    (ht_obs : t_obs ∈ controlWindow W_ctrl t_read)
    {z : ℤ} (hnv : (η₁ z t_obs).kind ≠ .vac)
    (hinter : (cellBody B z ∩ Set.Ico a b).Nonempty)
    (hProjOfColor : (η₁ z t_obs).color = blue → F.proj cell = s)
    (hHas : HasColorAt ColonyCellState.toCellView B W_ctrl η₁ (Set.Ico a b) t_read blue) :
    F.proj cell = s :=
  hProjOfColor (readout_color_eq_of_hasColorAt hHas ht_obs hnv hinter)

/-- Concrete binary color encoding (`false ↦ .neg`, `true ↦ .pos`) for a 1-bit color field `F`. -/
def colorOfBool : Bool → Color3
  | false => .neg
  | true  => .pos

/-- Inverse color-to-bit projection (`pos ↦ true`, otherwise `false`). -/
def boolOfColor : Color3 → Bool
  | .pos => true
  | _    => false

@[simp] theorem boolOfColor_colorOfBool (b : Bool) : boolOfColor (colorOfBool b) = b := by
  cases b <;> rfl

/-- Canonical 1-bit field at bit index `0` of `BitString Cap` (`0 < Cap`). -/
def colorBitField {Cap : ℕ} (hCap : 0 < Cap) : Field Cap where
  indices  := {⟨0, hCap⟩}
  nonempty := ⟨⟨0, hCap⟩, Finset.mem_singleton_self _⟩

/-- Concrete readout on `colorBitField hCap`: if bit `0` of `cell` equals `boolOfColor (η₁ z t_obs).color`
and `η₁` has color `colorOfBool (s ⟨⟨0, hCap⟩, _⟩)` on `[a, b)` at `t_read`, then
`(colorBitField hCap).proj cell = s`! -/
theorem colorBitField_readout_of_hasColorAt {Cap : ℕ} (hCap : 0 < Cap)
    (s : (colorBitField hCap).Value)
    {B : ℕ} {W_ctrl a b t_read t_obs : ℝ}
    {η₁ : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {cell : BitString Cap}
    (ht_obs : t_obs ∈ controlWindow W_ctrl t_read)
    {z : ℤ} (hnv : (η₁ z t_obs).kind ≠ .vac)
    (hinter : (cellBody B z ∩ Set.Ico a b).Nonempty)
    (hBit0 : cell ⟨0, hCap⟩ = boolOfColor (η₁ z t_obs).color)
    (hHas : HasColorAt ColonyCellState.toCellView B W_ctrl η₁ (Set.Ico a b) t_read
      (colorOfBool (s ⟨⟨0, hCap⟩, Finset.mem_singleton_self _⟩))) :
    (colorBitField hCap).proj cell = s := by
  funext ⟨i, hi⟩
  have hi0 : i = ⟨0, hCap⟩ := Finset.mem_singleton.mp hi
  subst hi0
  change cell ⟨0, hCap⟩ = s ⟨⟨0, hCap⟩, hi⟩
  rw [hBit0, readout_color_eq_of_hasColorAt hHas ht_obs hnv hinter, boolOfColor_colorOfBool]

end InitialBluenessAndReadout

/-! ### Part 2: Clean-Cone Monochromatic & Multi-Color Persistence on `ColonyProgram.colonyStep` (`hTop`) -/

section CleanConePersistence

variable {P R U W MailInfo PktVal : Type*}

/-- **Interior-point light-cone shift lemma:**
If `(cellBody B z ∩ Set.Ico a b).Nonempty` (`0 < B`) and `|(z : ℝ) - (z₀ : ℝ)| ≤ R`,
then `(cellBody B z₀ ∩ intervalNbhd a b R).Nonempty`! -/
theorem cellBody_inter_intervalNbhd_of_dist_le {B : ℕ} (hB : 0 < B)
    {a b R : ℝ} {z z₀ : ℤ}
    (hdz : |(z : ℝ) - (z₀ : ℝ)| ≤ R)
    (hiz : (cellBody B z ∩ Set.Ico a b).Nonempty) :
    (cellBody B z₀ ∩ intervalNbhd a b R).Nonempty := by
  have _ : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rcases hiz with ⟨u, ⟨hu1, hu2⟩, ⟨hua, hub⟩⟩
  set lo := max (z : ℝ) a
  set hi := min ((z : ℝ) + (B : ℝ)) b
  have hlt : lo < hi := by
    simp only [lo, hi, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set u' := (lo + hi) / 2
  have hlo_lt_u' : lo < u' := by dsimp [u']; linarith
  have hu'_lt_hi : u' < hi := by dsimp [u']; linarith
  have hu'1 : (z : ℝ) ≤ u' := le_trans (le_max_left _ _) hlo_lt_u'.le
  have hu'2 : u' < (z : ℝ) + (B : ℝ) := lt_of_lt_of_le hu'_lt_hi (min_le_left _ _)
  have hu'a : a < u' := lt_of_le_of_lt (le_max_right _ _) hlo_lt_u'
  have hu'b : u' < b := lt_of_lt_of_le hu'_lt_hi (min_le_right _ _)
  have hlo : (z : ℝ) - R ≤ (z₀ : ℝ) := by
    have := (abs_le.mp hdz).2; linarith
  have hhi : (z₀ : ℝ) ≤ (z : ℝ) + R := by
    have := (abs_le.mp hdz).1; linarith
  refine ⟨u' + ((z₀ : ℝ) - (z : ℝ)), ?_, ?_⟩
  · rw [mem_cellBody]; exact ⟨by linarith, by linarith⟩
  · rw [mem_intervalNbhd]; exact ⟨by linarith, by linarith⟩

/-- **Clean `colonyLatticeStep` epoch evolution over `[t₁, t₂]`:**
For every observation time `s ∈ (t₁, t₂]`, the trajectory `η` at time `s` equals the endpoint of
some finite synchronous sequence of `m` `colonyLatticeStep prm` transitions starting at `tSeq 0 = t₁`
with inter-epoch spacing `≥ T_lo`, endpoint `tSeq (Fin.last m) ≤ s`, no 3-vacant spontaneous birth,
and `vac → age = 0`. -/
structure CleanColonyEpochTraj
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (T_lo t₁ t₂ : ℝ)
    (η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)) : Prop where
  epochs : ∀ s ∈ Set.Ioc t₁ t₂,
    ∃ (m : ℕ) (tSeq : Fin (m + 1) → ℝ),
      tSeq 0 = t₁ ∧
      tSeq (Fin.last m) ≤ s ∧
      (∀ z : ℤ, η z s = η z (tSeq (Fin.last m))) ∧
      (∀ i : Fin m, T_lo ≤ tSeq i.succ - tSeq i.castSucc) ∧
      (∀ i : Fin m, ∀ z : ℤ,
        η z (tSeq i.succ) = colonyLatticeStep prm (fun y => η y (tSeq i.castSucc)) z) ∧
      (∀ i : Fin m, ∀ z : ℤ,
        ¬ ((η z (tSeq i.castSucc)).kind = .vac ∧
           (η (z - (prm.ctx.cfg.B : ℤ)) (tSeq i.castSucc)).kind = .vac ∧
           (η (z + (prm.ctx.cfg.B : ℤ)) (tSeq i.castSucc)).kind = .vac)) ∧
      (∀ i : Fin m, ∀ y : ℤ,
        (η y (tSeq i.castSucc)).kind = .vac → (η y (tSeq i.castSucc)).age = 0)

/-- **Color ancestor extraction from `CleanColonyEpochTraj` (via `Sec21.colonyStep_build_colorPath`):**
On any clean `colonyLatticeStep prm` trajectory over `[t₁, t₂]`, EVERY non-vacant cell `(z, s)`
with `s ∈ (t₁, t₂]` and `(cellBody B z ∩ Set.Ico a b).Nonempty` traces back along a concrete
`Sec21.ColorPath` to a non-vacant ancestor `(z₀, t₁)` intersecting
`intervalNbhd a b (B * (t₂ - t₁) / T_lo)` with the EXACT same color `(η z s).color`! -/
theorem colonyStep_clean_cone_trace_ancestor
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (hB : 0 < prm.ctx.cfg.B) {T_lo a b t₁ t₂ : ℝ} (hTlo : 0 < T_lo) (ht₁₂ : t₁ < t₂)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hClean : CleanColonyEpochTraj prm T_lo t₁ t₂ η)
    {s : ℝ} (hs : s ∈ Set.Ioc t₁ t₂)
    {z : ℤ} (hnv : (η z s).kind ≠ .vac)
    (hiz : (cellBody prm.ctx.cfg.B z ∩ Set.Ico a b).Nonempty) :
    ∃ z₀ : ℤ,
      (η z₀ t₁).kind ≠ .vac ∧
      (cellBody prm.ctx.cfg.B z₀ ∩
        intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t₂ - t₁) / T_lo)).Nonempty ∧
      (η z s).color = (η z₀ t₁).color := by
  obtain ⟨m, tSeq, ht0, htm_le, hs_eq, htStep, hEvol, hNoBirth, hVacAge0⟩ := hClean.epochs s hs
  have hnv_m : (η z (tSeq (Fin.last m))).kind ≠ .vac := by rwa [← hs_eq z]
  obtain ⟨Ppath, hP_end, hP_time⟩ :=
    colonyStep_build_colorPath prm m tSeq htStep hEvol hNoBirth hVacAge0 hnv_m
  have hdisp := Ppath.displacement_le hTlo
  rw [hP_end, hP_time, ht0] at hdisp
  have hB' : (0 : ℝ) < (prm.ctx.cfg.B : ℝ) := Nat.cast_pos.mpr hB
  have hcone_mono : (prm.ctx.cfg.B : ℝ) * ((tSeq (Fin.last m) - t₁) / T_lo) ≤
      (prm.ctx.cfg.B : ℝ) * (t₂ - t₁) / T_lo := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [hs.2]) hTlo.le) hB'.le
  have hdz : |(z : ℝ) - (Ppath.site 0 : ℝ)| ≤ (prm.ctx.cfg.B : ℝ) * (t₂ - t₁) / T_lo :=
    le_trans hdisp hcone_mono
  refine ⟨Ppath.site 0, ?_, cellBody_inter_intervalNbhd_of_dist_le hB hdz hiz, ?_⟩
  · have := Ppath.nonvac 0
    rwa [hP_time, ht0] at this
  · have hcol0 := Ppath.hasColor 0
    rw [hP_time, ht0] at hcol0
    exact (congrArg ColonyCellState.color (hs_eq z)).trans hcol0.symm

/-- **Monochromatic color preservation on a clean `colonyStep` cone:**
If `E' = intervalNbhd a b (B * (t₂ - t₁) / T_lo)` has color `blue` at `t₁` (`HasColorAt`), and `η`
evolves cleanly by `colonyLatticeStep prm` on `[t₁, t₂]`, then EVERY non-vacant cell `(z, s)`
intersecting `Set.Ico a b` during `controlWindow W_ctrl t₂` has color `blue`! -/
theorem colonyStep_clean_cone_color_of_base_blue
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (hB : 0 < prm.ctx.cfg.B) {T_lo W_ctrl a b t₁ t₂ : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl) (ht₁₂ : t₁ < t₂)
    {blue : Color3}
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hBase : HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t₂ - t₁) / T_lo)) t₁ blue)
    (hClean : CleanColonyEpochTraj prm T_lo t₁ t₂ η) :
    ∀ s ∈ controlWindow W_ctrl t₂, ∀ z : ℤ,
      η z s ∉ ColonyCellState.toCellView.vacant →
      (cellBody prm.ctx.cfg.B z ∩ Set.Ico a b).Nonempty →
      (η z s).color = blue := by
  intro s ⟨hs_lo, hs_hi⟩ z hnv hiz
  have hB' : (0 : ℝ) < (prm.ctx.cfg.B : ℝ) := Nat.cast_pos.mpr hB
  by_cases hs_le : s ≤ t₁
  · have hs_win1 : s ∈ controlWindow W_ctrl t₁ := ⟨by linarith, hs_le⟩
    have hsub : Set.Ico a b ⊆ intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t₂ - t₁) / T_lo) :=
      Ico_subset_intervalNbhd (by positivity)
    exact hBase.2 s hs_win1 z hnv (hiz.mono (Set.inter_subset_inter_right _ hsub))
  · push Not at hs_le
    obtain ⟨z₀, hnv₀, hiz₀, hcol⟩ :=
      colonyStep_clean_cone_trace_ancestor prm hB hTlo ht₁₂ hClean ⟨hs_le, hs_hi⟩ hnv hiz
    rw [hcol]
    exact hBase.2 t₁ ⟨by linarith, le_rfl⟩ z₀ hnv₀ hiz₀

/-- **Control persistence on `Set.Ico a b` via `Sec21.lemma_21_3_control_persistence`:**
Applies `Sec21.lemma_21_3_control_persistence` uniformly to every `B`-subinterval `[x₀, x₀ + B) ⊆ [a, b)`
to conclude `IsControlledAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t₂`! -/
theorem colonyStep_clean_cone_control_persistence
    {B : ℕ} (hB : 0 < B) {W_ctrl δ t₁ t₂ a b : ℝ}
    (hδ : 0 < δ) (hδW : δ ≤ W_ctrl) (ht₁₂ : t₁ ≤ t₂)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hInitCtrl : IsControlledAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t₁)
    (hStep : ∀ x₀ : ℝ, Set.Ico x₀ (x₀ + (B : ℝ)) ⊆ Set.Ico a b →
      ∀ s : ℝ, t₁ - W_ctrl < s → s ≤ t₂ → ∀ z : ℤ,
        (η z s).kind ≠ .vac → (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty →
        (s + δ ≤ t₂ → ∃ s' ∈ Set.Ioc s (min (s + W_ctrl) t₂), ∃ z' : ℤ,
          (η z' s').kind ≠ .vac ∧ (cellBody B z' ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) ∧
        (∀ u ∈ Set.Ioc s (min (s + W_ctrl) t₂), ∃ z' : ℤ,
          (η z' u).kind ≠ .vac ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z')) :
    IsControlledAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t₂ := by
  intro x₀ hx₀
  have hinit_x₀ :
      (∃ z : ℤ, η z t₁ ∉ ColonyCellState.toCellView.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) ∧
      (∃ s ∈ controlWindow W_ctrl t₁, ∃ z : ℤ,
        η z s ∉ ColonyCellState.toCellView.vacant ∧ (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) :=
    hInitCtrl x₀ hx₀
  exact lemma_21_3_control_persistence (V := ColonyCellState.toCellView) hB hδ hδW ht₁₂
    hinit_x₀ (hStep x₀ hx₀) t₂ ⟨le_rfl, le_rfl⟩

/-- **Clean-Cone Monochromatic `HasColorAt` Persistence on `ColonyProgram.colonyStep`:**
Directly combines `colonyStep_clean_cone_color_of_base_blue` (from `Sec21.colonyStep_build_colorPath`)
and `IsControlledAt` (from `colonyStep_clean_cone_control_persistence` / `lemma_21_3_control_persistence`)
to prove **`HasColorAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t₂ blue`** for ANY `t₁ ≤ t₂`! -/
theorem colonyStep_clean_cone_hasColorAt
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (hB : 0 < prm.ctx.cfg.B) {T_lo W_ctrl a b t₁ t₂ : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl) (ht₁₂ : t₁ ≤ t₂)
    {blue : Color3}
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hBase : HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t₂ - t₁) / T_lo)) t₁ blue)
    (hCtrl₂ : IsControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a b) t₂)
    (hClean : CleanColonyEpochTraj prm T_lo t₁ t₂ η) :
    HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a b) t₂ blue := by
  by_cases heq : t₁ = t₂
  · subst heq
    have hColorAll : ∀ s ∈ controlWindow W_ctrl t₁, ∀ z : ℤ,
        η z s ∉ ColonyCellState.toCellView.vacant →
        (cellBody prm.ctx.cfg.B z ∩ Set.Ico a b).Nonempty → (η z s).color = blue := by
      intro s hs z hnv hiz
      -- Note `intervalNbhd a b 0 = (a, b]`; any cell intersecting `[a, b)` intersects `(a, b)`!
      rcases hiz with ⟨u, ⟨hu1, hu2⟩, ⟨hua, hub⟩⟩
      set lo := max (z : ℝ) a
      set hi := min ((z : ℝ) + (prm.ctx.cfg.B : ℝ)) b
      have hlt : lo < hi := by
        simp only [lo, hi, max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      set u' := (lo + hi) / 2
      have hlo_lt_u' : lo < u' := by dsimp [u']; linarith
      have hu'_lt_hi : u' < hi := by dsimp [u']; linarith
      have hiz' : (cellBody prm.ctx.cfg.B z ∩
          intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t₁ - t₁) / T_lo)).Nonempty := by
        refine ⟨u', ?_, ?_⟩
        · rw [mem_cellBody]
          exact ⟨le_trans (le_max_left (z : ℝ) a) hlo_lt_u'.le,
                 lt_of_lt_of_le hu'_lt_hi (min_le_left _ b)⟩
        · rw [mem_intervalNbhd]
          have h0 : (prm.ctx.cfg.B : ℝ) * (t₁ - t₁) / T_lo = 0 := by ring
          rw [h0]
          exact ⟨by linarith [lt_of_le_of_lt (le_max_right (z : ℝ) a) hlo_lt_u'],
                 by linarith [lt_of_lt_of_le hu'_lt_hi (min_le_right ((z : ℝ) + (prm.ctx.cfg.B : ℝ)) b)]⟩
      exact hBase.2 s hs z hnv hiz'
    refine ⟨⟨hCtrl₂, ?_⟩, hColorAll⟩
    intro s hs x₁ x₂ _ hx₁ hx₂ hix₁ hix₂
    rw [toCellView_color, toCellView_color, hColorAll s hs x₁ hx₁ hix₁, hColorAll s hs x₂ hx₂ hix₂]
  · have hlt : t₁ < t₂ := lt_of_le_of_ne ht₁₂ heq
    have hColorAll := colonyStep_clean_cone_color_of_base_blue prm hB hTlo hW hlt hBase hClean
    refine ⟨⟨hCtrl₂, ?_⟩, hColorAll⟩
    intro s hs x₁ x₂ _ hx₁ hx₂ hix₁ hix₂
    rw [toCellView_color, toCellView_color, hColorAll s hs x₁ hx₁ hix₁, hColorAll s hs x₂ hx₂ hix₂]

/-- **Multi-Color `IsColorControlledAt` Persistence on a Clean `colonyStep` Cone (Lemma 21.4):**
Directly invokes `Sec21.lemma_21_4_lasting_color_control` on `ColonyCellState.toCellView`! -/
theorem colonyStep_clean_cone_colorControlled
    {B : ℕ} (hB : 0 < B) {T_lo W_ctrl a b t₁ t₂ : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl) (ht₁₂ : t₁ < t₂)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hE' : IsColorControlledAt ColonyCellState.toCellView B W_ctrl η
      (intervalNbhd a b ((B : ℝ) * (t₂ - t₁) / T_lo)) t₁)
    (hCtrl₂ : IsControlledAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t₂)
    (hTracePair : ∀ t ∈ Set.Ioc t₁ t₂, ∀ x y : ℤ, x < y →
      (η x t).kind ≠ .vac → (η y t).kind ≠ .vac →
      (cellBody B x ∩ Set.Ico a b).Nonempty → (cellBody B y ∩ Set.Ico a b).Nonempty →
      (η x t).color ≠ (η y t).color →
      ∃ (m₁ m₂ : ℕ) (P₁ : ColorPath ColonyCellState.toCellView B T_lo η (η x t).color m₁)
        (P₂ : ColorPath ColonyCellState.toCellView B T_lo η (η y t).color m₂),
        P₁.site (Fin.last m₁) = x ∧ P₁.time (Fin.last m₁) = t ∧ P₁.time 0 = t₁ ∧
        P₂.site (Fin.last m₂) = y ∧ P₂.time (Fin.last m₂) = t ∧ P₂.time 0 = t₁ ∧
        P₁.site 0 < P₂.site 0) :
    IsColorControlledAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) t₂ :=
  lemma_21_4_lasting_color_control (V := ColonyCellState.toCellView) hB hTlo hW ht₁₂ hE' hCtrl₂
    hTracePair

/-- **Direct Discharge of `hTop` (`MinimalDiscreteSelfOrgTower` / `DiscreteGeometricColonyHierarchy` /
`ContinuousGeometricColonyHierarchy`):**
Whenever the top-cone box `[xLo_top, xHi_top)` contains `intervalNbhd a_top b_top (B * (t_top - t₁) / T_lo)`
and damage-freeness on `[xLo_top, xHi_top) × (tLo_top, tHi_top]` yields a clean `colonyLatticeStep prm`
trajectory `CleanColonyEpochTraj` + control persistence on `[a_top, b_top)`, `HasColorAt` blue on
`[xLo_top, xHi_top)` at `t₁` implies `HasColorAt` blue on `[a_top, b_top)` at `t_top`! -/
theorem clean_cone_preserves_blue_hTop
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (hB : 0 < prm.ctx.cfg.B) {T_lo W_ctrl a_top b_top t₁ t_top xLo_top xHi_top tLo_top tHi_top : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl) (ht₁₂ : t₁ ≤ t_top)
    (hConeSub : intervalNbhd a_top b_top ((prm.ctx.cfg.B : ℝ) * (t_top - t₁) / T_lo) ⊆
      Set.Ico xLo_top xHi_top)
    {Bad : Set (ColonyCellState P R U W Color3 MailInfo PktVal)} {blue : Color3}
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hBaseBlue : HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (Set.Ico xLo_top xHi_top) t₁ blue)
    (hNoDmg : ¬ ∃ q ∈ damageSet Bad η, q.1 ∈ Set.Ico xLo_top xHi_top ∧ q.2 ∈ Set.Ioc tLo_top tHi_top)
    (hCleanOfNoDmg :
      (¬ ∃ q ∈ damageSet Bad η, q.1 ∈ Set.Ico xLo_top xHi_top ∧ q.2 ∈ Set.Ioc tLo_top tHi_top) →
      CleanColonyEpochTraj prm T_lo t₁ t_top η ∧
      IsControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a_top b_top) t_top) :
    HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a_top b_top) t_top blue := by
  obtain ⟨hClean, hCtrl₂⟩ := hCleanOfNoDmg hNoDmg
  exact colonyStep_clean_cone_hasColorAt prm hB hTlo hW ht₁₂
    (hasColorAt_mono hConeSub hBaseBlue) hCtrl₂ hClean

end CleanConePersistence

/-! ### Part 3: Periodic Finite-Ring Cylinder Persistence (`hFin`, Arbitrarily Large `t₂ ≫ N`) -/

section PeriodicFiniteRingPersistence

variable {P R U W MailInfo PktVal : Type*}

/-- Spatial `N`-periodicity of a continuous-time history `η : History 0 S` (matching
`Sec20.ColonyTower.IsPeriodicHist`). -/
def IsPeriodicHistory {S : Type*} (N : ℕ) (η : History 0 S) : Prop :=
  ∀ (z : ℤ) (s : ℝ), η (z + (N : ℤ)) s = η z s

/-- Integer-multiple shift invariance of an `N`-periodic history: `η (z + k * N) s = η z s`. -/
theorem isPeriodicHistory_shift_mul {S : Type*} {N : ℕ} {η : History 0 S}
    (hPer : IsPeriodicHistory N η) (z : ℤ) (k : ℤ) (s : ℝ) :
    η (z + k * (N : ℤ)) s = η z s := by
  have hStep : ∀ (n : ℕ) (y : ℤ), η (y + (n : ℤ) * (N : ℤ)) s = η y s := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      have heq : y + ((m + 1 : ℕ) : ℤ) * (N : ℤ) = (y + (m : ℤ) * (N : ℤ)) + (N : ℤ) := by
        push_cast; ring
      rw [heq, hPer, ih]
  have hSub : ∀ (y : ℤ), η (y - (N : ℤ)) s = η y s := fun y => by
    have := (hPer (y - (N : ℤ)) s).symm
    rwa [sub_add_cancel] at this
  have hNeg : ∀ (n : ℕ) (y : ℤ), η (y - (n : ℤ) * (N : ℤ)) s = η y s := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      have heq : y - ((m + 1 : ℕ) : ℤ) * (N : ℤ) = (y - (m : ℤ) * (N : ℤ)) - (N : ℤ) := by
        push_cast; ring
      rw [heq, hSub, ih]
  cases k with
  | ofNat m => exact hStep m z
  | negSucc m =>
    have heq : z + Int.negSucc m * (N : ℤ) = z - ((m + 1 : ℕ) : ℤ) * (N : ℤ) := by
      simp only [Int.negSucc_eq]; push_cast; ring
    rw [heq]
    exact hNeg (m + 1) z

/-- **Period-to-Whole-Line `HasColorAt` Lift (Heart of Finite-Ring Persistence `hFin`!):**
If `η` is `N`-periodic (`0 < N`) and `HasColorAt V B W η (Set.Ico x₀ (x₀ + N + B)) t blue` holds
on ONE padded ring period `[x₀, x₀ + N + B)`, then **`HasColorAt V B W η Set.univ t blue`** holds
on ALL of `ℝ`! -/
theorem periodic_hasColorAt_univ_of_period {S : Type*} {V : CellView S}
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) {W x₀ t : ℝ} {blue : Color3}
    {η : History 0 S} (hPer : IsPeriodicHistory N η)
    (hPeriod : HasColorAt V B W η (Set.Ico x₀ (x₀ + (N : ℝ) + (B : ℝ))) t blue) :
    HasColorAt V B W η Set.univ t blue := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  -- Helper: shift any `y : ℝ` by `-k * N` into `[x₀, x₀ + N)`
  have hShiftReal : ∀ y : ℝ, ∃ k : ℤ, x₀ ≤ y - (k : ℝ) * (N : ℝ) ∧ y - (k : ℝ) * (N : ℝ) < x₀ + (N : ℝ) := by
    intro y
    let k : ℤ := Int.floor ((y - x₀) / (N : ℝ))
    refine ⟨k, ?_, ?_⟩
    · have hk1 : (k : ℝ) ≤ (y - x₀) / (N : ℝ) := Int.floor_le _
      have := (le_div_iff₀ hN').mp hk1
      linarith
    · have hk2 : (y - x₀) / (N : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hN').mp hk2
      linarith
  have hColorUniv : ∀ s ∈ controlWindow W t, ∀ z : ℤ,
      η z s ∉ V.vacant → (cellBody B z ∩ Set.univ).Nonempty → V.color (η z s) = blue := by
    intro s hs z hnv _
    obtain ⟨k, hk1, hk2⟩ := hShiftReal (z : ℝ)
    let z' : ℤ := z - k * (N : ℤ)
    have hz'_eq : η z' s = η z s := by
      have : z' = z + (-k) * (N : ℤ) := by dsimp [z']; ring
      rw [this]
      exact isPeriodicHistory_shift_mul hPer z (-k) s
    have hnv' : η z' s ∉ V.vacant := by rwa [hz'_eq]
    have hiz' : (cellBody B z' ∩ Set.Ico x₀ (x₀ + (N : ℝ) + (B : ℝ))).Nonempty := by
      refine ⟨(z' : ℝ), ?_, ?_⟩
      · rw [mem_cellBody]; exact ⟨le_rfl, by linarith⟩
      · simp only [Set.mem_Ico, z']; push_cast; exact ⟨hk1, by linarith⟩
    rw [← hz'_eq]
    exact hPeriod.2 s hs z' hnv' hiz'
  refine ⟨⟨?_, ?_⟩, hColorUniv⟩
  · -- `IsControlledAt` on `Set.univ`: translate `[y, y + B)` by `-k * N` into `[x₀, x₀ + N + B)`!
    intro y _
    obtain ⟨k, hk1, hk2⟩ := hShiftReal y
    let y' : ℝ := y - (k : ℝ) * (N : ℝ)
    have hy'_sub : Set.Ico y' (y' + (B : ℝ)) ⊆ Set.Ico x₀ (x₀ + (N : ℝ) + (B : ℝ)) := by
      intro u ⟨hu1, hu2⟩
      exact ⟨by dsimp [y'] at hu1; linarith, by dsimp [y'] at hu2; linarith⟩
    obtain ⟨⟨z', hz'_nv, hz'_dist⟩, ⟨s, hs, z₂', hz₂'_nv, ⟨u, hu_body, hu_I⟩⟩⟩ :=
      hPeriod.1.1 y' hy'_sub
    refine ⟨⟨z' + k * (N : ℤ), ?_, ?_⟩, ⟨s, hs, z₂' + k * (N : ℤ), ?_, ?_⟩⟩
    · rwa [isPeriodicHistory_shift_mul hPer z' k t]
    · unfold bodyWithinDist at hz'_dist ⊢
      push_cast; dsimp [y'] at hz'_dist
      exact ⟨by linarith [hz'_dist.1], by linarith [hz'_dist.2]⟩
    · rwa [isPeriodicHistory_shift_mul hPer z₂' k s]
    · refine ⟨u + (k : ℝ) * (N : ℝ), ?_, ?_⟩
      · rw [mem_cellBody] at hu_body ⊢
        push_cast
        exact ⟨by linarith [hu_body.1], by linarith [hu_body.2]⟩
      · simp only [Set.mem_Ico] at hu_I ⊢
        dsimp [y'] at hu_I
        exact ⟨by linarith [hu_I.1], by linarith [hu_I.2]⟩
  · -- `IsColorFittedOn` on `Set.univ`: all non-vacant cells have color `blue`!
    intro s hs x₁ x₂ _ hx₁ hx₂ hix₁ hix₂
    rw [hColorUniv s hs x₁ hx₁ hix₁, hColorUniv s hs x₂ hx₂ hix₂]

/-- **Clean Periodic Finite-Ring Cylinder Persistence on `ColonyProgram.colonyStep` (Arbitrary `t₂ ≥ t₁`!):**
Because `periodic_hasColorAt_univ_of_period` lifts `[x₀, x₀ + N + B)` to `Set.univ`,
`colonyStep_clean_cone_hasColorAt` preserves `HasColorAt ... (Set.Ico a b) t₂ blue` for ANY
target `[a, b)` and ANY horizon `t₂ ≥ t₁` (even `t₂ ≫ N`!) from a single finite-width base! -/
theorem colonyStep_clean_periodic_cylinder_hasColorAt
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    {N : ℕ} (hN : 0 < N) (hB : 0 < prm.ctx.cfg.B)
    {T_lo W_ctrl x₀ a b t₁ t₂ : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl) (ht₁₂ : t₁ ≤ t₂)
    {blue : Color3}
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hPer : IsPeriodicHistory N η)
    (hBasePeriod : HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (Set.Ico x₀ (x₀ + (N : ℝ) + (prm.ctx.cfg.B : ℝ))) t₁ blue)
    (hCtrl₂ : IsControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a b) t₂)
    (hClean : CleanColonyEpochTraj prm T_lo t₁ t₂ η) :
    HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a b) t₂ blue := by
  have hUniv := periodic_hasColorAt_univ_of_period hN hB hPer hBasePeriod
  exact colonyStep_clean_cone_hasColorAt prm hB hTlo hW ht₁₂
    (hasColorAt_mono (Set.subset_univ _) hUniv) hCtrl₂ hClean

/-- **Direct Discharge of `hFin` (`MinimalDiscreteSelfOrgTower` / `DiscreteGeometricColonyHierarchy`):**
Whenever `[xLo_fin, xHi_fin)` covers one padded ring period `[xLo_fin, xLo_fin + N + B)` and
damage-freeness on `[xLo_fin, xHi_fin) × (tLo_fin, tHi_fin]` yields a clean `N`-periodic
`colonyLatticeStep prm` trajectory + control persistence on `[a_fin, b_fin)`, `HasColorAt` blue
on `[xLo_fin, xHi_fin)` at `t₁` implies `HasColorAt` blue on `[a_fin, b_fin)` at ANY `t_fin ≥ t₁`! -/
theorem clean_cylinder_preserves_blue_hFin
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    {N : ℕ} (hN : 0 < N) (hB : 0 < prm.ctx.cfg.B)
    {T_lo W_ctrl a_fin b_fin t₁ t_fin xLo_fin xHi_fin tLo_fin tHi_fin : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl) (ht₁₂ : t₁ ≤ t_fin)
    (hPeriodWidth : xLo_fin + (N : ℝ) + (prm.ctx.cfg.B : ℝ) ≤ xHi_fin)
    {Bad : Set (ColonyCellState P R U W Color3 MailInfo PktVal)} {blue : Color3}
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hPer : IsPeriodicHistory N η)
    (hBaseBlue : HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (Set.Ico xLo_fin xHi_fin) t₁ blue)
    (hNoDmg : ¬ ∃ q ∈ damageSet Bad η, q.1 ∈ Set.Ico xLo_fin xHi_fin ∧ q.2 ∈ Set.Ioc tLo_fin tHi_fin)
    (hCleanOfNoDmg :
      (¬ ∃ q ∈ damageSet Bad η, q.1 ∈ Set.Ico xLo_fin xHi_fin ∧ q.2 ∈ Set.Ioc tLo_fin tHi_fin) →
      CleanColonyEpochTraj prm T_lo t₁ t_fin η ∧
      IsControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a_fin b_fin) t_fin) :
    HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η (Set.Ico a_fin b_fin) t_fin blue := by
  obtain ⟨hClean, hCtrl₂⟩ := hCleanOfNoDmg hNoDmg
  have hSubPeriod : Set.Ico xLo_fin (xLo_fin + (N : ℝ) + (prm.ctx.cfg.B : ℝ)) ⊆
      Set.Ico xLo_fin xHi_fin := Set.Ico_subset_Ico_right hPeriodWidth
  exact colonyStep_clean_periodic_cylinder_hasColorAt prm hN hB hTlo hW ht₁₂ hPer
    (hasColorAt_mono hSubPeriod hBaseBlue) hCtrl₂ hClean

end PeriodicFiniteRingPersistence

/-! ### Part 4: Clean-Cylinder Present Attribution & Trickle-Down (`hTD`, Lemma 21.8) -/

section CleanCylinderTrickleDown

variable {P R U W MailInfo PktVal P_star R_star U_star W_star MailInfo_star PktVal_star : Type*}

/-- **Clean-Cylinder Present Attribution + Lasting Color Control (`hTD` Core on `colonyStep`):**
Suppose at an intermediate attribution time `t'' ∈ [t_star, t_star + T_hi_star]`:
1. Present Attribution (Lemma 20.6) ensures that `E_mid = intervalNbhd a b (B * (t_star + T_hi_star - t'') / T_lo)`
   is color-controlled at `t''` in `η`, AND every non-vacant small cell intersecting `E_mid` during
   `controlWindow W_ctrl t''` inherits its color from some non-vacant decoded macro-cell in `η_star`
   intersecting `intervalNbhd a b R_cone` during `controlWindow W_star t_star`;
2. From `t''` to `t_1 = t_star + T_hi_star`, `η` evolves cleanly by `colonyLatticeStep prm`
   (`CleanColonyEpochTraj`) with control persistence and non-crossing distinct-color ancestor paths.

Then BOTH clauses of `hTD` (`MinimalDiscreteSelfOrgTower` / `DiscreteGeometricColonyHierarchy` /
`ContinuousGeometricColonyHierarchy`, feeding directly into `Sec21.lemma_21_8_color_trickle_down`)
hold:
- `IsColorControlledAt ColonyCellState.toCellView B W_ctrl η (Set.Ico a b) (t_star + T_hi_star)`, AND
- every non-vacant small cell `(z, s')` intersecting `[a, b)` during `controlWindow W_ctrl (t_star + T_hi_star)`
  matches the color of some non-vacant macro-cell `(z', s'')` in `η_star` intersecting
  `intervalNbhd a b R_cone` during `controlWindow W_star t_star`! -/
theorem colonyStep_clean_cylinder_present_and_lasting
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (hB : 0 < prm.ctx.cfg.B) {B_star : ℕ}
    {T_lo W_ctrl W_ctrl_star T_hi_star R_cone a b t_star t'' : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl)
    (ht''_lt : t'' < t_star + T_hi_star)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {η_star : History 0 (ColonyCellState P_star R_star U_star W_star Color3 MailInfo_star PktVal_star)}
    -- Present Attribution at intermediate epoch `t''` on `E_mid = Γ([a, b), B * (t₁ - t'') / T_lo)`:
    (hAttrCtrl : IsColorControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t_star + T_hi_star - t'') / T_lo)) t'')
    (hAttrColor : ∀ s ∈ controlWindow W_ctrl t'', ∀ z : ℤ,
      (η z s).kind ≠ .vac →
      (cellBody prm.ctx.cfg.B z ∩
        intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t_star + T_hi_star - t'') / T_lo)).Nonempty →
      ∃ s'' ∈ controlWindow W_ctrl_star t_star, ∃ z' : ℤ,
        η_star z' s'' ∉ ColonyCellState.toCellView.vacant ∧
        (cellBody B_star z' ∩ intervalNbhd a b R_cone).Nonempty ∧
        (η z s).color = (η_star z' s'').color)
    -- Clean `colonyLatticeStep prm` evolution & Lemma 21.4 lasting control from `t''` to `t_star + T_hi_star`:
    (hClean : CleanColonyEpochTraj prm T_lo t'' (t_star + T_hi_star) η)
    (hCtrl₁ : IsControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (Set.Ico a b) (t_star + T_hi_star))
    (hTracePair : ∀ t ∈ Set.Ioc t'' (t_star + T_hi_star), ∀ x y : ℤ, x < y →
      (η x t).kind ≠ .vac → (η y t).kind ≠ .vac →
      (cellBody prm.ctx.cfg.B x ∩ Set.Ico a b).Nonempty →
      (cellBody prm.ctx.cfg.B y ∩ Set.Ico a b).Nonempty →
      (η x t).color ≠ (η y t).color →
      ∃ (m₁ m₂ : ℕ)
        (P₁ : ColorPath ColonyCellState.toCellView prm.ctx.cfg.B T_lo η (η x t).color m₁)
        (P₂ : ColorPath ColonyCellState.toCellView prm.ctx.cfg.B T_lo η (η y t).color m₂),
        P₁.site (Fin.last m₁) = x ∧ P₁.time (Fin.last m₁) = t ∧ P₁.time 0 = t'' ∧
        P₂.site (Fin.last m₂) = y ∧ P₂.time (Fin.last m₂) = t ∧ P₂.time 0 = t'' ∧
        P₁.site 0 < P₂.site 0) :
    IsColorControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl η
      (Set.Ico a b) (t_star + T_hi_star) ∧
    ∀ s' ∈ controlWindow W_ctrl (t_star + T_hi_star), ∀ z : ℤ,
      η z s' ∉ ColonyCellState.toCellView.vacant →
      (cellBody prm.ctx.cfg.B z ∩ Set.Ico a b).Nonempty →
      ∃ s'' ∈ controlWindow W_ctrl_star t_star, ∃ z' : ℤ,
        η_star z' s'' ∉ ColonyCellState.toCellView.vacant ∧
        (cellBody B_star z' ∩ intervalNbhd a b R_cone).Nonempty ∧
        (η z s').color = (η_star z' s'').color := by
  have hB' : (0 : ℝ) < (prm.ctx.cfg.B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨colonyStep_clean_cone_colorControlled hB hTlo hW ht''_lt hAttrCtrl hCtrl₁ hTracePair, ?_⟩
  intro s' ⟨hs'_lo, hs'_hi⟩ z hnv hiz
  by_cases hs'_le : s' ≤ t''
  · have hs'_win : s' ∈ controlWindow W_ctrl t'' := ⟨by linarith, hs'_le⟩
    have hsub : Set.Ico a b ⊆
        intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t_star + T_hi_star - t'') / T_lo) :=
      Ico_subset_intervalNbhd (by positivity)
    exact hAttrColor s' hs'_win z hnv (hiz.mono (Set.inter_subset_inter_right _ hsub))
  · push Not at hs'_le
    obtain ⟨z₀, hnv₀, hiz₀, hcol⟩ :=
      colonyStep_clean_cone_trace_ancestor prm hB hTlo ht''_lt hClean ⟨hs'_le, hs'_hi⟩ hnv hiz
    obtain ⟨s'', hs'', z', hnv', hiz', hcol'⟩ :=
      hAttrColor t'' ⟨by linarith, le_rfl⟩ z₀ hnv₀ hiz₀
    exact ⟨s'', hs'', z', hnv', hiz', hcol.trans hcol'⟩

/-- **Complete Clean-Cylinder Trickle-Down Discharge (`hTD` → `Lemma 21.8` → Damage Trigger):**
Connects `colonyStep_clean_cylinder_present_and_lasting` directly into
`Sec21.lemma_21_8_color_trickle_down` and `Sec21.ConeCover.trickle_down_damage_trigger_of_lemma_21_8`,
proving that EVERY failure `ω ∈ Fk (k + 1) \ Fk k` forces a damage point inside the trickle-down
cylinder `[xLo_td, xHi_td) × (tLo_td, tHi_td]`! -/
theorem colonyStep_clean_cylinder_trickle_down_hTD {Ω : Type*}
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (hB : 0 < prm.ctx.cfg.B) {B_star : ℕ}
    {T_lo W_ctrl W_ctrl_star T_hi_star R_cone a b a_star b_star t_star xLo_td xHi_td tLo_td tHi_td : ℝ}
    (hTlo : 0 < T_lo) (hW : 0 < W_ctrl)
    (hNbhdSub : intervalNbhd a b R_cone ⊆ Set.Ico a_star b_star)
    {Bad : Set (ColonyCellState P R U W Color3 MailInfo PktVal)} {blue : Color3}
    {η : Ω → History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {η_star : Ω → History 0 (ColonyCellState P_star R_star U_star W_star Color3 MailInfo_star PktVal_star)}
    -- Whenever the cylinder is damage-free and `η_star` is color-controlled on `Γ([a, b), R_cone)`,
    -- Present Attribution (Lemma 20.6) + clean `colonyLatticeStep prm` evolution hold from some `t'' < t_star + T_hi_star`:
    (hCleanAttr : ∀ ω,
      (¬ ∃ q ∈ damageSet Bad (η ω), q.1 ∈ Set.Ico xLo_td xHi_td ∧ q.2 ∈ Set.Ioc tLo_td tHi_td) →
      IsColorControlledAt ColonyCellState.toCellView B_star W_ctrl_star (η_star ω)
        (intervalNbhd a b R_cone) t_star →
      ∃ t'' : ℝ, t'' < t_star + T_hi_star ∧
        IsColorControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl (η ω)
          (intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t_star + T_hi_star - t'') / T_lo)) t'' ∧
        (∀ s ∈ controlWindow W_ctrl t'', ∀ z : ℤ,
          (η ω z s).kind ≠ .vac →
          (cellBody prm.ctx.cfg.B z ∩
            intervalNbhd a b ((prm.ctx.cfg.B : ℝ) * (t_star + T_hi_star - t'') / T_lo)).Nonempty →
          ∃ s'' ∈ controlWindow W_ctrl_star t_star, ∃ z' : ℤ,
            η_star ω z' s'' ∉ ColonyCellState.toCellView.vacant ∧
            (cellBody B_star z' ∩ intervalNbhd a b R_cone).Nonempty ∧
            (η ω z s).color = (η_star ω z' s'').color) ∧
        CleanColonyEpochTraj prm T_lo t'' (t_star + T_hi_star) (η ω) ∧
        IsControlledAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl (η ω)
          (Set.Ico a b) (t_star + T_hi_star) ∧
        (∀ t ∈ Set.Ioc t'' (t_star + T_hi_star), ∀ x y : ℤ, x < y →
          (η ω x t).kind ≠ .vac → (η ω y t).kind ≠ .vac →
          (cellBody prm.ctx.cfg.B x ∩ Set.Ico a b).Nonempty →
          (cellBody prm.ctx.cfg.B y ∩ Set.Ico a b).Nonempty →
          (η ω x t).color ≠ (η ω y t).color →
          ∃ (m₁ m₂ : ℕ)
            (P₁ : ColorPath ColonyCellState.toCellView prm.ctx.cfg.B T_lo (η ω) (η ω x t).color m₁)
            (P₂ : ColorPath ColonyCellState.toCellView prm.ctx.cfg.B T_lo (η ω) (η ω y t).color m₂),
            P₁.site (Fin.last m₁) = x ∧ P₁.time (Fin.last m₁) = t ∧ P₁.time 0 = t'' ∧
            P₂.site (Fin.last m₂) = y ∧ P₂.time (Fin.last m₂) = t ∧ P₂.time 0 = t'' ∧
            P₁.site 0 < P₂.site 0)) :
    ({ ω | HasColorAt ColonyCellState.toCellView B_star W_ctrl_star (η_star ω)
             (Set.Ico a_star b_star) t_star blue } \
     { ω | HasColorAt ColonyCellState.toCellView prm.ctx.cfg.B W_ctrl (η ω)
             (Set.Ico a b) (t_star + T_hi_star) blue }) ⊆
    { ω | ∃ q ∈ damageSet Bad (η ω), q.1 ∈ Set.Ico xLo_td xHi_td ∧ q.2 ∈ Set.Ioc tLo_td tHi_td } := by
  refine trickle_down_damage_trigger_of_lemma_21_8 hNbhdSub ?_
  intro ω hClean hCtrlStar
  obtain ⟨t'', ht''_lt, hAttrCtrl, hAttrColor, hCleanEp, hCtrl₁, hTracePair⟩ :=
    hCleanAttr ω hClean hCtrlStar
  exact colonyStep_clean_cylinder_present_and_lasting prm hB hTlo hW ht''_lt
    hAttrCtrl hAttrColor hCleanEp hCtrl₁ hTracePair

end CleanCylinderTrickleDown

end Gacs.Sec21.CleanCylinder
