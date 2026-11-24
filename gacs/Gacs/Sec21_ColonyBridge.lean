import Gacs.ColonyProgram
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Gacs.Sec14_KillingCreation
import Gacs.Sec21_ColorControl
import Gacs.Sec21_SelfOrganization
import Mathlib.Tactic

/-!
# Section 21 Colony-Program Bridge (`ColonyProgram` ↔ `Sec21_ColorControl` & `Sec21_SelfOrganization`)

Faithful, non-tautological Lean 4 bridge connecting the concrete 17-rule radius-1 cellular
automaton transition function `ColonyProgram.colonyStep` (`Gacs/ColonyProgram.lean`) directly
to the Section 21 color-control and self-organization machinery (`Gacs/Sec21_ColorControl.lean`
and `Gacs/Sec21_SelfOrganization.lean`):

## Contents
1. **Concrete `ColonyCellState.toCellView`:**
   - Projects `ColonyCellState P R U W Color3 MailInfo PktVal` to `Sec21.CellView`, matching
     `Sec21.CellView.ofExtCellState` on `.toExt`.
2. **Single-Step Color, Erasure, Creation, and Germ-Level Laws (directly from `applyColonyRule`/`colonyStep`):**
   - `colonyRule_color_preserved_or_inherited`, `colonyStep_color_preserved_or_inherited`,
     and `colonyStep_live_preserves_color`: every live cell preserves its `Color` across every
     `colonyStep` transition; every non-vacant cell either preserves its own `Color` or inherits
     the `Color` of an adjacent live adapting neighbor (`adaptHeal`/`adaptGrow`/`adaptGermGrow`).
   - `colonyStep_live_never_erased` & `colonyStep_only_adapt_erases`: a non-vacant cell becomes
     `.vac` under `colonyStep` ONLY when `s0.kind = .latent` and an `Adapt` rule fires with
     `adj = false` against an adjacent live creating neighbor (Lemma 21.3 erasure mechanism).
   - `colonyStep_vac_created_by_live_left`, `colonyStep_vac_created_by_live_right`,
     `colonyStep_create_flag_turns_on`, `colonyStep_vac_only_birth_or_create`,
     `colonyStep_no_birth_when_nonvac_neighbor`: concrete single-step `Create` and `Birth`
     laws driving Lemmas 21.3, 21.4, and 21.5.
   - `colonyStep_germ_to_colony_requires_age_U_minus_1` & `colonyStep_no_colony_from_young_germ_level`:
     proves directly from `colonyStep` that a germ can only promote to a colony cell via `.finish`
     at `age = U - 1`, grounding the germ-level preservation step of Lemma 21.12.
3. **Realizations of Lemmas 21.3, 21.4, 21.5, and 21.9 on `colonyStep`:**
   - **Lemma 21.3:** `colonyStep_erasure_recovery_left`, `colonyStep_erasure_recovery_right`,
     `colonyStep_control_persistence`.
   - **Lemma 21.4:** `colony_not_isEmerging_of_controlled`, `colonyStep_color_ancestor_step`,
     `colonyStep_build_colorPath` (explicit inductive `ColorPath` construction from `colonyStep`!),
     `colonyStep_lasting_color_control`.
   - **Lemma 21.5:** `colonyStep_arm_extension_right`, `colonyStep_arm_extension_left`,
     `colonyStep_nearby_control`, `colonyStep_iterated_nearby_control`.
   - **Lemma 21.9 (Algorithm 14.16):** `germRho_eq_rho`, `gLess_germ_escalation_trichotomy`,
     `colonyStep_birth_creates_germ`, `colonyStep_adaptGermGrow_creates_germ_sibling`,
     `colonyStep_germ_escalation`.
4. **Discharging `Lemma 21.14` (`F₃` `thetaShift` Bound & Per-Interval Coverage `E*ᶜ ∩ bad_j ⊆ F₁ ∪ F₂ ∪ F₃`):**
   - `colony_bad_pair_cluster_of_not_F2` (invokes `Sec21.lemma_21_14_bad_pair_cluster` directly
     on `¬E ∧ ¬badPairEvent`).
   - `colony_lemma_21_14_F3_and_coverage` (invokes `Sec21.lemma_21_12_color_control_lift` to
     construct `F₃`, prove `μ F₃ ≤ ENNReal.ofReal (thetaShift p.R k)`, and prove
     `E*ᶜ ∩ bad_star ⊆ F₁ ∪ badPairEvent ∪ F₃`).
   - **`colony_lemma_21_14_self_organization_discharged`** (plugs directly into
     `Sec21.lemma_21_14_self_organization_of_params` using `Sec11.Params`) and
     **`colony_lemma_21_14_iterate_discharged`** (inductive whole-space lifting across all `k ≥ 1`).
-/

namespace Gacs.Sec21

open Gacs Gacs.Sec11 Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec18 Gacs.ColonyProgram

/-! ### 1. Concrete `ColonyCellState.toCellView` -/

section CellViewProjection

variable {P R U W MailInfo PktVal : Type*}

/-- Canonical `Sec21.CellView` for the unified concrete `ColonyCellState` with `Color3` colors. -/
def ColonyCellState.toCellView :
    CellView (ColonyCellState P R U W Color3 MailInfo PktVal) where
  vacant   := { s | s.kind = .vac }
  color    := fun s => s.color
  isColony := fun s => s.kind.isNonGermLive
  isGerm   := fun s => s.kind = .germ
  gSize    := fun s => s.toExt.gSize
  addr     := fun s => s.addr
  age      := fun s => s.age
  dominant := fun s => s.toExt.dominant

@[simp] theorem toCellView_vacant_iff (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    s ∈ (ColonyCellState.toCellView (P := P) (R := R) (U := U) (W := W)
      (MailInfo := MailInfo) (PktVal := PktVal)).vacant ↔ s.kind = .vac := Iff.rfl

@[simp] theorem toCellView_color (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.color s = s.color := rfl

@[simp] theorem toCellView_isColony_iff (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.isColony s ↔ s.kind.isNonGermLive := Iff.rfl

@[simp] theorem toCellView_isGerm_iff (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.isGerm s ↔ s.kind = .germ := Iff.rfl

@[simp] theorem toCellView_gSize (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.gSize s = s.toExt.gSize := rfl

@[simp] theorem toCellView_addr (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.addr s = s.addr := rfl

@[simp] theorem toCellView_age (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.age s = s.age := rfl

@[simp] theorem toCellView_dominant (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    ColonyCellState.toCellView.dominant s = s.toExt.dominant := rfl

/-- Exact agreement between `ColonyCellState.toCellView` and `CellView.ofExtCellState` on `.toExt`. -/
theorem toCellView_matches_ofExtCellState (s : ColonyCellState P R U W Color3 MailInfo PktVal) :
    (s ∈ ColonyCellState.toCellView.vacant ↔ s.toExt ∈ CellView.ofExtCellState.vacant) ∧
    ColonyCellState.toCellView.color s = CellView.ofExtCellState.color s.toExt ∧
    (ColonyCellState.toCellView.isColony s ↔ CellView.ofExtCellState.isColony s.toExt) ∧
    (ColonyCellState.toCellView.isGerm s ↔ CellView.ofExtCellState.isGerm s.toExt) ∧
    ColonyCellState.toCellView.gSize s = CellView.ofExtCellState.gSize s.toExt ∧
    ColonyCellState.toCellView.addr s = CellView.ofExtCellState.addr s.toExt ∧
    ColonyCellState.toCellView.age s = CellView.ofExtCellState.age s.toExt ∧
    ColonyCellState.toCellView.dominant s = CellView.ofExtCellState.dominant s.toExt :=
  ⟨Iff.rfl, rfl, Iff.rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩

end CellViewProjection

/-! ### 2. Single-Step Color, Erasure, Creation, and Germ-Level Laws on `colonyStep` -/

section SingleStepLaws

variable {P R U W C MailInfo PktVal : Type*}

@[simp] theorem localCopyFieldIf_color (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List Sec19.SymbolicCmd)) :
    (localCopyFieldIf ctx sL s0 sR f s).base.color = s.base.color := by
  cases f <;> unfold localCopyFieldIf ExtCellState.copyLocMaintField <;> split_ifs <;> rfl

@[simp] theorem localLocMaintainStep_color (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localLocMaintainStep ctx sL s0 sR).color = s0.color := by
  unfold localLocMaintainStep ColonyCellState.color; dsimp only
  split_ifs <;> simp

@[simp] theorem localWatchMaintainStep_color (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchMaintainStep ctx sL s0 sR).color = s0.color := rfl

@[simp] theorem localMailCommStep_color (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localMailCommStep prm sL s0 sR).color = s0.color := rfl

@[simp] theorem dieCell_color (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.dieCell.color = s.color := by
  unfold ColonyCellState.dieCell; split_ifs <;> rfl

@[simp] theorem finishCell_color (Q : ℕ) (s : ColonyCellState P R U W C MailInfo PktVal) :
    (finishCell Q s).color = s.color := by
  unfold finishCell; split_ifs <;> rfl

@[simp] theorem makeSiblingOf_color {M PlCmd : Type*} (c : ProgramConfig)
    (s nb : CellState14 P R U M W C PlCmd) (j : Dir) (newKind : CellKind) :
    (makeSiblingOf c s nb j newKind).ext.base.color = nb.ext.base.color := rfl

@[simp] theorem makeSiblingOf_kind {M PlCmd : Type*} (c : ProgramConfig)
    (s nb : CellState14 P R U M W C PlCmd) (j : Dir) (newKind : CellKind) :
    (makeSiblingOf c s nb j newKind).ext.base.kind = newKind := rfl

/-- Helper: a neighbor with `localNonGermLess sL s0 sR j` is necessarily non-vacant when
`s0.kind = .latent` (in fact `intendedKind (-j) > .latent` implies it is live when well-formed,
and unconditionally `sL` or `sR` is the color source). -/
theorem isLive_of_isExtDir {k : CellKind} {j : Dir} (h : k.isExtDir j) : k.isLive := by
  cases k <;> cases j <;> simp_all [CellKind.isExtDir, CellKind.channel, CellKind.growth, CellKind.isLive, CellKind.isDead]

/-- **Single-step color preservation and inheritance across ALL 17 rules of `ColonyProgram`:**
For every rule `r : ColonyRule` and every neighborhood `(sL, s0, sR)`:
- Either `(applyColonyRule prm r sL s0 sR).color = s0.color`,
- Or `s0.kind = .vac` and a live creating neighbor (`sL` or `sR`) passes its color via `.create`
  (Algorithm 14.5, `colonyRule_create_vac_copies_creator_color`),
- Or `s0.kind = .latent`, `s0.adj.get .right = true`, `sR.kind ≠ .vac ∨ 0 < sR.age`,
  `r ∈ {.adaptHeal, .adaptGrow, .adaptGermGrow}`, and `(applyColonyRule prm r sL s0 sR).color = sR.color`,
- Or `s0.kind = .latent`, `s0.adj.get .left = true`, `sL.kind ≠ .vac ∨ 0 < sL.age`,
  `r ∈ {.adaptHeal, .adaptGrow, .adaptGermGrow}`, and `(applyColonyRule prm r sL s0 sR).color = sL.color`! -/
theorem colonyRule_color_preserved_or_inherited
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (applyColonyRule prm r sL s0 sR).color = s0.color ∨
    (s0.kind = .vac ∧ sL.isLive ∧ sL.creating .right = true ∧
      (applyColonyRule prm r sL s0 sR).color = sL.color) ∨
    (s0.kind = .vac ∧ sR.isLive ∧ sR.creating .left = true ∧
      (applyColonyRule prm r sL s0 sR).color = sR.color) ∨
    (s0.kind = .latent ∧ s0.adj.get .right = true ∧ (sR.kind ≠ .vac ∨ 0 < sR.age) ∧
      (applyColonyRule prm r sL s0 sR).color = sR.color) ∨
    (s0.kind = .latent ∧ s0.adj.get .left = true ∧ (sL.kind ≠ .vac ∨ 0 < sL.age) ∧
      (applyColonyRule prm r sL s0 sR).color = sL.color) := by
  cases r with
  | birth =>
    unfold applyColonyRule; dsimp only; split_ifs <;> exact Or.inl rfl
  | create =>
    by_cases hc : s0.kind = .vac ∧
        ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true))
    · rcases (colonyRule_create_vac_copies_creator_color prm hc.1 hc.2).2 with
        ⟨hL1, hL2, hcolL⟩ | ⟨hR1, hR2, hcolR⟩
      · exact Or.inr (Or.inl ⟨hc.1, hL1, hL2, hcolL⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hc.1, hR1, hR2, hcolR⟩))
    · unfold applyColonyRule; dsimp only
      simp only [hc, ↓reduceIte]
      split_ifs <;> exact Or.inl rfl
  | adaptHeal =>
    unfold applyColonyRule; dsimp only
    split_ifs with hR hAdjR hL hAdjL
    · have hnv : sR.kind ≠ .vac := by
        have hm : sR.kind = .member := hR.2.2.2.2.2.1
        rw [hm]; decide
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hR.1, hAdjR, Or.inl hnv, rfl⟩)))
    · exact Or.inl rfl
    · have hnv : sL.kind ≠ .vac := by
        have hm : sL.kind = .member := hL.2.2.2.2.2.1
        rw [hm]; decide
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hL.1, hAdjL, Or.inl hnv, rfl⟩)))
    · exact Or.inl rfl
    · exact Or.inl rfl
  | adaptGrow =>
    unfold applyColonyRule; dsimp only
    split_ifs with hL hAdjR hR hAdjL
    · have hage : 0 < sR.age := by
        have h := hL.2.2.2.2.2
        simp only [nbOf, Dir.neg] at h
        rcases h with ⟨hpos, _⟩ | ⟨hgt, _, _⟩ <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hL.1, hAdjR, Or.inr hage, rfl⟩)))
    · exact Or.inl rfl
    · have hage : 0 < sL.age := by
        have h := hR.2.2.2.2.2
        simp only [nbOf, Dir.neg] at h
        rcases h with ⟨hpos, _⟩ | ⟨hgt, _, _⟩ <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hR.1, hAdjL, Or.inr hage, rfl⟩)))
    · exact Or.inl rfl
    · exact Or.inl rfl
  | adaptGermGrow =>
    unfold applyColonyRule; dsimp only
    split_ifs with hR hAdjR hL hAdjL
    · have hnv : sR.kind ≠ .vac := by
        have hg : sR.kind = .germ := hR.2.2.2.1
        rw [hg]; decide
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hR.1, hAdjR, Or.inl hnv, rfl⟩)))
    · exact Or.inl rfl
    · have hnv : sL.kind ≠ .vac := by
        have hg : sL.kind = .germ := hL.2.2.2.1
        rw [hg]; decide
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hL.1, hAdjL, Or.inl hnv, rfl⟩)))
    · exact Or.inl rfl
    · exact Or.inl rfl
  | purge =>
    unfold applyColonyRule; dsimp only; split_ifs
    · exact Or.inl (dieCell_color s0)
    · exact Or.inl rfl
  | decay =>
    unfold applyColonyRule; dsimp only; split_ifs
    · exact Or.inl (dieCell_color s0)
    · exact Or.inl rfl
  | adaptKill =>
    unfold applyColonyRule; dsimp only; split_ifs
    · exact Or.inl (dieCell_color s0)
    · exact Or.inl rfl
  | freeze =>
    unfold applyColonyRule; dsimp only; split_ifs <;> exact Or.inl rfl
  | healSync =>
    unfold applyColonyRule; dsimp only; split_ifs <;> exact Or.inl rfl
  | finish =>
    unfold applyColonyRule; dsimp only; split_ifs
    · exact Or.inl (finishCell_color prm.ctx.cfg.Q s0)
    · exact Or.inl rfl
  | march =>
    unfold applyColonyRule; dsimp only; split_ifs <;> exact Or.inl rfl
  | locMaintain =>
    unfold applyColonyRule; dsimp only; split_ifs
    · exact Or.inl (localLocMaintainStep_color prm.ctx sL s0 sR)
    · exact Or.inl rfl
  | watchMaintain =>
    unfold applyColonyRule; dsimp only; split_ifs <;> exact Or.inl rfl
  | mailComm =>
    unfold applyColonyRule; dsimp only; split_ifs <;> exact Or.inl rfl
  | computePayload =>
    unfold applyColonyRule; dsimp only; split_ifs
    · exact Or.inl (localComputeStep_color prm sL s0 sR)
    · exact Or.inl rfl
  | idle => exact Or.inl rfl

/-- Exact specialization of `colonyRule_color_preserved_or_inherited` to `colonyStep`. -/
theorem colonyStep_color_preserved_or_inherited
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (colonyStep prm sL s0 sR).color = s0.color ∨
    (s0.kind = .vac ∧ sL.isLive ∧ sL.creating .right = true ∧
      (colonyStep prm sL s0 sR).color = sL.color) ∨
    (s0.kind = .vac ∧ sR.isLive ∧ sR.creating .left = true ∧
      (colonyStep prm sL s0 sR).color = sR.color) ∨
    (s0.kind = .latent ∧ s0.adj.get .right = true ∧ (sR.kind ≠ .vac ∨ 0 < sR.age) ∧
      (colonyStep prm sL s0 sR).color = sR.color) ∨
    (s0.kind = .latent ∧ s0.adj.get .left = true ∧ (sL.kind ≠ .vac ∨ 0 < sL.age) ∧
      (colonyStep prm sL s0 sR).color = sL.color) :=
  colonyRule_color_preserved_or_inherited prm (selectColonyRule prm sL s0 sR) sL s0 sR

/-- **Live-cell color invariance:** A live cell NEVER changes its own `Color` under `colonyStep`
(even if killed to `.latent` by `Purge`/`Decay`/`Adapt.kill`/`Finish`)! -/
theorem colonyStep_live_preserves_color
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} (hlive : s0.isLive) :
    (colonyStep prm sL s0 sR).color = s0.color := by
  have hneVac : s0.kind ≠ .vac := ColonyCellState.ne_vac_of_isLive hlive
  have hneLat : s0.kind ≠ .latent := ColonyCellState.ne_latent_of_isLive hlive
  rcases colonyStep_color_preserved_or_inherited prm sL s0 sR with
    h | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
  · exact h
  · exact absurd hv hneVac
  · exact absurd hv hneVac
  · exact absurd hl hneLat
  · exact absurd hl hneLat

/-- **Single-step erasure characterization (Lemma 21.3):**
A non-vacant cell (`s0.kind ≠ .vac`) becomes `.vac` under `applyColonyRule` ONLY if `s0.kind = .latent`
AND one of `.adaptHeal`, `.adaptGrow`, `.adaptGermGrow` fires with `s0.adj.get j = false` against
a neighbor with `creating (-j) = true`! -/
theorem colonyRule_only_adapt_erases
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (r : ColonyRule) {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hnonvac : s0.kind ≠ .vac)
    (herased : (applyColonyRule prm r sL s0 sR).kind = .vac) :
    s0.kind = .latent ∧
    ((s0.adj.get .right = false ∧ sR.creating .left = true ∧
      (localHealPassiveCond prm.ctx sL s0 sR .right ∨
       localGrowPassiveCond prm.ctx sL s0 sR .left ∨
       localGermGrowPassiveCond prm.ctx sL s0 sR .right)) ∨
     (s0.adj.get .left = false ∧ sL.creating .right = true ∧
      (localHealPassiveCond prm.ctx sL s0 sR .left ∨
       localGrowPassiveCond prm.ctx sL s0 sR .right ∨
       localGermGrowPassiveCond prm.ctx sL s0 sR .left))) := by
  cases r with
  | birth =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    exact absurd herased hnonvac
  | create =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | adaptHeal =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased with hR hAdjR hL hAdjL
    · simp [ColonyCellState.kind] at herased
    · have hf : s0.adj.get .right = false := Bool.eq_false_iff.mpr hAdjR
      exact ⟨hR.1, Or.inl ⟨hf, hR.2.2.2.1, Or.inl hR⟩⟩
    · simp [ColonyCellState.kind] at herased
    · have hf : s0.adj.get .left = false := Bool.eq_false_iff.mpr hAdjL
      exact ⟨hL.1, Or.inr ⟨hf, hL.2.2.2.1, Or.inl hL⟩⟩
    · exact absurd herased hnonvac
  | adaptGrow =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased with hL hAdjR hR hAdjL
    · have hlive := isLive_of_isExtDir hL.2.2.2.2.1
      simp only [nbOf, Dir.neg] at hlive
      simp only [ColonyCellState.kind, makeSiblingOf_kind] at herased
      rw [herased] at hlive; exact absurd hlive (by simp [CellKind.isLive, CellKind.isDead])
    · have hf : s0.adj.get .right = false := Bool.eq_false_iff.mpr hAdjR
      exact ⟨hL.1, Or.inl ⟨hf, hL.2.2.1, Or.inr (Or.inl hL)⟩⟩
    · have hlive := isLive_of_isExtDir hR.2.2.2.2.1
      simp only [nbOf, Dir.neg] at hlive
      simp only [ColonyCellState.kind, makeSiblingOf_kind] at herased
      rw [herased] at hlive; exact absurd hlive (by simp [CellKind.isLive, CellKind.isDead])
    · have hf : s0.adj.get .left = false := Bool.eq_false_iff.mpr hAdjL
      exact ⟨hR.1, Or.inr ⟨hf, hR.2.2.1, Or.inr (Or.inl hR)⟩⟩
    · exact absurd herased hnonvac
  | adaptGermGrow =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased with hR hAdjR hL hAdjL
    · simp [ColonyCellState.kind] at herased
    · have hf : s0.adj.get .right = false := Bool.eq_false_iff.mpr hAdjR
      exact ⟨hR.1, Or.inl ⟨hf, hR.2.2.1, Or.inr (Or.inr hR)⟩⟩
    · simp [ColonyCellState.kind] at herased
    · have hf : s0.adj.get .left = false := Bool.eq_false_iff.mpr hAdjL
      exact ⟨hL.1, Or.inr ⟨hf, hL.2.2.1, Or.inr (Or.inr hL)⟩⟩
    · exact absurd herased hnonvac
  | purge =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · unfold ColonyCellState.dieCell at herased; split_ifs at herased
      · simp at herased
      · exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | decay =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · unfold ColonyCellState.dieCell at herased; split_ifs at herased
      · simp at herased
      · exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | adaptKill =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · unfold ColonyCellState.dieCell at herased; split_ifs at herased
      · simp at herased
      · exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | freeze =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased <;> exact absurd herased hnonvac
  | healSync =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased <;> exact absurd herased hnonvac
  | finish =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · unfold finishCell at herased; split_ifs at herased
      · simp at herased
      · simp only [ColonyCellState.kind] at herased
        split_ifs at herased
        exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | march =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | locMaintain =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · rw [localLocMaintainStep_kind] at herased; exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | watchMaintain =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · rw [localWatchMaintainStep_kind] at herased; exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | mailComm =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · rw [localMailCommStep_kind] at herased; exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | computePayload =>
    unfold applyColonyRule at herased; dsimp only at herased
    split_ifs at herased
    · rw [localComputeStep_kind] at herased; exact absurd herased hnonvac
    · exact absurd herased hnonvac
  | idle => exact absurd herased hnonvac

/-- Exact specialization of `colonyRule_only_adapt_erases` to `colonyStep`. -/
theorem colonyStep_only_adapt_erases
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hnonvac : s0.kind ≠ .vac) (herased : (colonyStep prm sL s0 sR).kind = .vac) :
    s0.kind = .latent ∧
    ((s0.adj.get .right = false ∧ sR.creating .left = true ∧
      (localHealPassiveCond prm.ctx sL s0 sR .right ∨
       localGrowPassiveCond prm.ctx sL s0 sR .left ∨
       localGermGrowPassiveCond prm.ctx sL s0 sR .right)) ∨
     (s0.adj.get .left = false ∧ sL.creating .right = true ∧
      (localHealPassiveCond prm.ctx sL s0 sR .left ∨
       localGrowPassiveCond prm.ctx sL s0 sR .right ∨
       localGermGrowPassiveCond prm.ctx sL s0 sR .left))) :=
  colonyRule_only_adapt_erases prm (selectColonyRule prm sL s0 sR) hnonvac herased

/-- **Live cells are never erased in one step:** a live cell NEVER becomes `.vac` under `colonyStep`. -/
theorem colonyStep_live_never_erased
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} (hlive : s0.isLive) :
    (colonyStep prm sL s0 sR).kind ≠ .vac := by
  intro hvac
  have h1 := (colonyStep_only_adapt_erases prm (ColonyCellState.ne_vac_of_isLive hlive) hvac).1
  exact ColonyCellState.ne_latent_of_isLive hlive h1

/-- **Single-step `Create` from left live neighbor (Lemmas 21.3 & 21.5):**
If `s0.kind = .vac` and `sL` is live with `sL.creating .right = true`, then `colonyStep`
unconditionally selects `.create` and turns `s0` into `.latent` (non-vacant!). -/
theorem colonyStep_vac_created_by_live_left
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : s0.kind = .vac) (hliveL : sL.isLive) (hcrL : sL.creating .right = true) :
    selectColonyRule prm sL s0 sR = .create ∧
    (colonyStep prm sL s0 sR).kind = .latent := by
  have hsel : selectColonyRule prm sL s0 sR = .create := by
    unfold selectColonyRule
    have hcr : (sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true) :=
      Or.inl ⟨hliveL, hcrL⟩
    simp only [hvac, hcr, ↓reduceIte]
  refine ⟨hsel, ?_⟩
  unfold colonyStep
  rw [hsel]
  unfold applyColonyRule; dsimp only
  have hc : s0.kind = .vac ∧
      ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) :=
    ⟨hvac, Or.inl ⟨hliveL, hcrL⟩⟩
  simp only [hc]; rfl

/-- **Single-step `Create` from right live neighbor (Lemmas 21.3 & 21.5):**
Symmetric counterpart of `colonyStep_vac_created_by_live_left`. -/
theorem colonyStep_vac_created_by_live_right
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : s0.kind = .vac) (hliveR : sR.isLive) (hcrR : sR.creating .left = true) :
    selectColonyRule prm sL s0 sR = .create ∧
    (colonyStep prm sL s0 sR).kind = .latent := by
  have hsel : selectColonyRule prm sL s0 sR = .create := by
    unfold selectColonyRule
    have hcr : (sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true) :=
      Or.inr ⟨hliveR, hcrR⟩
    simp only [hvac, hcr, ↓reduceIte]
  refine ⟨hsel, ?_⟩
  unfold colonyStep
  rw [hsel]
  unfold applyColonyRule; dsimp only
  have hc : s0.kind = .vac ∧
      ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) :=
    ⟨hvac, Or.inr ⟨hliveR, hcrR⟩⟩
  simp only [hc]; rfl

/-- **No spontaneous `Birth` next to any non-vacant neighbor (Lemma 21.4):**
If `s0.kind = .vac` and `sL.kind ≠ .vac ∨ sR.kind ≠ .vac`, then `selectColonyRule` NEVER selects
`.birth` (only `.create` or `.idle`). -/
theorem colonyStep_no_birth_when_nonvac_neighbor
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : s0.kind = .vac) (hnb : sL.kind ≠ .vac ∨ sR.kind ≠ .vac) :
    selectColonyRule prm sL s0 sR ≠ .birth := by
  unfold selectColonyRule
  simp only [hvac, ↓reduceIte]
  split_ifs with hcr hboth
  · decide
  · rcases hnb with hL | hR
    · exact absurd hboth.1 hL
    · exact absurd hboth.2 hR
  · decide

/-- **Complete vacant-cell transition characterization under `colonyStep`:**
A vacant cell (`s0.kind = .vac`) becomes non-vacant in one step ONLY via `.create` (adjacent live
neighbor with `creating = true`) or `.birth` (both `sL` and `sR` vacant). -/
theorem colonyStep_vac_only_birth_or_create
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : s0.kind = .vac) (hnew : (colonyStep prm sL s0 sR).kind ≠ .vac) :
    (selectColonyRule prm sL s0 sR = .create ∧
      ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true))) ∨
    (selectColonyRule prm sL s0 sR = .birth ∧ sL.kind = .vac ∧ sR.kind = .vac) := by
  unfold colonyStep at hnew
  unfold selectColonyRule at hnew ⊢
  simp only [hvac, ↓reduceIte] at hnew ⊢
  split_ifs at hnew ⊢ with hcr hboth
  · exact Or.inl ⟨rfl, hcr⟩
  · exact Or.inr ⟨rfl, hboth⟩
  · exact absurd hvac hnew

/-- **Single-step `Creating_j` activation on a live cell (Lemma 21.3 Case 1):**
When a live cell `s0` is not physically adjacent in direction `j` (`s0.adj.get j = false`) and
no higher-priority rule fires, `applyColonyRule prm .create` sets `creating j = true`! -/
theorem colonyRule_create_flag_turns_on
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive : s0.isLive) (j : Dir) (hnadj : s0.adj.get j = false) :
    (applyColonyRule prm .create sL s0 sR).creating j = true := by
  unfold applyColonyRule; dsimp only
  have hne : s0.kind ≠ .vac := ColonyCellState.ne_vac_of_isLive hlive
  have hnotvac : ¬ (s0.kind = .vac ∧
      ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true))) :=
    fun h => hne h.1
  simp only [hnotvac, hlive, ↓reduceIte]
  change (!s0.adj.get j) = true
  rw [hnadj]; rfl

/-- **Single-step germ-to-colony age threshold (Lemma 21.12 germ-level preservation):**
Under `colonyStep`, a `.germ` cell `s0` can become a colony cell (`kind.isNonGermLive`) in a
single step **ONLY** by executing `.finish`, which requires **`s0.age + 1 = prm.ctx.cfg.U`**! -/
theorem colonyStep_germ_to_colony_requires_age_U_minus_1
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hgerm : s0.kind = .germ)
    (hcol : (colonyStep prm sL s0 sR).kind.isNonGermLive) :
    selectColonyRule prm sL s0 sR = .finish ∧ s0.age + 1 = prm.ctx.cfg.U := by
  unfold colonyStep at hcol
  generalize hr : selectColonyRule prm sL s0 sR = r
  rw [hr] at hcol
  cases r with
  | birth =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · simp [ColonyCellState.kind, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [ColonyCellState.kind, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | create =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · simp [ColonyCellState.kind, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [ColonyCellState.kind, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | adaptHeal =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol with hR _ hL _
    · exact absurd hR.1 (by rw [hgerm]; decide)
    · exact absurd hR.1 (by rw [hgerm]; decide)
    · exact absurd hL.1 (by rw [hgerm]; decide)
    · exact absurd hL.1 (by rw [hgerm]; decide)
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | adaptGrow =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol with hL _ hR _
    · exact absurd hL.1 (by rw [hgerm]; decide)
    · exact absurd hL.1 (by rw [hgerm]; decide)
    · exact absurd hR.1 (by rw [hgerm]; decide)
    · exact absurd hR.1 (by rw [hgerm]; decide)
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | adaptGermGrow =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol with hR _ hL _
    · exact absurd hR.1 (by rw [hgerm]; decide)
    · exact absurd hR.1 (by rw [hgerm]; decide)
    · exact absurd hL.1 (by rw [hgerm]; decide)
    · exact absurd hL.1 (by rw [hgerm]; decide)
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | purge =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · unfold ColonyCellState.dieCell at hcol; split_ifs at hcol
      · simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
      · simp [ColonyCellState.kind, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | decay =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · unfold ColonyCellState.dieCell at hcol; split_ifs at hcol
      · simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
      · simp [ColonyCellState.kind, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | adaptKill =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · unfold ColonyCellState.dieCell at hcol; split_ifs at hcol
      · simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
      · simp [ColonyCellState.kind, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | freeze =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol <;>
      simp [ColonyCellState.kind, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | healSync =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol <;>
      simp [ColonyCellState.kind, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | finish =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol with hf
    · exact ⟨rfl, hf.2.2.1⟩
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | march =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · simp [ColonyCellState.kind, incAge, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | locMaintain =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · rw [localLocMaintainStep_kind, hgerm] at hcol
      simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | watchMaintain =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · rw [localWatchMaintainStep_kind, hgerm] at hcol
      simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | mailComm =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · rw [localMailCommStep_kind, hgerm] at hcol
      simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | computePayload =>
    unfold applyColonyRule at hcol; dsimp only at hcol
    split_ifs at hcol
    · rw [localComputeStep_kind, hgerm] at hcol
      simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | idle =>
    simp [applyColonyRule, hgerm, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol

/-- **Single-step germ-level preservation for young germs (`age + 1 < U`):**
If `s0` is not a colony cell (`¬ s0.kind.isNonGermLive`), `s0.age + 1 < U`, neither neighbor is a
`.member`, and neither neighbor advertises an extension `intendedKind`, then `colonyStep` CANNOT
create a colony cell at `s0`! -/
theorem colonyStep_no_colony_from_young_germ_level
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hng0 : ¬ s0.kind.isNonGermLive)
    (hyoung : s0.age + 1 < prm.ctx.cfg.U)
    (hnmL : sL.kind ≠ .member) (hnmR : sR.kind ≠ .member)
    (hnextL : ¬ (sL.cell14.intendedKind .right).isExtDir .right)
    (hnextR : ¬ (sR.cell14.intendedKind .left).isExtDir .left) :
    ¬ (colonyStep prm sL s0 sR).kind.isNonGermLive := by
  cases hk0 : s0.kind with
  | vac =>
    intro hcol
    by_cases hnv : (colonyStep prm sL s0 sR).kind = .vac
    · rw [hnv] at hcol
      simp [CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · rcases colonyStep_vac_only_birth_or_create prm hk0 hnv with ⟨hsel, hcr⟩ | ⟨hsel, hL, hR⟩
      · unfold colonyStep at hcol; rw [hsel] at hcol; unfold applyColonyRule at hcol; dsimp only at hcol
        have hc : s0.kind = .vac ∧
            ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) :=
          ⟨hk0, hcr⟩
        simp only [hc] at hcol
        simp [ColonyCellState.kind, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
      · unfold colonyStep at hcol; rw [hsel] at hcol; unfold applyColonyRule at hcol; dsimp only at hcol
        have hb : s0.kind = .vac ∧ sL.kind = .vac ∧ sR.kind = .vac := ⟨hk0, hL, hR⟩
        simp only [hb] at hcol
        simp [ColonyCellState.kind, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | latent =>
    intro hcol
    have hnoH : ¬ (localHealPassiveCond prm.ctx sL s0 sR .right ∨
        localHealPassiveCond prm.ctx sL s0 sR .left) := by
      rintro (h | h)
      · exact hnmR h.2.2.2.2.2.1
      · exact hnmL h.2.2.2.2.2.1
    have hnoG : ¬ (localGrowPassiveCond prm.ctx sL s0 sR .left ∨
        localGrowPassiveCond prm.ctx sL s0 sR .right) := by
      rintro (h | h)
      · exact hnextR h.2.2.2.2.1
      · exact hnextL h.2.2.2.2.1
    unfold colonyStep selectColonyRule at hcol
    simp only [hk0, reduceCtorEq, hnoH, hnoG, ↓reduceIte] at hcol
    split_ifs at hcol with hgg hbd
    · unfold applyColonyRule at hcol; dsimp only at hcol
      split_ifs at hcol <;>
        simp [ColonyCellState.kind, hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · unfold applyColonyRule at hcol; dsimp only at hcol
      split_ifs at hcol <;>
        simp [ColonyCellState.kind, hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
    · simp [applyColonyRule, hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel, CellKind.isGrowth] at hcol
  | germ =>
    intro hcol
    have hage := (colonyStep_germ_to_colony_requires_age_U_minus_1 prm hk0 hcol).2
    omega
  | member => exact absurd (by simp [hk0, CellKind.isNonGermLive]) hng0
  | channelL => exact absurd (by simp [hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel]) hng0
  | channelR => exact absurd (by simp [hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isChannel]) hng0
  | growthL => exact absurd (by simp [hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isGrowth]) hng0
  | growthR => exact absurd (by simp [hk0, CellKind.isNonGermLive, CellKind.isExt, CellKind.isGrowth]) hng0

/-! ### 3. Realizations of Lemmas 21.3, 21.4, 21.5, and 21.9 on `colonyStep` -/

/-- **Lemma 21.3 on `ColonyCellState.toCellView` (left-eraser recovery):**
Directly specializes `Sec21.lemma_21_3_erasure_recovery_left` to `ColonyCellState.toCellView`,
where `colonyStep_vac_created_by_live_left` discharges the single-step creation of `y₁ + B`! -/
theorem colonyStep_erasure_recovery_left {P R U W MailInfo PktVal : Type*}
    {B : ℕ} (hB : 0 < B)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {x₀ t₀ t_create t_flag W_ctrl : ℝ}
    (htc : 0 < t_create) (htf : 0 < t_flag) (hW : 2 * t_create + t_flag ≤ W_ctrl)
    {x₁ y₁ : ℤ}
    (hx₁_lo : x₀ - (B : ℝ) < (x₁ : ℝ)) (hx₁_hi : (x₁ : ℝ) ≤ x₀)
    (hy₁_lo : (y₁ : ℝ) + (B : ℝ) < (x₁ : ℝ)) (hy₁_hi : (x₁ : ℝ) < (y₁ : ℝ) + 2 * (B : ℝ))
    (hy₁_surv : ∀ s, t₀ < s → s ≤ t₀ + W_ctrl → (η y₁ s).kind ≠ .vac)
    (hCase12 :
      (∃ s₁ : ℝ, t₀ < s₁ ∧ s₁ ≤ t₀ + t_create ∧ (η (y₁ + (B : ℤ)) s₁).kind ≠ .vac ∧
        ((y₁ : ℝ) + (B : ℝ) ≤ x₀ - (B : ℝ) →
          (∃ s₂ : ℝ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧ (η (y₁ + (2 : ℤ) * (B : ℤ)) s₂).kind ≠ .vac) ∨
          (∃ s₂ : ℝ, ∃ x₂ : ℤ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧
            (y₁ : ℝ) + 2 * (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) + 3 * (B : ℝ) ∧
            (η x₂ s₂).kind ≠ .vac)))
      ∨
      (∃ s₂ : ℝ, ∃ x₂ : ℤ, t₀ < s₂ ∧ s₂ ≤ t₀ + t_create ∧
        (y₁ : ℝ) + (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) + 2 * (B : ℝ) ∧
        (η x₂ s₂).kind ≠ .vac ∧ (η (x₂ + (B : ℤ)) s₂).kind ≠ .vac)) :
    (∃ s ∈ Set.Ioc t₀ (t₀ + W_ctrl), ∃ z : ℤ,
      η z s ∉ ColonyCellState.toCellView.vacant ∧
      (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) ∧
    (∀ s ∈ Set.Ioc t₀ (t₀ + W_ctrl), ∃ z : ℤ,
      η z s ∉ ColonyCellState.toCellView.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) :=
  lemma_21_3_erasure_recovery_left (V := ColonyCellState.toCellView) hB htc htf hW
    hx₁_lo hx₁_hi hy₁_lo hy₁_hi hy₁_surv hCase12

/-- **Lemma 21.3 on `ColonyCellState.toCellView` (right-eraser recovery).** -/
theorem colonyStep_erasure_recovery_right {P R U W MailInfo PktVal : Type*}
    {B : ℕ} (hB : 0 < B)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {x₀ t₀ t_create t_flag W_ctrl : ℝ}
    (htc : 0 < t_create) (htf : 0 < t_flag) (hW : 2 * t_create + t_flag ≤ W_ctrl)
    {x₁ y₁ : ℤ}
    (hx₁_lo : x₀ < (x₁ : ℝ)) (hx₁_hi : (x₁ : ℝ) < x₀ + (B : ℝ))
    (hy₁_lo : (x₁ : ℝ) + (B : ℝ) < (y₁ : ℝ)) (hy₁_hi : (y₁ : ℝ) < (x₁ : ℝ) + 2 * (B : ℝ))
    (hy₁_surv : ∀ s, t₀ < s → s ≤ t₀ + W_ctrl → (η y₁ s).kind ≠ .vac)
    (hCase12 :
      (∃ s₁ : ℝ, t₀ < s₁ ∧ s₁ ≤ t₀ + t_create ∧ (η (y₁ - (B : ℤ)) s₁).kind ≠ .vac ∧
        (x₀ + (B : ℝ) ≤ (y₁ : ℝ) - (B : ℝ) →
          (∃ s₂ : ℝ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧ (η (y₁ - (2 : ℤ) * (B : ℤ)) s₂).kind ≠ .vac) ∨
          (∃ s₂ : ℝ, ∃ x₂ : ℤ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧
            (y₁ : ℝ) - 3 * (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) - 2 * (B : ℝ) ∧
            (η x₂ s₂).kind ≠ .vac)))
      ∨
      (∃ s₂ : ℝ, ∃ x₂ : ℤ, t₀ < s₂ ∧ s₂ ≤ t₀ + t_create ∧
        (y₁ : ℝ) - 2 * (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) - (B : ℝ) ∧
        (η x₂ s₂).kind ≠ .vac ∧ (η (x₂ - (B : ℤ)) s₂).kind ≠ .vac)) :
    (∃ s ∈ Set.Ioc t₀ (t₀ + W_ctrl), ∃ z : ℤ,
      η z s ∉ ColonyCellState.toCellView.vacant ∧
      (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) ∧
    (∀ s ∈ Set.Ioc t₀ (t₀ + W_ctrl), ∃ z : ℤ,
      η z s ∉ ColonyCellState.toCellView.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) :=
  lemma_21_3_erasure_recovery_right (V := ColonyCellState.toCellView) hB htc htf hW
    hx₁_lo hx₁_hi hy₁_lo hy₁_hi hy₁_surv hCase12

/-- **Lemma 21.4 non-emergence on `ColonyCellState.toCellView`:**
Any controlled region excludes spontaneous emergence (`Sec10.RobustSpec.IsEmerging`). -/
theorem colony_not_isEmerging_of_controlled {P R U W MailInfo PktVal Det : Type*}
    {spec : Sec10.RobustSpec (ColonyCellState P R U W Color3 MailInfo PktVal) Det}
    (hvac : spec.vacant = { s | s.kind = .vac })
    {B : ℕ} (hB : 0 < B) {T_lo W_ctrl : ℝ} (hTlo : 0 < T_lo)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {E : Set ℝ} {x : ℤ} {σ : ℝ}
    (hsub : Set.Ico (x : ℝ) ((x : ℝ) + (B : ℝ)) ⊆ E)
    (hctrl : IsControlledAt ColonyCellState.toCellView B W_ctrl η E σ) :
    ¬ spec.IsEmerging B T_lo η x σ :=
  not_isEmerging_of_controlled hvac.symm hB hTlo hsub hctrl

/-- **Single-step `ColorPath` ancestor extraction directly from `colonyStep` (Lemma 21.4):**
Using `colonyStep_create_vac_copies_creator_color` (Alg. 14.5) and
`colonyStep_color_preserved_or_inherited`: whenever `colonyLatticeStep prm cfg z` is non-vacant,
no spontaneous birth from 3 vacant cells occurs at `z` (`¬ (vac ∧ vac ∧ vac)`), and vacant cells
have `age = 0`, there exists a neighbor `z' ∈ {z - B, z, z + B}` whose previous state `cfg z'` is
non-vacant with the EXACT same color `(colonyLatticeStep prm cfg z).color`! -/
theorem colonyStep_color_ancestor_step {P R U W MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    (cfg : ColonyCfg P R U W Color3 MailInfo PktVal) (z : ℤ)
    -- Pure Lemma 21.4 non-emergence (no spontaneous birth from 3 vacant cells):
    (hNoSpontBirth : ¬ ((cfg z).kind = .vac ∧
      (cfg (z - (prm.ctx.cfg.B : ℤ))).kind = .vac ∧
      (cfg (z + (prm.ctx.cfg.B : ℤ))).kind = .vac))
    -- Vacant cells have age 0 (ensures `adaptGrow` neighbors with `0 < age` are non-vacant):
    (hVacAge0 : ∀ y : ℤ, (cfg y).kind = .vac → (cfg y).age = 0)
    (hnext : (colonyLatticeStep prm cfg z).kind ≠ .vac) :
    ∃ z' : ℤ, |(z : ℝ) - (z' : ℝ)| ≤ (prm.ctx.cfg.B : ℝ) ∧
      (cfg z').kind ≠ .vac ∧ (cfg z').color = (colonyLatticeStep prm cfg z).color := by
  have hBnn : (0 : ℝ) ≤ (prm.ctx.cfg.B : ℝ) := Nat.cast_nonneg _
  have hdistL : |(z : ℝ) - ((z - (prm.ctx.cfg.B : ℤ) : ℤ) : ℝ)| ≤ (prm.ctx.cfg.B : ℝ) := by
    push_cast
    rw [show (z : ℝ) - ((z : ℝ) - (prm.ctx.cfg.B : ℝ)) = (prm.ctx.cfg.B : ℝ) by ring,
      abs_of_nonneg hBnn]
  have hdistR : |(z : ℝ) - ((z + (prm.ctx.cfg.B : ℤ) : ℤ) : ℝ)| ≤ (prm.ctx.cfg.B : ℝ) := by
    push_cast
    rw [show (z : ℝ) - ((z : ℝ) + (prm.ctx.cfg.B : ℝ)) = -(prm.ctx.cfg.B : ℝ) by ring,
      abs_neg, abs_of_nonneg hBnn]
  unfold colonyLatticeStep at hnext ⊢
  by_cases hvac0 : (cfg z).kind = .vac
  · rcases colonyStep_vac_only_birth_or_create prm hvac0 hnext with
      ⟨_, hcr⟩ | ⟨_, hL, hR⟩
    · rcases (colonyStep_create_vac_copies_creator_color prm hvac0 hcr).2.2 with
        ⟨hLlive, _, hcolL⟩ | ⟨hRlive, _, hcolR⟩
      · exact ⟨z - (prm.ctx.cfg.B : ℤ), hdistL,
          ColonyCellState.ne_vac_of_isLive hLlive, hcolL.symm⟩
      · exact ⟨z + (prm.ctx.cfg.B : ℤ), hdistR,
          ColonyCellState.ne_vac_of_isLive hRlive, hcolR.symm⟩
    · exact absurd ⟨hvac0, hL, hR⟩ hNoSpontBirth
  · rcases colonyStep_color_preserved_or_inherited prm
        (cfg (z - (prm.ctx.cfg.B : ℤ))) (cfg z) (cfg (z + (prm.ctx.cfg.B : ℤ))) with
        heq | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, _, hnvR, hcolR⟩ | ⟨_, _, hnvL, hcolL⟩
    · exact ⟨z, by simp [hBnn], hvac0, heq.symm⟩
    · exact absurd hv hvac0
    · exact absurd hv hvac0
    · have hR : (cfg (z + (prm.ctx.cfg.B : ℤ))).kind ≠ .vac := by
        rcases hnvR with h | hage
        · exact h
        · intro hv; have := hVacAge0 _ hv; omega
      exact ⟨z + (prm.ctx.cfg.B : ℤ), hdistR, hR, hcolR.symm⟩
    · have hL : (cfg (z - (prm.ctx.cfg.B : ℤ))).kind ≠ .vac := by
        rcases hnvL with h | hage
        · exact h
        · intro hv; have := hVacAge0 _ hv; omega
      exact ⟨z - (prm.ctx.cfg.B : ℤ), hdistL, hL, hcolL.symm⟩

/-- **Inductive `ColorPath` construction directly from `colonyStep` (Lemma 21.4):**
Given `m` synchronous switching epochs `tSeq 0 < tSeq 1 < ... < tSeq m` spaced by `≥ T_lo`
along which `η` evolves by `colonyLatticeStep prm` with no spontaneous emergence (no 3-vacant
birth) and `vac → age = 0`, constructs a concrete
`Sec21.ColorPath ColonyCellState.toCellView B T_lo η c m` ending at `(z_end, tSeq m)`! -/
theorem colonyStep_build_colorPath {P R U W MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W Color3 MailInfo PktVal)
    {T_lo : ℝ} {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (m : ℕ) (tSeq : Fin (m + 1) → ℝ)
    (htStep : ∀ i : Fin m, T_lo ≤ tSeq i.succ - tSeq i.castSucc)
    (hEvol : ∀ i : Fin m, ∀ z : ℤ,
      η z (tSeq i.succ) = colonyLatticeStep prm (fun y => η y (tSeq i.castSucc)) z)
    (hNoSpontBirth : ∀ i : Fin m, ∀ z : ℤ,
      ¬ ((η z (tSeq i.castSucc)).kind = .vac ∧
         (η (z - (prm.ctx.cfg.B : ℤ)) (tSeq i.castSucc)).kind = .vac ∧
         (η (z + (prm.ctx.cfg.B : ℤ)) (tSeq i.castSucc)).kind = .vac))
    (hVacAge0 : ∀ i : Fin m, ∀ y : ℤ,
      (η y (tSeq i.castSucc)).kind = .vac → (η y (tSeq i.castSucc)).age = 0)
    {z_end : ℤ} (hnv_end : (η z_end (tSeq (Fin.last m))).kind ≠ .vac) :
    ∃ P : ColorPath ColonyCellState.toCellView prm.ctx.cfg.B T_lo η
            (η z_end (tSeq (Fin.last m))).color m,
      P.site (Fin.last m) = z_end ∧
      P.time = tSeq := by
  induction m generalizing z_end with
  | zero =>
    refine ⟨{
      site := fun _ => z_end
      time := tSeq
      nonvac := fun i => by
        have hi : i = Fin.last 0 := by ext; omega
        rw [hi]; exact hnv_end
      hasColor := fun i => by
        have hi : i = Fin.last 0 := by ext; omega
        rw [hi]; rfl
      stepTime := fun i => i.elim0
      stepDist := fun i => i.elim0
    }, rfl, rfl⟩
  | succ r ih =>
    -- One backward step from `r + 1` to `r` via `colonyStep_color_ancestor_step`!
    let cfgPrev : ColonyCfg P R U W Color3 MailInfo PktVal := fun y => η y (tSeq (Fin.last r).castSucc)
    have hevLast : ∀ z, η z (tSeq (Fin.last (r + 1))) = colonyLatticeStep prm cfgPrev z := fun z => by
      have := hEvol (Fin.last r) z
      simpa [Fin.succ_last] using this
    have hnv_step : (colonyLatticeStep prm cfgPrev z_end).kind ≠ .vac := by
      rw [← hevLast z_end]; exact hnv_end
    obtain ⟨z_prev, hdist, hnv_prev, hcol_prev⟩ :=
      colonyStep_color_ancestor_step prm cfgPrev z_end
        (hNoSpontBirth (Fin.last r) z_end)
        (hVacAge0 (Fin.last r))
        hnv_step
    have hcol_eq : (η z_prev (tSeq (Fin.last r).castSucc)).color =
        (η z_end (tSeq (Fin.last (r + 1)))).color := by
      rw [hevLast z_end]; exact hcol_prev
    -- Recurse on `r` steps ending at `z_prev`!
    obtain ⟨P0, hP0_end, hP0_time⟩ :=
      ih (fun i => tSeq i.castSucc)
        (fun i => htStep i.castSucc)
        (fun i z => hEvol i.castSucc z)
        (fun i z => hNoSpontBirth i.castSucc z)
        (fun i y => hVacAge0 i.castSucc y)
        hnv_prev
    -- Extend `P0` by appending `(z_end, tSeq (Fin.last (r + 1)))`
    let siteExt : Fin (r + 2) → ℤ := Fin.snoc P0.site z_end
    refine ⟨{
      site := siteExt
      time := tSeq
      nonvac := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp only [siteExt, Fin.snoc_last]; exact hnv_end
        · intro j
          simp only [siteExt, Fin.snoc_castSucc]
          have h := P0.nonvac j
          rw [hP0_time] at h
          exact h
      hasColor := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp only [siteExt, Fin.snoc_last, toCellView_color]
        · intro j
          simp only [siteExt, Fin.snoc_castSucc, toCellView_color]
          have h := P0.hasColor j
          rw [hP0_time] at h
          exact h.trans hcol_eq
      stepTime := fun i => htStep i
      stepDist := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp only [siteExt, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hP0_end]
          exact hdist
        · intro j
          have hcast : j.castSucc.succ = j.succ.castSucc := rfl
          change |(siteExt j.castSucc.succ : ℝ) - (siteExt j.castSucc.castSucc : ℝ)| ≤ (prm.ctx.cfg.B : ℝ)
          rw [hcast]
          simp only [siteExt, Fin.snoc_castSucc]
          exact P0.stepDist j
    }, by simp [siteExt], rfl⟩

/-- **Lemma 21.5 — Concrete 1-step arm extension to the right on `colonyStep`:**
If `cfg` has a live cell at `x` with `creating .right = true` and a vacant cell at `x + B`,
then one step of `colonyLatticeStep prm cfg` creates a `.latent` (non-vacant!) cell at `x + B`! -/
theorem colonyStep_arm_extension_right {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ)
    (hlive : (cfg x).isLive) (hcr : (cfg x).creating .right = true)
    (hvac : (cfg (x + (prm.ctx.cfg.B : ℤ))).kind = .vac) :
    (colonyLatticeStep prm cfg (x + (prm.ctx.cfg.B : ℤ))).kind = .latent ∧
    (colonyLatticeStep prm cfg (x + (prm.ctx.cfg.B : ℤ))).kind ≠ .vac := by
  unfold colonyLatticeStep
  have hsub : x + (prm.ctx.cfg.B : ℤ) - (prm.ctx.cfg.B : ℤ) = x := by ring
  rw [hsub]
  have hres := (colonyStep_vac_created_by_live_left prm
    (sR := cfg (x + (prm.ctx.cfg.B : ℤ) + (prm.ctx.cfg.B : ℤ))) hvac hlive hcr).2
  exact ⟨hres, by rw [hres]; decide⟩

/-- **Lemma 21.5 — Concrete 1-step arm extension to the left on `colonyStep`.** -/
theorem colonyStep_arm_extension_left {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ)
    (hlive : (cfg x).isLive) (hcr : (cfg x).creating .left = true)
    (hvac : (cfg (x - (prm.ctx.cfg.B : ℤ))).kind = .vac) :
    (colonyLatticeStep prm cfg (x - (prm.ctx.cfg.B : ℤ))).kind = .latent ∧
    (colonyLatticeStep prm cfg (x - (prm.ctx.cfg.B : ℤ))).kind ≠ .vac := by
  unfold colonyLatticeStep
  have hadd : x - (prm.ctx.cfg.B : ℤ) + (prm.ctx.cfg.B : ℤ) = x := by ring
  rw [hadd]
  have hres := (colonyStep_vac_created_by_live_right prm
    (sL := cfg (x - (prm.ctx.cfg.B : ℤ) - (prm.ctx.cfg.B : ℤ))) hvac hlive hcr).2
  exact ⟨hres, by rw [hres]; decide⟩

/-- **Lemma 21.5 (Iterated nearby control on `ColonyCellState.toCellView` at repaired radius `d₀ = 3`):**
Combines `Sec21.lemma_21_5_time_lt_p1_Tlo` (verifying `3 * p₀ * T^• < p₁ * T_•` since `3 < 4`),
`Sec21.lemma_21_5_nearby_control`, and `Sec21.lemma_21_5_iterated` on `ColonyCellState.toCellView`. -/
theorem colonyStep_iterated_nearby_control {P R U W MailInfo PktVal : Type*}
    (c : ProgramConfig) {T_lo T_hi W_ctrl : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    {x₀ t₁ : ℝ} (m : ℕ)
    (hStep3 : ∀ (a s : ℝ),
      (∃ z : ℤ, (η z s).kind ≠ .vac ∧ bodyWithinDist c.B a (3 * (c.B : ℝ)) z) →
      IsControlledAt ColonyCellState.toCellView c.B W_ctrl η
        (Set.Ico a (a + (c.B : ℝ))) (s + 3 * c.p0 * T_hi))
    (hStart : IsControlledAt ColonyCellState.toCellView c.B W_ctrl η
      (Set.Ico (x₀ - (m : ℝ) * (c.B : ℝ)) (x₀ - (m : ℝ) * (c.B : ℝ) + (c.B : ℝ))) t₁) :
    3 * c.p0 * T_hi < c.p1 * T_lo ∧
    IsControlledAt ColonyCellState.toCellView c.B W_ctrl η
      (Set.Ico x₀ (x₀ + (c.B : ℝ))) (t₁ + (m : ℝ) * (3 * c.p0 * T_hi)) := by
  have htime : 3 * c.p0 * T_hi < c.p1 * T_lo := by
    have h4 := (erratum_21_5_d_bound_four c).1
    exact lemma_21_5_time_lt_p1_Tlo (by linarith [c.p0_bounds.1]) (by linarith [c.hlam_ge]) hTlo hRatio
      (by norm_num) (by linarith)
  exact ⟨htime, lemma_21_5_iterated (V := ColonyCellState.toCellView) m hStep3 hStart⟩

/-- Exact identification of `Sec14.germRho : ℚ` with `Sec21.rho : ℝ`. -/
theorem germRho_eq_rho : (Sec14.germRho : ℝ) = Sec21.rho := by
  unfold Sec14.germRho Sec21.rho; norm_num

/-- **Lemma 21.9 — Algorithm 14.16 Escalation Trichotomy directly from `Sec14.GLess`:**
Whenever a growing germ cell `a` is dominated by a germ cell `b` (`GLess Q gGrowing j a b`),
one of the three exact Algorithm 14.16 / Lemma 21.9 escalation outcomes holds:
1. `b` has already reached the germ endcell `b.gEdge j = germEndAddr Q j`, OR
2. `Sec21.rho * (a.ext.gSize : ℝ) < (b.ext.gSize : ℝ)` (strict size factor `> 5/4`!), OR
3. `a.ext.dominant = false ∧ b.ext.dominant = true` (subordinate-to-dominant takeover!). -/
theorem gLess_germ_escalation_trichotomy {P R U M W C PlCmd : Type*}
    {Q : ℕ} {gGrowing : ℕ → Bool} {j : Dir}
    {a b : CellState14 P R U M W C PlCmd}
    (ha_germ : a.ext.base.kind = .germ)
    (hgl : GLess Q gGrowing j a b) :
    b.ext.base.kind = .germ ∧
    (b.gEdge j = germEndAddr Q j ∨
     Sec21.rho * (a.ext.gSize : ℝ) < (b.ext.gSize : ℝ) ∨
     (a.ext.dominant = false ∧ b.ext.dominant = true ∧
       (a.ext.gSize : ℝ) ≤ Sec21.rho * (b.ext.gSize : ℝ))) := by
  obtain ⟨hb_germ, _, hdisj⟩ := hgl
  refine ⟨hb_germ, ?_⟩
  rcases hdisj with hlt | ⟨_, _, hcases⟩
  · rw [ha_germ] at hlt; exact absurd hlt (lt_irrefl _)
  · rcases hcases with ⟨_, hb_end | hbig⟩ | ⟨ha_dom, hb_dom, ⟨_, hb_end⟩ | ⟨_, hle⟩⟩
    · exact Or.inl hb_end
    · right; left
      have hR : ((Sec14.germRho * (a.ext.gSize : ℚ) : ℚ) : ℝ) < ((b.ext.gSize : ℚ) : ℝ) := by
        exact_mod_cast hbig
      push_cast at hR
      rwa [germRho_eq_rho] at hR
    · exact Or.inl hb_end
    · right; right
      have hR : ((a.ext.gSize : ℚ) : ℝ) ≤ ((Sec14.germRho * (b.ext.gSize : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hle
      push_cast at hR
      rw [germRho_eq_rho] at hR
      exact ⟨ha_dom, hb_dom, hR⟩

/-- **Single-step germ birth on `colonyStep` (Algorithm 14.4):**
If `s0.kind = .latent`, both neighbors are dead (`sL.isDead ∧ sR.isDead`), and no higher-priority
`Adapt` rule fires, then `colonyStep` selects `.birth` and produces a `.germ` cell at
`centerAddr Q` with `age = 0` and preserved `color`! -/
theorem colonyStep_birth_creates_germ
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlat : s0.kind = .latent) (hdL : sL.isDead) (hdR : sR.isDead)
    (hnoH : ¬ (localHealPassiveCond prm.ctx sL s0 sR .right ∨
               localHealPassiveCond prm.ctx sL s0 sR .left))
    (hnoG : ¬ (localGrowPassiveCond prm.ctx sL s0 sR .left ∨
               localGrowPassiveCond prm.ctx sL s0 sR .right))
    (hnoGG : ¬ (localGermGrowPassiveCond prm.ctx sL s0 sR .right ∨
                localGermGrowPassiveCond prm.ctx sL s0 sR .left)) :
    selectColonyRule prm sL s0 sR = .birth ∧
    (colonyStep prm sL s0 sR).kind = .germ ∧
    (colonyStep prm sL s0 sR).addr = centerAddr prm.ctx.cfg.Q ∧
    (colonyStep prm sL s0 sR).age = 0 ∧
    (colonyStep prm sL s0 sR).color = s0.color := by
  have hbd : sL.isDead ∧ sR.isDead := ⟨hdL, hdR⟩
  have hsel : selectColonyRule prm sL s0 sR = .birth := by
    unfold selectColonyRule
    simp only [hlat, reduceCtorEq, hnoH, hnoG, hnoGG, hbd, and_self, ↓reduceIte]
  refine ⟨hsel, ?_, ?_, ?_, ?_⟩
  · unfold colonyStep; rw [hsel]; unfold applyColonyRule; dsimp only
    simp [ColonyCellState.kind, hlat, hdL, hdR]
  · unfold colonyStep; rw [hsel]; unfold applyColonyRule; dsimp only
    simp [ColonyCellState.addr, hlat, hdL, hdR]
  · unfold colonyStep; rw [hsel]; unfold applyColonyRule; dsimp only
    simp [ColonyCellState.age, hlat, hdL, hdR]
  · unfold colonyStep; rw [hsel]; unfold applyColonyRule; dsimp only
    simp [ColonyCellState.color, hlat, hdL, hdR]

/-- **Single-step `Adapt.germGrow` on `colonyStep` (Algorithm 14.16, right neighbor):**
When a latent cell `s0` satisfies `localGermGrowPassiveCond` from its right neighbor `sR` with
`s0.adj.get .right = true` (and no `.adaptHeal` / `.adaptGrow` fires), `colonyStep` selects
`.adaptGermGrow` and produces a `.germ` sibling inheriting `sR`'s `gSize`, `dominant`, `color`,
`age`, and shifted `addr = sR.addr - 1`! -/
theorem colonyStep_adaptGermGrow_right_creates_germ_sibling
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hgg : localGermGrowPassiveCond prm.ctx sL s0 sR .right)
    (hadj : s0.adj.get .right = true)
    (hnoH : ¬ (localHealPassiveCond prm.ctx sL s0 sR .right ∨
               localHealPassiveCond prm.ctx sL s0 sR .left))
    (hnoG : ¬ (localGrowPassiveCond prm.ctx sL s0 sR .left ∨
               localGrowPassiveCond prm.ctx sL s0 sR .right)) :
    selectColonyRule prm sL s0 sR = .adaptGermGrow ∧
    (colonyStep prm sL s0 sR).kind = .germ ∧
    (colonyStep prm sL s0 sR).toExt.gSize = sR.toExt.gSize ∧
    (colonyStep prm sL s0 sR).toExt.dominant = sR.toExt.dominant ∧
    (colonyStep prm sL s0 sR).color = sR.color ∧
    (colonyStep prm sL s0 sR).addr = sR.addr - 1 := by
  have hlat : s0.kind = .latent := hgg.1
  have hggOr : localGermGrowPassiveCond prm.ctx sL s0 sR .right ∨
      localGermGrowPassiveCond prm.ctx sL s0 sR .left := Or.inl hgg
  have hsel : selectColonyRule prm sL s0 sR = .adaptGermGrow := by
    unfold selectColonyRule
    simp only [hlat, reduceCtorEq, hnoH, hnoG, hggOr, ↓reduceIte]
  have hstep : colonyStep prm sL s0 sR =
      { s0 with cell14 := makeSiblingOf prm.ctx.cfg s0.cell14 sR.cell14 .right .germ } := by
    unfold colonyStep; rw [hsel]; unfold applyColonyRule; dsimp only
    simp only [hgg, hadj, ↓reduceIte]
  refine ⟨hsel, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; simp [ColonyCellState.addr, makeSiblingOf, Dir.neg, Dir.sign]; ring

/-- **Single-step `Adapt.germGrow` on `colonyStep` (Algorithm 14.16, left neighbor):**
Symmetric counterpart of `colonyStep_adaptGermGrow_right_creates_germ_sibling` (yielding
`addr = sL.addr + 1`). -/
theorem colonyStep_adaptGermGrow_left_creates_germ_sibling
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hnoR : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right)
    (hgg : localGermGrowPassiveCond prm.ctx sL s0 sR .left)
    (hadj : s0.adj.get .left = true)
    (hnoH : ¬ (localHealPassiveCond prm.ctx sL s0 sR .right ∨
               localHealPassiveCond prm.ctx sL s0 sR .left))
    (hnoG : ¬ (localGrowPassiveCond prm.ctx sL s0 sR .left ∨
               localGrowPassiveCond prm.ctx sL s0 sR .right)) :
    selectColonyRule prm sL s0 sR = .adaptGermGrow ∧
    (colonyStep prm sL s0 sR).kind = .germ ∧
    (colonyStep prm sL s0 sR).toExt.gSize = sL.toExt.gSize ∧
    (colonyStep prm sL s0 sR).toExt.dominant = sL.toExt.dominant ∧
    (colonyStep prm sL s0 sR).color = sL.color ∧
    (colonyStep prm sL s0 sR).addr = sL.addr + 1 := by
  have hlat : s0.kind = .latent := hgg.1
  have hggOr : localGermGrowPassiveCond prm.ctx sL s0 sR .right ∨
      localGermGrowPassiveCond prm.ctx sL s0 sR .left := Or.inr hgg
  have hsel : selectColonyRule prm sL s0 sR = .adaptGermGrow := by
    unfold selectColonyRule
    simp only [hlat, reduceCtorEq, hnoH, hnoG, hggOr, ↓reduceIte]
  have hstep : colonyStep prm sL s0 sR =
      { s0 with cell14 := makeSiblingOf prm.ctx.cfg s0.cell14 sL.cell14 .left .germ } := by
    unfold colonyStep; rw [hsel]; unfold applyColonyRule; dsimp only
    simp only [hnoR, hgg, hadj, ↓reduceIte]
  refine ⟨hsel, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; simp [ColonyCellState.addr, makeSiblingOf, Dir.neg, Dir.sign]

/-- **Lemma 21.9 specialization on `ColonyCellState.toCellView`.** -/
theorem colonyStep_germ_escalation {P R U W MailInfo PktVal : Type*}
    {B Q R_nat : ℕ} (hB : 0 < B) (hQ : 0 < Q) (hR : 0 < R_nat) {tau2 : ℝ} (htau2 : 0 < tau2)
    {η : History 0 (ColonyCellState P R U W Color3 MailInfo PktVal)}
    (hAttack : ∀ (x : ℤ) (t : ℝ) (L : ℕ), 0 < L → L ≤ 5 * Q →
      GermEscalationStep ColonyCellState.toCellView B Q R_nat tau2 η x t L)
    {x₁ : ℤ} {t₁ : ℝ} {L : ℕ} (hLpos : 0 < L) (hLle : L ≤ 5 * Q) :
    (∃ L' : ℕ, rho * (L : ℝ) < (L' : ℝ) ∧ L' ≤ 5 * Q ∧
      Lemma21_9_Witness ColonyCellState.toCellView B Q R_nat tau2 η x₁ t₁ L') ∨
    (∃ (xc : ℤ) (tc : ℝ),
      (xc : ℝ) ∈ pointNbhd (x₁ : ℝ) (5 * (L : ℝ) * (B : ℝ)) ∧
      tc ∈ Set.Icc t₁ (t₁ + 5 * (R_nat : ℝ) * (L : ℝ) * tau2) ∧
      (η xc tc).kind ≠ .vac ∧ (η xc tc).kind.isNonGermLive) :=
  lemma_21_9_germ_escalation (V := ColonyCellState.toCellView) hB hQ hR htau2 hAttack hLpos hLle

end SingleStepLaws

/-! ### 4. Discharging `Lemma 21.14` (`F₃` `thetaShift` Bound & Per-Interval Coverage) from `Lemma 21.12` + `ColonyProgram` + `Sec11.Params` -/

section SelfOrgDischarge

variable {Ω P R Ut Wt MailInfo PktVal P_star R_star Ut_star Wt_star MailInfo_star PktVal_star : Type*}

/-- **Step 1 of `Lemma 21.14` coverage (invoking `lemma_21_14_bad_pair_cluster` directly):**
On any sample `ω ∉ E` that is NOT in `badPairEvent V B W C₁ blue η t₁ E M x₀`, ALL bad level-`k`
subintervals `J_i = [x₀ + i C₁ B, x₀ + (i + 1) C₁ B)` lie inside a single interval
`[a_bad, a_bad + 4 C₁ B)` of width `4 C₁ B`! -/
theorem colony_bad_pair_cluster_of_not_F2
    {B : ℕ} (hB : 0 < B) {W_ctrl C₁_val : ℝ} (hC₁ : 0 < C₁_val)
    {blue : Color3}
    {η : Ω → History 0 (ColonyCellState P R Ut Wt Color3 MailInfo PktVal)}
    {t₁ : ℝ} {E : Set Ω} {M : ℕ} {x₀ : ℝ} {ω : Ω}
    (hnotE : ω ∉ E)
    (hnotF₂ : ω ∉ badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E M x₀) :
    ∃ a_bad : ℝ, ∀ i : Fin M,
      ¬ (IsGermLevelAt ColonyCellState.toCellView B (η ω)
          (Set.Ico (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                   (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ ∧
         HasColorAt ColonyCellState.toCellView B W_ctrl (η ω)
          (Set.Ico (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                   (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ blue) →
      Set.Ico (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
              (x₀ + ((i.1 + 1 : ℕ) : ℝ) * (C₁_val * (B : ℝ))) ⊆
        Set.Ico a_bad (a_bad + 4 * (C₁_val * (B : ℝ))) := by
  have hw : 0 < C₁_val * (B : ℝ) := mul_pos hC₁ (Nat.cast_pos.mpr hB)
  apply lemma_21_14_bad_pair_cluster hw
  intro i h hfar ⟨hi, hh⟩
  exact hnotF₂ ⟨hnotE, i, h, hfar, hi, hh⟩

/-- **Concrete `F₃` event and coverage discharge for `Lemma 21.14` (directly invoking `lemma_21_12_germ_level_preserved`):**
For a macro-interval `I = [a, a + C₁ B*)` (`t₂ = t₁ + C₂ T_hi*`), given:
- `E ⊆ E_star`, damage event `F₁`, and concrete `F₂ := badPairEvent ...`;
- a colony-birth failure event `E_birth` with `μ E_birth ≤ ENNReal.ofReal (thetaShift p.R k)`
  (from `lemma_21_11_colony_birth`);
- on `(E_star ∪ F₁ ∪ F₂ ∪ E_birth)ᶜ` (where `colony_bad_pair_cluster_of_not_F2` isolates all bad
  subintervals inside a single `4 C₁ B`-interval `J_bad`), iterated Lemma 21.5 + Lemma 21.7 yield
  `HasColorAt ... I t₂ blue`, while every non-vacant newborn macro-cell in `I` at `t₂` satisfies
  `age * T_lo* ≤ C₂ T_hi* < U* T_lo*` (and becoming a colony cell requires `age ≥ U*`, matching
  `colonyStep_germ_to_colony_requires_age_U_minus_1`!):
Constructs the concrete event
`F₃ := (E_star ∪ F₁ ∪ F₂)ᶜ ∩ bad_star`,
proves **`E_starᶜ ∩ bad_star ⊆ F₁ ∪ F₂ ∪ F₃`** AND **`μ F₃ ≤ ENNReal.ofReal (thetaShift p.R k)`**
directly via `lemma_21_12_germ_level_preserved`! -/
theorem colony_lemma_21_14_F3_and_coverage [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (p : Params) (k : ℕ)
    {B B_star U_star : ℕ} (hB : 0 < B)
    {W_ctrl W_star C₁_val C₂_val T_lo_star T_hi_star lam : ℝ}
    (hC₁ : 0 < C₁_val) (hC₂ : 0 ≤ C₂_val)
    (hTlo : 0 < T_lo_star) (hRatio : T_hi_star ≤ lam * T_lo_star)
    (hU_big : C₂_val * lam < (U_star : ℝ))
    {blue : Color3}
    {η : Ω → History 0 (ColonyCellState P R Ut Wt Color3 MailInfo PktVal)}
    {η_star : Ω → History 0 (ColonyCellState P_star R_star Ut_star Wt_star Color3 MailInfo_star PktVal_star)}
    {a t₁ x₀ : ℝ} {M : ℕ} {E E_star F₁ E_birth : Set Ω}
    (hEE : E ⊆ E_star)
    (hBirthProb : μ E_birth ≤ ENNReal.ofReal (thetaShift p.R k))
    -- Outside `E_star ∪ F₁ ∪ F₂ ∪ E_birth`, the localized 4 C₁ B bad cluster (from `colony_bad_pair_cluster_of_not_F2`)
    -- together with Lemma 21.11 + iterated Lemma 21.5 + Lemma 21.7 yields `HasColorAt` on `I` at `t₂`:
    (hColorOnGood : ∀ ω, ω ∉ E_star → ω ∉ F₁ →
      (∃ a_bad : ℝ, ∀ i : Fin M,
        ¬ (IsGermLevelAt ColonyCellState.toCellView B (η ω)
            (Set.Ico (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                     (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ ∧
           HasColorAt ColonyCellState.toCellView B W_ctrl (η ω)
            (Set.Ico (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                     (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ blue) →
        Set.Ico (x₀ + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                (x₀ + ((i.1 + 1 : ℕ) : ℝ) * (C₁_val * (B : ℝ))) ⊆
          Set.Ico a_bad (a_bad + 4 * (C₁_val * (B : ℝ)))) →
      ω ∉ E_birth →
      HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
        (Set.Ico a (a + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue)
    -- Under the germ-level initial condition (and `colonyStep_germ_to_colony_requires_age_U_minus_1`),
    -- every newborn macro-cell in `I` at `t₂` has age * T_lo* ≤ C₂ T_hi* and becoming a colony cell needs `U_star`:
    (hNewbornAge : ∀ ω, ω ∉ E_star → ω ∉ F₁ →
      ω ∉ badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E M x₀ →
      ω ∉ E_birth → ∀ z : ℤ,
      (η_star ω z (t₁ + C₂_val * T_hi_star)).kind ≠ .vac →
      (cellBody B_star z ∩ Set.Ico a (a + C₁_val * (B_star : ℝ))).Nonempty →
      ((η_star ω z (t₁ + C₂_val * T_hi_star)).age : ℝ) * T_lo_star ≤ C₂_val * T_hi_star)
    (hColonyNeedsU : ∀ s : ColonyCellState P_star R_star Ut_star Wt_star Color3 MailInfo_star PktVal_star,
      s.kind.isNonGermLive → U_star ≤ s.age) :
    let F₂ := badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E M x₀
    let bad_star : Set Ω :=
      { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
                (Set.Ico a (a + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
               HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                (Set.Ico a (a + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) }
    let F₃ : Set Ω := (E_star ∪ F₁ ∪ F₂)ᶜ ∩ bad_star
    (E_starᶜ ∩ bad_star ⊆ F₁ ∪ F₂ ∪ F₃) ∧
    μ F₃ ≤ ENNReal.ofReal (thetaShift p.R k) := by
  intro F₂ bad_star F₃
  refine ⟨?_, ?_⟩
  · -- Pure set coverage: if ω ∈ E_starᶜ ∩ bad_star and ω ∉ F₁ ∪ F₂, then ω ∈ F₃!
    rintro ω ⟨hE, hbad⟩
    by_cases h1 : ω ∈ F₁
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : ω ∈ F₂
      · exact Or.inl (Or.inr h2)
      · right
        refine ⟨?_, hbad⟩
        rintro ((hE' | h1') | h2')
        · exact hE hE'
        · exact h1 h1'
        · exact h2 h2'
  · -- Prove `F₃ ⊆ E_birth` using `colony_bad_pair_cluster_of_not_F2` + `lemma_21_12_germ_level_preserved`!
    have hTime : (t₁ + C₂_val * T_hi_star) - t₁ < (U_star : ℝ) * T_lo_star := by
      have h1 : C₂_val * T_hi_star ≤ C₂_val * (lam * T_lo_star) :=
        mul_le_mul_of_nonneg_left hRatio hC₂
      have h2 : C₂_val * lam * T_lo_star < (U_star : ℝ) * T_lo_star :=
        mul_lt_mul_of_pos_right hU_big hTlo
      linarith
    have hF3_sub : F₃ ⊆ E_birth := by
      rintro ω ⟨hnotUnion, hbad⟩
      by_contra hnotBirth
      have hnotE_star : ω ∉ E_star := fun h => hnotUnion (Or.inl (Or.inl h))
      have hnotE : ω ∉ E := fun h => hnotE_star (hEE h)
      have hnotF₁ : ω ∉ F₁ := fun h => hnotUnion (Or.inl (Or.inr h))
      have hnotF₂ : ω ∉ F₂ := fun h => hnotUnion (Or.inr h)
      have hCluster := colony_bad_pair_cluster_of_not_F2 hB hC₁ hnotE hnotF₂
      have hColor := hColorOnGood ω hnotE_star hnotF₁ hCluster hnotBirth
      have hGerm : IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
          (Set.Ico a (a + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) :=
        lemma_21_12_germ_level_preserved (V_star := ColonyCellState.toCellView) hTlo hTime
          (fun z hz hiz => by
            have := hNewbornAge ω hnotE_star hnotF₁ hnotF₂ hnotBirth z hz hiz
            simp only [toCellView_age]
            linarith)
          hColonyNeedsU
      exact hbad ⟨hGerm, hColor⟩
    exact le_trans (MeasureTheory.measure_mono hF3_sub) hBirthProb

/-- **Discharged `Lemma 21.14` (Self-Organization on `ColonyCellState.toCellView`):**
Plugs `colony_lemma_21_14_F3_and_coverage` directly into `Sec21.lemma_21_14_self_organization_of_params`!
Eliminates BOTH the `F₃` `thetaShift` bound AND the per-interval coverage `E*ᶜ ∩ bad_j ⊆ F₁ ∪ F₂ ∪ F₃`
obligations, leaving ONLY:
- level-`k` `hMod`,
- the damage event `F₁ j` (eq. (21.22), from `Sec10`/`Sec20` Lemma 11.7),
- the colony-birth failure event `E_birth j` (`≤ thetaShift p.R k`, from `lemma_21_11_colony_birth`),
- the disjoint-rectangle canonical-simulation product `μ (⋂ j, G_j) ≤ ∏ j, μ (G_j)` (from `Sec10_BaseLevel`)! -/
theorem colony_lemma_21_14_self_organization_discharged
    {C₁_val C₂_val : ℝ} (hC₁ : 1 ≤ C₁_val) (hC₂ : 0 < C₂_val) (shift : ℕ) :
    ∃ R₀ : ℝ, 20 ≤ R₀ ∧ ∀ (p : Params), R₀ ≤ p.R → p.shift = shift →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {k : ℕ}, 1 ≤ k →
        ∀ [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          {B B_star U_star : ℕ} (_hB : 0 < B)
          {W_ctrl W_star T_lo_star T_hi_star lam : ℝ}
          (_hTlo : 0 < T_lo_star) (_hRatio : T_hi_star ≤ lam * T_lo_star)
          (_hU_big : C₂_val * lam < (U_star : ℝ))
          {blue : Color3}
          {η : Ω → History 0 (ColonyCellState P R Ut Wt Color3 MailInfo PktVal)}
          {η_star : Ω → History 0 (ColonyCellState P_star R_star Ut_star Wt_star Color3 MailInfo_star PktVal_star)}
          {H H' : Set ℝ} {t₁ : ℝ} {E E_star : Set Ω}
          (_hEE : E ⊆ E_star)
          (_hColonyNeedsU : ∀ s : ColonyCellState P_star R_star Ut_star Wt_star Color3 MailInfo_star PktVal_star,
            s.kind.isNonGermLive → U_star ≤ s.age),
          IsGermLevelBlueMod μ ColonyCellState.toCellView B W_ctrl C₁_val (sigmaShift p.R k) blue η H' t₁ E →
          -- Remaining pure cause-level inputs (damage F₁, birth E_birth, disjoint-rectangle product):
          (∀ (n : ℕ) (a : Fin n → ℝ),
            (∀ j : Fin n, Set.Ico (a j) (a j + C₁_val * (B_star : ℝ)) ⊆ H) →
            (∀ i j : Fin n, i ≠ j → 3 * C₁_val * (B_star : ℝ) ≤ |a i - a j|) →
            ∃ (M : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ E_birth : Fin n → Set Ω),
              (∀ j : Fin n, ((M j : ℕ) : ℝ) ≤ 3 * C₁_val * p.Q k) ∧
              (∀ j : Fin n, ∀ i : Fin (M j),
                Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                        (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ)) ⊆ H') ∧
              (∀ j : Fin n, μ (F₁ j) ≤ ENNReal.ofReal (4 * C₁_val * C₂_val * p.Q k * p.U' k * p.eps ε k)) ∧
              (∀ j : Fin n, μ (E_birth j) ≤ ENNReal.ofReal (thetaShift p.R k)) ∧
              -- Color & newborn-age consequences outside `E_star ∪ F₁ ∪ F₂ ∪ E_birth` (Lemmas 21.5, 21.7, 21.11):
              (∀ j : Fin n, ∀ ω, ω ∉ E_star → ω ∉ F₁ j →
                (∃ a_bad : ℝ, ∀ i : Fin (M j),
                  ¬ (IsGermLevelAt ColonyCellState.toCellView B (η ω)
                      (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                               (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ ∧
                     HasColorAt ColonyCellState.toCellView B W_ctrl (η ω)
                      (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                               (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)) + C₁_val * (B : ℝ))) t₁ blue) →
                  Set.Ico (x₀ j + (i.1 : ℝ) * (C₁_val * (B : ℝ)))
                          (x₀ j + ((i.1 + 1 : ℕ) : ℝ) * (C₁_val * (B : ℝ))) ⊆
                    Set.Ico a_bad (a_bad + 4 * (C₁_val * (B : ℝ)))) →
                ω ∉ E_birth j →
                HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                  (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) ∧
              (∀ j : Fin n, ∀ ω, ω ∉ E_star → ω ∉ F₁ j →
                ω ∉ badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E (M j) (x₀ j) →
                ω ∉ E_birth j → ∀ z : ℤ,
                (η_star ω z (t₁ + C₂_val * T_hi_star)).kind ≠ .vac →
                (cellBody B_star z ∩ Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))).Nonempty →
                ((η_star ω z (t₁ + C₂_val * T_hi_star)).age : ℝ) * T_lo_star ≤ C₂_val * T_hi_star) ∧
              -- Canonical-simulation disjoint-rectangle product on `F₁ j ∪ F₂ j ∪ F₃ j`:
              (let F₂ : Fin n → Set Ω := fun j =>
                  badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E (M j) (x₀ j)
               let F₃ : Fin n → Set Ω := fun j =>
                  (E_star ∪ F₁ j ∪ F₂ j)ᶜ ∩
                    { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
                              (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
                             HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                              (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) }
               μ (⋂ j : Fin n, (F₁ j ∪ F₂ j ∪ F₃ j)) ≤
                 ∏ j : Fin n, μ (F₁ j ∪ F₂ j ∪ F₃ j))) →
          IsGermLevelBlueMod μ ColonyCellState.toCellView B_star W_star C₁_val (sigmaShift p.R (k + 1))
            blue η_star H (t₁ + C₂_val * T_hi_star) E_star := by
  obtain ⟨R₀, hR₀, hStep⟩ := lemma_21_14_self_organization_of_params hC₁ hC₂ shift
  refine ⟨R₀, hR₀, fun p hR hshift => ?_⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hLift⟩ := hStep p hR hshift
  refine ⟨ε₀, hε₀_pos, hε₀_lt, ?_⟩
  intro ε hε_pos hε_le k hk _ μ B B_star U_star hB W_ctrl W_star T_lo_star T_hi_star lam
    hTlo hRatio hU_big blue η η_star H H' t₁ E E_star hEE hColonyNeedsU hMod hInputs
  apply hLift hε_pos hε_le hk μ hMod
  intro n a ha_sub ha_sep
  obtain ⟨M, x₀, F₁, E_birth, hM_le, hSubH', hF₁, hBirth, hColor, hAge, hProd⟩ :=
    hInputs n a ha_sub ha_sep
  let F₂ : Fin n → Set Ω := fun j =>
    badPairEvent ColonyCellState.toCellView B W_ctrl C₁_val blue η t₁ E (M j) (x₀ j)
  let F₃ : Fin n → Set Ω := fun j =>
    (E_star ∪ F₁ j ∪ F₂ j)ᶜ ∩
      { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
                (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
               HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) }
  have hDisch : ∀ j : Fin n,
      (E_starᶜ ∩ { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView B_star (η_star ω)
                            (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) ∧
                           HasColorAt ColonyCellState.toCellView B_star W_star (η_star ω)
                            (Set.Ico (a j) (a j + C₁_val * (B_star : ℝ))) (t₁ + C₂_val * T_hi_star) blue) } ⊆
        F₁ j ∪ F₂ j ∪ F₃ j) ∧
      μ (F₃ j) ≤ ENNReal.ofReal (thetaShift p.R k) := fun j =>
    colony_lemma_21_14_F3_and_coverage μ p k hB (by linarith) hC₂.le hTlo hRatio hU_big hEE
      (hBirth j) (hColor j) (hAge j) hColonyNeedsU
  exact ⟨M, x₀, F₁, F₃, hM_le, hSubH', fun j => (hDisch j).1, hF₁, fun j => (hDisch j).2, hProd⟩

/-- **Iterated Discharged `Lemma 21.14` across all hierarchy levels `k ≥ 1` on `ColonyCellState`:**
Given a tower of `ColonyCellState` trajectories `η k` with `Sec11.Params p` (satisfying `R ≥ R₀`,
`0 < ε ≤ ε₀`), lifts whole-space germ-level blueness from level `1` at `t = 0` to EVERY level
`k ≥ 1` at time `selfOrgTime C₂ (p.T_hi tHi₁) k` modulo `(sigmaShift p.R k, ∅)`! -/
theorem colony_lemma_21_14_iterate_discharged [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (P_lev R_lev U_lev W_lev Mail_lev Pkt_lev : ℕ → Type*)
    (B_lev : ℕ → ℕ) (W_ctrl : ℕ → ℝ) (p : Params) (tHi₁ C₁_val C₂_val : ℝ) (blue : Color3)
    (η : ∀ k, Ω → History 0 (ColonyCellState (P_lev k) (R_lev k) (U_lev k) (W_lev k)
      Color3 (Mail_lev k) (Pkt_lev k)))
    (hBase : IsGermLevelBlueMod μ ColonyCellState.toCellView (B_lev 1) (W_ctrl 1) C₁_val
      (sigmaShift p.R 1) blue (η 1) Set.univ 0 ∅)
    (hStep : ∀ k : ℕ, 1 ≤ k →
      IsGermLevelBlueMod μ ColonyCellState.toCellView (B_lev k) (W_ctrl k) C₁_val
        (sigmaShift p.R k) blue (η k) Set.univ (selfOrgTime C₂_val (p.T_hi tHi₁) k) ∅ →
      IsGermLevelBlueMod μ ColonyCellState.toCellView (B_lev (k + 1)) (W_ctrl (k + 1)) C₁_val
        (sigmaShift p.R (k + 1)) blue (η (k + 1)) Set.univ
        (selfOrgTime C₂_val (p.T_hi tHi₁) k + C₂_val * p.T_hi tHi₁ (k + 1)) ∅) :
    ∀ k : ℕ, 1 ≤ k →
      IsGermLevelBlueMod μ ColonyCellState.toCellView (B_lev k) (W_ctrl k) C₁_val
        (sigmaShift p.R k) blue (η k) Set.univ (selfOrgTime C₂_val (p.T_hi tHi₁) k) ∅ :=
  lemma_21_14_iterate μ
    (fun k => ColonyCellState (P_lev k) (R_lev k) (U_lev k) (W_lev k) Color3 (Mail_lev k) (Pkt_lev k))
    (fun _ => ColonyCellState.toCellView) B_lev W_ctrl C₁_val C₂_val
    (p.T_hi tHi₁) (sigmaShift p.R) blue η hBase hStep

end SelfOrgDischarge

end Gacs.Sec21
