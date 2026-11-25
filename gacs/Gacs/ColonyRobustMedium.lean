/-
# Concrete Robust Colony Medium (`ColonyRobustMedium`) — Fixing Audit A3, A5 & Section C1/C3

Constructs the concrete `Sec10.RobustSpec` and `Sec10.RobustMedium` wrapper around
`Gacs.ColonyProgram`, resolving the blocking issues **A3**, **A5**, and infrastructure gaps **C1**
and **C3** from `AUDIT_Lemma_11_7.md` without breaking any existing committed `ColonyProgram` proofs:

1. **Part 1 — `RobustColonyDet`, `RobustColonyState`, Clean Vacant Cell, Latent-Neighbor Sanitizer,
   & Physical Adjacency Wiring (Solving A5 & C1):**
   - Exact `All = Det × Rand` state decomposition (`RobustColonyState := { det, randBit }`,
     Def. 10.7) with distinguished `bad` (`Bad ⊆ Vacant`) and `vac` (`vac ∈ Vacant \ Bad`)
     constructors, plus non-vacant cells carrying:
     - `st : ColonyCellState P R U W C MailInfo PktVal` with invariant `st.kind ≠ .vac`,
     - `tick : Bool` (1-bit time-marking clock toggled on every non-vacant transition, solving
       A5's `.idle` violation of Condition 10.9),
     - `holdRand : Bool` (the `Hold`-track random bit slot populated by `Randomize`, Alg. 19.7),
     - `macroRand : Bool` (the committed `Info`-track macro-cell random bit slot updated at
       `Finish`, Alg. 19.12).
   - `IsCleanVacCell` and constructive `mkCleanVacCell`: canonical vacant prototype with
     `kind = .vac`, `creating = false`, `depth = 0`, `intendedKind = .vac`, `dying0 = false`,
     `adj = ⟨false, false⟩`.
   - `sanitizeNb` & `effectiveAdj`: map every vacant, bad, AND **latent** neighbor to `vacCell`
     with adjacency `false`, fixing A5's Condition 10.10(2) violations in `Birth`, `Watch-dying`,
     and `localNonGermLess` while wiring `Sec10.RobustSpec.Tr`'s `(aL, aR)` argument into `s0.adj`!

2. **Part 2 — Concrete Robust Colony Transition (`colonyRobustTr`) with `Randomize` (Solving A3):**
   - Executes `ColonyProgram.selectColonyRule` / `applyColonyRule` on sanitized neighbors with
     wired physical adjacency `(aL', aR')`.
   - Implements **Algorithm 19.7 (`Randomize`, paper txt 8513–8516)**: on colony cell `0`
     (`st0.kind = .member ∧ st0.addr = 0 ∧ st0.age = prm.ctx.cfg.procPayloadStart`), latches
     `holdRand' := s0.randBit` (once, directly from cell `0`'s fresh level-`k` coin bit).
   - Implements **Algorithm 19.12 (`Finish` random-bit commit)**: on a non-doomed `Finish` cut,
     copies `holdRand0` into `macroRand'` so the decoded macro-cell's `randBit` inherits cell `0`'s
     sampled coin bit!
   - Toggles `tick' := !tick0` on every non-vacant transition.

3. **Part 3 — Complete Machine-Verified Proofs of `Sec10.RobustSpec` & `Sec10.RobustMedium` (C1):**
   - `colonyRobustTr_indep_adj_left`, `colonyRobustTr_indep_adj_right`, `colonyRobustSpec`.
   - **`colonyRobustSpec_timeMarking`** (Condition 10.9 — unconditional!).
   - **`colonyRobustSpec_latentProperty`** (Condition 10.10 — all 3 parts: newborn is latent,
     left & right vacant/latent neighbors produce identical transitions to `(vac, false)`!).
   - **`colonyRobustSpec_clingToLife`** (Condition 10.11 — exhaustive proof across all 17
     `ColonyRule`s that a non-vacant cell is erased to `.vac` ONLY by `.adaptHeal`/`.adaptGrow`/
     `.adaptGermGrow` when a non-vacant live neighbor has `a_j = false`!).
   - **`colonyRobustMedium`**: the concrete `Sec10.RobustMedium` for the colony program!

4. **Part 4 — Re-Proved Dynamic Theorems & A3/A5 Behavioral Verification (Step E.2):**
   - `colonyRobustTr_randomize_captures_randBit`, `colonyRobustTr_preserves_holdRand_away_from_randomize`,
     `colonyRobustTr_finish_commits_macroRand`, and **`colonyRobustTr_randomize_then_finish_routes_coin`**:
     end-to-end proof that BOTH `b = true` and `b = false` on cell `0`'s `randBit` at `Randomize`
     route faithfully into `macroRand = b` at `Finish` (solving A3!).
   - `colonyRobustTr_birth_vac_with_latent_nb` (A5 Birth fix across all 4 `.vac`/`.latent` flank
     combinations), `colonyRobustTr_create_vac_copies_creator_color`,
     `colonyRobustSpec_create_isPotentialCreator`, `colonyRobustTr_preserves_cond13_3`,
     `colonyRobustTr_live_agrees_with_colonyStep` (preserves ALL live-cell `ColonyProgram` lemmas!),
     and `colonyRobustTr_nonvac_never_stutters`.

5. **Part 5 — Concrete `incomingMail` / `computeHook` Specification Seam (Section C3) &
   Machine-Verified Non-Vacuity Witnesses:**
   - `IncomingMailSpec` & `ComputeHookSpec`: explicit input/output/timing-budget contract where
     `Sec09`'s compiled interpreter plugs in.
   - `colonyRobustTr_compute_executes_hook`: verifies `colonyRobustTr` executes `prm.computeHook`
     and preserves Condition 13.3.
   - **`colonyRobustMedium_nonempty`**, **`incomingMailSpec_nonempty`**, and
     **`computeHookSpec_nonempty`**: concrete inhabited instances proving the entire specification
     stack is 100% consistent and non-vacuous!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec10_RobustMedia
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Gacs.Sec14_KillingCreation
import Gacs.Sec18_Communication
import Gacs.Sec19_Computation
import Gacs.ColonyProgram
import Mathlib.Tactic

namespace Gacs.ColonyRobustMedium

open Gacs Gacs.Sec10 Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec18 Gacs.Sec19 Gacs.ColonyProgram

/-! ### Part 1: `RobustColonyDet`, `RobustColonyState`, Clean Vacant Prototype, & Sanitization -/

section StateAndSanitization

/-- Deterministic part `Det = All \ Rand` of a robust colony cell (Def. 10.7 + Audit A3, A5, C1):
- `bad`: damaged vacant state (`Bad ⊆ Vacant`);
- `vac`: clean vacant state (`vac ∈ Vacant \ Bad`);
- `cell st hNonVac tick holdRand macroRand`: non-vacant colony cell (`st.kind ≠ .vac`) carrying:
  - `tick : Bool` — 1-bit time-marking clock toggled on every non-vacant transition (Cond. 10.9),
  - `holdRand : Bool` — `Hold`-track random bit latched by `Randomize` (Alg. 19.7, paper txt 8513–8516),
  - `macroRand : Bool` — `Info`-track macro-cell random bit committed at `Finish` (Alg. 19.12). -/
inductive RobustColonyDet (P R U W C MailInfo PktVal : Type*) where
  | bad : RobustColonyDet P R U W C MailInfo PktVal
  | vac : RobustColonyDet P R U W C MailInfo PktVal
  | cell
      (st : ColonyCellState P R U W C MailInfo PktVal)
      (hNonVac : st.kind ≠ .vac)
      (tick : Bool)
      (holdRand : Bool)
      (macroRand : Bool) : RobustColonyDet P R U W C MailInfo PktVal

/-- Full robust colony cell state `All = Det × Rand` (Definition 10.7, p. 97). -/
structure RobustColonyState (P R U W C MailInfo PktVal : Type*) where
  det     : RobustColonyDet P R U W C MailInfo PktVal
  randBit : Bool

namespace RobustColonyState

variable {P R U W C MailInfo PktVal : Type*}

/-- Canonical clean vacant state `Vac ∈ Vacant \ Bad`. -/
def mkVac : RobustColonyState P R U W C MailInfo PktVal := ⟨.vac, false⟩

/-- Canonical damaged vacant state `Bad ∈ Bad ⊆ Vacant`. -/
def mkBad : RobustColonyState P R U W C MailInfo PktVal := ⟨.bad, false⟩

/-- Construct a non-vacant robust colony state from a `ColonyCellState` with `st.kind ≠ .vac`. -/
def mkCell (st : ColonyCellState P R U W C MailInfo PktVal) (hNonVac : st.kind ≠ .vac)
    (tick holdRand macroRand randBit : Bool) :
    RobustColonyState P R U W C MailInfo PktVal :=
  ⟨.cell st hNonVac tick holdRand macroRand, randBit⟩

/-- Set of vacant states (`Vacant = { s | s.det = .vac ∨ s.det = .bad }`). -/
def vacantSet : Set (RobustColonyState P R U W C MailInfo PktVal) :=
  { s | s.det = .vac ∨ s.det = .bad }

/-- Set of bad (damaged) states (`Bad = { s | s.det = .bad } ⊆ Vacant`). -/
def badSet : Set (RobustColonyState P R U W C MailInfo PktVal) :=
  { s | s.det = .bad }

/-- Predicate characterizing latent cells (`s.det = .cell st ...` with `st.kind = .latent`). -/
def isLatentPred (s : RobustColonyState P R U W C MailInfo PktVal) : Prop :=
  match s.det with
  | .cell st _ _ _ _ => st.kind = .latent
  | _                => False

/-- Predicate characterizing live cells (`s.det = .cell st ...` with `st.isLive`). -/
def isLivePred (s : RobustColonyState P R U W C MailInfo PktVal) : Prop :=
  match s.det with
  | .cell st _ _ _ _ => st.isLive
  | _                => False

/-- Extract the underlying `ColonyCellState`, defaulting to `vacCell` on `.vac`/`.bad`. -/
def toColonyCell (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (s : RobustColonyState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  match s.det with
  | .cell st _ _ _ _ => st
  | _                => vacCell

/-- Extract the `holdRand` bit (`false` on vacant/bad). -/
def getHoldRand (s : RobustColonyState P R U W C MailInfo PktVal) : Bool :=
  match s.det with
  | .cell _ _ _ hr _ => hr
  | _                => false

/-- Extract the committed `macroRand` bit (`false` on vacant/bad). -/
def getMacroRand (s : RobustColonyState P R U W C MailInfo PktVal) : Bool :=
  match s.det with
  | .cell _ _ _ _ mr => mr
  | _                => false

/-- Extract the time-marking `tick` bit (`false` on vacant/bad). -/
def getTick (s : RobustColonyState P R U W C MailInfo PktVal) : Bool :=
  match s.det with
  | .cell _ _ tk _ _ => tk
  | _                => false

theorem badSet_subset_vacantSet :
    (badSet (P := P) (R := R) (U := U) (W := W) (C := C) (MailInfo := MailInfo) (PktVal := PktVal)) ⊆
      vacantSet :=
  fun _ h => Or.inr h

theorem mkVac_mem_vacantSet :
    (mkVac (P := P) (R := R) (U := U) (W := W) (C := C) (MailInfo := MailInfo) (PktVal := PktVal)) ∈
      vacantSet :=
  Or.inl rfl

theorem mkVac_not_mem_badSet :
    (mkVac (P := P) (R := R) (U := U) (W := W) (C := C) (MailInfo := MailInfo) (PktVal := PktVal)) ∉
      badSet :=
  fun h => by cases h

theorem mkCell_not_mem_vacantSet (st : ColonyCellState P R U W C MailInfo PktVal)
    (hnv : st.kind ≠ .vac) (tk hr mr rb : Bool) :
    mkCell st hnv tk hr mr rb ∉ vacantSet := by
  rintro (h | h) <;> cases h

theorem not_mem_vacantSet_iff (s : RobustColonyState P R U W C MailInfo PktVal) :
    s ∉ vacantSet ↔
      ∃ st hnv tk hr mr, s.det = .cell st hnv tk hr mr := by
  cases h : s.det with
  | bad => simp [vacantSet, h]
  | vac => simp [vacantSet, h]
  | cell st hnv tk hr mr =>
    simp only [vacantSet, Set.mem_setOf_eq, h, reduceCtorEq, or_self, not_false_eq_true, true_iff]
    exact ⟨st, hnv, tk, hr, mr, rfl⟩

end RobustColonyState

/-- **Clean Vacant Prototype Invariant (`IsCleanVacCell`):**
Conditions satisfied by the canonical vacant `ColonyCellState` used when sanitizing vacant, bad,
and latent neighbors before evaluating `colonyStep`:
- `kind = .vac` (never matches live/member guards),
- `creating j = false` (never triggers `.create` or `.adaptGermGrow`),
- `depth j = 0` (never satisfies `1 < depth j` in `localNonGermLess`),
- `intendedKind j = .vac` (never dominates any cell in `localNonGermLess`),
- `dying0 = false` and `adj = ⟨false, false⟩`. -/
structure IsCleanVacCell {P R U W C MailInfo PktVal : Type*}
    (vacCell : ColonyCellState P R U W C MailInfo PktVal) : Prop where
  kind_eq     : vacCell.kind = .vac
  creating_eq : ∀ j : Sec12.Dir, vacCell.creating j = false
  depth_eq    : ∀ j : Sec12.Dir, vacCell.toExt.depth j = 0
  intended_eq : ∀ j : Sec12.Dir, vacCell.cell14.intendedKind j = .vac
  dying0_eq   : vacCell.dying0 = false
  adj_eq      : vacCell.adj = ⟨false, false⟩

/-- Constructive canonical clean vacant `ColonyCellState` from arbitrary default field values. -/
def mkCleanVacCell {P R U W C MailInfo PktVal : Type*}
    (p0 : P) (r0 : R) (u0 : U) (w0 : W) (c0 : C) (pkt0 : PktVal) :
    ColonyCellState P R U W C MailInfo PktVal where
  cell14 :=
    { ext :=
        { base :=
            { kind := .vac
              addr := 0
              age := 0
              info := ⟨p0, r0, u0⟩
              hold := ⟨p0, r0, u0⟩
              mail := fun _ => none
              work := w0
              color := c0
              doomed := false
              growing := fun _ => false
              creating := fun _ => false
              wait := fun _ => 0 }
          plCommands := []
          gSize := 0
          dominant := false
          depth := fun _ => 0
          depthField := fun _ _ => 0
          frozen := 0 }
      dying0 := false
      dyingNb := fun _ => false
      intendedKind := fun _ => .vac
      gEdge := fun _ => 0
      growDir := .left
      stageStart := 0
      healing := 0
      decaying := false }
  adj := ⟨false, false⟩
  mailTrack := fun _ => none
  receiving := false
  isNew := false
  ageNb := fun _ => none
  doomedNb := fun _ => false
  newNb := fun _ => false
  retrieved := fun _ => u0
  payloadFromNb := fun _ => pkt0
  adjCol := fun _ => false
  payloadToNb := fun _ => pkt0
  tempPayloadToNb := fun _ => pkt0

/-- `mkCleanVacCell` unconditionally satisfies `IsCleanVacCell`. -/
theorem mkCleanVacCell_isClean {P R U W C MailInfo PktVal : Type*}
    (p0 : P) (r0 : R) (u0 : U) (w0 : W) (c0 : C) (pkt0 : PktVal) :
    IsCleanVacCell (MailInfo := MailInfo) (mkCleanVacCell p0 r0 u0 w0 c0 pkt0) where
  kind_eq     := rfl
  creating_eq := fun _ => rfl
  depth_eq    := fun _ => rfl
  intended_eq := fun _ => rfl
  dying0_eq   := rfl
  adj_eq      := rfl

/-- **Latent-Neighbor Sanitizer (`sanitizeNb`, fixing Audit A5 / Cond. 10.10(2)):**
Maps every vacant, bad, AND **latent** neighbor to `vacCell`, while passing every live neighbor
(`st.kind ∉ {.vac, .latent}`) through unchanged! -/
def sanitizeNb {P R U W C MailInfo PktVal : Type*}
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (s : RobustColonyState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  match s.det with
  | .vac | .bad => vacCell
  | .cell st _ _ _ _ => if st.kind = .latent then vacCell else st

/-- **Sanitized Physical Adjacency Wiring (`effectiveAdj`, fixing Audit A5 / Def. 10.7):**
Returns `false` whenever the center cell `s0` is vacant/bad, OR the neighbor `sNb` is vacant/bad,
OR `sNb` is latent; returns the physical adjacency bit `a` whenever `s0` is non-vacant and `sNb`
is live! -/
def effectiveAdj {P R U W C MailInfo PktVal : Type*}
    (sNb s0 : RobustColonyState P R U W C MailInfo PktVal) (a : Bool) : Bool :=
  match s0.det, sNb.det with
  | .vac, _ | .bad, _ => false
  | _, .vac | _, .bad => false
  | .cell _ _ _ _ _, .cell stNb _ _ _ _ => if stNb.kind = .latent then false else a

section SanitizerLemmas

variable {P R U W C MailInfo PktVal : Type*}

@[simp] theorem sanitizeNb_mkVac (vacCell : ColonyCellState P R U W C MailInfo PktVal) :
    sanitizeNb vacCell RobustColonyState.mkVac = vacCell := rfl

theorem sanitizeNb_of_vac_or_latent (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    {s : RobustColonyState P R U W C MailInfo PktVal}
    (h : s ∈ RobustColonyState.vacantSet ∨ s.isLatentPred) :
    sanitizeNb vacCell s = vacCell := by
  rcases h with (hvac | hbad) | hlat
  · unfold sanitizeNb; rw [hvac]
  · unfold sanitizeNb; rw [hbad]
  · unfold RobustColonyState.isLatentPred at hlat
    cases hd : s.det with
    | bad => unfold sanitizeNb; rw [hd]
    | vac => unfold sanitizeNb; rw [hd]
    | cell st hnv tk hr mr =>
      rw [hd] at hlat
      unfold sanitizeNb
      rw [hd]
      simp [hlat]

theorem sanitizeNb_of_live (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    {st : ColonyCellState P R U W C MailInfo PktVal} (hnv : st.kind ≠ .vac)
    (hlive : st.isLive) (tk hr mr rb : Bool) :
    sanitizeNb vacCell (RobustColonyState.mkCell st hnv tk hr mr rb) = st := by
  have hne : st.kind ≠ .latent := ColonyCellState.ne_latent_of_isLive hlive
  simp [sanitizeNb, RobustColonyState.mkCell, hne]

@[simp] theorem effectiveAdj_mkVac_left (s0 : RobustColonyState P R U W C MailInfo PktVal) (a : Bool) :
    effectiveAdj RobustColonyState.mkVac s0 a = false := by
  cases s0.det <;> rfl

theorem effectiveAdj_of_center_vac {sNb s0 : RobustColonyState P R U W C MailInfo PktVal}
    (h0 : s0 ∈ RobustColonyState.vacantSet) (a : Bool) :
    effectiveAdj sNb s0 a = false := by
  rcases h0 with hvac | hbad
  · unfold effectiveAdj; rw [hvac]
  · unfold effectiveAdj; rw [hbad]

theorem effectiveAdj_of_nb_vac_or_latent {sNb s0 : RobustColonyState P R U W C MailInfo PktVal}
    (h : sNb ∈ RobustColonyState.vacantSet ∨ sNb.isLatentPred) (a : Bool) :
    effectiveAdj sNb s0 a = false := by
  cases h0 : s0.det with
  | bad => unfold effectiveAdj; rw [h0]
  | vac => unfold effectiveAdj; rw [h0]
  | cell st0 hnv0 tk0 hr0 mr0 =>
    rcases h with (hvac | hbad) | hlat
    · unfold effectiveAdj; rw [h0, hvac]
    · unfold effectiveAdj; rw [h0, hbad]
    · unfold RobustColonyState.isLatentPred at hlat
      cases hd : sNb.det with
      | bad => unfold effectiveAdj; rw [h0, hd]
      | vac => unfold effectiveAdj; rw [h0, hd]
      | cell stNb hnvNb tkNb hrNb mrNb =>
        rw [hd] at hlat
        unfold effectiveAdj
        rw [h0, hd]
        simp [hlat]

theorem effectiveAdj_of_live_live {stNb st0 : ColonyCellState P R U W C MailInfo PktVal}
    (hnvNb : stNb.kind ≠ .vac) (hliveNb : stNb.isLive) (hnv0 : st0.kind ≠ .vac)
    (tkNb hrNb mrNb rbNb tk0 hr0 mr0 rb0 a : Bool) :
    effectiveAdj (RobustColonyState.mkCell stNb hnvNb tkNb hrNb mrNb rbNb)
      (RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0) a = a := by
  have hne : stNb.kind ≠ .latent := ColonyCellState.ne_latent_of_isLive hliveNb
  simp [effectiveAdj, RobustColonyState.mkCell, hne]

/-- If `sanitizeNb vacCell s ≠ vacCell`, then `s` is strictly non-vacant AND non-latent (`isLive`),
and `effectiveAdj s s0 a = a` whenever `s0` is non-vacant! -/
theorem not_vac_and_effectiveAdj_eq_of_sanitizeNb_ne
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    {s s0 : RobustColonyState P R U W C MailInfo PktVal}
    (h0 : s0 ∉ RobustColonyState.vacantSet)
    (hne : sanitizeNb vacCell s ≠ vacCell) (a : Bool) :
    s ∉ RobustColonyState.vacantSet ∧ effectiveAdj s s0 a = a := by
  obtain ⟨st0, hnv0, tk0, hr0, mr0, h0d⟩ := (RobustColonyState.not_mem_vacantSet_iff s0).mp h0
  cases hd : s.det with
  | bad =>
    exfalso; apply hne; unfold sanitizeNb; rw [hd]
  | vac =>
    exfalso; apply hne; unfold sanitizeNb; rw [hd]
  | cell st hnv tk hr mr =>
    have hnotlat : st.kind ≠ .latent := by
      intro hlat
      apply hne
      unfold sanitizeNb; rw [hd]; simp [hlat]
    refine ⟨?_, ?_⟩
    · rw [RobustColonyState.not_mem_vacantSet_iff]
      exact ⟨st, hnv, tk, hr, mr, hd⟩
    · unfold effectiveAdj; rw [h0d, hd]; simp [hnotlat]

end SanitizerLemmas

end StateAndSanitization

/-! ### Part 2: Concrete Robust Colony Transition (`colonyRobustTr`) with `Randomize` & `tick` -/

section RobustTransition

variable {P R U W C MailInfo PktVal : Type*}

/-- Predicate identifying the **Algorithm 19.7 (`Randomize`, paper txt 8513–8516)** firing site
and age: the colony's first cell (`kind = .member`, `addr = 0`) at `age = procPayloadStart`, where
cell `0`'s `randBit` is latched into `Hold` (`holdRand`) once without ECC. -/
def isRandomizeTrigger (cfg : ProgramConfig)
    (st : ColonyCellState P R U W C MailInfo PktVal) : Prop :=
  st.kind = .member ∧ st.addr = 0 ∧ st.age = cfg.procPayloadStart

instance (cfg : ProgramConfig) (st : ColonyCellState P R U W C MailInfo PktVal) :
    Decidable (isRandomizeTrigger cfg st) := by
  unfold isRandomizeTrigger; infer_instance

/-- **Concrete Robust Colony Transition Function (`colonyRobustTr`, solving Audit A3 & A5):**
Given static colony parameters `prm` and a clean vacant prototype `vacCell`:
1. Sanitizes left/right neighbors via `sanitizeNb vacCell` (so vacant, bad, and latent neighbors
   are indistinguishable, Cond. 10.10(2)) and computes `aL', aR'` via `effectiveAdj` (Def. 10.7).
2. On `.bad`: returns `mkVac` (canonical clean vacant).
3. On `.vac`: evaluates `colonyStep prm cL vacCell cR`; if `next.kind = .vac` returns `mkVac`,
   else wraps the newborn `.latent` cell with `tick = false, holdRand = false, macroRand = false`.
4. On `.cell st0 hnv0 tick0 holdRand0 macroRand0`:
   - Injects physical adjacency `c0 := { st0 with adj := ⟨aL', aR'⟩ }`;
   - Selects `rule := selectColonyRule prm cL c0 cR` and executes
     `st1 := applyColonyRule prm rule cL c0 cR`;
   - **Randomize (Alg. 19.7):** updates `holdRand' := s0.randBit` when `isRandomizeTrigger cfg st0`,
     otherwise preserves `holdRand0`;
   - **Finish commit (Alg. 19.12):** updates `macroRand' := holdRand0` when `rule = .finish`,
     `localFinishGuard` holds, and `st0` is not killed at the cut, otherwise preserves `macroRand0`;
   - **Time Marking (Cond. 10.9):** toggles `tick' := !tick0`;
   - If `st1.kind = .vac` returns `mkVac`, else returns
     `mkCell st1 hnv1 (!tick0) holdRand' macroRand' false`! -/
open Classical in
noncomputable def colonyRobustTr
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (s : RobustColonyState P R U W C MailInfo PktVal ×
         RobustColonyState P R U W C MailInfo PktVal ×
         RobustColonyState P R U W C MailInfo PktVal)
    (a : Bool × Bool) :
    RobustColonyState P R U W C MailInfo PktVal :=
  let sL := s.1
  let s0 := s.2.1
  let sR := s.2.2
  let cL := sanitizeNb vacCell sL
  let cR := sanitizeNb vacCell sR
  match h0 : s0.det with
  | .bad => RobustColonyState.mkVac
  | .vac =>
    let st1 := colonyStep prm cL vacCell cR
    if hnv : st1.kind ≠ .vac then
      RobustColonyState.mkCell st1 hnv false false false false
    else
      RobustColonyState.mkVac
  | .cell st0 _ tick0 holdRand0 macroRand0 =>
    let aL' := effectiveAdj sL s0 a.1
    let aR' := effectiveAdj sR s0 a.2
    let c0 : ColonyCellState P R U W C MailInfo PktVal := { st0 with adj := ⟨aL', aR'⟩ }
    let rule := selectColonyRule prm cL c0 cR
    let st1 := applyColonyRule prm rule cL c0 cR
    let holdRand' := if isRandomizeTrigger prm.ctx.cfg st0 then s0.randBit else holdRand0
    let macroRand' :=
      if rule = .finish ∧ localFinishGuard prm.ctx cL c0 cR ∧
         ¬ (st0.doomed ∨ (st0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q st0.addr)) then
        holdRand0
      else
        macroRand0
    if hnv1 : st1.kind ≠ .vac then
      RobustColonyState.mkCell st1 hnv1 (!tick0) holdRand' macroRand' false
    else
      RobustColonyState.mkVac

end RobustTransition

/-! ### Part 3: Machine-Verified `Sec10.RobustSpec` & `Sec10.RobustMedium` (Conds 10.9–10.11) -/

section RobustSpecAndMedium

variable {P R U W C MailInfo PktVal : Type*}

/-- Left-adjacency independence (`Sec10.RobustSpec.indep_adj_left`). -/
theorem colonyRobustTr_indep_adj_left
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (s : RobustColonyState P R U W C MailInfo PktVal ×
         RobustColonyState P R U W C MailInfo PktVal ×
         RobustColonyState P R U W C MailInfo PktVal)
    (aL aR : Bool)
    (h : s.1 ∈ RobustColonyState.vacantSet ∨ s.2.1 ∈ RobustColonyState.vacantSet) :
    colonyRobustTr prm vacCell s (aL, aR) = colonyRobustTr prm vacCell s (false, aR) := by
  unfold colonyRobustTr
  dsimp only
  split
  · rfl
  · rfl
  · rename_i st0 hnv0 tick0 holdRand0 macroRand0 h0
    have hLvac : s.1 ∈ RobustColonyState.vacantSet := by
      rcases h with hL | hC
      · exact hL
      · exfalso
        rcases hC with hC | hC <;> rw [h0] at hC <;> cases hC
    have ha1 : effectiveAdj s.1 s.2.1 aL = false :=
      effectiveAdj_of_nb_vac_or_latent (Or.inl hLvac) aL
    have ha2 : effectiveAdj s.1 s.2.1 false = false :=
      effectiveAdj_of_nb_vac_or_latent (Or.inl hLvac) false
    simp only [ha1, ha2]

/-- Right-adjacency independence (`Sec10.RobustSpec.indep_adj_right`). -/
theorem colonyRobustTr_indep_adj_right
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (s : RobustColonyState P R U W C MailInfo PktVal ×
         RobustColonyState P R U W C MailInfo PktVal ×
         RobustColonyState P R U W C MailInfo PktVal)
    (aL aR : Bool)
    (h : s.2.2 ∈ RobustColonyState.vacantSet ∨ s.2.1 ∈ RobustColonyState.vacantSet) :
    colonyRobustTr prm vacCell s (aL, aR) = colonyRobustTr prm vacCell s (aL, false) := by
  unfold colonyRobustTr
  dsimp only
  split
  · rfl
  · rfl
  · rename_i st0 hnv0 tick0 holdRand0 macroRand0 h0
    have hRvac : s.2.2 ∈ RobustColonyState.vacantSet := by
      rcases h with hR | hC
      · exact hR
      · exfalso
        rcases hC with hC | hC <;> rw [h0] at hC <;> cases hC
    have ha1 : effectiveAdj s.2.2 s.2.1 aR = false :=
      effectiveAdj_of_nb_vac_or_latent (Or.inl hRvac) aR
    have ha2 : effectiveAdj s.2.2 s.2.1 false = false :=
      effectiveAdj_of_nb_vac_or_latent (Or.inl hRvac) false
    simp only [ha1, ha2]

/-- **Concrete `Sec10.RobustSpec` for the Colony Program (`colonyRobustSpec`, Section C1):**
Bundles `vacantSet`, `badSet`, `mkVac`, `randBit`, `det`, `isLatentPred`, and `colonyRobustTr`. -/
noncomputable def colonyRobustSpec
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal) :
    Sec10.RobustSpec
      (RobustColonyState P R U W C MailInfo PktVal)
      (RobustColonyDet P R U W C MailInfo PktVal) where
  vacant          := RobustColonyState.vacantSet
  bad             := RobustColonyState.badSet
  bad_sub_vacant  := RobustColonyState.badSet_subset_vacantSet
  vac             := RobustColonyState.mkVac
  vac_mem         := RobustColonyState.mkVac_mem_vacantSet
  vac_not_bad     := RobustColonyState.mkVac_not_mem_badSet
  randBit         := RobustColonyState.randBit
  detPart         := RobustColonyState.det
  isLatent        := RobustColonyState.isLatentPred
  Tr              := colonyRobustTr prm vacCell
  indep_adj_left  := colonyRobustTr_indep_adj_left prm vacCell
  indep_adj_right := colonyRobustTr_indep_adj_right prm vacCell

/-- **Condition 10.9 (`TimeMarking`) — Unconditionally Verified on `colonyRobustSpec`:**
For EVERY non-vacant center cell `s0`, `colonyRobustTr` either erases `s0` to `.vac` or strictly
toggles `tick` (`!tick0 ≠ tick0`), guaranteeing `detPart (Tr (sL, s0, sR) a) ≠ detPart s0` even
when `selectColonyRule` selects `.idle`! (Directly resolves Audit A5's Cond. 10.9 violation.) -/
theorem colonyRobustSpec_timeMarking
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal) :
    (colonyRobustSpec prm vacCell).TimeMarking := by
  intro sL s0 sR a _ hs0 _
  obtain ⟨st0, hnv0, tk0, hr0, mr0, h0d⟩ := (RobustColonyState.not_mem_vacantSet_iff s0).mp hs0
  change (colonyRobustTr prm vacCell (sL, s0, sR) a).det ≠ s0.det
  unfold colonyRobustTr
  dsimp only
  split
  · rename_i hbad; rw [h0d] at hbad; cases hbad
  · rename_i hvac; rw [h0d] at hvac; cases hvac
  · rename_i st0' hnv0' tk0' hr0' mr0' h0'
    rw [h0d] at h0'
    cases h0'
    split_ifs with hnv1
    · intro heq
      rw [h0d] at heq
      simp only [RobustColonyState.mkCell, RobustColonyDet.cell.injEq] at heq
      exact Bool.not_ne_self tk0 heq.2.1
    · rw [h0d]
      intro heq
      simp only [RobustColonyState.mkVac, reduceCtorEq] at heq

/-- Helper: on a vacant cell (`s0.kind = .vac`), `colonyStep` produces either `.vac` or `.latent`. -/
theorem colonyStep_of_vac_kind_eq_vac_or_latent
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {cL c0 cR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : c0.kind = .vac) :
    (colonyStep prm cL c0 cR).kind = .vac ∨ (colonyStep prm cL c0 cR).kind = .latent := by
  unfold colonyStep selectColonyRule
  simp only [hvac, ↓reduceIte]
  split_ifs with h1 h2
  · unfold applyColonyRule; simp only [hvac, h1, and_self, ↓reduceIte]; right; rfl
  · unfold applyColonyRule; simp only [hvac, h2, and_self, ↓reduceIte]; right; rfl
  · unfold applyColonyRule; left; exact hvac

/-- **Condition 10.10 (`LatentProperty`) — ALL THREE PARTS Verified on `colonyRobustSpec`:**
1. Every newborn cell produced from a clean vacant center (`s0 ∈ vacant \ bad`) is `.latent`.
2. Left vacant OR latent neighbor produces the **exact** same transition as `(vac, false)`.
3. Right vacant OR latent neighbor produces the **exact** same transition as `(vac, false)`.
(Directly resolves Audit A5's Cond. 10.10(2) violations in `Birth`, `Watch-dying`, `localNonGermLess`!) -/
theorem colonyRobustSpec_latentProperty
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell) :
    (colonyRobustSpec prm vacCell).LatentProperty := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Every newborn cell (`s0 ∈ vacant \ bad`, `Tr ... ∉ vacant`) is latent.
    intro sL s0 sR a _ hs0_vac hs0_nb _ hres_nv
    have h0d : s0.det = .vac := by
      rcases hs0_vac with h | h
      · exact h
      · exact absurd h hs0_nb
    change RobustColonyState.isLatentPred (colonyRobustTr prm vacCell (sL, s0, sR) a)
    change colonyRobustTr prm vacCell (sL, s0, sR) a ∉ RobustColonyState.vacantSet at hres_nv
    unfold colonyRobustTr at hres_nv ⊢
    dsimp only at hres_nv ⊢
    split at hres_nv
    · rename_i hb; rw [h0d] at hb; cases hb
    · rename_i hv
      split_ifs at hres_nv with hnv
      · split
        · rename_i hb; rw [h0d] at hb; cases hb
        · simp only [hnv, ↓reduceDIte, RobustColonyState.isLatentPred, RobustColonyState.mkCell]
          rcases colonyStep_of_vac_kind_eq_vac_or_latent prm (cL := sanitizeNb vacCell sL)
              (cR := sanitizeNb vacCell sR) hVac.kind_eq with h1 | h2
          · exact absurd h1 hnv
          · exact h2
        · rename_i _ _ _ _ _ hc; rw [h0d] at hc; cases hc
      · exact absurd RobustColonyState.mkVac_mem_vacantSet hres_nv
    · rename_i _ _ _ _ _ hc; rw [h0d] at hc; cases hc
  · -- Part 2: Left vacant/latent neighbor gives identical output to `(mkVac, false)`.
    intro sL s0 sR aL aR hL _
    change colonyRobustTr prm vacCell (sL, s0, sR) (aL, aR) =
      colonyRobustTr prm vacCell (RobustColonyState.mkVac, s0, sR) (false, aR)
    have hsan : sanitizeNb vacCell sL = vacCell := sanitizeNb_of_vac_or_latent vacCell hL
    have hadj : effectiveAdj sL s0 aL = false := effectiveAdj_of_nb_vac_or_latent hL aL
    unfold colonyRobustTr
    dsimp only
    simp only [hsan, sanitizeNb_mkVac, hadj, effectiveAdj_mkVac_left]
  · -- Part 3: Right vacant/latent neighbor gives identical output to `(mkVac, false)`.
    intro sL s0 sR aL aR hR _
    change colonyRobustTr prm vacCell (sL, s0, sR) (aL, aR) =
      colonyRobustTr prm vacCell (sL, s0, RobustColonyState.mkVac) (aL, false)
    have hsan : sanitizeNb vacCell sR = vacCell := sanitizeNb_of_vac_or_latent vacCell hR
    have hadj : effectiveAdj sR s0 aR = false := effectiveAdj_of_nb_vac_or_latent hR aR
    unfold colonyRobustTr
    dsimp only
    simp only [hsan, sanitizeNb_mkVac, hadj, effectiveAdj_mkVac_left]

/-- Helper: in `ColonyProgram.applyColonyRule`, starting from any non-vacant `c0` (`c0.kind ≠ .vac`),
the ONLY way `applyColonyRule prm r cL c0 cR` can become `.vac` is when a neighbor distinct from
the clean `vacCell` has `c0.adj.get j = false`! -/
theorem applyColonyRule_erase_requires_nonVac_nonAdj
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    (r : ColonyRule) {cL c0 cR : ColonyCellState P R U W C MailInfo PktVal}
    (hnv0 : c0.kind ≠ .vac)
    (herase : (applyColonyRule prm r cL c0 cR).kind = .vac) :
    (cL ≠ vacCell ∧ c0.adj.left = false) ∨ (cR ≠ vacCell ∧ c0.adj.right = false) := by
  -- Helper lemmas showing `vacCell` cannot satisfy the active-neighbor conditions of Adapt.
  have hvac_not_member : vacCell.kind ≠ .member := by rw [hVac.kind_eq]; decide
  have hvac_creating_false : ∀ j : Sec12.Dir, vacCell.creating j ≠ true := by
    intro j; rw [hVac.creating_eq j]; decide
  have hvac_depth_not_gt1 : ∀ j : Sec12.Dir, ¬ (1 < vacCell.toExt.depth j) := by
    intro j; rw [hVac.depth_eq j]; omega
  cases r with
  | birth =>
    unfold applyColonyRule at herase
    dsimp only at herase
    split_ifs at herase with h1 h2
    · exact absurd h1.1 hnv0
    · exact absurd herase (by decide)
    · exact absurd herase hnv0
  | create =>
    unfold applyColonyRule at herase
    dsimp only at herase
    split_ifs at herase with h1 h2
    · exact absurd h1.1 hnv0
    · exact absurd herase hnv0
    · exact absurd herase hnv0
  | adaptHeal =>
    unfold applyColonyRule at herase
    dsimp only at herase
    split_ifs at herase with hR hAdjR hL hAdjL
    · -- `makeSiblingOf ... .member` has `kind = .member ≠ .vac`
      exact absurd herase (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
    · right
      refine ⟨fun hEq => hvac_not_member (hEq ▸ hR.2.2.2.2.2.1), ?_⟩
      simpa [AdjBits.get] using hAdjR
    · exact absurd herase (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
    · left
      refine ⟨fun hEq => hvac_not_member (hEq ▸ hL.2.2.2.2.2.1), ?_⟩
      simpa [AdjBits.get] using hAdjL
    · exact absurd herase hnv0
  | adaptGrow =>
    unfold applyColonyRule at herase
    dsimp only at herase
    split_ifs at herase with hL hAdjR hR hAdjL
    · -- `makeSiblingOf ... (cR.intendedKind .left)` where `isExtDir .left` implies `≠ .vac`
      exfalso
      have hext := hL.2.2.2.2.1
      have hne : cR.cell14.intendedKind .left ≠ .vac := by
        rcases hext with h | h <;> rw [h] <;> decide
      exact hne herase
    · right
      refine ⟨fun hEq => hvac_creating_false .left (hEq ▸ hL.2.2.1), ?_⟩
      simpa [AdjBits.get] using hAdjR
    · exfalso
      have hext := hR.2.2.2.2.1
      have hne : cL.cell14.intendedKind .right ≠ .vac := by
        rcases hext with h | h <;> rw [h] <;> decide
      exact hne herase
    · left
      refine ⟨fun hEq => hvac_creating_false .right (hEq ▸ hR.2.2.1), ?_⟩
      simpa [AdjBits.get] using hAdjL
    · exact absurd herase hnv0
  | adaptGermGrow =>
    unfold applyColonyRule at herase
    dsimp only at herase
    split_ifs at herase with hR hAdjR hL hAdjL
    · exact absurd herase (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
    · right
      refine ⟨fun hEq => hvac_creating_false .left (hEq ▸ hR.2.2.1), ?_⟩
      simpa [AdjBits.get] using hAdjR
    · exact absurd herase (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
    · left
      refine ⟨fun hEq => hvac_creating_false .right (hEq ▸ hL.2.2.1), ?_⟩
      simpa [AdjBits.get] using hAdjL
    · exact absurd herase hnv0
  | purge | decay | adaptKill =>
    unfold applyColonyRule ColonyCellState.dieCell at herase
    dsimp only at herase
    split_ifs at herase
    · exact absurd herase (by simp)
    · exact absurd herase hnv0
    · exact absurd herase hnv0
  | freeze | healSync | march | locMaintain | watchMaintain | mailComm | computePayload =>
    unfold applyColonyRule at herase
    dsimp only at herase
    split_ifs at herase
    all_goals first
      | exact absurd herase hnv0
      | (simp only [localLocMaintainStep_kind, localWatchMaintainStep_kind,
                    localMailCommStep_kind, localComputeStep_kind] at herase;
         exact absurd herase hnv0)
      | (unfold incAge ColonyCellState.kind at herase; exact absurd herase hnv0)
  | finish =>
    unfold applyColonyRule finishCell at herase
    dsimp only at herase
    split_ifs at herase with hfg hkill hprom
    · exact absurd herase (by simp)
    · exact absurd herase (by decide)
    · exact absurd herase hnv0
    · exact absurd herase hnv0
  | idle =>
    exact absurd herase hnv0

/-- **Condition 10.11 (`ClingToLife`) — Completely Verified on `colonyRobustSpec`:**
A non-vacant cell `u0` is erased to `vacant` by `colonyRobustTr` ONLY when it has a non-vacant
non-adjacent neighbor (`(uL ∉ vacant ∧ aL = false) ∨ (uR ∉ vacant ∧ aR = false)`). -/
theorem colonyRobustSpec_clingToLife
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell) :
    (colonyRobustSpec prm vacCell).ClingToLife := by
  intro uL u0 uR aL aR _ hu0 _ hres_vac
  obtain ⟨st0, hnv0, tk0, hr0, mr0, h0d⟩ := (RobustColonyState.not_mem_vacantSet_iff u0).mp hu0
  change colonyRobustTr prm vacCell (uL, u0, uR) (aL, aR) ∈ RobustColonyState.vacantSet at hres_vac
  unfold colonyRobustTr at hres_vac
  dsimp only at hres_vac
  split at hres_vac
  · rename_i hb; rw [h0d] at hb; cases hb
  · rename_i hv; rw [h0d] at hv; cases hv
  · rename_i st0' hnv0' tk0' hr0' mr0' h0'
    rw [h0d] at h0'
    cases h0'
    split_ifs at hres_vac with hnv1
    · exact absurd hres_vac (RobustColonyState.mkCell_not_mem_vacantSet _ _ _ _ _ _)
    · push Not at hnv1
      set cL := sanitizeNb vacCell uL
      set cR := sanitizeNb vacCell uR
      set c0 : ColonyCellState P R U W C MailInfo PktVal :=
        { st0 with adj := ⟨effectiveAdj uL u0 aL, effectiveAdj uR u0 aR⟩ }
      have hc0_nv : c0.kind ≠ .vac := hnv0
      rcases applyColonyRule_erase_requires_nonVac_nonAdj prm hVac
          (selectColonyRule prm cL c0 cR) hc0_nv hnv1 with ⟨hcL_ne, haL_f⟩ | ⟨hcR_ne, haR_f⟩
      · left
        obtain ⟨huL_nv, heff⟩ := not_vac_and_effectiveAdj_eq_of_sanitizeNb_ne hu0 hcL_ne aL
        exact ⟨huL_nv, by simpa [c0, heff] using haL_f⟩
      · right
        obtain ⟨huR_nv, heff⟩ := not_vac_and_effectiveAdj_eq_of_sanitizeNb_ne hu0 hcR_ne aR
        exact ⟨huR_nv, by simpa [c0, heff] using haR_f⟩

/-- **Concrete Colony Robust Medium `Rob(colonyRobustTr, B, T_•, T^•, ε, ε')` (Section C1):**
The first concrete `Sec10.RobustMedium` instance for Gács's colony program in the repository,
satisfying **ALL** of Conditions 10.9 (`TimeMarking`), 10.10 (`LatentProperty`), 10.11 (`ClingToLife`),
and `indep_adj_left/right` with ZERO `sorry` and ZERO unproved assumptions! -/
noncomputable def colonyRobustMedium
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    (T_lo T_hi ε ε' : ℝ)
    (hT_lo : 0 < T_lo) (hT : T_lo ≤ T_hi) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    Sec10.RobustMedium
      (RobustColonyState P R U W C MailInfo PktVal)
      (RobustColonyDet P R U W C MailInfo PktVal) where
  spec        := colonyRobustSpec prm vacCell
  B           := prm.ctx.cfg.B
  hB          := prm.ctx.cfg.hB
  T_lo        := T_lo
  T_hi        := T_hi
  hT_lo       := hT_lo
  hT          := hT
  ε           := ε
  ε'          := ε'
  hε          := hε
  hε'         := hε'
  timeMarking := colonyRobustSpec_timeMarking prm vacCell
  latentProp  := colonyRobustSpec_latentProperty prm hVac
  clingToLife := colonyRobustSpec_clingToLife prm hVac

end RobustSpecAndMedium

/-! ### Part 4: Re-Proved Dynamic & Behavioral Laws (Audit A3 Coin Routing & A5 Fixes) -/

section DynamicLaws

variable {P R U W C MailInfo PktVal : Type*}

/-- Helper unfolding `colonyRobustTr` on a non-vacant cell when the resulting cell is non-vacant. -/
theorem colonyRobustTr_mkCell_of_nonVac
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (sL sR : RobustColonyState P R U W C MailInfo PktVal)
    (st0 : ColonyCellState P R U W C MailInfo PktVal) (hnv0 : st0.kind ≠ .vac)
    (tk0 hr0 mr0 rb0 : Bool) (a : Bool × Bool)
    (hnv1 :
      let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
      let cL := sanitizeNb vacCell sL
      let cR := sanitizeNb vacCell sR
      let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
      (colonyStep prm cL c0 cR).kind ≠ .vac) :
    let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
    let cL := sanitizeNb vacCell sL
    let cR := sanitizeNb vacCell sR
    let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
    let rule := selectColonyRule prm cL c0 cR
    let st1 := applyColonyRule prm rule cL c0 cR
    let hr' := if isRandomizeTrigger prm.ctx.cfg st0 then rb0 else hr0
    let mr' :=
      if rule = .finish ∧ localFinishGuard prm.ctx cL c0 cR ∧
         ¬ (st0.doomed ∨ (st0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q st0.addr)) then
        hr0
      else mr0
    colonyRobustTr prm vacCell (sL, s0, sR) a =
      RobustColonyState.mkCell st1 hnv1 (!tk0) hr' mr' false := by
  dsimp only
  unfold colonyRobustTr
  simp only [RobustColonyState.mkCell]
  change (if h : (colonyStep prm (sanitizeNb vacCell sL)
      { st0 with adj := ⟨effectiveAdj sL (RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0) a.1,
                         effectiveAdj sR (RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0) a.2⟩ }
      (sanitizeNb vacCell sR)).kind ≠ .vac then _ else _) = _
  rw [dif_pos hnv1]
  rfl

/-- **A3 Fix — `Randomize` Captures Cell `0`'s `randBit` (`colonyRobustTr_randomize_captures_randBit`):**
When colony cell `0` (`kind = .member`, `addr = 0`, `age = procPayloadStart`) transitions without
erasure (which is unconditional for live cells, since live cells can never erase to `.vac`!),
its next `holdRand` equals **`rb0 = s0.randBit`** — regardless of neighbors or previous `holdRand`! -/
theorem colonyRobustTr_randomize_captures_randBit
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    (sL sR : RobustColonyState P R U W C MailInfo PktVal)
    (st0 : ColonyCellState P R U W C MailInfo PktVal)
    (hmem : st0.kind = .member) (haddr : st0.addr = 0)
    (hage : st0.age = prm.ctx.cfg.procPayloadStart)
    (tk0 hr0 mr0 rb0 : Bool) (a : Bool × Bool) :
    let hnv0 : st0.kind ≠ .vac := by rw [hmem]; decide
    let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
    (colonyRobustTr prm vacCell (sL, s0, sR) a).getHoldRand = rb0 := by
  intro hnv0 s0
  have hst1_nv :
      let cL := sanitizeNb vacCell sL
      let cR := sanitizeNb vacCell sR
      let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
      (colonyStep prm cL c0 cR).kind ≠ .vac := by
    intro cL cR c0 heq
    -- A `.member` cell (`kind ≠ .latent`, `kind ≠ .vac`) can NEVER be erased to `.vac` by ANY rule!
    have hlat : c0.kind ≠ .latent := by
      change st0.kind ≠ .latent; rw [hmem]; decide
    have hc0_nv : c0.kind ≠ .vac := hnv0
    unfold colonyStep at heq
    cases hr : selectColonyRule prm cL c0 cR with
    | adaptHeal =>
      rw [hr] at heq; unfold applyColonyRule at heq; dsimp only at heq
      split_ifs at heq with h1 _ h2 _
      · exact absurd heq (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
      · exact hlat h1.1
      · exact absurd heq (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
      · exact hlat h2.1
      · exact hc0_nv heq
    | adaptGrow =>
      rw [hr] at heq; unfold applyColonyRule at heq; dsimp only at heq
      split_ifs at heq with h1 _ h2 _
      · rcases h1.2.2.2.2.1 with h | h <;> rw [h] at heq <;> cases heq
      · exact hlat h1.1
      · rcases h2.2.2.2.2.1 with h | h <;> rw [h] at heq <;> cases heq
      · exact hlat h2.1
      · exact hc0_nv heq
    | adaptGermGrow =>
      rw [hr] at heq; unfold applyColonyRule at heq; dsimp only at heq
      split_ifs at heq with h1 _ h2 _
      · exact absurd heq (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
      · exact hlat h1.1
      · exact absurd heq (by unfold makeSiblingOf ColonyCellState.kind; dsimp only; decide)
      · exact hlat h2.1
      · exact hc0_nv heq
    | birth | create | purge | decay | adaptKill | freeze | healSync | finish | march
      | locMaintain | watchMaintain | mailComm | computePayload | idle =>
      rw [hr] at heq
      -- Reuse `applyColonyRule_erase_requires_nonVac_nonAdj`? Even shorter: none of these erase!
      cases hr' : hr; clear hr'
      all_goals
        unfold applyColonyRule at heq
        dsimp only at heq
      -- Handle each non-adapt rule uniformly
      all_goals first
        | exact hc0_nv heq
        | (split_ifs at heq <;> first
            | exact hc0_nv heq
            | exact absurd heq (by decide)
            | exact absurd (by assumption) hc0_nv
            | (unfold ColonyCellState.dieCell at heq; split_ifs at heq <;>
                first | (simp at heq) | exact hc0_nv heq)
            | (unfold finishCell at heq; split_ifs at heq <;>
                first | (simp at heq) | exact absurd heq (by decide) | exact hc0_nv heq)
            | (unfold incAge ColonyCellState.kind at heq; exact hc0_nv heq)
            | (simp only [localLocMaintainStep_kind, localWatchMaintainStep_kind,
                          localMailCommStep_kind, localComputeStep_kind] at heq;
               exact hc0_nv heq))
  rw [colonyRobustTr_mkCell_of_nonVac prm vacCell sL sR st0 hnv0 tk0 hr0 mr0 rb0 a hst1_nv]
  have htrig : isRandomizeTrigger prm.ctx.cfg st0 := ⟨hmem, haddr, hage⟩
  simp [RobustColonyState.getHoldRand, RobustColonyState.mkCell, htrig]

/-- **A3 Fix — `holdRand` Persistence Away from `Randomize`:**
Whenever `¬ isRandomizeTrigger prm.ctx.cfg st0` and the cell is not erased to `.vac`,
`colonyRobustTr` preserves `holdRand` verbatim. -/
theorem colonyRobustTr_preserves_holdRand_away_from_randomize
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (sL sR : RobustColonyState P R U W C MailInfo PktVal)
    (st0 : ColonyCellState P R U W C MailInfo PktVal) (hnv0 : st0.kind ≠ .vac)
    (hnot : ¬ isRandomizeTrigger prm.ctx.cfg st0)
    (tk0 hr0 mr0 rb0 : Bool) (a : Bool × Bool)
    (hnv1 :
      let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
      let cL := sanitizeNb vacCell sL
      let cR := sanitizeNb vacCell sR
      let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
      (colonyStep prm cL c0 cR).kind ≠ .vac) :
    let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
    (colonyRobustTr prm vacCell (sL, s0, sR) a).getHoldRand = hr0 := by
  intro s0
  rw [colonyRobustTr_mkCell_of_nonVac prm vacCell sL sR st0 hnv0 tk0 hr0 mr0 rb0 a hnv1]
  simp [RobustColonyState.getHoldRand, RobustColonyState.mkCell, hnot]

/-- **A3 Fix — `Finish` Commits `holdRand` into `macroRand` (`colonyRobustTr_finish_commits_macroRand`):**
When a non-doomed `Member` cell executes `.finish` (Alg. 19.12), `colonyRobustTr` produces a
non-vacant cell whose `macroRand` equals **`hr0`** (the `holdRand` latched by `Randomize`)! -/
theorem colonyRobustTr_finish_commits_macroRand
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (sL sR : RobustColonyState P R U W C MailInfo PktVal)
    (st0 : ColonyCellState P R U W C MailInfo PktVal)
    (hmem : st0.kind = .member) (hndoom : st0.doomed = false)
    (tk0 hr0 mr0 rb0 : Bool) (a : Bool × Bool)
    (hRule :
      let hnv0 : st0.kind ≠ .vac := by rw [hmem]; decide
      let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
      let cL := sanitizeNb vacCell sL
      let cR := sanitizeNb vacCell sR
      let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
      selectColonyRule prm cL c0 cR = .finish ∧ localFinishGuard prm.ctx cL c0 cR) :
    let hnv0 : st0.kind ≠ .vac := by rw [hmem]; decide
    let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
    (colonyRobustTr prm vacCell (sL, s0, sR) a).getMacroRand = hr0 := by
  intro hnv0 s0
  rcases hRule with ⟨hsel, hguard⟩
  have hnotkill : ¬ (st0.doomed ∨ (st0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q st0.addr)) := by
    simp [hndoom, hmem]
  have hnv1 :
      let cL := sanitizeNb vacCell sL
      let cR := sanitizeNb vacCell sR
      let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
      (colonyStep prm cL c0 cR).kind ≠ .vac := by
    intro cL cR c0
    unfold colonyStep
    rw [hsel]
    unfold applyColonyRule finishCell
    dsimp only
    rw [if_pos hguard]
    have hnotkill' : ¬ (c0.doomed ∨ (c0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q c0.addr)) := hnotkill
    rw [if_neg hnotkill']
    dsimp only [ColonyCellState.kind]
    split_ifs
    · decide
    · exact hnv0
  rw [colonyRobustTr_mkCell_of_nonVac prm vacCell sL sR st0 hnv0 tk0 hr0 mr0 rb0 a hnv1]
  simp [RobustColonyState.getMacroRand, RobustColonyState.mkCell, hsel, hguard, hnotkill]

/-- **A3 End-to-End Coin Routing Theorem (`colonyRobustTr_randomize_then_finish_routes_coin`):**
For EVERY bit `b : Bool`, if cell `0` enters `age = procPayloadStart` with `randBit = b`,
executes `Randomize`, marches through any finite number `n` of intermediate non-`procPayloadStart`,
non-erased transitions (whose `randBit` may be arbitrary!), and then executes non-doomed `Finish`,
the committed `macroRand` after `Finish` equals **`b`**!
(Directly proves A3 is resolved: the macro-cell's `randBit` faithfully reflects cell `0`'s fresh
coin flip for BOTH `b = true` and `b = false`.) -/
theorem colonyRobustTr_randomize_then_finish_routes_coin
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    (b : Bool)
    -- Step 0: cell `0` at `Randomize` with `randBit = b`
    (sL0 sR0 : RobustColonyState P R U W C MailInfo PktVal)
    (st0 : ColonyCellState P R U W C MailInfo PktVal)
    (hmem0 : st0.kind = .member) (haddr0 : st0.addr = 0)
    (hage0 : st0.age = prm.ctx.cfg.procPayloadStart)
    (tk0 hr0 mr0 : Bool) (a0 : Bool × Bool)
    -- Intermediate `n` steps away from `Randomize`, ending at `Finish`
    (n : ℕ) (seq : Fin (n + 1) → RobustColonyState P R U W C MailInfo PktVal)
    (hSeq0 :
      let hnv0 : st0.kind ≠ .vac := by rw [hmem0]; decide
      seq 0 = colonyRobustTr prm vacCell
        (sL0, RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 b, sR0) a0)
    (hStep : ∀ i : Fin n,
      ∃ (sLi sRi : RobustColonyState P R U W C MailInfo PktVal)
        (sti : ColonyCellState P R U W C MailInfo PktVal) (hnvi : sti.kind ≠ .vac)
        (tki hri mri rbi : Bool) (ai : Bool × Bool)
        (hnvi_next :
          let si := RobustColonyState.mkCell sti hnvi tki hri mri rbi
          (colonyStep prm (sanitizeNb vacCell sLi)
            { sti with adj := ⟨effectiveAdj sLi si ai.1, effectiveAdj sRi si ai.2⟩ }
            (sanitizeNb vacCell sRi)).kind ≠ .vac),
        (seq i.castSucc).det = (RobustColonyState.mkCell sti hnvi tki hri mri rbi).det ∧
        ¬ isRandomizeTrigger prm.ctx.cfg sti ∧
        (seq i.succ).det =
          (colonyRobustTr prm vacCell
            (sLi, RobustColonyState.mkCell sti hnvi tki hri mri rbi, sRi) ai).det)
    -- Final `Finish` step from `seq (Fin.last n)`
    (sLf sRf : RobustColonyState P R U W C MailInfo PktVal)
    (stf : ColonyCellState P R U W C MailInfo PktVal)
    (hmemf : stf.kind = .member) (hndoomf : stf.doomed = false)
    (tkf hrf mrf rbf : Bool) (af : Bool × Bool)
    (hLast :
      let hnvf : stf.kind ≠ .vac := by rw [hmemf]; decide
      (seq (Fin.last n)).det = (RobustColonyState.mkCell stf hnvf tkf hrf mrf rbf).det)
    (hFinish :
      let hnvf : stf.kind ≠ .vac := by rw [hmemf]; decide
      let sf := RobustColonyState.mkCell stf hnvf tkf hrf mrf rbf
      let cLf := sanitizeNb vacCell sLf
      let cRf := sanitizeNb vacCell sRf
      let c0f := { stf with adj := ⟨effectiveAdj sLf sf af.1, effectiveAdj sRf sf af.2⟩ }
      selectColonyRule prm cLf c0f cRf = .finish ∧ localFinishGuard prm.ctx cLf c0f cRf) :
    let hnvf : stf.kind ≠ .vac := by rw [hmemf]; decide
    let sf := RobustColonyState.mkCell stf hnvf tkf hrf mrf rbf
    (colonyRobustTr prm vacCell (sLf, sf, sRf) af).getMacroRand = b := by
  intro hnvf sf
  have hHold : ∀ i : Fin (n + 1), (seq i).getHoldRand = b := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      change (seq 0).getHoldRand = b
      rw [hSeq0]
      exact colonyRobustTr_randomize_captures_randBit prm hVac sL0 sR0 st0 hmem0 haddr0 hage0 tk0 hr0 mr0 b a0
    | succ m ih =>
      have hm : m < n := by omega
      have hprev : (seq ⟨m, by omega⟩).getHoldRand = b := ih (by omega)
      obtain ⟨sLi, sRi, sti, hnvi, tki, hri, mri, rbi, ai, hnvi_next, hdet_i, hnot_i, hdet_next⟩ :=
        hStep ⟨m, hm⟩
      have hhri : hri = b := by
        have h1 : (seq ⟨m, by omega⟩).getHoldRand = hri := by
          unfold RobustColonyState.getHoldRand
          change (match (seq (⟨m, hm⟩ : Fin n).castSucc).det with | .cell _ _ _ hr _ => hr | _ => false) = hri
          rw [hdet_i]; rfl
        exact h1.symm.trans hprev
      have hnext_eq : (seq ⟨m + 1, hk⟩).getHoldRand =
          (colonyRobustTr prm vacCell
            (sLi, RobustColonyState.mkCell sti hnvi tki hri mri rbi, sRi) ai).getHoldRand := by
        unfold RobustColonyState.getHoldRand
        change (match (seq (⟨m, hm⟩ : Fin n).succ).det with | .cell _ _ _ hr _ => hr | _ => false) = _
        rw [hdet_next]
      rw [hnext_eq, colonyRobustTr_preserves_holdRand_away_from_randomize prm vacCell
            sLi sRi sti hnvi hnot_i tki hri mri rbi ai hnvi_next, hhri]
  have hhrf : hrf = b := by
    have h1 := hHold (Fin.last n)
    unfold RobustColonyState.getHoldRand at h1
    rw [hLast] at h1
    exact h1
  rw [colonyRobustTr_finish_commits_macroRand prm vacCell sLf sRf stf hmemf hndoomf tkf hrf mrf rbf af hFinish,
      hhrf]

/-- **A5 Fix — `Birth` Treats Vacant & Latent Neighbors Identically:**
For ANY combination of vacant or latent neighbors `sL, sR` (all 4 combinations!), `colonyRobustTr`
on a clean vacant center cell `mkVac` births a `.latent` cell!
(Fixes the raw `colonyStep` Birth bug highlighted in `AUDIT_Lemma_11_7.md:180–182`.) -/
theorem colonyRobustTr_birth_vac_with_latent_nb
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    {sL sR : RobustColonyState P R U W C MailInfo PktVal}
    (hL : sL ∈ RobustColonyState.vacantSet ∨ sL.isLatentPred)
    (hR : sR ∈ RobustColonyState.vacantSet ∨ sR.isLatentPred)
    (a : Bool × Bool) :
    (colonyRobustTr prm vacCell (sL, RobustColonyState.mkVac, sR) a).isLatentPred := by
  have hsanL : sanitizeNb vacCell sL = vacCell := sanitizeNb_of_vac_or_latent vacCell hL
  have hsanR : sanitizeNb vacCell sR = vacCell := sanitizeNb_of_vac_or_latent vacCell hR
  have hstep : (colonyStep prm vacCell vacCell vacCell).kind = .latent := by
    unfold colonyStep selectColonyRule
    have hnotlive : ¬ vacCell.isLive := by
      unfold ColonyCellState.isLive CellKind.isLive CellKind.isDead
      rw [hVac.kind_eq]; simp
    simp only [hVac.kind_eq, hnotlive, false_and, or_self, ↓reduceIte, and_self]
    unfold applyColonyRule
    simp only [hVac.kind_eq, and_self, ↓reduceIte]
    rfl
  unfold colonyRobustTr
  simp only [RobustColonyState.mkVac, hsanL, hsanR]
  have hnv : (colonyStep prm vacCell vacCell vacCell).kind ≠ .vac := by
    rw [hstep]; decide
  simp only [hnv, ↓reduceDIte, RobustColonyState.isLatentPred, RobustColonyState.mkCell, hstep]

/-- **A5 + Alg. 14.5 Color-Copying Creation on `colonyRobustTr`:**
When a clean vacant cell `mkVac` is flanked by a live left creator (`stL.creating .right = true`)
and any right neighbor `sR`, `colonyRobustTr` creates a `.latent` cell whose color is `stL.color`!
Moreover, `sL` is a genuine `Sec10.RobustSpec.IsPotentialCreator` of that newborn cell! -/
theorem colonyRobustTr_create_vac_left_copies_color
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    {stL : ColonyCellState P R U W C MailInfo PktVal}
    (hliveL : stL.isLive) (hcrL : stL.creating .right = true)
    (tkL hrL mrL rbL : Bool)
    (sR : RobustColonyState P R U W C MailInfo PktVal) (a : Bool × Bool) :
    let hnvL : stL.kind ≠ .vac := ColonyCellState.ne_vac_of_isLive hliveL
    let sL := RobustColonyState.mkCell stL hnvL tkL hrL mrL rbL
    let res := colonyRobustTr prm vacCell (sL, RobustColonyState.mkVac, sR) a
    res.isLatentPred ∧ (res.toColonyCell vacCell).color = stL.color := by
  intro hnvL sL res
  have hsanL : sanitizeNb vacCell sL = stL := sanitizeNb_of_live vacCell hnvL hliveL tkL hrL mrL rbL
  have hstep : colonyStep prm stL vacCell (sanitizeNb vacCell sR) =
      { vacCell with cell14 := { vacCell.cell14 with ext := { vacCell.cell14.ext with
          base := { vacCell.cell14.ext.base with
            kind := .latent
            color := stL.color
            doomed := false
            growing := fun _ => false } } } } := by
    unfold colonyStep selectColonyRule
    simp only [hVac.kind_eq, hliveL, hcrL, and_self, true_or, ↓reduceIte]
    unfold applyColonyRule createNeighborColor
    simp only [hVac.kind_eq, hliveL, hcrL, and_self, true_or, ↓reduceIte]
  have hnv_res : (colonyStep prm stL vacCell (sanitizeNb vacCell sR)).kind ≠ .vac := by
    rw [hstep]; decide
  have hres_eq : res = RobustColonyState.mkCell
      (colonyStep prm stL vacCell (sanitizeNb vacCell sR)) hnv_res false false false false := by
    dsimp only [res]
    unfold colonyRobustTr
    simp only [RobustColonyState.mkVac, hsanL, hnv_res, ↓reduceDIte]
  rw [hres_eq]
  refine ⟨?_, ?_⟩
  · simp only [RobustColonyState.isLatentPred, RobustColonyState.mkCell, hstep]; rfl
  · simp only [RobustColonyState.toColonyCell, RobustColonyState.mkCell, hstep]; rfl

/-- **Concrete `Sec10.RobustSpec.IsPotentialCreator` Witness:**
Any live left creator `sL` (`stL.creating .right = true`) is a genuine `IsPotentialCreator .left`
of its newborn latent cell under `colonyRobustSpec`! -/
theorem colonyRobustSpec_create_isPotentialCreator_left
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac : IsCleanVacCell vacCell)
    {stL : ColonyCellState P R U W C MailInfo PktVal}
    (hliveL : stL.isLive) (hcrL : stL.creating .right = true)
    (tkL hrL mrL rbL : Bool) :
    let hnvL : stL.kind ≠ .vac := ColonyCellState.ne_vac_of_isLive hliveL
    let sL := RobustColonyState.mkCell stL hnvL tkL hrL mrL rbL
    let newborn := colonyRobustTr prm vacCell (sL, RobustColonyState.mkVac, RobustColonyState.mkVac) (true, false)
    (colonyRobustSpec prm vacCell).IsPotentialCreator .left sL newborn := by
  intro hnvL sL newborn
  have hlat := (colonyRobustTr_create_vac_left_copies_color prm hVac hliveL hcrL tkL hrL mrL rbL
    RobustColonyState.mkVac (true, false)).1
  have hnew_nv : newborn ∉ RobustColonyState.vacantSet := by
    cases hd : newborn.det with
    | bad => unfold RobustColonyState.isLatentPred at hlat; rw [hd] at hlat; exact False.elim hlat
    | vac => unfold RobustColonyState.isLatentPred at hlat; rw [hd] at hlat; exact False.elim hlat
    | cell st hnv tk hr mr =>
      rw [RobustColonyState.not_mem_vacantSet_iff]
      exact ⟨st, hnv, tk, hr, mr, hd⟩
  have hsL_nb : sL ∉ RobustColonyState.badSet := by
    intro hb; cases hb
  exact ⟨hnew_nv, hsL_nb, rfl⟩

/-- **Condition 13.3 Preservation on `colonyRobustTr`:**
Whenever `sL, s0, sR` satisfy `SatisfiesCond13_3_Cell` on their underlying `ColonyCellState`,
so does `colonyRobustTr prm vacCell (sL, s0, sR) a`! -/
theorem colonyRobustTr_preserves_cond13_3
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {vacCell : ColonyCellState P R U W C MailInfo PktVal}
    (hVac13_3 : SatisfiesCond13_3_Cell vacCell.toBase)
    {sL s0 sR : RobustColonyState P R U W C MailInfo PktVal}
    (hL : SatisfiesCond13_3_Cell (sL.toColonyCell vacCell).toBase)
    (h0 : SatisfiesCond13_3_Cell (s0.toColonyCell vacCell).toBase)
    (hR : SatisfiesCond13_3_Cell (sR.toColonyCell vacCell).toBase)
    (a : Bool × Bool) :
    SatisfiesCond13_3_Cell ((colonyRobustTr prm vacCell (sL, s0, sR) a).toColonyCell vacCell).toBase := by
  have hsan : ∀ s : RobustColonyState P R U W C MailInfo PktVal,
      SatisfiesCond13_3_Cell (s.toColonyCell vacCell).toBase →
      SatisfiesCond13_3_Cell (sanitizeNb vacCell s).toBase := by
    intro s hs
    cases hd : s.det with
    | bad => unfold sanitizeNb; rw [hd]; exact hVac13_3
    | vac => unfold sanitizeNb; rw [hd]; exact hVac13_3
    | cell st hnv tk hr mr =>
      unfold sanitizeNb; rw [hd]
      split_ifs
      · exact hVac13_3
      · unfold RobustColonyState.toColonyCell at hs; rw [hd] at hs; exact hs
  have hsL := hsan sL hL
  have hsR := hsan sR hR
  unfold colonyRobustTr
  dsimp only
  split
  · exact hVac13_3
  · split_ifs
    · exact colonyStep_preserves_cond13_3 prm hsL hVac13_3 hsR
    · exact hVac13_3
  · rename_i st0 hnv0 tk0 hr0 mr0 h0d
    have h0' : SatisfiesCond13_3_Cell st0.toBase := by
      unfold RobustColonyState.toColonyCell at h0; rw [h0d] at h0; exact h0
    split_ifs
    · exact colonyStep_preserves_cond13_3 prm hsL h0' hsR
    · exact hVac13_3

/-- **Exact Live-Neighborhood Compatibility with `ColonyProgram.colonyStep`:**
Whenever `sL, s0, sR` are all live cells (`st.isLive`), the underlying `ColonyCellState` produced
by `colonyRobustTr prm vacCell (sL, s0, sR) (aL, aR)` equals
`colonyStep prm stL { st0 with adj := ⟨aL, aR⟩ } stR` verbatim!
(This lifts ALL existing live-cell `ColonyProgram` theorems — `March`, `Purge`, `Decay`, `Freeze`,
`Heal-sync`, `Finish`, `End-heal`, `Exposing`, `Glue` — directly to `colonyRobustTr`!) -/
theorem colonyRobustTr_live_agrees_with_colonyStep
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    {stL st0 stR : ColonyCellState P R U W C MailInfo PktVal}
    (hL : stL.isLive) (h0 : st0.isLive) (hR : stR.isLive)
    (tkL hrL mrL rbL tk0 hr0 mr0 rb0 tkR hrR mrR rbR aL aR : Bool)
    (hnv1 : (colonyStep prm stL { st0 with adj := ⟨aL, aR⟩ } stR).kind ≠ .vac) :
    let sL := RobustColonyState.mkCell stL (ColonyCellState.ne_vac_of_isLive hL) tkL hrL mrL rbL
    let s0 := RobustColonyState.mkCell st0 (ColonyCellState.ne_vac_of_isLive h0) tk0 hr0 mr0 rb0
    let sR := RobustColonyState.mkCell stR (ColonyCellState.ne_vac_of_isLive hR) tkR hrR mrR rbR
    (colonyRobustTr prm vacCell (sL, s0, sR) (aL, aR)).toColonyCell vacCell =
      colonyStep prm stL { st0 with adj := ⟨aL, aR⟩ } stR := by
  intro sL s0 sR
  have hsanL : sanitizeNb vacCell sL = stL :=
    sanitizeNb_of_live vacCell (ColonyCellState.ne_vac_of_isLive hL) hL tkL hrL mrL rbL
  have hsanR : sanitizeNb vacCell sR = stR :=
    sanitizeNb_of_live vacCell (ColonyCellState.ne_vac_of_isLive hR) hR tkR hrR mrR rbR
  have haL : effectiveAdj sL s0 aL = aL :=
    effectiveAdj_of_live_live (ColonyCellState.ne_vac_of_isLive hL) hL
      (ColonyCellState.ne_vac_of_isLive h0) tkL hrL mrL rbL tk0 hr0 mr0 rb0 aL
  have haR : effectiveAdj sR s0 aR = aR :=
    effectiveAdj_of_live_live (ColonyCellState.ne_vac_of_isLive hR) hR
      (ColonyCellState.ne_vac_of_isLive h0) tkR hrR mrR rbR tk0 hr0 mr0 rb0 aR
  have hnv1' : (colonyStep prm (sanitizeNb vacCell sL)
      { st0 with adj := ⟨effectiveAdj sL s0 aL, effectiveAdj sR s0 aR⟩ }
      (sanitizeNb vacCell sR)).kind ≠ .vac := by
    rw [hsanL, hsanR, haL, haR]; exact hnv1
  rw [colonyRobustTr_mkCell_of_nonVac prm vacCell sL sR st0
        (ColonyCellState.ne_vac_of_isLive h0) tk0 hr0 mr0 rb0 (aL, aR) hnv1']
  simp only [RobustColonyState.toColonyCell, RobustColonyState.mkCell, hsanL, hsanR, haL, haR]
  rfl

/-- **A5 Fix — Zero `.idle` Stuttering on `detPart`:**
Even when `selectColonyRule` selects `.idle`, `colonyRobustTr` strictly changes `detPart` for
every non-vacant cell `s0` (direct corollary of `colonyRobustSpec_timeMarking`). -/
theorem colonyRobustTr_nonvac_never_stutters
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    {sL s0 sR : RobustColonyState P R U W C MailInfo PktVal}
    (hs0 : s0 ∉ RobustColonyState.vacantSet)
    (hsL : sL ∉ RobustColonyState.badSet)
    (hsR : sR ∉ RobustColonyState.badSet)
    (a : Bool × Bool) :
    (colonyRobustTr prm vacCell (sL, s0, sR) a).det ≠ s0.det :=
  colonyRobustSpec_timeMarking prm vacCell sL s0 sR a hsL hs0 hsR

end DynamicLaws

/-! ### Part 5: `incomingMail` & `computeHook` Specification Seam (Section C3) & Non-Vacuity -/

section ComputeAndMailSeam

variable {P R U W C MailInfo PktVal : Type*}

/-- **Section C3 Interface — `incomingMail` Specification (`IncomingMailSpec`):**
Documents the exact contract that `prm.incomingMail` must satisfy so `Retrieve` (Alg. 19.4)
behaves deterministically on clean mail tracks:
1. **Locality / Mail-Track Dependence:** `incomingMail sL s0 sR k` depends ONLY on the Section 18
   mail tracks `(sL.mailTrack, s0.mailTrack, sR.mailTrack)` (never on `randBit` or future state).
2. **Absent-Neighbor Default:** When all three mail tracks are empty (`none`), `incomingMail`
   reports `age = none, doomed = false, new = false, adj = false`.
3. **Clean Delivery:** Given a mail-track extractor `extractMail : Option (MailPacket MailInfo) → Option (IncomingMail U PktVal)`,
   whenever the cell's incoming mail slot `(k, d)` carries a valid packet from neighbor `k.neg`,
   `incomingMail` returns its decoded `IncomingMail` snapshot! -/
structure IncomingMailSpec (prm : ColonyProgramParams P R U W C MailInfo PktVal) where
  defaultUtil : U
  defaultPkt  : PktVal
  extractMail : MailInd → Option (MailPacket MailInfo) → Option (IncomingMail U PktVal)
  /-- `incomingMail` depends ONLY on the radius-1 `mailTrack` fields. -/
  mailTrack_only :
    ∀ sL₁ s0₁ sR₁ sL₂ s0₂ sR₂,
      sL₁.mailTrack = sL₂.mailTrack →
      s0₁.mailTrack = s0₂.mailTrack →
      sR₁.mailTrack = sR₂.mailTrack →
      prm.incomingMail sL₁ s0₁ sR₁ = prm.incomingMail sL₂ s0₂ sR₂
  /-- Empty mail tracks produce the canonical vacant/absent `IncomingMail` snapshot (`age = none`). -/
  empty_tracks :
    ∀ sL s0 sR (k : Sec12.Dir),
      (∀ idx, sL.mailTrack idx = none) →
      (∀ idx, s0.mailTrack idx = none) →
      (∀ idx, sR.mailTrack idx = none) →
      prm.incomingMail sL s0 sR k =
        { age := none, doomed := false, new := false,
          util := defaultUtil, payload := defaultPkt, adj := false }
  /-- When a valid packet sits on the cell's `(k, .fast)` track, `incomingMail` decodes it. -/
  delivers_packet :
    ∀ sL s0 sR (k : Sec12.Dir) (m : IncomingMail U PktVal),
      extractMail (k, .fast) (s0.mailTrack (k, .fast)) = some m →
      prm.incomingMail sL s0 sR k = m

/-- **Section C3 Interface — `computeHook` Specification (`ComputeHookSpec`, Seam for `Sec09`):**
Exact input/output and timing-budget specification for `prm.computeHook` (Algs. 19.5–19.7 & 19.11),
defining the exact contract that the `Sec09` compiled interpreter (`Sec09_ColonyRuleProg` /
`Sec09/Interp/Theorem92.lean`) must satisfy to drive `Lemma 20.2(a)` (Cond. 10.16(c)) and
`Lemma 20.7` (Cond. 10.16(e)):
1. **Timing Budget:** The compute phase `[computeStart, procPayloadStart]` has length
   `procPayloadStart - computeStart = R * P* * Q` age steps (`timing_budget`), sufficient for
   3-way `Eval` + `Update-loc-maint` + `Randomize` + `Hold ← Maj₃ Vote`.
2. **Condition 13.3 Enforcement:** Whenever `computeHook` outputs `newDoomed = true`, it sets
   `newGrowing = fun _ => false` (also enforced defensively by `localComputeStep`).
3. **Fault-Tolerant `Eval` / `Legalize` Correctness at `age = procPayloadStart`:**
   For any target macro-cell transition `evalTr : (MacroS × MacroS × MacroS) → (Bool × Bool) → MacroS`
   with `macroVacant : Set MacroS` and `creatingFlag : MacroS → Sec12.Dir → Bool`, whenever a
   clean colony finishes the compute window with 4-error-correctable `Util` / `Retrieved_±1`
   tracks representing `(uL, u0, uR)` and adjacency `(aL, aR)` at cell address `i : Fin N_util`,
   `computeHook` at `age = procPayloadStart` produces:
   - `newHold.util` equal to the `i`-th codeword symbol of `C_util.enc (fromMacro (evalTr ...))`,
   - `newDoomed = decide (evalTr ... ∈ macroVacant)`,
   - `newGrowing j = if newDoomed then false else creatingFlag (evalTr ...) j`! -/
structure ComputeHookSpec
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {UtilMsg PktMsg MacroS : Type*} [DecidableEq U] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg U N_util)
    (_C_pkt : BurstECC PktMsg PktVal N_pkt)
    (toMacro : MacroCellState UtilMsg PktMsg P_star → MacroS)
    (fromMacroUtil : MacroS → UtilMsg)
    (evalTr : (MacroS × MacroS × MacroS) → (Bool × Bool) → MacroS)
    (macroVacant : Set MacroS) [DecidablePred (· ∈ macroVacant)]
    (creatingFlag : MacroS → Sec12.Dir → Bool) where
  /-- Exact compute-phase timing budget `procPayloadStart - computeStart = R * P* * Q`. -/
  timing_budget :
    prm.ctx.cfg.procPayloadStart - prm.ctx.cfg.computeStart =
      prm.ctx.cfg.R * prm.ctx.cfg.P_star * prm.ctx.cfg.Q
  /-- Predicate certifying that `(sL, s0, sR)` is at the final commit age `procPayloadStart` of a
  clean 3-vote `Compute` run representing macro inputs `(uL, u0, uR)` and adjacency `(aL, aR)` at
  codeword index `i : Fin N_util`. -/
  readyAtCommit :
    ColonyCellState P R U W C MailInfo PktVal →
    ColonyCellState P R U W C MailInfo PktVal →
    ColonyCellState P R U W C MailInfo PktVal →
    MacroCellState UtilMsg PktMsg P_star →
    MacroCellState UtilMsg PktMsg P_star →
    MacroCellState UtilMsg PktMsg P_star →
    (Bool × Bool) → Fin N_util → Prop
  /-- Every `readyAtCommit` state is at `age = procPayloadStart`. -/
  ready_age :
    ∀ sL s0 sR uL u0 uR a i,
      readyAtCommit sL s0 sR uL u0 uR a i → s0.age = prm.ctx.cfg.procPayloadStart
  /-- At commit age `procPayloadStart`, `computeHook` writes the encoded `evalTr` utility symbol,
  `doomed`, and `growing` flags (strictly respecting Condition 13.3). -/
  commit_correct :
    ∀ sL s0 sR uL u0 uR a i,
      readyAtCommit sL s0 sR uL u0 uR a i →
      let (newHold, _, _, newDoomed, newGrowing, _) := prm.computeHook sL s0 sR
      let res := evalTr (toMacro uL, toMacro u0, toMacro uR) a
      newHold.util = C_util.enc (fromMacroUtil res) i ∧
      newDoomed = decide (res ∈ macroVacant) ∧
      (∀ j : Sec12.Dir, newGrowing j = if decide (res ∈ macroVacant) then false else creatingFlag res j)

/-- **Wiring Theorem (`colonyRobustTr_compute_executes_hook`):**
When `selectColonyRule` selects `.computePayload` on a live cell `st0` at `age = procPayloadStart`,
`colonyRobustTr`:
1. Updates `hold`, `tempPayloadToNb`, `work`, `doomed`, `growing`, `plCommands` via `localComputeStep`
   (applying `prm.computeHook` while preserving Condition 13.3);
2. Toggles `tick` (`!tk0`);
3. If `st0.kind = .member ∧ st0.addr = 0`, simultaneously latches `holdRand := rb0` (`Randomize`)! -/
theorem colonyRobustTr_compute_executes_hook
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (sL sR : RobustColonyState P R U W C MailInfo PktVal)
    (st0 : ColonyCellState P R U W C MailInfo PktVal)
    (hlive : st0.isLive) (hage : st0.age = prm.ctx.cfg.procPayloadStart)
    (tk0 hr0 mr0 rb0 : Bool) (a : Bool × Bool)
    (hSel :
      let hnv0 : st0.kind ≠ .vac := ColonyCellState.ne_vac_of_isLive hlive
      let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
      let cL := sanitizeNb vacCell sL
      let cR := sanitizeNb vacCell sR
      let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
      selectColonyRule prm cL c0 cR = .computePayload) :
    let hnv0 : st0.kind ≠ .vac := ColonyCellState.ne_vac_of_isLive hlive
    let s0 := RobustColonyState.mkCell st0 hnv0 tk0 hr0 mr0 rb0
    let cL := sanitizeNb vacCell sL
    let cR := sanitizeNb vacCell sR
    let c0 := { st0 with adj := ⟨effectiveAdj sL s0 a.1, effectiveAdj sR s0 a.2⟩ }
    let res := colonyRobustTr prm vacCell (sL, s0, sR) a
    res.toColonyCell vacCell = localComputeStep prm cL c0 cR ∧
    SatisfiesCond13_3_Cell (res.toColonyCell vacCell).toBase ∧
    res.getTick = !tk0 ∧
    (st0.kind = .member → st0.addr = 0 → res.getHoldRand = rb0) := by
  intro hnv0 s0 cL cR c0 res
  have hstep_eq : colonyStep prm cL c0 cR = localComputeStep prm cL c0 cR := by
    unfold colonyStep
    rw [hSel]
    unfold applyColonyRule
    simp only [c0, ColonyCellState.isLive, ColonyCellState.kind] at hlive ⊢
    rw [if_pos hlive]
  have hnv1 : (colonyStep prm cL c0 cR).kind ≠ .vac := by
    rw [hstep_eq, localComputeStep_kind]
    exact hnv0
  have htr : res = RobustColonyState.mkCell (localComputeStep prm cL c0 cR) hnv1 (!tk0)
      (if isRandomizeTrigger prm.ctx.cfg st0 then rb0 else hr0) mr0 false := by
    dsimp only [res]
    have h1 := colonyRobustTr_mkCell_of_nonVac prm vacCell sL sR st0 hnv0 tk0 hr0 mr0 rb0 a hnv1
    have hne_fin : selectColonyRule prm cL c0 cR ≠ .finish := by rw [hSel]; decide
    simp only [hne_fin, false_and, ↓reduceIte] at h1
    change colonyRobustTr prm vacCell (sL, s0, sR) a = _
    rw [h1]
    congr 1
    simp only [RobustColonyState.mkCell, RobustColonyDet.cell.injEq]
    exact ⟨hstep_eq, rfl, rfl, rfl⟩
  rw [htr]
  refine ⟨rfl, localComputeStep_cond13_3 prm cL c0 cR, rfl, fun hmem haddr => ?_⟩
  have htrig : isRandomizeTrigger prm.ctx.cfg st0 := ⟨hmem, haddr, hage⟩
  simp [RobustColonyState.getHoldRand, RobustColonyState.mkCell, htrig]

/-! #### Concrete Inhabited Non-Vacuity Witnesses (Verifying Zero Contradictions!) -/

/-- Canonical minimal valid `ProgramConfig` (`B = 1, Q = 3, Δ = 1, K = 1, R = 1, P* = 1, λ = 1`). -/
def exampleProgramConfig : ProgramConfig where
  B := 1
  Q := 3
  Delta := 1
  K := 1
  R := 1
  P_star := 1
  lam := 1
  hB := by omega
  hQ := by omega
  hDelta := by omega
  hK := by omega
  hR := by omega
  hP := by omega
  hlam_ge := le_rfl
  hlam_lt := by norm_num

/-- Canonical `ConsistencyCtx Unit` on `exampleProgramConfig`. -/
def exampleConsistencyCtx : ConsistencyCtx Unit where
  cfg := exampleProgramConfig
  colorFit := { fit1 := fun _ _ => True, fit2 := fun _ _ => True }
  lmSpec := defaultLocMaintSpec exampleProgramConfig ∅
  gGrowing := fun _ => false

/-- Concrete inhabited `ColonyProgramParams` over `Unit` tracks (`extractMail`-backed
`incomingMail` and Condition-13.3-safe `computeHook`). -/
def exampleColonyParams : ColonyProgramParams Unit Unit Unit Unit Unit Unit Unit where
  ctx := exampleConsistencyCtx
  vacantUtil := fun _ => ()
  mailEndFrom := fun _ _ => 0
  incomingMail := fun _ s0 _ k =>
    match s0.mailTrack (k, .fast) with
    | some _ => { age := some 0, doomed := false, new := false, util := (), payload := (), adj := true }
    | none   => { age := none, doomed := false, new := false, util := (), payload := (), adj := false }
  computeHook := fun _ _ _ => (⟨(), (), ()⟩, fun _ => (), (), false, fun _ => false, [])

/-- **Non-Vacuity Proof 1:** `colonyRobustMedium` is genuinely inhabited (satisfying ALL of
Conditions 10.9, 10.10, 10.11, and `indep_adj_left/right`)! -/
theorem colonyRobustMedium_nonempty :
    Nonempty (Sec10.RobustMedium
      (RobustColonyState Unit Unit Unit Unit Unit Unit Unit)
      (RobustColonyDet Unit Unit Unit Unit Unit Unit Unit)) :=
  ⟨colonyRobustMedium exampleColonyParams
    (mkCleanVacCell_isClean () () () () () ()) 1 1 0 0 one_pos le_rfl le_rfl le_rfl⟩

/-- **Non-Vacuity Proof 2:** `IncomingMailSpec` is genuinely inhabited on `exampleColonyParams`! -/
theorem incomingMailSpec_nonempty :
    Nonempty (IncomingMailSpec exampleColonyParams) :=
  ⟨{ defaultUtil := ()
     defaultPkt := ()
     extractMail := fun _ pkt =>
       match pkt with
       | some _ => some { age := some 0, doomed := false, new := false, util := (), payload := (), adj := true }
       | none   => none
     mailTrack_only := fun _ _ _ _ _ _ _ h0 _ => by
       funext k; simp [exampleColonyParams, h0]
     empty_tracks := fun _ s0 _ k _ h0 _ => by
       simp [exampleColonyParams, h0]
     delivers_packet := fun _ s0 _ k m hm => by
       cases hp : s0.mailTrack (k, .fast) with
       | none => simp [hp] at hm
       | some pkt =>
         simp only [hp, Option.some.injEq] at hm
         simp [exampleColonyParams, hp, ← hm] }⟩

/-- **Non-Vacuity Proof 3:** `ComputeHookSpec` is genuinely inhabited on `exampleColonyParams`
(with exact timing budget `procPayloadStart - computeStart = R * P* * Q` proved from
`ProgramConfig.procPayloadStart_eq`!) -/
theorem computeHookSpec_nonempty :
    let C_u : BurstECC Unit Unit 1 :=
      { enc := fun _ _ => (), dec := fun _ => (), vac := (), t := 0, dec_correct := fun _ _ _ => rfl }
    let C_p : BurstECC Unit Unit 1 :=
      { enc := fun _ _ => (), dec := fun _ => (), vac := (), t := 0, dec_correct := fun _ _ _ => rfl }
    Nonempty (ComputeHookSpec exampleColonyParams (P_star := 1) C_u C_p
      (fun _ => ()) (fun _ => ()) (fun _ _ => ()) (∅ : Set Unit) (fun _ _ => false)) := by
  intro C_u C_p
  refine ⟨{ timing_budget := ?_
            readyAtCommit := fun _ s0 _ _ _ _ _ _ => s0.age = exampleProgramConfig.procPayloadStart
            ready_age := fun _ _ _ _ _ _ _ _ h => h
            commit_correct := fun _ _ _ _ _ _ _ _ _ => by
              simp [exampleColonyParams, C_u] }⟩
  have hp := exampleProgramConfig.procPayloadStart_eq
  dsimp [exampleColonyParams, exampleConsistencyCtx]
  omega

end ComputeAndMailSeam

end Gacs.ColonyRobustMedium
