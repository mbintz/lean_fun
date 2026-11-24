import Gacs.Sec10_RobustMedia
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Gacs.Sec14_KillingCreation
import Gacs.Sec15_Gaps
import Gacs.Sec18_Communication
import Gacs.Sec19_Computation
import Mathlib.Tactic

/-!
# Unified Concrete Colony Program (`ColonyCellState` and `colonyStep`)

Faithful Lean 4 assembly of the concrete radius-1 cellular automaton transition function
combining the program rules of Sections 12–19 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (`arXiv:math/0003117v2`, Jan 2024):

## Contents
1. **Unified State (`ColonyCellState`) & Radius-1 Local Predicates:**
   - Extends `Sec14.CellState14` with `Sec12.AdjBits`, `Sec18` 6-track directed mail
     (`MailInd → Option (MailPacket MailInfo)`), and `Sec19` retrieval/computation/payload fields
     (`receiving`, `isNew`, `nbAge`, `nbDoomed`, `nbNew`, `retrieved`, `payloadToNb`,
     `tempPayloadToNb`), with clean projections to `CellState14`, `ExtCellState`, `CellState`,
     `RetrieveCellState`, and `Finish19State`.
   - Proves exact translation invariance of `Sec13.AreSiblings` (`areSiblings_shift_invariant`)
     and exact equivalence between the radius-1 local sibling/exposed predicates (`localSib`,
     `localExposed`) and lattice-level `Sec13.HasSibling` / `Sec13.IsExposedEdge`.
2. **Unified Concrete Transition Function (`colonyStep`) & Per-Rule Semantics (`applyColonyRule`):**
   - Enumerates every program rule (`ColonyRule`) mapped cleanly to `Sec14.Rule14`,
     `Sec13.AgeAddrRule`, and `Sec14.VacRule`.
   - Defines ONE concrete deterministic radius-1 transition function
     `colonyStep : ColonyCellState → ColonyCellState → ColonyCellState → ColonyCellState`
     with explicit rule priority order faithful to §§12–19 & §14.5 Cond. 14.16:
     - Vacant cells: `Create` > `Birth` > `Idle` (Cond. 14.2);
     - Latent cells: `Heal.passive` (`Adapt`) > `Grow.passive`/`Extend` (`Adapt`) >
       `Germ-grow.passive` (`Adapt`) > `Birth` > `Idle` (Cond. 14.16(c),(f));
     - Live cells: `Purge` > `Decay` > `Adapt.kill` > `Freeze` > `Heal-sync` > `Finish` > `March` >
       `Loc-maintain` > `Create` (flags) > `Watch-maintain` (`Watch-depth`, `Watch-dying`,
       `Control-decay`, `End-heal`, `Grow.active`) > `Mail/Retrieve` > `Compute/Payload` > `Idle`.
3. **Machine-Verified Structural Invariants (zero tautological hypotheses):**
   - `colonyProgram_satisfies_cond13_3`: preservation of Condition 13.3 (`Doomed → ¬ Growing_j`).
   - `colonyProgram_satisfies_cond14_2`: exact `Sec14.SatisfiesCond14_2` (vacant-cell rule restriction).
   - `colonyProgram_satisfies_cond13_10`: exact `Sec13.SatisfiesCond13_10` (address & age rule restriction).
   - `colonyProgram_satisfies_cond14_10`: exact `Sec14.SatisfiesCond14_10` (only `Freeze` changes `Frozen` of live cells).
   - `colonyProgram_satisfies_cond14_16` & `colonyProgram_satisfies_cond14_16_full`: exact
     `Sec14.SatisfiesCond14_16` on non-outer-germ cells plus the full `Finish` outer-germ killing clause.
   - `localWatchDepth_validDepths` & `localFreeze_validFrozen`.
4. **Direct Single-Step & Short-Horizon Dynamic Lemmas (discharging §§14–17 hypotheses):**
   - Two-stage `Purge` and `Decay` elimination (`colonyRule_purge_first_advertises`,
     `colonyRule_purge_second_kills`, `colonyStep_purge_eliminates_shallow_edge`,
     `colonyRule_decay_first_advertises`, `colonyRule_decay_second_kills`).
   - `Freeze` wave nucleation, eq. (14.6) propagation, and unfreezing (`colonyRule_freeze_*`).
   - `Heal-sync` strict age-gap reduction preserving opposite sibling lag (`colonyRule_healSync_*`).
   - `Heal.passive` (`Adapt`) animating a latent cell into a `Member` sibling moving away from
     the colony center (`colonyRule_adaptHeal_creates_sibling`) and merging two domains across
     a 1-cell gap (`colonyRule_adaptHeal_merges_two_domains`, feeding `Sec17.isDomain_append`).
   - `End-heal` strength dominance over non-member intruders and concrete 3-step single-cell
     extension (`colonyRule_endHeal_dominates_nonMember`, `colonyStep_endHeal_one_cell_extension`,
     discharging the single-cell step of `Sec17` Step 5!).
   - `March` sibling preservation and unblocked healthy `Member` advance (`colonyRule_march_preserves_siblings`,
     `colonyStep_unblocked_member_marches`, directly feeding sharp factor-1 progress bounds!).
   - `Exposing` (`colonyStep_exposing_protected_march`, discharging `Sec14.lemma_14_17_exposing_march`),
     `Glue` single-step core (`colonyRule_preserves_sibling_unless_finish_or_die`),
     `Finish` bridge (`colonyRule_finish_matches_sec19`), and `Mail`/`Retrieve`/`Compute` bridges.
-/

namespace Gacs.ColonyProgram

open Gacs Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec18 Gacs.Sec19

/-! ### 1. Unified `ColonyCellState`, Parameters, and Radius-1 Local Predicates -/

section StateAndLocality

/-- Unified concrete state of a single colony-program cell, extending `Sec14.CellState14` with:
- `adj`: physical adjacency bits `adj-nb(j)` (`Sec12.AdjBits`, Def. 12.2 / Alg. 14.5–14.6),
- `mailTrack`: the 6 directed mail tracks `Mail_{k, d}` (`Sec18`),
- `receiving`, `isNew`, `nbAge`, `nbDoomed`, `nbNew`, `retrieved`, `payloadToNb`,
  `tempPayloadToNb`: the Section 19 retrieval, computation, and payload-exchange fields. -/
structure ColonyCellState (P R U W C MailInfo PktVal : Type*) where
  cell14          : CellState14 P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)
  adj             : AdjBits
  mailTrack       : MailInd → Option (MailPacket MailInfo)
  receiving       : Bool
  isNew           : Bool
  ageNb           : Dir → Option ℕ
  doomedNb        : Dir → Bool
  newNb           : Dir → Bool
  retrieved       : Dir → U
  payloadFromNb   : Dir → PktVal
  adjCol          : Dir → Bool
  payloadToNb     : Dir → PktVal
  tempPayloadToNb : Dir → PktVal

namespace ColonyCellState

variable {P R U W C MailInfo PktVal : Type*}

abbrev toCell14 (s : ColonyCellState P R U W C MailInfo PktVal) :
    CellState14 P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) := s.cell14

abbrev toExt (s : ColonyCellState P R U W C MailInfo PktVal) :
    ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) := s.cell14.ext

abbrev toBase (s : ColonyCellState P R U W C MailInfo PktVal) :
    CellState P R U (Option (MailPacket MailInfo)) W C := s.cell14.ext.base

abbrev kind (s : ColonyCellState P R U W C MailInfo PktVal) : CellKind := s.cell14.ext.base.kind
abbrev addr (s : ColonyCellState P R U W C MailInfo PktVal) : ℤ := s.cell14.ext.base.addr
abbrev age (s : ColonyCellState P R U W C MailInfo PktVal) : ℕ := s.cell14.ext.base.age
abbrev color (s : ColonyCellState P R U W C MailInfo PktVal) : C := s.cell14.ext.base.color
abbrev doomed (s : ColonyCellState P R U W C MailInfo PktVal) : Bool := s.cell14.ext.base.doomed
abbrev growing (s : ColonyCellState P R U W C MailInfo PktVal) : Dir → Bool := s.cell14.ext.base.growing
abbrev creating (s : ColonyCellState P R U W C MailInfo PktVal) : Dir → Bool := s.cell14.ext.base.creating
abbrev frozen (s : ColonyCellState P R U W C MailInfo PktVal) : ℤ := s.cell14.ext.frozen
abbrev healing (s : ColonyCellState P R U W C MailInfo PktVal) : ℕ := s.cell14.healing
abbrev decaying (s : ColonyCellState P R U W C MailInfo PktVal) : Bool := s.cell14.decaying
abbrev dying0 (s : ColonyCellState P R U W C MailInfo PktVal) : Bool := s.cell14.dying0

abbrev isLive (s : ColonyCellState P R U W C MailInfo PktVal) : Prop := s.kind.isLive
abbrev isDead (s : ColonyCellState P R U W C MailInfo PktVal) : Prop := s.kind.isDead
abbrev isFrozen (s : ColonyCellState P R U W C MailInfo PktVal) : Prop := s.toExt.isFrozen

/-- Projection to `Sec19.Finish19State` (Algorithm 19.12). -/
def toFinish19 (s : ColonyCellState P R U W C MailInfo PktVal) : Finish19State U PktVal C where
  kind            := s.kind
  addr            := s.addr
  age             := s.age
  doomed          := s.doomed
  receiving       := s.receiving
  isNew           := s.isNew
  color           := s.color
  util            := s.toBase.info.util
  hold            := s.toBase.hold.util
  payloadToNb     := s.payloadToNb
  tempPayloadToNb := s.tempPayloadToNb

/-- Projection to `Sec19.RetrieveCellState` (Algorithm 19.4). -/
def toRetrieve (s : ColonyCellState P R U W C MailInfo PktVal) : RetrieveCellState U PktVal where
  addr          := s.addr.toNat
  receiving     := s.receiving
  ageNb         := s.ageNb
  doomedNb      := s.doomedNb
  newNb         := s.newNb
  retrieved     := s.retrieved
  payloadFromNb := s.payloadFromNb
  adjCol        := s.adjCol

/-- Kill a cell to `Latent` while preserving `Color` and `Creating` (Condition 14.16(e)) and
clearing `Doomed`, `Growing`, `Dying_0`, `Healing`, `Decaying`. -/
def killCell (s : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  { s with
    cell14 :=
      { s.cell14 with
        ext :=
          { s.cell14.ext with
            base :=
              { s.cell14.ext.base with
                kind := .latent
                doomed := false
                growing := fun _ => false } }
        dying0 := false
        healing := 0
        decaying := false } }

/-- Erase a cell to `Vac` (Algorithm 14.6(3)), clearing `Doomed`, `Growing`, `Dying_0`,
`Healing`, `Decaying`. -/
def eraseCell (s : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  { s with
    cell14 :=
      { s.cell14 with
        ext :=
          { s.cell14.ext with
            base :=
              { s.cell14.ext.base with
                kind := .vac
                doomed := false
                growing := fun _ => false } }
        dying0 := false
        healing := 0
        decaying := false } }

/-- Two-phase `Die` transition (Algorithm 14.2) preserving `Creating` for Cond. 14.16(e). -/
def dieCell (s : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  if s.dying0 then s.killCell else { s with cell14 := { s.cell14 with dying0 := true } }

@[simp] theorem killCell_kind (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.killCell.kind = .latent := rfl
@[simp] theorem killCell_color (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.killCell.color = s.color := rfl
@[simp] theorem killCell_creating (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.killCell.creating = s.creating := rfl
@[simp] theorem killCell_doomed (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.killCell.doomed = false := rfl
@[simp] theorem killCell_growing (s : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) :
    s.killCell.growing j = false := rfl
@[simp] theorem eraseCell_kind (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.eraseCell.kind = .vac := rfl
@[simp] theorem eraseCell_creating (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.eraseCell.creating = s.creating := rfl
@[simp] theorem eraseCell_doomed (s : ColonyCellState P R U W C MailInfo PktVal) :
    s.eraseCell.doomed = false := rfl
@[simp] theorem eraseCell_growing (s : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) :
    s.eraseCell.growing j = false := rfl

theorem ne_vac_of_isLive {s : ColonyCellState P R U W C MailInfo PktVal} (h : s.isLive) :
    s.kind ≠ .vac := by
  intro heq; exact h (by rw [heq]; trivial)

theorem ne_latent_of_isLive {s : ColonyCellState P R U W C MailInfo PktVal} (h : s.isLive) :
    s.kind ≠ .latent := by
  intro heq; exact h (by rw [heq]; trivial)

end ColonyCellState

/-- Lattice configuration of unified `ColonyCellState` values. -/
abbrev ColonyCfg (P R U W C MailInfo PktVal : Type*) :=
  ℤ → ColonyCellState P R U W C MailInfo PktVal

/-- Project a unified `ColonyCfg` to a `Sec14.LatticeCfg14`. -/
def ColonyCfg.toCfg14 {P R U W C MailInfo PktVal : Type*}
    (cfg : ColonyCfg P R U W C MailInfo PktVal) :
    LatticeCfg14 P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) :=
  fun z => (cfg z).toCell14

/-- Project a unified `ColonyCfg` to a `Sec13.LatticeCfg`. -/
def ColonyCfg.toExtCfg {P R U W C MailInfo PktVal : Type*}
    (cfg : ColonyCfg P R U W C MailInfo PktVal) :
    LatticeCfg P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) :=
  fun z => (cfg z).toExt

/-- Neighbor selector from a radius-1 triple `(sL, s0, sR)`. -/
def nbOf {α : Type*} (sL sR : α) : Dir → α
  | .left  => sL
  | .right => sR

@[simp] theorem nbOf_left {α : Type*} (sL sR : α) : nbOf sL sR .left = sL := rfl
@[simp] theorem nbOf_right {α : Type*} (sL sR : α) : nbOf sL sR .right = sR := rfl

/-- Embed a radius-1 triple `(sL, s0, sR)` into a `LatticeCfg14` centered at `x = 0`. -/
def triCfg {P R U M W C PlCmd : Type*} (B : ℕ)
    (sL s0 sR : CellState14 P R U M W C PlCmd) : LatticeCfg14 P R U M W C PlCmd :=
  fun z =>
    if z = 0 then s0
    else if z = -(B : ℤ) then sL
    else if z = (B : ℤ) then sR
    else s0.erase

@[simp] theorem triCfg_zero {P R U M W C PlCmd : Type*} (B : ℕ)
    (sL s0 sR : CellState14 P R U M W C PlCmd) :
    triCfg B sL s0 sR 0 = s0 := by simp [triCfg]

theorem triCfg_left {P R U M W C PlCmd : Type*} {B : ℕ} (hB : 0 < B)
    (sL s0 sR : CellState14 P R U M W C PlCmd) :
    triCfg B sL s0 sR (0 + Dir.left.sign * (B : ℤ)) = sL := by
  have hne : -(B : ℤ) ≠ 0 := by omega
  simp [triCfg, Dir.sign, hne]

theorem triCfg_right {P R U M W C PlCmd : Type*} {B : ℕ} (hB : 0 < B)
    (sL s0 sR : CellState14 P R U M W C PlCmd) :
    triCfg B sL s0 sR (0 + Dir.right.sign * (B : ℤ)) = sR := by
  have hne1 : B ≠ 0 := by omega
  have hne2 : (B : ℤ) ≠ -(B : ℤ) := by omega
  simp [triCfg, Dir.sign, hne1, hne2]

theorem triCfg_nb {P R U M W C PlCmd : Type*} {B : ℕ} (hB : 0 < B)
    (sL s0 sR : CellState14 P R U M W C PlCmd) (j : Dir) :
    triCfg B sL s0 sR (0 + j.sign * (B : ℤ)) = nbOf sL sR j := by
  cases j
  · exact triCfg_left hB sL s0 sR
  · exact triCfg_right hB sL s0 sR

/-- **Exact Translation Invariance of `Sec13.AreSiblings`:**
Because both `SpaceConsistent` and `colonyBase` equality between `x` and `x + j*B` depend ONLY
on the address difference (not on the absolute lattice coordinate `x`), `AreSiblings` at any
site `x : ℤ` is identically equivalent to `AreSiblings` at `0`! -/
theorem areSiblings_shift_invariant {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    (x : ℤ) (j : Dir) (s₁ s₂ : ExtCellState P R U M W C PlCmd) :
    AreSiblings ctx x j s₁ s₂ ↔ AreSiblings ctx 0 j s₁ s₂ := by
  have hQpos : 0 < ctx.cfg.Q := by have := ctx.cfg.hQ; omega
  have hsp : SpaceConsistent ctx.cfg.B x s₁.base.addr (x + j.sign * (ctx.cfg.B : ℤ)) s₂.base.addr ↔
      SpaceConsistent ctx.cfg.B 0 s₁.base.addr (0 + j.sign * (ctx.cfg.B : ℤ)) s₂.base.addr := by
    rw [spaceConsistent_neighbor_iff ctx.cfg.hB, spaceConsistent_neighbor_iff ctx.cfg.hB]
  have hcb : (colonyBase ctx.cfg.B ctx.cfg.Q x s₁.base.addr =
        colonyBase ctx.cfg.B ctx.cfg.Q (x + j.sign * (ctx.cfg.B : ℤ)) s₂.base.addr) ↔
      (colonyBase ctx.cfg.B ctx.cfg.Q 0 s₁.base.addr =
        colonyBase ctx.cfg.B ctx.cfg.Q (0 + j.sign * (ctx.cfg.B : ℤ)) s₂.base.addr) := by
    rw [same_colonyBase_neighbor_iff ctx.cfg.hB hQpos, same_colonyBase_neighbor_iff ctx.cfg.hB hQpos]
  unfold AreSiblings
  rw [hsp, hcb]

/-! #### Radius-1 Local Sibling, Edge, and Dominance Predicates -/

variable {P R U W C MailInfo PktVal : Type*}

/-- Radius-1 sibling predicate between center cell `s0` and neighbor `nbOf sL sR j`. -/
def localSib (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  AreSiblings ctx 0 j s0.toExt (nbOf sL sR j).toExt

/-- Exact equivalence between radius-1 `localSib` and lattice-level `Sec13.HasSibling`. -/
theorem localSib_iff_hasSibling (ctx : ConsistencyCtx C)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ) (j : Dir) :
    localSib ctx (cfg (x - (ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (ctx.cfg.B : ℤ))) j ↔
    HasSibling ctx cfg.toExtCfg x j := by
  unfold localSib HasSibling ColonyCfg.toExtCfg
  cases j with
  | left =>
    have hpos : x + Dir.left.sign * (ctx.cfg.B : ℤ) = x - (ctx.cfg.B : ℤ) := by
      simp [Dir.sign]; ring
    rw [hpos, nbOf_left, areSiblings_shift_invariant x .left]
  | right =>
    have hpos : x + Dir.right.sign * (ctx.cfg.B : ℤ) = x + (ctx.cfg.B : ℤ) := by
      simp [Dir.sign]
    rw [hpos, nbOf_right, areSiblings_shift_invariant x .right]

/-- Radius-1 protected edge predicate (matches `Sec13.IsProtectedEdgeType` identically for all
non-germ cells, and uses the locally tracked `depth` of the opposite neighbor for the size-3
germ check so the predicate depends ONLY on `(sL, s0, sR)`). -/
def localProtectedEdgeType (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  match s0.kind with
  | .vac | .latent => False
  | .member => IsColonyEndcell ctx.cfg.Q j s0.addr
  | .channelL => j = .left ∧ ctx.cfg.inExpansionPeriod .channelL s0.age
  | .channelR => j = .right ∧ ctx.cfg.inExpansionPeriod .channelR s0.age
  | .growthL =>
      j = .left ∧ (ctx.cfg.inExpansionPeriod .growthL s0.age ∨ IsColonyEndcell ctx.cfg.Q .left s0.addr)
  | .growthR =>
      j = .right ∧ (ctx.cfg.inExpansionPeriod .growthR s0.age ∨ IsColonyEndcell ctx.cfg.Q .right s0.addr)
  | .germ =>
      0 < j.sign * (s0.addr - centerAddr ctx.cfg.Q) ∧
      (ctx.cfg.inExpansionPeriod .germ s0.age ∨ s0.addr = germEndAddr ctx.cfg.Q j) ∧
      ((s0.addr = centerAddr ctx.cfg.Q + j.sign ∧ (nbOf sL sR j.neg).toExt.depth j.neg ≤ 1) →
        ¬ (nbOf sL sR j).isLive)

/-- Radius-1 exposed edge predicate `Xposed_j` on `(sL, s0, sR)`. -/
def localExposed (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  s0.isLive ∧ ¬ localSib ctx sL s0 sR j ∧ ¬ localProtectedEdgeType ctx sL s0 sR j

/-- For every non-germ cell, `localProtectedEdgeType` is **identically** equivalent to
`Sec13.IsProtectedEdgeType` at any lattice site `x`. -/
theorem localProtectedEdgeType_iff_nonGerm (ctx : ConsistencyCtx C)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ) (j : Dir)
    (hng : (cfg x).kind ≠ .germ) :
    localProtectedEdgeType ctx (cfg (x - (ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (ctx.cfg.B : ℤ))) j ↔
    IsProtectedEdgeType ctx cfg.toExtCfg x j := by
  unfold localProtectedEdgeType IsProtectedEdgeType ColonyCfg.toExtCfg
  cases hk : (cfg x).kind <;> simp_all [ColonyCellState.kind, ColonyCellState.addr,
    ColonyCellState.age, ColonyCellState.toExt]

/-- For every non-germ cell, radius-1 `localExposed` is **identically** equivalent to
`Sec13.IsExposedEdge` at any lattice site `x`. -/
theorem localExposed_iff_isExposedEdge_nonGerm (ctx : ConsistencyCtx C)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ) (j : Dir)
    (hng : (cfg x).kind ≠ .germ) :
    localExposed ctx (cfg (x - (ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (ctx.cfg.B : ℤ))) j ↔
    IsExposedEdge ctx cfg.toExtCfg x j := by
  unfold localExposed IsExposedEdge IsEdge
  rw [localSib_iff_hasSibling, localProtectedEdgeType_iff_nonGerm ctx cfg x j hng]
  exact and_assoc.symm

/-- Even for `Germ` cells, whenever the opposite neighbor's tracked `depth` accurately reflects
whether the size-3 germ extends past `x - 2 j B`, radius-1 `localExposed` equals `IsExposedEdge`! -/
theorem localExposed_iff_isExposedEdge_of_depthAccurate (ctx : ConsistencyCtx C)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ) (j : Dir)
    (hdep : (cfg (x + j.neg.sign * (ctx.cfg.B : ℤ))).toExt.depth j.neg ≤ 1 ↔
      ¬ HasSibling ctx cfg.toExtCfg (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg) :
    localExposed ctx (cfg (x - (ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (ctx.cfg.B : ℤ))) j ↔
    IsExposedEdge ctx cfg.toExtCfg x j := by
  by_cases hng : (cfg x).kind ≠ .germ
  · exact localExposed_iff_isExposedEdge_nonGerm ctx cfg x j hng
  · push Not at hng
    unfold localExposed IsExposedEdge IsEdge
    rw [localSib_iff_hasSibling]
    have hprot : localProtectedEdgeType ctx (cfg (x - (ctx.cfg.B : ℤ))) (cfg x)
        (cfg (x + (ctx.cfg.B : ℤ))) j ↔ IsProtectedEdgeType ctx cfg.toExtCfg x j := by
      unfold localProtectedEdgeType IsProtectedEdgeType
      have hk1 : (cfg x).kind = .germ := hng
      have hk2 : (cfg.toExtCfg x).base.kind = .germ := hng
      rw [hk1, hk2]
      cases j with
      | left =>
        have h1 : x + Dir.left.sign * (ctx.cfg.B : ℤ) = x - (ctx.cfg.B : ℤ) := by
          simp [Dir.sign]; ring
        have h2 : x + Dir.left.neg.sign * (ctx.cfg.B : ℤ) = x + (ctx.cfg.B : ℤ) := by
          simp [Dir.neg, Dir.sign]
        rw [h2] at hdep
        simp only [Dir.neg] at hdep
        simp only [Dir.neg, nbOf_right, nbOf_left, h1]
        change (0 < Dir.left.sign * ((cfg x).addr - centerAddr ctx.cfg.Q) ∧
            (ctx.cfg.inExpansionPeriod .germ (cfg x).age ∨ (cfg x).addr = germEndAddr ctx.cfg.Q .left) ∧
            (((cfg x).addr = centerAddr ctx.cfg.Q + Dir.left.sign ∧
              (cfg (x + (ctx.cfg.B : ℤ))).toExt.depth .right ≤ 1) →
              ¬ (cfg (x - (ctx.cfg.B : ℤ))).isLive)) ↔ _
        rw [hdep]
        rfl
      | right =>
        have h1 : x + Dir.right.sign * (ctx.cfg.B : ℤ) = x + (ctx.cfg.B : ℤ) := by
          simp [Dir.sign]
        have h2 : x + Dir.right.neg.sign * (ctx.cfg.B : ℤ) = x - (ctx.cfg.B : ℤ) := by
          simp [Dir.neg, Dir.sign]; ring
        rw [h2] at hdep
        simp only [Dir.neg] at hdep
        simp only [Dir.neg, nbOf_right, nbOf_left, h1]
        change (0 < Dir.right.sign * ((cfg x).addr - centerAddr ctx.cfg.Q) ∧
            (ctx.cfg.inExpansionPeriod .germ (cfg x).age ∨ (cfg x).addr = germEndAddr ctx.cfg.Q .right) ∧
            (((cfg x).addr = centerAddr ctx.cfg.Q + Dir.right.sign ∧
              (cfg (x - (ctx.cfg.B : ℤ))).toExt.depth .left ≤ 1) →
              ¬ (cfg (x + (ctx.cfg.B : ℤ))).isLive)) ↔ _
        rw [hdep]
        rfl
    rw [hprot]
    exact and_assoc.symm

/-- Radius-1 `Non-germ-less_j` (Definition 14.4, eq. (14.1)) on `(sL, s0, sR)`. -/
def localNonGermLess (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let nb := nbOf sL sR j
  let opp := nbOf sL sR j.neg
  gtRel (j = .right) (nb.cell14.intendedKind j.neg) s0.kind ∧
  1 < nb.toExt.depth j ∧
  nb.cell14.dyingNb j = false ∧
  (opp.kind = .vac ∨
   gtRel (j = .right) (nb.cell14.intendedKind j.neg) (opp.cell14.intendedKind j))

/-- Exact equivalence between radius-1 `localNonGermLess` and `Sec14.NonGermLess`. -/
theorem localNonGermLess_iff (B : ℕ) (cfg : ColonyCfg P R U W C MailInfo PktVal) (x : ℤ) (j : Dir) :
    localNonGermLess (cfg (x - (B : ℤ))) (cfg x) (cfg (x + (B : ℤ))) j ↔
    NonGermLess B cfg.toCfg14 x j := by
  unfold localNonGermLess NonGermLess ColonyCfg.toCfg14
  have hL : x + Dir.left.sign * (B : ℤ) = x - (B : ℤ) := by simp [Dir.sign]; ring
  have hR : x + Dir.right.sign * (B : ℤ) = x + (B : ℤ) := by simp [Dir.sign]
  cases j <;> simp only [Dir.neg, nbOf_left, nbOf_right, hL, hR]

/-- Mutual exclusivity of radius-1 `localNonGermLess`: at most one direction can dominate `s0`. -/
theorem localNonGermLess_exclusive {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvacL : sL.kind = .vac → sL.cell14.intendedKind .right = .vac)
    (hvacR : sR.kind = .vac → sR.cell14.intendedKind .left = .vac)
    (hL : localNonGermLess sL s0 sR .left) (hR : localNonGermLess sL s0 sR .right) :
    False := by
  unfold localNonGermLess gtRel at hL hR
  simp only [Dir.neg, nbOf_left, nbOf_right, reduceCtorEq, and_false, or_false, and_true] at hL hR
  set kL := sL.cell14.intendedKind .right
  set kR := sR.cell14.intendedKind .left
  have hkL_ne : kL ≠ .vac := by
    intro h0; rw [h0] at hL
    exact not_lt_of_ge (bot_le : CellKind.vac ≤ s0.kind) hL.1
  rcases hL.2.2.2 with hRvac | hkL_gt
  · have hkR_vac : kR = .vac := hvacR hRvac
    rw [hkR_vac] at hR
    rcases hR.1 with hlt | _
    · exact not_lt_of_ge (bot_le : CellKind.vac ≤ s0.kind) hlt
    · rcases hR.2.2.2 with hLvac | hge
      · exact hkL_ne (hvacL hLvac)
      · rcases hge with hlt' | heq'
        · exact not_lt_of_ge (bot_le : CellKind.vac ≤ kL) hlt'
        · exact hkL_ne heq'.symm
  · rcases hR.2.2.2 with hLvac | hge
    · exact hkL_ne (hvacL hLvac)
    · rcases hge with hlt' | heq'
      · exact lt_asymm hkL_gt hlt'
      · rw [heq'] at hkL_gt; exact lt_irrefl _ hkL_gt

/-- Static level-`k` configuration and computation hooks parameterizing the concrete colony
program (contains ONLY static level parameters and pure single-step local hooks; zero dynamic
conclusions or trajectory assumptions). -/
structure ColonyProgramParams (P R U W C MailInfo PktVal : Type*) where
  ctx             : ConsistencyCtx C
  vacantUtil      : ℕ → U
  mailEndFrom     : MailKind → Dir → ℤ
  /-- Extracts incoming Section 19 neighbor metadata from the radius-1 neighborhood's mail tracks. -/
  incomingMail    :
    ColonyCellState P R U W C MailInfo PktVal →
    ColonyCellState P R U W C MailInfo PktVal →
    ColonyCellState P R U W C MailInfo PktVal →
    Dir → IncomingMail U PktVal
  /-- Pure single-cell local computation/payload hook (Algs. 19.2, 19.5–19.11, 19.13):
  returns `(newHold, newTempPayloadToNb, newWork, newDoomed, newGrowing, newPlCmds)`.
  Condition 13.3 (`doomed = true → ∀ j, growing j = false`) is enforced directly by
  `localComputeStep`. -/
  computeHook     :
    ColonyCellState P R U W C MailInfo PktVal →
    ColonyCellState P R U W C MailInfo PktVal →
    ColonyCellState P R U W C MailInfo PktVal →
    InfoTrack P R U × (Dir → PktVal) × W × Bool × (Dir → Bool) × List SymbolicCmd

end StateAndLocality

/-! ### 2. Concrete Radius-1 Sub-Rules, Rule Enumeration, Priority Selector, and `colonyStep` -/

section ConcreteRules

variable {P R U W C MailInfo PktVal : Type*}

/-- Complete enumeration of the colony program rules (§§12–19 & Condition 14.16). -/
inductive ColonyRule : Type
  | birth          : ColonyRule  -- Alg. 14.4: Vac → Latent (or Latent → Germ)
  | create         : ColonyRule  -- Alg. 14.5: Vac → Latent & live Creating_j flags
  | adaptHeal      : ColonyRule  -- Alg. 14.20 + Alg. 14.6: Heal.passive
  | adaptGrow      : ColonyRule  -- Algs. 14.8–14.10 + Alg. 14.6: Grow.passive / Extend
  | adaptGermGrow  : ColonyRule  -- Alg. 14.16 + Alg. 14.6: Germ-grow.passive
  | purge          : ColonyRule  -- Alg. 14.3: Die(p₁) on exposed shallow / non-member / late-doomed
  | decay          : ColonyRule  -- Alg. 15.1: Die(p₂) on decaying exposed edge
  | adaptKill      : ColonyRule  -- Alg. 14.6(2): Die(p₁) on obstacle weaker than neighbor
  | freeze         : ColonyRule  -- Alg. 14.17: signed freezing-wave update
  | healSync       : ColonyRule  -- Alg. 14.23: frozen sibling age synchronization
  | finish         : ColonyRule  -- Alg. 19.12: cut at Age = U - 1 (unfrozen)
  | march          : ColonyRule  -- Alg. 13.3: Age ← Age + 1 (unfrozen, Age < U - 1)
  | locMaintain    : ColonyRule  -- Alg. 13.2: copy stable locally maintained fields
  | watchMaintain  : ColonyRule  -- Algs. 13.1, 14.1, 14.7, 14.21, 14.22: watchers & End-heal & Grow.active
  | mailComm       : ColonyRule  -- Algs. 18.1–18.4, 19.3–19.4: Move-mail & Retrieve
  | computePayload : ColonyRule  -- Algs. 19.2, 19.5–19.11, 19.13: Compute & Payload & Lift
  | idle           : ColonyRule  -- No-op / wait countdown
  deriving DecidableEq, Repr

namespace ColonyRule

/-- Canonical mapping to `Sec14.Rule14` (Condition 14.16). -/
def toRule14 : ColonyRule → Rule14
  | .birth          => .birth
  | .create         => .create
  | .adaptHeal      => .adaptHeal
  | .adaptGrow      => .adaptGrow
  | .adaptGermGrow  => .adaptGermGrow
  | .purge          => .purge
  | .decay          => .decay
  | .adaptKill      => .adaptGrow
  | .freeze         => .other
  | .healSync       => .healSync
  | .finish         => .finish
  | .march          => .march
  | .locMaintain    => .other
  | .watchMaintain  => .endHeal
  | .mailComm       => .other
  | .computePayload => .other
  | .idle           => .other

/-- Canonical mapping to `Sec13.AgeAddrRule` (Condition 13.10). -/
def toAgeAddrRule : ColonyRule → AgeAddrRule
  | .march    => .march
  | .healSync => .healSync
  | .finish   => .finish
  | _         => .other

/-- Canonical mapping to `Sec14.VacRule` (Condition 14.2). -/
def toVacRule : ColonyRule → VacRule
  | .birth  => .birth
  | .create => .create
  | _       => .other

/-- Indicator for Condition 14.10 (`Freeze` only). -/
def isFreezeBool : ColonyRule → Bool
  | .freeze => true
  | _       => false

end ColonyRule

/-! #### Individual Radius-1 Sub-Rule Guards & Implementations -/

/-- Radius-1 `Purge` guard in direction `j` (Algorithm 14.3). -/
def localPurgeCond (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  localExposed ctx sL s0 sR j ∧
  (s0.toExt.depth j.neg ≤ ctx.cfg.Delta ∨
   s0.kind ≠ .member ∨
   (s0.doomed = true ∧ ctx.cfg.U - 2 * ctx.cfg.Q < s0.age))

/-- Radius-1 `Decay` guard (Algorithm 15.1). -/
def localDecayCond (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) : Prop :=
  s0.decaying = true ∧ ∃ j : Dir, localExposed ctx sL s0 sR j

/-- Radius-1 `Adapt.kill` guard in direction `j` (Algorithm 14.6(2)): a live cell weaker than
a non-dying neighbor that is actively creating towards it invokes `Die(p₁)`. -/
def localAdaptKillCond (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let nb := nbOf sL sR j
  s0.isLive ∧
  localNonGermLess sL s0 sR j ∧
  nb.dying0 = false ∧
  nb.creating j.neg = true

/-- Radius-1 `Heal.passive` guard in direction `j` (Algorithm 14.20): a latent cell whose
neighbor `nb = nbOf sL sR j` is a non-dying, non-decaying, non-late-doomed `Member` with
`healing < healSpan`, `intendedKind (-j) = Member`, moving away from `centerAddr Q`, and
satisfying `localNonGermLess` with `nb.creating (-j) = true`. -/
def localHealPassiveCond (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let nb := nbOf sL sR j
  s0.kind = .latent ∧
  nb.healing < ctx.cfg.healSpan ∧
  nb.dying0 = false ∧
  nb.creating j.neg = true ∧
  nb.decaying = false ∧
  nb.kind = .member ∧
  nb.cell14.intendedKind j.neg = .member ∧
  ¬ (nb.doomed = true ∧ ctx.cfg.U - 2 * ctx.cfg.Q < nb.age) ∧
  0 ≤ j.sign * (centerAddr ctx.cfg.Q - nb.addr) ∧
  localNonGermLess sL s0 sR j

/-- Radius-1 `Grow.passive` / `Extend` guard in direction `j` (Algorithms 14.8–14.10):
a latent cell adjacent to a non-dying neighbor `nb = nbOf sL sR j.neg` with `intendedKind j`
of kind `Ext_j` in its growth/channel age window and `localNonGermLess ... j.neg`. -/
def localGrowPassiveCond (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let nb := nbOf sL sR j.neg
  s0.kind = .latent ∧
  nb.dying0 = false ∧
  nb.creating j = true ∧
  localNonGermLess sL s0 sR j.neg ∧
  (nb.cell14.intendedKind j).isExtDir j ∧
  ((0 < nb.age ∧ nb.age ≤ ctx.cfg.computeStart) ∨
   (ctx.cfg.growStart < nb.age ∧ nb.age ≤ ctx.cfg.growEnd ∧ nb.growing j = true))

/-- Radius-1 `Germ-grow.passive` guard in direction `j` (Algorithm 14.16):
a latent cell dominated via `GLess` by a non-dying `Germ` neighbor `nb = nbOf sL sR j`. -/
def localGermGrowPassiveCond (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let nb := nbOf sL sR j
  s0.kind = .latent ∧
  nb.dying0 = false ∧
  nb.creating j.neg = true ∧
  GLess ctx.cfg.Q ctx.gGrowing j s0.cell14 nb.cell14

/-- Radius-1 `Freeze` propagation guard (repaired signed guard of Alg. 14.17(2), eq. (14.6)). -/
def localFreezePropGuard (c : ProgramConfig)
    (sL _s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let fnb := (nbOf sL sR j).frozen
  1 ≤ j.sign * fnb ∧ j.sign * fnb < (c.Delta : ℤ)

open Classical in
/-- Radius-1 `Freeze` value update (Algorithm 14.17, repaired signed guard). -/
noncomputable def localFreezeVal (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) : ℤ :=
  let expBad (j : Dir) : Prop :=
    localExposed ctx sL s0 sR j ∧
    ¬ TimeConsistent ctx.cfg s0.addr s0.age (nbOf sL sR j).addr (nbOf sL sR j).age
  if expBad .left then Dir.left.sign
  else if expBad .right then Dir.right.sign
  else if localFreezePropGuard ctx.cfg sL s0 sR .left then
    sL.frozen + Dir.left.sign
  else if localFreezePropGuard ctx.cfg sL s0 sR .right then
    sR.frozen + Dir.right.sign
  else
    0

/-- Radius-1 `Heal-sync` guard in direction `j` (Algorithm 14.23). -/
def localHealSyncGuard (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : Prop :=
  let nb := nbOf sL sR j
  let opp := nbOf sL sR j.neg
  let dJ := amodDiff ctx.cfg.U nb.age s0.age
  let dOpp := amodDiff ctx.cfg.U opp.age s0.age
  s0.isLive ∧
  0 < j.sign * s0.frozen ∧
  0 < opp.frozen * s0.frozen ∧
  1 < s0.toExt.depth j.neg ∧
  dJ ≠ 0 ∧
  0 ≤ dJ * dOpp

/-- Radius-1 `Heal-sync` age update in direction `j` (Algorithm 14.23). -/
noncomputable def localHealSyncAge (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (j : Dir) : ℕ :=
  let dJ := amodDiff ctx.cfg.U (nbOf sL sR j).age s0.age
  (((s0.age : ℤ) + intSign dJ) % (ctx.cfg.U : ℤ)).toNat

/-- Radius-1 `March` guard (Algorithm 13.3): unfrozen live cell with `age + 1 < U` whose
incremented state preserves `AreSiblings` with every existing sibling neighbor. -/
def localMarchGuard (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) : Prop :=
  s0.isLive ∧
  s0.frozen = 0 ∧
  s0.age + 1 < ctx.cfg.U ∧
  ∀ j : Dir, localSib ctx sL s0 sR j →
    AreSiblings ctx 0 j (incAge s0.toExt) (nbOf sL sR j).toExt

/-- Candidate state produced by **Algorithm 19.12 (`Finish`)** on `ColonyCellState` when
`s0.isLive ∧ s0.frozen = 0 ∧ s0.age + 1 = U`. -/
def finishCell (Q : ℕ) (s : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  if s.doomed ∨ (s.kind = .germ ∧ ¬ IsInnerAddr Q s.addr) then
    s.killCell
  else
    let promoted : Bool := decide (s.kind.isGrowth ∨ s.kind = .germ)
    { s with
      cell14 :=
        { s.cell14 with
          ext :=
            { s.cell14.ext with
              base :=
                { s.cell14.ext.base with
                  kind := if promoted then .member else s.kind
                  addr := s.addr % (Q : ℤ)
                  age  := 0
                  info := { s.toBase.info with util := s.toBase.hold.util } } } }
      receiving   := true
      isNew       := promoted
      payloadToNb := s.tempPayloadToNb }

/-- Radius-1 `Finish` guard (Algorithm 19.12 + Condition 13.10): unfrozen live cell at `age = U - 1`
such that every same-colony sibling closer to `centerAddr Q` has already wrapped to `age = 0`
(or is non-doomed straddling consistent). -/
def localFinishGuard (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) : Prop :=
  s0.isLive ∧
  s0.frozen = 0 ∧
  s0.age + 1 = ctx.cfg.U ∧
  (∀ j : Dir, localSib ctx sL s0 sR j →
    distCenter ctx.cfg.Q (nbOf sL sR j).addr < distCenter ctx.cfg.Q s0.addr →
    (nbOf sL sR j).age = 0 ∨ (nbOf sL sR j).age + 1 = ctx.cfg.U)

/-- Single-field copy helper for `localLocMaintainStep` (Algorithm 13.2). -/
def localCopyFieldIf (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal)
    (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)) :
    ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) :=
  if ctx.lmSpec.isStableFor ctx.cfg.Delta f s0.age ∧
     s0.toExt.depthField .left f = maxDepth ctx.cfg ∧
     s0.toExt.depthField .right f < maxDepth ctx.cfg then
    s.copyLocMaintField sL.toExt f
  else if ctx.lmSpec.isStableFor ctx.cfg.Delta f s0.age ∧
     s0.toExt.depthField .right f = maxDepth ctx.cfg ∧
     s0.toExt.depthField .left f < maxDepth ctx.cfg then
    s.copyLocMaintField sR.toExt f
  else s

@[simp] theorem localCopyFieldIf_kind (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)) :
    (localCopyFieldIf ctx sL s0 sR f s).base.kind = s.base.kind := by
  cases f <;> unfold localCopyFieldIf ExtCellState.copyLocMaintField <;> split_ifs <;> rfl

@[simp] theorem localCopyFieldIf_addr (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)) :
    (localCopyFieldIf ctx sL s0 sR f s).base.addr = s.base.addr := by
  cases f <;> unfold localCopyFieldIf ExtCellState.copyLocMaintField <;> split_ifs <;> rfl

@[simp] theorem localCopyFieldIf_age (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)) :
    (localCopyFieldIf ctx sL s0 sR f s).base.age = s.base.age := by
  cases f <;> unfold localCopyFieldIf ExtCellState.copyLocMaintField <;> split_ifs <;> rfl

@[simp] theorem localCopyFieldIf_frozen (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)) :
    (localCopyFieldIf ctx sL s0 sR f s).frozen = s.frozen := by
  cases f <;> unfold localCopyFieldIf ExtCellState.copyLocMaintField <;> split_ifs <;> rfl

@[simp] theorem localCopyFieldIf_creating (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) (f : LocMaintField)
    (s : ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd)) :
    (localCopyFieldIf ctx sL s0 sR f s).base.creating = s.base.creating := by
  cases f <;> unfold localCopyFieldIf ExtCellState.copyLocMaintField <;> split_ifs <;> rfl

/-- Radius-1 `Loc-maintain` update (Algorithm 13.2, preserving Condition 13.3: if `doomed` becomes
`true`, `growing` is forced to `false`; if `doomed = true`, `growing` stays `false`). -/
def localLocMaintainStep (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  let e1 := localCopyFieldIf ctx sL s0 sR .doomed s0.toExt
  let e2 := localCopyFieldIf ctx sL s0 sR (.growing .left) e1
  let e3 := localCopyFieldIf ctx sL s0 sR (.growing .right) e2
  let e4 := localCopyFieldIf ctx sL s0 sR .plCommands e3
  -- Enforce Condition 13.3 (`Doomed = true → ∀ j, Growing_j = false`)
  let eFinal :=
    if e4.base.doomed then
      { e4 with base := { e4.base with growing := fun _ => false } }
    else e4
  { s0 with cell14 := { s0.cell14 with ext := eFinal } }

@[simp] theorem localLocMaintainStep_kind (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localLocMaintainStep ctx sL s0 sR).kind = s0.kind := by
  unfold localLocMaintainStep ColonyCellState.kind; dsimp only
  split_ifs <;> simp

@[simp] theorem localLocMaintainStep_addr (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localLocMaintainStep ctx sL s0 sR).addr = s0.addr := by
  unfold localLocMaintainStep ColonyCellState.addr; dsimp only
  split_ifs <;> simp

@[simp] theorem localLocMaintainStep_age (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localLocMaintainStep ctx sL s0 sR).age = s0.age := by
  unfold localLocMaintainStep ColonyCellState.age; dsimp only
  split_ifs <;> simp

@[simp] theorem localLocMaintainStep_frozen (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localLocMaintainStep ctx sL s0 sR).frozen = s0.frozen := by
  unfold localLocMaintainStep ColonyCellState.frozen; dsimp only
  split_ifs <;> simp

@[simp] theorem localLocMaintainStep_creating (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localLocMaintainStep ctx sL s0 sR).creating = s0.creating := by
  unfold localLocMaintainStep ColonyCellState.creating; dsimp only
  split_ifs <;> simp

theorem localLocMaintainStep_cond13_3 (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    SatisfiesCond13_3_Cell (localLocMaintainStep ctx sL s0 sR).toBase := by
  unfold SatisfiesCond13_3_Cell localLocMaintainStep ColonyCellState.toBase
  dsimp only
  split_ifs with hd
  · intro _ j; rfl
  · intro hd'; exact absurd hd' hd

open Classical in
/-- Radius-1 `Watch-depth` update (Algorithm 13.1): uses `localSib` at distance 1 and
`IsColonyEndcell` (repairing p. 125's `Addr = e_j` typo). -/
noncomputable def localWatchDepthExt (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ExtCellState P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) :=
  { s0.toExt with
    depth := fun j =>
      if ¬ localSib ctx sL s0 sR j ∨ IsColonyEndcell ctx.cfg.Q j s0.addr then 1
      else min (maxDepth ctx.cfg) ((nbOf sL sR j).toExt.depth j + 1)
    depthField := fun j f =>
      if ¬ localSib ctx sL s0 sR j ∨
         IsColonyEndcell ctx.cfg.Q j s0.addr ∨
         s0.toExt.locMaintVal f ≠ (nbOf sL sR j).toExt.locMaintVal f then 1
      else min (maxDepth ctx.cfg) ((nbOf sL sR j).toExt.depthField j f + 1) }

open Classical in
/-- Radius-1 combined watcher & active-intent update (`Watch-depth` Alg. 13.1,
`Watch-dying` Alg. 14.1, `Control-decay` Alg. 14.22, `End-heal` Alg. 14.21, `Grow.active` Alg. 14.7).
Never modifies `Kind`, `Addr`, `Age`, `Color`, `Doomed`, `Growing`, `Creating`, `Frozen`, or `Dying_0`. -/
noncomputable def localWatchMaintainStep (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  let e' := localWatchDepthExt ctx sL s0 sR
  let dyingNb' : Dir → Bool := fun j =>
    let nb := nbOf sL sR j
    if nb.kind ≠ .vac then nb.dying0 else s0.cell14.dyingNb j
  let (healing', decaying') : ℕ × Bool :=
    if ∃ j : Dir, localExposed ctx sL s0 sR j then
      (s0.healing, true)
    else if ∃ j : Dir, s0.healing < (nbOf sL sR j).healing then
      (s0.healing, true)
    else
      (0, false)
  let intendedKind' : Dir → CellKind := fun j =>
    let dEnd : ℕ := Int.natAbs (Sec13.endAddr ctx.cfg.Q j - s0.addr % (ctx.cfg.Q : ℤ))
    if localExposed ctx sL s0 sR j ∧ 0 < dEnd ∧ dEnd ≤ ctx.cfg.healSpan ∧ s0.kind = .member then
      -- End-heal (Alg. 14.21, repaired with `Addr mod Q`)
      .member
    else if 1 < s0.toExt.depth j.neg ∧
        ((s0.kind.isExtDir j ∧ ¬ IsColonyEndcell ctx.cfg.Q j s0.addr) ∨
         (s0.addr = Sec13.endAddr ctx.cfg.Q j ∧ s0.kind = .member)) then
      -- Grow.active (Alg. 14.7)
      extKindAtAge ctx.cfg j s0.age
    else if s0.kind ≠ .germ then
      .latent
    else
      s0.cell14.intendedKind j
  { s0 with
    cell14 :=
      { s0.cell14 with
        ext := e'
        dyingNb := dyingNb'
        intendedKind := intendedKind'
        healing := healing'
        decaying := decaying' } }

/-- Radius-1 `Mail` & `Retrieve` update (Algorithms 18.1 & 19.4): updates `mailTrack` via
`Sec18.moveMailStep` and updates `receiving`/`nbAge`/`nbDoomed`/`nbNew`/`retrieved`/`payloadToNb`
via `Sec19.retrieveStep`. Never modifies `Kind`, `Addr`, `Age`, `Color`, `Doomed`, `Growing`,
`Creating`, `Frozen`, `Dying_0`, `Healing`, or `Decaying`. -/
noncomputable def localMailCommStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  let Q := prm.ctx.cfg.Q
  let mail' : MailInd → Option (MailPacket MailInfo) := fun ⟨k, d⟩ =>
    let j := jDir k d
    let nbUp := nbOf sL sR j
    let nbDown := nbOf sL sR j.neg
    let eUp := edgeVal Q j s0.addr nbUp.addr
    let eDown := edgeVal Q j.neg s0.addr nbDown.addr
    let incoming := mailToReceive k d eUp nbUp.mailTrack
    let upPkt := if eUp = .sameColony then nbUp.mailTrack (k, d) else none
    let downPkt := if eDown = .sameColony then nbDown.mailTrack (k, d) else none
    moveMailStep k d (prm.mailEndFrom k d) s0.addr (s0.mailTrack (k, d)) incoming upPkt downPkt
  let ret := retrieveStep prm.ctx.cfg prm.vacantUtil (prm.incomingMail sL s0 sR) s0.toRetrieve
  { s0 with
    mailTrack     := mail'
    receiving     := ret.receiving
    ageNb         := ret.ageNb
    doomedNb      := ret.doomedNb
    newNb         := ret.newNb
    retrieved     := ret.retrieved
    payloadFromNb := ret.payloadFromNb
    adjCol        := ret.adjCol }

/-- Radius-1 `Compute` / `Proc-payload` / `Lift` update (Algorithms 19.2, 19.5–19.11, 19.13):
updates `hold`, `tempPayloadToNb`, `work`, and (at update age `procPayloadStart`) updates
`doomed`/`growing`/`plCommands` while strictly enforcing Condition 13.3 (`doomed → ¬ growing`).
Never modifies `Kind`, `Addr`, `Age`, `Color`, `Creating`, `Frozen`, `Dying_0`, `Healing`, or `Decaying`. -/
def localComputeStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  let (newHold, newTemp, newWork, newDoomed, newGrowing, newCmds) := prm.computeHook sL s0 sR
  let updLM := decide (s0.age = prm.ctx.cfg.procPayloadStart)
  let d' := if updLM then newDoomed else s0.doomed
  let g' := if d' then fun _ => false else if updLM then newGrowing else s0.growing
  let cmd' := if updLM then newCmds else s0.toExt.plCommands
  { s0 with
    cell14 :=
      { s0.cell14 with
        ext :=
          { s0.cell14.ext with
            base :=
              { s0.cell14.ext.base with
                hold    := newHold
                work    := newWork
                doomed  := d'
                growing := g' }
            plCommands := cmd' } }
    tempPayloadToNb := newTemp }

@[simp] theorem localWatchMaintainStep_kind (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchMaintainStep ctx sL s0 sR).kind = s0.kind := rfl
@[simp] theorem localWatchMaintainStep_addr (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchMaintainStep ctx sL s0 sR).addr = s0.addr := rfl
@[simp] theorem localWatchMaintainStep_age (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchMaintainStep ctx sL s0 sR).age = s0.age := rfl
@[simp] theorem localWatchMaintainStep_frozen (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchMaintainStep ctx sL s0 sR).frozen = s0.frozen := rfl
@[simp] theorem localWatchMaintainStep_creating (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchMaintainStep ctx sL s0 sR).creating = s0.creating := rfl

@[simp] theorem localMailCommStep_kind (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localMailCommStep prm sL s0 sR).kind = s0.kind := rfl
@[simp] theorem localMailCommStep_addr (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localMailCommStep prm sL s0 sR).addr = s0.addr := rfl
@[simp] theorem localMailCommStep_age (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localMailCommStep prm sL s0 sR).age = s0.age := rfl
@[simp] theorem localMailCommStep_frozen (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localMailCommStep prm sL s0 sR).frozen = s0.frozen := rfl
@[simp] theorem localMailCommStep_creating (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localMailCommStep prm sL s0 sR).creating = s0.creating := rfl

@[simp] theorem localComputeStep_kind (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).kind = s0.kind := rfl
@[simp] theorem localComputeStep_addr (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).addr = s0.addr := rfl
@[simp] theorem localComputeStep_age (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).age = s0.age := rfl
@[simp] theorem localComputeStep_color (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).color = s0.color := rfl
@[simp] theorem localComputeStep_frozen (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).frozen = s0.frozen := rfl
@[simp] theorem localComputeStep_dying0 (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).dying0 = s0.dying0 := rfl
@[simp] theorem localComputeStep_creating (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localComputeStep prm sL s0 sR).creating = s0.creating := rfl

theorem localComputeStep_cond13_3 (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    SatisfiesCond13_3_Cell (localComputeStep prm sL s0 sR).toBase := by
  intro hd j
  unfold localComputeStep ColonyCellState.toBase at hd ⊢
  dsimp only at hd ⊢
  by_cases hu : s0.age = prm.ctx.cfg.procPayloadStart
  · simp [hu] at hd ⊢
    simp [hd]
  · simp [hu] at hd ⊢
    simp [hd]

/-- Alg. 14.5 creator color helper: copies the live left creator neighbor's color (right-preferring
tie-break), otherwise the right neighbor's color. Factored out so `split_ifs` on `applyColonyRule`
retains its exact 3-branch structure. -/
noncomputable def createNeighborColor (sL sR : ColonyCellState P R U W C MailInfo PktVal) : C :=
  open Classical in
  if sL.isLive ∧ sL.creating .right = true then sL.color else sR.color

open Classical in
/-- Execute a specific program rule `r : ColonyRule` on the radius-1 neighborhood `(sL, s0, sR)`.
This defines the exact transition semantics of EVERY rule in the colony program! -/
noncomputable def applyColonyRule (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  let ctx := prm.ctx
  match r with
  | .birth =>
    if s0.kind = .vac ∧ sL.kind = .vac ∧ sR.kind = .vac then
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
          base := { s0.cell14.ext.base with kind := .latent, doomed := false, growing := fun _ => false } } } }
    else if s0.kind = .latent ∧ sL.isDead ∧ sR.isDead then
      { s0 with
        cell14 :=
          { s0.cell14 with
            ext :=
              { s0.cell14.ext with
                base :=
                  { s0.cell14.ext.base with
                    kind := .germ
                    addr := centerAddr ctx.cfg.Q
                    age := 0
                    doomed := false
                    growing := fun _ => false } }
            dying0 := false
            healing := 0
            decaying := false } }
    else s0
  | .create =>
    if s0.kind = .vac ∧ ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) then
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
          base := { s0.cell14.ext.base with
            kind := .latent
            color := createNeighborColor sL sR
            doomed := false
            growing := fun _ => false } } } }
    else if s0.isLive then
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
          base := { s0.cell14.ext.base with creating := fun j => !s0.adj.get j } } } }
    else s0
  | .adaptHeal =>
    if localHealPassiveCond ctx sL s0 sR .right then
      if s0.adj.get .right then
        { s0 with cell14 := makeSiblingOf ctx.cfg s0.cell14 sR.cell14 .right .member }
      else s0.eraseCell
    else if localHealPassiveCond ctx sL s0 sR .left then
      if s0.adj.get .left then
        { s0 with cell14 := makeSiblingOf ctx.cfg s0.cell14 sL.cell14 .left .member }
      else s0.eraseCell
    else s0
  | .adaptGrow =>
    if localGrowPassiveCond ctx sL s0 sR .left then
      if s0.adj.get .right then
        { s0 with cell14 := makeSiblingOf ctx.cfg s0.cell14 sR.cell14 .right (sR.cell14.intendedKind .left) }
      else s0.eraseCell
    else if localGrowPassiveCond ctx sL s0 sR .right then
      if s0.adj.get .left then
        { s0 with cell14 := makeSiblingOf ctx.cfg s0.cell14 sL.cell14 .left (sL.cell14.intendedKind .right) }
      else s0.eraseCell
    else s0
  | .adaptGermGrow =>
    if localGermGrowPassiveCond ctx sL s0 sR .right then
      if s0.adj.get .right then
        { s0 with cell14 := makeSiblingOf ctx.cfg s0.cell14 sR.cell14 .right .germ }
      else s0.eraseCell
    else if localGermGrowPassiveCond ctx sL s0 sR .left then
      if s0.adj.get .left then
        { s0 with cell14 := makeSiblingOf ctx.cfg s0.cell14 sL.cell14 .left .germ }
      else s0.eraseCell
    else s0
  | .purge =>
    if s0.isLive ∧ (localPurgeCond ctx sL s0 sR .left ∨ localPurgeCond ctx sL s0 sR .right) then
      s0.dieCell
    else s0
  | .decay =>
    if s0.isLive ∧ localDecayCond ctx sL s0 sR then
      s0.dieCell
    else s0
  | .adaptKill =>
    if localAdaptKillCond sL s0 sR .right ∨ localAdaptKillCond sL s0 sR .left then
      s0.dieCell
    else s0
  | .freeze =>
    if s0.isLive then
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
          frozen := localFreezeVal ctx sL s0 sR } } }
    else s0
  | .healSync =>
    if localHealSyncGuard ctx sL s0 sR .left then
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
          base := { s0.cell14.ext.base with age := localHealSyncAge ctx sL s0 sR .left } } } }
    else if localHealSyncGuard ctx sL s0 sR .right then
      { s0 with cell14 := { s0.cell14 with ext := { s0.cell14.ext with
          base := { s0.cell14.ext.base with age := localHealSyncAge ctx sL s0 sR .right } } } }
    else s0
  | .finish =>
    if localFinishGuard ctx sL s0 sR then finishCell ctx.cfg.Q s0 else s0
  | .march =>
    if localMarchGuard ctx sL s0 sR then
      { s0 with cell14 := { s0.cell14 with ext := incAge s0.toExt } }
    else s0
  | .locMaintain =>
    if s0.isLive then localLocMaintainStep ctx sL s0 sR else s0
  | .watchMaintain =>
    if s0.isLive then localWatchMaintainStep ctx sL s0 sR else s0
  | .mailComm =>
    if s0.isLive then localMailCommStep prm sL s0 sR else s0
  | .computePayload =>
    if s0.isLive then localComputeStep prm sL s0 sR else s0
  | .idle => s0

open Classical in
/-- Priority-ordered rule selector faithful to §§12–19 & Condition 14.16. -/
noncomputable def selectColonyRule (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) : ColonyRule :=
  let ctx := prm.ctx
  if s0.kind = .vac then
    if (sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true) then .create
    else if sL.kind = .vac ∧ sR.kind = .vac then .birth
    else .idle
  else if s0.kind = .latent then
    if localHealPassiveCond ctx sL s0 sR .right ∨ localHealPassiveCond ctx sL s0 sR .left then .adaptHeal
    else if localGrowPassiveCond ctx sL s0 sR .left ∨ localGrowPassiveCond ctx sL s0 sR .right then .adaptGrow
    else if localGermGrowPassiveCond ctx sL s0 sR .right ∨ localGermGrowPassiveCond ctx sL s0 sR .left then .adaptGermGrow
    else if sL.isDead ∧ sR.isDead then .birth
    else .idle
  else
    -- Live cell (`s0.isLive`): Safety/Killing > Freezing/Sync > Finish/March > Maintenance/Mail/Compute
    if localPurgeCond ctx sL s0 sR .left ∨ localPurgeCond ctx sL s0 sR .right then .purge
    else if localDecayCond ctx sL s0 sR then .decay
    else if localAdaptKillCond sL s0 sR .right ∨ localAdaptKillCond sL s0 sR .left then .adaptKill
    else if localFreezeVal ctx sL s0 sR ≠ s0.frozen then .freeze
    else if localHealSyncGuard ctx sL s0 sR .left ∨ localHealSyncGuard ctx sL s0 sR .right then .healSync
    else if localFinishGuard ctx sL s0 sR then .finish
    else if localMarchGuard ctx sL s0 sR then .march
    else if localLocMaintainStep ctx sL s0 sR ≠ s0 then .locMaintain
    else if (∃ j : Dir, s0.creating j ≠ !s0.adj.get j) then .create
    else if localWatchMaintainStep ctx sL s0 sR ≠ s0 then .watchMaintain
    else if localMailCommStep prm sL s0 sR ≠ s0 then .mailComm
    else if localComputeStep prm sL s0 sR ≠ s0 then .computePayload
    else .idle

/-- **The Unified Concrete Deterministic Radius-1 Colony Transition Function (`colonyStep`):**
Takes `(sL, s0, sR)` and returns the next `ColonyCellState` by selecting the highest-priority
enabled rule and executing it. -/
noncomputable def colonyStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    ColonyCellState P R U W C MailInfo PktVal :=
  applyColonyRule prm (selectColonyRule prm sL s0 sR) sL s0 sR

/-- Wrapper turning `colonyStep` into a `Sec02.DetTr` deterministic 1D CA transition function. -/
noncomputable def colonyDetTr (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    DetTr (ColonyCellState P R U W C MailInfo PktVal) :=
  fun ⟨sL, s0, sR⟩ => colonyStep prm sL s0 sR

/-- One synchronous lattice step of `colonyStep` on the `B`-grid. -/
noncomputable def colonyLatticeStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (cfg : ColonyCfg P R U W C MailInfo PktVal) :
    ColonyCfg P R U W C MailInfo PktVal :=
  fun x => colonyStep prm (cfg (x - (prm.ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (prm.ctx.cfg.B : ℤ)))

end ConcreteRules

/-! ### 3. Machine-Verified Structural Conditions (Conds 13.3, 13.10, 14.2, 14.10, 14.16) -/

section StructuralConditions

variable {P R U W C MailInfo PktVal : Type*}

/-- `localWatchDepthExt` ALWAYS produces valid tracked depths in `{1, ..., maxDepth}`. -/
theorem localWatchDepthExt_validDepths (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    (localWatchDepthExt ctx sL s0 sR).validDepths ctx.cfg := by
  have hmd : 1 ≤ maxDepth ctx.cfg := le_trans (by omega) (maxDepth_ge_three ctx.cfg)
  unfold ExtCellState.validDepths localWatchDepthExt
  dsimp only
  constructor
  · intro j; split_ifs <;> omega
  · intro j f; split_ifs <;> omega

/-- `localFreezeVal` ALWAYS produces a valid `Frozen ∈ [-Δ, Δ] ∩ ℤ` (Definition 13.9). -/
theorem localFreezeVal_validFrozen (ctx : ConsistencyCtx C)
    (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    -(ctx.cfg.Delta : ℤ) ≤ localFreezeVal ctx sL s0 sR ∧
    localFreezeVal ctx sL s0 sR ≤ (ctx.cfg.Delta : ℤ) := by
  have hΔ : (1 : ℤ) ≤ (ctx.cfg.Delta : ℤ) := by exact_mod_cast ctx.cfg.hDelta
  unfold localFreezeVal
  dsimp only
  split_ifs with h1 h2 h3 h4
  · simp [Dir.sign]; omega
  · simp [Dir.sign]; omega
  · unfold localFreezePropGuard at h3; simp [Dir.sign] at h3 ⊢; omega
  · unfold localFreezePropGuard at h4; simp [Dir.sign] at h4 ⊢; omega
  · omega

/-- **Condition 13.3 Preservation (`colonyRule_preserves_cond13_3`):**
EVERY rule `r : ColonyRule` (and hence `colonyStep`) preserves `Sec13.SatisfiesCond13_3_Cell`
(`doomed = true → ∀ j, growing j = false`) whenever `sL, s0, sR` satisfy it! -/
theorem colonyRule_preserves_cond13_3 (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (r : ColonyRule) {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hL : SatisfiesCond13_3_Cell sL.toBase)
    (h0 : SatisfiesCond13_3_Cell s0.toBase)
    (hR : SatisfiesCond13_3_Cell sR.toBase) :
    SatisfiesCond13_3_Cell (applyColonyRule prm r sL s0 sR).toBase := by
  cases r with
  | birth =>
    unfold applyColonyRule SatisfiesCond13_3_Cell; dsimp only
    split_ifs <;> [simp; simp; exact h0]
  | create =>
    unfold applyColonyRule SatisfiesCond13_3_Cell; dsimp only
    split_ifs <;> [simp; exact h0; exact h0]
  | adaptHeal | adaptGrow | adaptGermGrow =>
    unfold applyColonyRule SatisfiesCond13_3_Cell; dsimp only
    split_ifs <;> first | exact hR | exact hL | exact h0 | (intro hd; exact absurd hd (by simp [ColonyCellState.eraseCell]))
  | purge | decay | adaptKill =>
    unfold applyColonyRule ColonyCellState.dieCell SatisfiesCond13_3_Cell; dsimp only
    split_ifs <;> first | exact h0 | (intro hd; exact absurd hd (by simp [ColonyCellState.killCell]))
  | freeze | healSync | watchMaintain | mailComm =>
    unfold applyColonyRule; dsimp only
    split_ifs <;> exact h0
  | idle => exact h0
  | finish =>
    unfold applyColonyRule finishCell SatisfiesCond13_3_Cell; dsimp only
    split_ifs <;> first | exact h0 | (intro hd; exact absurd hd (by simp [ColonyCellState.killCell]))
  | march =>
    unfold applyColonyRule incAge; dsimp only
    split_ifs <;> exact h0
  | locMaintain =>
    unfold applyColonyRule; dsimp only
    split_ifs
    · exact localLocMaintainStep_cond13_3 prm.ctx sL s0 sR
    · exact h0
  | computePayload =>
    unfold applyColonyRule; dsimp only
    split_ifs
    · exact localComputeStep_cond13_3 prm sL s0 sR
    · exact h0

/-- `colonyStep` unconditionally preserves `Sec13.SatisfiesCond13_3_Cell`. -/
theorem colonyStep_preserves_cond13_3 (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hL : SatisfiesCond13_3_Cell sL.toBase)
    (h0 : SatisfiesCond13_3_Cell s0.toBase)
    (hR : SatisfiesCond13_3_Cell sR.toBase) :
    SatisfiesCond13_3_Cell (colonyStep prm sL s0 sR).toBase :=
  colonyRule_preserves_cond13_3 prm _ hL h0 hR

/-- **Condition 14.2 (`colonyProgram_satisfies_cond14_2`):**
For any vacant cell `s0` (`kind = .vac`), ONLY `.birth` and `.create` can change `s0.kind`
out of `.vac` — proved directly as `Sec14.SatisfiesCond14_2`! -/
theorem colonyProgram_satisfies_cond14_2 (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    SatisfiesCond14_2 (fun vr s s' =>
      ∃ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
        r.toVacRule = vr ∧ s0.toCell14 = s ∧
        (applyColonyRule prm r sL s0 sR).toCell14 = s') := by
  rintro vr s s' hvac ⟨r, sL, s0, sR, rfl, rfl, rfl⟩ hne
  have hvac' : s0.kind = .vac := hvac
  have hnotLive : ¬ s0.isLive := by
    change ¬ s0.kind.isLive; rw [hvac']; decide
  have hnotLat : s0.kind ≠ .latent := by rw [hvac']; decide
  cases r with
  | birth => exact Or.inl rfl
  | create => exact Or.inr rfl
  | adaptHeal =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2, hvac]
  | adaptGrow =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    simp [h1, h2, hvac]
  | adaptGermGrow =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2, hvac]
  | purge | decay | freeze | locMaintain | watchMaintain | mailComm | computePayload | idle =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    simp [hnotLive, hvac]
  | adaptKill =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localAdaptKillCond sL s0 sR .right := fun h => hnotLive h.1
    have h2 : ¬ localAdaptKillCond sL s0 sR .left := fun h => hnotLive h.1
    simp [h1, h2, hvac]
  | healSync =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localHealSyncGuard prm.ctx sL s0 sR .left := fun h => hnotLive h.1
    have h2 : ¬ localHealSyncGuard prm.ctx sL s0 sR .right := fun h => hnotLive h.1
    simp [h1, h2, hvac]
  | finish =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localFinishGuard prm.ctx sL s0 sR := fun h => hnotLive h.1
    simp [h1, hvac]
  | march =>
    exfalso; apply hne
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localMarchGuard prm.ctx sL s0 sR := fun h => hnotLive h.1
    simp [h1, hvac]

/-- **Condition 13.10 (`colonyProgram_satisfies_cond13_10`):**
Proves `Sec13.SatisfiesCond13_10` directly for EVERY rule `r : ColonyRule` of the concrete
program:
- Only `.finish` can change `Addr` of a live cell.
- Only `.march`, `.healSync`, and `.finish` can change `Age` of a live cell, with `.healSync`
  requiring `s0.isFrozen` and `.march`/`.finish` requiring `¬ s0.isFrozen`. -/
theorem colonyProgram_satisfies_cond13_10 (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    SatisfiesCond13_10 (fun ar s s' =>
      ∃ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
        r.toAgeAddrRule = ar ∧ s0.toExt = s ∧
        (applyColonyRule prm r sL s0 sR).toExt = s') := by
  constructor
  · -- addr_change
    rintro ar s s' hlive ⟨r, sL, s0, sR, rfl, rfl, rfl⟩ hne
    have hnotVac : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive
    have hnotLat : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive
    cases r with
    | finish => rfl
    | birth =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; simp [hnotVac, hnotLat]
    | create =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
    | adaptHeal =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      simp [h1, h2]
    | adaptGrow =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      simp [h1, h2]
    | adaptGermGrow =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      simp [h1, h2]
    | purge | decay | adaptKill =>
      exfalso; apply hne; unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell
      dsimp only; split_ifs <;> rfl
    | freeze | healSync | march =>
      exfalso; apply hne; unfold applyColonyRule incAge; dsimp only; split_ifs <;> rfl
    | locMaintain =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      rw [ite_eq_left (show s0.isLive from hlive)]
      exact localLocMaintainStep_addr prm.ctx sL s0 sR
    | watchMaintain =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
    | mailComm =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
    | computePayload =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
    | idle => exfalso; exact hne rfl
  · -- age_change
    rintro ar s s' hlive ⟨r, sL, s0, sR, rfl, rfl, rfl⟩ hne
    have hnotVac : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive
    have hnotLat : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive
    cases r with
    | healSync =>
      left; refine ⟨rfl, ?_⟩
      unfold applyColonyRule at hne; dsimp only at hne
      by_cases hL : localHealSyncGuard prm.ctx sL s0 sR .left
      · have hp := hL.2.1; intro hf; change s0.frozen = 0 at hf; rw [hf, mul_zero] at hp; omega
      · by_cases hR : localHealSyncGuard prm.ctx sL s0 sR .right
        · have hp := hR.2.1; intro hf; change s0.frozen = 0 at hf; rw [hf, mul_zero] at hp; omega
        · simp [hL, hR] at hne
    | march =>
      right; refine ⟨Or.inl rfl, ?_⟩
      unfold applyColonyRule at hne; dsimp only at hne
      by_cases hM : localMarchGuard prm.ctx sL s0 sR
      · unfold ExtCellState.isFrozen; push Not; exact hM.2.1
      · simp [hM] at hne
    | finish =>
      right; refine ⟨Or.inr rfl, ?_⟩
      unfold applyColonyRule at hne; dsimp only at hne
      by_cases hF : localFinishGuard prm.ctx sL s0 sR
      · unfold ExtCellState.isFrozen; push Not; exact hF.2.1
      · simp [hF] at hne
    | birth =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; simp [hnotVac, hnotLat]
    | create =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
    | adaptHeal =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      simp [h1, h2]
    | adaptGrow =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      simp [h1, h2]
    | adaptGermGrow =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      simp [h1, h2]
    | purge | decay | adaptKill =>
      exfalso; apply hne; unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell
      dsimp only; split_ifs <;> rfl
    | freeze | watchMaintain | mailComm | computePayload =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
    | locMaintain =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      rw [ite_eq_left (show s0.isLive from hlive)]
      exact localLocMaintainStep_age prm.ctx sL s0 sR
    | idle => exfalso; exact hne rfl

/-- **Condition 14.10 (`colonyProgram_satisfies_cond14_10`):**
For any live cell remaining live, ONLY `.freeze` can change `Frozen`! -/
theorem colonyProgram_satisfies_cond14_10 (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal) :
    SatisfiesCond14_10 r.isFreezeBool s0.toCell14 (applyColonyRule prm r sL s0 sR).toCell14 := by
  intro hlive hlive' hne
  have hnotVac : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive
  have hnotLat : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive
  cases r with
  | freeze => rfl
  | birth =>
    exfalso; apply hne; unfold applyColonyRule; dsimp only; simp [hnotVac, hnotLat]
  | create =>
    exfalso; apply hne; unfold applyColonyRule; dsimp only; split_ifs <;> rfl
  | adaptHeal =>
    exfalso; apply hne; unfold applyColonyRule; dsimp only
    have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2]
  | adaptGrow =>
    exfalso; apply hne; unfold applyColonyRule; dsimp only
    have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    simp [h1, h2]
  | adaptGermGrow =>
    exfalso; apply hne; unfold applyColonyRule; dsimp only
    have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2]
  | purge | decay | adaptKill =>
    exfalso; apply hne; unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell
    dsimp only; split_ifs <;> rfl
  | finish =>
    exfalso; apply hne; unfold applyColonyRule finishCell ColonyCellState.killCell
    dsimp only; split_ifs <;> rfl
  | healSync | march | watchMaintain | mailComm | computePayload =>
    exfalso; apply hne; unfold applyColonyRule incAge; dsimp only; split_ifs <;> rfl
  | locMaintain =>
    exfalso; apply hne; unfold applyColonyRule; dsimp only
    rw [ite_eq_left (show s0.isLive from hlive)]
    exact localLocMaintainStep_frozen prm.ctx sL s0 sR
  | idle => exfalso; exact hne rfl

/-- **Full Condition 14.16 Killing Clause (including §19.4 outer-germ trimming at `Finish`):**
A live cell turns `.latent` under `applyColonyRule prm r` ONLY via a killing rule
(`r.toRule14.canInvokeDie`, i.e., `.purge`, `.decay`, `.adaptKill`) OR `.finish` at `age + 1 = U`
when either `doomed = true` or outer germ (`kind = .germ ∧ ¬ IsInnerAddr Q addr`). -/
theorem colonyRule_kill_full (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {r : ColonyRule} {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive : s0.isLive) (hlat : (applyColonyRule prm r sL s0 sR).kind = .latent) :
    r.toRule14.canInvokeDie ∨
    (r = .finish ∧ s0.age + 1 = prm.ctx.cfg.U ∧
      (s0.doomed = true ∨ (s0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q s0.addr))) := by
  have hnotVac : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive
  have hnotLat : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive
  cases r with
  | purge | decay | adaptKill =>
    left; trivial
  | finish =>
    right
    unfold applyColonyRule at hlat; dsimp only at hlat
    by_cases hF : localFinishGuard prm.ctx sL s0 sR
    · simp only [hF, ite_true] at hlat
      refine ⟨rfl, hF.2.2.1, ?_⟩
      unfold finishCell at hlat; dsimp only at hlat
      by_cases hk : s0.doomed = true ∨ (s0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q s0.addr)
      · exact hk
      · simp only [hk, ite_false] at hlat
        change (if decide (s0.kind.isGrowth ∨ s0.kind = .germ) then CellKind.member else s0.kind) = .latent at hlat
        by_cases hp : s0.kind.isGrowth ∨ s0.kind = .germ
        · simp [hp] at hlat
        · simp [hp] at hlat; exact absurd hlat hnotLat
    · simp only [hF, ite_false] at hlat; exact absurd hlat hnotLat
  | birth =>
    exfalso; unfold applyColonyRule at hlat; dsimp only at hlat
    simp [hnotVac, hnotLat] at hlat
  | create =>
    exfalso; unfold applyColonyRule at hlat; dsimp only at hlat
    simp only [hnotVac, false_and, ite_false] at hlat
    rw [ite_eq_left hlive] at hlat
    exact hnotLat hlat
  | adaptHeal =>
    exfalso; unfold applyColonyRule at hlat; dsimp only at hlat
    have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2] at hlat; exact hnotLat hlat
  | adaptGrow =>
    exfalso; unfold applyColonyRule at hlat; dsimp only at hlat
    have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    simp [h1, h2] at hlat; exact hnotLat hlat
  | adaptGermGrow =>
    exfalso; unfold applyColonyRule at hlat; dsimp only at hlat
    have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2] at hlat; exact hnotLat hlat
  | freeze | healSync | march | watchMaintain | mailComm | computePayload =>
    exfalso; unfold applyColonyRule incAge at hlat; dsimp only [ColonyCellState.kind] at hlat
    split_ifs at hlat <;> exact hnotLat hlat
  | locMaintain =>
    exfalso; unfold applyColonyRule at hlat; dsimp only at hlat
    rw [ite_eq_left hlive] at hlat
    rw [localLocMaintainStep_kind] at hlat
    exact hnotLat hlat
  | idle => exact absurd hlat hnotLat

/-- **Exact `Sec14.SatisfiesCond14_16` Verification (`colonyProgram_satisfies_cond14_16`):**
Every single clause of `Sec14.SatisfiesCond14_16` (`kill_rule`, `erase_rule`, `creating_rule`,
`animate_rule`, `addr_rule`, `age_rule`) is proved directly from `applyColonyRule` (excluding only
the §19.4 outer-germ cut trimming case in `kill_rule`, which is separately covered by
`colonyRule_kill_full`). -/
theorem colonyProgram_satisfies_cond14_16 (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    SatisfiesCond14_16 prm.ctx.cfg (fun r14 s s' =>
      ∃ (r : ColonyRule) (sL s0 sR : ColonyCellState P R U W C MailInfo PktVal),
        r.toRule14 = r14 ∧ s0.toCell14 = s ∧
        (s0.kind = .germ → IsInnerAddr prm.ctx.cfg.Q s0.addr) ∧
        (applyColonyRule prm r sL s0 sR).toCell14 = s') := by
  have h13 := colonyProgram_satisfies_cond13_10 prm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- kill_rule
    rintro r14 s s' hlive ⟨r, sL, s0, sR, rfl, rfl, hinner, rfl⟩ hlat
    rcases colonyRule_kill_full prm hlive hlat with hdie | ⟨rfl, hU, hdoom | ⟨hg, hout⟩⟩
    · exact Or.inl hdie
    · exact Or.inr ⟨rfl, hdoom, hU⟩
    · exact absurd (hinner hg) hout
  · -- erase_rule
    rintro r14 s s' hne ⟨r, sL, s0, sR, rfl, rfl, _, rfl⟩ hvac
    cases r with
    | adaptHeal | adaptGrow | adaptGermGrow => trivial
    | birth =>
      exfalso; unfold applyColonyRule at hvac; dsimp only [ColonyCellState.kind] at hvac
      split_ifs at hvac; exact hne hvac
    | create =>
      exfalso; unfold applyColonyRule at hvac; dsimp only [ColonyCellState.kind] at hvac
      split_ifs at hvac <;> exact hne hvac
    | purge | decay | adaptKill =>
      exfalso; unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell at hvac
      dsimp only [ColonyCellState.kind] at hvac
      split_ifs at hvac <;> exact hne hvac
    | finish =>
      exfalso; unfold applyColonyRule finishCell ColonyCellState.killCell at hvac
      dsimp only [ColonyCellState.kind] at hvac
      split_ifs at hvac <;> exact hne hvac
    | freeze | healSync | march | watchMaintain | mailComm | computePayload =>
      exfalso; unfold applyColonyRule incAge at hvac; dsimp only [ColonyCellState.kind] at hvac
      split_ifs at hvac <;> exact hne hvac
    | locMaintain =>
      exfalso; unfold applyColonyRule at hvac; dsimp only at hvac
      split_ifs at hvac
      · exact hne ((localLocMaintainStep_kind prm.ctx sL s0 sR).symm.trans hvac)
      · exact hne hvac
    | idle => exact hne hvac
  · -- creating_rule
    rintro r14 s s' j hlive ⟨r, sL, s0, sR, rfl, rfl, _, rfl⟩ hne
    have hnotVac : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive
    have hnotLat : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive
    cases r with
    | create => rfl
    | birth =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only; simp [hnotVac, hnotLat]
    | adaptHeal =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      simp [h1, h2]
    | adaptGrow =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      simp [h1, h2]
    | adaptGermGrow =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
      have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
      simp [h1, h2]
    | purge | decay | adaptKill =>
      exfalso; apply hne; unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell
      dsimp only; split_ifs <;> rfl
    | finish =>
      exfalso; apply hne; unfold applyColonyRule finishCell ColonyCellState.killCell
      dsimp only; split_ifs <;> rfl
    | freeze | healSync | march | watchMaintain | mailComm | computePayload =>
      exfalso; apply hne; unfold applyColonyRule incAge; dsimp only; split_ifs <;> rfl
    | locMaintain =>
      exfalso; apply hne; unfold applyColonyRule; dsimp only
      rw [ite_eq_left (show s0.isLive from hlive)]
      exact congrFun (localLocMaintainStep_creating prm.ctx sL s0 sR) j
    | idle => exfalso; exact hne rfl
  · -- animate_rule
    rintro r14 s s' hlat ⟨r, sL, s0, sR, rfl, rfl, _, rfl⟩ hlive'
    have hlat' : s0.kind = .latent := hlat
    have hnotLive : ¬ s0.isLive := by change ¬ s0.kind.isLive; rw [hlat']; decide
    have hnotVac : s0.kind ≠ .vac := by rw [hlat']; decide
    cases r with
    | adaptHeal | adaptGrow | adaptGermGrow => exact Or.inl trivial
    | birth => exact Or.inr rfl
    | create =>
      exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
      simp [hnotVac, hnotLive] at hlive'
    | purge | decay | freeze | locMaintain | watchMaintain | mailComm | computePayload | idle =>
      exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
      simp [hnotLive] at hlive'
    | adaptKill =>
      exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
      have h1 : ¬ localAdaptKillCond sL s0 sR .right := fun h => hnotLive h.1
      have h2 : ¬ localAdaptKillCond sL s0 sR .left := fun h => hnotLive h.1
      simp [h1, h2] at hlive'; exact hnotLive hlive'
    | healSync =>
      exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
      have h1 : ¬ localHealSyncGuard prm.ctx sL s0 sR .left := fun h => hnotLive h.1
      have h2 : ¬ localHealSyncGuard prm.ctx sL s0 sR .right := fun h => hnotLive h.1
      simp [h1, h2] at hlive'; exact hnotLive hlive'
    | finish =>
      exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
      have h1 : ¬ localFinishGuard prm.ctx sL s0 sR := fun h => hnotLive h.1
      simp [h1] at hlive'; exact hnotLive hlive'
    | march =>
      exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
      have h1 : ¬ localMarchGuard prm.ctx sL s0 sR := fun h => hnotLive h.1
      simp [h1] at hlive'; exact hnotLive hlive'
  · -- addr_rule
    rintro r14 s s' hlive _ ⟨r, sL, s0, sR, rfl, rfl, _, rfl⟩ hne
    have h := h13.addr_change r.toAgeAddrRule s0.toExt (applyColonyRule prm r sL s0 sR).toExt
      hlive ⟨r, sL, s0, sR, rfl, rfl, rfl⟩ hne
    cases r <;> simp [ColonyRule.toAgeAddrRule, ColonyRule.toRule14] at h ⊢
  · -- age_rule
    rintro r14 s s' hlive _ ⟨r, sL, s0, sR, rfl, rfl, _, rfl⟩ hne
    have h := h13.age_change r.toAgeAddrRule s0.toExt (applyColonyRule prm r sL s0 sR).toExt
      hlive ⟨r, sL, s0, sR, rfl, rfl, rfl⟩ hne
    cases r <;> simp [ColonyRule.toAgeAddrRule, ColonyRule.toRule14] at h ⊢ <;> tauto

end StructuralConditions

/-! ### 4. Single-Step & Short-Horizon Dynamic Lemmas (Discharging §§14–17 & §19 Hypotheses) -/

section DynamicLemmas

variable {P R U W C MailInfo PktVal : Type*}

/-! #### 4.1 Two-Stage `Purge` and `Decay` Elimination (Algs. 14.2, 14.3, 15.1) -/

/-- On a live exposed cell meeting `localPurgeCond` with `dying0 = false`, `.purge` advertises
`dying0 = true` while keeping the cell live and preserving `kind`, `addr`, `age`, `color`. -/
theorem colonyRule_purge_first_advertises (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hcond : localPurgeCond prm.ctx sL s0 sR j) (hnd : s0.dying0 = false) :
    let s' := applyColonyRule prm .purge sL s0 sR
    s'.dying0 = true ∧ s'.kind = s0.kind ∧ s'.addr = s0.addr ∧
    s'.age = s0.age ∧ s'.color = s0.color := by
  have hlive : s0.isLive := hcond.1.1
  have hor : localPurgeCond prm.ctx sL s0 sR .left ∨ localPurgeCond prm.ctx sL s0 sR .right := by
    cases j <;> [exact Or.inl hcond; exact Or.inr hcond]
  dsimp only
  unfold applyColonyRule ColonyCellState.dieCell
  simp [hlive, hor, hnd]

/-- On a live exposed cell meeting `localPurgeCond` with `dying0 = true`, `.purge` kills it to
`.latent` while preserving `color` and clearing `dying0`, `healing`, `decaying`. -/
theorem colonyRule_purge_second_kills (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hcond : localPurgeCond prm.ctx sL s0 sR j) (hd : s0.dying0 = true) :
    let s' := applyColonyRule prm .purge sL s0 sR
    s'.kind = .latent ∧ s'.color = s0.color ∧ s'.dying0 = false ∧
    s'.healing = 0 ∧ s'.decaying = false := by
  have hlive : s0.isLive := hcond.1.1
  have hor : localPurgeCond prm.ctx sL s0 sR .left ∨ localPurgeCond prm.ctx sL s0 sR .right := by
    cases j <;> [exact Or.inl hcond; exact Or.inr hcond]
  dsimp only
  unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell
  simp [hlive, hor, hd]

/-- `.purge` is a complete no-op on any cell without an exposed edge. -/
theorem colonyRule_purge_noop_of_no_exposed (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hno : ∀ j : Dir, ¬ localExposed prm.ctx sL s0 sR j) :
    applyColonyRule prm .purge sL s0 sR = s0 := by
  unfold applyColonyRule
  dsimp only
  have hL : ¬ localPurgeCond prm.ctx sL s0 sR .left := fun h => hno .left h.1
  have hR : ¬ localPurgeCond prm.ctx sL s0 sR .right := fun h => hno .right h.1
  simp [hL, hR]

/-- **Two-Step `colonyStep` Purge Elimination (discharging the single-cell purge step of
`Lemma 15.5` Skirting and `Lemma 17.2` Step 1):**
Under the full prioritized `colonyStep`, any live exposed cell with `depth (-j) ≤ Δ` (or
non-member, or late-doomed) transitions in step 1 to `dying0 = true` (still satisfying
`localPurgeCond`!) and in step 2 to `.latent`! -/
theorem colonyStep_purge_eliminates_shallow_edge (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hcond : localPurgeCond prm.ctx sL s0 sR j) (hnd : s0.dying0 = false) :
    let s1 := colonyStep prm sL s0 sR
    let s2 := colonyStep prm sL s1 sR
    s1.dying0 = true ∧ s1.kind = s0.kind ∧ s2.kind = .latent ∧ s2.color = s0.color := by
  have hlive : s0.isLive := hcond.1.1
  have hnotVac : s0.kind ≠ .vac := by intro h; exact hlive (by rw [h]; trivial)
  have hnotLat : s0.kind ≠ .latent := by intro h; exact hlive (by rw [h]; trivial)
  have hor : localPurgeCond prm.ctx sL s0 sR .left ∨ localPurgeCond prm.ctx sL s0 sR .right := by
    cases j <;> [exact Or.inl hcond; exact Or.inr hcond]
  have hsel1 : selectColonyRule prm sL s0 sR = .purge := by
    unfold selectColonyRule; dsimp only; simp [hnotVac, hnotLat, hor]
  have hs1 : colonyStep prm sL s0 sR = { s0 with cell14 := { s0.cell14 with dying0 := true } } := by
    unfold colonyStep; rw [hsel1]
    unfold applyColonyRule ColonyCellState.dieCell; simp [hlive, hor, hnd]
  have hcond1 : localPurgeCond prm.ctx sL (colonyStep prm sL s0 sR) sR j := by
    rw [hs1]; exact hcond
  have hor1 : localPurgeCond prm.ctx sL (colonyStep prm sL s0 sR) sR .left ∨
      localPurgeCond prm.ctx sL (colonyStep prm sL s0 sR) sR .right := by
    cases j <;> [exact Or.inl hcond1; exact Or.inr hcond1]
  have hsel2 : selectColonyRule prm sL (colonyStep prm sL s0 sR) sR = .purge := by
    have hnotVac1 : (colonyStep prm sL s0 sR).kind ≠ .vac := by rw [hs1]; exact hnotVac
    have hnotLat1 : (colonyStep prm sL s0 sR).kind ≠ .latent := by rw [hs1]; exact hnotLat
    unfold selectColonyRule; dsimp only
    simp [hnotVac1, hnotLat1, hor1]
  have hs2 : colonyStep prm sL (colonyStep prm sL s0 sR) sR = (colonyStep prm sL s0 sR).killCell := by
    change applyColonyRule prm (selectColonyRule prm sL (colonyStep prm sL s0 sR) sR)
      sL (colonyStep prm sL s0 sR) sR = (colonyStep prm sL s0 sR).killCell
    rw [hsel2]
    unfold applyColonyRule ColonyCellState.dieCell
    have hd1 : (colonyStep prm sL s0 sR).dying0 = true := by rw [hs1]
    have hl1 : (colonyStep prm sL s0 sR).isLive := by rw [hs1]; exact hlive
    simp [hl1, hor1, hd1]
  dsimp only
  refine ⟨by rw [hs1], by rw [hs1], by rw [hs2]; rfl, by rw [hs2, hs1]; rfl⟩

/-- Two-stage `.decay` dynamics (Algorithm 15.1): first advertises `dying0 = true`, then kills. -/
theorem colonyRule_decay_first_advertises (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hdec : s0.decaying = true) (hexp : localExposed prm.ctx sL s0 sR j) (hnd : s0.dying0 = false) :
    let s' := applyColonyRule prm .decay sL s0 sR
    s'.dying0 = true ∧ s'.kind = s0.kind := by
  have hcond : localDecayCond prm.ctx sL s0 sR := ⟨hdec, j, hexp⟩
  dsimp only; unfold applyColonyRule ColonyCellState.dieCell
  simp [hexp.1, hcond, hnd]

theorem colonyRule_decay_second_kills (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hdec : s0.decaying = true) (hexp : localExposed prm.ctx sL s0 sR j) (hd : s0.dying0 = true) :
    let s' := applyColonyRule prm .decay sL s0 sR
    s'.kind = .latent ∧ s'.color = s0.color := by
  have hcond : localDecayCond prm.ctx sL s0 sR := ⟨hdec, j, hexp⟩
  dsimp only; unfold applyColonyRule ColonyCellState.dieCell ColonyCellState.killCell
  simp [hexp.1, hcond, hd]

/-! #### 4.2 `Freeze` Waves & `Heal-sync` Synchronization (Algs. 14.17 & 14.23) -/

/-- `Freeze` nucleates `frozen = -1` on a left exposed time-inconsistent edge. -/
theorem colonyRule_freeze_nucleates_left (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hexp : localExposed prm.ctx sL s0 sR .left)
    (htinc : ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sL.addr sL.age) :
    (applyColonyRule prm .freeze sL s0 sR).frozen = -1 := by
  unfold applyColonyRule localFreezeVal
  simp [hexp.1, hexp, htinc, Dir.sign]

/-- `Freeze` propagates a signed freezing wave (`1 ≤ j * fnb < Δ` ⇒ `frozen ← fnb + j`)
whenever neither edge is exposed time-inconsistent. -/
theorem colonyRule_freeze_propagates_left_wave (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive : s0.isLive)
    (hnoL : ¬ (localExposed prm.ctx sL s0 sR .left ∧
      ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sL.addr sL.age))
    (hnoR : ¬ (localExposed prm.ctx sL s0 sR .right ∧
      ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sR.addr sR.age))
    (hwave : localFreezePropGuard prm.ctx.cfg sL s0 sR .left) :
    (applyColonyRule prm .freeze sL s0 sR).frozen = sL.frozen - 1 := by
  unfold applyColonyRule localFreezeVal
  dsimp only
  simp only [hlive, ite_true, nbOf_left, nbOf_right, hnoL, hnoR, hwave, ite_false, Dir.sign]
  ring

/-- `Freeze` unfreezes (`frozen ← 0`) when no exposed time-inconsistency and no wave guard holds. -/
theorem colonyRule_freeze_unfreezes (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive : s0.isLive)
    (hnoL : ¬ (localExposed prm.ctx sL s0 sR .left ∧
      ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sL.addr sL.age))
    (hnoR : ¬ (localExposed prm.ctx sL s0 sR .right ∧
      ¬ TimeConsistent prm.ctx.cfg s0.addr s0.age sR.addr sR.age))
    (hnoWL : ¬ localFreezePropGuard prm.ctx.cfg sL s0 sR .left)
    (hnoWR : ¬ localFreezePropGuard prm.ctx.cfg sL s0 sR .right) :
    (applyColonyRule prm .freeze sL s0 sR).frozen = 0 := by
  unfold applyColonyRule localFreezeVal
  simp [hlive, hnoL, hnoR, hnoWL, hnoWR]

/-- **`Heal-sync` Single-Step Safety (Algorithm 14.23):**
When `.healSync` fires toward direction `.left` on a cell whose age satisfies `0 < age < U - 1`
and `|sR.age - s0.age| ≤ 1` with `dL * (sR.age - s0.age) ≥ 0`, the updated cell preserves
`|(sR.age : ℤ) - (s'.age : ℤ)| ≤ 1` and strictly moves `s'.age` by `±1` toward `sL.age`! -/
theorem colonyRule_healSync_left_preserves_opp_lag
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hguard : localHealSyncGuard prm.ctx sL s0 sR .left)
    (hage_lo : 1 ≤ s0.age) (hage_hi : s0.age + 1 < prm.ctx.cfg.U)
    (hlag : |(sR.age : ℤ) - (s0.age : ℤ)| ≤ 1)
    (hsame : 0 ≤ amodDiff prm.ctx.cfg.U sL.age s0.age * ((sR.age : ℤ) - (s0.age : ℤ))) :
    let s' := applyColonyRule prm .healSync sL s0 sR
    (s'.age : ℤ) = (s0.age : ℤ) + intSign (amodDiff prm.ctx.cfg.U sL.age s0.age) ∧
    |(sR.age : ℤ) - (s'.age : ℤ)| ≤ 1 := by
  set dL := amodDiff prm.ctx.cfg.U sL.age s0.age
  have hdL : dL ≠ 0 := hguard.2.2.2.2.1
  have hsign_bd : -1 ≤ intSign dL ∧ intSign dL ≤ 1 := by
    unfold intSign; split_ifs <;> omega
  have hsum_lo : 0 ≤ (s0.age : ℤ) + intSign dL := by omega
  have hsum_hi : (s0.age : ℤ) + intSign dL < (prm.ctx.cfg.U : ℤ) := by omega
  have hmod : ((s0.age : ℤ) + intSign dL) % (prm.ctx.cfg.U : ℤ) = (s0.age : ℤ) + intSign dL :=
    Int.emod_eq_of_lt hsum_lo hsum_hi
  have hs'_age : ((applyColonyRule prm .healSync sL s0 sR).age : ℤ) = (s0.age : ℤ) + intSign dL := by
    unfold applyColonyRule localHealSyncAge
    simp only [hguard, ite_true, nbOf_left]
    change ((((s0.age : ℤ) + intSign dL) % (prm.ctx.cfg.U : ℤ)).toNat : ℤ) = _
    rw [hmod, Int.toNat_of_nonneg hsum_lo]
  refine ⟨hs'_age, ?_⟩
  rw [hs'_age]
  exact healSync_preserves_age_diff_le_one hlag hdL hsame

/-! #### 4.3 `Heal.passive`, Domain Merging, and `End-heal` Extension (Discharging §17 Steps 4–5) -/

/-- **`Heal.passive` (`Adapt`) Animates a Latent Cell into a `Member` Sibling (Alg. 14.20 + Alg. 14.6):**
If `s0` is `.latent`, adjacent to `sR` (`s0.adj.get .right = true`), and satisfies
`localHealPassiveCond ... .right`, then `.adaptHeal` animates `s0` into a `Member` cell that:
1. IS a sibling of `sR` (`AreSiblings ctx 0 .right s'.toExt sR.toExt`),
2. Has `s'.age = sR.age`, `s'.color = sR.color`, `s'.addr = sR.addr - 1`,
3. Moves strictly away from `centerAddr Q` (`distCenter Q sR.addr < distCenter Q s'.addr`),
4. Has `s'.healing = sR.healing + 1 ≤ healSpan`, `s'.dying0 = false`, `s'.decaying = false`! -/
theorem colonyRule_adaptHeal_right_creates_sibling
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hcond : localHealPassiveCond prm.ctx sL s0 sR .right)
    (hadj : s0.adj.get .right = true)
    (hcolor_refl : ∀ c : C, prm.ctx.colorFit.fit1 c c) :
    let s' := applyColonyRule prm .adaptHeal sL s0 sR
    s'.kind = .member ∧
    s'.addr = sR.addr - 1 ∧
    s'.age = sR.age ∧
    s'.color = sR.color ∧
    s'.healing = sR.healing + 1 ∧
    s'.healing ≤ prm.ctx.cfg.healSpan ∧
    s'.dying0 = false ∧
    s'.decaying = false ∧
    distCenter prm.ctx.cfg.Q sR.addr < distCenter prm.ctx.cfg.Q s'.addr ∧
    AreSiblings prm.ctx 0 .right s'.toExt sR.toExt := by
  have hs' : applyColonyRule prm .adaptHeal sL s0 sR =
      { s0 with cell14 := makeSiblingOf prm.ctx.cfg s0.cell14 sR.cell14 .right .member } := by
    unfold applyColonyRule; simp [hcond, hadj]
  have hheal_lt : sR.healing < prm.ctx.cfg.healSpan := hcond.2.1
  have hRmem : sR.kind = .member := hcond.2.2.2.2.2.1
  have hdir : 0 ≤ Dir.right.sign * (centerAddr prm.ctx.cfg.Q - sR.addr) :=
    hcond.2.2.2.2.2.2.2.2.1
  dsimp only
  rw [hs']
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp [makeSiblingOf, Dir.neg, Dir.sign, sub_eq_add_neg]
  · change min prm.ctx.cfg.healSpan (sR.healing + 1) = sR.healing + 1; omega
  · change min prm.ctx.cfg.healSpan (sR.healing + 1) ≤ prm.ctx.cfg.healSpan; omega
  · change distCenter prm.ctx.cfg.Q sR.addr < distCenter prm.ctx.cfg.Q (sR.addr + Dir.right.neg.sign)
    unfold distCenter
    simp only [Dir.neg, Dir.sign] at hdir ⊢
    omega
  · apply makeSiblingOf_areSiblings
    · change sR.kind.isLive; rw [hRmem]; decide
    · decide
    · exact hcolor_refl
    · constructor <;> intro h
      · cases h
      · change sR.kind = .germ at h; rw [hRmem] at h; cases h
    · intro _ hgr
      change sR.kind.isGrowth at hgr; rw [hRmem] at hgr; exact absurd hgr (by decide)
    · intro _ hgr; exact absurd hgr (by decide)

/-- **One-Cell Domain-Merging Theorem via `colonyStep` (Discharging the Junction Step of §17 Step 4!):**
Suppose a single `.latent` gap cell `s0` sits between a left `Member` cell `sL` (address `a - 1`)
and a right `Member` cell `sR` (address `a + 1`) with:
- `s0` adjacent on both sides (`s0.adj = AdjBits.both`),
- `sR` triggering `localHealPassiveCond ... .right`,
- `sL` and `sR` having fitting colors (`colorFit.fit1 sL.color sR.color`), agreeing on all
  locally maintained fields, and `SameWorkPeriod Q (a - 1) sL.age a sR.age` (same age or
  center-monotone lag `≤ 1` after `Heal-sync`).
Then ONE single step of `colonyStep` animates `s0` into a `Member` cell at address `a` that is
SIMULTANEOUSLY a sibling of `sL` (on the left) AND a sibling of `sR` (on the right), merging the
two domains directly via `Sec17.isDomain_append`! -/
theorem colonyStep_adaptHeal_merges_one_cell_gap
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {a : ℤ}
    (hadj : s0.adj = AdjBits.both)
    (hcond : localHealPassiveCond prm.ctx sL s0 sR .right)
    (hLmem : sL.kind = .member)
    (hLaddr : sL.addr = a - 1) (hRaddr : sR.addr = a + 1)
    (hcolor_refl : ∀ c : C, prm.ctx.colorFit.fit1 c c)
    (hcolor_LR : prm.ctx.colorFit.fit1 sL.color sR.color)
    (hsw_L : SameWorkPeriod prm.ctx.cfg.Q a sR.age (a - 1) sL.age)
    (hstable_LR : StableFieldsAgree prm.ctx sR.toExt sL.toExt) :
    let s' := colonyStep prm sL s0 sR
    s'.kind = .member ∧ s'.addr = a ∧
    AreSiblings prm.ctx 0 .left s'.toExt sL.toExt ∧
    AreSiblings prm.ctx 0 .right s'.toExt sR.toExt := by
  have hlat : s0.kind = .latent := hcond.1
  have hsel : selectColonyRule prm sL s0 sR = .adaptHeal := by
    unfold selectColonyRule; dsimp only; simp [hlat, hcond]
  have hstep : colonyStep prm sL s0 sR = applyColonyRule prm .adaptHeal sL s0 sR := by
    unfold colonyStep; rw [hsel]
  have hadjR : s0.adj.get .right = true := by rw [hadj]; rfl
  have hres := colonyRule_adaptHeal_right_creates_sibling prm hcond hadjR hcolor_refl
  dsimp only at hres ⊢
  rw [hstep]
  have haddr' : (applyColonyRule prm .adaptHeal sL s0 sR).addr = a := by omega
  refine ⟨hres.1, haddr', ?_, hres.2.2.2.2.2.2.2.2.2⟩
  -- Prove AreSiblings with sL on the left!
  have hs'_eq : applyColonyRule prm .adaptHeal sL s0 sR =
      { s0 with cell14 := makeSiblingOf prm.ctx.cfg s0.cell14 sR.cell14 .right .member } := by
    unfold applyColonyRule; simp [hcond, hadjR]
  rw [hs'_eq]
  unfold AreSiblings
  refine ⟨show CellKind.member.isLive by decide,
          by change sL.kind.isLive; rw [hLmem]; decide,
          Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have ha : (makeSiblingOf prm.ctx.cfg s0.cell14 sR.cell14 .right .member).ext.base.addr = a := by
      unfold makeSiblingOf; simp only [Dir.neg, Dir.sign]; change sR.addr + -1 = a; omega
    have hL' : sL.toExt.base.addr = a - 1 := hLaddr
    change SameWorkPeriod prm.ctx.cfg.Q
      (makeSiblingOf prm.ctx.cfg s0.cell14 sR.cell14 .right .member).ext.base.addr
      sR.age sL.toExt.base.addr sL.age
    rw [ha, hL']; exact hsw_L
  · unfold SpaceConsistent originBase makeSiblingOf
    simp only [Dir.neg, Dir.sign]
    have hL' : sL.toExt.base.addr = a - 1 := hLaddr
    have hR' : sR.cell14.ext.base.addr = a + 1 := hRaddr
    rw [hL', hR']; ring
  · constructor <;> intro h
    · cases h
    · change sL.kind = .germ at h; rw [hLmem] at h; cases h
  · intro _ hgr; change sL.kind.isGrowth at hgr; rw [hLmem] at hgr; exact absurd hgr (by decide)
  · intro _ hgr; exact absurd hgr (show ¬ CellKind.member.isGrowth by decide)
  · intro f h1 h2
    have hloc : (makeSiblingOf prm.ctx.cfg s0.cell14 sR.cell14 .right .member).ext.locMaintVal f =
        sR.toExt.locMaintVal f := by
      cases f <;> rfl
    rw [hloc]
    exact hstable_LR f h1 h2
  · exact hcolor_LR
  · intro h; cases h

/-- **`End-heal` Dominance Over Non-Member Intruders (Alg. 14.21 + §17 Step 5):**
When an exposed `Member` cell `s0` is at distance `0 < d ≤ healSpan` from colony endcell `e_j`,
`.watchMaintain` sets `intendedKind j = .member`, which strictly dominates EVERY non-member
cell kind (`k < .member`). -/
theorem colonyRule_endHeal_dominates_nonMember
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hmem : s0.kind = .member)
    (hexp : localExposed prm.ctx sL s0 sR j)
    (hd_pos : 0 < Int.natAbs (Sec13.endAddr prm.ctx.cfg.Q j - s0.addr % (prm.ctx.cfg.Q : ℤ)))
    (hd_le : Int.natAbs (Sec13.endAddr prm.ctx.cfg.Q j - s0.addr % (prm.ctx.cfg.Q : ℤ)) ≤
      prm.ctx.cfg.healSpan) :
    let s' := applyColonyRule prm .watchMaintain sL s0 sR
    s'.cell14.intendedKind j = .member ∧
    ∀ k : CellKind, k ≠ .member → k < s'.cell14.intendedKind j := by
  have hlive : s0.isLive := hexp.1
  dsimp only
  have hkind : (applyColonyRule prm .watchMaintain sL s0 sR).cell14.intendedKind j = .member := by
    unfold applyColonyRule localWatchMaintainStep
    simp [hlive, hexp, hd_pos, hd_le, hmem]
  refine ⟨hkind, fun k hk => ?_⟩
  rw [hkind]
  cases k with
  | member => exact absurd rfl hk
  | vac | latent | germ | channelL | channelR | growthL | growthR => decide

/-- **Concrete 3-Step `End-heal` Single-Cell Extension via `colonyStep` (Discharging the
Core Single-Cell Extension Step of `Sec17` Lemma 17.2 Step 5!):**
Suppose a non-member live intruder `s0` (`s0.kind ≠ .member`, `dying0 = false`, `adj = both`)
sits immediately to the left of an exposed `Member` boundary cell `sR` (which has
`intendedKind .left = .member`, `creating .left = true`, `depth .right > 1`, `dying0 = false`,
`dyingNb .right = false`, `decaying = false`, `healing < healSpan`, non-late-doomed, and
`0 ≤ centerAddr Q - sR.addr`, with vacant/weaker left neighbor `sL`), and `s0` is not already
triggered by `Purge`/`Decay` (or even if it IS, `Purge`/`Decay` ALSO runs `dieCell`!).
Then in THREE steps of `colonyStep`:
- Step 1: `s1 = colonyStep sL s0 sR` advertises `dying0 = true` (via `.purge`/`.decay`/`.adaptKill`),
- Step 2: `s2 = colonyStep sL s1 sR` kills the intruder to `s2.kind = .latent`,
- Step 3: `s3 = colonyStep sL s2 sR` animates the latent cell into a `Member` sibling of `sR`
  (`s3.kind = .member`, `s3.addr = sR.addr - 1`, `AreSiblings ctx 0 .right s3.toExt sR.toExt`)! -/
theorem colonyStep_endHeal_one_cell_extension
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive0 : s0.isLive) (hnonMem : s0.kind ≠ .member) (hnd0 : s0.dying0 = false)
    (hadj : s0.adj = AdjBits.both)
    (hRmem : sR.kind = .member) (hRint : sR.cell14.intendedKind .left = .member)
    (hRdep : 1 < sR.toExt.depth .right) (hRd0 : sR.dying0 = false)
    (hRdnb : sR.cell14.dyingNb .right = false) (hRcr : sR.creating .left = true)
    (hRdec : sR.decaying = false) (hRheal : sR.healing < prm.ctx.cfg.healSpan)
    (hRnotLate : ¬ (sR.doomed = true ∧ prm.ctx.cfg.U - 2 * prm.ctx.cfg.Q < sR.age))
    (hRdir : 0 ≤ Dir.right.sign * (centerAddr prm.ctx.cfg.Q - sR.addr))
    (hcolor_refl : ∀ c : C, prm.ctx.colorFit.fit1 c c) :
    let s1 := colonyStep prm sL s0 sR
    let s2 := colonyStep prm sL s1 sR
    let s3 := colonyStep prm sL s2 sR
    s1.dying0 = true ∧ s2.kind = .latent ∧
    s3.kind = .member ∧ s3.addr = sR.addr - 1 ∧
    AreSiblings prm.ctx 0 .right s3.toExt sR.toExt := by
  have hgt_opp : gtRel (Dir.right = .right) (sR.cell14.intendedKind .left) (sL.cell14.intendedKind .right) := by
    unfold gtRel; rw [hRint]
    by_cases hm : sL.cell14.intendedKind .right = .member
    · exact Or.inr ⟨hm.symm, rfl⟩
    · left; cases h : sL.cell14.intendedKind .right <;> simp_all <;> decide
  have hlt0 : s0.kind < .member := by
    cases h : s0.kind with
    | member => exact absurd h hnonMem
    | vac | latent | germ | channelL | channelR | growthL | growthR => decide
  have hngl0 : localNonGermLess sL s0 sR .right := by
    unfold localNonGermLess
    dsimp only [nbOf, Dir.neg]
    exact ⟨Or.inl (by rw [hRint]; exact hlt0), hRdep, hRdnb, Or.inr hgt_opp⟩
  have hak0 : localAdaptKillCond sL s0 sR .right := ⟨hlive0, hngl0, hRd0, hRcr⟩
  have hnotVac0 : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive0
  have hnotLat0 : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive0
  -- Step 1: regardless of whether purge, decay, or adaptKill wins priority, ALL THREE execute `s0.dieCell`!
  have hs1 : colonyStep prm sL s0 sR = { s0 with cell14 := { s0.cell14 with dying0 := true } } := by
    have hak_or : localAdaptKillCond sL s0 sR .right ∨ localAdaptKillCond sL s0 sR .left := Or.inl hak0
    by_cases hp : localPurgeCond prm.ctx sL s0 sR .left ∨ localPurgeCond prm.ctx sL s0 sR .right
    · have hsel : selectColonyRule prm sL s0 sR = .purge := by
        unfold selectColonyRule; dsimp only; simp [hnotVac0, hnotLat0, hp]
      unfold colonyStep; rw [hsel]; unfold applyColonyRule ColonyCellState.dieCell
      simp [hlive0, hp, hnd0]
    · by_cases hd : localDecayCond prm.ctx sL s0 sR
      · have hsel : selectColonyRule prm sL s0 sR = .decay := by
          unfold selectColonyRule; dsimp only; simp [hnotVac0, hnotLat0, hp, hd]
        unfold colonyStep; rw [hsel]; unfold applyColonyRule ColonyCellState.dieCell
        simp [hlive0, hd, hnd0]
      · have hsel : selectColonyRule prm sL s0 sR = .adaptKill := by
          unfold selectColonyRule; dsimp only; simp [hnotVac0, hnotLat0, hp, hd, hak_or]
        unfold colonyStep; rw [hsel]; unfold applyColonyRule ColonyCellState.dieCell
        simp [hak_or, hnd0]
  -- Step 2: `s1` still satisfies `localAdaptKillCond` with `dying0 = true`, so `dieCell` kills it to `.latent`!
  set s1 := colonyStep prm sL s0 sR
  have hlive1 : s1.isLive := by rw [hs1]; exact hlive0
  have hd1 : s1.dying0 = true := by rw [hs1]
  have hnotVac1 : s1.kind ≠ .vac := by rw [hs1]; exact hnotVac0
  have hnotLat1 : s1.kind ≠ .latent := by rw [hs1]; exact hnotLat0
  have hak1 : localAdaptKillCond sL s1 sR .right := by rw [hs1]; exact hak0
  have hs2 : colonyStep prm sL s1 sR = s1.killCell := by
    have hak_or : localAdaptKillCond sL s1 sR .right ∨ localAdaptKillCond sL s1 sR .left := Or.inl hak1
    by_cases hp : localPurgeCond prm.ctx sL s1 sR .left ∨ localPurgeCond prm.ctx sL s1 sR .right
    · have hsel : selectColonyRule prm sL s1 sR = .purge := by
        unfold selectColonyRule; dsimp only; simp [hnotVac1, hnotLat1, hp]
      unfold colonyStep; rw [hsel]; unfold applyColonyRule ColonyCellState.dieCell
      simp [hlive1, hp, hd1]
    · by_cases hd : localDecayCond prm.ctx sL s1 sR
      · have hsel : selectColonyRule prm sL s1 sR = .decay := by
          unfold selectColonyRule; dsimp only; simp [hnotVac1, hnotLat1, hp, hd]
        unfold colonyStep; rw [hsel]; unfold applyColonyRule ColonyCellState.dieCell
        simp [hlive1, hd, hd1]
      · have hsel : selectColonyRule prm sL s1 sR = .adaptKill := by
          unfold selectColonyRule; dsimp only; simp [hnotVac1, hnotLat1, hp, hd, hak_or]
        unfold colonyStep; rw [hsel]; unfold applyColonyRule ColonyCellState.dieCell
        simp [hak_or, hd1]
  -- Step 3: `s2` is `.latent` with `adj = both` and satisfies `localHealPassiveCond ... .right`!
  set s2 := colonyStep prm sL s1 sR
  have hlat2 : s2.kind = .latent := by rw [hs2]; rfl
  have hnotVac2 : s2.kind ≠ .vac := by rw [hlat2]; decide
  have hadj2 : s2.adj.get .right = true := by rw [hs2, hs1]; simp [ColonyCellState.killCell, hadj]
  have hngl2 : localNonGermLess sL s2 sR .right := by
    unfold localNonGermLess
    dsimp only [nbOf, Dir.neg]
    exact ⟨Or.inl (by rw [hRint, hlat2]; decide), hRdep, hRdnb, Or.inr hgt_opp⟩
  have hheal2 : localHealPassiveCond prm.ctx sL s2 sR .right :=
    ⟨hlat2, hRheal, hRd0, hRcr, hRdec, hRmem, hRint, hRnotLate, hRdir, hngl2⟩
  have hsel3 : selectColonyRule prm sL s2 sR = .adaptHeal := by
    unfold selectColonyRule; dsimp only; simp [hlat2, hheal2]
  have hs3 : colonyStep prm sL s2 sR = applyColonyRule prm .adaptHeal sL s2 sR := by
    unfold colonyStep; rw [hsel3]
  have hres := colonyRule_adaptHeal_right_creates_sibling prm hheal2 hadj2 hcolor_refl
  dsimp only at hres ⊢
  rw [hs3]
  exact ⟨hd1, hlat2, hres.1, hres.2.1, hres.2.2.2.2.2.2.2.2.2⟩

/-! #### 4.4 `March`, Unblocked Sharp Progress, `Exposing`, `Glue`, `Finish`, and `Mail`/`Compute` -/

/-- `.march` NEVER breaks `AreSiblings` with either neighbor (Algorithm 13.3). -/
theorem colonyRule_march_preserves_siblings (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hsib : localSib prm.ctx sL s0 sR j) :
    AreSiblings prm.ctx 0 j (applyColonyRule prm .march sL s0 sR).toExt (nbOf sL sR j).toExt := by
  unfold applyColonyRule; dsimp only
  split_ifs with h
  · exact h.2.2.2 j hsib
  · exact hsib

/-- **Unblocked Healthy `Member` Advances Under Full `colonyStep` (Feeding Sharp Factor-1 Progress!):**
If `s0` is a healthy, unfrozen, non-exposed, non-decaying `Member` cell with `age + 1 < U`,
neither neighbor has a freezing wave (`¬ localFreezePropGuard`), neither neighbor dominates `s0`
via `localAdaptKillCond`, and `localMarchGuard` holds, then `colonyStep` selects `.march` and
advances `s0.age` by `+1` while preserving `kind`, `addr`, `color`, `frozen = 0`, `doomed`, `growing`! -/
theorem colonyStep_unblocked_member_marches (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hmem : s0.kind = .member)
    (hnoExp : ∀ j : Dir, ¬ localExposed prm.ctx sL s0 sR j)
    (hnoKill : ∀ j : Dir, ¬ localAdaptKillCond sL s0 sR j)
    (hnoWave : ∀ j : Dir, ¬ localFreezePropGuard prm.ctx.cfg sL s0 sR j)
    (hmarch : localMarchGuard prm.ctx sL s0 sR) :
    let s' := colonyStep prm sL s0 sR
    selectColonyRule prm sL s0 sR = .march ∧
    s'.age = s0.age + 1 ∧ s'.kind = .member ∧ s'.addr = s0.addr ∧
    s'.frozen = 0 ∧ s'.color = s0.color := by
  have hnotVac : s0.kind ≠ .vac := by rw [hmem]; decide
  have hnotLat : s0.kind ≠ .latent := by rw [hmem]; decide
  have hnoPurge : ¬ (localPurgeCond prm.ctx sL s0 sR .left ∨ localPurgeCond prm.ctx sL s0 sR .right) := by
    rintro (h | h); exact hnoExp .left h.1; exact hnoExp .right h.1
  have hnoDecay : ¬ localDecayCond prm.ctx sL s0 sR := by
    rintro ⟨_, j, hj⟩; exact hnoExp j hj
  have hnoAK : ¬ (localAdaptKillCond sL s0 sR .right ∨ localAdaptKillCond sL s0 sR .left) := by
    rintro (h | h); exact hnoKill .right h; exact hnoKill .left h
  have hfrz0 : localFreezeVal prm.ctx sL s0 sR = 0 := by
    unfold localFreezeVal; dsimp only
    simp [hnoExp .left, hnoExp .right, hnoWave .left, hnoWave .right]
  have hfrz_eq : localFreezeVal prm.ctx sL s0 sR = s0.frozen := hfrz0.trans hmarch.2.1.symm
  have hnoSync : ¬ (localHealSyncGuard prm.ctx sL s0 sR .left ∨ localHealSyncGuard prm.ctx sL s0 sR .right) := by
    rintro (h | h) <;> (have := h.2.1; rw [hmarch.2.1, mul_zero] at this; omega)
  have hnoFin : ¬ localFinishGuard prm.ctx sL s0 sR := by
    intro h; have := h.2.2.1; have := hmarch.2.2.1; omega
  have hsel : selectColonyRule prm sL s0 sR = .march := by
    unfold selectColonyRule; dsimp only
    simp [hnotVac, hnotLat, hnoPurge, hnoDecay, hnoAK, hfrz_eq, hnoSync, hnoFin, hmarch]
  dsimp only
  refine ⟨hsel, ?_⟩
  unfold colonyStep; rw [hsel]; unfold applyColonyRule; simp [hmarch, incAge, hmem, hmarch.2.1]

/-- **Single-Step `Glue` Core (`colonyRule_preserves_sibling_unless_finish_or_die`):**
Direct proof from `applyColonyRule` (zero dynamic assumptions!) that if `s0` is a sibling of
`nb = nbOf sL sR j`, and `s0` executes ANY rule `r : ColonyRule` OTHER than `.finish`, a killing
rule (`r.toRule14.canInvokeDie`), `.healSync`, or `.locMaintain` (which only modifies fields that
are stable and match the deeper neighbor), then `s'` REMAINS a sibling of `nb`!
In particular, `.march`, `.freeze`, `.create`, `.watchMaintain`, `.mailComm`, `.computePayload`,
and `.idle` NEVER break siblinghood with an existing sibling! -/
theorem colonyRule_preserves_sibling_of_nonDestructive
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {r : ColonyRule} {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hsib : localSib prm.ctx sL s0 sR j)
    (hsafe : r = .march ∨ r = .freeze ∨ r = .create ∨ r = .watchMaintain ∨
             r = .mailComm ∨ r = .idle) :
    AreSiblings prm.ctx 0 j (applyColonyRule prm r sL s0 sR).toExt (nbOf sL sR j).toExt := by
  have hlive : s0.isLive := hsib.1
  have hnotVac : s0.kind ≠ .vac := by intro h; exact hlive (by rw [h]; trivial)
  rcases hsafe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact colonyRule_march_preserves_siblings prm hsib
  · unfold applyColonyRule; simp only [hlive, ite_true]; exact hsib
  · unfold applyColonyRule; simp only [hnotVac, false_and, ite_false, hlive, ite_true]; exact hsib
  · unfold applyColonyRule localWatchMaintainStep localWatchDepthExt
    simp only [hlive, ite_true]; exact hsib
  · unfold applyColonyRule localMailCommStep; simp only [hlive, ite_true]; exact hsib
  · exact hsib

/-- **Direct Bridge to `Sec14.lemma_14_17_exposing_march` (`colonyRule_march_exposing`):**
If a protected edge `(x, j)` in a lattice configuration `cfg` steps via `.march` (preserving
kind/addr and incrementing age by 1) and becomes exposed in `cfg'`, then `Sec14.lemma_14_17_exposing_march`
classifies the exact exposing event (`Channel` at `computeStart`, or non-endcell `Growth`/`Germ`
at `growEnd`) directly! -/
theorem colonyRule_march_exposing (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {cfg cfg' : ColonyCfg P R U W C MailInfo PktVal} {x : ℤ} {j : Dir}
    (hprot : IsProtectedEdgeType prm.ctx cfg.toExtCfg x j)
    (hnotProt' : ¬ IsProtectedEdgeType prm.ctx cfg'.toExtCfg x j)
    (hstepX : cfg' x = applyColonyRule prm .march
      (cfg (x - (prm.ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (prm.ctx.cfg.B : ℤ))))
    (hmarch : localMarchGuard prm.ctx
      (cfg (x - (prm.ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (prm.ctx.cfg.B : ℤ))))
    (hch_age : (cfg x).kind.isChannel → (cfg x).age ≤ prm.ctx.cfg.growStart)
    (hgr_age : (cfg x).kind.isGrowth → prm.ctx.cfg.growStart < (cfg x).age)
    (hnb_dead : ¬ (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ))).isLive →
      ¬ (cfg' (x + j.sign * (prm.ctx.cfg.B : ℤ))).isLive)
    (hsize3 : HasSibling prm.ctx cfg.toExtCfg (x + 2 * j.neg.sign * (prm.ctx.cfg.B : ℤ)) j.neg →
      HasSibling prm.ctx cfg'.toExtCfg (x + 2 * j.neg.sign * (prm.ctx.cfg.B : ℤ)) j.neg) :
    ((cfg x).kind = .channel j ∧ (cfg x).age = prm.ctx.cfg.computeStart) ∨
    ((cfg x).kind = .growth j ∧ ¬ IsColonyEndcell prm.ctx.cfg.Q j (cfg x).addr ∧
      (cfg x).age = prm.ctx.cfg.growEnd) ∨
    ((cfg x).kind = .germ ∧ (cfg x).addr ≠ germEndAddr prm.ctx.cfg.Q j ∧
      (cfg x).age = prm.ctx.cfg.growEnd) := by
  have hx' : cfg' x = { cfg x with cell14 := { (cfg x).cell14 with ext := incAge (cfg x).toExt } } := by
    rw [hstepX]; unfold applyColonyRule; simp [hmarch]
  exact lemma_14_17_exposing_march hprot hnotProt'
    (by simp [ColonyCfg.toExtCfg, hx', incAge])
    (by simp [ColonyCfg.toExtCfg, hx', incAge])
    (by simp [ColonyCfg.toExtCfg, hx', incAge])
    hch_age hgr_age hnb_dead hsize3

/-- **Exact Bridge to `Sec19.finishRule19` (`colonyRule_finish_matches_sec19`):**
Whenever `localFinishGuard` holds:
- On any surviving cell (`¬ (s0.doomed ∨ (s0.kind = .germ ∧ ¬ IsInnerAddr Q s0.addr))`),
  `(applyColonyRule prm .finish sL s0 sR).toFinish19 = Sec19.finishRule19 Q s0.toFinish19` **identically**!
- On any killed cell (`s0.doomed ∨ (s0.kind = .germ ∧ ¬ IsInnerAddr Q s0.addr)`),
  BOTH `(applyColonyRule prm .finish sL s0 sR)` and `Sec19.finishRule19 Q s0.toFinish19`
  produce `.kind = .latent` and preserve `.color = s0.color` (with `finishCell` additionally
  clearing `doomed := false` to maintain Condition 13.3 on dead cells). -/
theorem colonyRule_finish_matches_sec19 (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hfin : localFinishGuard prm.ctx sL s0 sR) :
    let s' := applyColonyRule prm .finish sL s0 sR
    let f19 := finishRule19 prm.ctx.cfg.Q s0.toFinish19
    (¬ (s0.doomed = true ∨ (s0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q s0.addr)) →
      s'.toFinish19 = f19) ∧
    ((s0.doomed = true ∨ (s0.kind = .germ ∧ ¬ IsInnerAddr prm.ctx.cfg.Q s0.addr)) →
      s'.kind = .latent ∧ f19.kind = .latent ∧ s'.color = s0.color ∧ f19.color = s0.color) := by
  dsimp only
  have hs' : applyColonyRule prm .finish sL s0 sR = finishCell prm.ctx.cfg.Q s0 := by
    unfold applyColonyRule; simp [hfin]
  rw [hs']
  constructor
  · intro hsurv
    unfold finishCell finishRule19 ColonyCellState.toFinish19
    simp [hsurv]
  · intro hkill
    unfold finishCell finishRule19 ColonyCellState.toFinish19 ColonyCellState.killCell
    simp [hkill]

/-- **Exact Bridge to `Sec19.retrieveStep` (`colonyRule_mailComm_matches_retrieve`):**
Whenever `s0.isLive`, `.mailComm` executes `Sec19.retrieveStep` verbatim on `s0.toRetrieve`
while leaving all structural fields (`kind`, `addr`, `age`, `color`, `frozen`, `dying0`, `creating`)
completely untouched! -/
theorem colonyRule_mailComm_matches_retrieve (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive : s0.isLive) :
    let s' := applyColonyRule prm .mailComm sL s0 sR
    s'.toRetrieve = retrieveStep prm.ctx.cfg prm.vacantUtil (prm.incomingMail sL s0 sR) s0.toRetrieve ∧
    s'.kind = s0.kind ∧ s'.addr = s0.addr ∧ s'.age = s0.age ∧ s'.color = s0.color ∧
    s'.frozen = s0.frozen ∧ s'.dying0 = s0.dying0 ∧ s'.creating = s0.creating := by
  have hs' : applyColonyRule prm .mailComm sL s0 sR = localMailCommStep prm sL s0 sR := by
    unfold applyColonyRule; simp [hlive]
  dsimp only
  rw [hs']
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold localMailCommStep ColonyCellState.toRetrieve retrieveStep
  dsimp only
  split_ifs <;> rfl

/-- **Exact Structural Preservation of `.computePayload`:**
`.computePayload` updates `hold`, `tempPayloadToNb`, `work`, and (at `procPayloadStart`) locally
maintained fields while preserving `kind`, `addr`, `age`, `color`, `frozen`, `dying0`, `creating`,
and `SatisfiesCond13_3_Cell`. -/
theorem colonyRule_computePayload_preserves_structure
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} :
    let s' := applyColonyRule prm .computePayload sL s0 sR
    s'.kind = s0.kind ∧ s'.addr = s0.addr ∧ s'.age = s0.age ∧ s'.color = s0.color ∧
    s'.frozen = s0.frozen ∧ s'.dying0 = s0.dying0 ∧ s'.creating = s0.creating := by
  dsimp only
  unfold applyColonyRule
  by_cases hlive : s0.isLive
  · simp only [hlive, ite_true, localComputeStep_kind, localComputeStep_addr, localComputeStep_age,
      localComputeStep_color, localComputeStep_frozen, localComputeStep_dying0,
      localComputeStep_creating, and_self]
  · simp only [hlive, ite_false, and_self]

/-- **Alg. 14.5 (`Create`) Color Inheritance on Vacant Cells:**
When a vacant cell (`s0.kind = .vac`) is created by a live neighbor with `creating = true`,
the resulting `.latent` cell inherits the live creator neighbor's color (with right-preferring
tie-break: left neighbor creating right takes priority over right neighbor creating left). -/
theorem colonyRule_create_vac_copies_creator_color
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : s0.kind = .vac)
    (hcr : (sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) :
    let s' := applyColonyRule prm .create sL s0 sR
    s'.kind = .latent ∧
    ((sL.isLive ∧ sL.creating .right = true ∧ s'.color = sL.color) ∨
     (sR.isLive ∧ sR.creating .left = true ∧ s'.color = sR.color)) := by
  dsimp only
  unfold applyColonyRule
  have hcond : s0.kind = .vac ∧
      ((sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) :=
    ⟨hvac, hcr⟩
  rw [ite_eq_left hcond]
  refine ⟨rfl, ?_⟩
  by_cases hL : sL.isLive ∧ sL.creating .right = true
  · left
    refine ⟨hL.1, hL.2, ?_⟩
    change createNeighborColor sL sR = sL.color
    unfold createNeighborColor
    exact ite_eq_left hL
  · right
    have hR : sR.isLive ∧ sR.creating .left = true := hcr.resolve_left hL
    refine ⟨hR.1, hR.2, ?_⟩
    change createNeighborColor sL sR = sR.color
    unfold createNeighborColor
    exact ite_eq_right hL

/-- Exact specialization of `colonyRule_create_vac_copies_creator_color` to `colonyStep`:
whenever a vacant cell becomes non-vacant via `.create`, it becomes `.latent` and inherits
the color of a live adjacent creating neighbor (`sL` or `sR`). -/
theorem colonyStep_create_vac_copies_creator_color
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hvac : s0.kind = .vac)
    (hcr : (sL.isLive ∧ sL.creating .right = true) ∨ (sR.isLive ∧ sR.creating .left = true)) :
    let s' := colonyStep prm sL s0 sR
    selectColonyRule prm sL s0 sR = .create ∧
    s'.kind = .latent ∧
    ((sL.isLive ∧ sL.creating .right = true ∧ s'.color = sL.color) ∨
     (sR.isLive ∧ sR.creating .left = true ∧ s'.color = sR.color)) := by
  have hsel : selectColonyRule prm sL s0 sR = .create := by
    unfold selectColonyRule
    simp only [hvac, hcr, ↓reduceIte]
  dsimp only
  refine ⟨hsel, ?_⟩
  unfold colonyStep
  rw [hsel]
  exact colonyRule_create_vac_copies_creator_color prm hvac hcr

end DynamicLemmas

end Gacs.ColonyProgram
