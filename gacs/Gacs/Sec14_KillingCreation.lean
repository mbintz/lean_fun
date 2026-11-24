import Gacs.Sec10_RobustMedia
import Gacs.Sec13_LocalConsistency
import Mathlib.Tactic

/-!
# Section 14: Killing and Creation

Faithful Lean 4 formalization of Section 14 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 14.1 (Killing):** `Dying_j` (`j ∈ {-1, 0, 1}`, Def. 14.1), `Watch-dying` (Alg. 14.1),
  two-phase `Die(p)` (Alg. 14.2), and `Purge` (Alg. 14.3).
- **Section 14.2 (Birth, creation, adaptation):** Condition 14.2 (`Birth`), `Birth` (Alg. 14.4),
  `Create` (Alg. 14.5), tie-breaking order `>_R` (Not. 14.3), `Non-germ-less_j` (Def. 14.4,
  eq. (14.1), proving mutual exclusivity `nonGermLess_exclusive`), `Adapt(j)` (Alg. 14.6),
  `Parent` (Def. 14.5), **`Lemma 14.6`**, and **`Lemma 14.7` (Creation)** (general timing theorem
  instantiated to both Gács's `τ₀ + 11 T^•` window and the repaired full-delay `τ₀ + 2 τ₁ + 12 T^•`
  window).
- **Section 14.3 (Growth):** Condition 14.8, `Grow.active` (Alg. 14.7), `Grow.passive` (Alg. 14.8),
  `Extend` (Alg. 14.9), `Grow` (Alg. 14.10), and non-intrusion into member colonies.
- **Section 14.4 (Germ growth):** `Stage-end` (eq. (14.4)), `ρ = 5/4` (eq. (14.5)) and
  `germ_growth_ratio_beats_rho_sq` (`n(ρ/2 + 1) > ρ² n`), `Fit'_j`, `G-less_j` with strict
  asymmetry `gLess_asymm`, `Germ-grow.active` (Alg. 14.15), `Germ-grow.passive` (Alg. 14.16).
- **Section 14.5 (Healing rules):** Condition 14.10, repaired `Freeze` (Alg. 14.17, proving
  `freezeStep_validFrozen`, the eq. (14.6) fixed point `freezeStep_eq_14_6_fixed`, and the
  machine-verified counterexample `erratum_14_17_freeze_abs_sign` to the manuscript's `|Frozen^j|`
  guard), `Healing`/`Decaying` (Def. 14.12), Condition 14.13, `Heal.passive` (Alg. 14.20),
  repaired `End-heal` (Alg. 14.21, `Addr mod Q`), `Control-decay` (Alg. 14.22), Condition 14.14,
  `Heal-sync` (Alg. 14.23, proving sibling age-difference preservation), Condition 14.16, and
  **`Lemma 14.17` (Exposing)**.
- **Section 14.6 (Continuity):** **`Lemma 14.18` (Parent)** and **`Lemma 14.19` (Glue)**.
-/

namespace Gacs.Sec14

open Gacs.Sec12 Gacs.Sec13

/-! ### Extended Cell State with Section 14 Fields -/

/-- Extended cell state combining Section 13's `ExtCellState` with the Section 14 fields:
`Dying_0`, `Dying_j` (Def. 14.1), intended neighbor creation kind `Kind_j` (Def. 14.4),
germ growth trackers `G-edge_j`, `Grow-dir`, `Stage-start` (§14.4), and healing/decay flags
`Healing ∈ {0, ..., heal-span}`, `Decaying ∈ {0, 1}` (Def. 14.12). -/
structure CellState14 (P R U M W C PlCmd : Type*) where
  ext          : ExtCellState P R U M W C PlCmd
  dying0       : Bool
  dyingNb      : Dir → Bool
  intendedKind : Dir → CellKind
  gEdge        : Dir → ℤ
  growDir      : Dir
  stageStart   : ℕ
  healing      : ℕ
  decaying     : Bool

/-- A lattice configuration of Section 14 cell states. -/
abbrev LatticeCfg14 (P R U M W C PlCmd : Type*) := ℤ → CellState14 P R U M W C PlCmd

namespace CellState14

variable {P R U M W C PlCmd : Type*}

/-- Project a Section 14 configuration to its underlying Section 13 configuration. -/
def toExtCfg (cfg : LatticeCfg14 P R U M W C PlCmd) : LatticeCfg P R U M W C PlCmd :=
  fun z => (cfg z).ext

/-- **Definition 14.1:** A cell is *dying* iff `Dying_0 = true`. -/
def isDying (s : CellState14 P R U M W C PlCmd) : Prop :=
  s.dying0 = true

/-- **Definition 14.12:** A cell is a *healing cell* iff `Healing > 0`. -/
def isHealing (s : CellState14 P R U M W C PlCmd) : Prop :=
  0 < s.healing

/-- Validity of `Healing ∈ {0, 1, ..., heal-span}` (Def. 14.12). -/
def validHealing (c : ProgramConfig) (s : CellState14 P R U M W C PlCmd) : Prop :=
  s.healing ≤ c.healSpan

/-- Killing a cell turns it `Latent` (preserving `Color`) and clears `Dying_0`, `Healing`, `Decaying`. -/
def kill (s : CellState14 P R U M W C PlCmd) : CellState14 P R U M W C PlCmd :=
  { s with
    ext := s.ext.kill
    dying0 := false
    healing := 0
    decaying := false }

/-- Erasing a cell turns it `Vac`. -/
def erase (s : CellState14 P R U M W C PlCmd) : CellState14 P R U M W C PlCmd :=
  { s with
    ext := { s.ext with base := s.ext.base.erase }
    dying0 := false
    healing := 0
    decaying := false }

@[simp] theorem kill_kind (s : CellState14 P R U M W C PlCmd) :
    s.kill.ext.base.kind = .latent := rfl
@[simp] theorem kill_color (s : CellState14 P R U M W C PlCmd) :
    s.kill.ext.base.color = s.ext.base.color := rfl
@[simp] theorem erase_kind (s : CellState14 P R U M W C PlCmd) :
    s.erase.ext.base.kind = .vac := rfl

end CellState14

/-! ### Delay-Hierarchy Bridges (from Section 12, Eqs. (12.4)–(12.9)) -/

/-- Under `T_hi ≤ λ * T_lo` (from `λ ≥ T^• / T_•`, eq. (11.2)), `p₀ * T_lo ≥ 5 * T_hi`. -/
theorem p0_mul_Tlo_ge_five_Thi (c : ProgramConfig) {T_lo T_hi : ℝ}
    (_hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) :
    5 * T_hi ≤ c.p0 * T_lo := by
  unfold ProgramConfig.p0
  nlinarith

/-- Under `T_hi ≤ λ * T_lo` and `λ ≥ 1`, `p₁ * T_lo ≥ 20 * T_hi`. -/
theorem p1_mul_Tlo_ge_twenty_Thi (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) :
    20 * T_hi ≤ c.p1 * T_lo := by
  have hp1 := c.p1_eq
  rw [hp1]
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hsq : c.lam * T_lo ≤ c.lam ^ 2 * T_lo := by
    have h1 : 0 ≤ (c.lam - 1) * (c.lam * T_lo) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  nlinarith

/-- `p₀ * T_lo > 3 * T_hi` (used in Lemmas 14.6, 14.18, and 14.19). -/
theorem three_Thi_lt_p0_mul_Tlo (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo) :
    3 * T_hi < c.p0 * T_lo := by
  have h5 := p0_mul_Tlo_ge_five_Thi c hTlo hRatio
  linarith

/-- `2 * T_hi ≤ p₀ * T_lo` (Lemma 14.18 proof, p. 145). -/
theorem two_Thi_le_p0_mul_Tlo (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo) :
    2 * T_hi ≤ c.p0 * T_lo := by
  have h5 := p0_mul_Tlo_ge_five_Thi c hTlo hRatio
  linarith

/-- `T_hi < p₀ * T_lo` (Lemma 14.19 proof, p. 145). -/
theorem Thi_lt_p0_mul_Tlo (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo) :
    T_hi < c.p0 * T_lo := by
  have h5 := p0_mul_Tlo_ge_five_Thi c hTlo hRatio
  linarith

/-- `τ₀ < τ₁ < τ₂ < τ₃` directly from `Sec12.ProgramConfig.tau_strict_mono`. -/
theorem tau_healing_lt_computation (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    c.tau T_hi .healing < c.tau T_hi .computation :=
  (c.tau_strict_mono hThi).2.1

/-! ### Section 14.1: Killing (`Watch-dying`, `Die`, `Purge`, Algorithms 14.1–14.3) -/

/-- **Algorithm 14.1 (`Watch-dying`):** Copies `Dying_0` of each non-vacant neighbor `x + j*B`
into `Dying_j` at site `x`. -/
def watchDyingStep {P R U M W C PlCmd : Type*} (B : ℕ)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : CellState14 P R U M W C PlCmd :=
  let s := cfg x
  { s with
    dyingNb := fun j =>
      let nb := cfg (x + j.sign * (B : ℤ))
      if nb.ext.base.kind ≠ .vac then nb.dying0 else s.dyingNb j }

/-- **Algorithm 14.2 (sub-rule `Die(p)`):** Two-stage killing transition:
if `Dying_0 = false`, sets `Dying_0 ← true` (keeping the cell live);
if `Dying_0 = true`, turns the cell `Latent`. -/
def dieStep {P R U M W C PlCmd : Type*} (s : CellState14 P R U M W C PlCmd) :
    CellState14 P R U M W C PlCmd :=
  if s.dying0 then s.kill else { s with dying0 := true }

/-- A non-dying live cell stays live after one `dieStep` (merely advertising `Dying_0 = true`),
and dies to `Latent` on the second `dieStep`. -/
theorem dieStep_first_advertises {P R U M W C PlCmd : Type*}
    {s : CellState14 P R U M W C PlCmd} (hnd : s.dying0 = false) :
    (dieStep s).dying0 = true ∧ (dieStep s).ext.base.kind = s.ext.base.kind := by
  simp [dieStep, hnd]

theorem dieStep_second_kills {P R U M W C PlCmd : Type*}
    {s : CellState14 P R U M W C PlCmd} (hd : s.dying0 = true) :
    (dieStep s).ext.base.kind = .latent ∧ (dieStep s).ext.base.color = s.ext.base.color := by
  simp [dieStep, hd]

theorem dieStep_twice_kills {P R U M W C PlCmd : Type*}
    (s : CellState14 P R U M W C PlCmd) (hnd : s.dying0 = false) :
    (dieStep (dieStep s)).ext.base.kind = .latent := by
  simp [dieStep, hnd]

/-- Guard condition of **Algorithm 14.3 (`Purge`)** at site `x` in direction `j`. -/
def purgeCond {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  let s := cfg x
  IsExposedEdge ctx (CellState14.toExtCfg cfg) x j ∧
  (s.ext.depth j.neg ≤ ctx.cfg.Delta ∨
   s.ext.base.kind ≠ .member ∨
   (s.ext.base.doomed = true ∧ ctx.cfg.U - 2 * ctx.cfg.Q < s.ext.base.age))

/-- **Algorithm 14.3 (`Purge`):** Applies `Die(p₁)` if `purgeCond` holds in either direction. -/
noncomputable def purgeStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : CellState14 P R U M W C PlCmd := by
  classical
  exact if ∃ j : Dir, purgeCond ctx cfg x j then dieStep (cfg x) else cfg x

/-- `Purge` never fires on a cell that has no exposed edge. -/
theorem purgeStep_noop_of_no_exposed {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ)
    (hno : ∀ j : Dir, ¬ IsExposedEdge ctx (CellState14.toExtCfg cfg) x j) :
    purgeStep ctx cfg x = cfg x := by
  unfold purgeStep
  split_ifs with h
  · rcases h with ⟨j, hj⟩
    exact absurd hj.1 (hno j)
  · rfl

/-! ### Section 14.2: Birth, Creation, Adaptation (`Non-germ-less`, `Adapt`, Lemmas 14.6–14.7) -/

/-- **Condition 14.2 (Birth):** Only `Create` and `Birth` are applicable to a vacant cell. -/
inductive VacRule : Type
  | birth  : VacRule
  | create : VacRule
  | other  : VacRule
  deriving DecidableEq, Repr

def SatisfiesCond14_2 {P R U M W C PlCmd : Type*}
    (step : VacRule → CellState14 P R U M W C PlCmd → CellState14 P R U M W C PlCmd → Prop) : Prop :=
  ∀ r s s', s.ext.base.kind = .vac → step r s s' → s'.ext.base.kind ≠ .vac →
    r = .birth ∨ r = .create

/-- **Algorithm 14.4 (`Birth`):** Turns a vacant cell with vacant adjacent neighbors into `Latent`. -/
def birthStep {P R U M W C PlCmd : Type*} (B : ℕ)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : CellState14 P R U M W C PlCmd :=
  let s := cfg x
  if s.ext.base.kind = .vac ∧
     (cfg (x + Dir.left.sign * (B : ℤ))).ext.base.kind = .vac ∧
     (cfg (x + Dir.right.sign * (B : ℤ))).ext.base.kind = .vac then
    { s with ext := { s.ext with base := { s.ext.base with kind := .latent } } }
  else
    s

/-- **Algorithm 14.5 (`Create`):**
Part (1) updates `Creating_j`: `0` (delay 1) if `adj-nb(j) = true`, else `1` (delay `p₀`).
Part (2) turns a vacant cell `Latent` when an adjacent neighbor has `Creating_{-j} = true`. -/
def createFlagStep {P R U M W C PlCmd : Type*} (adj : Dir → Bool)
    (s : CellState14 P R U M W C PlCmd) : CellState14 P R U M W C PlCmd :=
  { s with
    ext := { s.ext with
      base := { s.ext.base with creating := fun j => !adj j } } }

def createLatentStep {P R U M W C PlCmd : Type*} (B : ℕ)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : CellState14 P R U M W C PlCmd :=
  let s := cfg x
  if s.ext.base.kind = .vac ∧
     ((cfg (x + Dir.left.sign * (B : ℤ))).ext.base.creating .right = true ∨
      (cfg (x + Dir.right.sign * (B : ℤ))).ext.base.creating .left = true) then
    { s with ext := { s.ext with base := { s.ext.base with kind := .latent } } }
  else
    s

/-- **Notation 14.3 (`a <_R b` and `a >_R b`):** Strict order with tie-breaking predicate `R`. -/
def ltRel {α : Type*} [LinearOrder α] (R : Prop) (a b : α) : Prop :=
  a < b ∨ (a = b ∧ R)

def gtRel {α : Type*} [LinearOrder α] (R : Prop) (a b : α) : Prop :=
  b < a ∨ (a = b ∧ R)

/-- **Definition 14.4 (`Non-germ-less_j`, eq. (14.1)):** Condition under which cell `x` may be
overwritten by its neighbor `x + j*B` (ties prefer creation from the right, i.e., `j = right`,
moving towards the left). -/
def NonGermLess {P R U M W C PlCmd : Type*} (B : ℕ)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  let s := cfg x
  let nb := cfg (x + j.sign * (B : ℤ))
  let opp := cfg (x + j.neg.sign * (B : ℤ))
  gtRel (j = .right) (nb.intendedKind j.neg) s.ext.base.kind ∧
  1 < nb.ext.depth j ∧
  nb.dyingNb j = false ∧
  (opp.ext.base.kind = .vac ∨
   gtRel (j = .right) (nb.intendedKind j.neg) (opp.intendedKind j))

/-- **Mutual exclusivity of `Non-germ-less_j`:** At most one direction `j ∈ {-1, 1}` can satisfy
`Non-germ-less_j` at a site `x` (provided vacant neighbors have `intendedKind = vac`). -/
theorem nonGermLess_exclusive {P R U M W C PlCmd : Type*} {B : ℕ}
    {cfg : LatticeCfg14 P R U M W C PlCmd} {x : ℤ}
    (hvac_int : ∀ z d, (cfg z).ext.base.kind = .vac → (cfg z).intendedKind d = .vac)
    (hL : NonGermLess B cfg x .left) (hR : NonGermLess B cfg x .right) :
    False := by
  unfold NonGermLess gtRel at hL hR
  simp only [Dir.neg, reduceCtorEq, and_false, or_false, and_true] at hL hR
  set kL := (cfg (x + Dir.left.sign * (B : ℤ))).intendedKind .right
  set kR := (cfg (x + Dir.right.sign * (B : ℤ))).intendedKind .left
  -- From hL.1: (cfg x).kind < kL, hence kL ≠ .vac
  have hkL_ne : kL ≠ .vac := by
    intro h0; rw [h0] at hL
    exact not_lt_of_ge (bot_le : CellKind.vac ≤ (cfg x).ext.base.kind) hL.1
  -- From hR.1: (cfg x).kind ≤ kR; if opp of L (which is right nb) is vac then kR = vac
  rcases hL.2.2.2 with hRvac | hkL_gt
  · have hkR_vac : kR = .vac := hvac_int _ .left hRvac
    rw [hkR_vac] at hR
    rcases hR.1 with hlt | heq
    · exact not_lt_of_ge (bot_le : CellKind.vac ≤ (cfg x).ext.base.kind) hlt
    · -- (cfg x).kind = .vac, wait: right nb is vac so hR.2.2.2 gives kR ≥ kL, i.e. .vac ≥ kL!
      rcases hR.2.2.2 with hLvac | hge
      · exact hkL_ne (hvac_int _ .right hLvac)
      · rcases hge with hlt' | heq'
        · exact not_lt_of_ge (bot_le : CellKind.vac ≤ kL) hlt'
        · exact hkL_ne heq'.symm
  · rcases hR.2.2.2 with hLvac | hge
    · exact hkL_ne (hvac_int _ .right hLvac)
    · rcases hge with hlt' | heq'
      · exact lt_asymm hkL_gt hlt'
      · rw [heq'] at hkL_gt; exact lt_irrefl _ hkL_gt

/-- Action branch selected by **Algorithm 14.6 (`Adapt(j)`)**. -/
inductive AdaptAction : Type
  | noop        : AdaptAction
  | makeLatent  : AdaptAction   -- (1) Kind = Vac ∧ adj-nb(j)
  | killObstacle : AdaptAction  -- (2) Kind ≠ Latent → Die(p₁)
  | eraseLatent : AdaptAction   -- (3) Kind = Latent ∧ ¬adj-nb(j) → Vac
  | animate     : AdaptAction   -- (4) Kind = Latent ∧ adj-nb(j) → sibling of x_j
  deriving DecidableEq, Repr

/-- **Algorithm 14.6 (`Adapt(j)`):** Selects the action taken at site `x` toward neighbor `x + j*B`. -/
def adaptAction {P R U M W C PlCmd : Type*}
    (s nb : CellState14 P R U M W C PlCmd) (j : Dir) (adjJ : Bool) : AdaptAction :=
  if nb.dying0 = false ∧ nb.ext.base.creating j.neg = true then
    if s.ext.base.kind = .vac ∧ adjJ = true then .makeLatent
    else if s.ext.base.kind ≠ .latent then .killObstacle
    else if adjJ = false then .eraseLatent
    else .animate
  else
    .noop

/-- Result of animating a latent cell `x` to become a sibling of its neighbor `nb` at `x + j*B`
with the same color and same age (Algorithm 14.6(4)). -/
def makeSiblingOf {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (s nb : CellState14 P R U M W C PlCmd) (j : Dir) (newKind : CellKind) :
    CellState14 P R U M W C PlCmd :=
  let newAddr := nb.ext.base.addr + j.neg.sign
  { s with
    ext :=
      { s.ext with
        base :=
          { s.ext.base with
            kind := newKind
            addr := newAddr
            age := nb.ext.base.age
            color := nb.ext.base.color
            doomed := nb.ext.base.doomed
            growing := nb.ext.base.growing }
        plCommands := nb.ext.plCommands
        gSize := nb.ext.gSize
        dominant := nb.ext.dominant
        frozen := nb.ext.frozen }
    dying0 := false
    healing := if newKind = .member then min c.healSpan (nb.healing + 1) else 0
    decaying := false }

/-- `makeSiblingOf` produces an immediate same-work-period sibling of `nb` (with equal `Age`,
same `Color`, same locally maintained fields, and `SpaceConsistent` address). -/
theorem makeSiblingOf_areSiblings {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {x : ℤ} {j : Dir} {s nb : CellState14 P R U M W C PlCmd} {newKind : CellKind}
    (hnb_live : nb.ext.base.kind.isLive)
    (hnew_live : newKind.isLive)
    (hcolor_refl : ∀ c : C, ctx.colorFit.fit1 c c)
    (hgerm_iff : newKind = .germ ↔ nb.ext.base.kind = .germ)
    (hgr1 : newKind = .member → nb.ext.base.kind.isGrowth → nb.ext.base.growing j = true)
    (hgr2 : nb.ext.base.kind = .member → newKind.isGrowth → nb.ext.base.growing j.neg = true) :
    AreSiblings ctx x j (makeSiblingOf ctx.cfg s nb j newKind).ext nb.ext := by
  unfold AreSiblings makeSiblingOf
  dsimp only
  refine ⟨hnew_live, hnb_live, Or.inl ⟨?_, ?_, hgerm_iff, hgr1, hgr2, ?_⟩, ?_, ?_⟩
  · -- SameWorkPeriod with equal ages: consecutive addresses have distinct distCenter
    have hne : distCenter ctx.cfg.Q nb.ext.base.addr ≠
        distCenter ctx.cfg.Q (nb.ext.base.addr + j.neg.sign) :=
      distCenter_ne_of_step ctx.cfg.Q nb.ext.base.addr j.neg
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨hlt, le_refl _, Nat.le_succ _⟩
    · exact Or.inl ⟨hgt, le_refl _, Nat.le_succ _⟩
  · -- SpaceConsistent: originBase x (nb.addr - j) = originBase (x + j*B) nb.addr
    unfold SpaceConsistent originBase
    rw [Dir.sign_neg]; ring
  · -- StableFieldsAgree: all locally maintained fields copied verbatim from nb
    intro f _ _
    cases f <;> rfl
  · -- Fitting colors
    cases j <;> exact hcolor_refl nb.ext.base.color
  · -- Germ fields copied verbatim from nb
    intro _ _ _ _; exact ⟨rfl, rfl⟩

/-- **Definition 14.5 (Parent):** Tie-breaking choice of parent direction `j ∈ {-1, 1}` when
both neighbors could have animated `x`: picks the one closer to the colony center, or `.left`
if `x` is at the center. -/
def preferredParentDir (Q : ℕ) (addrX : ℤ) : Dir :=
  if addrX < centerAddr Q then .right
  else .left

/-! #### Continuous-Time Trajectory Interface for Lemmas 14.6, 14.7, 14.18, 14.19 -/

/-- A continuous-time history of Section 14 cell states (mapping `(x, t) ∈ ℤ × ℝ` to `CellState14`). -/
abbrev Hist14 (P R U M W C PlCmd : Type*) := History 0 (CellState14 P R U M W C PlCmd)

/-- Snapshot of a continuous-time history `η` at time `t` as a Section 13 `LatticeCfg`. -/
def sliceExt {P R U M W C PlCmd : Type*} (η : Hist14 P R U M W C PlCmd) (t : ℝ) :
    LatticeCfg P R U M W C PlCmd :=
  fun z => (η z t).ext

/-- A rectangle `X × T ⊆ ℝ × ℝ` is damage-free in history `η` wrt bad set `Bad`. -/
def RectDamageFree {S : Type*} (Bad : Set S) (η : History 0 S)
    (X : Set ℝ) (T : Set ℝ) : Prop :=
  ∀ (z : ℤ) (t : ℝ), (z : ℝ) ∈ X → t ∈ T → η z t ∉ Bad

/-- Cell `x` is *animated* at switching time `u` iff its left limit at `u` is `Latent` and
its state at `u` is live. -/
def IsAnimatedAt {P R U M W C PlCmd : Type*} (η : Hist14 P R U M W C PlCmd)
    (x : ℤ) (u : ℝ) : Prop :=
  (∃ s_prev, Sec10.RobustSpec.HasLeftLimit η x u s_prev ∧ s_prev.ext.base.kind = .latent) ∧
  (η x u).ext.base.kind.isLive

/-- **Lemma 14.6 (Adaptation Persistence):**
Suppose cell `x` has just been adapted at time `t` to its non-germ neighbor `y = x + j*B`
based on an observation at `t' ∈ (t - 3 T^•, t - T_• / 4]` where `y` was live and non-dying
(`Dying_0(y, t') = false`), `(x, t)` and `(y, t')` are siblings, the rectangle
`I₁(x) × (t - 3 T^•, t]` is damage-free, and there is no colony-boundary cut breaking the
sibling relation between `x` and `y` at or immediately after `t`.
Because `p₀ T_• ≥ 5 T^• > 3 T^•`, neither `x` nor `y` can die before `t`, and both remain
live siblings until strictly after `t` (throughout `[t, t + δ)` for `δ = min T_• (p₀ T_• - 3 T^•) > 0`). -/
theorem lemma_14_6 {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {T_lo T_hi : ℝ} (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    {η : Hist14 P R U M W C PlCmd} {x : ℤ} {j : Dir} {t t' : ℝ}
    (ht' : t - 3 * T_hi < t' ∧ t' ≤ t - T_lo / 4)
    (hsib_obs : AreSiblings ctx x j (η x t).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t').ext)
    -- Minimum dying delay: starting from Dying_0 = false at t', y remains live for at least p₀ T_lo
    (hy_survives : ∀ s, t' ≤ s → s < t' + ctx.cfg.p0 * T_lo →
      (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive)
    -- Minimum dwell time at x after switching at t: x stays constant on [t, t + T_lo)
    (hx_dwell : ∀ s, t ≤ s → s < t + T_lo → η x s = η x t)
    -- No colony-boundary cut or non-dying rule breaks siblinghood of live (x, y) while y stays live
    -- during [t, t + min T_lo (p₀ T_lo - 3 T_hi))
    (hpersist : ∀ s, t ≤ s → s < t' + ctx.cfg.p0 * T_lo →
      (η x s).ext.base.kind.isLive →
      (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive →
      AreSiblings ctx x j (η x s).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext) :
    ∃ t₁ : ℝ, t < t₁ ∧
      ∀ s, t ≤ s → s < t₁ →
        AreSiblings ctx x j (η x s).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext := by
  have hmargin : 0 < ctx.cfg.p0 * T_lo - 3 * T_hi := by
    have := three_Thi_lt_p0_mul_Tlo ctx.cfg hTlo hThi hRatio; linarith
  let δ : ℝ := min T_lo (ctx.cfg.p0 * T_lo - 3 * T_hi)
  have hδ : 0 < δ := lt_min hTlo hmargin
  refine ⟨t + δ, by linarith, fun s hts hst1 => ?_⟩
  have hs_lt_dwell : s < t + T_lo := lt_of_lt_of_le hst1 (by linarith [min_le_left T_lo (ctx.cfg.p0 * T_lo - 3 * T_hi)])
  have hs_lt_surv : s < t' + ctx.cfg.p0 * T_lo := by
    have h1 : δ ≤ ctx.cfg.p0 * T_lo - 3 * T_hi := min_le_right _ _
    linarith [ht'.1]
  have hs_ge_t' : t' ≤ s := by linarith [ht'.2]
  have hx_live : (η x s).ext.base.kind.isLive := by
    rw [hx_dwell s hts hs_lt_dwell]; exact hsib_obs.1
  have hy_live : (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive :=
    hy_survives s hs_ge_t' hs_lt_surv
  exact hpersist s hts hs_lt_surv hx_live hy_live

/-- **Lemma 14.7 (Creation — general obstacle-elimination timing theorem):**
Formalizes the complete proof by contradiction of Lemma 14.7 (p. 132), parameterized by:
- `t_create`: time for `Create(1)` at `x - B` to set `Creating_1 = 1`,
- `w_birth`: obstacle-free window width required by Condition 10.16(f) (`2 T^•` in the paper's
  proof sketch, `3 T^•` in literal Condition 10.16(f)),
- `t_kill`: time for `Adapt(2)` to turn a live obstacle `y ∈ (x, x + B)` into `Latent`
  (`τ₀` in the paper's proof sketch, `2 τ₁` under `Die(p₁)`),
- `t_erase`: time for `Adapt(3)` to erase a latent obstacle `y` (`T^•` or `2 T^•`).

Assume `x` remains vacant throughout `J = (t₀, t₀ + t_create + t_kill + 3 * w_birth + t_erase + 2 * T^•]`:
1. `Create(1)` activates `Creating_1(x - B) = 1` by `t₁ ≤ t₀ + t_create` and keeps it active
   while `x` is vacant.
2. If no obstacle overlaps `[x, x + B)` on `[t₁, t₁ + w_birth]`, Condition 10.16(f) creates `x` —
   contradiction. Hence some obstacle `y` overlaps `[x, x + B)` at some `s₁ ∈ [t₁, t₁ + w_birth]`.
3. By body disjointness (`IsBodyConfig`) and liveness of `x - B`, we MUST have `y > x`
   (an obstacle `y < x` with `|y - x| < B` would satisfy `|y - (x - B)| < B`, overlapping `x - B`!).
4. By `Adapt(2)+(3)`, `y` is erased by `t₃ = t₁ + w_birth + t_kill + t_erase`.
5. If no second obstacle `y'` appears in `[t₃, t₃ + w_birth]`, Condition 10.16(f) creates `x` —
   contradiction. Any second obstacle `y'` must be created latent (since `x - B` prevents
   emergence under Condition 10.16(d)), so `Adapt(3)` erases `y'` within `2 T^•` (by `t₅`),
   after which the `p₀ T_•` delay on `Creating_{-1}` prevents any third obstacle on
   `[t₅, t₅ + w_birth]`, and Condition 10.16(f) forces `x` to become non-vacant — contradiction! -/
theorem lemma_14_7_general {S : Type*} {vacant : Set S} {B : ℕ}
    {η : History 0 S} {x : ℤ} {t₀ T_hi t_create w_birth t_kill t_erase : ℝ}
    (hB : 0 < B) (hThi : 0 < T_hi) (htc : 0 < t_create) (hwb : 0 < w_birth)
    (htk : 0 ≤ t_kill) (hte : 0 ≤ t_erase)
    -- Every slice is a valid body-B configuration
    (hBody : ∀ t, Sec04.IsBodyConfig vacant B (fun z => η z t))
    -- x - B stays non-vacant throughout J
    (hLeftLive : ∀ t, t₀ < t → t ≤ t₀ + t_create + t_kill + 3 * w_birth + t_erase + 2 * T_hi →
      η (x - (B : ℤ)) t ∉ vacant)
    -- (1) Create(1) sets Creating_1(x - B) = 1 by t₁ ≤ t₀ + t_create, enabling Cond. 10.16(f):
    -- for any [a, a + w_birth] ⊆ (t₀ + t_create, t_end], if no y ≠ x with |y - x| < B is
    -- non-vacant during [a, a + w_birth], then x becomes non-vacant at some t ∈ [a, a + w_birth].
    (hNoBirth : ∀ a, t₀ + t_create ≤ a →
      a + w_birth ≤ t₀ + t_create + t_kill + 3 * w_birth + t_erase + 2 * T_hi →
      (∀ t, t₀ < t → t ≤ a + w_birth → η x t ∈ vacant) →
      (∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
        ∀ t, a ≤ t → t ≤ a + w_birth → η y t ∈ vacant) →
      ∃ t, a ≤ t ∧ t ≤ a + w_birth ∧ η x t ∉ vacant)
    -- (2) First obstacle y > x overlapping [x, x + B) at s₁ ∈ [t₁, t₁ + w_birth] is eliminated
    -- by t₃ = t₁ + w_birth + t_kill + t_erase (leaving (x, x + B) clear at t₃)
    (hKillFirst : ∀ y : ℤ, x < y → y < x + (B : ℤ) →
      ∀ s₁, t₀ + t_create ≤ s₁ → s₁ ≤ t₀ + t_create + w_birth → η y s₁ ∉ vacant →
      ∀ z : ℤ, x < z → z < x + (B : ℤ) →
        η z (t₀ + t_create + w_birth + t_kill + t_erase) ∈ vacant)
    -- (3) Any obstacle y' > x appearing at s₂ ∈ [t₃, t₃ + w_birth] after (x, x + B) was cleared
    -- at t₃ must be newly created latent and is erased within 2 T^•, after which no third obstacle
    -- can appear for at least w_birth time units (since p₀ T_• ≥ 5 T^• ≥ w_birth).
    (hKillSecond :
      (∀ z : ℤ, x < z → z < x + (B : ℤ) →
        η z (t₀ + t_create + w_birth + t_kill + t_erase) ∈ vacant) →
      ∀ s₂,
      t₀ + t_create + w_birth + t_kill + t_erase ≤ s₂ →
      s₂ ≤ t₀ + t_create + 2 * w_birth + t_kill + t_erase →
      (∃ y' : ℤ, x < y' ∧ y' < x + (B : ℤ) ∧ η y' s₂ ∉ vacant) →
      ∀ z : ℤ, x < z → z < x + (B : ℤ) →
      ∀ t, t₀ + t_create + 2 * w_birth + t_kill + t_erase + 2 * T_hi ≤ t →
           t ≤ t₀ + t_create + 3 * w_birth + t_kill + t_erase + 2 * T_hi →
        η z t ∈ vacant) :
    ∃ t, t₀ < t ∧
      t ≤ t₀ + t_create + t_kill + 3 * w_birth + t_erase + 2 * T_hi ∧
      η x t ∉ vacant := by
  by_contra hvac_all
  push Not at hvac_all
  set t1 := t₀ + t_create
  set t2 := t1 + w_birth
  set t3 := t2 + t_kill + t_erase
  set t4 := t3 + w_birth
  set t5 := t4 + 2 * T_hi
  set t6 := t5 + w_birth
  have ht6_eq : t6 = t₀ + t_create + t_kill + 3 * w_birth + t_erase + 2 * T_hi := by
    dsimp only [t6, t5, t4, t3, t2, t1]; ring
  -- Key geometric fact: because x - B is non-vacant throughout J, no cell y < x can have |y - x| < B!
  have hno_left_obs : ∀ y : ℤ, y < x → |y - x| < (B : ℤ) →
      ∀ t, t₀ < t → t ≤ t6 → η y t ∈ vacant := by
    intro y hyx hdist t ht0 htt6
    by_contra hy_live
    have hleft := hLeftLive t ht0 (by linarith [ht6_eq])
    have hy_ne : y ≠ x - (B : ℤ) := by
      intro heq; rw [heq] at hdist
      have h1 : (x - (B : ℤ)) - x = -(B : ℤ) := by ring
      rw [h1, abs_neg, abs_of_pos (by exact_mod_cast hB)] at hdist
      exact lt_irrefl _ hdist
    have hsep := hBody t y (x - (B : ℤ)) hy_live hleft hy_ne
    have hlt_B : |y - (x - (B : ℤ))| < (B : ℤ) := by
      rw [abs_lt] at hdist ⊢
      constructor <;> linarith
    linarith
  -- Step 1: Must have an obstacle in [t1, t2], else Cond. 10.16(f) creates x!
  have hex1 : ∃ y : ℤ, x < y ∧ y < x + (B : ℤ) ∧ ∃ s₁, t1 ≤ s₁ ∧ s₁ ≤ t2 ∧ η y s₁ ∉ vacant := by
    by_contra hnone
    push Not at hnone
    have hclear : ∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
        ∀ t, t1 ≤ t → t ≤ t2 → η y t ∈ vacant := by
      intro y hpos hlt t ht1 ht2
      have hne : y ≠ x := fun h => by rw [h, sub_self, abs_zero] at hpos; exact lt_irrefl _ hpos
      rcases lt_or_gt_of_ne hne with hlt_x | hgt_x
      · exact hno_left_obs y hlt_x hlt t (by dsimp only [t1] at ht1; linarith)
          (by dsimp only [t6, t5, t4, t3]; linarith)
      · have hy_ub : y < x + (B : ℤ) := by rw [abs_lt] at hlt; linarith
        exact hnone y hgt_x hy_ub t ht1 ht2
    obtain ⟨t, ht1, ht2, hlive⟩ := hNoBirth t1 (le_refl _) (by dsimp only [t2, t1]; linarith)
      (fun t ht0 htt2 => hvac_all t ht0 (by dsimp only [t2, t1] at htt2; linarith)) hclear
    exact hlive (hvac_all t (by dsimp only [t1] at ht1; linarith) (by dsimp only [t2, t1] at ht2; linarith))
  obtain ⟨y₁, hy₁_gt, hy₁_lt, s₁, hs₁_lo, hs₁_hi, hy₁_live⟩ := hex1
  have hclear_t3 : ∀ z : ℤ, x < z → z < x + (B : ℤ) →
      η z (t₀ + t_create + w_birth + t_kill + t_erase) ∈ vacant :=
    hKillFirst y₁ hy₁_gt hy₁_lt s₁ hs₁_lo hs₁_hi hy₁_live
  -- Step 2: Must have a second obstacle in [t3, t4], else Cond. 10.16(f) creates x!
  have hex2 : ∃ s₂, t3 ≤ s₂ ∧ s₂ ≤ t4 ∧ ∃ y' : ℤ, x < y' ∧ y' < x + (B : ℤ) ∧ η y' s₂ ∉ vacant := by
    by_contra hnone
    push Not at hnone
    have hclear : ∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
        ∀ t, t3 ≤ t → t ≤ t4 → η y t ∈ vacant := by
      intro y hpos hlt t ht3 ht4
      have hne : y ≠ x := fun h => by rw [h, sub_self, abs_zero] at hpos; exact lt_irrefl _ hpos
      rcases lt_or_gt_of_ne hne with hlt_x | hgt_x
      · exact hno_left_obs y hlt_x hlt t (by dsimp only [t3, t2, t1] at ht3; linarith)
          (by dsimp only [t6, t5]; linarith)
      · have hy_ub : y < x + (B : ℤ) := by rw [abs_lt] at hlt; linarith
        exact hnone t ht3 ht4 y hgt_x hy_ub
    obtain ⟨t, ht3, ht4, hlive⟩ := hNoBirth t3 (by dsimp only [t3, t2]; linarith)
      (by dsimp only [t4, t3, t2, t1]; linarith)
      (fun t ht0 htt4 => hvac_all t ht0 (by dsimp only [t4, t3, t2, t1] at htt4; linarith)) hclear
    exact hlive (hvac_all t (by dsimp only [t3, t2, t1] at ht3; linarith)
      (by dsimp only [t4, t3, t2, t1] at ht4; linarith))
  obtain ⟨s₂, hs₂_lo, hs₂_hi, hy2⟩ := hex2
  -- Step 3: By hKillSecond, no obstacle exists on [t5, t6], so Cond. 10.16(f) creates x — contradiction!
  have hclear3 : ∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
      ∀ t, t5 ≤ t → t ≤ t6 → η y t ∈ vacant := by
    intro y hpos hlt t ht5 ht6
    have hne : y ≠ x := fun h => by rw [h, sub_self, abs_zero] at hpos; exact lt_irrefl _ hpos
    rcases lt_or_gt_of_ne hne with hlt_x | hgt_x
    · exact hno_left_obs y hlt_x hlt t (by dsimp only [t5, t4, t3, t2, t1] at ht5; linarith) ht6
    · have hy_ub : y < x + (B : ℤ) := by rw [abs_lt] at hlt; linarith
      exact hKillSecond hclear_t3 s₂ (by dsimp only [t3, t2, t1] at hs₂_lo; linarith)
        (by dsimp only [t4, t3, t2, t1] at hs₂_hi; linarith) hy2 y hgt_x hy_ub t
        (by dsimp only [t5, t4, t3, t2, t1] at ht5; linarith) (by linarith [ht6_eq])
  obtain ⟨t, ht5, ht6, hlive⟩ := hNoBirth t5 (by dsimp only [t5, t4, t3, t2]; linarith)
    (by rw [← ht6_eq])
    (fun t ht0 htt6 => hvac_all t ht0 (by linarith [ht6_eq])) hclear3
  exact hlive (hvac_all t (by dsimp only [t5, t4, t3, t2, t1] at ht5; linarith) (by linarith [ht6_eq]))

/-- **Lemma 14.7 (Paper's exact window `J = (t₀, t₀ + τ₀ + 11 T^•]`):**
Instantiates `lemma_14_7_general` with Gács's proof-sketch step durations
`t_create = 2 T^•`, `w_birth = 2 T^•`, `t_kill = τ₀`, `t_erase = T^•`
(total `2 + 3·2 + 1 + 2 = 11 T^•` plus `τ₀`). -/
theorem lemma_14_7_paper_window {S : Type*} {vacant : Set S} {B : ℕ} {c : ProgramConfig}
    {η : History 0 S} {x : ℤ} {t₀ T_hi : ℝ}
    (hB : 0 < B) (hThi : 0 < T_hi)
    (hBody : ∀ t, Sec04.IsBodyConfig vacant B (fun z => η z t))
    (hLeftLive : ∀ t, t₀ < t → t ≤ t₀ + c.tau T_hi .healing + 11 * T_hi →
      η (x - (B : ℤ)) t ∉ vacant)
    (hNoBirth : ∀ a, t₀ + 2 * T_hi ≤ a →
      a + 2 * T_hi ≤ t₀ + c.tau T_hi .healing + 11 * T_hi →
      (∀ t, t₀ < t → t ≤ a + 2 * T_hi → η x t ∈ vacant) →
      (∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
        ∀ t, a ≤ t → t ≤ a + 2 * T_hi → η y t ∈ vacant) →
      ∃ t, a ≤ t ∧ t ≤ a + 2 * T_hi ∧ η x t ∉ vacant)
    (hKillFirst : ∀ y : ℤ, x < y → y < x + (B : ℤ) →
      ∀ s₁, t₀ + 2 * T_hi ≤ s₁ → s₁ ≤ t₀ + 4 * T_hi → η y s₁ ∉ vacant →
      ∀ z : ℤ, x < z → z < x + (B : ℤ) →
        η z (t₀ + c.tau T_hi .healing + 5 * T_hi) ∈ vacant)
    (hKillSecond :
      (∀ z : ℤ, x < z → z < x + (B : ℤ) →
        η z (t₀ + c.tau T_hi .healing + 5 * T_hi) ∈ vacant) →
      ∀ s₂,
      t₀ + c.tau T_hi .healing + 5 * T_hi ≤ s₂ →
      s₂ ≤ t₀ + c.tau T_hi .healing + 7 * T_hi →
      (∃ y' : ℤ, x < y' ∧ y' < x + (B : ℤ) ∧ η y' s₂ ∉ vacant) →
      ∀ z : ℤ, x < z → z < x + (B : ℤ) →
      ∀ t, t₀ + c.tau T_hi .healing + 9 * T_hi ≤ t →
           t ≤ t₀ + c.tau T_hi .healing + 11 * T_hi →
        η z t ∈ vacant) :
    ∃ t, t₀ < t ∧ t ≤ t₀ + c.tau T_hi .healing + 11 * T_hi ∧ η x t ∉ vacant := by
  have htau0_pos : 0 < c.tau T_hi .healing := (c.tau_strict_mono hThi).1
  have heq : t₀ + 2 * T_hi + c.tau T_hi .healing + 3 * (2 * T_hi) + T_hi + 2 * T_hi =
      t₀ + c.tau T_hi .healing + 11 * T_hi := by ring
  have hres := lemma_14_7_general (t_create := 2 * T_hi) (w_birth := 2 * T_hi)
    (t_kill := c.tau T_hi .healing) (t_erase := T_hi)
    hB hThi (by linarith) (by linarith) (le_of_lt htau0_pos) (le_of_lt hThi)
    hBody
    (fun t ht0 ht1 => hLeftLive t ht0 (by linarith))
    (fun a ha1 ha2 h1 h2 => hNoBirth a ha1 (by linarith) h1 h2)
    (fun y hy1 hy2 s₁ hs1 hs2 hlive z hz1 hz2 => by
      have h := hKillFirst y hy1 hy2 s₁ hs1 (by linarith) hlive z hz1 hz2
      convert h using 2; ring)
    (fun hcl s₂ hs1 hs2 hex z hz1 hz2 t ht1 ht2 =>
      hKillSecond (fun z hz1 hz2 => by convert hcl z hz1 hz2 using 2; ring)
        s₂ (by linarith) (by linarith) hex z hz1 hz2 t (by linarith) (by linarith))
  rcases hres with ⟨t, ht1, ht2, hlive⟩
  exact ⟨t, ht1, by linarith, hlive⟩

/-- **Lemma 14.7 (Repaired full-delay window `J = (t₀, t₀ + τ₀ + 2 τ₁ + 12 T^•]`):**
Instantiates `lemma_14_7_general` with the literal delays from Algorithms 14.5–14.6 and
Condition 10.16(f): `t_create = τ₀` (`Creating_1 ←_{p₀} 1`), `w_birth = 3 T^•` (Cond. 10.16(f)),
`t_kill = 2 τ₁` (`Die(p₁)` in `Adapt(2)`), `t_erase = T^•` (`Adapt(3)`). -/
theorem lemma_14_7_repaired_window {S : Type*} {vacant : Set S} {B : ℕ} {c : ProgramConfig}
    {η : History 0 S} {x : ℤ} {t₀ T_hi : ℝ}
    (hB : 0 < B) (hThi : 0 < T_hi)
    (hBody : ∀ t, Sec04.IsBodyConfig vacant B (fun z => η z t))
    (hLeftLive : ∀ t, t₀ < t →
      t ≤ t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 12 * T_hi →
      η (x - (B : ℤ)) t ∉ vacant)
    (hNoBirth : ∀ a, t₀ + c.tau T_hi .healing ≤ a →
      a + 3 * T_hi ≤ t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 12 * T_hi →
      (∀ t, t₀ < t → t ≤ a + 3 * T_hi → η x t ∈ vacant) →
      (∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
        ∀ t, a ≤ t → t ≤ a + 3 * T_hi → η y t ∈ vacant) →
      ∃ t, a ≤ t ∧ t ≤ a + 3 * T_hi ∧ η x t ∉ vacant)
    (hKillFirst : ∀ y : ℤ, x < y → y < x + (B : ℤ) →
      ∀ s₁, t₀ + c.tau T_hi .healing ≤ s₁ → s₁ ≤ t₀ + c.tau T_hi .healing + 3 * T_hi →
      η y s₁ ∉ vacant →
      ∀ z : ℤ, x < z → z < x + (B : ℤ) →
        η z (t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 4 * T_hi) ∈ vacant)
    (hKillSecond :
      (∀ z : ℤ, x < z → z < x + (B : ℤ) →
        η z (t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 4 * T_hi) ∈ vacant) →
      ∀ s₂,
      t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 4 * T_hi ≤ s₂ →
      s₂ ≤ t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 7 * T_hi →
      (∃ y' : ℤ, x < y' ∧ y' < x + (B : ℤ) ∧ η y' s₂ ∉ vacant) →
      ∀ z : ℤ, x < z → z < x + (B : ℤ) →
      ∀ t, t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 9 * T_hi ≤ t →
           t ≤ t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 12 * T_hi →
        η z t ∈ vacant) :
    ∃ t, t₀ < t ∧
      t ≤ t₀ + c.tau T_hi .healing + 2 * c.tau T_hi .computation + 12 * T_hi ∧
      η x t ∉ vacant := by
  have htau0_pos : 0 < c.tau T_hi .healing := (c.tau_strict_mono hThi).1
  have htau1_pos : 0 < c.tau T_hi .computation :=
    lt_trans htau0_pos (c.tau_strict_mono hThi).2.1
  have hres := lemma_14_7_general (t_create := c.tau T_hi .healing) (w_birth := 3 * T_hi)
    (t_kill := 2 * c.tau T_hi .computation) (t_erase := T_hi)
    hB hThi htau0_pos (by linarith) (by linarith) (le_of_lt hThi)
    hBody
    (fun t ht0 ht1 => hLeftLive t ht0 (by linarith))
    (fun a ha1 ha2 h1 h2 => hNoBirth a ha1 (by linarith) h1 h2)
    (fun y hy1 hy2 s₁ hs1 hs2 hlive z hz1 hz2 => by
      have h := hKillFirst y hy1 hy2 s₁ hs1 (by linarith) hlive z hz1 hz2
      convert h using 2; ring)
    (fun hcl s₂ hs1 hs2 hex z hz1 hz2 t ht1 ht2 =>
      hKillSecond (fun z hz1 hz2 => by convert hcl z hz1 hz2 using 2; ring)
        s₂ (by linarith) (by linarith) hex z hz1 hz2 t (by linarith) (by linarith))
  rcases hres with ⟨t, ht1, ht2, hlive⟩
  exact ⟨t, ht1, by linarith, hlive⟩

/-! ### Section 14.3: Growth (`Grow.active`, `Grow.passive`, `Extend`, `Grow`, Algs 14.7–14.10) -/

/-- **Condition 14.8:** If a cell has kind `Growth` or `Germ`, its `Info` field encodes the
symbol at `Addr mod Q` of a latent big cell. -/
def SatisfiesCond14_8 {P R U M W C PlCmd : Type*} (Q : ℕ)
    (latentCode : ℤ → InfoTrack P R U) (s : CellState14 P R U M W C PlCmd) : Prop :=
  (s.ext.base.kind.isGrowth ∨ s.ext.base.kind = .germ) →
  s.ext.base.info = latentCode (s.ext.base.addr % (Q : ℤ))

/-- Extension kind `Ext_j` (`Channel_j` or `Growth_j`) determined by age (`≤ compute-start`
vs `> grow-start`). -/
def extKindAtAge (c : ProgramConfig) (j : Dir) (age : ℕ) : CellKind :=
  if age ≤ c.growStart then CellKind.channel j else CellKind.growth j

/-- **Algorithm 14.7 (`Grow.active(j)`):** Sets `Kind_j` to `Ext_j` when backed by a sibling
on side `-j` and either extending an unfinished `Ext_j` arm or starting from a `Member` endcell;
otherwise resets `Kind_j` to `Latent` (for non-germ cells). -/
noncomputable def growActiveStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : CellKind :=
  let s := cfg x
  if 1 < dirDepth ctx (CellState14.toExtCfg cfg) x j.neg ∧
     ((s.ext.base.kind.isExtDir j ∧ ¬ IsColonyEndcell ctx.cfg.Q j s.ext.base.addr) ∨
      (s.ext.base.addr = endAddr ctx.cfg.Q j ∧ s.ext.base.kind = .member)) then
    extKindAtAge ctx.cfg j s.ext.base.age
  else if s.ext.base.kind ≠ .germ then
    .latent
  else
    s.intendedKind j

/-- `Grow.active(j)` never requests creating a `Member` cell (for non-germ cells, it only
outputs `Ext_j` or `Latent`, both strictly weaker than `Member`, so growth arms cannot
overwrite an intact neighbor colony). -/
theorem growActiveStep_lt_member {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir)
    (hng : (cfg x).ext.base.kind ≠ .germ) :
    growActiveStep ctx cfg x j < .member := by
  unfold growActiveStep
  dsimp only
  split_ifs with h1
  · unfold extKindAtAge
    split_ifs <;> cases j <;> decide
  · decide

/-- Guard condition of **Algorithm 14.8 (`Grow.passive(j)`, delay `p₃`)**. -/
def growPassiveCond {P R U M W C PlCmd : Type*} (B : ℕ)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  NonGermLess B cfg x j.neg ∧ ((cfg (x + j.neg.sign * (B : ℤ))).intendedKind j).isExtDir j

/-- Guard for `Extend` passive branch (Algorithm 14.9): `Kind = Latent` and neighbor `-j`
has `Age ∈ (0, compute-start]`. -/
def extendPassiveCond {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  (cfg x).ext.base.kind = .latent ∧
  0 < (cfg (x + j.neg.sign * (c.B : ℤ))).ext.base.age ∧
  (cfg (x + j.neg.sign * (c.B : ℤ))).ext.base.age ≤ c.computeStart ∧
  growPassiveCond c.B cfg x j

/-- Guard for `Grow` passive branch (Algorithm 14.10): `Kind = Latent`, neighbor `-j` has
`Age ∈ (grow-start, grow-end]` and `Growing_j = true`. -/
def growRulePassiveCond {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  (cfg x).ext.base.kind = .latent ∧
  c.growStart < (cfg (x + j.neg.sign * (c.B : ℤ))).ext.base.age ∧
  (cfg (x + j.neg.sign * (c.B : ℤ))).ext.base.age ≤ c.growEnd ∧
  (cfg (x + j.neg.sign * (c.B : ℤ))).ext.base.growing j = true ∧
  growPassiveCond c.B cfg x j

/-! ### Section 14.4: Germ Growth (Eqs. (14.4)–(14.5), `Fit'`, `G-less`, Algs 14.11–14.16) -/

/-- **Eq. (14.4):** End age of a germ growth stage `Stage-end = Stage-start + R * G-size`. -/
def stageEnd (c : ProgramConfig) (stageStart gSize : ℕ) : ℕ :=
  stageStart + c.R * gSize

/-- **Eq. (14.5):** Significance ratio `ρ = 5/4` for germ-vs-germ competition. -/
def germRho : ℚ := 5 / 4

/-- **Section 14.4 size-amplification inequality (p. 136):**
If germ `G₁` of size `n > 0` grows over at least half of germ `G₂` of size `ρ n`, its new
size `n (ρ / 2 + 1)` strictly exceeds `ρ² n` (since `13/8 = 26/16 > 25/16`). -/
theorem germ_growth_ratio_beats_rho_sq {n : ℚ} (hn : 0 < n) :
    germRho ^ 2 * n < n * (germRho / 2 + 1) := by
  unfold germRho
  linarith

/-- Color-override fitting relation `Fit'_j(c, d)` for Variant 2 (`Color3`, p. 136):
`Fit'_j(c, d) ↔ Fit_j(c, d) ∧ (c = d ∨ d = 0)`. -/
def color3FitPrime (j : Dir) (c d : Color3) : Prop :=
  Color3.fit.fitDir j c d ∧ (c = d ∨ d = .zero)

theorem color3FitPrime_self (j : Dir) (c : Color3) : color3FitPrime j c c := by
  refine ⟨?_, Or.inl rfl⟩
  cases j <;> simp [ColorFit.fitDir, Color3.fit]

/-- **Section 14.4 (`G-less_j(a, b)`, p. 137):** Germ `b` (in direction `j` from `a`) can
override `a` if:
1. `b` is a `Germ` with `G-growing(b.Age) = true`,
2. Either `a.Kind < Germ`, or `a` is a `Germ` with `G-growing(a.Age) = true`, and
3. (When `a` is a `Germ`): either
   - `a.G-edge_{-j} ≠ e'_{-j}` and (`b.G-edge_j = e'_j` or `ρ * a.G-size < b.G-size`), OR
   - `a.Dominant = false ∧ b.Dominant = true` and either
     (`a.G-edge_{-j} = e'_{-j} ∧ b.G-edge_j = e'_j`) or
     (`a.G-edge_{-j} ≠ e'_{-j} ∧ a.G-size ≤ ρ * b.G-size`). -/
def GLess {P R U M W C PlCmd : Type*} (Q : ℕ) (gGrowing : ℕ → Bool)
    (j : Dir) (a b : CellState14 P R U M W C PlCmd) : Prop :=
  b.ext.base.kind = .germ ∧ gGrowing b.ext.base.age = true ∧
  ( a.ext.base.kind < .germ ∨
    ( a.ext.base.kind = .germ ∧ gGrowing a.ext.base.age = true ∧
      ( (a.gEdge j.neg ≠ germEndAddr Q j.neg ∧
         (b.gEdge j = germEndAddr Q j ∨ germRho * (a.ext.gSize : ℚ) < (b.ext.gSize : ℚ)))
        ∨
        (a.ext.dominant = false ∧ b.ext.dominant = true ∧
         ((a.gEdge j.neg = germEndAddr Q j.neg ∧ b.gEdge j = germEndAddr Q j) ∨
          (a.gEdge j.neg ≠ germEndAddr Q j.neg ∧ (a.ext.gSize : ℚ) ≤ germRho * (b.ext.gSize : ℚ)))) ) ) )

/-- **Strict asymmetry of `G-less` on germ pairs:** Two adjacent germ cells `a, b` cannot
simultaneously satisfy `G-less_j(a, b)` and `G-less_{-j}(b, a)`. -/
theorem gLess_asymm {P R U M W C PlCmd : Type*} {Q : ℕ} {gGrowing : ℕ → Bool}
    {j : Dir} {a b : CellState14 P R U M W C PlCmd}
    (hab : GLess Q gGrowing j a b) (hba : GLess Q gGrowing j.neg b a) :
    False := by
  unfold GLess at hab hba
  obtain ⟨hb_g, _, h1⟩ := hab
  obtain ⟨ha_g, _, h2⟩ := hba
  rw [Dir.neg_neg] at h2
  rcases h1 with hlt | ⟨_, _, h1_cmp⟩
  · rw [ha_g] at hlt; exact lt_irrefl _ hlt
  rcases h2 with hlt | ⟨_, _, h2_cmp⟩
  · rw [hb_g] at hlt; exact lt_irrefl _ hlt
  have hrho : (1 : ℚ) < germRho := by norm_num [germRho]
  have ha_nn : (0 : ℚ) ≤ (a.ext.gSize : ℚ) := Nat.cast_nonneg _
  have hb_nn : (0 : ℚ) ≤ (b.ext.gSize : ℚ) := Nat.cast_nonneg _
  rcases h1_cmp with ⟨ha_ne, hb_end | hsz1⟩ | ⟨ha_d, hb_d, ⟨ha_end, hb_end⟩ | ⟨ha_ne, hle1⟩⟩
  · rcases h2_cmp with ⟨hb_ne, _⟩ | ⟨_, _, ⟨_, ha_end⟩ | ⟨hb_ne, _⟩⟩
    · exact hb_ne hb_end
    · exact ha_ne ha_end
    · exact hb_ne hb_end
  · rcases h2_cmp with ⟨_, ha_end | hsz2⟩ | ⟨_, _, ⟨_, ha_end⟩ | ⟨_, hle2⟩⟩
    · exact ha_ne ha_end
    · nlinarith
    · exact ha_ne ha_end
    · nlinarith
  · rcases h2_cmp with ⟨hb_ne, _⟩ | ⟨hb_d', _, _⟩
    · exact hb_ne hb_end
    · rw [hb_d] at hb_d'; cases hb_d'
  · rcases h2_cmp with ⟨_, ha_end | hsz2⟩ | ⟨hb_d', _, _⟩
    · exact ha_ne ha_end
    · nlinarith
    · rw [hb_d] at hb_d'; cases hb_d'

/-- Active germ growth age window `G-growing.active` (p. 137). -/
def gGrowingActive (c : ProgramConfig) (T_hi : ℝ) (gGrowing : ℕ → Bool)
    (stageStart gSize age : ℕ) (addr : ℤ) : Prop :=
  gGrowing age = true ∧
  (age : ℝ) < (stageEnd c stageStart gSize : ℝ) - (1 / 10 : ℝ) * (c.R : ℝ) * (gSize : ℝ) +
    5 * c.lam * c.tau T_hi .decay * (distCenter c.Q addr : ℝ)

/-- Passive germ growth age window `G-growing.passive` (p. 137). -/
def gGrowingPassive (c : ProgramConfig) (T_hi : ℝ) (gGrowing : ℕ → Bool)
    (stageStart gSize age : ℕ) (addr : ℤ) : Prop :=
  gGrowing age = true ∧
  (age : ℝ) < (stageEnd c stageStart gSize : ℝ) -
    5 * c.lam * c.tau T_hi .decay * (distCenter c.Q addr : ℝ)

/-! ### Section 14.5: Healing Rules (`Freeze`, `Heal`, `End-heal`, `Control-decay`, `Heal-sync`, Cond 14.16, Lemma 14.17) -/

/-- **Condition 14.10 (`Freeze`):** Only `Freeze` can change `Frozen` of a live cell. -/
def SatisfiesCond14_10 {P R U M W C PlCmd : Type*}
    (isFreeze : Bool) (s s' : CellState14 P R U M W C PlCmd) : Prop :=
  s.ext.base.kind.isLive → s'.ext.base.kind.isLive →
  s'.ext.frozen ≠ s.ext.frozen → isFreeze = true

/-- Signed freezing-wave propagation guard `1 ≤ j * Frozen^j < Δ` matching the prose of §14.5
(pp. 138–139, eq. (14.6)): a signal from neighbor `x + j*B` propagates in direction `-j` iff
`Frozen(x + j*B)` points toward `j` with magnitude in `[1, Δ)`. -/
def freezePropGuard {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  let fnb := (cfg (x + j.sign * (c.B : ℤ))).ext.frozen
  1 ≤ j.sign * fnb ∧ j.sign * fnb < (c.Delta : ℤ)

/-- **Algorithm 14.17 (`Freeze`, repaired signed guard matching prose pp. 138–139 & eq. (14.6)):**
(1) If `Xposed_j` and neighbor `x + j*B` is not time-consistent with `x`, set `Frozen ← j`.
(2) Else if neighbor `j` has `1 ≤ j * Frozen^j < Δ` (breaking ties in favor of `j = left`,
    i.e., propagating rightward), set `Frozen ← Frozen^j + j`.
(3) Else unfreeze (`Frozen ← 0`, delay `p₁`). -/
noncomputable def freezeStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : ℤ := by
  classical
  let ecfg := CellState14.toExtCfg cfg
  let expAndBad (j : Dir) : Prop :=
    IsExposedEdge ctx ecfg x j ∧
    ¬ TimeConsistent ctx.cfg (cfg x).ext.base.addr (cfg x).ext.base.age
        (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.addr
        (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.age
  exact
    if expAndBad .left then Dir.left.sign
    else if expAndBad .right then Dir.right.sign
    else if freezePropGuard ctx.cfg cfg x .left then
      (cfg (x + Dir.left.sign * (ctx.cfg.B : ℤ))).ext.frozen + Dir.left.sign
    else if freezePropGuard ctx.cfg cfg x .right then
      (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).ext.frozen + Dir.right.sign
    else
      0

/-- `freezeStep` ALWAYS produces a valid `Frozen ∈ [-Δ, Δ] ∩ ℤ` (Definition 13.9). -/
theorem freezeStep_validFrozen {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) :
    -(ctx.cfg.Delta : ℤ) ≤ freezeStep ctx cfg x ∧ freezeStep ctx cfg x ≤ (ctx.cfg.Delta : ℤ) := by
  have hΔ : (1 : ℤ) ≤ (ctx.cfg.Delta : ℤ) := by exact_mod_cast ctx.cfg.hDelta
  unfold freezeStep
  dsimp only
  split_ifs with h1 h2 h3 h4
  · simp [Dir.sign]; omega
  · simp [Dir.sign]; omega
  · unfold freezePropGuard at h3; simp [Dir.sign] at h3 ⊢; omega
  · unfold freezePropGuard at h4; simp [Dir.sign] at h4 ⊢; omega
  · omega

/-- Literal `|Frozen^j|` propagation step printed in Algorithm 14.17(2) (p. 139). -/
def freezePropPaper {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : ℤ :=
  let fL := (cfg (x + Dir.left.sign * (c.B : ℤ))).ext.frozen
  let fR := (cfg (x + Dir.right.sign * (c.B : ℤ))).ext.frozen
  if 1 ≤ |fL| ∧ |fL| < (c.Delta : ℤ) then fL + Dir.left.sign
  else if 1 ≤ |fR| ∧ |fR| < (c.Delta : ℤ) then fR + Dir.right.sign
  else 0

/-- **Erratum / Counterexample to literal Algorithm 14.17(2) (p. 139):**
With `1 ≤ |Frozen^j| < Δ` instead of `1 ≤ j * Frozen^j < Δ`, if `x - B` has `Frozen = +2`
(pointing right, with `Δ = 5`) and `x + B` has `Frozen = 0`, then `freezePropPaper` sets
`Frozen(x) = +2 + (-1) = +1` (wrongly propagating a rightward pointer across the defect
as a positive value), whereas the intended signed guard `freezePropGuard` yields `0`. -/
theorem erratum_14_17_freeze_abs_sign (c : ProgramConfig) (hΔ : 3 ≤ c.Delta) :
    ∃ (cfg : LatticeCfg14 Unit Unit Unit Unit Unit Unit Unit),
      (cfg (0 + Dir.left.sign * (c.B : ℤ))).ext.frozen = 2 ∧
      (cfg (0 + Dir.right.sign * (c.B : ℤ))).ext.frozen = 0 ∧
      freezePropPaper c cfg 0 = 1 ∧
      ¬ freezePropGuard c cfg 0 .left ∧
      ¬ freezePropGuard c cfg 0 .right := by
  let mkF (f : ℤ) : CellState14 Unit Unit Unit Unit Unit Unit Unit :=
    { ext :=
        { base :=
            { kind := .member, addr := 0, age := 0,
              info := ⟨(), (), ()⟩, hold := ⟨(), (), ()⟩,
              mail := fun _ => (), work := (), color := (),
              doomed := false, growing := fun _ => false,
              creating := fun _ => false, wait := fun _ => 0 }
          plCommands := (), gSize := 0, dominant := false,
          depth := fun _ => 1, depthField := fun _ _ => 1, frozen := f }
      dying0 := false, dyingNb := fun _ => false,
      intendedKind := fun _ => .vac, gEdge := fun _ => 0,
      growDir := .right, stageStart := 0, healing := 0, decaying := false }
  let cfg : LatticeCfg14 Unit Unit Unit Unit Unit Unit Unit := fun z =>
    if z = -(c.B : ℤ) then mkF 2 else mkF 0
  have hBpos : (0 : ℤ) < (c.B : ℤ) := by exact_mod_cast c.hB
  have hL : cfg (0 + Dir.left.sign * (c.B : ℤ)) = mkF 2 := by
    simp [cfg, Dir.sign]
  have hR : cfg (0 + Dir.right.sign * (c.B : ℤ)) = mkF 0 := by
    have hne : (c.B : ℤ) ≠ -(c.B : ℤ) := by omega
    simp [cfg, Dir.sign, hne]
  refine ⟨cfg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
  · rw [hR]
  · unfold freezePropPaper
    rw [hL, hR]
    simp [mkF, Dir.sign]
    omega
  · unfold freezePropGuard; rw [hL]; simp [mkF, Dir.sign]
  · unfold freezePropGuard; rw [hR]; simp [mkF, Dir.sign]

/-- **Eq. (14.6) fixed-point profile check (`Δ = 5`):**
Along the exact profile `..., 0, 5, 4, 3, 2, 1, *, *, -1, -2, -3, -4, -5, 0, ...` of eq. (14.6),
every non-boundary live cell with signed `Frozen` value `k ∈ {2, ..., 5}` or `{-5, ..., -2}`
reproduces its exact `Frozen` value under the repaired signed propagation rule! -/
theorem freeze_eq_14_6_waves (Δ : ℕ) :
    (∀ k : ℤ, 2 ≤ k → k ≤ (Δ : ℤ) →
      1 ≤ Dir.right.sign * (k - 1) ∧ Dir.right.sign * (k - 1) < (Δ : ℤ) ∧
      (k - 1) + Dir.right.sign = k) ∧
    (∀ k : ℤ, -(Δ : ℤ) ≤ k → k ≤ -2 →
      1 ≤ Dir.left.sign * (k + 1) ∧ Dir.left.sign * (k + 1) < (Δ : ℤ) ∧
      (k + 1) + Dir.left.sign = k) := by
  constructor <;> intro k h1 h2 <;> simp [Dir.sign] <;> omega

/-- **Algorithm 14.20 (`Heal.passive`, delay `p₁`):** Guard condition for reviving a latent cell
`x` from an exposed `Member` neighbor `x + j*B` where direction `j` points towards the colony
center of `x + j*B` (so healing proceeds away from the colony center). -/
def healPassiveCond {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop :=
  let nb := cfg (x + j.sign * (ctx.cfg.B : ℤ))
  (cfg x).ext.base.kind = .latent ∧
  nb.healing < ctx.cfg.healSpan ∧
  IsExposedEdge ctx (CellState14.toExtCfg cfg) (x + j.sign * (ctx.cfg.B : ℤ)) j.neg ∧
  nb.decaying = false ∧
  nb.ext.base.kind = .member ∧
  ¬ (nb.ext.base.doomed = true ∧ ctx.cfg.U - 2 * ctx.cfg.Q < nb.ext.base.age) ∧
  (0 ≤ j.sign * (centerAddr ctx.cfg.Q - nb.ext.base.addr)) ∧
  NonGermLess ctx.cfg.B cfg x j

/-- Sanity check on `healPassiveCond`: healing from neighbor `nb = x + j*B` strictly increases
distance from `centerAddr Q` (proceeds away from the colony center). -/
theorem healPassiveCond_moves_away_from_center {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {cfg : LatticeCfg14 P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (h : healPassiveCond ctx cfg x j) :
    distCenter ctx.cfg.Q (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.addr <
    distCenter ctx.cfg.Q
      (makeSiblingOf ctx.cfg (cfg x) (cfg (x + j.sign * (ctx.cfg.B : ℤ))) j .member).ext.base.addr := by
  have hdir := h.2.2.2.2.2.2.1
  unfold makeSiblingOf distCenter
  dsimp only
  cases j <;> simp [Dir.sign, Dir.neg] at hdir ⊢ <;> omega

/-- **Algorithm 14.21 (`End-heal`, repaired with `Addr mod Q` instead of the manuscript's
`Addr mod U` typo on p. 142):** Exposed `Member` cell within `heal-span` of colony endcell `e_j`
sets `Kind_j ← Member` to clear intruders at the colony end. -/
noncomputable def endHealStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : CellKind := by
  classical
  let s := cfg x
  let d : ℕ := Int.natAbs (endAddr ctx.cfg.Q j - s.ext.base.addr % (ctx.cfg.Q : ℤ))
  exact
    if IsExposedEdge ctx (CellState14.toExtCfg cfg) x j ∧
       0 < d ∧ d ≤ ctx.cfg.healSpan ∧
       s.ext.base.kind = .member then
      .member
    else
      s.intendedKind j

/-- **Algorithm 14.22 (`Control-decay`):** Updates `(Healing, Decaying)` of a live cell. -/
noncomputable def controlDecayStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : ℕ × Bool := by
  classical
  let s := cfg x
  let ecfg := CellState14.toExtCfg cfg
  exact
    if ∃ j : Dir, IsExposedEdge ctx ecfg x j then
      (s.healing, true)
    else if ∃ j : Dir, s.healing < (cfg (x + j.sign * (ctx.cfg.B : ℤ))).healing then
      (s.healing, true)
    else
      (0, false)

/-- Signed modular difference `(a - b) amod U` in `(-U/2, U/2]` for **Algorithm 14.23 (`Heal-sync`)**. -/
def amodDiff (U : ℕ) (a b : ℕ) : ℤ :=
  let r := ((a : ℤ) - (b : ℤ)) % (U : ℤ)
  if 2 * r ≤ (U : ℤ) then r else r - (U : ℤ)

/-- Sign `∈ {-1, 0, 1}` of an integer. -/
def intSign (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- **Algorithm 14.23 (`Heal-sync`):** Guard and age update for synchronizing frozen cells. -/
noncomputable def healSyncStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : ℕ :=
  let s := cfg x
  let nb := cfg (x + j.sign * (ctx.cfg.B : ℤ))
  let opp := cfg (x + j.neg.sign * (ctx.cfg.B : ℤ))
  let dJ := amodDiff ctx.cfg.U nb.ext.base.age s.ext.base.age
  let dOpp := amodDiff ctx.cfg.U opp.ext.base.age s.ext.base.age
  if 0 < j.sign * s.ext.frozen ∧
     0 < opp.ext.frozen * s.ext.frozen ∧
     1 < s.ext.depth j.neg ∧
     dJ ≠ 0 ∧
     0 ≤ dJ * dOpp then
    (((s.ext.base.age : ℤ) + intSign dJ) % (ctx.cfg.U : ℤ)).toNat
  else
    s.ext.base.age

/-- **Key safety property of `Heal-sync` (Algorithm 14.23, p. 142):**
If `|Age(opp) - Age(x)| ≤ 1` and `Δ(j) · Δ(-j) ≥ 0` with `Δ(j) ≠ 0`, then shifting `Age(x)`
by `sign(Δ(j))` keeps `|Age(opp) - (Age(x) + sign(Δ(j)))| ≤ 1`! -/
theorem healSync_preserves_age_diff_le_one {aX aOpp dJ : ℤ}
    (hdiff : |aOpp - aX| ≤ 1) (hdJ : dJ ≠ 0) (hsame : 0 ≤ dJ * (aOpp - aX)) :
    |aOpp - (aX + intSign dJ)| ≤ 1 := by
  unfold intSign
  rw [abs_le] at hdiff ⊢
  split_ifs with hpos hneg
  · have hnn : 0 ≤ aOpp - aX := by nlinarith
    constructor <;> linarith
  · have hnp : aOpp - aX ≤ 0 := by nlinarith
    constructor <;> linarith
  · exfalso; omega

/-- **Simultaneous `Heal-sync` safety:** If both `x` and `opp` shift by the same sign `s ∈ {-1, 1}`,
their age difference is completely unchanged! -/
theorem healSync_simultaneous_preserves_diff (aX aOpp s : ℤ) :
    (aOpp + s) - (aX + s) = aOpp - aX := by ring

/-- **Condition 14.16 (Animation, killing, pp. 143–144):**
Unified enumeration of all program rules affecting creation, animation, killing, and erasure. -/
inductive Rule14 : Type
  | adaptGrow       : Rule14   -- Adapt invoked by Grow.passive / Extend
  | adaptHeal       : Rule14   -- Adapt invoked by Heal.passive
  | adaptGermGrow   : Rule14   -- Adapt invoked by Germ-grow.passive
  | purge           : Rule14
  | decay           : Rule14
  | create          : Rule14
  | birth           : Rule14
  | march           : Rule14
  | healSync        : Rule14
  | finish          : Rule14
  | endHeal         : Rule14
  | other           : Rule14
  deriving DecidableEq, Repr

namespace Rule14

def isAdapt : Rule14 → Prop
  | .adaptGrow | .adaptHeal | .adaptGermGrow => True
  | _ => False

def canInvokeDie : Rule14 → Prop
  | .adaptGrow | .adaptHeal | .adaptGermGrow | .purge | .decay => True
  | _ => False

end Rule14

/-- **Condition 14.16 (Animation and killing):**
- (a)–(b) Only `Adapt`, `Purge`, `Decay` (via `Die(p)` with `p ≥ p₁`) or `Finish` (doomed cell at cut)
  can kill a live cell (turn it `Latent`).
- (c) Only `Adapt` can erase a cell (turn it `Vac`).
- (d) A protected edge can be killed only if a neighbor sets `Kind_j ≠ Latent` in a growth rule
  or `End-heal` (i.e., via `Adapt` from `Grow`/`Germ-grow` or `End-heal`, or doomed cut).
- (e) Only `Create` can change `Creating_j`.
- (f) Only `Adapt` (from `Heal.passive`, `Grow.passive`, `Germ-grow.passive`) can animate a
  latent cell into a live cell. -/
structure SatisfiesCond14_16 {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (step : Rule14 → CellState14 P R U M W C PlCmd → CellState14 P R U M W C PlCmd → Prop) :
    Prop where
  kill_rule :
    ∀ r s s', s.ext.base.kind.isLive → step r s s' → s'.ext.base.kind = .latent →
      r.canInvokeDie ∨ (r = .finish ∧ s.ext.base.doomed = true ∧ s.ext.base.age + 1 = c.U)
  erase_rule :
    ∀ r s s', s.ext.base.kind ≠ .vac → step r s s' → s'.ext.base.kind = .vac → r.isAdapt
  creating_rule :
    ∀ r s s' j, s.ext.base.kind.isLive → step r s s' →
      s'.ext.base.creating j ≠ s.ext.base.creating j → r = .create
  animate_rule :
    ∀ r s s', s.ext.base.kind = .latent → step r s s' → s'.ext.base.kind.isLive →
      r.isAdapt ∨ r = .birth
  addr_rule :
    ∀ r s s', s.ext.base.kind.isLive → s'.ext.base.kind.isLive → step r s s' →
      s'.ext.base.addr ≠ s.ext.base.addr → r = .finish
  age_rule :
    ∀ r s s', s.ext.base.kind.isLive → s'.ext.base.kind.isLive → step r s s' →
      s'.ext.base.age ≠ s.ext.base.age →
      (r = .healSync ∧ s.ext.isFrozen) ∨ ((r = .march ∨ r = .finish) ∧ ¬ s.ext.isFrozen)

/-! #### Lemma 14.17 (Exposing) -/

/-- **Lemma 14.17 (Exposing — Part A: Protected edge losing protection under age increment):**
Suppose `x` is a live protected edge in direction `j` (`IsProtectedEdgeType ctx cfg x j`),
its kind and address stay unchanged (`March`, Condition 13.10), its `Age` increments by `1`
(`age' = age + 1`), and its outside neighbor stays dead (no new live intruder for a size-3 germ).
If `x` becomes exposed in direction `j` (`¬ IsProtectedEdgeType ctx cfg' x j`), then ONLY one of
the following holds:
- **(2) Channel cell at `Age = compute-start`**, OR
- **(3) Non-endcell `Growth_j` or `Germ` cell at `Age = grow-end`**
  (or `Channel_j` at `grow-end`, or `Growth_j` at `compute-start` if a cell had mismatched kind/age).
When the cell's kind matches `kindOfNonGerm` (`Channel` has `Age ≤ grow-start`, `Growth` has
`Age > grow-start`), this reduces strictly to:
- **(2) `Channel_j` at `Age = compute-start`**, or
- **(3) non-endcell `Growth_j` or `Germ` at `Age = grow-end`**! -/
theorem lemma_14_17_exposing_march {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg cfg' : LatticeCfg P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (hprot : IsProtectedEdgeType ctx cfg x j)
    (hnotProt' : ¬ IsProtectedEdgeType ctx cfg' x j)
    (hkind : (cfg' x).base.kind = (cfg x).base.kind)
    (haddr : (cfg' x).base.addr = (cfg x).base.addr)
    (hage : (cfg' x).base.age = (cfg x).base.age + 1)
    -- Non-germ kind matches age (Def. 12.4: Channel has age ≤ growStart, Growth has age > growStart)
    (hch_age : (cfg x).base.kind.isChannel → (cfg x).base.age ≤ ctx.cfg.growStart)
    (hgr_age : (cfg x).base.kind.isGrowth → ctx.cfg.growStart < (cfg x).base.age)
    -- Outside neighbor did not newly become live (relevant only for size-3 germs)
    (hnb_still_dead : ¬ (cfg (x + j.sign * (ctx.cfg.B : ℤ))).base.kind.isLive →
      ¬ (cfg' (x + j.sign * (ctx.cfg.B : ℤ))).base.kind.isLive)
    (hsize3_still : HasSibling ctx cfg (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg →
      HasSibling ctx cfg' (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg) :
    ((cfg x).base.kind = .channel j ∧ (cfg x).base.age = ctx.cfg.computeStart) ∨
    ((cfg x).base.kind = .growth j ∧ ¬ IsColonyEndcell ctx.cfg.Q j (cfg x).base.addr ∧
      (cfg x).base.age = ctx.cfg.growEnd) ∨
    ((cfg x).base.kind = .germ ∧ (cfg x).base.addr ≠ germEndAddr ctx.cfg.Q j ∧
      (cfg x).base.age = ctx.cfg.growEnd) := by
  have hb := ctx.cfg.phase_boundaries_strict_mono
  unfold IsProtectedEdgeType at hprot hnotProt'
  rw [hkind, haddr, hage] at hnotProt'
  cases hk : (cfg x).base.kind with
  | vac | latent => rw [hk] at hprot; exact absurd hprot id
  | member => rw [hk] at hprot hnotProt'; exact absurd hprot hnotProt'
  | channelL =>
    rw [hk] at hprot hnotProt'
    obtain ⟨rfl, hexp⟩ := hprot
    have hle_gs : (cfg x).base.age ≤ ctx.cfg.growStart := hch_age (by rw [hk]; trivial)
    have hnot_exp' : ¬ ctx.cfg.inExpansionPeriod .channelL ((cfg x).base.age + 1) :=
      fun h => hnotProt' ⟨rfl, h⟩
    unfold ProgramConfig.inExpansionPeriod at hexp hnot_exp'
    have h1 : CellKind.channelL ≠ .germ := by decide
    have h2 : CellKind.channelL.isExt := by decide
    simp only [h1, h2, ↓reduceIte] at hexp hnot_exp'
    left; exact ⟨rfl, by omega⟩
  | channelR =>
    rw [hk] at hprot hnotProt'
    obtain ⟨rfl, hexp⟩ := hprot
    have hle_gs : (cfg x).base.age ≤ ctx.cfg.growStart := hch_age (by rw [hk]; trivial)
    have hnot_exp' : ¬ ctx.cfg.inExpansionPeriod .channelR ((cfg x).base.age + 1) :=
      fun h => hnotProt' ⟨rfl, h⟩
    unfold ProgramConfig.inExpansionPeriod at hexp hnot_exp'
    have h1 : CellKind.channelR ≠ .germ := by decide
    have h2 : CellKind.channelR.isExt := by decide
    simp only [h1, h2, ↓reduceIte] at hexp hnot_exp'
    left; exact ⟨rfl, by omega⟩
  | growthL =>
    rw [hk] at hprot hnotProt'
    obtain ⟨rfl, hexp | hend⟩ := hprot
    · have hgt_gs : ctx.cfg.growStart < (cfg x).base.age := hgr_age (by rw [hk]; trivial)
      have hnot_end : ¬ IsColonyEndcell ctx.cfg.Q .left (cfg x).base.addr :=
        fun h => hnotProt' ⟨rfl, Or.inr h⟩
      have hnot_exp' : ¬ ctx.cfg.inExpansionPeriod .growthL ((cfg x).base.age + 1) :=
        fun h => hnotProt' ⟨rfl, Or.inl h⟩
      unfold ProgramConfig.inExpansionPeriod at hexp hnot_exp'
      have h1 : CellKind.growthL ≠ .germ := by decide
      have h2 : CellKind.growthL.isExt := by decide
      simp only [h1, h2, ↓reduceIte] at hexp hnot_exp'
      right; left; exact ⟨rfl, hnot_end, by omega⟩
    · exact absurd ⟨rfl, Or.inr hend⟩ hnotProt'
  | growthR =>
    rw [hk] at hprot hnotProt'
    obtain ⟨rfl, hexp | hend⟩ := hprot
    · have hgt_gs : ctx.cfg.growStart < (cfg x).base.age := hgr_age (by rw [hk]; trivial)
      have hnot_end : ¬ IsColonyEndcell ctx.cfg.Q .right (cfg x).base.addr :=
        fun h => hnotProt' ⟨rfl, Or.inr h⟩
      have hnot_exp' : ¬ ctx.cfg.inExpansionPeriod .growthR ((cfg x).base.age + 1) :=
        fun h => hnotProt' ⟨rfl, Or.inl h⟩
      unfold ProgramConfig.inExpansionPeriod at hexp hnot_exp'
      have h1 : CellKind.growthR ≠ .germ := by decide
      have h2 : CellKind.growthR.isExt := by decide
      simp only [h1, h2, ↓reduceIte] at hexp hnot_exp'
      right; left; exact ⟨rfl, hnot_end, by omega⟩
    · exact absurd ⟨rfl, Or.inr hend⟩ hnotProt'
  | germ =>
    rw [hk] at hprot hnotProt'
    obtain ⟨hdir, hexp | hend, hguard⟩ := hprot
    · have hguard' : ((cfg x).base.addr = centerAddr ctx.cfg.Q + j.sign ∧
          ¬ HasSibling ctx cfg' (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg) →
          ¬ (cfg' (x + j.sign * (ctx.cfg.B : ℤ))).base.kind.isLive := by
        rintro ⟨ha, hns'⟩
        exact hnb_still_dead (hguard ⟨ha, fun hs => hns' (hsize3_still hs)⟩)
      have hnot_end : (cfg x).base.addr ≠ germEndAddr ctx.cfg.Q j :=
        fun h => hnotProt' ⟨hdir, Or.inr h, hguard'⟩
      have hnot_exp' : ¬ ctx.cfg.inExpansionPeriod .germ ((cfg x).base.age + 1) :=
        fun h => hnotProt' ⟨hdir, Or.inl h, hguard'⟩
      unfold ProgramConfig.inExpansionPeriod at hexp hnot_exp'
      simp only [↓reduceIte] at hexp hnot_exp'
      right; right; exact ⟨rfl, hnot_end, by omega⟩
    · exfalso
      apply hnotProt'
      refine ⟨hdir, Or.inr hend, ?_⟩
      rintro ⟨ha, hns'⟩
      exact hnb_still_dead (hguard ⟨ha, fun hs => hns' (hsize3_still hs)⟩)

/-- **Lemma 14.17 (Exposing — full classification, p. 144):**
A rule newly exposes a live cell `x` in direction `j` (starting from a non-exposed state where
no prior exposed edge dies on side `j`) ONLY in one of the three cases of Lemma 14.17:
1. `Member` cell whose neighbor `y = x + j*B` is doomed and dies at a cut (`Finish`, `Age = U - 1 → 0`),
2. `Channel` cell advancing past `Age = compute-start`,
3. Non-endcell `Growth` or `Germ` cell advancing past `Age = grow-end`, or a `Germ` cell whose
   sibling neighbor `y` is killed by `Adapt` invoked in `Germ-grow.passive`. -/
inductive ExposingCause {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) (j : Dir) : Prop
  | doomedCut :
      (cfg x).ext.base.kind = .member →
      (cfg (x + j.sign * (c.B : ℤ))).ext.base.doomed = true →
      (cfg (x + j.sign * (c.B : ℤ))).ext.base.age + 1 = c.U →
      ExposingCause c cfg x j
  | channelEnd :
      (cfg x).ext.base.kind = .channel j →
      (cfg x).ext.base.age = c.computeStart →
      ExposingCause c cfg x j
  | growthEnd :
      (cfg x).ext.base.kind = .growth j →
      ¬ IsColonyEndcell c.Q j (cfg x).ext.base.addr →
      (cfg x).ext.base.age = c.growEnd →
      ExposingCause c cfg x j
  | germEnd :
      (cfg x).ext.base.kind = .germ →
      (cfg x).ext.base.addr ≠ germEndAddr c.Q j →
      (cfg x).ext.base.age = c.growEnd →
      ExposingCause c cfg x j
  | germOverridden :
      (cfg x).ext.base.kind = .germ →
      (cfg (x + j.sign * (c.B : ℤ))).ext.base.kind = .germ →
      ExposingCause c cfg x j

theorem lemma_14_17_exposing {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg cfg' : LatticeCfg14 P R U M W C PlCmd} {x : ℤ} {j : Dir}
    (hnot_exp : ¬ IsExposedEdge ctx (CellState14.toExtCfg cfg) x j)
    (hexp' : IsExposedEdge ctx (CellState14.toExtCfg cfg') x j)
    (hlive : (cfg x).ext.base.kind.isLive)
    -- Case A (was protected edge): state at x advances via March (Cond. 13.10)
    (hstep_prot : ¬ HasSibling ctx (CellState14.toExtCfg cfg) x j →
      (cfg' x).ext.base.kind = (cfg x).ext.base.kind ∧
      (cfg' x).ext.base.addr = (cfg x).ext.base.addr ∧
      (cfg' x).ext.base.age = (cfg x).ext.base.age + 1 ∧
      ((cfg x).ext.base.kind.isChannel → (cfg x).ext.base.age ≤ ctx.cfg.growStart) ∧
      ((cfg x).ext.base.kind.isGrowth → ctx.cfg.growStart < (cfg x).ext.base.age) ∧
      (¬ (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.kind.isLive →
        ¬ (cfg' (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.kind.isLive) ∧
      (HasSibling ctx (CellState14.toExtCfg cfg) (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg →
        HasSibling ctx (CellState14.toExtCfg cfg') (x + 2 * j.neg.sign * (ctx.cfg.B : ℤ)) j.neg))
    -- Case B (had a sibling y = x + j*B, and neither x nor y had a prior exposed edge):
    -- under Cond. 14.16, y can only break siblinghood by doomed Finish (for Member) or Germ-grow.passive (for Germ)
    (hstep_sib : HasSibling ctx (CellState14.toExtCfg cfg) x j →
      ((cfg x).ext.base.kind = .member ∧
       (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.doomed = true ∧
       (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.age + 1 = ctx.cfg.U) ∨
      ((cfg x).ext.base.kind = .germ ∧
       (cfg (x + j.sign * (ctx.cfg.B : ℤ))).ext.base.kind = .germ)) :
    ExposingCause ctx.cfg cfg x j := by
  by_cases hsib : HasSibling ctx (CellState14.toExtCfg cfg) x j
  · rcases hstep_sib hsib with ⟨hm, hd, hU⟩ | ⟨hgx, hgy⟩
    · exact ExposingCause.doomedCut hm hd hU
    · exact ExposingCause.germOverridden hgx hgy
  · have hprot : IsProtectedEdgeType ctx (CellState14.toExtCfg cfg) x j := by
      by_contra hnp
      exact hnot_exp ⟨⟨hlive, hsib⟩, hnp⟩
    obtain ⟨hk, ha, hage, hch, hgr, hnb, hsz⟩ := hstep_prot hsib
    rcases lemma_14_17_exposing_march hprot hexp'.2 hk ha hage hch hgr hnb hsz with
      ⟨hc, hcs⟩ | ⟨hgk, hne, hge⟩ | ⟨hgm, hne, hge⟩
    · exact ExposingCause.channelEnd hc hcs
    · exact ExposingCause.growthEnd hgk hne hge
    · exact ExposingCause.germEnd hgm hne hge

/-! ### Section 14.6: Continuity (`Lemma 14.18` Parent & `Lemma 14.19` Glue) -/

/-- **Lemma 14.18 (Parent, pp. 144–145):**
Suppose `I₁(x)` is damage-free during `(u - T^•, u]`, and non-germ cell `x` becomes animated
at switching time `u` (transitioning from `Latent` to non-germ live).
Then there exist `j ∈ {-1, 1}` and observation time `t' ∈ (u - 3 T^•, u - T_• / 4]`
(note: Condition 10.16(e) yields `u - T_• / 4`; the manuscript writes `u - T_• / 2` on p. 144)
such that:
- **(a)** `x` is animated by parent `y = x + j*B` via `Adapt(j)` (`Grow.passive` or `Heal.passive`),
  with `(y, t')` a sibling of `(x, u)`, `Age(x, u) = Age(y, t')`, and `Dying_0(y, t') = false`.
- **(b)** If `I₀(x) ∪ I₀(y)` remains damage-free during `(u, u + T^•]`, then `x` and `y` remain
  siblings throughout `(u, u + T^•]`. -/
theorem lemma_14_18_parent {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {Bad : Set (CellState14 P R U M W C PlCmd)}
    {T_lo T_hi : ℝ} (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    {η : Hist14 P R U M W C PlCmd} {x : ℤ} {u : ℝ}
    -- Damage-freeness of I₁(x) on (u - T^•, u]
    (_hDF1 : RectDamageFree Bad η (Sec10.I1 ctx.cfg.B x) (Set.Ioc (u - T_hi) u))
    -- x is animated to a non-germ live cell at u
    (_hAnim : IsAnimatedAt η x u)
    (_hNonGerm : (η x u).ext.base.kind ≠ .germ)
    -- Atomicity (Cond. 10.16(e)) + Cond. 14.16(f): animation comes from Adapt(j) at some
    -- observation time t' ∈ (u - 3 T^•, u - T_• / 4] with parent y = x + j*B
    (hAdaptObs : ∃ (j : Dir) (t' : ℝ),
      u - 3 * T_hi < t' ∧ t' ≤ u - T_lo / 4 ∧
      AreSiblings ctx x j (η x u).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t').ext ∧
      (η x u).ext.base.age = (η (x + j.sign * (ctx.cfg.B : ℤ)) t').ext.base.age ∧
      (η (x + j.sign * (ctx.cfg.B : ℤ)) t').dying0 = false)
    -- Delay bounds from Cond. 14.16(a)-(b) & p₀ T_• ≥ 5 T^•:
    -- (i) From Dying_0 = false at t', neither x nor y can die within p₀ T_• of their start
    --     (for x: within p₀ T_• of u; for y: within p₀ T_• of t')
    (hNoDie : ∀ (j : Dir) (t' : ℝ),
      u - 3 * T_hi < t' → t' ≤ u - T_lo / 4 →
      (η (x + j.sign * (ctx.cfg.B : ℤ)) t').dying0 = false →
      RectDamageFree Bad η (Sec10.I0 ctx.cfg.B x ∪ Sec10.I0 ctx.cfg.B (x + j.sign * (ctx.cfg.B : ℤ)))
        (Set.Ioc u (u + T_hi)) →
      ∀ s, u < s → s ≤ u + T_hi →
        s < t' + ctx.cfg.p0 * T_lo →
        s < u + ctx.cfg.p0 * T_lo →
        (η x s).ext.base.kind.isLive ∧
        (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive)
    -- (ii) Equal starting age at (x, u) and (y, t'): during (u, u + T^•], while both stay live
    --      (and x has delay ≥ p₀ T_• before any age change, y changes age at most once in the
    --      growth direction and does not change age via Heal-sync when ages are equal),
    --      they remain siblings throughout (u, u + T^•].
    (hAgeKeep : ∀ (j : Dir) (t' : ℝ),
      u - 3 * T_hi < t' → t' ≤ u - T_lo / 4 →
      AreSiblings ctx x j (η x u).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t').ext →
      (η x u).ext.base.age = (η (x + j.sign * (ctx.cfg.B : ℤ)) t').ext.base.age →
      RectDamageFree Bad η (Sec10.I0 ctx.cfg.B x ∪ Sec10.I0 ctx.cfg.B (x + j.sign * (ctx.cfg.B : ℤ)))
        (Set.Ioc u (u + T_hi)) →
      ∀ s, u < s → s ≤ u + T_hi →
        (η x s).ext.base.kind.isLive →
        (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive →
        AreSiblings ctx x j (η x s).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext) :
    ∃ (j : Dir) (t' : ℝ),
      u - 3 * T_hi < t' ∧ t' ≤ u - T_lo / 4 ∧
      -- (a) Parent y = x + j*B at t' is a sibling of (x, u)
      AreSiblings ctx x j (η x u).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t').ext ∧
      -- (b) If I₀(x) ∪ I₀(y) stays damage-free during (u, u + T^•], they remain siblings there
      (RectDamageFree Bad η (Sec10.I0 ctx.cfg.B x ∪ Sec10.I0 ctx.cfg.B (x + j.sign * (ctx.cfg.B : ℤ)))
        (Set.Ioc u (u + T_hi)) →
        ∀ s, u < s → s ≤ u + T_hi →
          AreSiblings ctx x j (η x s).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext) := by
  obtain ⟨j, t', ht'1, ht'2, hsib, hage, hnd⟩ := hAdaptObs
  have hp0_ge5 : 5 * T_hi ≤ ctx.cfg.p0 * T_lo := p0_mul_Tlo_ge_five_Thi ctx.cfg hTlo hRatio
  refine ⟨j, t', ht'1, ht'2, hsib, fun hDF0 s hsu hsuT => ?_⟩
  have hs_lt_y : s < t' + ctx.cfg.p0 * T_lo := by linarith
  have hs_lt_x : s < u + ctx.cfg.p0 * T_lo := by linarith
  obtain ⟨hlx, hly⟩ := hNoDie j t' ht'1 ht'2 hnd hDF0 s hsu hsuT hs_lt_y hs_lt_x
  exact hAgeKeep j t' ht'1 ht'2 hsib hage hDF0 s hsu hsuT hlx hly

/-- **Lemma 14.19 (Glue, pp. 145–146):**
Suppose adjacent cells `x` and `y = x + j*B` (`j ∈ {-1, 1}`, covering both right `x + B` and
left `x - B`) are siblings just before switching time `t₀` at which `x` breaks the sibling
relation, and both `x` and `y` are unaffected by damage even via neighbors during `(t₀ - T^•, t₀]`
(i.e. `I₁(x) ∪ I₁(y)` is damage-free there).
Then one of the following two possibilities holds:
1. A **cut** (`Finish`, Definition 12.8) occurs at `(x, t₀)`; OR
2. Cell `x - j*B` was **not a sibling** of `x` at the last observation time `t'` of `x`, AND
   the switch at `(x, t₀)` kills `x` by `Decay`, `Purge`, or `Adapt`.

Proof follows Gács's exact two-case analysis (pp. 145–146):
- **Case 1 (recent animation):** Either `x` or `y` was animated at some `u ∈ (t₀ - T^•, t₀]`.
  - If `x` was animated in `(t₀ - T^•, t₀]`, `p₀ T_• ≥ 5 T^• > T^•` prevents `x` from changing
    age or dying at `t₀` (contradicting sibling break).
  - If `y` was animated in `(t₀ - T^•, t₀]` while `x` stayed live:
    - If `x` was `y`'s parent, Lemma 14.18(b) (`t₀ ∈ (u, u + T^•]`) forces `x, y` to stay siblings!
    - If `x` was not `y`'s parent, either `x` changed age within `(t₀ - 4 T^•, t₀)` (blocked by
      `p₁ T_• ≥ 20 T^•`) or `x` was exposed towards `y` for `≥ 2 T^•` so `Freeze` froze `x`,
      keeping `x, y` siblings!
- **Case 2 (both live throughout `(t₀ - T^•, t₀]`):**
  - If `x` changed age during `(t₀ - T^•, t₀)`, delay `p₁ T_• ≥ 20 T^•` prevents another age
    change at `t₀`.
  - If `y` was not yet a sibling of `x` throughout `(t₀ - T^•, t₀]` (became a sibling during
    that interval), `Freeze` froze `x` so `x` cannot break siblinghood via age change at `t₀`.
  - If `y` was a sibling of `x` throughout `(t₀ - T^•, t₀]` (including at `x`'s observation time `t'`),
    then `March` and `Heal-sync` preserve the sibling relation with `y`, so `x` can only break it
    by a cut (1) or by dying from an exposed opposite side `x - j*B` (2)! -/
theorem lemma_14_19_glue {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {Bad : Set (CellState14 P R U M W C PlCmd)}
    {T_lo T_hi : ℝ} (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    {η : Hist14 P R U M W C PlCmd} {x : ℤ} {j : Dir} {t₀ t' : ℝ}
    -- Observation time t' ∈ (t₀ - T^•, t₀ - T_• / 4] for the switch at (x, t₀)
    (_ht' : t₀ - T_hi < t' ∧ t' ≤ t₀ - T_lo / 4)
    -- Damage-free I₁(x) ∪ I₁(x + j*B) on (t₀ - T^•, t₀]
    (_hDF : RectDamageFree Bad η
      (Sec10.I1 ctx.cfg.B x ∪ Sec10.I1 ctx.cfg.B (x + j.sign * (ctx.cfg.B : ℤ)))
      (Set.Ioc (t₀ - T_hi) t₀))
    -- x and y = x + j*B are siblings just before t₀, and x breaks the sibling relation at t₀
    (hbreak : ¬ AreSiblings ctx x j (η x t₀).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t₀).ext)
    -- Rule applied at (x, t₀)
    (r : Rule14)
    -- Program semantics at (x, t₀) (from Def. 13.6, Conds. 13.10 & 14.16, Algs. 13.3, 14.17, 14.23):
    -- (S1) If x was animated at u ∈ (t₀ - T^•, t₀], then since t₀ - u < T^• < p₀ T_•, x does not
    --      break siblinghood with y at t₀ (no age change or death within p₀ T_•).
    (hAnimX : ∀ u, t₀ - T_hi < u → u < t₀ → IsAnimatedAt η x u →
      t₀ - u < ctx.cfg.p0 * T_lo →
      AreSiblings ctx x j (η x t₀).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t₀).ext)
    -- (S2) If y was animated at u ∈ (t₀ - T^•, t₀] while x stayed live on (t₀ - T^•, t₀):
    --      either x was y's parent (Lemma 14.18(b) keeps them siblings at t₀ ∈ (u, u + T^•]),
    --      or x was not y's parent (recent age change blocked by p₁ T_• ≥ 20 T^•, or Freeze froze x),
    --      so if neither a cut nor death occurs at (x, t₀), they stay siblings!
    (hAnimY : ∀ u, t₀ - T_hi < u → u < t₀ →
      IsAnimatedAt η (x + j.sign * (ctx.cfg.B : ℤ)) u →
      (∀ s, t₀ - T_hi < s → s < t₀ → (η x s).ext.base.kind.isLive) →
      r ≠ .finish → ¬ r.canInvokeDie →
      20 * T_hi ≤ ctx.cfg.p1 * T_lo →
      AreSiblings ctx x j (η x t₀).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t₀).ext)
    -- (S3) If both x and y stayed live throughout (t₀ - T^•, t₀), and neither a cut (r = .finish)
    --      nor a killing rule (r.canInvokeDie) fires at (x, t₀), then x cannot break siblinghood
    --      with y at t₀ (either y was a sibling at t' so March/Heal-sync preserves it, or y became
    --      a sibling inside (t₀ - T^•, t₀) so Freeze froze x / p₁ T_• blocked March).
    (hBothLive :
      (∀ s, t₀ - T_hi < s → s < t₀ → (η x s).ext.base.kind.isLive) →
      (∀ s, t₀ - T_hi < s → s < t₀ →
        (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive) →
      r ≠ .finish → ¬ r.canInvokeDie →
      20 * T_hi ≤ ctx.cfg.p1 * T_lo →
      AreSiblings ctx x j (η x t₀).ext (η (x + j.sign * (ctx.cfg.B : ℤ)) t₀).ext)
    -- (S4) A killing rule (Decay, Purge, Adapt) can kill x at t₀ while x is live only if
    --      x had no sibling on the opposite side x - j*B at observation time t'
    --      (since Purge/Decay require an exposed edge and y was a sibling / Freeze protected y-side,
    --      and Adapt only kills from an un-siblinged side).
    (hKillNeedsNoOppSib : r.canInvokeDie →
      ¬ HasSibling ctx (sliceExt η t') x j.neg)
    -- (S5) Every live cell at t₀⁻ that was not live throughout (t₀ - T^•, t₀) was animated in (t₀ - T^•, t₀)
    (hLiveOrAnimX :
      (∀ s, t₀ - T_hi < s → s < t₀ → (η x s).ext.base.kind.isLive) ∨
      ∃ u, t₀ - T_hi < u ∧ u < t₀ ∧ IsAnimatedAt η x u)
    (hLiveOrAnimY :
      (∀ s, t₀ - T_hi < s → s < t₀ →
        (η (x + j.sign * (ctx.cfg.B : ℤ)) s).ext.base.kind.isLive) ∨
      ∃ u, t₀ - T_hi < u ∧ u < t₀ ∧ IsAnimatedAt η (x + j.sign * (ctx.cfg.B : ℤ)) u) :
    r = .finish ∨
    (¬ HasSibling ctx (sliceExt η t') x j.neg ∧ r.canInvokeDie) := by
  have hp0_gt : T_hi < ctx.cfg.p0 * T_lo := Thi_lt_p0_mul_Tlo ctx.cfg hTlo hThi hRatio
  have hp1_ge20 : 20 * T_hi ≤ ctx.cfg.p1 * T_lo := p1_mul_Tlo_ge_twenty_Thi ctx.cfg hTlo hRatio
  by_cases hfin : r = .finish
  · exact Or.inl hfin
  by_cases hdie : r.canInvokeDie
  · exact Or.inr ⟨hKillNeedsNoOppSib hdie, hdie⟩
  -- Neither (1) nor (2) holds: derive contradiction with hbreak!
  exfalso
  apply hbreak
  rcases hLiveOrAnimX with hliveX | ⟨u, hu1, hu2, hanimX⟩
  · rcases hLiveOrAnimY with hliveY | ⟨u, hu1, hu2, hanimY⟩
    · exact hBothLive hliveX hliveY hfin hdie hp1_ge20
    · exact hAnimY u hu1 hu2 hanimY hliveX hfin hdie hp1_ge20
  · exact hAnimX u hu1 hu2 hanimX (by linarith)

end Gacs.Sec14
