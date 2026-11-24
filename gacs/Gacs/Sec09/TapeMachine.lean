import Gacs.Sec09.ComputingMedium
import Gacs.Sec05_Hierarchy
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters

/-!
# Section 9.1: Generic 1D tape machines as computing media

A linear-bounded single-head tape machine `TapeMachine Q Γ`, its embedding
`TapeMachine.toComputingMedium` into a standard computing medium, and the simulation invariant
`encodes_step` / `encodes_iter`. Used by the universal medium of Theorem 9.1 (`Gacs.Sec09.Univ`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.

The imports of `Sec05_Hierarchy`, `Sec10_RobustMedia` and `Sec11_Parameters` are carried
over unchanged from the original file and are probably unnecessary.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ### Generic 1D Linear-Bounded Tape Machine Embedded in a `ComputingMedium` -/

/-- Head movement direction for a 1D tape machine. -/
inductive MoveDir : Type
  | left  : MoveDir
  | stay  : MoveDir
  | right : MoveDir
  deriving DecidableEq, Repr

/-- A 1D linear-bounded Turing / tape machine over finite control states `Q` and finite
working tape alphabet `Γ` with read-only `Input` track (`Σ₀`) and monotonic `Output` track (`Σ₀`).
Embeds with exact 1-to-1 space and time into a radius-1 `ComputingMedium`. -/
structure TapeMachine (Q Γ : Type*) [Fintype Q] [Fintype Γ] [DecidableEq Q] where
  qInit : Q
  blank : Γ
  /-- Local transition `(q, inp, out, sym) ↦ (q', sym', outWrite?, dir)`. -/
  step  : Q → StdSym → StdSym → Γ → Q × Γ × Option StdSym × MoveDir

namespace TapeMachine

variable {Q Γ : Type*} [Fintype Q] [Fintype Γ] [DecidableEq Q] (TM : TapeMachine Q Γ)

/-- Cell state of the 1D `ComputingMedium` simulating `TM`:
`(inp, out, tape, head, started)`. -/
structure Cell (Q Γ : Type*) where
  inp     : StdSym
  out     : StdSym
  tape    : Γ
  head    : Option Q
  started : Bool
  deriving DecidableEq

instance : Fintype (Cell Q Γ) :=
  Fintype.ofEquiv (StdSym × StdSym × Γ × Option Q × Bool)
    { toFun := fun ⟨i, o, t, h, st⟩ => ⟨i, o, t, h, st⟩
      invFun := fun c => ⟨c.inp, c.out, c.tape, c.head, c.started⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- Next monotonic output given current `out` and optional write `w?`. -/
def applyOut (out : StdSym) (w? : Option StdSym) : StdSym :=
  if out = .star then w?.getD .star else out

theorem applyOut_specLe (out : StdSym) (w? : Option StdSym) :
    out.SpecLe (applyOut out w?) := by
  intro h; simp [applyOut, h]

/-- Radius-1 transition function of the `ComputingMedium` embedding `TM`.
At tick 0, cell `1` (adjacent to left `#` wall) spawns `qInit`; thereafter, a single head
moves at most 1 cell per tick, executing 1 TM step per CA step. -/
def toTr : DetTr (Cell Q Γ) := fun (rL, rC, rR) =>
  if rC.inp = .hash then rC
  else if !rC.started ∧ rL.inp = .hash then
    { rC with head := some TM.qInit, started := true }
  else
    -- Compute own tape/out update if head is currently here
    let (newTape, newOut, stayHead) : Γ × StdSym × Option Q :=
      match rC.head with
      | some q =>
        let (q', g', w?, dir) := TM.step q rC.inp rC.out rC.tape
        (g', applyOut rC.out w?, if dir = .stay then some q' else none)
      | none => (rC.tape, rC.out, none)
    -- Check incoming head from left neighbor moving right
    let fromLeft : Option Q :=
      match rL.head with
      | some q =>
        let (q', _, _, dir) := TM.step q rL.inp rL.out rL.tape
        if dir = .right ∧ rL.inp ≠ .hash then some q' else none
      | none => none
    -- Check incoming head from right neighbor moving left
    let fromRight : Option Q :=
      match rR.head with
      | some q =>
        let (q', _, _, dir) := TM.step q rR.inp rR.out rR.tape
        if dir = .left ∧ rR.inp ≠ .hash then some q' else none
      | none => none
    let newHead : Option Q := stayHead.orElse (fun _ => fromLeft.orElse (fun _ => fromRight))
    { rC with tape := newTape, out := newOut, head := newHead }

/-- Exact 1-to-1 embedding of any finite-state 1D `TapeMachine` into a `ComputingMedium`. -/
def toComputingMedium : ComputingMedium (Cell Q Γ) where
  Tr := TM.toTr
  input := Cell.inp
  output := Cell.out
  allStar := ⟨.star, .star, TM.blank, none, false⟩
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨rL, rC, rR⟩ => by
    dsimp only [toTr]; split_ifs <;> rfl
  output_mono := fun ⟨rL, rC, rR⟩ => by
    dsimp only [toTr]; split_ifs
    · exact StdSym.specLe_refl _
    · exact StdSym.specLe_refl _
    · cases rC.head with
      | none => exact StdSym.specLe_refl _
      | some q => exact applyOut_specLe rC.out _
  quiescent_hash := fun ⟨rL, rC, rR⟩ h => by dsimp at h ⊢; simp [toTr, h]
  quiescent_star := by simp [toTr]
  initCell := fun a => ⟨a, .star, TM.blank, none, false⟩
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

/-- Configuration of `TM` on finite tape `[1, s - 1]` (`pos ∈ [1, s - 1]`). -/
structure Config (Q Γ : Type*) (s : ℕ) where
  pos  : ℕ
  q    : Q
  tape : ℕ → Γ
  out  : ℕ → StdSym

/-- One step of `TM` on finite tape `[1, s - 1]` with fixed input `inp : ℕ → StdSym`
(clamping moves that would hit wall `0` or `s` to stay in-bounds). -/
def stepConfig (s : ℕ) (inp : ℕ → StdSym) (cfg : Config Q Γ s) : Config Q Γ s :=
  let (q', g', w?, dir) := TM.step cfg.q (inp cfg.pos) (cfg.out cfg.pos) (cfg.tape cfg.pos)
  let nextPos : ℕ :=
    match dir with
    | .left  => if 1 < cfg.pos then cfg.pos - 1 else cfg.pos
    | .stay  => cfg.pos
    | .right => if cfg.pos + 1 < s then cfg.pos + 1 else cfg.pos
  { pos  := nextPos
    q    := q'
    tape := Function.update cfg.tape cfg.pos g'
    out  := Function.update cfg.out cfg.pos (applyOut (cfg.out cfg.pos) w?) }

/-- A `TM` step is *wall-safe* on `[1, s - 1]` if it never tries to step onto wall `0` or `s`. -/
def WallSafe (s : ℕ) (inp : ℕ → StdSym) (cfg : Config Q Γ s) : Prop :=
  1 ≤ cfg.pos ∧ cfg.pos < s ∧
  let (_, _, _, dir) := TM.step cfg.q (inp cfg.pos) (cfg.out cfg.pos) (cfg.tape cfg.pos)
  (dir = .left → 1 < cfg.pos) ∧ (dir = .right → cfg.pos + 1 < s)

/-- Exact correspondence between a `TM` configuration on `[1, s - 1]` and a `toComputingMedium`
CA configuration (after tick 1, when cell 1 has spawned `qInit`). -/
def Encodes (X : List StdSym) (s : ℕ) (cfg : Config Q Γ s) (ξ : ℤ → Cell Q Γ) : Prop :=
  ξ 0 = TM.toComputingMedium.hashCell ∧
  ξ (s : ℤ) = TM.toComputingMedium.hashCell ∧
  (∀ x : ℕ, 1 ≤ x → x < s →
    (ξ (x : ℤ)).inp = X.getD (x - 1) .star ∧
    (ξ (x : ℤ)).out = cfg.out x ∧
    (ξ (x : ℤ)).tape = cfg.tape x ∧
    (ξ (x : ℤ)).head = (if x = cfg.pos then some cfg.q else none) ∧
    (ξ (x : ℤ)).started = (x == 1))

/-- Tick 1 of `TM.toComputingMedium.compTraj X s` encodes the initial `TM` configuration
at position `1` in state `qInit` (assuming `X` contains no `#`). -/
theorem encodes_tick_one {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) :
    TM.Encodes X s
      ⟨1, TM.qInit, fun _ => TM.blank, fun _ => .star⟩
      (fun x => TM.toComputingMedium.compTraj X s x 1) := by
  have hget_ne : ∀ x : ℕ, 1 ≤ x → x < s → X.getD (x - 1) .star ≠ .hash := by
    intro x hx1 hxs
    rw [List.getD_eq_getElem?_getD]
    cases h : X[x - 1]? with
    | none => decide
    | some a => exact hX a (List.mem_of_getElem? h)
  refine ⟨TM.toComputingMedium.compTraj_wall_left X s 1,
          TM.toComputingMedium.compTraj_wall_right X s 1, ?_⟩
  intro x hx1 hxs
  have hx_int : TM.toComputingMedium.compInit X s (x : ℤ) =
      ⟨X.getD (x - 1) .star, .star, TM.blank, none, false⟩ := by
    rw [ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
    have hidx : (((x : ℤ) - 1).toNat) = x - 1 := by omega
    rw [hidx]; rfl
  have hne : X.getD (x - 1) .star ≠ .hash := hget_ne x hx1 hxs
  simp only [ComputingMedium.compTraj, evolveZ_succ, evolveZ_zero]
  rw [hx_int]
  by_cases hx1' : x = 1
  · subst hx1'
    have hL : TM.toComputingMedium.compInit X s (((1 : ℕ) : ℤ) - 1) =
        TM.toComputingMedium.hashCell := by
      simpa using TM.toComputingMedium.compInit_zero X s
    rw [hL]
    simp only [toComputingMedium, toTr, ComputingMedium.hashCell, hne, ↓reduceIte,
      Bool.not_false, Bool.true_and, beq_self_eq_true, and_self]
  · have hL : TM.toComputingMedium.compInit X s ((x : ℤ) - 1) =
        ⟨X.getD (x - 2) .star, .star, TM.blank, none, false⟩ := by
      rw [ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
      have hidx : (((x : ℤ) - 1 - 1).toNat) = x - 2 := by omega
      rw [hidx]; rfl
    have hLne : X.getD (x - 2) .star ≠ .hash := hget_ne (x - 1) (by omega) (by omega)
    have hRhead : (TM.toComputingMedium.compInit X s ((x : ℤ) + 1)).head = none := by
      unfold ComputingMedium.compInit
      split_ifs <;> rfl
    have hbeq : (x == 1) = false := beq_false_of_ne hx1'
    rw [hL]
    dsimp only [toComputingMedium, toTr]
    have hRhead' : (ComputingMedium.compInit
        { Tr := TM.toTr, input := Cell.inp, output := Cell.out,
          allStar := ⟨.star, .star, TM.blank, none, false⟩,
          allStar_input := rfl, allStar_output := rfl,
          input_preserved := TM.toComputingMedium.input_preserved,
          output_mono := TM.toComputingMedium.output_mono,
          quiescent_hash := TM.toComputingMedium.quiescent_hash,
          quiescent_star := TM.toComputingMedium.quiescent_star,
          initCell := fun a => ⟨a, .star, TM.blank, none, false⟩,
          initCell_input := fun _ => rfl, initCell_output := fun _ => rfl,
          initCell_star := rfl } X s ((x : ℤ) + 1)).head = none := hRhead
    rw [hRhead']
    simp only [List.getD_eq_getElem?_getD] at hne hLne
    simp [hne, hLne, hx1', hbeq]

/-- **One-step exact simulation of `TapeMachine` by `toComputingMedium`:**
If `ξ` encodes `cfg` and `TM` is wall-safe at `cfg`, then `toTr.stepConfig ξ` encodes
`TM.stepConfig s inp cfg`. -/
theorem encodes_step {X : List StdSym} {s : ℕ} {cfg : Config Q Γ s}
    {ξ : ℤ → Cell Q Γ}
    (hX : ∀ a ∈ X, a ≠ .hash)
    (henc : TM.Encodes X s cfg ξ)
    (hsafe : TM.WallSafe s (fun x => X.getD (x - 1) .star) cfg) :
    TM.Encodes X s (TM.stepConfig s (fun x => X.getD (x - 1) .star) cfg)
      (stepZ TM.toComputingMedium.Tr ξ) := by
  have hget_ne : ∀ x : ℕ, 1 ≤ x → x < s → X.getD (x - 1) .star ≠ .hash := by
    intro x hx1 hxs
    rw [List.getD_eq_getElem?_getD]
    cases h : X[x - 1]? with
    | none => decide
    | some a => exact hX a (List.mem_of_getElem? h)
  obtain ⟨h0, hs_wall, hbody⟩ := henc
  obtain ⟨hpos1, hposs, hsafeL, hsafeR⟩ := hsafe
  refine ⟨?_, ?_, ?_⟩
  · change TM.toTr (ξ (-1), ξ 0, ξ 1) = TM.toComputingMedium.hashCell
    rw [h0]; simp [toTr, toComputingMedium, ComputingMedium.hashCell]
  · change TM.toTr (ξ ((s : ℤ) - 1), ξ (s : ℤ), ξ ((s : ℤ) + 1)) = TM.toComputingMedium.hashCell
    rw [hs_wall]; simp [toTr, toComputingMedium, ComputingMedium.hashCell]
  · intro x hx1 hxs
    obtain ⟨hx_inp, hx_out, hx_tape, hx_head, hx_st⟩ := hbody x hx1 hxs
    have hne : (ξ (x : ℤ)).inp ≠ .hash := by rw [hx_inp]; exact hget_ne x hx1 hxs
    have hnot_spawn : !((ξ (x : ℤ)).started) ∧ (ξ ((x : ℤ) - 1)).inp = .hash → False := by
      intro ⟨hst, hLinp⟩
      by_cases hx1' : x = 1
      · subst hx1'
        have hxst' : (ξ ((1 : ℕ) : ℤ)).started = true := by simpa using hx_st
        rw [hxst'] at hst; simp at hst
      · have hxL := hbody (x - 1) (by omega) (by omega)
        have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
        rw [hcast] at hxL
        exact hget_ne (x - 1) (by omega) (by omega) (hxL.1.symm.trans hLinp)
    -- Characterize left and right neighbor heads
    have hL_info : (ξ ((x : ℤ) - 1)).head =
        (if x = cfg.pos + 1 then some cfg.q else none) ∧
        (x = cfg.pos + 1 →
          (ξ ((x : ℤ) - 1)).inp = X.getD (cfg.pos - 1) .star ∧
          (ξ ((x : ℤ) - 1)).out = cfg.out cfg.pos ∧
          (ξ ((x : ℤ) - 1)).tape = cfg.tape cfg.pos) := by
      by_cases hx1' : x = 1
      · subst hx1'
        have h1 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h1, h0]
        refine ⟨?_, fun h => by omega⟩
        have hne0 : cfg.pos ≠ 0 := by omega
        simp [toComputingMedium, ComputingMedium.hashCell, hne0]
      · have hxL := hbody (x - 1) (by omega) (by omega)
        have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
        rw [hcast] at hxL
        refine ⟨?_, fun h => by
          have hp : x - 1 = cfg.pos := by omega
          rw [hp] at hxL
          exact ⟨hxL.1, hxL.2.1, hxL.2.2.1⟩⟩
        rw [hxL.2.2.2.1]
        have : (x - 1 = cfg.pos) ↔ (x = cfg.pos + 1) := by omega
        simp [this]
    have hR_info : (ξ ((x : ℤ) + 1)).head =
        (if x + 1 = cfg.pos then some cfg.q else none) ∧
        (x + 1 = cfg.pos →
          (ξ ((x : ℤ) + 1)).inp = X.getD (cfg.pos - 1) .star ∧
          (ξ ((x : ℤ) + 1)).out = cfg.out cfg.pos ∧
          (ξ ((x : ℤ) + 1)).tape = cfg.tape cfg.pos) := by
      by_cases hxs' : x + 1 = s
      · have h1 : (x : ℤ) + 1 = (s : ℤ) := by omega
        rw [h1, hs_wall]
        refine ⟨?_, fun h => by omega⟩
        have : x + 1 ≠ cfg.pos := by omega
        simp [toComputingMedium, ComputingMedium.hashCell, this]
      · have hxR := hbody (x + 1) (by omega) (by omega)
        have hcast : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by omega
        rw [hcast] at hxR
        refine ⟨?_, fun h => by rw [← h]; simpa using ⟨hxR.1, hxR.2.1, hxR.2.2.1⟩⟩
        rw [hxR.2.2.2.1]
    -- Unfold `stepConfig` and `toTr` cleanly by cases on `TM.step`
    have hpos_ne_hash : X.getD (cfg.pos - 1) .star ≠ .hash := hget_ne cfg.pos hpos1 hposs
    have hcond1 : ¬ ((ξ (x : ℤ)).inp = .hash) := hne
    have hcond2 : ¬ (!((ξ (x : ℤ)).started) ∧ (ξ ((x : ℤ) - 1)).inp = .hash) := hnot_spawn
    simp only [stepZ, toComputingMedium, toTr, stepConfig, hcond1, hcond2, ↓reduceIte]
    cases hst : TM.step cfg.q (X.getD (cfg.pos - 1) .star) (cfg.out cfg.pos) (cfg.tape cfg.pos) with
    | mk q' rest =>
      cases rest with
      | mk g' rest2 =>
        cases rest2 with
        | mk w? dir =>
          simp only [hst] at hsafeL hsafeR ⊢
          by_cases hxp : x = cfg.pos
          · subst hxp
            have hnotL : cfg.pos ≠ cfg.pos + 1 := by omega
            have hnotR : cfg.pos + 1 ≠ cfg.pos := by omega
            have hLhd : (ξ ((cfg.pos : ℤ) - 1)).head = none := by rw [hL_info.1]; simp
            have hRhd : (ξ ((cfg.pos : ℤ) + 1)).head = none := by rw [hR_info.1]; simp
            rw [hx_head, if_pos rfl, hx_inp, hx_out, hx_tape, hLhd, hRhd]
            dsimp only
            simp only [hst]
            cases dir with
            | left =>
              have h1x : 1 < cfg.pos := hsafeL rfl
              have hne_prev : cfg.pos ≠ cfg.pos - 1 := by omega
              refine ⟨trivial, by simp, by simp, by simp [h1x, hne_prev], hx_st⟩
            | stay =>
              refine ⟨trivial, by simp, by simp, by simp, hx_st⟩
            | right =>
              have hxs1 : cfg.pos + 1 < s := hsafeR rfl
              refine ⟨trivial, by simp, by simp, by simp [hxs1], hx_st⟩
          · have hx_hd : (ξ (x : ℤ)).head = none := by rw [hx_head]; simp [hxp]
            rw [hx_hd]
            by_cases hxL : x = cfg.pos + 1
            · have hnotR : x + 1 ≠ cfg.pos := by omega
              have hRhd : (ξ ((x : ℤ) + 1)).head = none := by rw [hR_info.1]; simp [hnotR]
              have hLhd : (ξ ((x : ℤ) - 1)).head = some cfg.q := by rw [hL_info.1]; simp [hxL]
              obtain ⟨hLi, hLo, hLt⟩ := hL_info.2 hxL
              rw [hLhd, hLi, hLo, hLt, hRhd]
              dsimp only
              simp only [hst]
              cases dir with
              | left =>
                have h1p : 1 < cfg.pos := hsafeL rfl
                have hne1 : x ≠ cfg.pos - 1 := by omega
                refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                  by simp [hx_tape, Function.update_of_ne hxp],
                  by simp [h1p, hne1], hx_st⟩
              | stay =>
                refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                  by simp [hx_tape, Function.update_of_ne hxp],
                  by simp [hxp], hx_st⟩
              | right =>
                have hps : cfg.pos + 1 < s := hsafeR rfl
                have hpos' : X[cfg.pos - 1]?.getD .star ≠ .hash := by
                  simpa [List.getD_eq_getElem?_getD] using hpos_ne_hash
                refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                  by simp [hx_tape, Function.update_of_ne hxp],
                  by simp [hxL, hps, hpos'], hx_st⟩
            · by_cases hxR : x + 1 = cfg.pos
              · have hLhd : (ξ ((x : ℤ) - 1)).head = none := by rw [hL_info.1]; simp [hxL]
                have hRhd : (ξ ((x : ℤ) + 1)).head = some cfg.q := by rw [hR_info.1]; simp [hxR]
                obtain ⟨hRi, hRo, hRt⟩ := hR_info.2 hxR
                rw [hLhd, hRhd, hRi, hRo, hRt]
                dsimp only
                simp only [hst]
                cases dir with
                | left =>
                  have h1p : 1 < cfg.pos := hsafeL rfl
                  have heq1 : x = cfg.pos - 1 := by omega
                  have hpos' : X[cfg.pos - 1]?.getD .star ≠ .hash := by
                    simpa [List.getD_eq_getElem?_getD] using hpos_ne_hash
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [h1p, heq1, hpos'], hx_st⟩
                | stay =>
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hxp], hx_st⟩
                | right =>
                  have hps : cfg.pos + 1 < s := hsafeR rfl
                  have hne1 : x ≠ cfg.pos + 1 := by omega
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hps, hne1], hx_st⟩
              · have hLhd : (ξ ((x : ℤ) - 1)).head = none := by rw [hL_info.1]; simp [hxL]
                have hRhd : (ξ ((x : ℤ) + 1)).head = none := by rw [hR_info.1]; simp [hxR]
                rw [hLhd, hRhd]
                cases dir with
                | left =>
                  have h1p : 1 < cfg.pos := hsafeL rfl
                  have hne1 : x ≠ cfg.pos - 1 := by omega
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [h1p, hne1], hx_st⟩
                | stay =>
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hxp], hx_st⟩
                | right =>
                  have hps : cfg.pos + 1 < s := hsafeR rfl
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hxL, hps], hx_st⟩

/-- **Multi-step exact simulation of `TapeMachine` by `toComputingMedium`:**
After `t + 1` CA steps, `TM.toComputingMedium.compTraj X s` encodes the `t`-th iterate
of `TM.stepConfig`! -/
theorem encodes_iter {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (t : ℕ)
    (hsafe : ∀ k < t,
      TM.WallSafe s (fun x => X.getD (x - 1) .star)
        ((TM.stepConfig s (fun x => X.getD (x - 1) .star))^[k]
          ⟨1, TM.qInit, fun _ => TM.blank, fun _ => .star⟩)) :
    TM.Encodes X s
      ((TM.stepConfig s (fun x => X.getD (x - 1) .star))^[t]
        ⟨1, TM.qInit, fun _ => TM.blank, fun _ => .star⟩)
      (fun x => TM.toComputingMedium.compTraj X s x (t + 1)) := by
  induction t with
  | zero => simpa using TM.encodes_tick_one hs hX
  | succ n ih =>
    have hprev := ih (fun k hk => hsafe k (by omega))
    have hstep := TM.encodes_step hX hprev (hsafe n (by omega))
    rw [Function.iterate_succ_apply']
    have hfun : (fun x : ℤ => TM.toComputingMedium.compTraj X s x (n + 1 + 1)) =
        stepZ TM.toComputingMedium.Tr
          (fun y : ℤ => TM.toComputingMedium.compTraj X s y (n + 1)) := by
      funext x
      exact evolveZ_succ TM.toComputingMedium.Tr (TM.toComputingMedium.compInit X s) x (n + 1)
    rw [hfun]
    exact hstep

end TapeMachine

end Gacs.Sec09
