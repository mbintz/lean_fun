import Gacs.Sec09.Interp.EngineExactness

/-!
# Theorem 9.2 infrastructure, part 4: the `MacroCA` framework

A generic finite-alphabet radius-1 orchestrator (`MacroSpec`, `MacroCA.toMedium`) with execution
lemmas for sweeps and waves (`exec_sweepR`, `exec_sweepL`, `exec_wave`) and the output lemma
`compResult_of_ready`.

The original file stopped here. Still missing for Theorem 9.2: the bytecode compiler
(`encodeProgram`), the concrete interpreter medium (`ruleInterprMedium`), and `theorem_9_2`.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleInterpreter.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04

/-! ## Section 4: Generic `MacroCA` Framework, Bytecode Compiler, & Concrete `ruleInterprMedium` -/

/-! ### 4.1 Generic Finite-Alphabet Radius-1 `MacroCA` Orchestrator -/

/-- Specification of a concrete radius-1 1D macro-orchestrated cellular automaton whose
controller at cell `0` sequentially dispatches verified `sweepR`, `sweepL`, and `wave`
micro-operations across `[1, W]` between `#` walls at `0` and `W + 1`. -/
structure MacroSpec where
  Reg   : Type
  Ctrl  : Type
  ROp   : Type
  LOp   : Type
  WOp   : Type
  WCell : Type
  [finReg   : Fintype Reg]
  [finCtrl  : Fintype Ctrl]
  [finROp   : Fintype ROp]
  [finLOp   : Fintype LOp]
  [finWOp   : Fintype WOp]
  [finWCell : Fintype WCell]
  [decReg   : DecidableEq Reg]
  [decCtrl  : DecidableEq Ctrl]
  [decROp   : DecidableEq ROp]
  [decLOp   : DecidableEq LOp]
  [decWOp   : DecidableEq WOp]
  [decWCell : DecidableEq WCell]
  initReg   : StdSym → Reg
  ctrl0     : Ctrl
  rStep     : ROp → Reg → Bool → Reg × Bool
  lStep     : LOp → Reg → Bool → Reg × Bool
  wInit     : WOp → Reg → WCell
  wStep     : WOp → Option WCell → WCell → Option WCell → WCell
  wIsDone   : WOp → WCell → Bool
  wCommit   : WOp → Reg → WCell → Reg
  /-- Output symbol written to `out` when a cell commits on `rCommitOut = true` (always `.zero`/`.one`!). -/
  rWritesOut : ROp → Bool
  outOfReg   : Reg → Bool
  /-- Next macro command issued by cell `0` in controller state `c`. -/
  dispatch  : Ctrl → Sum (ROp × Bool × Ctrl × Ctrl)
                    (Sum (LOp × Bool × Ctrl × Ctrl)
                    (Sum (WOp × Ctrl) Unit))

attribute [instance] MacroSpec.finReg MacroSpec.finCtrl MacroSpec.finROp MacroSpec.finLOp
  MacroSpec.finWOp MacroSpec.finWCell MacroSpec.decReg MacroSpec.decCtrl MacroSpec.decROp
  MacroSpec.decLOp MacroSpec.decWOp MacroSpec.decWCell

/-- Engine state of a cell in `MacroCA S`. -/
inductive MacroEng (S : MacroSpec) : Type
  | boot   : MacroEng S
  | idle   : MacroEng S
  | disp   : MacroEng S
  | swR    : S.ROp → Option Bool → Option Bool → MacroEng S
  | swL    : S.LOp → Bool → Option Bool → MacroEng S
  | wav    : S.WOp → WaveCell S.WCell → MacroEng S
  | halted : MacroEng S

/-- Cell state of the concrete finite-alphabet radius-1 computing medium `MacroCA S`. -/
structure MacroCell (S : MacroSpec) where
  inp  : StdSym
  out  : StdSym
  reg  : S.Reg
  ctrl : S.Ctrl
  eng  : MacroEng S

/-- Concrete `Fintype` instance for `MacroEng S` (using `S`'s finite component types). -/
instance instFintypeMacroEng (S : MacroSpec) : Fintype (MacroEng S) := by
  let e : MacroEng S ≃
      Unit ⊕ Unit ⊕ Unit ⊕ (S.ROp × Option Bool × Option Bool) ⊕
      (S.LOp × Bool × Option Bool) ⊕ (S.WOp × WaveCell S.WCell) ⊕ Unit :=
    { toFun := fun
        | .boot => .inl ()
        | .idle => .inr (.inl ())
        | .disp => .inr (.inr (.inl ()))
        | .swR op f b => .inr (.inr (.inr (.inl (op, f, b))))
        | .swL op g b => .inr (.inr (.inr (.inr (.inl (op, g, b)))))
        | .wav op w => .inr (.inr (.inr (.inr (.inr (.inl (op, w))))))
        | .halted => .inr (.inr (.inr (.inr (.inr (.inr ())))))
      invFun := fun
        | .inl () => .boot
        | .inr (.inl ()) => .idle
        | .inr (.inr (.inl ())) => .disp
        | .inr (.inr (.inr (.inl (op, f, b)))) => .swR op f b
        | .inr (.inr (.inr (.inr (.inl (op, g, b))))) => .swL op g b
        | .inr (.inr (.inr (.inr (.inr (.inl (op, w)))))) => .wav op w
        | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .halted
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨op, f, b⟩ | ⟨op, g, b⟩ | ⟨op, w⟩ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

instance instFintypeMacroCell (S : MacroSpec) : Fintype (MacroCell S) := by
  let e : MacroCell S ≃ StdSym × StdSym × S.Reg × S.Ctrl × MacroEng S :=
    { toFun := fun c => (c.inp, c.out, c.reg, c.ctrl, c.eng)
      invFun := fun (i, o, r, ct, eg) => ⟨i, o, r, ct, eg⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

namespace MacroCA

/-- Helper: write output symbol monotonically (only if `out == .star`). -/
def writeOutMono (S : MacroSpec) (curOut : StdSym) (r : S.Reg) (doWrite : Bool) : StdSym :=
  if doWrite && curOut == .star then boolToSym (S.outOfReg r) else curOut

/-- Shared quiet-cell reaction to incoming `swR`/`swL`/`wav` signals from neighbors. -/
def stepQuiet (S : MacroSpec) (L C R : MacroCell S) : MacroCell S :=
  let leftWall  : Bool := L.inp == .hash
  let rightWall : Bool := R.inp == .hash
  let fromL_swR : Option (S.ROp × Bool) :=
    if leftWall then none
    else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none
  let fromR_swR : Option (S.ROp × Bool) :=
    if rightWall then none
    else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none
  let fromL_swL : Option S.LOp :=
    if leftWall then none
    else match L.eng with | .swL op true _ => some op | _ => none
  let fromR_swL : Option (S.LOp × Bool) :=
    if rightWall then none
    else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none
  let fromL_wav : Option (S.WOp × WaveCell S.WCell) :=
    if leftWall then none
    else match L.eng with
      | .wav op wL => if wL.mode == .active false then some (op, wL) else none
      | _ => none
  match fromL_swR with
  | some (op, c) =>
      let (r', c') := S.rStep op C.reg c
      let out' := writeOutMono S C.out r' (S.rWritesOut op)
      let eng' : MacroEng S :=
        if rightWall then .swR op none (some c') else .swR op (some c') none
      { C with reg := r', out := out', eng := eng' }
  | none =>
    match fromR_swR with
    | some (op, cW) => { C with eng := .swR op none (some cW) }
    | none =>
      match fromL_swL with
      | some op =>
          if rightWall then
            let (r', c') := S.lStep op C.reg false
            { C with reg := r', eng := .swL op false (some c') }
          else
            { C with eng := .swL op true none }
      | none =>
        match fromR_swL with
        | some (op, c) =>
            let (r', c') := S.lStep op C.reg c
            { C with reg := r', eng := .swL op false (some c') }
        | none =>
          match fromL_wav with
          | some (op, wL) =>
              let x := S.wInit op C.reg
              let optR : Option (WaveCell S.WCell) :=
                if rightWall then none
                else let xr := S.wInit op R.reg; some { mode := .idle, cur := xr, prev := xr }
              let wc' := waveLocalStep (S.wStep op) (S.wIsDone op) (some wL)
                { mode := .idle, cur := x, prev := x } optR
              { C with eng := .wav op wc' }
          | none => C

/-- Concrete radius-1 transition function of `MacroCA S`. -/
def step (S : MacroSpec) (L C R : MacroCell S) : MacroCell S :=
  if C.inp == .hash then C
  else
    let leftWall  : Bool := L.inp == .hash
    let rightWall : Bool := R.inp == .hash
    match C.eng with
    | .halted => C
    | .disp =>
        match S.dispatch C.ctrl with
        | .inl (op, c0, _, _) =>
            let (r', c') := S.rStep op C.reg c0
            let out' := writeOutMono S C.out r' (S.rWritesOut op)
            let eng' : MacroEng S :=
              if rightWall then .swR op none (some c') else .swR op (some c') none
            { C with reg := r', out := out', eng := eng' }
        | .inr (.inl (op, _, _, _)) =>
            { C with eng := .swL op true none }
        | .inr (.inr (.inl (op, _))) =>
            let w0 : S.WCell := S.wInit op C.reg
            { C with eng := .wav op { mode := .active false, cur := w0, prev := w0 } }
        | .inr (.inr (.inr ())) =>
            { C with eng := .halted }
    | .swR op _ back =>
        match back with
        | some cW =>
            if leftWall then
              let nextC := match S.dispatch C.ctrl with
                | .inl (_, _, nF, nT) => if cW then nT else nF
                | _ => C.ctrl
              { C with ctrl := nextC, eng := .disp }
            else
              { C with eng := .idle }
        | none =>
            let incFwd : Option Bool :=
              if leftWall then none
              else match L.eng with | .swR _ f _ => f | _ => none
            let incBack : Option Bool :=
              if rightWall then none
              else match R.eng with | .swR _ _ b => b | _ => none
            match incFwd with
            | some c =>
                let (r', c') := S.rStep op C.reg c
                let out' := writeOutMono S C.out r' (S.rWritesOut op)
                let eng' : MacroEng S :=
                  if rightWall then .swR op none (some c') else .swR op (some c') none
                { C with reg := r', out := out', eng := eng' }
            | none =>
                match incBack with
                | some cW => { C with eng := .swR op none (some cW) }
                | none    => { C with eng := .idle }
    | .swL op _ back =>
        match back with
        | some cW =>
            if leftWall then
              let nextC := match S.dispatch C.ctrl with
                | .inr (.inl (_, _, nF, nT)) => if cW then nT else nF
                | _ => C.ctrl
              { C with ctrl := nextC, eng := .disp }
            else
              { C with eng := .idle }
        | none =>
            let incGo : Bool :=
              if leftWall then false
              else match L.eng with | .swL _ g _ => g | _ => false
            let incBack : Option Bool :=
              if rightWall then none
              else match R.eng with | .swL _ _ b => b | _ => none
            if incGo then
              if rightWall then
                let (r', c') := S.lStep op C.reg false
                { C with reg := r', eng := .swL op false (some c') }
              else
                { C with eng := .swL op true none }
            else
              match incBack with
              | some c =>
                  let (r', c') := S.lStep op C.reg c
                  { C with reg := r', eng := .swL op false (some c') }
              | none => { C with eng := .idle }
    | .wav op wc =>
        if wc.mode == .doneBack then
          let r' := S.wCommit op C.reg wc.cur
          if leftWall then
            let nextC := match S.dispatch C.ctrl with
              | .inr (.inr (.inl (_, nextC))) => nextC
              | _ => C.ctrl
            { C with reg := r', ctrl := nextC, eng := .disp }
          else
            { C with reg := r', eng := .idle }
        else
          let optL : Option (WaveCell S.WCell) :=
            if leftWall then none
            else match L.eng with
              | .wav _ wL => some wL
              | _ => let x := S.wInit op L.reg; some { mode := .idle, cur := x, prev := x }
          let optR : Option (WaveCell S.WCell) :=
            if rightWall then none
            else match R.eng with
              | .wav _ wR => some wR
              | _ => let x := S.wInit op R.reg; some { mode := .idle, cur := x, prev := x }
          let wc' := waveLocalStep (S.wStep op) (S.wIsDone op) optL wc optR
          { C with eng := .wav op wc' }
    | .boot =>
        if leftWall then { C with eng := .disp }
        else stepQuiet S L C R
    | .idle =>
        stepQuiet S L C R

private lemma stepQuiet_input (S : MacroSpec) (L C R : MacroCell S) :
    (stepQuiet S L C R).inp = C.inp := by
  unfold stepQuiet
  dsimp only
  cases (if (L.inp == .hash) = true then none else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none) with
  | some p => rfl
  | none =>
    cases (if (R.inp == .hash) = true then none else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none) with
    | some p => rfl
    | none =>
      cases (if (L.inp == .hash) = true then none else match L.eng with | .swL op true _ => some op | _ => none) with
      | some op => split_ifs <;> rfl
      | none =>
        cases (if (R.inp == .hash) = true then none else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none) with
        | some p => rfl
        | none =>
          cases (if (L.inp == .hash) = true then none else match L.eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) <;> rfl

private lemma stepQuiet_output_mono (S : MacroSpec) (L C R : MacroCell S) (hne : C.out ≠ .star) :
    (stepQuiet S L C R).out = C.out := by
  have hwo : ∀ r b, writeOutMono S C.out r b = C.out := fun r b => by
    unfold writeOutMono
    have hst : (C.out == .star) = false := by cases h : C.out <;> simp_all
    simp [hst]
  unfold stepQuiet
  dsimp only
  cases (if (L.inp == .hash) = true then none else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none) with
  | some p => simp [hwo]
  | none =>
    cases (if (R.inp == .hash) = true then none else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none) with
    | some p => rfl
    | none =>
      cases (if (L.inp == .hash) = true then none else match L.eng with | .swL op true _ => some op | _ => none) with
      | some op => split_ifs <;> rfl
      | none =>
        cases (if (R.inp == .hash) = true then none else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none) with
        | some p => rfl
        | none =>
          cases (if (L.inp == .hash) = true then none else match L.eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) <;> rfl

/-- Concrete `ComputingMedium (MacroCell S)` satisfying ALL 4 `StandardComputingTr` axioms! -/
def toMedium (S : MacroSpec) : ComputingMedium (MacroCell S) where
  Tr := fun (L, C, R) => step S L C R
  input  := MacroCell.inp
  output := MacroCell.out
  allStar := { inp := .star, out := .star, reg := S.initReg .star, ctrl := S.ctrl0, eng := .boot }
  allStar_input := rfl
  allStar_output := rfl
  initCell := fun a => { inp := a, out := .star, reg := S.initReg a, ctrl := S.ctrl0, eng := .boot }
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl
  input_preserved := fun ⟨L, C, R⟩ => by
    dsimp only; unfold step
    by_cases hH : (C.inp == .hash) = true
    · simp [hH]
    · simp only [hH, ite_false]
      cases C.eng with
      | halted => rfl
      | disp =>
        cases S.dispatch C.ctrl with
        | inl p => rcases p with ⟨op, c0, nF, nT⟩; rfl
        | inr r => rcases r with ⟨op, c0, nF, nT⟩ | ⟨op, nx⟩ | u <;> rfl
      | swR op f b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          cases (if (L.inp == .hash) = true then none else match L.eng with | .swR _ f _ => f | _ => none) with
          | some c => rfl
          | none =>
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swR _ _ b => b | _ => none) <;> rfl
      | swL op g b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          by_cases hgo : (if (L.inp == .hash) = true then false else match L.eng with | .swL _ g _ => g | _ => false) = true
          · simp only [hgo, ite_true]; split_ifs <;> rfl
          · simp only [hgo, ite_false]
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swL _ _ b => b | _ => none) <;> rfl
      | wav op wc =>
        dsimp only
        by_cases hdb : (wc.mode == .doneBack) = true
        · simp only [hdb, ite_true]; split_ifs <;> rfl
        · simp only [hdb, ite_false]; rfl
      | boot =>
        dsimp only
        by_cases hL : (L.inp == .hash) = true
        · simp [hL]
        · simp only [hL, ite_false]; exact stepQuiet_input S L C R
      | idle => exact stepQuiet_input S L C R
  output_mono := fun ⟨L, C, R⟩ hne => by
    dsimp only at hne ⊢
    have hwo : ∀ r b, writeOutMono S C.out r b = C.out := fun r b => by
      unfold writeOutMono
      have hst : (C.out == .star) = false := by cases h : C.out <;> simp_all
      simp [hst]
    unfold step
    by_cases hH : (C.inp == .hash) = true
    · simp [hH]
    · simp only [hH, ite_false]
      cases C.eng with
      | halted => rfl
      | disp =>
        cases S.dispatch C.ctrl with
        | inl p => rcases p with ⟨op, c0, nF, nT⟩; simp [hwo]
        | inr r => rcases r with ⟨op, c0, nF, nT⟩ | ⟨op, nx⟩ | u <;> rfl
      | swR op f b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          cases (if (L.inp == .hash) = true then none else match L.eng with | .swR _ f _ => f | _ => none) with
          | some c => simp [hwo]
          | none =>
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swR _ _ b => b | _ => none) <;> rfl
      | swL op g b =>
        cases b with
        | some cW => split_ifs <;> rfl
        | none =>
          dsimp only
          by_cases hgo : (if (L.inp == .hash) = true then false else match L.eng with | .swL _ g _ => g | _ => false) = true
          · simp only [hgo, ite_true]; split_ifs <;> rfl
          · simp only [hgo, ite_false]
            cases (if (R.inp == .hash) = true then none else match R.eng with | .swL _ _ b => b | _ => none) <;> rfl
      | wav op wc =>
        dsimp only
        by_cases hdb : (wc.mode == .doneBack) = true
        · simp only [hdb, ite_true]; split_ifs <;> rfl
        · simp only [hdb, ite_false]; rfl
      | boot =>
        dsimp only
        by_cases hL : (L.inp == .hash) = true
        · simp [hL]
        · simp only [hL, ite_false]; exact stepQuiet_output_mono S L C R hne
      | idle => exact stepQuiet_output_mono S L C R hne
  quiescent_hash := fun ⟨L, C, R⟩ hC => by
    dsimp only at hC ⊢
    unfold step; simp [hC]
  quiescent_star := by
    change step S _ _ _ = _
    simp [step, stepQuiet]

/-- Synchronized ready state of `MacroCA S` at tick `t` on interior `[1, W]` between `#` walls `0` and `W + 1`:
every interior cell `i : Fin W` has `inp = X.getD i.1 .star ≠ .hash`, `reg = regs i`, `out = outs i`,
`ctrl = if i.1 = 0 then ctrl else S.ctrl0`, and `eng = .disp` at `i = 0`, `.idle` or `.boot` at `i > 0`! -/
def ReadyAt (S : MacroSpec) {W : ℕ} (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl) : Prop :=
  ∀ i : Fin W,
    let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t
    c.inp ≠ .hash ∧
    c.reg = regs i ∧
    c.out = outs i ∧
    (i.1 = 0 → c.ctrl = ctrl ∧ c.eng = .disp) ∧
    (0 < i.1 → c.eng = .idle ∨ c.eng = .boot)

private lemma beq_hash_false {a : StdSym} (h : a ≠ .hash) : (a == .hash) = false := by
  cases a <;> simp_all

private lemma beq_doneBack_false {m : WaveMode} (h : m ≠ .doneBack) : (m == .doneBack) = false := by
  cases m <;> simp_all

/-- Helper: `#` wall at `x = 0` and `x = W + 1` stays `#` for all ticks `t`. -/
lemma wall_left (S : MacroSpec) (X : List StdSym) (W t : ℕ) :
    ((toMedium S).compTraj X (W + 1) 0 t).inp = .hash := by
  have h := (toMedium S).compTraj_wall_left X (W + 1) t
  rw [h]; rfl

lemma wall_right (S : MacroSpec) (X : List StdSym) (W t : ℕ) :
    ((toMedium S).compTraj X (W + 1) ((W + 1 : ℕ) : ℤ) t).inp = .hash := by
  have h := (toMedium S).compTraj_wall_right X (W + 1) t
  rw [h]; rfl

/-- **Generic Boot Lemma (`MacroCA.boot_ready`):**
From `compInit X (W + 1)` (`1 ≤ W`, `∀ a ∈ X, a ≠ .hash`), at tick `t = 1` the CA is in
`ReadyAt S X 1 (fun i => S.initReg (X.getD i.1 .star)) (fun _ => .star) S.ctrl0`! -/
theorem boot_ready (S : MacroSpec) {W : ℕ} (hW : 1 ≤ W) (X : List StdSym)
    (hnoH : ∀ a ∈ X, a ≠ .hash) :
    ReadyAt S (W := W) X 1 (fun i => S.initReg (X.getD i.1 .star)) (fun _ => .star) S.ctrl0 := by
  have hXne : ∀ k : ℕ, X.getD k .star ≠ .hash := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < X.length
    · rw [List.getElem?_eq_getElem hk]; exact hnoH _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; decide
  intro i
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) 1 =
      step S ((toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 - 1))
             ((toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1))
             ((toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 + 1)) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) 0
  have hC : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1) =
      (toMedium S).initCell (X.getD i.1 .star) := by
    have h := (toMedium S).compInit_interior X (s := W + 1) (x := (i.1 : ℤ) + 1) (by omega) (by omega)
    simpa using h
  have hCne : (X.getD i.1 .star == .hash) = false := beq_hash_false (hXne i.1)
  dsimp only
  rw [hstep, hC]
  by_cases hi0 : i.1 = 0
  · have hL : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 - 1) = (toMedium S).hashCell := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact (toMedium S).compInit_zero X (W + 1)
    rw [hL]
    dsimp only [toMedium, ComputingMedium.hashCell, step]
    simp only [hCne, ite_false, beq_self_eq_true, ite_true]
    exact ⟨hXne i.1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  · have hL : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 - 1) =
        (toMedium S).initCell (X.getD (i.1 - 1) .star) := by
      have h := (toMedium S).compInit_interior X (s := W + 1) (x := (i.1 : ℤ) + 1 - 1) (by omega) (by omega)
      have hnat : ((i.1 : ℤ) + 1 - 1 - 1).toNat = i.1 - 1 := by omega
      rwa [hnat] at h
    have hLne : (X.getD (i.1 - 1) .star == .hash) = false := by
      have := hXne (i.1 - 1); cases h : X.getD (i.1 - 1) .star <;> simp_all
    rw [hL]
    by_cases hiR : i.1 + 1 < W
    · have hR : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 + 1) =
          (toMedium S).initCell (X.getD (i.1 + 1) .star) := by
        have h := (toMedium S).compInit_interior X (s := W + 1) (x := (i.1 : ℤ) + 1 + 1) (by omega) (by omega)
        have hnat : ((i.1 : ℤ) + 1 + 1 - 1).toNat = i.1 + 1 := by omega
        rwa [hnat] at h
      rw [hR]
      dsimp only [toMedium, step, stepQuiet]
      simp only [hCne, hLne, ite_false]
      have hRne : (X.getD (i.1 + 1) .star == .hash) = false := by
        have := hXne (i.1 + 1); cases h : X.getD (i.1 + 1) .star <;> simp_all
      simp only [hRne, ite_false]
      exact ⟨hXne i.1, rfl, rfl, fun h => absurd h hi0, fun _ => Or.inr rfl⟩
    · have hR : (toMedium S).compInit X (W + 1) ((i.1 : ℤ) + 1 + 1) = (toMedium S).hashCell := by
        have : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [this]; exact (toMedium S).compInit_s X (W + 1)
      rw [hR]
      dsimp only [toMedium, ComputingMedium.hashCell, step, stepQuiet]
      simp only [hCne, hLne, beq_self_eq_true, ite_true, ite_false]
      exact ⟨hXne i.1, rfl, rfl, fun h => absurd h hi0, fun _ => Or.inr rfl⟩

private def nextSwRCell (S : MacroSpec) (C : MacroCell S) (op : S.ROp)
    (incF incB : Option Bool) (rwB : Bool) : MacroCell S :=
  match incF with
  | some c =>
      let (r', c') := S.rStep op C.reg c
      let out' := writeOutMono S C.out r' (S.rWritesOut op)
      let eng' : MacroEng S := if rwB then .swR op none (some c') else .swR op (some c') none
      { C with reg := r', out := out', eng := eng' }
  | none =>
      match incB with
      | some cW => { C with eng := .swR op none (some cW) }
      | none    => { C with eng := if C.eng matches .swR _ _ _ then .idle else C.eng }

private def nextSwLCell (S : MacroSpec) (C : MacroCell S) (op : S.LOp)
    (incGo : Bool) (incB : Option Bool) (rwB : Bool) : MacroCell S :=
  if incGo then
    if rwB then
      let (r', c') := S.lStep op C.reg false
      { C with reg := r', eng := .swL op false (some c') }
    else { C with eng := .swL op true none }
  else
    match incB with
    | some c =>
        let (r', c') := S.lStep op C.reg c
        { C with reg := r', eng := .swL op false (some c') }
    | none => { C with eng := if C.eng matches .swL _ _ _ then .idle else C.eng }

/-- Standalone 1-cell transition lemma for `step` during a rightward sweep when `back = none`. -/
private lemma step_swR_back_none (S : MacroSpec) (L C R : MacroCell S) (op : S.ROp)
    (incF incB : Option Bool) (rwB : Bool)
    (hCne : (C.inp == .hash) = false)
    (hRw : (R.inp == .hash) = rwB)
    (hCeng : (∃ f, C.eng = .swR op f none) ∨ C.eng = .idle ∨ (C.eng = .boot ∧ (L.inp == .hash) = false))
    (hLfwd : (if (L.inp == .hash) = true then none else match L.eng with | .swR op' (some c) _ => some (op', c) | _ => none) = incF.map (fun c => (op, c)))
    (hLfwdO : (if (L.inp == .hash) = true then none else match L.eng with | .swR _ f _ => f | _ => none) = incF)
    (hRbk : (if (R.inp == .hash) = true then none else match R.eng with | .swR op' _ (some c) => some (op', c) | _ => none) = incB.map (fun c => (op, c)))
    (hRbkO : (if (R.inp == .hash) = true then none else match R.eng with | .swR _ _ b => b | _ => none) = incB)
    (hNoL1 : (if (L.inp == .hash) = true then none else match L.eng with | .swL op true _ => some op | _ => none) = none)
    (hNoL2 : (if (L.inp == .hash) = true then none else match L.eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none)
    (hNoR : (if (R.inp == .hash) = true then none else match R.eng with | .swL op _ (some c) => some (op, c) | _ => none) = none) :
    step S L C R = nextSwRCell S C op incF incB rwB := by
  unfold step nextSwRCell; simp only [hCne, Bool.false_eq_true, ite_false]
  rcases hCeng with ⟨f, h⟩ | h | ⟨h, hLne⟩
  · rw [h]; dsimp only
    simp only [hLfwdO, hRbkO]; simp only [hRw]
    cases incF <;> cases incB <;> rfl
  · rw [h]; unfold stepQuiet; dsimp only
    simp only [hLfwd, hRbk, hNoL1, hNoL2, hNoR]; simp only [hRw]
    cases incF with
    | some c => rfl
    | none =>
      cases incB with
      | some cW => rfl
      | none => cases C; dsimp only at h ⊢; subst h; rfl
  · rw [h]; simp only [hLne, Bool.false_eq_true, ite_false]
    unfold stepQuiet; dsimp only
    simp only [hLfwd, hRbk, hNoL1, hNoL2, hNoR]; simp only [hRw]
    cases incF with
    | some c => rfl
    | none =>
      cases incB with
      | some cW => rfl
      | none => cases C; dsimp only at h ⊢; subst h; rfl

/-- Standalone 1-cell transition lemma for `step` during a leftward sweep when `back = none`. -/
private lemma step_swL_back_none (S : MacroSpec) (L C R : MacroCell S) (op : S.LOp)
    (incGo : Bool) (incB : Option Bool) (rwB : Bool)
    (hCne : (C.inp == .hash) = false)
    (hRw : (R.inp == .hash) = rwB)
    (hCeng : (∃ g, C.eng = .swL op g none) ∨ C.eng = .idle ∨ (C.eng = .boot ∧ (L.inp == .hash) = false))
    (hLgoB : (if (L.inp == .hash) = true then false else match L.eng with | .swL _ g _ => g | _ => false) = incGo)
    (hLgoO : (if (L.inp == .hash) = true then none else match L.eng with | .swL op' true _ => some op' | _ => none) = if incGo then some op else none)
    (hRbkO : (if (R.inp == .hash) = true then none else match R.eng with | .swL _ _ b => b | _ => none) = incB)
    (hRbkM : (if (R.inp == .hash) = true then none else match R.eng with | .swL op' _ (some c) => some (op', c) | _ => none) = incB.map (fun c => (op, c)))
    (hNoL1 : (if (L.inp == .hash) = true then none else match L.eng with | .swR op (some c) _ => some (op, c) | _ => none) = none)
    (hNoL2 : (if (L.inp == .hash) = true then none else match L.eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none)
    (hNoR : (if (R.inp == .hash) = true then none else match R.eng with | .swR op _ (some c) => some (op, c) | _ => none) = none) :
    step S L C R = nextSwLCell S C op incGo incB rwB := by
  unfold step nextSwLCell; simp only [hCne, Bool.false_eq_true, ite_false]
  rcases hCeng with ⟨g, h⟩ | h | ⟨h, hLne⟩
  · rw [h]; dsimp only
    simp only [hLgoB, hRbkO]; simp only [hRw]
    cases incGo <;> cases incB <;> rfl
  · rw [h]; unfold stepQuiet; dsimp only
    simp only [hNoL1, hNoL2, hNoR, hLgoO, hRbkM]; simp only [hRw]
    cases incGo with
    | true => rfl
    | false =>
      cases incB with
      | some c => rfl
      | none => cases C; dsimp only at h ⊢; subst h; rfl
  · rw [h]; simp only [hLne, Bool.false_eq_true, ite_false]
    unfold stepQuiet; dsimp only
    simp only [hNoL1, hNoL2, hNoR, hLgoO, hRbkM]; simp only [hRw]
    cases incGo with
    | true => rfl
    | false =>
      cases incB with
      | some c => rfl
      | none => cases C; dsimp only at h ⊢; subst h; rfl

private def sweepRNext {R C : Type*} (f : R → C → R × C) (reg : R) (hasR : Bool)
    (fOpt bOpt : Option C) : SweepRCell R C :=
  match fOpt with
  | some c =>
      let (r', c') := f reg c
      if hasR then { reg := r', fwd := some c', back := none }
      else { reg := r', fwd := none, back := some c' }
  | none => { reg := reg, fwd := none, back := bOpt }

private def sweepLNext {R C : Type*} (f : R → C → R × C) (c0 : C) (reg : R) (hasR : Bool)
    (gVal : Bool) (bOpt : Option C) : SweepLCell R C :=
  if gVal then
    if hasR then { reg := reg, goR := true, back := none }
    else let (r', c') := f reg c0; { reg := r', goR := false, back := some c' }
  else
    match bOpt with
    | some c => let (r', c') := f reg c; { reg := r', goR := false, back := some c' }
    | none => { reg := reg, goR := false, back := none }

private lemma sweepRStep_eq_next {R C : Type*} (f : R → C → R × C)
    (L : Option (SweepRCell R C)) (M : SweepRCell R C) (Rnb : Option (SweepRCell R C)) :
    (L.bind SweepRCell.fwd ≠ none → Rnb.isSome = true → Rnb.bind SweepRCell.back = none) →
    sweepRStep f L M Rnb =
      sweepRNext f M.reg Rnb.isSome (L.bind SweepRCell.fwd) (Rnb.bind SweepRCell.back) := by
  intro hnb
  unfold sweepRStep sweepRNext; dsimp only
  cases hf : L.bind SweepRCell.fwd with
  | none => rfl
  | some c =>
    cases hR : Rnb with
    | none => rfl
    | some r =>
      have h0 : (some r).bind SweepRCell.back = none := by
        rw [← hR]; exact hnb (by simp [hf]) (by simp [hR])
      dsimp only
      rw [h0]; rfl

private lemma sweepLStep_eq_next {R C : Type*} (f : R → C → R × C) (c0 : C)
    (L : Option (SweepLCell R C)) (M : SweepLCell R C) (Rnb : Option (SweepLCell R C)) :
    sweepLStep f c0 L M Rnb =
      sweepLNext f c0 M.reg Rnb.isSome
        ((L.map SweepLCell.goR).getD false) (Rnb.bind SweepLCell.back) := by
  unfold sweepLStep sweepLNext; dsimp only
  cases L with
  | none => cases Rnb.bind SweepLCell.back <;> rfl
  | some cL =>
    cases cL with
    | mk _ g _ =>
      cases g with
      | true => cases Rnb <;> rfl
      | false => cases Rnb.bind SweepLCell.back <;> rfl

set_option maxHeartbeats 400000 in
/-- **Generic `sweepR` Lifting Lemma (`MacroCA.exec_sweepR`):**
From `ReadyAt S X t regs outs ctrl` (`2 ≤ W`), when `S.dispatch ctrl = .inl (op, c0, nF, nT)`,
after **EXACTLY `2 * W` ticks**, the tape is in `ReadyAt` with updated `regs' = (sweepFoldR (S.rStep op) c0 regs).1`,
`ctrl' = if (sweepFoldR ...).2 then nT else nF`, and monotonically updated `outs'`! -/
theorem exec_sweepR (S : MacroSpec) {W : ℕ} (hW : 2 ≤ W) (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl)
    (op : S.ROp) (c0 : Bool) (nF nT : S.Ctrl)
    (hR : ReadyAt S X t regs outs ctrl)
    (hD : S.dispatch ctrl = .inl (op, c0, nF, nT)) :
    let res := sweepFoldR (S.rStep op) c0 regs
    let outs' : Fin W → StdSym := fun i => writeOutMono S (outs i) (res.1 i) (S.rWritesOut op)
    ReadyAt S X (t + 2 * W) res.1 outs' (if res.2 then nT else nF) := by
  intro res outs'
  -- Step 1: Track exact cell state at `t + 1 + k` for `0 ≤ k ≤ 2 * W - 2` using `sweepRExact`!
  have hmid : ∀ k ≤ 2 * W - 2, ∀ i : Fin W,
      let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
      let sw := sweepRExact (S.rStep op) c0 regs k i
      c.inp ≠ .hash ∧
      c.reg = sw.reg ∧
      c.out = (if i.1 ≤ k then outs' i else outs i) ∧
      (i.1 = 0 → c.ctrl = ctrl) ∧
      ((sw.fwd ≠ none ∨ sw.back ≠ none) → c.eng = .swR op sw.fwd sw.back) ∧
      (sw.fwd = none ∧ sw.back = none →
        c.eng = .idle ∨ (0 < i.1 ∧ c.eng = .boot) ∨ c.eng = .swR op none none) := by
    intro k hk
    induction k with
    | zero =>
      intro i
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + 0) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t) := by
        simpa [ComputingMedium.compTraj, toMedium] using evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) t
      rw [hstep]
      obtain ⟨hne, hreg, hout, h0, hgt⟩ := hR i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp <;> simp_all
      by_cases hi0 : i.1 = 0
      · obtain ⟨hct, heng⟩ := h0 hi0
        have hRne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = false := by
          have h1 : (i.1 : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 := by omega
          rw [h1]
          have hne1 := (hR ⟨1, by omega⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((1 : ℕ) : ℤ) + 1) t).inp <;> simp_all
        unfold step
        simp only [hCne, ite_false, heng, hct, hD, hRne, hreg, hout]
        have hsw : sweepRExact (S.rStep op) c0 regs 0 i =
            { reg := (S.rStep op (regs i) c0).1
              fwd := some (S.rStep op (regs i) c0).2
              back := none } := by
          unfold sweepRExact
          have h01 : 0 + 1 < W := by omega
          have hnb : ¬ (0 = 2 * W - 2) := by omega
          have hc0 : sweepCarryR (S.rStep op) c0 regs 0 = c0 := rfl
          have hc1 : sweepCarryR (S.rStep op) c0 regs 1 = (S.rStep op (regs i) c0).2 := by
            rw [sweepCarryR]; simp only [show 0 < W by omega, dite_true, hc0]
            rw [show (⟨0, by omega⟩ : Fin W) = i from Fin.ext hi0.symm]
          simp [hi0, h01, hnb, hc0, hc1]
        rw [hsw]
        have hres_i : res.1 i = (S.rStep op (regs i) c0).1 := by
          change (S.rStep op (regs i) (sweepCarryR (S.rStep op) c0 regs i.1)).1 = _
          rw [hi0]; rfl
        refine ⟨hne, rfl, ?_, fun _ => rfl, fun _ => rfl, fun h => by cases h.1⟩
        simp [hi0, outs', hres_i]
      · have hpos : 0 < i.1 := by omega
        have hsw : sweepRExact (S.rStep op) c0 regs 0 i = { reg := regs i, fwd := none, back := none } := by
          unfold sweepRExact
          have hnotle : ¬ (i.1 ≤ 0) := by omega
          have hnb : ¬ (i.1 = 2 * W - 2) := by omega
          simp [hi0, hnotle, hnb]
        rw [hsw]
        have hqu : (step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t)) =
            (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t := by
          have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = false := by
            have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]; exact beq_hash_false (hR ⟨i.1 - 1, by omega⟩).1
          have hR_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
            by_cases hiR : i.1 + 1 < W
            · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
              rw [h1]
              have hReng := (hR ⟨i.1 + 1, hiR⟩).2.2.2.2 (by dsimp only; omega)
              dsimp only at hReng
              rcases hReng with h | h <;> rw [h] <;> exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
            · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
              rw [h1, wall_right S X W t]; simp
          have hL_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swL op true _ => some op | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
            have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]
            by_cases hm : i.1 - 1 = 0
            · have hLeng := ((hR ⟨i.1 - 1, by omega⟩).2.2.2.1 hm).2
              dsimp only at hLeng; rw [hLeng]
              exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
            · have hLeng := (hR ⟨i.1 - 1, by omega⟩).2.2.2.2 (by dsimp only; omega)
              dsimp only at hLeng
              rcases hLeng with h | h <;> rw [h] <;> exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          unfold step
          simp only [hCne, Bool.false_eq_true, ite_false]
          rcases hgt hpos with h | h <;> rw [h]
          · unfold stepQuiet; simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          · simp only [hLne, Bool.false_eq_true, ite_false]; unfold stepQuiet
            simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
        rw [hqu]
        refine ⟨hne, hreg, by simp [show ¬ (i.1 ≤ 0) by omega, hout], fun h => absurd h hi0,
          fun h => by rcases h with h | h <;> exact absurd rfl h,
          fun _ => by rcases hgt hpos with h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨hpos, h⟩)⟩
    | succ k ih =>
      intro i
      have ih' := ih (by omega)
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (k + 1)) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)) := by
        have ht' : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
        rw [ht']
        simpa [ComputingMedium.compTraj, toMedium] using
          evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + k)
      rw [hstep]
      obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := ih' i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
      have hback0_none : i.1 = 0 → (sweepRExact (S.rStep op) c0 regs k i).back = none := by
        intro hi0; unfold sweepRExact; simp [show ¬ (i.1 + k = 2 * W - 2) by omega]
      have hsw_step : sweepRExact (S.rStep op) c0 regs (k + 1) i =
          syncStep (sweepRStep (S.rStep op)) (sweepRExact (S.rStep op) c0 regs k) i := by
        have h1 := sweepR_exact (S.rStep op) hW c0 regs (k + 1)
        have h2 := sweepR_exact (S.rStep op) hW c0 regs k
        rw [← h1, syncRun_succ, h2]
      have hL_fwd : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swR op' (some c) _ => some (op', c) | _ => none) =
          ((if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind SweepRCell.fwd).map (fun c => (op, c)) := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneL, _, _, _, hactL, hquiL⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hi0, dite_true, hLne, ite_false, Option.bind_some]
          cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd with
          | some c => rw [hactL (Or.inl (by simp [hf])), hf]; rfl
          | none =>
            cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [hactL (Or.inr (by simp [hb])), hf]; rfl
            | none => rcases hquiL ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hL_fwd_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swR _ f _ => f | _ => none) =
          (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind SweepRCell.fwd := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneL, _, _, _, hactL, hquiL⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hi0, dite_true, hLne, ite_false, Option.bind_some]
          cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd with
          | some c => rw [hactL (Or.inl (by simp [hf])), hf]; rfl
          | none =>
            cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [hactL (Or.inr (by simp [hb])), hf]; rfl
            | none => rcases hquiL ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hR_back : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swR op' _ (some c) => some (op', c) | _ => none) =
          ((if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind SweepRCell.back).map (fun c => (op, c)) := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneR, _, _, _, hactR, hquiR⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [hactR (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).fwd with
            | some f => rw [hactR (Or.inl (by simp [hf])), hb]; rfl
            | none => rcases hquiR ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hR_back_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swR _ _ b => b | _ => none) =
          (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind SweepRCell.back := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨hneR, _, _, _, hactR, hquiR⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [hactR (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hf : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).fwd with
            | some f => rw [hactR (Or.inl (by simp [hf])), hb]; rfl
            | none => rcases hquiR ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hno_other_L :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swL op true _ => some op | _ => none) = none ∧
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          by_cases hact : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd ≠ none ∨
              (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact; rcases hq hact with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp
      have hno_other_R :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          by_cases hact : (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).fwd ≠ none ∨
              (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, hiR⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact; rcases hq hact with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp
      have hRwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) =
          decide (¬ (i.1 + 1 < W)) := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1, beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1]; simp [hiR]
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hLwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) =
          decide (i.1 = 0) := by
        by_cases hi0 : i.1 = 0
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1, beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1]; simp [hi0]
      rw [hsw_step]
      unfold syncStep
      dsimp only
      cases hbkC : (sweepRExact (S.rStep op) c0 regs k i).back with
      | some cW =>
        unfold sweepRStep; dsimp only
        have hi_pos : 0 < i.1 := by
          by_contra hc; have h0 : i.1 = 0 := by omega
          rw [hback0_none h0] at hbkC; cases hbkC
        have hsum_k : i.1 + k = 2 * W - 2 := by
          unfold sweepRExact at hbkC; dsimp only at hbkC; split_ifs at hbkC with h; exact h
        have hincF_none : (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind
            SweepRCell.fwd = none := by
          simp only [hi_pos, dite_true, Option.bind_some, sweepRExact]
          split_ifs with h <;> first | omega | rfl
        have hincB_none : (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind
            SweepRCell.back = none := by
          split_ifs with hiR
          · simp only [Option.bind_some, sweepRExact]; split_ifs with h <;> first | omega | rfl
          · rfl
        have hengC := hactC (Or.inr (by simp [hbkC]))
        have hLfalse : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = false := by
          rw [hLwall]; simp [show i.1 ≠ 0 by omega]
        unfold step
        simp only [hCne, Bool.false_eq_true, ite_false, hengC, hbkC, hLfalse, hincF_none, hincB_none]
        have hle1 : i.1 ≤ k := by omega
        have hle2 : i.1 ≤ k + 1 := by omega
        exact ⟨hneC, hregC, by rw [houtC]; simp [hle1, hle2], fun h => absurd h (Nat.ne_of_gt hi_pos),
          fun h => by rcases h with h | h <;> exact absurd rfl h, fun _ => Or.inl trivial⟩
      | none =>
        -- Here `sw(k, i).back = none`! Both `.swR op _ none` and quiet states `.idle`/`.boot` behave identically!
        -- First establish the incoming `incFwd` and `incBack` options:
        set incF := (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none).bind SweepRCell.fwd
        set incB := (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).bind SweepRCell.back
        -- Also note: `incF = some c` implies `i.1 = k + 1` (and `c = sweepCarryR ... (k + 1)`), while `incF = none` implies `i.1 ≠ k + 1`!
        have hincF_iff : ∀ c, incF = some c → i.1 = k + 1 ∧ c = sweepCarryR (S.rStep op) c0 regs i.1 := by
          intro c hc
          dsimp only [incF] at hc
          split_ifs at hc with hi0
          · simp only [Option.bind_some, sweepRExact] at hc
            split_ifs at hc with h
            · cases hc; exact ⟨by omega, congrArg _ (by omega)⟩
          · cases hc
        have hincF_none_iff : incF = none → (i.1 ≤ k ↔ i.1 ≤ k + 1) := by
          intro hn
          constructor
          · intro h; omega
          · intro h; by_contra hc
            have heq : i.1 = k + 1 := by omega
            have hi0 : 0 < i.1 := by omega
            dsimp only [incF] at hn
            simp only [hi0, dite_true, Option.bind_some, sweepRExact] at hn
            have hcond : i.1 - 1 = k ∧ k + 1 < W := ⟨by omega, by omega⟩
            simp [hcond] at hn
        -- Use standalone `step_swR_back_none`!
        have hCeng_cases : (∃ f, ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).eng = .swR op f none) ∨
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).eng = .idle ∨
            (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).eng = .boot ∧
             (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = false) := by
          cases hfC : (sweepRExact (S.rStep op) c0 regs k i).fwd with
          | some f => exact Or.inl ⟨some f, by rw [hactC (Or.inl (by simp [hfC])), hfC, hbkC]⟩
          | none =>
            rcases hquiC ⟨hfC, hbkC⟩ with h | ⟨hpos, h⟩ | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h, by rw [hLwall]; simp [show i.1 ≠ 0 by omega]⟩)
            · exact Or.inl ⟨none, h⟩
        have hstep_eq := step_swR_back_none S _ _ _ op incF incB (decide (¬ (i.1 + 1 < W)))
          hCne hRwall hCeng_cases hL_fwd hL_fwd_opt hR_back hR_back_opt
          hno_other_L.1 hno_other_L.2 hno_other_R
        rw [hstep_eq]
        have hgoal : ∀ (fOpt bOpt : Option Bool), fOpt = incF → bOpt = incB →
            let nextCell : MacroCell S :=
              nextSwRCell S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)) op fOpt bOpt (decide (¬ (i.1 + 1 < W)))
            let sw' : SweepRCell S.Reg Bool :=
              sweepRNext (S.rStep op) (sweepRExact (S.rStep op) c0 regs k i).reg (decide (i.1 + 1 < W)) fOpt bOpt
            nextCell.inp ≠ .hash ∧
            nextCell.reg = sw'.reg ∧
            nextCell.out = (if i.1 ≤ k + 1 then outs' i else outs i) ∧
            (i.1 = 0 → nextCell.ctrl = ctrl) ∧
            ((sw'.fwd ≠ none ∨ sw'.back ≠ none) → nextCell.eng = .swR op sw'.fwd sw'.back) ∧
            ((sw'.fwd = none ∧ sw'.back = none) →
              nextCell.eng = .idle ∨ (0 < i.1 ∧ nextCell.eng = .boot) ∨ nextCell.eng = .swR op none none) := by
          intro fOpt bOpt hfE hbE
          cases fOpt with
          | some c =>
            obtain ⟨hik, hcc⟩ := hincF_iff c hfE.symm
            have hnotle : ¬ (i.1 ≤ k) := by omega
            have hle1 : i.1 ≤ k + 1 := by omega
            have hreg_old : (sweepRExact (S.rStep op) c0 regs k i).reg = regs i := by
              unfold sweepRExact; simp [hnotle]
            have hout_old : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).out = outs i := by
              rw [houtC]; simp [hnotle]
            have hres_i : (S.rStep op (regs i) c).1 = res.1 i := by rw [hcc]; rfl
            dsimp only [nextSwRCell, sweepRNext]
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false]
              exact ⟨hneC, by simp only [hregC], by rw [hregC, hreg_old, hout_old, hres_i]; simp [hle1, outs'],
                hctrlC, fun _ => by simp only [hregC], fun h => by cases h.1⟩
            · simp only [hiR, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true, ite_true, ite_false]
              exact ⟨hneC, by simp only [hregC], by rw [hregC, hreg_old, hout_old, hres_i]; simp [hle1, outs'],
                hctrlC, fun _ => by simp only [hregC], fun h => by cases h.2⟩
          | none =>
            have hle_iff := hincF_none_iff hfE.symm
            cases bOpt with
            | some cW =>
              dsimp only [nextSwRCell, sweepRNext]
              exact ⟨hneC, hregC, by simp only [houtC, hle_iff], hctrlC, fun _ => rfl, fun h => by cases h.2⟩
            | none =>
              dsimp only [nextSwRCell, sweepRNext]
              refine ⟨hneC, hregC, by simp only [houtC, hle_iff], hctrlC,
                fun h => by rcases h with h | h <;> exact absurd rfl h, fun _ => ?_⟩
              cases hfC : (sweepRExact (S.rStep op) c0 regs k i).fwd with
              | some f => rw [hactC (Or.inl (by simp [hfC]))]; exact Or.inl rfl
              | none =>
                rcases hquiC ⟨hfC, hbkC⟩ with h | ⟨hpos, h⟩ | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨hpos, rfl⟩)
                · exact Or.inl rfl
        have hincB_none : incF ≠ none → i.1 + 1 < W → incB = none := by
          intro hf hiR
          have h1 : 0 < i.1 ∧ (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩).fwd ≠ none := by
            by_cases h0 : 0 < i.1
            · refine ⟨h0, ?_⟩; simpa [incF, h0] using hf
            · simp [incF, h0] at hf
          have h2 : i.1 - 1 = k := by
            have := h1.2; dsimp only [sweepRExact] at this
            by_cases hc : i.1 - 1 = k ∧ k + 1 < W
            · exact hc.1
            · simp [hc] at this
          simp only [incB, hiR, dite_true, Option.bind_some]
          unfold sweepRExact; simp [show ¬ (i.1 + 1 + k = 2 * W - 2) by omega]
        have hR_isSome : (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none).isSome =
            decide (i.1 + 1 < W) := by by_cases hiR : i.1 + 1 < W <;> simp [hiR]
        have hsw_eq := sweepRStep_eq_next (S.rStep op)
          (if h : 0 < i.1 then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 - 1, by omega⟩) else none)
          (sweepRExact (S.rStep op) c0 regs k i)
          (if h : i.1 + 1 < W then some (sweepRExact (S.rStep op) c0 regs k ⟨i.1 + 1, h⟩) else none)
          (fun hf hs => hincB_none hf (by rw [hR_isSome] at hs; exact of_decide_eq_true hs))
        rw [hR_isSome] at hsw_eq
        rw [hsw_eq]; exact hgoal incF incB rfl rfl
  -- Step 2: One final tick from `t + 1 + (2 * W - 2) = t + 2 * W - 1` to `t + 2 * W`!
  intro i
  have ht2W : t + 2 * W = (t + 1 + (2 * W - 2)) + 1 := by omega
  rw [ht2W]
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) ((t + 1 + (2 * W - 2)) + 1) =
      step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))
  rw [hstep]
  have hlast := hmid (2 * W - 2) (le_refl _)
  obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := hlast i
  have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).inp == .hash) = false :=
    beq_hash_false hneC
  have hleW : i.1 ≤ 2 * W - 2 := by omega
  have hreg_res : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) i).reg = res.1 i := by
    unfold sweepRExact; simp [hleW]; rfl
  have hout_res : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).out = outs' i := by
    rw [houtC]; simp [hleW]
  by_cases hi0 : i.1 = 0
  · have hsw0 : sweepRExact (S.rStep op) c0 regs (2 * W - 2) i =
        { reg := res.1 i, fwd := none, back := some res.2 } := by
      unfold sweepRExact
      have hnf : ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) := by omega
      have hbk : i.1 + (2 * W - 2) = 2 * W - 2 := by omega
      simp [hleW, hnf, hbk]; exact ⟨rfl, rfl⟩
    have heng0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng =
        .swR op none (some res.2) := by
      have h := hactC (Or.inr (by rw [hsw0]; simp))
      rwa [hsw0] at h
    have hL0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp = .hash := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact wall_left S X W _
    unfold step
    simp only [hCne, Bool.false_eq_true, ite_false, heng0, hL0, beq_self_eq_true, ite_true]
    exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun _ => ⟨by rw [hctrlC hi0, hD], trivial⟩, fun h => by omega⟩
  · have hpos : 0 < i.1 := by omega
    have hsw_none : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) i).fwd = none ∧
        (sweepRExact (S.rStep op) c0 regs (2 * W - 2) i).back = none := by
      unfold sweepRExact; exact ⟨by simp [show ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
        by simp [hi0]⟩
    -- Neither `L` nor `R` sends any token to `i > 0` at `k = 2 * W - 2`!
    have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp == .hash) = false := by
      have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
      rw [h1]
      exact beq_hash_false (hlast ⟨i.1 - 1, by omega⟩).1
    have hL_nofwd : ∀ j : Fin W,
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swR _ f _ => f | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swL op true _ => some op | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
      intro j
      obtain ⟨_, _, _, _, ha, hq⟩ := hlast j
      have hf : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) j).fwd = none := by
        unfold sweepRExact; simp [show ¬ (j.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega]
      cases hb : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) j).back with
      | some c => rw [ha (Or.inr (by simp [hb])), hf]; exact ⟨rfl, rfl, rfl, rfl⟩
      | none => rcases hq ⟨hf, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hR_noback :
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swR _ _ b => b | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
      by_cases hiR : i.1 + 1 < W
      · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
        rw [h1]
        obtain ⟨hneR, _, _, _, _, hq⟩ := hlast ⟨i.1 + 1, hiR⟩
        have hRne := beq_hash_false hneR
        have hfb : (sweepRExact (S.rStep op) c0 regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).fwd = none ∧
            (sweepRExact (S.rStep op) c0 regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).back = none := by
          unfold sweepRExact; exact ⟨by simp [show ¬ (i.1 + 1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
            by simp [show ¬ (i.1 + 1 + (2 * W - 2) = 2 * W - 2) by omega]⟩
        rcases hq hfb with h | ⟨_, h⟩ | h <;> rw [h] <;>
          simp only [hRne, Bool.false_eq_true, ite_false, and_self]
      · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [h1, wall_right S X W _]; simp only [beq_self_eq_true, ite_true, and_self]
    have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
    have hLnf := hL_nofwd ⟨i.1 - 1, by omega⟩
    unfold step
    simp only [hCne, Bool.false_eq_true, ite_false]
    rcases hquiC hsw_none with h | ⟨_, h⟩ | h <;> rw [h]
    · unfold stepQuiet
      simp only [hLne, Bool.false_eq_true, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLnf.2.1, hLnf.2.2.1, hLnf.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun h0 => absurd h0 hi0, fun _ => Or.inl h⟩
    · simp only [hLne, Bool.false_eq_true, ite_false]; unfold stepQuiet
      simp only [hLne, Bool.false_eq_true, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLnf.2.1, hLnf.2.2.1, hLnf.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun h0 => absurd h0 hi0, fun _ => Or.inr h⟩
    · dsimp only
      simp only [hLne, Bool.false_eq_true, ite_false, hR_noback.1]
      rw [hLidx, hLnf.1]
      exact ⟨hneC, by rw [hregC, hreg_res], hout_res, fun h0 => absurd h0 hi0, fun _ => Or.inl rfl⟩

/-- **Generic `sweepL` Lifting Lemma (`MacroCA.exec_sweepL`):**
From `ReadyAt S X t regs outs ctrl` (`2 ≤ W`), when `S.dispatch ctrl = .inr (.inl (op, false, nF, nT))`,
after **EXACTLY `2 * W` ticks**, the tape is in `ReadyAt` with `regs' = (sweepFoldL (S.lStep op) false regs).1`,
`ctrl' = if (sweepFoldL ...).2 then nT else nF`, and `outs` unchanged! -/
theorem exec_sweepL (S : MacroSpec) {W : ℕ} (hW : 2 ≤ W) (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl)
    (op : S.LOp) (nF nT : S.Ctrl)
    (hR : ReadyAt S X t regs outs ctrl)
    (hD : S.dispatch ctrl = .inr (.inl (op, false, nF, nT))) :
    let res := sweepFoldL (S.lStep op) false regs
    ReadyAt S X (t + 2 * W) res.1 outs (if res.2 then nT else nF) := by
  intro res
  have hmid : ∀ k ≤ 2 * W - 2, ∀ i : Fin W,
      let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)
      let sw := sweepLExact (S.lStep op) false regs k i
      c.inp ≠ .hash ∧
      c.reg = sw.reg ∧
      c.out = outs i ∧
      (i.1 = 0 → c.ctrl = ctrl) ∧
      ((sw.goR = true ∨ sw.back ≠ none) → c.eng = .swL op sw.goR sw.back) ∧
      (sw.goR = false ∧ sw.back = none →
        c.eng = .idle ∨ (0 < i.1 ∧ c.eng = .boot) ∨ c.eng = .swL op false none) := by
    intro k hk
    induction k with
    | zero =>
      intro i
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + 0) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t) := by
        simpa [ComputingMedium.compTraj, toMedium] using evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) t
      rw [hstep]
      obtain ⟨hne, hreg, hout, h0, hgt⟩ := hR i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp <;> simp_all
      by_cases hi0 : i.1 = 0
      · obtain ⟨hct, heng⟩ := h0 hi0
        have hsw : sweepLExact (S.lStep op) false regs 0 i =
            { reg := regs i, goR := true, back := none } := by
          unfold sweepLExact
          simp [hi0, show ¬ (2 * W - 2 - 0 ≤ 0) by omega, show 0 + 1 < W by omega,
            show ¬ (W - 1 ≤ 0) by omega]
          omega
        rw [hsw]
        unfold step
        simp only [hCne, ite_false, heng, hct, hD, hreg, hout]
        exact ⟨hne, rfl, rfl, fun _ => rfl, fun _ => rfl, fun h => by cases h.1⟩
      · have hpos : 0 < i.1 := by omega
        have hsw : sweepLExact (S.lStep op) false regs 0 i =
            { reg := regs i, goR := false, back := none } := by
          unfold sweepLExact
          simp [hi0, show ¬ (2 * W - 2 - i.1 ≤ 0) by omega, show ¬ (W - 1 ≤ 0) by omega]
        rw [hsw]
        have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = false := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; exact beq_hash_false (hR ⟨i.1 - 1, by omega⟩).1
        have hR_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
          by_cases hiR : i.1 + 1 < W
          · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]
            have hReng := (hR ⟨i.1 + 1, hiR⟩).2.2.2.2 (by dsimp only; omega)
            dsimp only at hReng
            rcases hReng with h | h <;> rw [h] <;> exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
            rw [h1, wall_right S X W t]; simp
        have hL_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swL op true _ => some op | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          by_cases hm : i.1 - 1 = 0
          · have hLeng := ((hR ⟨i.1 - 1, by omega⟩).2.2.2.1 hm).2
            dsimp only at hLeng; rw [hLeng]
            exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          · have hLeng := (hR ⟨i.1 - 1, by omega⟩).2.2.2.2 (by dsimp only; omega)
            dsimp only at hLeng
            rcases hLeng with h | h <;> rw [h] <;> exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
        unfold step
        simp only [hCne, ite_false]
        rcases hgt hpos with h | h <;> rw [h]
        · unfold stepQuiet; simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hreg, hout, fun h0 => absurd h0 hi0, fun hc => by rcases hc with hc | hc <;> simp at hc, fun _ => Or.inl h⟩
        · simp only [hLne, ite_false]; unfold stepQuiet
          simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hreg, hout, fun h0 => absurd h0 hi0, fun hc => by rcases hc with hc | hc <;> simp at hc, fun _ => Or.inr (Or.inl ⟨hpos, h⟩)⟩
    | succ k ih =>
      intro i
      have ih' := ih (by omega)
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (k + 1)) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)) := by
        have ht' : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
        rw [ht']
        simpa [ComputingMedium.compTraj, toMedium] using
          evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + k)
      rw [hstep]
      obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := ih' i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
      have hback0_none : i.1 = 0 → (sweepLExact (S.lStep op) false regs k i).back = none := by
        intro hi0; unfold sweepLExact; split_ifs <;> first | rfl | omega
      have hsw_step : sweepLExact (S.lStep op) false regs (k + 1) i =
          syncStep (sweepLStep (S.lStep op) false) (sweepLExact (S.lStep op) false regs k) i := by
        have h1 := sweepL_exact (S.lStep op) hW false regs (k + 1)
        have h2 := sweepL_exact (S.lStep op) hW false regs k
        rw [← h1, syncRun_succ, h2]
      have hRwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) =
          decide (¬ (i.1 + 1 < W)) := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1, beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1]; simp [hiR]
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hLwall : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) =
          decide (i.1 = 0) := by
        by_cases hi0 : i.1 = 0
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1, beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1]; simp [hi0]
      set incGo : Bool := match (if h : 0 < i.1 then some (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.goR | none => false
      set incB : Option Bool := (if h : i.1 + 1 < W then some (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, h⟩) else none).bind SweepLCell.back
      have hL_go_bool : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then false
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swL _ g _ => g | _ => false) = incGo := by
        dsimp only [incGo]
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneL, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false :=
            beq_hash_false hneL
          simp only [hi0, dite_true, hLne, Bool.false_eq_true, ite_false]
          cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR with
          | true => rw [ha (Or.inl hg), hg]
          | false =>
            cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [ha (Or.inr (by simp [hb])), hg]
            | none => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h]
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hL_go_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swL op' true _ => some op' | _ => none) =
          if incGo then some op else none := by
        dsimp only [incGo]
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneL, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false :=
            beq_hash_false hneL
          simp only [hi0, dite_true, hLne, Bool.false_eq_true, ite_false]
          cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR with
          | true => rw [ha (Or.inl hg), hg]; rfl
          | false =>
            cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).back with
            | some b => rw [ha (Or.inr (by simp [hb])), hg]; rfl
            | none => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp [hi0]
      have hR_back_opt : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swL _ _ b => b | _ => none) = incB := by
        dsimp only [incB]
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneR, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false :=
            beq_hash_false hneR
          simp only [hiR, dite_true, hRne, Bool.false_eq_true, ite_false, Option.bind_some]
          cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [ha (Or.inr (by simp [hb])), hb]
          | none =>
            cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR with
            | true => rw [ha (Or.inl hg), hb]
            | false => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h]
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hR_back_map : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swL op' _ (some c) => some (op', c) | _ => none) =
          incB.map (fun c => (op, c)) := by
        dsimp only [incB]
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨hneR, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp == .hash) = false := by
            cases h : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + k)).inp <;> simp_all
          simp only [hiR, dite_true, hRne, ite_false, Option.bind_some]
          cases hb : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).back with
          | some c => rw [ha (Or.inr (by simp [hb])), hb]; rfl
          | none =>
            cases hg : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR with
            | true => rw [ha (Or.inl hg), hb]; rfl
            | false => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> rfl
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp [hiR]
      have hno_other_L :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
        by_cases hi0 : 0 < i.1
        · have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 - 1, by omega⟩
          by_cases hact : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR = true ∨
              (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact
            have hgF : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR = false :=
              Bool.eq_false_iff.mpr hact.1
            rcases hq ⟨hgF, hact.2⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 - 1 = 0 := by omega
          rw [h1, wall_left S X W (t + 1 + k)]; simp
      have hno_other_R :
          (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + k)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none := by
        by_cases hiR : i.1 + 1 < W
        · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; obtain ⟨_, _, _, _, ha, hq⟩ := ih' ⟨i.1 + 1, hiR⟩
          by_cases hact : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR = true ∨
              (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).back ≠ none
          · rw [ha hact]; simp
          · push Not at hact
            have hgF : (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, hiR⟩).goR = false :=
              Bool.eq_false_iff.mpr hact.1
            rcases hq ⟨hgF, hact.2⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> simp
        · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
          rw [h1, wall_right S X W (t + 1 + k)]; simp
      rw [hsw_step]; unfold syncStep; dsimp only
      cases hbkC : (sweepLExact (S.lStep op) false regs k i).back with
      | some cW =>
        unfold sweepLStep; dsimp only
        have hi_pos : 0 < i.1 := by
          by_contra hc; have h0 : i.1 = 0 := by omega
          rw [hback0_none h0] at hbkC; cases hbkC
        have hsum_k : i.1 + k = 2 * W - 2 ∧ W - 1 ≤ k := by
          unfold sweepLExact at hbkC; dsimp only at hbkC; split_ifs at hbkC with h; exact h
        have hincG_f : incGo = false := by
          dsimp only [incGo]; simp only [hi_pos, dite_true, sweepLExact]
          simp [show ¬ (i.1 - 1 = k ∧ k + 1 < W) by omega]
        have hincB_n : incB = none := by
          dsimp only [incB]; split_ifs with hiR
          · simp only [Option.bind_some, sweepLExact]; split_ifs with h <;> first | omega | rfl
          · rfl
        have hengC := hactC (Or.inr (by simp [hbkC]))
        have hLfalse : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = false := by
          rw [hLwall]; simp [show i.1 ≠ 0 by omega]
        have hgoL_f : (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩).goR = false := by
          unfold sweepLExact; simp [show ¬ (i.1 - 1 = k ∧ k + 1 < W) by omega]
        dsimp only [incB] at hincB_n
        unfold step
        simp only [hCne, Bool.false_eq_true, ite_false, hengC, hbkC, hLfalse, hi_pos, dite_true,
          hgoL_f, hincB_n]
        exact ⟨hneC, hregC, houtC, fun h => absurd h (Nat.ne_of_gt hi_pos),
          fun h => by rcases h with h | h <;> simp at h, fun _ => Or.inl trivial⟩
      | none =>
        have hCeng_cases : (∃ g, ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).eng = .swL op g none) ∨
            ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).eng = .idle ∨
            (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)).eng = .boot ∧
             (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + k)).inp == .hash) = false) := by
          cases hgC : (sweepLExact (S.lStep op) false regs k i).goR with
          | true => exact Or.inl ⟨true, by rw [hactC (Or.inl hgC), hgC, hbkC]⟩
          | false =>
            rcases hquiC ⟨hgC, hbkC⟩ with h | ⟨hpos, h⟩ | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h, by rw [hLwall]; simp [show i.1 ≠ 0 by omega]⟩)
            · exact Or.inl ⟨false, h⟩
        have hstep_eq := step_swL_back_none S _ _ _ op incGo incB (decide (¬ (i.1 + 1 < W)))
          hCne hRwall hCeng_cases hL_go_bool hL_go_opt hR_back_opt hR_back_map
          hno_other_L.1 hno_other_L.2 hno_other_R
        rw [hstep_eq]
        have hgoal : ∀ (gVal : Bool) (bOpt : Option Bool), gVal = incGo → bOpt = incB →
            let nextCell : MacroCell S :=
              nextSwLCell S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + k)) op gVal bOpt (decide (¬ (i.1 + 1 < W)))
            let sw' : SweepLCell S.Reg Bool :=
              sweepLNext (S.lStep op) false (sweepLExact (S.lStep op) false regs k i).reg (decide (i.1 + 1 < W)) gVal bOpt
            nextCell.inp ≠ .hash ∧
            nextCell.reg = sw'.reg ∧
            nextCell.out = outs i ∧
            (i.1 = 0 → nextCell.ctrl = ctrl) ∧
            ((sw'.goR = true ∨ sw'.back ≠ none) → nextCell.eng = .swL op sw'.goR sw'.back) ∧
            ((sw'.goR = false ∧ sw'.back = none) →
              nextCell.eng = .idle ∨ (0 < i.1 ∧ nextCell.eng = .boot) ∨ nextCell.eng = .swL op false none) := by
          intro gVal bOpt _ _
          cases gVal with
          | true =>
            dsimp only [nextSwLCell, sweepLNext]
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false]
              exact ⟨hneC, hregC, houtC, hctrlC, fun _ => trivial, fun h => by cases h.1⟩
            · simp only [hiR, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true, ite_true, ite_false]
              exact ⟨hneC, by simp only [hregC], houtC, hctrlC, fun _ => by simp only [hregC], fun h => by cases h.2⟩
          | false =>
            cases bOpt with
            | some c =>
              dsimp only [nextSwLCell, sweepLNext]
              simp only [Bool.false_eq_true, ite_false]
              exact ⟨hneC, by simp only [hregC], houtC, hctrlC, fun _ => by simp only [hregC], fun h => by cases h.2⟩
            | none =>
              dsimp only [nextSwLCell, sweepLNext]
              simp only [Bool.false_eq_true, ite_false]
              refine ⟨hneC, hregC, houtC, hctrlC, fun h => by rcases h with h | h <;> simp at h, fun _ => ?_⟩
              cases hgC : (sweepLExact (S.lStep op) false regs k i).goR with
              | true => rw [hactC (Or.inl hgC)]; exact Or.inl rfl
              | false =>
                rcases hquiC ⟨hgC, hbkC⟩ with h | ⟨hpos, h⟩ | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨hpos, rfl⟩)
                · exact Or.inl rfl
        have hR_isSome : (if h : i.1 + 1 < W then some (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, h⟩) else none).isSome =
            decide (i.1 + 1 < W) := by by_cases hiR : i.1 + 1 < W <;> simp [hiR]
        have hsw_eq := sweepLStep_eq_next (S.lStep op) false
          (if h : 0 < i.1 then some (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩) else none)
          (sweepLExact (S.lStep op) false regs k i)
          (if h : i.1 + 1 < W then some (sweepLExact (S.lStep op) false regs k ⟨i.1 + 1, h⟩) else none)
        have hgo_eq : ((if h : 0 < i.1 then some (sweepLExact (S.lStep op) false regs k ⟨i.1 - 1, by omega⟩) else none).map
            SweepLCell.goR).getD false = incGo := by
          by_cases h0 : 0 < i.1 <;> simp [incGo, h0]
        rw [hR_isSome, hgo_eq] at hsw_eq
        rw [hsw_eq]; exact hgoal incGo incB rfl rfl
  -- Step 2: Final tick `t + 2 * W - 1 → t + 2 * W`!
  intro i
  have ht2W : t + 2 * W = (t + 1 + (2 * W - 2)) + 1 := by omega
  rw [ht2W]
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) ((t + 1 + (2 * W - 2)) + 1) =
      step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))
  rw [hstep]
  have hlast := hmid (2 * W - 2) (le_refl _)
  obtain ⟨hneC, hregC, houtC, hctrlC, hactC, hquiC⟩ := hlast i
  have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).inp == .hash) = false :=
    beq_hash_false hneC
  have hleW : 2 * W - 2 - i.1 ≤ 2 * W - 2 := by omega
  have hreg_res : (sweepLExact (S.lStep op) false regs (2 * W - 2) i).reg = res.1 i := by
    unfold sweepLExact; simp [hleW]; rfl
  by_cases hi0 : i.1 = 0
  · have hsw0 : sweepLExact (S.lStep op) false regs (2 * W - 2) i =
        { reg := res.1 i, goR := false, back := some res.2 } := by
      unfold sweepLExact
      have hng : ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) := by omega
      have hbk : i.1 + (2 * W - 2) = 2 * W - 2 ∧ W - 1 ≤ 2 * W - 2 := by omega
      simp only [hleW, hng, decide_false, hbk, ite_true]
      congr 1; simp [hi0, res, sweepFoldL]
    have heng0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng =
        .swL op false (some res.2) := by
      have h := hactC (Or.inr (by rw [hsw0]; simp))
      rwa [hsw0] at h
    have hL0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp = .hash := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact wall_left S X W _
    unfold step
    simp only [hCne, Bool.false_eq_true, ite_false, heng0, hL0, beq_self_eq_true, ite_true]
    exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun _ => ⟨by rw [hctrlC hi0, hD], trivial⟩, fun h => by omega⟩
  · have hpos : 0 < i.1 := by omega
    have hsw_none : (sweepLExact (S.lStep op) false regs (2 * W - 2) i).goR = false ∧
        (sweepLExact (S.lStep op) false regs (2 * W - 2) i).back = none := by
      unfold sweepLExact; exact ⟨by simp [show ¬ (i.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
        by simp [hi0]⟩
    have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * W - 2))).inp == .hash) = false := by
      have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
      rw [h1]; exact beq_hash_false (hlast ⟨i.1 - 1, by omega⟩).1
    have hL_nogo : ∀ j : Fin W,
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swL _ g _ => g | _ => false) = false ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swL op true _ => some op | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + (2 * W - 2))).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
      intro j
      obtain ⟨_, _, _, _, ha, hq⟩ := hlast j
      have hg : (sweepLExact (S.lStep op) false regs (2 * W - 2) j).goR = false := by
        unfold sweepLExact; simp [show ¬ (j.1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega]
      cases hb : (sweepLExact (S.lStep op) false regs (2 * W - 2) j).back with
      | some c => rw [ha (Or.inr (by simp [hb])), hg]; exact ⟨rfl, rfl, rfl, rfl⟩
      | none => rcases hq ⟨hg, hb⟩ with h | ⟨_, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hR_noback :
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swL _ _ b => b | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * W - 2))).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none := by
      by_cases hiR : i.1 + 1 < W
      · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
        rw [h1]; obtain ⟨hneR, _, _, _, _, hq⟩ := hlast ⟨i.1 + 1, hiR⟩
        have hRne := beq_hash_false hneR
        have hgb : (sweepLExact (S.lStep op) false regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).goR = false ∧
            (sweepLExact (S.lStep op) false regs (2 * W - 2) ⟨i.1 + 1, hiR⟩).back = none := by
          unfold sweepLExact; exact ⟨by simp [show ¬ (i.1 + 1 = 2 * W - 2 ∧ 2 * W - 2 + 1 < W) by omega],
            by simp⟩
        rcases hq hgb with h | ⟨_, h⟩ | h <;> rw [h] <;>
          simp only [hRne, Bool.false_eq_true, ite_false, and_self]
      · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [h1, wall_right S X W _]; simp only [beq_self_eq_true, ite_true, and_self]
    have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
    have hLng := hL_nogo ⟨i.1 - 1, by omega⟩
    unfold step; simp only [hCne, Bool.false_eq_true, ite_false]
    rcases hquiC hsw_none with h | ⟨_, h⟩ | h <;> rw [h]
    · unfold stepQuiet
      simp only [hLne, Bool.false_eq_true, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLng.2.1, hLng.2.2.1, hLng.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun h0 => absurd h0 hi0, fun _ => Or.inl h⟩
    · simp only [hLne, Bool.false_eq_true, ite_false]; unfold stepQuiet
      simp only [hLne, Bool.false_eq_true, ite_false, hR_noback.2.1, hR_noback.2.2]
      rw [hLidx, hLng.2.1, hLng.2.2.1, hLng.2.2.2]
      exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun h0 => absurd h0 hi0, fun _ => Or.inr h⟩
    · dsimp only; simp only [hLne, Bool.false_eq_true, ite_false, hR_noback.1]
      rw [hLidx, hLng.1]; simp only [Bool.false_eq_true, ite_false]
      exact ⟨hneC, by rw [hregC, hreg_res], houtC, fun h0 => absurd h0 hi0, fun _ => Or.inl trivial⟩

/-- **Generic `wave` Lifting Lemma (`MacroCA.exec_wave`):**
From `ReadyAt S X t regs outs ctrl` (`2 ≤ W`), when `S.dispatch ctrl = .inr (.inr (.inl (op, nextC)))`,
and the synchronous radius-1 CA `(S.wStep op, S.wIsDone op)` finishes at tick `K` (`1 ≤ K`),
after **`2 * K + 2 * W + 1` ticks**, the tape is in `ReadyAt` with every cell `i` holding
`S.wCommit op (regs i) (syncRun (S.wStep op) (fun j => S.wInit op (regs j)) K i)` and `ctrl' = nextC`! -/
theorem exec_wave (S : MacroSpec) {W K : ℕ} (hW : 2 ≤ W) (hK : 1 ≤ K) (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outs : Fin W → StdSym) (ctrl : S.Ctrl)
    (op : S.WOp) (nextC : S.Ctrl)
    (hR : ReadyAt S X t regs outs ctrl)
    (hD : S.dispatch ctrl = .inr (.inr (.inl (op, nextC))))
    (hBefore : ∀ k < K, S.wIsDone op (syncRun (S.wStep op) (fun j => S.wInit op (regs j)) k ⟨0, by omega⟩) = false)
    (hAt : S.wIsDone op (syncRun (S.wStep op) (fun j => S.wInit op (regs j)) K ⟨0, by omega⟩) = true) :
    let run := syncRun (S.wStep op) (fun j => S.wInit op (regs j))
    ReadyAt S X (t + (2 * K + 2 * W + 1)) (fun i => S.wCommit op (regs i) (run K i)) outs nextC := by
  intro run
  let wInitFn : Fin W → S.WCell := fun j => S.wInit op (regs j)
  let wEx (m : ℕ) (i : Fin W) : WaveCell S.WCell := waveExact (S.wStep op) wInitFn K m i
  have hwsim := wavefront_simulates_sync (S.wStep op) (S.wIsDone op) (K := K) hW wInitFn hBefore hAt
  -- Track exact cell state at `t + 1 + m` for `0 ≤ m ≤ 2 * K + 2 * W - 1`!
  have hmid : ∀ m ≤ 2 * K + 2 * W - 1, ∀ i : Fin W,
      let c := (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m)
      c.inp ≠ .hash ∧
      c.out = outs i ∧
      (i.1 = 0 → c.ctrl = ctrl) ∧
      (m < i.1 → c.reg = regs i ∧ (c.eng = .idle ∨ (0 < i.1 ∧ c.eng = .boot))) ∧
      (i.1 ≤ m ∧ m ≤ 2 * K + 2 * W - 1 - i.1 → c.reg = regs i ∧ c.eng = .wav op (wEx m i)) ∧
      (2 * K + 2 * W - i.1 ≤ m → c.reg = S.wCommit op (regs i) (run K i) ∧ c.eng = .idle) := by
    intro m hm
    induction m with
    | zero =>
      intro i
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + 0) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t)
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t) := by
        simpa [ComputingMedium.compTraj, toMedium] using evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) t
      rw [hstep]
      obtain ⟨hne, hreg, hout, h0, hgt⟩ := hR i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).inp <;> simp_all
      by_cases hi0 : i.1 = 0
      · obtain ⟨hct, heng⟩ := h0 hi0
        unfold step
        simp only [hCne, ite_false, heng, hct, hD, hreg, hout]
        have hw0 : wEx 0 i = { mode := .active false, cur := S.wInit op (regs i), prev := S.wInit op (regs i) } := by
          change waveExact (S.wStep op) wInitFn K 0 i = _
          rw [← hwsim 0]
          simp [syncRun, waveInit, hi0, wInitFn]
        rw [hw0]
        exact ⟨hne, rfl, fun _ => rfl, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
      · have hpos : 0 < i.1 := by omega
        have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = false := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]; have := (hR ⟨i.1 - 1, by omega⟩).1
          cases h : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) t).inp <;> simp_all
        have hR_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) t).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
          by_cases hiR : i.1 + 1 < W
          · have h1 : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
            rw [h1]
            have hReng := (hR ⟨i.1 + 1, hiR⟩).2.2.2.2 (by dsimp only; omega)
            dsimp only at hReng
            rcases hReng with h | h <;> rw [h] <;> exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          · have h1 : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
            rw [h1, wall_right S X W t]; simp
        have hL_quiet : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .swL op true _ => some op | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).inp == .hash) = true then none
            else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) t).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
          have h1 : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          rw [h1]
          by_cases hm : i.1 - 1 = 0
          · have hLeng := ((hR ⟨i.1 - 1, by omega⟩).2.2.2.1 hm).2
            dsimp only at hLeng; rw [hLeng]
            exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          · have hLeng := (hR ⟨i.1 - 1, by omega⟩).2.2.2.2 (by dsimp only; omega)
            dsimp only at hLeng
            rcases hLeng with h | h <;> rw [h] <;> exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
        unfold step; simp only [hCne, ite_false]
        rcases hgt hpos with h | h <;> rw [h]
        · unfold stepQuiet; simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hout, fun h0 => absurd h0 hi0, fun _ => ⟨hreg, Or.inl h⟩, fun h => by omega, fun h => by omega⟩
        · simp only [hLne, ite_false]; unfold stepQuiet
          simp only [hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2, hR_quiet.1, hR_quiet.2]
          exact ⟨hne, hout, fun h0 => absurd h0 hi0, fun _ => ⟨hreg, Or.inr ⟨hpos, h⟩⟩, fun h => by omega, fun h => by omega⟩
    | succ m ih =>
      intro i
      have ih' := ih (by omega)
      have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (m + 1)) =
          step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m))
                 ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)) := by
        have ht' : t + 1 + (m + 1) = (t + 1 + m) + 1 := by omega
        rw [ht']
        simpa [ComputingMedium.compTraj, toMedium] using
          evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + m)
      rw [hstep]
      obtain ⟨hneC, houtC, hctrlC, hpreC, hactC, hpostC⟩ := ih' i
      have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
        cases h : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + m)).inp <;> simp_all
      -- Helper: no cell has `.swR` or `.swL` at tick `t + 1 + m`!
      have hno_sw : ∀ j : Fin W,
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swL op true _ => some op | _ => none) = none ∧
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
        intro j
        obtain ⟨_, _, _, hp, ha, hpo⟩ := ih' j
        by_cases h1 : m < j.1
        · rcases (hp h1).2 with h | ⟨_, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · by_cases h2 : m ≤ 2 * K + 2 * W - 1 - j.1
          · rw [(ha ⟨by omega, h2⟩).2]; exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [(hpo (by omega)).2]; exact ⟨rfl, rfl, rfl, rfl⟩
      -- Helper: for any cell `j : Fin W` with `m ≤ 2 * K + 2 * W - 1 - j.1`, the virtual `WaveCell` equals `wEx m j`!
      have hvirt : ∀ j : Fin W, m ≤ 2 * K + 2 * W - 1 - j.1 →
          (match ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).eng with
            | .wav _ w => some w
            | _ => let x := S.wInit op ((toMedium S).compTraj X (W + 1) ((j.1 : ℤ) + 1) (t + 1 + m)).reg
                   some { mode := .idle, cur := x, prev := x }) = some (wEx m j) := by
        intro j hj
        obtain ⟨_, _, _, hp, ha, _⟩ := ih' j
        by_cases h1 : m < j.1
        · obtain ⟨hrj, hej⟩ := hp h1
          have hw_idle : wEx m j = { mode := .idle, cur := S.wInit op (regs j), prev := S.wInit op (regs j) } := by
            unfold wEx waveExact; simp [h1, wInitFn]
          rw [hw_idle]
          rcases hej with h | ⟨_, h⟩ <;> rw [h, hrj]
        · rw [(ha ⟨by omega, hj⟩).2]
      -- Step relation of `wEx`:
      have hw_step : wEx (m + 1) i =
          syncStep (waveLocalStep (S.wStep op) (S.wIsDone op)) (wEx m) i := by
        dsimp only [wEx]
        rw [← hwsim (m + 1), syncRun_succ, hwsim m]
      -- Now split into 5 exhaustive regimes for `m + 1` relative to `i.1` and `2 * K + 2 * W - 1 - i.1`!
      by_cases h1 : m + 1 < i.1
      · -- Still pre-activation (`m + 1 < i`): `L` is also pre-activation (`m < i - 1`), so `L` is NOT in `.wav`!
        obtain ⟨hreg, heng⟩ := hpreC (by omega)
        have hpos : 0 < i.1 := by omega
        have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
        have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
          rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
        have hL_notwav : (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng with
            | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
          rcases ((ih' ⟨i.1 - 1, by omega⟩).2.2.2.1 (by dsimp only; omega)).2 with h | ⟨_, h⟩ <;> rw [h]
        have hLns := hno_sw ⟨i.1 - 1, by omega⟩
        have hRns : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
            (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
              else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
          by_cases hiR : i.1 + 1 < W
          · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
            rw [hRidx]; have hnsw := hno_sw ⟨i.1 + 1, hiR⟩; dsimp only at hnsw
            exact ⟨by split_ifs; rfl; exact hnsw.2.1, by split_ifs; rfl; exact hnsw.2.2.2⟩
          · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
            rw [hRidx, wall_right S X W _]; simp
        unfold step; simp only [hCne, ite_false]
        rcases heng with h | ⟨_, h⟩ <;> rw [h]
        · unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
          rw [hLidx, hLns.1, hLns.2.2.1, hL_notwav]
          exact ⟨hneC, houtC, hctrlC, fun _ => ⟨hreg, Or.inl h⟩, fun h => by omega, fun h => by omega⟩
        · simp only [hLne, ite_false]; unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
          rw [hLidx, hLns.1, hLns.2.2.1, hL_notwav]
          exact ⟨hneC, houtC, hctrlC, fun _ => ⟨hreg, Or.inr ⟨hpos, h⟩⟩, fun h => by omega, fun h => by omega⟩
      · by_cases h2 : m + 1 = i.1
        · -- Activation tick! `m = i.1 - 1`, `L` is in `.wav op (wEx m (i-1))` with `mode = .start`!
          obtain ⟨hreg, heng⟩ := hpreC (by omega)
          have hpos : 0 < i.1 := by omega
          have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
          have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
            rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
          have hLeng : ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng =
              .wav op (wEx m ⟨i.1 - 1, by omega⟩) :=
            ((ih' ⟨i.1 - 1, by omega⟩).2.2.2.2.1 ⟨by dsimp only; omega, by dsimp only; omega⟩).2
          have hLstart : (wEx m ⟨i.1 - 1, by omega⟩).mode = .active false := by
            unfold wEx waveExact
            have h1' : ¬ (m < i.1 - 1) := by omega
            have h2' : m ≤ 2 * K + (i.1 - 1) := by omega
            have h3' : m - (i.1 - 1) = 0 := by omega
            simp [h1', h2', h3']
          have hRns : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
              (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
            by_cases hiR : i.1 + 1 < W
            · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
              rw [hRidx]; have hnsw := hno_sw ⟨i.1 + 1, hiR⟩; dsimp only at hnsw
              exact ⟨by split_ifs; rfl; exact hnsw.2.1, by split_ifs; rfl; exact hnsw.2.2.2⟩
            · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
              rw [hRidx, wall_right S X W _]; simp
          have hoptR : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
              else let xr := S.wInit op ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).reg
                   some { mode := .idle, cur := xr, prev := xr }) =
              (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) := by
            by_cases hiR : i.1 + 1 < W
            · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
              rw [hRidx]
              have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + m)).inp == .hash) = false :=
                beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1
              have hRreg : ((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + m)).reg = regs ⟨i.1 + 1, hiR⟩ :=
                ((ih' ⟨i.1 + 1, hiR⟩).2.2.2.1 (by dsimp only; omega)).1
              have hRw : wEx m ⟨i.1 + 1, hiR⟩ = { mode := .idle, cur := S.wInit op (regs ⟨i.1 + 1, hiR⟩), prev := S.wInit op (regs ⟨i.1 + 1, hiR⟩) } := by
                unfold wEx waveExact; simp [show m < i.1 + 1 by omega, wInitFn]
              simp only [hiR, dite_true, hRne, Bool.false_eq_true, ite_false, hRreg, hRw]
            · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
              rw [hRidx, wall_right S X W _]; simp [hiR]
          have hwC : wEx m i = { mode := .idle, cur := S.wInit op (regs i), prev := S.wInit op (regs i) } := by
            unfold wEx waveExact; simp [show m < i.1 by omega, wInitFn]
          have hwc' : waveLocalStep (S.wStep op) (S.wIsDone op) (some (wEx m ⟨i.1 - 1, by omega⟩))
              { mode := .idle, cur := S.wInit op (regs i), prev := S.wInit op (regs i) }
              (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) = wEx (m + 1) i := by
            rw [hw_step]; unfold syncStep; simp [hpos, hwC]
          have hLwav : (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng with
              | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) =
              some (op, wEx m ⟨i.1 - 1, by omega⟩) := by
            rw [hLeng]; simp [hLstart]
          have hLns := hno_sw ⟨i.1 - 1, by omega⟩
          unfold step; simp only [hCne, Bool.false_eq_true, ite_false]
          rcases heng with h | ⟨_, h⟩ <;> rw [h]
          · unfold stepQuiet; simp only [hLne, Bool.false_eq_true, ite_false, hRns.1, hRns.2]
            rw [hLidx, hLns.1, hLns.2.2.1, hLwav]; dsimp only
            rw [hreg, hoptR, hwc']
            exact ⟨hneC, houtC, hctrlC, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
          · simp only [hLne, Bool.false_eq_true, ite_false]; unfold stepQuiet
            simp only [hLne, Bool.false_eq_true, ite_false, hRns.1, hRns.2]
            rw [hLidx, hLns.1, hLns.2.2.1, hLwav]; dsimp only
            rw [hreg, hoptR, hwc']
            exact ⟨hneC, houtC, hctrlC, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · by_cases h3 : m + 1 ≤ 2 * K + 2 * W - 1 - i.1
          · -- Active interior tick (`i ≤ m`, `m + 1 ≤ 2*K + 2*W - 1 - i`): `wEx m i` is `.start` or `.freeze` (NOT `.doneBack`!)
            obtain ⟨hreg, heng⟩ := hactC ⟨by omega, by omega⟩
            have hnot_db : (wEx m i).mode ≠ .doneBack := by
              unfold wEx waveExact
              have h1' : ¬ (m < i.1) := by omega
              simp only [h1', ite_false]
              split_ifs <;> first | omega | (intro h; cases h)
            have hdbF : ((wEx m i).mode == .doneBack) = false := beq_doneBack_false hnot_db
            have hoptL : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).eng with
                  | .wav _ wL => some wL
                  | _ => let x := S.wInit op ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).reg
                         some { mode := .idle, cur := x, prev := x }) =
                (if h : 0 < i.1 then some (wEx m ⟨i.1 - 1, by omega⟩) else none) := by
              by_cases hi0 : 0 < i.1
              · have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
                rw [hLidx]
                have hLne : (((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
                  exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
                simp only [hi0, dite_true, hLne, ite_false]
                exact hvirt ⟨i.1 - 1, by omega⟩ (by dsimp only; omega)
              · have hLidx : (i.1 : ℤ) + 1 - 1 = 0 := by omega
                rw [hLidx, wall_left S X W _]; simp [hi0]
            have hoptR : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with
                  | .wav _ wR => some wR
                  | _ => let x := S.wInit op ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).reg
                         some { mode := .idle, cur := x, prev := x }) =
                (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) := by
              by_cases hiR : i.1 + 1 < W
              · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
                rw [hRidx]
                have hRne : (((toMedium S).compTraj X (W + 1) (((i.1 + 1 : ℕ) : ℤ) + 1) (t + 1 + m)).inp == .hash) = false := by
                  exact beq_hash_false (ih' ⟨i.1 + 1, hiR⟩).1
                simp only [hiR, dite_true, hRne, ite_false]
                exact hvirt ⟨i.1 + 1, hiR⟩ (by dsimp only; omega)
              · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
                rw [hRidx, wall_right S X W _]; simp [hiR]
            unfold step; simp only [hCne, ite_false, heng, hdbF]
            rw [hoptL, hoptR]
            have hwc' : waveLocalStep (S.wStep op) (S.wIsDone op)
                (if h : 0 < i.1 then some (wEx m ⟨i.1 - 1, by omega⟩) else none) (wEx m i)
                (if h : i.1 + 1 < W then some (wEx m ⟨i.1 + 1, h⟩) else none) = wEx (m + 1) i := by
              rw [hw_step]; rfl
            rw [hwc']
            exact ⟨hneC, houtC, hctrlC, fun h => by omega, fun _ => ⟨hreg, rfl⟩, fun h => by omega⟩
          · by_cases h4 : m + 1 = 2 * K + 2 * W - i.1
            · -- Exit tick for `i > 0`! `m = 2 * K + 2 * W - 1 - i.1`, so `wEx m i` has `.doneBack` and `cur = run K i`!
              have hpos : 0 < i.1 := by omega
              obtain ⟨hreg, heng⟩ := hactC ⟨by omega, by omega⟩
              have hdb_cur : (wEx m i).mode = .doneBack ∧ (wEx m i).cur = run K i := by
                unfold wEx waveExact
                have h1' : ¬ (m < i.1) := by omega
                have h2' : ¬ (m ≤ 2 * K + i.1) := by omega
                simp only [h1', h2', ite_false]
                split_ifs <;> first | omega | simp [run, wInitFn]
              have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
                have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
                rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
              unfold step
              simp only [hCne, ite_false, heng, hdb_cur.1, beq_self_eq_true, ite_true, hLne, hreg, hdb_cur.2]
              exact ⟨hneC, houtC, fun h0 => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
            · -- Already exited (`2 * K + 2 * W - i ≤ m`, `0 < i`): `c.eng = .idle`, `L` is NOT in `.start`!
              have hpos : 0 < i.1 := by omega
              obtain ⟨hreg, heng⟩ := hpostC (by omega)
              have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
              have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + m)).inp == .hash) = false := by
                rw [hLidx]; exact beq_hash_false (ih' ⟨i.1 - 1, by omega⟩).1
              have hL_notstart : (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + m)).eng with
                  | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
                by_cases hmL : m ≤ 2 * K + 2 * W - 1 - (i.1 - 1)
                · rw [((ih' ⟨i.1 - 1, by omega⟩).2.2.2.2.1 ⟨by dsimp only; omega, by dsimp only; omega⟩).2]
                  dsimp only
                  have hns : (wEx m ⟨i.1 - 1, by omega⟩).mode ≠ .active false := by
                    unfold wEx waveExact
                    have h1' : ¬ (m < i.1 - 1) := by omega
                    have h2' : ¬ (m ≤ 2 * K + (i.1 - 1)) := by omega
                    simp only [h1', h2', ite_false]; split_ifs <;> (intro h; cases h)
                  have hbf : ((wEx m ⟨i.1 - 1, by omega⟩).mode == WaveMode.active false) = false := by
                    cases hm : (wEx m ⟨i.1 - 1, by omega⟩).mode with
                    | active b => cases b with | false => exact absurd hm hns | true => rfl
                    | _ => rfl
                  simp [hbf]
                · rw [((ih' ⟨i.1 - 1, by omega⟩).2.2.2.2.2 (by dsimp only; omega)).2]
              have hLns := hno_sw ⟨i.1 - 1, by omega⟩
              have hRns : (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                    else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
                  (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).inp == .hash) = true then none
                    else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + m)).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
                by_cases hiR : i.1 + 1 < W
                · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
                  rw [hRidx]; have hnsw := hno_sw ⟨i.1 + 1, hiR⟩; dsimp only at hnsw
                  exact ⟨by split_ifs; rfl; exact hnsw.2.1, by split_ifs; rfl; exact hnsw.2.2.2⟩
                · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
                  rw [hRidx, wall_right S X W _]; simp
              unfold step; simp only [hCne, ite_false, heng]
              unfold stepQuiet; simp only [hLne, ite_false, hRns.1, hRns.2]
              rw [hLidx, hLns.1, hLns.2.2.1, hL_notstart]
              exact ⟨hneC, houtC, fun h0 => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨hreg, heng⟩⟩
  -- Final tick: `t + 1 + (2 * K + 2 * W - 1) → t + (2 * K + 2 * W + 1)`!
  intro i
  have htFin : t + (2 * K + 2 * W + 1) = (t + 1 + (2 * K + 2 * W - 1)) + 1 := by omega
  rw [htFin]
  have hstep : (toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) ((t + 1 + (2 * K + 2 * W - 1)) + 1) =
      step S ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * K + 2 * W - 1)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1)))
             ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))) := by
    simpa [ComputingMedium.compTraj, toMedium] using
      evolveZ_succ (toMedium S).Tr ((toMedium S).compInit X (W + 1)) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))
  rw [hstep]
  have hlast := hmid (2 * K + 2 * W - 1) (le_refl _)
  obtain ⟨hneC, houtC, hctrlC, _, hactC, hpostC⟩ := hlast i
  have hCne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = false :=
    beq_hash_false hneC
  by_cases hi0 : i.1 = 0
  · obtain ⟨hreg, heng⟩ := hactC ⟨by omega, by omega⟩
    have hdb0 : (wEx (2 * K + 2 * W - 1) i).mode = .doneBack ∧ (wEx (2 * K + 2 * W - 1) i).cur = run K i := by
      unfold wEx waveExact
      simp [hi0, show ¬ (2 * K + 2 * W - 1 ≤ 2 * K) by omega, run, wInitFn]
    have hL0 : ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * K + 2 * W - 1))).inp = .hash := by
      have : (i.1 : ℤ) + 1 - 1 = 0 := by omega
      rw [this]; exact wall_left S X W _
    unfold step
    simp only [hCne, ite_false, heng, hdb0.1, beq_self_eq_true, ite_true, hL0, hctrlC hi0, hD, hreg, hdb0.2, houtC]
    exact ⟨hneC, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  · have hpos : 0 < i.1 := by omega
    obtain ⟨hreg, heng⟩ := hpostC (by omega)
    have hLidx : (i.1 : ℤ) + 1 - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) := by omega
    have hLne : (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 - 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = false := by
      rw [hLidx]; exact beq_hash_false (hlast ⟨i.1 - 1, by omega⟩).1
    have hL_quiet :
        (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swR op (some c) _ => some (op, c) | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swL op true _ => some op | _ => none) = none ∧
        (match ((toMedium S).compTraj X (W + 1) (((i.1 - 1 : ℕ) : ℤ) + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .wav op wL => if (wL.mode == WaveMode.active false) = true then some (op, wL) else none | _ => none) = none := by
      by_cases hm0 : i.1 - 1 = 0
      · rw [((hlast ⟨i.1 - 1, by omega⟩).2.2.2.2.1 ⟨by dsimp only; omega, by dsimp only; omega⟩).2]
        have hdbL : (wEx (2 * K + 2 * W - 1) ⟨i.1 - 1, by omega⟩).mode = .doneBack := by
          unfold wEx waveExact; simp [hm0, show ¬ (2 * K + 2 * W - 1 ≤ 2 * K) by omega]
        simp [hdbL]
      · rw [((hlast ⟨i.1 - 1, by omega⟩).2.2.2.2.2 (by dsimp only; omega)).2]; exact ⟨rfl, rfl, rfl⟩
    have hR_quiet :
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swR op _ (some c) => some (op, c) | _ => none) = none ∧
        (if (((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).inp == .hash) = true then none
          else match ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1 + 1) (t + 1 + (2 * K + 2 * W - 1))).eng with | .swL op _ (some c) => some (op, c) | _ => none) = none := by
      by_cases hiR : i.1 + 1 < W
      · have hRidx : (i.1 : ℤ) + 1 + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) := by omega
        rw [hRidx, ((hlast ⟨i.1 + 1, hiR⟩).2.2.2.2.2 (by dsimp only; omega)).2]; simp
      · have hRidx : (i.1 : ℤ) + 1 + 1 = ((W + 1 : ℕ) : ℤ) := by omega
        rw [hRidx, wall_right S X W _]; simp
    unfold step; simp only [hCne, ite_false, heng]
    unfold stepQuiet; simp only [hLne, ite_false, hR_quiet.1, hR_quiet.2]
    rw [hLidx, hL_quiet.1, hL_quiet.2.1, hL_quiet.2.2]
    exact ⟨hneC, hreg, houtC, fun h0 => absurd h0 hi0, fun _ => Or.inl heng⟩

/-- **Generic Output Commit / Result Lemma (`MacroCA.compResult_of_ready`):**
Whenever `ReadyAt S X t regs outs ctrl` has `∀ i : Fin W, outs i = boolToSym (outBits i)`,
`(toMedium S).compResult X (W + 1) t = some (List.ofFn fun i : Fin W => boolToSym (outBits i))`! -/
theorem compResult_of_ready (S : MacroSpec) {W : ℕ} (X : List StdSym) (t : ℕ)
    (regs : Fin W → S.Reg) (outBits : Fin W → Bool) (ctrl : S.Ctrl)
    (hR : ReadyAt S X t regs (fun i => boolToSym (outBits i)) ctrl) :
    (toMedium S).compResult X (W + 1) t =
      some (List.ofFn fun i : Fin W => boolToSym (outBits i)) := by
  rw [ComputingMedium.compResult_eq_some_iff]
  have hsub : W + 1 - 1 = W := by omega
  refine ⟨?_, ?_⟩
  · intro i
    have hi := (hR ⟨i.1, by omega⟩).2.2.1
    change ((toMedium S).compTraj X (W + 1) ((i.1 : ℤ) + 1) t).out ≠ .star
    rw [hi]; exact boolToSym_ne_star _
  · apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      have hk : k < W := by simpa using hk2
      exact (hR ⟨k, hk⟩).2.2.1.symm

end MacroCA

end Gacs.Sec09.Interpreter
