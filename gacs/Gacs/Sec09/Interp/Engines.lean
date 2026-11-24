import Gacs.Sec09.Interp.Arith

/-!
# Theorem 9.2 infrastructure, part 2: generic radius-1 CA engines

The synchronous engine `syncRun`, the wavefront compiler (`wavefront_simulates_sync`), the
conveyor, the third-splitter, left/right sweeps, `BjShift`, and the 8-phase pipeline `Pipe8`.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleInterpreter.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04

/-! ## Section 3: Generic Radius-1 Synchronous CA Engine & Wavefront Compiler -/

/-- One synchronous radius-1 step on a finite 1D array `Fin W → α` (`none` at `#` walls). -/
def syncStep {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (cfg : Fin W → α) : Fin W → α :=
  fun i =>
    let aL : Option α := if h : 0 < i.1 then some (cfg ⟨i.1 - 1, by omega⟩) else none
    let aR : Option α := if h : i.1 + 1 < W then some (cfg ⟨i.1 + 1, h⟩) else none
    f aL (cfg i) aR

/-- `t`-step iterate of `syncStep f`. -/
def syncRun {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) (t : ℕ) : Fin W → α :=
  (syncStep f)^[t] init

@[simp] theorem syncRun_zero {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) : syncRun f init 0 = init := rfl

theorem syncRun_succ {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) (t : ℕ) :
    syncRun f init (t + 1) = syncStep f (syncRun f init t) := by
  simp [syncRun, Function.iterate_succ_apply']

/-! ### 3.1 Generic Wavefront Compiler (`March_0`-style `(cur, prev)` parity emulation) -/

/-- Control phase for wavefront emulation of any radius-1 synchronous CA on `[0, W - 1]`. -/
inductive WaveMode : Type
  | idle     : WaveMode
  | active   : Bool → WaveMode   -- `false` = wait/check-stop, `true` = compute next sync step
  | frozen   : WaveMode          -- finished round `K`, waiting for `doneBack` from right
  | doneBack : WaveMode          -- leftward completion pulse returning to cell `0`
  deriving DecidableEq, Repr

instance : Fintype WaveMode where
  elems := {.idle, .active false, .active true, .frozen, .doneBack}
  complete x := by cases x with | active b => cases b <;> simp | _ => simp

/-- Cell state of the wavefront wrapper around a radius-1 synchronous CA `α`. -/
structure WaveCell (α : Type*) where
  mode : WaveMode
  cur  : α
  prev : α
  deriving DecidableEq

instance {α : Type*} [Fintype α] : Fintype (WaveCell α) :=
  Fintype.ofEquiv (WaveMode × α × α)
    { toFun := fun ⟨m, c, p⟩ => ⟨m, c, p⟩
      invFun := fun w => ⟨w.mode, w.cur, w.prev⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Radius-1 local transition of the wavefront wrapper around `(f, isDone)`. -/
def waveLocalStep {α : Type*} (f : Option α → α → Option α → α) (isDone : α → Bool)
    (L : Option (WaveCell α)) (C : WaveCell α) (R : Option (WaveCell α)) : WaveCell α :=
  match C.mode with
  | .idle =>
      match L with
      | some cL =>
          match cL.mode with
          | .active _ | .frozen => { mode := .active false, cur := C.cur, prev := C.cur }
          | _ => C
      | none => C
  | .active false =>
      let shouldFreeze : Bool :=
        match L with
        | none => isDone C.cur
        | some cL => decide (cL.mode = .frozen)
      if shouldFreeze then
        match R with
        | none => { C with mode := .doneBack }
        | some _ => { C with mode := .frozen }
      else
        { C with mode := .active true }
  | .active true =>
      let aL : Option α := L.map WaveCell.prev
      let aR : Option α := R.map WaveCell.cur
      { mode := .active false, cur := f aL C.cur aR, prev := C.cur }
  | .frozen =>
      match R with
      | some cR => if cR.mode = .doneBack then { C with mode := .doneBack } else C
      | none => { C with mode := .doneBack }
  | .doneBack =>
      { C with mode := .idle }

/-- Initial wavefront configuration triggered at cell `0`. -/
def waveInit {α : Type*} {W : ℕ} (init : Fin W → α) : Fin W → WaveCell α :=
  fun i =>
    { mode := if i.1 = 0 then .active false else .idle
      cur  := init i
      prev := init i }

/-- Exact space-time state of cell `i` at tick `t` during wavefront emulation up to stop `K`. -/
def waveExact {α : Type*} (f : Option α → α → Option α → α) {W : ℕ}
    (init : Fin W → α) (K : ℕ) (t : ℕ) (i : Fin W) : WaveCell α :=
  if t < i.1 then
    { mode := .idle, cur := init i, prev := init i }
  else if t ≤ 2 * K + i.1 then
    let k := (t - i.1) / 2
    let p := ((t - i.1) % 2 == 1)
    let curVal := syncRun f init k i
    let prevVal := if k = 0 then init i else syncRun f init (k - 1) i
    { mode := .active p, cur := curVal, prev := prevVal }
  else if t < 2 * K + 2 * W - 1 - i.1 then
    { mode := .frozen, cur := syncRun f init K i,
      prev := if K = 0 then init i else syncRun f init (K - 1) i }
  else if t = 2 * K + 2 * W - 1 - i.1 then
    { mode := .doneBack, cur := syncRun f init K i,
      prev := if K = 0 then init i else syncRun f init (K - 1) i }
  else
    { mode := .idle, cur := syncRun f init K i,
      prev := if K = 0 then init i else syncRun f init (K - 1) i }

/-- **Generic Wavefront Emulation Theorem (`wavefront_simulates_sync`):**
For ANY radius-1 synchronous CA `(f, isDone)` on `Fin W` (`2 ≤ W`), if `K` is the FIRST step
with `isDone (syncRun f init K ⟨0, _⟩) = true`, then `waveLocalStep` runs in **EXACTLY**
`2 * K + 2 * W - 1` ticks to place `doneBack` at cell `0` (and `idle` on `i > 0`) with
`cur = syncRun f init K` everywhere (and all `idle` at tick `2 * K + 2 * W`)! -/
theorem wavefront_simulates_sync {α : Type*} (f : Option α → α → Option α → α)
    (isDone : α → Bool) {W K : ℕ} (hW : 2 ≤ W) (init : Fin W → α)
    (hbefore : ∀ k < K, isDone (syncRun f init k ⟨0, by omega⟩) = false)
    (hstop : isDone (syncRun f init K ⟨0, by omega⟩) = true) :
    ∀ t : ℕ, syncRun (waveLocalStep f isDone) (waveInit init) t =
      waveExact f init K t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun waveInit waveExact
    simp only [Function.iterate_zero, id_eq]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · have hlt : 0 < i.1 := by omega
      simp [hi0, hlt]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep
    dsimp only
    -- Analyze cell `i` by its exact space-time region at tick `t`
    by_cases hlt : t < i.1
    · -- Cell `i` is `.idle` at tick `t` (so `i.1 > 0`)
      have hi_pos : 0 < i.1 := by omega
      have hC : waveExact f init K t i = { mode := .idle, cur := init i, prev := init i } := by
        unfold waveExact; simp [hlt]
      have hL_lt_eq : t < i.1 - 1 ∨ t = i.1 - 1 := by omega
      rcases hL_lt_eq with hLlt | hLeq
      · have hL : waveExact f init K t ⟨i.1 - 1, by omega⟩ =
            { mode := .idle, cur := init ⟨i.1 - 1, by omega⟩, prev := init ⟨i.1 - 1, by omega⟩ } := by
          unfold waveExact; simp [hLlt]
        simp only [hi_pos, ↓reduceDIte, hC, hL, waveLocalStep]
        unfold waveExact
        have hlt' : t + 1 < i.1 := by omega
        simp [hlt']
      · -- `t = i.1 - 1`: left neighbor `i - 1` is at `t = (i - 1)`, so `.active false`!
        have hL_notlt : ¬ (t < i.1 - 1) := by omega
        have hL_le : t ≤ 2 * K + (i.1 - 1) := by omega
        have hL_mode : (waveExact f init K t ⟨i.1 - 1, by omega⟩).mode = .active false := by
          unfold waveExact
          simp only [hL_notlt, hL_le, ↓reduceIte]
          simp [hLeq]
        simp only [hi_pos, ↓reduceDIte, hC, waveLocalStep, hL_mode]
        unfold waveExact
        have hnotlt' : ¬ (t + 1 < i.1) := by omega
        have hle' : t + 1 ≤ 2 * K + i.1 := by omega
        have hsub : t + 1 - i.1 = 0 := by omega
        simp [hnotlt', hle', hsub]
    · by_cases hle : t ≤ 2 * K + i.1
      · -- Cell `i` is `.active p` at tick `t`, with `k = (t - i.1) / 2`
        set k := (t - i.1) / 2
        set curVal := syncRun f init k i
        set prevVal := if k = 0 then init i else syncRun f init (k - 1) i
        by_cases hpar : (t - i.1) % 2 = 0
        · -- `.active false`: wait / check-stop tick!
          have hteq : t = 2 * k + i.1 := by omega
          have hC : waveExact f init K t i =
              { mode := .active false, cur := curVal, prev := prevVal } := by
            unfold waveExact
            have hbeq : ((t - i.1) % 2 == 1) = false := by simp [hpar]
            simp [hlt, hle, hbeq, k, curVal, prevVal]
          by_cases hkK : k = K
          · -- At tick `t = 2 * K + i.1`: cell `i` MUST freeze (or become `doneBack` if `i = W - 1`)!
            have hshould : (match (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
                | none => isDone curVal
                | some cL => decide (cL.mode = .frozen)) = true := by
              by_cases hi0 : i.1 = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                simp only [hi0, lt_self_iff_false, ↓reduceDIte]
                rw [show curVal = syncRun f init K ⟨0, by omega⟩ by simp [curVal, hkK, hi_eq]]
                exact hstop
              · have hi_pos : 0 < i.1 := by omega
                simp only [hi_pos, ↓reduceDIte, decide_eq_true_eq]
                unfold waveExact
                have h1 : ¬ (t < i.1 - 1) := by omega
                have h2 : ¬ (t ≤ 2 * K + (i.1 - 1)) := by omega
                have h3 : t < 2 * K + 2 * W - 1 - (i.1 - 1) := by omega
                simp [h1, h2, h3]
            simp only [hC, waveLocalStep, hshould, ↓reduceIte]
            by_cases hiLast : i.1 + 1 < W
            · simp only [hiLast, ↓reduceDIte]
              unfold waveExact
              have h1 : ¬ (t + 1 < i.1) := by omega
              have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
              have h3 : t + 1 < 2 * K + 2 * W - 1 - i.1 := by omega
              simp [h1, h2, h3, hkK, curVal, prevVal]
            · simp only [hiLast, ↓reduceDIte]
              unfold waveExact
              have h1 : ¬ (t + 1 < i.1) := by omega
              have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
              have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
              have h4 : t + 1 = 2 * K + 2 * W - 1 - i.1 := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              simp [h4, hkK, curVal, prevVal]
          · -- `k < K`: stay active and flip parity `false → true`!
            have hk_lt : k < K := by omega
            have hshould : (match (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
                | none => isDone curVal
                | some cL => decide (cL.mode = .frozen)) = false := by
              by_cases hi0 : i.1 = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                simp only [hi0, lt_self_iff_false, ↓reduceDIte]
                rw [show curVal = syncRun f init k ⟨0, by omega⟩ by simp [curVal, hi_eq]]
                exact hbefore k hk_lt
              · have hi_pos : 0 < i.1 := by omega
                simp only [hi_pos, ↓reduceDIte, decide_eq_false_iff_not]
                unfold waveExact
                have h1 : ¬ (t < i.1 - 1) := by omega
                have h2 : t ≤ 2 * K + (i.1 - 1) := by omega
                simp [h1, h2]
            simp only [hC, waveLocalStep, hshould, Bool.false_eq_true, ↓reduceIte]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : t + 1 ≤ 2 * K + i.1 := by omega
            have hdiv : (t + 1 - i.1) / 2 = k := by omega
            have hmod : ((t + 1 - i.1) % 2 == 1) = true := by
              have : (t + 1 - i.1) % 2 = 1 := by omega
              simp [this]
            simp [h1, h2, hdiv, hmod, curVal, prevVal]
        · -- `.active true`: compute `syncRun f init (k + 1) i`!
          have hmod1 : (t - i.1) % 2 = 1 := by omega
          have hteq : t = 2 * k + i.1 + 1 := by omega
          have hk_lt : k < K := by omega
          have hC : waveExact f init K t i =
              { mode := .active true, cur := curVal, prev := prevVal } := by
            unfold waveExact
            have hbeq : ((t - i.1) % 2 == 1) = true := by simp [hmod1]
            simp [hlt, hle, hbeq, k, curVal, prevVal]
          have hL_prev : (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none).map WaveCell.prev =
              if h : 0 < i.1 then some (syncRun f init k ⟨i.1 - 1, by omega⟩) else none := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, ↓reduceDIte, Option.map_some]
              congr 1
              unfold waveExact
              have h1 : ¬ (t < i.1 - 1) := by omega
              have h2 : t ≤ 2 * K + (i.1 - 1) := by omega
              have hdiv : (t - (i.1 - 1)) / 2 = k + 1 := by omega
              simp [h1, h2, hdiv]
            · simp [hi0]
          have hR_cur : (if h : i.1 + 1 < W then some (waveExact f init K t ⟨i.1 + 1, h⟩) else none).map WaveCell.cur =
              if h : i.1 + 1 < W then some (syncRun f init k ⟨i.1 + 1, h⟩) else none := by
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, ↓reduceDIte, Option.map_some]
              congr 1
              unfold waveExact
              have h1 : ¬ (t < i.1 + 1) := by omega
              have h2 : t ≤ 2 * K + (i.1 + 1) := by omega
              have hdiv : (t - (i.1 + 1)) / 2 = k := by omega
              simp [h1, h2, hdiv]
            · simp [hiR]
          simp only [hC, waveLocalStep, hL_prev, hR_cur]
          unfold waveExact
          have h1 : ¬ (t + 1 < i.1) := by omega
          have h2 : t + 1 ≤ 2 * K + i.1 := by omega
          have hdiv : (t + 1 - i.1) / 2 = k + 1 := by omega
          have hmod : ((t + 1 - i.1) % 2 == 1) = false := by
            have : (t + 1 - i.1) % 2 = 0 := by omega
            simp [this]
          simp only [h1, h2, hdiv, hmod, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          congr 1
          rw [syncRun_succ]; rfl
      · by_cases hfrz : t < 2 * K + 2 * W - 1 - i.1
        · -- `.frozen` (notice `i.1 + 1 < W` since `2 * K + i.1 < t < 2 * K + 2 * W - 1 - i.1`!)
          have hiR : i.1 + 1 < W := by omega
          have hC : waveExact f init K t i =
              { mode := .frozen, cur := syncRun f init K i,
                prev := if K = 0 then init i else syncRun f init (K - 1) i } := by
            unfold waveExact; simp [hlt, hle, hfrz]
          by_cases hhit : t + 1 = 2 * K + 2 * W - 1 - i.1
          · -- Right neighbor `i + 1` is at `.doneBack`!
            have hR_mode : (waveExact f init K t ⟨i.1 + 1, hiR⟩).mode = .doneBack := by
              unfold waveExact
              have h1 : ¬ (t < i.1 + 1) := by omega
              have h2 : ¬ (t ≤ 2 * K + (i.1 + 1)) := by omega
              have h3 : ¬ (t < 2 * K + 2 * W - 1 - (i.1 + 1)) := by omega
              have h4 : t = 2 * K + 2 * W - 1 - (i.1 + 1) := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              simp [h4]
            simp only [hiR, ↓reduceDIte, hC, waveLocalStep, hR_mode, ↓reduceIte]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            simp [hhit]
          · -- Right neighbor `i + 1` is still `.frozen` (or `.active`)!
            have hR_ne : (waveExact f init K t ⟨i.1 + 1, hiR⟩).mode ≠ .doneBack := by
              unfold waveExact
              by_cases ha : t < i.1 + 1
              · simp [ha]
              · by_cases hb : t ≤ 2 * K + (i.1 + 1)
                · simp [ha, hb]
                · have hc : t < 2 * K + 2 * W - 1 - (i.1 + 1) := by omega
                  simp [ha, hb, hc]
            simp only [hiR, ↓reduceDIte, hC, waveLocalStep, hR_ne, ↓reduceIte]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : t + 1 < 2 * K + 2 * W - 1 - i.1 := by omega
            simp [h1, h2, h3]
        · by_cases hdone : t = 2 * K + 2 * W - 1 - i.1
          · -- `.doneBack` → becomes `.idle`!
            have hC : waveExact f init K t i =
                { mode := .doneBack, cur := syncRun f init K i,
                  prev := if K = 0 then init i else syncRun f init (K - 1) i } := by
              unfold waveExact
              simp only [hlt, hle, hfrz, ↓reduceIte]
              simp [hdone]
            simp only [hC, waveLocalStep]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
            have h4 : ¬ (t + 1 = 2 * K + 2 * W - 1 - i.1) := by omega
            simp [h1, h2, h3, h4]
          · -- Already `.idle` after `doneBack` passed! Stay `.idle` (since `L` is either `none`, `.doneBack`, or `.idle`)!
            have hC : waveExact f init K t i =
                { mode := .idle, cur := syncRun f init K i,
                  prev := if K = 0 then init i else syncRun f init (K - 1) i } := by
              unfold waveExact; simp [hlt, hle, hfrz, hdone]
            have hL_ok : match (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
                | some cL => match cL.mode with | .active _ | .frozen => False | _ => True
                | none => True := by
              by_cases hi0 : 0 < i.1
              · simp only [hi0, ↓reduceDIte]
                unfold waveExact
                have h1 : ¬ (t < i.1 - 1) := by omega
                have h2 : ¬ (t ≤ 2 * K + (i.1 - 1)) := by omega
                have h3 : ¬ (t < 2 * K + 2 * W - 1 - (i.1 - 1)) := by omega
                simp only [h1, h2, h3, ↓reduceIte]
                by_cases h4 : t = 2 * K + 2 * W - 1 - (i.1 - 1) <;> simp [h4]
              · simp [hi0]
            have hstay : waveLocalStep f isDone
                (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none)
                (waveExact f init K t i)
                (if h : i.1 + 1 < W then some (waveExact f init K t ⟨i.1 + 1, h⟩) else none) =
                waveExact f init K t i := by
              simp only [hC, waveLocalStep]
              cases hL : (if h : 0 < i.1 then some (waveExact f init K t ⟨i.1 - 1, by omega⟩) else none) with
              | none => rfl
              | some cL =>
                rw [hL] at hL_ok
                cases hm : cL.mode with
                | idle => simp [hm]
                | doneBack => simp [hm]
                | active _ => simp [hm] at hL_ok
                | frozen => simp [hm] at hL_ok
            rw [hstay, hC]
            unfold waveExact
            have h1 : ¬ (t + 1 < i.1) := by omega
            have h2 : ¬ (t + 1 ≤ 2 * K + i.1) := by omega
            have h3 : ¬ (t + 1 < 2 * K + 2 * W - 1 - i.1) := by omega
            have h4 : ¬ (t + 1 = 2 * K + 2 * W - 1 - i.1) := by omega
            simp [h1, h2, h3, h4]

/-- Corollary: At tick `2 * K + 2 * W`, every cell is `.idle` with `cur = syncRun f init K i`! -/
theorem wavefront_finishes {α : Type*} (f : Option α → α → Option α → α)
    (isDone : α → Bool) {W K : ℕ} (hW : 2 ≤ W) (init : Fin W → α)
    (hbefore : ∀ k < K, isDone (syncRun f init k ⟨0, by omega⟩) = false)
    (hstop : isDone (syncRun f init K ⟨0, by omega⟩) = true) (i : Fin W) :
    (syncRun (waveLocalStep f isDone) (waveInit init) (2 * K + 2 * W) i).mode = .idle ∧
    (syncRun (waveLocalStep f isDone) (waveInit init) (2 * K + 2 * W) i).cur =
      syncRun f init K i := by
  rw [wavefront_simulates_sync f isDone hW init hbefore hstop]
  unfold waveExact
  have h1 : ¬ (2 * K + 2 * W < i.1) := by omega
  have h2 : ¬ (2 * K + 2 * W ≤ 2 * K + i.1) := by omega
  have h3 : ¬ (2 * K + 2 * W < 2 * K + 2 * W - 1 - i.1) := by omega
  have h4 : ¬ (2 * K + 2 * W = 2 * K + 2 * W - 1 - i.1) := by omega
  simp [h1, h2, h3, h4]

/-! ### 3.2 Concrete Radius-1 Synchronous Conveyor (`O(W)` Segment Alignment & PC Streaming) -/

/-- Cell state of the universal segment conveyor shifting `[p, p + len)` left to `[0, len)`. -/
structure ConvCell where
  src    : Bool
  inSeg  : Bool
  trig   : Bool
  pkt    : Option Bool
  dst    : Bool
  filled : Bool
  deriving DecidableEq

/-- One radius-1 synchronous tick of the universal conveyor (`pos(b_i, t) = p + 2*i - t`). -/
def convStep (L : Option ConvCell) (C : ConvCell) (R : Option ConvCell) : ConvCell :=
  let trig' : Bool :=
    match L with
    | some cL => cL.trig && C.inSeg
    | none    => false
  let launch : Option Bool := if C.trig && C.inSeg then some C.src else none
  let inc : Option Bool := R.bind ConvCell.pkt
  let arr : Option Bool := launch.orElse (fun _ => inc)
  let canAbsorb : Bool :=
    !C.filled && match L with | none => true | some cL => cL.filled
  match arr with
  | some b =>
      if canAbsorb then
        { C with trig := trig', pkt := none, dst := b, filled := true }
      else
        { C with trig := trig', pkt := some b }
  | none =>
      { C with trig := trig', pkt := none }

/-- Initial state for `conveyor` shifting `[p, p + len)` (`p + len ≤ W`). -/
def convInit {W : ℕ} (src : Fin W → Bool) (p len : ℕ) : Fin W → ConvCell :=
  fun i =>
    { src    := src i
      inSeg  := decide (p ≤ i.1 ∧ i.1 < p + len)
      trig   := decide (i.1 = p ∧ 0 < len)
      pkt    := none
      dst    := false
      filled := false }

/-- Exact space-time state of `convStep` at tick `t` and cell `i` (`p + len ≤ W`). -/
def convExact {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W)
    (t : ℕ) (i : Fin W) : ConvCell :=
  let pktAt : Option Bool :=
    if h1 : p + 1 ≤ i.1 + t ∧ (i.1 + t - (p + 1)) % 2 = 0 then
      let k := (i.1 + t - (p + 1)) / 2
      if hk : k < len ∧ k < i.1 ∧ i.1 ≤ p + k then
        some (src ⟨p + k, by omega⟩)
      else none
    else none
  let doneAt : Bool := decide (i.1 < len ∧ p + i.1 < t)
  { src    := src i
    inSeg  := decide (p ≤ i.1 ∧ i.1 < p + len)
    trig   := decide (i.1 = p + t ∧ t < len)
    pkt    := pktAt
    dst    := if h : i.1 < len ∧ p + i.1 < t then src ⟨p + i.1, by omega⟩ else false
    filled := doneAt }

/-- **Exactness of the Universal Radius-1 Conveyor (`conveyor_exact`):**
At every tick `t`, `syncRun convStep (convInit src p len) t = convExact src p len hpl t`;
in particular, at tick `t = p + len ≤ W`, cells `[0, len)` hold `src[p .. p + len)` with
`filled = true` and all cells `≥ len` have `dst = false, filled = false`! -/
theorem conveyor_exact {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W) :
    ∀ t : ℕ, syncRun convStep (convInit src p len) t = convExact src p len hpl t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun convInit convExact
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.not_lt_zero, and_false,
      decide_false, ↓reduceDIte]
    congr 1
    split_ifs with h1 hk
    · omega
    · rfl
    · rfl
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep convStep
    dsimp only
    -- Compute `trig'`, `arr`, `canAbsorb` from `convExact src p len hpl t`
    have htrig' : (match (if h : 0 < i.1 then some (convExact src p len hpl t ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.trig && (convExact src p len hpl t i).inSeg
        | none => false) = decide (i.1 = p + (t + 1) ∧ t + 1 < len) := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, convExact]
        by_cases h1 : i.1 = p + (t + 1) ∧ t + 1 < len
        · have h2 : i.1 - 1 = p + t ∧ t < len := by omega
          simp [h1, h2]
        · by_cases h2 : i.1 - 1 = p + t ∧ t < len
          · simp [h1, h2]; omega
          · simp [h1, h2]
      · simp only [hi0, ↓reduceDIte]
        have hnot : ¬ (i.1 = p + (t + 1) ∧ t + 1 < len) := by omega
        simp [hnot]
    -- Characterize `arr` = `launch.orElse inc` at tick `t`!
    -- `launch` fires iff `i = p + t ∧ t < len` (producing `some (src ⟨p + t, _⟩)` = `k = t`!).
    -- `inc` arrives iff `i + 1 < W` and `pkt(i + 1)` at `t` has `k` with `2k = (i + 1) + t - (p + 1) = i + t - p`,
    -- `k < len`, `k < i + 1`, `i + 1 ≤ p + k` (which forces `k ≠ t`, i.e., `i < p + t`!).
    -- Combined: `arr = some (src ⟨p + k, _⟩)` iff `p ≤ i + t ∧ (i + t - p) % 2 = 0 ∧ k < len ∧ k ≤ i ∧ i ≤ p + k`!
    set arrTarget : Option Bool :=
      if h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0 then
        let k := (i.1 + t - p) / 2
        if hk : k < len ∧ k ≤ i.1 ∧ i.1 ≤ p + k then
          some (src ⟨p + k, by omega⟩)
        else none
      else none
    have harr_eq : ((if (convExact src p len hpl t i).trig && (convExact src p len hpl t i).inSeg then
          some (convExact src p len hpl t i).src else none).orElse fun _ =>
          (if h : i.1 + 1 < W then some (convExact src p len hpl t ⟨i.1 + 1, h⟩) else none).bind ConvCell.pkt) =
        arrTarget := by
      dsimp only [arrTarget]
      by_cases hLch : i.1 = p + t ∧ t < len
      · have htrig : (convExact src p len hpl t i).trig = true := by simp [convExact, hLch]
        have hseg : (convExact src p len hpl t i).inSeg = true := by
          simp [convExact]; omega
        simp only [htrig, hseg, Bool.and_self, ↓reduceIte, Option.orElse_some]
        have h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0 := by omega
        have hk_eq : (i.1 + t - p) / 2 = t := by omega
        have hk : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 ≤ i.1 ∧
            i.1 ≤ p + (i.1 + t - p) / 2 := by omega
        simp only [h1, hk, convExact]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · have htrig : (convExact src p len hpl t i).trig = false := by simp [convExact, hLch]
        simp only [htrig, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.orElse_none]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, ↓reduceDIte, Option.bind_some, convExact]
          have hsub : i.1 + 1 + t - (p + 1) = i.1 + t - p := by omega
          have hcond1 : (p + 1 ≤ i.1 + 1 + t ∧ (i.1 + 1 + t - (p + 1)) % 2 = 0) ↔
              (p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0) := by omega
          by_cases h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0
          · have h1' : p + 1 ≤ i.1 + 1 + t ∧ (i.1 + 1 + t - (p + 1)) % 2 = 0 := hcond1.mpr h1
            simp only [h1, h1', hsub]
            by_cases hk : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 ≤ i.1 ∧
                i.1 ≤ p + (i.1 + t - p) / 2
            · have hk' : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 < i.1 + 1 ∧
                  i.1 + 1 ≤ p + (i.1 + t - p) / 2 := by
                refine ⟨hk.1, by omega, ?_⟩
                by_contra hgt
                have : i.1 = p + (i.1 + t - p) / 2 := by omega
                have hkt : (i.1 + t - p) / 2 = t := by omega
                exact hLch ⟨by omega, by omega⟩
              simp only [hk, hk']
            · have hk' : ¬ ((i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 < i.1 + 1 ∧
                  i.1 + 1 ≤ p + (i.1 + t - p) / 2) := by omega
              simp only [hk, hk']
          · have h1' : ¬ (p + 1 ≤ i.1 + 1 + t ∧ (i.1 + 1 + t - (p + 1)) % 2 = 0) :=
              fun h => h1 (hcond1.mp h)
            simp only [h1, h1', ↓reduceDIte]
        · simp only [hiR, ↓reduceDIte, Option.bind_none]
          symm
          split_ifs with h1 hk
          · exfalso
            have : i.1 = p + (i.1 + t - p) / 2 := by omega
            exact hLch ⟨by omega, by omega⟩
          · rfl
          · rfl
    have habsorb : (!(convExact src p len hpl t i).filled &&
        match (if h : 0 < i.1 then some (convExact src p len hpl t ⟨i.1 - 1, by omega⟩) else none) with
        | none => true
        | some cL => cL.filled) =
        decide (¬ (i.1 < len ∧ p + i.1 < t) ∧ (i.1 = 0 ∨ (i.1 - 1 < len ∧ p + (i.1 - 1) < t))) := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, convExact]
        by_cases h1 : i.1 < len ∧ p + i.1 < t <;>
        by_cases h2 : i.1 - 1 < len ∧ p + (i.1 - 1) < t <;>
        simp [h1, h2, show i.1 ≠ 0 by omega]
      · have h0 : i.1 = 0 := by omega
        simp only [h0, true_or, and_true, convExact]
        by_cases ha : 0 < len <;> by_cases hb : p < t <;> simp [ha, hb]
    rw [htrig', harr_eq, habsorb]
    unfold convExact
    dsimp only [arrTarget]
    by_cases h1 : p ≤ i.1 + t ∧ (i.1 + t - p) % 2 = 0
    · by_cases hk : (i.1 + t - p) / 2 < len ∧ (i.1 + t - p) / 2 ≤ i.1 ∧
          i.1 ≤ p + (i.1 + t - p) / 2
      · simp only [h1, hk]
        set k := (i.1 + t - p) / 2
        by_cases hki : k = i.1
        · -- Absorption case! `k = i`, so `t = p + i` and `i < len`!
          have ht_eq : t = p + i.1 := by omega
          have hcan : decide (¬ (i.1 < len ∧ p + i.1 < t) ∧
              (i.1 = 0 ∨ i.1 - 1 < len ∧ p + (i.1 - 1) < t)) = true := by
            simp only [decide_eq_true_eq]
            refine ⟨by omega, ?_⟩
            by_cases hi0 : i.1 = 0
            · exact Or.inl hi0
            · exact Or.inr ⟨by omega, by omega⟩
          simp only [hcan, ↓reduceIte]
          have hdone' : i.1 < len ∧ p + i.1 < t + 1 := by omega
          have hpkt' : (if h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 then
              if hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
                  (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
                  i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 then
                some (src ⟨p + (i.1 + (t + 1) - (p + 1)) / 2, by omega⟩)
              else none else none) = none := by
            split_ifs with h1' hk'
            · omega
            · rfl
            · rfl
          simp only [hdone', hpkt']
          simp [k, hki]
        · -- Pass-through case! `k < i`, so `p + (i - 1) ≥ t` (cannot absorb!)!
          have hcan : decide (¬ (i.1 < len ∧ p + i.1 < t) ∧
              (i.1 = 0 ∨ i.1 - 1 < len ∧ p + (i.1 - 1) < t)) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp only [hcan, Bool.false_eq_true, ↓reduceIte]
          have h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 := by omega
          have hsub' : i.1 + (t + 1) - (p + 1) = i.1 + t - p := by omega
          have hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
              (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
              i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 := by omega
          have hnot_eq : t ≠ p + i.1 := by omega
          have hdone_iff : (i.1 < len ∧ p + i.1 < t) ↔ (i.1 < len ∧ p + i.1 < t + 1) := by omega
          simp only [h1', hdone_iff, hsub']
          simp; exact ⟨h1.2, hk.1, by omega, hk.2.2⟩
      · have hnot_hit : ¬ (i.1 < len ∧ t = p + i.1) := by
          intro hc; apply hk; refine ⟨by omega, by omega, by omega⟩
        have hdone_iff : (i.1 < len ∧ p + i.1 < t) ↔ (i.1 < len ∧ p + i.1 < t + 1) := by omega
        have hpkt' : (if h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 then
            if hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
                (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
                i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 then
              some (src ⟨p + (i.1 + (t + 1) - (p + 1)) / 2, by omega⟩)
            else none else none) = none := by
          split_ifs with h1' hk'
          · exfalso; apply hk
            have hsub' : i.1 + (t + 1) - (p + 1) = i.1 + t - p := by omega
            rw [hsub'] at hk'
            exact ⟨hk'.1, by omega, hk'.2.2⟩
          · rfl
          · rfl
        simp [h1, hk, hdone_iff]; omega
    · simp only [h1, ↓reduceDIte]
      have hnot_hit : ¬ (i.1 < len ∧ t = p + i.1) := by
        intro hc; apply h1; omega
      have hdone_iff : (i.1 < len ∧ p + i.1 < t) ↔ (i.1 < len ∧ p + i.1 < t + 1) := by omega
      have hpkt' : (if h1' : p + 1 ≤ i.1 + (t + 1) ∧ (i.1 + (t + 1) - (p + 1)) % 2 = 0 then
          if hk' : (i.1 + (t + 1) - (p + 1)) / 2 < len ∧
              (i.1 + (t + 1) - (p + 1)) / 2 < i.1 ∧
              i.1 ≤ p + (i.1 + (t + 1) - (p + 1)) / 2 then
            some (src ⟨p + (i.1 + (t + 1) - (p + 1)) / 2, by omega⟩)
          else none else none) = none := by
        split_ifs with h1' hk'
        · exfalso; apply h1; omega
        · rfl
        · rfl
      simp only [hpkt', hdone_iff]

/-- Corollary: At tick `t = p + len` (or any `t ≥ p + len`), `convStep` has copied
`src[p .. p + len)` verbatim into `dst[0 .. len)` with `filled = decide (i < len)`. -/
theorem conveyor_done {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W)
    {t : ℕ} (ht : p + len ≤ t) (i : Fin W) :
    (syncRun convStep (convInit src p len) t i).filled = decide (i.1 < len) ∧
    (syncRun convStep (convInit src p len) t i).dst =
      if h : i.1 < len then src ⟨p + i.1, by omega⟩ else false := by
  rw [conveyor_exact src p len hpl t]
  unfold convExact
  by_cases hi : i.1 < len
  · have hlt : p + i.1 < t := by omega
    simp [hi, hlt]
  · simp [hi]

/-! ### 3.3 Concrete Radius-1 Synchronous Third-Splitter (`O(W)` Exact `Cap` Discovery) -/

/-- Cell state of the speed-1 vs speed-1/2 third-splitter finding `L + Cap` and `L + 2*Cap`
inside `[L, W)` where `W - L = 3 * Cap`. -/
structure ThirdCell where
  wA     : Option Bool   -- speed-1/2 rightward from `L` (`some false` = wait, `some true` = move)
  wB     : Bool          -- speed-1 leftward from `W - 1`
  wC     : Bool          -- speed-1 rightward from `L`
  wD     : Option Bool   -- speed-1/2 leftward from `W - 1`
  markC  : Bool          -- latched at `L + Cap`
  markR  : Bool          -- latched at `L + 2 * Cap`
  done0  : Bool          -- latched at cell `0` when `wB` arrives
  deriving DecidableEq

/-- One radius-1 synchronous tick of `thirdSplitStep`. -/
def thirdSplitStep (L : Option ThirdCell) (C : ThirdCell) (R : Option ThirdCell) : ThirdCell :=
  let wA' : Option Bool :=
    match C.wA with
    | some false => some true
    | _ =>
      match L with
      | some cL => if cL.wA = some true then some false else none
      | none    => none
  let wB' : Bool := match R with | some cR => cR.wB | none => false
  let wC' : Bool := match L with | some cL => cL.wC | none => false
  let wD' : Option Bool :=
    match C.wD with
    | some false => some true
    | _ =>
      match R with
      | some cR => if cR.wD = some true then some false else none
      | none    => none
  let hitC : Bool :=
    C.wB && match L with | some cL => decide (cL.wA = some true) | none => false
  let hitR : Bool :=
    decide (C.wD = some true) && match L with | some cL => cL.wC | none => false
  let hit0 : Bool := C.wB && L.isNone
  { wA := wA', wB := wB', wC := wC', wD := wD',
    markC := C.markC || hitC,
    markR := C.markR || hitR,
    done0 := C.done0 || hit0 }

/-- Initial state for `thirdSplit` on `[L, W)` with `W = L + 3 * Cap` (`1 ≤ Cap`). -/
def thirdSplitInit {W : ℕ} (L : ℕ) : Fin W → ThirdCell :=
  fun i =>
    { wA := if i.1 = L then some false else none
      wB := decide (i.1 + 1 = W)
      wC := decide (i.1 = L)
      wD := if i.1 + 1 = W then some false else none
      markC := false
      markR := false
      done0 := false }

/-- Exact space-time state of `thirdSplitStep` at tick `t` for `W = L + 3 * Cap` (`1 ≤ Cap`). -/
def thirdSplitExact {W L Cap : ℕ} (_hW : W = L + 3 * Cap) (_hCap : 1 ≤ Cap)
    (t : ℕ) (i : Fin W) : ThirdCell :=
  { wA := if i.1 = L + t / 2 then some (t % 2 == 1) else none
    wB := decide (i.1 + t + 1 = W)
    wC := decide (i.1 = L + t)
    wD := if i.1 + t / 2 + 1 = W then some (t % 2 == 1) else none
    markC := decide (i.1 = L + Cap ∧ 2 * Cap ≤ t)
    markR := decide (i.1 = L + 2 * Cap ∧ 2 * Cap ≤ t)
    done0 := decide (i.1 = 0 ∧ W ≤ t) }

/-- **Exactness of the Speed-1 vs Speed-1/2 Third-Splitter (`thirdSplit_exact`):**
For `W = L + 3 * Cap` (`1 ≤ Cap`), at tick `t = W` (when `done0` becomes `true` at cell `0`),
`markC` is `true` iff `i = L + Cap` and `markR` is `true` iff `i = L + 2 * Cap`! -/
theorem thirdSplit_exact {W L Cap : ℕ} (hW : W = L + 3 * Cap) (hCap : 1 ≤ Cap) :
    ∀ t : ℕ, syncRun thirdSplitStep (thirdSplitInit (W := W) L) t =
      thirdSplitExact hW hCap t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun thirdSplitInit thirdSplitExact
    simp only [Function.iterate_zero, id_eq, Nat.zero_div, Nat.add_zero, Nat.zero_mod,
      show (0 == 1) = false by decide, show ¬ (2 * Cap ≤ 0) by omega,
      show ¬ (W ≤ 0) by omega, and_false, decide_false]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep thirdSplitStep thirdSplitExact
    dsimp only
    congr 1
    · -- `wA'`
      by_cases h1 : i.1 = L + t / 2
      · by_cases hpar : t % 2 = 0
        · have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hmod : ((t + 1) % 2 == 1) = true := by
            have : (t + 1) % 2 = 1 := by omega
            simp [this]
          have hmod0 : (t % 2 == 1) = false := by simp [hpar]
          simp [h1, hmod0, hdiv, hmod]
        · have hmod1 : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          have hne : ¬ (i.1 = L + (t + 1) / 2) := by omega
          simp only [hne, ↓reduceIte]
          by_cases hi0 : 0 < i.1
          · have hLne : ¬ (i.1 - 1 = L + t / 2) := by omega
            simp only [hi0, ↓reduceDIte, hLne, ↓reduceIte]
            simp [h1, hmod1]
          · simp only [hi0, ↓reduceDIte]
            simp [h1, hmod1]
      · simp only [h1, ↓reduceIte]
        by_cases hi0 : 0 < i.1
        · simp only [hi0, ↓reduceDIte]
          by_cases hL : i.1 - 1 = L + t / 2 ∧ t % 2 = 1
          · have hmod1 : (t % 2 == 1) = true := by simp [hL.2]
            have hdiv : i.1 = L + (t + 1) / 2 := by omega
            have hmod0 : ((t + 1) % 2 == 1) = false := by
              have : (t + 1) % 2 = 0 := by omega
              simp [this]
            simp only [hL.1, hmod1, ↓reduceIte]
            simp [hdiv, hmod0]
          · have hnot : ¬ (i.1 = L + (t + 1) / 2) := by omega
            by_cases hL1 : i.1 - 1 = L + t / 2
            · have hmod0 : (t % 2 == 1) = false := by
                have : t % 2 = 0 := by omega
                simp [this]
              simp [hL1, hmod0, hnot]
            · simp [hL1, hnot]
        · have hnot : ¬ (i.1 = L + (t + 1) / 2) := by omega
          simp [hi0, hnot]
    · -- `wB'`
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, ↓reduceDIte]
        have : (i.1 + 1 + t + 1 = W) ↔ (i.1 + (t + 1) + 1 = W) := by omega
        simp [this]
      · have hnot : ¬ (i.1 + (t + 1) + 1 = W) := by omega
        simp [hiR, hnot]
    · -- `wC'`
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte]
        have : (i.1 - 1 = L + t) ↔ (i.1 = L + (t + 1)) := by omega
        simp [this]
      · have hnot : ¬ (i.1 = L + (t + 1)) := by omega
        simp [hi0, hnot]
    · -- `wD'`
      by_cases h1 : i.1 + t / 2 + 1 = W
      · by_cases hpar : t % 2 = 0
        · have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hmod : ((t + 1) % 2 == 1) = true := by
            have : (t + 1) % 2 = 1 := by omega
            simp [this]
          have hmod0 : (t % 2 == 1) = false := by simp [hpar]
          simp [h1, hmod0, hdiv, hmod]
        · have hmod1 : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          have hne : ¬ (i.1 + (t + 1) / 2 + 1 = W) := by omega
          simp only [hne, ↓reduceIte]
          by_cases hiR : i.1 + 1 < W
          · have hRne : ¬ (i.1 + 1 + t / 2 + 1 = W) := by omega
            simp only [hiR, ↓reduceDIte, hRne, ↓reduceIte, h1, hmod1]
            simp
          · simp only [hiR, ↓reduceDIte, h1, hmod1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, ↓reduceDIte]
          by_cases hR : i.1 + 1 + t / 2 + 1 = W ∧ t % 2 = 1
          · have hmod1 : (t % 2 == 1) = true := by simp [hR.2]
            have hdiv : i.1 + (t + 1) / 2 + 1 = W := by omega
            have hmod0 : ((t + 1) % 2 == 1) = false := by
              have : (t + 1) % 2 = 0 := by omega
              simp [this]
            simp only [hR.1, hmod1, ↓reduceIte, hdiv, hmod0]
          · have hnot : ¬ (i.1 + (t + 1) / 2 + 1 = W) := by omega
            by_cases hR1 : i.1 + 1 + t / 2 + 1 = W
            · have hmod0 : (t % 2 == 1) = false := by
                have : t % 2 = 0 := by omega
                simp [this]
              simp [hR1, hmod0, hnot]
            · simp [hR1, hnot]
        · have hnot : ¬ (i.1 + (t + 1) / 2 + 1 = W) := by omega
          simp [hiR, hnot]
    · -- `markC`
      have hhit : (decide (i.1 + t + 1 = W) &&
          match (if h : 0 < i.1 then some (if i.1 - 1 = L + t / 2 then some (t % 2 == 1) else none) else none) with
          | some opt => decide (opt = some true)
          | none => false) = decide (i.1 = L + Cap ∧ t = 2 * Cap - 1) := by
        by_cases hEq : i.1 = L + Cap ∧ t = 2 * Cap - 1
        · have hi0 : 0 < i.1 := by omega
          have hB : i.1 + t + 1 = W := by omega
          have hA : i.1 - 1 = L + t / 2 := by omega
          have hpar : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          simp only [hi0, ↓reduceDIte, hB, hA, hpar, ↓reduceIte, decide_true, Bool.and_self]
          simp [hEq]
        · simp only [hEq, decide_false]
          by_cases hB : i.1 + t + 1 = W
          · by_cases hi0 : 0 < i.1
            · simp only [hB, decide_true, Bool.true_and, hi0, ↓reduceDIte]
              by_cases hA : i.1 - 1 = L + t / 2
              · by_cases hpar : t % 2 = 1
                · exfalso; apply hEq; omega
                · have hmod0 : (t % 2 == 1) = false := by
                    have : t % 2 = 0 := by omega
                    simp [this]
                  simp [hA, hmod0]
              · simp [hA]
            · simp [hi0]
          · simp [hB]
      have hhit' : (decide (i.1 + t + 1 = W) &&
          match (if h : 0 < i.1 then
            some ({ wA := if i.1 - 1 = L + t / 2 then some (t % 2 == 1) else none,
                    wB := decide (i.1 - 1 + t + 1 = W), wC := decide (i.1 - 1 = L + t),
                    wD := if i.1 - 1 + t / 2 + 1 = W then some (t % 2 == 1) else none,
                    markC := decide (i.1 - 1 = L + Cap ∧ 2 * Cap ≤ t),
                    markR := decide (i.1 - 1 = L + 2 * Cap ∧ 2 * Cap ≤ t),
                    done0 := decide (i.1 - 1 = 0 ∧ W ≤ t) } : ThirdCell)
          else none) with
          | some cL => decide (cL.wA = some true)
          | none => false) = decide (i.1 = L + Cap ∧ t = 2 * Cap - 1) := by
        convert hhit using 2
        by_cases hi0 : 0 < i.1 <;> simp [hi0]
      rw [hhit']
      by_cases hi : i.1 = L + Cap <;> by_cases ht1 : 2 * Cap ≤ t <;> by_cases ht2 : t = 2 * Cap - 1 <;>
        simp [hi, ht1, ht2] <;> omega
    · -- `markR`
      have hhit' : (decide ((if i.1 + t / 2 + 1 = W then some (t % 2 == 1) else none) = some true) &&
          match (if h : 0 < i.1 then
            some ({ wA := if i.1 - 1 = L + t / 2 then some (t % 2 == 1) else none,
                    wB := decide (i.1 - 1 + t + 1 = W), wC := decide (i.1 - 1 = L + t),
                    wD := if i.1 - 1 + t / 2 + 1 = W then some (t % 2 == 1) else none,
                    markC := decide (i.1 - 1 = L + Cap ∧ 2 * Cap ≤ t),
                    markR := decide (i.1 - 1 = L + 2 * Cap ∧ 2 * Cap ≤ t),
                    done0 := decide (i.1 - 1 = 0 ∧ W ≤ t) } : ThirdCell)
          else none) with
          | some cL => cL.wC
          | none => false) = decide (i.1 = L + 2 * Cap ∧ t = 2 * Cap - 1) := by
        by_cases hEq : i.1 = L + 2 * Cap ∧ t = 2 * Cap - 1
        · have hi0 : 0 < i.1 := by omega
          have hD : i.1 + t / 2 + 1 = W := by omega
          have hC : i.1 - 1 = L + t := by omega
          have hpar : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          simp only [hi0, ↓reduceDIte, hD, hC, hpar, ↓reduceIte, decide_true, Bool.and_self]
          simp [hEq]
        · simp only [hEq, decide_false]
          by_cases hD : i.1 + t / 2 + 1 = W
          · by_cases hpar : t % 2 = 1
            · have hmod1 : (t % 2 == 1) = true := by simp [hpar]
              simp only [hD, hmod1, ↓reduceIte, decide_true, Bool.true_and]
              by_cases hi0 : 0 < i.1
              · simp only [hi0, ↓reduceDIte]
                have hCne : ¬ (i.1 - 1 = L + t) := by omega
                simp [hCne]
              · simp [hi0]
            · have hmod0 : (t % 2 == 1) = false := by
                have : t % 2 = 0 := by omega
                simp [this]
              simp [hD, hmod0]
          · simp [hD]
      rw [hhit']
      by_cases hi : i.1 = L + 2 * Cap <;> by_cases ht1 : 2 * Cap ≤ t <;> by_cases ht2 : t = 2 * Cap - 1 <;>
        simp [hi, ht1, ht2] <;> omega
    · -- `done0`
      by_cases hi0 : i.1 = 0
      · have hnotpos : ¬ (0 < i.1) := by omega
        simp only [hnotpos, ↓reduceDIte, Option.isNone_none, Bool.and_true]
        simp only [hi0, Nat.zero_add, true_and]
        by_cases ht1 : W ≤ t <;> by_cases ht2 : t + 1 = W <;> simp [ht1, ht2] <;> omega
      · have hpos : 0 < i.1 := by omega
        simp [hi0, hpos]

/-! ### 3.4 Generic Left-to-Right & Right-to-Left Single-Token Sweeps (`2 * W` Ticks) -/

/-- Cell state for a single-token rightward sweep with carry `C` and persistent register `R`. -/
structure SweepRCell (R C : Type*) where
  reg  : R
  fwd  : Option C   -- rightward carry token
  back : Option C   -- leftward return-value token
  deriving DecidableEq

/-- One radius-1 synchronous tick of `sweepRStep f` on `Fin W` (`2 ≤ W`). -/
def sweepRStep {R C : Type*} (f : R → C → R × C)
    (L : Option (SweepRCell R C)) (M : SweepRCell R C) (Rnb : Option (SweepRCell R C)) :
    SweepRCell R C :=
  let incFwd : Option C := L.bind SweepRCell.fwd
  let incBack : Option C := Rnb.bind SweepRCell.back
  match incFwd with
  | some c =>
      let (r', c') := f M.reg c
      match Rnb with
      | none   => { reg := r', fwd := none, back := some c' }
      | some _ => { reg := r', fwd := some c', back := incBack }
  | none =>
      { reg := M.reg, fwd := none, back := incBack }

/-- Carry sequence for left-to-right fold `sweepFoldR`. -/
def sweepCarryR {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) : ℕ → C
  | 0     => c0
  | k + 1 => if h : k < W then (f (regs ⟨k, h⟩) (sweepCarryR f c0 regs k)).2 else sweepCarryR f c0 regs k

/-- Pure functional left-to-right fold `sweepFoldR f c0 regs` returning updated array + final carry. -/
def sweepFoldR {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) :
    (Fin W → R) × C :=
  (fun i => (f (regs i) (sweepCarryR f c0 regs i.1)).1, sweepCarryR f c0 regs W)

/-- Initial state for a rightward sweep starting at cell `0` with initial carry `c0`:
cell `0` immediately processes `(regs 0, c0)` and places outgoing carry in `fwd`. -/
def sweepRInit {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) :
    Fin W → SweepRCell R C :=
  fun i =>
    if i.1 = 0 then
      let (r', c') := f (regs i) c0
      if W ≤ 1 then { reg := r', fwd := none, back := some c' }
      else { reg := r', fwd := some c', back := none }
    else
      { reg := regs i, fwd := none, back := none }

/-- Exact space-time state of `sweepRStep f` at tick `t` (`2 ≤ W`). -/
def sweepRExact {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R)
    (t : ℕ) (i : Fin W) : SweepRCell R C :=
  let carry := sweepCarryR f c0 regs
  { reg  := if i.1 ≤ t then (f (regs i) (carry i.1)).1 else regs i
    fwd  := if i.1 = t ∧ t + 1 < W then some (carry (t + 1)) else none
    back := if i.1 + t = 2 * W - 2 then some (carry W) else none }

/-- **Exactness of Generic Rightward Sweep (`sweepR_exact`):**
For ANY `f : R → C → R × C` and `2 ≤ W`, at tick `t = 2 * W - 2`, every cell `i` holds the
exact folded register `(sweepFoldR f c0 regs).1 i` and cell `0` holds `back = some (sweepFoldR f c0 regs).2`! -/
theorem sweepR_exact {R C : Type*} (f : R → C → R × C) {W : ℕ} (hW : 2 ≤ W)
    (c0 : C) (regs : Fin W → R) :
    ∀ t : ℕ, syncRun (sweepRStep f) (sweepRInit f c0 regs) t = sweepRExact f c0 regs t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun sweepRInit sweepRExact
    simp only [Function.iterate_zero, id_eq]
    by_cases hi0 : i.1 = 0
    · have hW1 : ¬ (W ≤ 1) := by omega
      have h01 : 0 + 1 < W := by omega
      have hback : ¬ (0 = 2 * W - 2) := by omega
      have hcarry0 : sweepCarryR f c0 regs 0 = c0 := rfl
      have hcarry1 : sweepCarryR f c0 regs 1 = (f (regs i) c0).2 := by
        unfold sweepCarryR
        have hlt : 0 < W := by omega
        simp only [hlt, dite_true, hcarry0]
        rw [show (⟨0, hlt⟩ : Fin W) = i from Fin.ext hi0.symm]
      simp [hi0, hW1, h01, hback, hcarry0, hcarry1]
    · have hnotle : ¬ (i.1 ≤ 0) := by omega
      have hback : ¬ (i.1 = 2 * W - 2) := by omega
      simp [hi0, hnotle, hback]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep sweepRStep
    dsimp only
    set carry := sweepCarryR f c0 regs
    have hback_inc : (if h : i.1 + 1 < W then some (sweepRExact f c0 regs t ⟨i.1 + 1, h⟩) else none).bind
        SweepRCell.back = if i.1 + (t + 1) = 2 * W - 2 ∧ i.1 + 1 < W then some (carry W) else none := by
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true, Option.bind_some, sweepRExact, and_true]
        have heq : (i.1 + 1 + t = 2 * W - 2) ↔ (i.1 + (t + 1) = 2 * W - 2) := by omega
        simp [heq, carry]
      · simp [hiR]
    have hfwd_inc : (if h : 0 < i.1 then some (sweepRExact f c0 regs t ⟨i.1 - 1, by omega⟩) else none).bind
        SweepRCell.fwd = if i.1 = t + 1 ∧ t + 1 < W then some (carry (t + 1)) else none := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, dite_true, Option.bind_some, sweepRExact]
        have heq : (i.1 - 1 = t ∧ t + 1 < W) ↔ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [heq, carry]
      · have hnot : ¬ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [hi0, hnot]
    rw [hfwd_inc, hback_inc]
    unfold sweepRExact
    by_cases hhit : i.1 = t + 1 ∧ t + 1 < W
    · have hhit_eq : (if i.1 = t + 1 ∧ t + 1 < W then some (carry (t + 1)) else none) =
          some (carry (t + 1)) := by simp [hhit]
      rw [hhit_eq]
      dsimp only
      have hnotle : ¬ (i.1 ≤ t) := by omega
      have hle' : i.1 ≤ t + 1 := by omega
      simp only [hnotle, hle', ite_false, ite_true]
      have hcarry_next : (f (regs i) (carry (t + 1))).2 = carry (t + 1 + 1) := by
        dsimp only [carry]; conv_rhs => rw [sweepCarryR]
        simp only [hhit.2, dite_true]
        rw [show (⟨t + 1, hhit.2⟩ : Fin W) = i from Fin.ext hhit.1.symm]
      by_cases hiR : i.1 + 1 < W
      · have ht2 : t + 1 + 1 < W := by omega
        have hback_ne : ¬ (i.1 + (t + 1) = 2 * W - 2) := by omega
        simp only [hiR, dite_true, ht2, hback_ne, false_and, ite_false, hcarry_next, carry]
        simp [hhit.1]
      · have hnot2 : ¬ (t + 1 + 1 < W) := by omega
        have hback_eq : i.1 + (t + 1) = 2 * W - 2 := by omega
        have hW_eq : t + 1 + 1 = W := by omega
        simp only [hiR, dite_false, hnot2, and_false, hback_eq, ite_true, ite_false, hcarry_next,
          carry]
        rw [hhit.1, hW_eq]
    · have hhit_eq : (if i.1 = t + 1 ∧ t + 1 < W then some (carry (t + 1)) else none) = none := by
        simp [hhit]
      rw [hhit_eq]
      dsimp only
      have hle_iff : (i.1 ≤ t) ↔ (i.1 ≤ t + 1) := by
        constructor <;> intro h
        · omega
        · by_contra hc; apply hhit; exact ⟨by omega, by omega⟩
      have hnot_fwd : ¬ (i.1 = t + 1 ∧ t + 1 + 1 < W) := fun h => hhit ⟨h.1, by omega⟩
      have hback_iff : (i.1 + (t + 1) = 2 * W - 2 ∧ i.1 + 1 < W) ↔
          (i.1 + (t + 1) = 2 * W - 2) := by
        constructor
        · exact And.left
        · intro h; refine ⟨h, ?_⟩
          by_contra hc; apply hhit; exact ⟨by omega, by omega⟩
      simp only [hle_iff, hnot_fwd, hback_iff, ite_false, carry]

/-- Cell state for a single-token leftward sweep (trigger rightward to `W - 1`, fold leftward
to `0` returning final carry at tick `2 * W - 2`). -/
structure SweepLCell (R C : Type*) where
  reg  : R
  goR  : Bool
  back : Option C
  deriving DecidableEq

/-- Carry sequence for right-to-left fold `sweepFoldL`. -/
def sweepCarryL {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) : ℕ → C
  | 0     => c0
  | k + 1 => if h : W - 1 - k < W then (f (regs ⟨W - 1 - k, h⟩) (sweepCarryL f c0 regs k)).2 else sweepCarryL f c0 regs k

/-- Pure functional right-to-left fold `sweepFoldL f c0 regs` returning updated array + final carry. -/
def sweepFoldL {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R) :
    (Fin W → R) × C :=
  (fun i => (f (regs i) (sweepCarryL f c0 regs (W - 1 - i.1))).1, sweepCarryL f c0 regs W)

/-- One radius-1 synchronous tick of `sweepLStep f c0`. -/
def sweepLStep {R C : Type*} (f : R → C → R × C) (c0 : C)
    (L : Option (SweepLCell R C)) (M : SweepLCell R C) (Rnb : Option (SweepLCell R C)) :
    SweepLCell R C :=
  let incGo : Bool := match L with | some cL => cL.goR | none => false
  let incBack : Option C := Rnb.bind SweepLCell.back
  if incGo then
    match Rnb with
    | none =>
        let (r', c') := f M.reg c0
        { reg := r', goR := false, back := some c' }
    | some _ => { reg := M.reg, goR := true, back := none }
  else
    match incBack with
    | some c =>
        let (r', c') := f M.reg c
        { reg := r', goR := false, back := some c' }
    | none => { reg := M.reg, goR := false, back := none }

def sweepLInit {R C : Type*} {W : ℕ} (regs : Fin W → R) : Fin W → SweepLCell R C :=
  fun i => { reg := regs i, goR := decide (i.1 = 0), back := none }

def sweepLExact {R C : Type*} (f : R → C → R × C) {W : ℕ} (c0 : C) (regs : Fin W → R)
    (t : ℕ) (i : Fin W) : SweepLCell R C :=
  let carry := sweepCarryL f c0 regs
  { reg  := if 2 * W - 2 - i.1 ≤ t then (f (regs i) (carry (W - 1 - i.1))).1 else regs i
    goR  := decide (i.1 = t ∧ t + 1 < W)
    back := if i.1 + t = 2 * W - 2 ∧ W - 1 ≤ t then some (carry (W - i.1)) else none }

/-- **Exactness of Generic Leftward Sweep (`sweepL_exact`):**
For ANY `f : R → C → R × C` and `2 ≤ W`, at tick `t = 2 * W - 2`, every cell `i` holds
`(sweepFoldL f c0 regs).1 i` and cell `0` holds `back = some (sweepFoldL f c0 regs).2`! -/
theorem sweepL_exact {R C : Type*} (f : R → C → R × C) {W : ℕ} (hW : 2 ≤ W)
    (c0 : C) (regs : Fin W → R) :
    ∀ t : ℕ, syncRun (sweepLStep f c0) (sweepLInit regs) t = sweepLExact f c0 regs t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun sweepLInit sweepLExact
    simp only [Function.iterate_zero, id_eq]
    have h1 : ¬ (2 * W - 2 - i.1 ≤ 0) := by omega
    have h2 : 0 + 1 < W := by omega
    have h3 : ¬ (W - 1 ≤ 0) := by omega
    simp [h1, h2, h3]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep sweepLStep
    dsimp only
    set carry := sweepCarryL f c0 regs
    have hgo_inc : (match (if h : 0 < i.1 then some (sweepLExact f c0 regs t ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.goR | none => false) = decide (i.1 = t + 1 ∧ t + 1 < W) := by
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, sweepLExact]
        have : (i.1 - 1 = t ∧ t + 1 < W) ↔ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [this]
      · have hnot : ¬ (i.1 = t + 1 ∧ t + 1 < W) := by omega
        simp [hi0, hnot]
    have hback_inc : (if h : i.1 + 1 < W then some (sweepLExact f c0 regs t ⟨i.1 + 1, h⟩) else none).bind
        SweepLCell.back =
        if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W then
          some (carry (W - 1 - i.1))
        else none := by
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true, Option.bind_some, sweepLExact, and_true]
        have heq : i.1 + 1 + t = i.1 + (t + 1) := by omega
        have hsub : W - (i.1 + 1) = W - 1 - i.1 := by omega
        simp [heq, hsub, carry]
      · simp [hiR]
    rw [hgo_inc, hback_inc]
    unfold sweepLExact
    by_cases hgo : i.1 = t + 1 ∧ t + 1 < W
    · simp only [decide_eq_true hgo, ite_true]
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true]
        have h1 : ¬ (2 * W - 2 - i.1 ≤ t) := by omega
        have h2 : ¬ (2 * W - 2 - i.1 ≤ t + 1) := by omega
        have h3 : t + 1 + 1 < W := by omega
        have h4 : ¬ (i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1) := by omega
        simp only [h1, h2, h4, ite_false]
        simp [h3, hgo.1]
      · -- Hit right wall `i = W - 1` at `t + 1 = W - 1`!
        simp only [hiR, dite_false]
        have h1 : ¬ (2 * W - 2 - i.1 ≤ t) := by omega
        have h2 : 2 * W - 2 - i.1 ≤ t + 1 := by omega
        have h3 : ¬ (t + 1 + 1 < W) := by omega
        have h4 : i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1 := by omega
        have hzero : W - 1 - i.1 = 0 := by omega
        have hone : W - i.1 = 1 := by omega
        have hc0 : carry 0 = c0 := rfl
        have hc1 : carry 1 = (f (regs i) c0).2 := by
          dsimp only [carry]; rw [sweepCarryL]
          have hlt : W - 1 - 0 < W := by omega
          simp only [hlt, dite_true]
          rw [show (⟨W - 1 - 0, hlt⟩ : Fin W) = i from Fin.ext (by dsimp only; omega)]
          rfl
        simp only [h1, h2, h3, h4, hzero, hone, hc0, hc1, and_self, and_false, decide_false,
          ite_true, ite_false, carry]
    · simp only [decide_eq_false hgo, Bool.false_eq_true, ite_false]
      have hnot_go : ¬ (i.1 = t + 1 ∧ t + 1 + 1 < W) := fun h => hgo ⟨h.1, by omega⟩
      by_cases hbk : i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W
      · have hbk_eq : (if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W then
            some (carry (W - 1 - i.1)) else none) = some (carry (W - 1 - i.1)) := by simp [hbk]
        rw [hbk_eq]
        dsimp only
        have h1 : ¬ (2 * W - 2 - i.1 ≤ t) := by omega
        have h2 : 2 * W - 2 - i.1 ≤ t + 1 := by omega
        have h4 : i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1 := by omega
        have hstep : (f (regs i) (carry (W - 1 - i.1))).2 = carry (W - i.1) := by
          dsimp only [carry]
          have heqW : W - i.1 = (W - 1 - i.1) + 1 := by omega
          rw [heqW, sweepCarryL]
          have hlt : W - 1 - (W - 1 - i.1) < W := by omega
          simp only [hlt, dite_true]
          rw [show (⟨W - 1 - (W - 1 - i.1), hlt⟩ : Fin W) = i from Fin.ext (by dsimp only; omega)]
        simp only [h1, h2, hnot_go, h4, hstep, and_self, decide_false, ite_true, ite_false, carry]
      · have hbk_eq : (if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t ∧ i.1 + 1 < W then
            some (carry (W - 1 - i.1)) else none) = none := by
          split_ifs
          rfl
        rw [hbk_eq]
        dsimp only
        have hle_iff : (2 * W - 2 - i.1 ≤ t) ↔ (2 * W - 2 - i.1 ≤ t + 1) := by
          constructor <;> intro h
          · omega
          · by_contra hc
            by_cases hiR : i.1 + 1 < W
            · apply hbk; exact ⟨by omega, by omega, hiR⟩
            · apply hgo; exact ⟨by omega, by omega⟩
        have hnot_bk : (if i.1 + (t + 1) = 2 * W - 2 ∧ W - 1 ≤ t + 1 then
            some (carry (W - i.1)) else none) = none := by
          split_ifs with h
          · exfalso
            by_cases hiR : i.1 + 1 < W
            · exact hbk ⟨h.1, by omega, hiR⟩
            · exact hgo ⟨by omega, by omega⟩
          · rfl
        simp only [hle_iff, hnot_go, decide_false]
        rw [hnot_bk]

/-! ### 3.5 Concrete Radius-1 Synchronous `BjShift` (`O(W)` Exact `N`-Cell Shift & Mask) -/

/-- Mode for `BjShift`: shift left by `N`, shift right by `N`, fill `N` ones into mask,
or consume the first `N` delimiter flags (`val = true`) left-to-right (for `paramAt`/`myRulesAt`). -/
inductive ShiftMode : Type
  | shiftLeft    : ShiftMode
  | shiftRight   : ShiftMode
  | fillMask     : ShiftMode
  | consumeDelim : ShiftMode
  deriving DecidableEq, Repr

instance : Fintype ShiftMode where
  elems := {.shiftLeft, .shiftRight, .fillMask, .consumeDelim}
  complete x := by cases x <;> simp

/-- Cell state for `bjShiftStep`: runs `bjTick` simultaneously with rightward shift waves
spaced by 2 cells (`pos(wave_k, t) = t - 2*k`), stopping when `bj.d 0 = 0` sends `stopR` to `W - 1`. -/
structure BjShiftCell where
  isZero : Bool          -- true iff cell index `i = 0`
  d      : Fin 3
  b      : Bool
  parity : Bool          -- `false` = even tick (`inject`), `true` = odd tick
  val    : Bool          -- primary bit track being shifted/filled
  val2   : Bool          -- secondary bit track (shifted in lockstep on `shiftRight`!)
  tok    : Option (Bool × Bool) -- rightward shift wave carrying `(b1, b2)`
  stopR  : Bool          -- rightward stop marker launched at `t = 2 * N`
  done0  : Bool          -- true at cell `0` once `stopR` has swept to `W - 1` and returned
  deriving DecidableEq

/-- One radius-1 synchronous tick of `bjShiftStep mode` (using exact `bjTick` dynamics!). -/
def bjShiftStep (mode : ShiftMode)
    (L : Option BjShiftCell) (C : BjShiftCell) (R : Option BjShiftCell) : BjShiftCell :=
  let inject : Bool := !C.parity
  let effB : Bool := if C.isZero && inject && decide (C.d ≠ 0) then true else C.b
  let dR : Fin 3 := match R with | some cR => cR.d | none => 0
  let d' : Fin 3 :=
    if effB then
      if C.d = 2 then 1 else if dR = 0 then 0 else 2
    else C.d
  let b' : Bool :=
    match L with
    | none => false
    | some cL =>
        let effBL : Bool := if cL.isZero && (!cL.parity) && decide (cL.d ≠ 0) then true else cL.b
        effBL && decide (cL.d = 1) && decide (C.d ≠ 0)
  -- Shift-wave token arrival: cell `0` injects on even ticks when `C.d ≠ 0`; cell `i > 0` receives `L.tok`.
  let incTok : Option (Bool × Bool) :=
    if C.isZero then
      if inject && decide (C.d ≠ 0) then
        match mode with
        | .shiftLeft    => some (false, false)
        | .shiftRight   => some (false, false)
        | .fillMask     => some (true, false)
        | .consumeDelim => some (false, false)
      else none
    else
      L.bind BjShiftCell.tok
  let (val', val2', tok') : Bool × Bool × Option (Bool × Bool) :=
    match incTok with
    | none => (C.val, C.val2, none)
    | some (b1, b2) =>
        match mode with
        | .shiftLeft =>
            let vR : Bool := match R with | some cR => cR.val | none => false
            (vR, C.val2, some (false, false))
        | .shiftRight =>
            (b1, b2, some (C.val, C.val2))
        | .fillMask =>
            (b1, C.val2, some (C.val, false))
        | .consumeDelim =>
            if C.val then (false, C.val2, none) else (false, C.val2, some (false, false))
  -- Stop & done signals: when `C.isZero && inject && C.d = 0 && !C.done0`, send `stopR` rightward!
  let stopR' : Bool :=
    if C.isZero then (inject && decide (C.d = 0) && !C.stopR && !C.done0)
    else match L with | some cL => cL.stopR | none => false
  let done0' : Bool :=
    C.done0 || (match R with | some cR => cR.done0 | none => C.stopR)
  { C with d := d', b := b', parity := !C.parity, val := val', val2 := val2',
           tok := tok', stopR := stopR', done0 := done0' }

/-- Initial state for `bjShiftStep` with valid `BjState` `st0` (`bjVal W st0 = N`) and bit arrays `v1, v2`. -/
def bjShiftInit {W : ℕ} (st0 : BjState) (v1 v2 : Fin W → Bool) : Fin W → BjShiftCell :=
  fun i =>
    { isZero := decide (i.1 = 0)
      d := st0.d i.1
      b := st0.b i.1
      parity := false
      val := v1 i
      val2 := v2 i
      tok := none
      stopR := false
      done0 := false }

/-- Pure `k`-step iterate of `bjTick` alternating `true, false, true, false, ...`. -/
def bjIter (st0 : BjState) : ℕ → BjState
  | 0     => st0
  | t + 1 => bjTick (t % 2 == 0) (bjIter st0 t)

theorem bjIter_even (st0 : BjState) (k : ℕ) :
    bjIter st0 (2 * k) = bjDoubleTick^[k] st0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, bjIter, bjIter, ih,
      Function.iterate_succ_apply']
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    simp [h1, h2, bjDoubleTick]

/-- The `(d, b, parity)` projection of `bjShiftStep` tracks `bjIter st0 t` identically! -/
theorem bjShift_tracks_bjIter (mode : ShiftMode) {W : ℕ} (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (v1 v2 : Fin W → Bool) :
    ∀ (t : ℕ) (i : Fin W),
      let c := syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2) t i
      c.isZero = decide (i.1 = 0) ∧
      c.parity = (t % 2 == 1) ∧
      c.d = (bjIter st0 t).d i.1 ∧
      c.b = (bjIter st0 t).b i.1 := by
  have hV_iter : ∀ t : ℕ, BjValid W (bjIter st0 t) ∧
      (bjIter st0 t).b 0 = false ∧
      (t % 2 = 0 → (bjIter st0 t).b 1 = false) := by
    intro t
    induction t with
    | zero => exact ⟨hV, hb0, fun _ => hb1⟩
    | succ t ih =>
      obtain ⟨hVt, hb0t, hb1t⟩ := ih
      unfold bjIter
      by_cases hpar : t % 2 = 0
      · have hmod : (t % 2 == 0) = true := by simp [hpar]
        rw [hmod]
        obtain ⟨hV', hb0', _, _⟩ := bjTick_spec (bjIter st0 t) true hVt (fun _ => ⟨hb0t, hb1t hpar⟩)
        exact ⟨hV', hb0', fun h => by omega⟩
      · have hmod : (t % 2 == 0) = false := by
          have : t % 2 = 1 := by omega
          simp [this]
        rw [hmod]
        obtain ⟨hV', hb0', hb1', _⟩ := bjTick_spec (bjIter st0 t) false hVt (fun h => by cases h)
        exact ⟨hV', hb0', fun _ => hb1' rfl hb0t⟩
  intro t
  induction t with
  | zero =>
    intro i; simp [syncRun, bjShiftInit, bjIter]
  | succ t ih =>
    intro i
    rw [syncRun_succ]
    generalize hcur : syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2) t = cur at ih ⊢
    unfold syncStep bjShiftStep
    dsimp only
    obtain ⟨hiz, hpar, hd, hb⟩ := ih i
    have hpar_not : (!(t % 2 == 1)) = (t % 2 == 0) := by
      by_cases h : t % 2 = 0
      · simp [h]
      · have : t % 2 = 1 := by omega
        simp [this]
    have hpar_succ : (!(t % 2 == 1)) = ((t + 1) % 2 == 1) := by
      by_cases h : t % 2 = 0
      · have h1 : (t + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : t % 2 = 1 := by omega
        have h2 : (t + 1) % 2 = 0 := by omega
        simp [h1, h2]
    have hdR_eq : (match (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none) with
        | some cR => cR.d | none => 0) = (bjIter st0 t).d (i.1 + 1) := by
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true]; exact (ih ⟨i.1 + 1, hiR⟩).2.2.1
      · simp only [hiR, dite_false]
        exact ((hV_iter t).1.1 (i.1 + 1) (by omega)).1.symm
    refine ⟨hiz, by rw [hpar, hpar_succ], ?_, ?_⟩
    · -- `d'`
      rw [hiz, hpar, hpar_not, hd, hb, hdR_eq, bjIter]
      unfold bjTick
      dsimp only
      by_cases hi0 : i.1 = 0
      · by_cases hmod : t % 2 = 0 <;> by_cases hd0 : (bjIter st0 t).d 0 = 0 <;>
          simp [hi0, hmod, hd0]
      · simp [hi0]
    · -- `b'`
      rw [bjIter]
      unfold bjTick
      dsimp only
      by_cases hi0 : 0 < i.1
      · have hne0 : i.1 ≠ 0 := by omega
        obtain ⟨hizL, hparL, hdL, hbL⟩ := ih ⟨i.1 - 1, by omega⟩
        simp only [hi0, dite_true, hne0, ite_false, hizL, hparL, hpar_not, hdL, hbL, hd]
        by_cases h1 : i.1 - 1 = 0
        · by_cases hmod : t % 2 = 0 <;> by_cases hd0 : (bjIter st0 t).d 0 = 0 <;>
            simp [h1, hmod, hd0]
        · simp [h1]
      · have h0 : i.1 = 0 := by omega
        simp [h0]

/-! ### 3.6 Concrete 8-Phase Radius-1 Synchronous Pipeline (`Pipe8` for `HornerMul` & `SRTDiv`) -/

/-- Cell state of the generic 8-phase `(val, nb1, nb2, nb3)` radius-1 synchronous pipeline. -/
@[ext] structure Pipe8Cell (PVal BVal : Type*) where
  phase  : Fin 8
  active : Bool
  val    : PVal
  nb1    : PVal
  nb2    : PVal
  nb3    : PVal
  bcast  : Option BVal
  deriving DecidableEq

/-- One radius-1 synchronous tick of the 8-phase pipeline with:
- `defaultVal : PVal` (boundary value at left of cell `0`),
- `selectBcast : PVal → PVal → PVal → PVal → BVal` (computed at top cell `R = none`),
- `updateVal : BVal → PVal → PVal → PVal → PVal → PVal` (left-radius-3 update!). -/
def pipe8Step {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    (L : Option (Pipe8Cell PVal BVal)) (C : Pipe8Cell PVal BVal)
    (R : Option (Pipe8Cell PVal BVal)) : Pipe8Cell PVal BVal :=
  let nextPhase : Fin 8 := ⟨(C.phase.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩
  if !C.active then
    match R with
    | none =>
        -- Top cell `W - 1` starts round 0 immediately at tick 0!
        let g := selectBcast C.val C.nb1 C.nb2 C.nb3
        { C with active := true, phase := ⟨1, by omega⟩,
                 val := updateVal g C.val C.nb1 C.nb2 C.nb3, bcast := some g }
    | some cR =>
        match cR.bcast with
        | some g =>
            { C with active := true, phase := ⟨1, by omega⟩,
                     val := updateVal g C.val C.nb1 C.nb2 C.nb3, bcast := some g }
        | none => C
  else
    match C.phase.1 with
    | 0 =>
        let gOpt : Option BVal :=
          match R with
          | none    => some (selectBcast C.val C.nb1 C.nb2 C.nb3)
          | some cR => cR.bcast
        match gOpt with
        | some g =>
            { C with phase := nextPhase,
                     val := updateVal g C.val C.nb1 C.nb2 C.nb3, bcast := some g }
        | none => { C with phase := nextPhase, bcast := none }
    | 2 =>
        let vL := match L with | some cL => cL.val | none => defaultVal
        { C with phase := nextPhase, nb1 := vL, bcast := none }
    | 4 =>
        let vL := match L with | some cL => cL.nb1 | none => defaultVal
        { C with phase := nextPhase, nb2 := vL, bcast := none }
    | 6 =>
        let vL := match L with | some cL => cL.nb2 | none => defaultVal
        { C with phase := nextPhase, nb3 := vL, bcast := none }
    | _ =>
        { C with phase := nextPhase, bcast := none }

/-- Pure synchronous round-by-round specification of `Pipe8` on `Fin M` (`1 ≤ M`):
each round computes `g = selectBcast` at top cell `M - 1`, then updates every cell `i`
from `(g, cur i, cur (i-1), cur (i-2), cur (i-3))`. -/
def pipe8Round {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (_hM : 1 ≤ M) (cur : Fin M → PVal) : Fin M → PVal :=
  let getAt (k : ℤ) : PVal :=
    if h : 0 ≤ k ∧ k < (M : ℤ) then cur ⟨k.toNat, by omega⟩ else defaultVal
  let g := selectBcast (getAt (M - 1)) (getAt (M - 2)) (getAt (M - 3)) (getAt (M - 4))
  fun i => updateVal g (getAt i.1) (getAt (i.1 - 1)) (getAt (i.1 - 2)) (getAt (i.1 - 3))

def pipe8Spec {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (hM : 1 ≤ M) (init : Fin M → PVal) (k : ℕ) : Fin M → PVal :=
  (pipe8Round defaultVal selectBcast updateVal hM)^[k] init

/-- Initial `Pipe8Cell` configuration with pre-loaded `(val, nb1, nb2, nb3)` from `init`. -/
def pipe8Init {PVal BVal : Type*} (defaultVal : PVal) {M : ℕ} (init : Fin M → PVal) :
    Fin M → Pipe8Cell PVal BVal :=
  let getAt (k : ℤ) : PVal :=
    if h : 0 ≤ k ∧ k < (M : ℤ) then init ⟨k.toNat, by omega⟩ else defaultVal
  fun i =>
    { phase := ⟨0, by omega⟩
      active := false
      val := getAt i.1
      nb1 := getAt (i.1 - 1)
      nb2 := getAt (i.1 - 2)
      nb3 := getAt (i.1 - 3)
      bcast := none }

/-- Exact space-time state of `pipe8Step` at tick `t` and cell `i : Fin M` (`1 ≤ M`). -/
def pipe8Exact {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (hM : 1 ≤ M) (init : Fin M → PVal) (t : ℕ) (i : Fin M) : Pipe8Cell PVal BVal :=
  let d := M - 1 - i.1
  let getSpec (r : ℕ) (k : ℤ) : PVal :=
    if h : 0 ≤ k ∧ k < (M : ℤ) then pipe8Spec defaultVal selectBcast updateVal hM init r ⟨k.toNat, by omega⟩
    else defaultVal
  if t ≤ d then
    pipe8Init defaultVal init i
  else
    let dt := t - d
    let k := (dt - 1) / 8
    let ph := dt % 8
    let rVal := k + 1
    let rNb1 := if 3 ≤ ph ∨ ph = 0 then k + 1 else k
    let rNb2 := if 5 ≤ ph ∨ ph = 0 then k + 1 else k
    let rNb3 := if 7 ≤ ph ∨ ph = 0 then k + 1 else k
    let g := selectBcast (getSpec k (M - 1)) (getSpec k (M - 2)) (getSpec k (M - 3)) (getSpec k (M - 4))
    { phase  := ⟨ph, Nat.mod_lt _ (by omega)⟩
      active := true
      val    := getSpec rVal i.1
      nb1    := getSpec rNb1 (i.1 - 1)
      nb2    := getSpec rNb2 (i.1 - 2)
      nb3    := getSpec rNb3 (i.1 - 3)
      bcast  := if ph = 1 then some g else none }

/-- **Exactness of the 8-Phase Radius-1 Synchronous Pipeline (`pipe8_exact`):**
At EVERY tick `t` and EVERY cell `i : Fin M`, `pipe8Step` equals `pipe8Exact`!
In particular, after `t = 8 * K + M - 1` ticks (specifically at `t = 8 * K + (M - 1 - i)` + 1,
or frozen at round `K` via `val` at `t = 8 * K + (M - 1 - i) + 1`), cell `i` holds the
**EXACT** `K`-round iterate `pipe8Spec ... init K i`! -/
theorem pipe8_exact {PVal BVal : Type*} (defaultVal : PVal)
    (selectBcast : PVal → PVal → PVal → PVal → BVal)
    (updateVal : BVal → PVal → PVal → PVal → PVal → PVal)
    {M : ℕ} (hM : 1 ≤ M) (init : Fin M → PVal) :
    ∀ t : ℕ, syncRun (pipe8Step defaultVal selectBcast updateVal) (pipe8Init defaultVal init) t =
      pipe8Exact defaultVal selectBcast updateVal hM init t := by
  intro t
  induction t with
  | zero =>
    funext i
    unfold syncRun pipe8Exact
    simp only [Function.iterate_zero, id_eq, Nat.zero_le, ↓reduceIte]
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    unfold syncStep pipe8Step
    dsimp only
    set d := M - 1 - i.1
    let getSpec (r : ℕ) (k : ℤ) : PVal :=
      if h : 0 ≤ k ∧ k < (M : ℤ) then pipe8Spec defaultVal selectBcast updateVal hM init r ⟨k.toNat, by omega⟩
      else defaultVal
    have hspec_succ : ∀ (k : ℕ) (j : Fin M),
        pipe8Spec defaultVal selectBcast updateVal hM init (k + 1) j =
          updateVal (selectBcast (getSpec k (M - 1)) (getSpec k (M - 2)) (getSpec k (M - 3)) (getSpec k (M - 4)))
            (getSpec k j.1) (getSpec k (j.1 - 1)) (getSpec k (j.1 - 2)) (getSpec k (j.1 - 3)) := by
      intro k j; simp [pipe8Spec, Function.iterate_succ_apply', pipe8Round, getSpec]
    by_cases hlt : t < d
    · -- Still waiting (`t + 1 ≤ d`): neither top cell nor has `R.bcast = some`!
      have hiR : i.1 + 1 < M := by omega
      have hC : pipe8Exact defaultVal selectBcast updateVal hM init t i = pipe8Init defaultVal init i := by
        unfold pipe8Exact; simp [show t ≤ M - 1 - i.1 by omega]
      have hR_le : t ≤ M - 1 - (i.1 + 1) := by omega
      have hR : pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 + 1, hiR⟩ =
          pipe8Init defaultVal init ⟨i.1 + 1, hiR⟩ := by
        unfold pipe8Exact; simp [hR_le]
      simp only [hiR, ↓reduceDIte, hC, hR, pipe8Init, Bool.not_false, ↓reduceIte]
      unfold pipe8Exact
      simp [show t + 1 ≤ M - 1 - i.1 by omega, pipe8Init]
    · by_cases heq : t = d
      · -- Exact activation tick `t = d` → becomes `active := true, phase := 1, val := round 1 i`!
        have hC : pipe8Exact defaultVal selectBcast updateVal hM init t i = pipe8Init defaultVal init i := by
          unfold pipe8Exact; simp [show t ≤ M - 1 - i.1 by omega]
        set g0 := selectBcast (getSpec 0 (M - 1)) (getSpec 0 (M - 2)) (getSpec 0 (M - 3)) (getSpec 0 (M - 4))
        have hval1 : updateVal g0 (pipe8Init (BVal := BVal) defaultVal init i).val
            (pipe8Init (BVal := BVal) defaultVal init i).nb1
            (pipe8Init (BVal := BVal) defaultVal init i).nb2
            (pipe8Init (BVal := BVal) defaultVal init i).nb3 = getSpec 1 i.1 := by
          have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (M : ℤ) := by omega
          have hget1 : getSpec 1 i.1 = pipe8Spec defaultVal selectBcast updateVal hM init 1 i := by
            simp [getSpec, hi_in]
          rw [hget1, show (1 : ℕ) = 0 + 1 from rfl, hspec_succ 0 i]
          simp only [g0, getSpec, pipe8Init, pipe8Spec, Function.iterate_zero, id_eq]
        by_cases hiR : i.1 + 1 < M
        · -- Non-top cell: `R` is at `dt = t - (d - 1) = 1`, so `R.bcast = some g0`!
          have hR_gt : ¬ (t ≤ M - 1 - (i.1 + 1)) := by omega
          have hR_dt : t - (M - 1 - (i.1 + 1)) = 1 := by omega
          have hR_bc : (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 + 1, hiR⟩).bcast =
              some g0 := by
            unfold pipe8Exact
            simp only [hR_gt, ite_false, hR_dt, Nat.sub_self, Nat.zero_div,
              show 1 % 8 = 1 by decide, ite_true, g0, getSpec]
          have hC_act : (pipe8Init (BVal := BVal) defaultVal init i).active = false := rfl
          simp only [hiR, dite_true, hC, hC_act, Bool.not_false, ite_true, hR_bc, hval1]
          unfold pipe8Exact
          have hgt' : ¬ (t + 1 ≤ M - 1 - i.1) := by omega
          have hdt' : t + 1 - (M - 1 - i.1) = 1 := by omega
          simp only [hgt', ite_false, hdt', Nat.sub_self, Nat.zero_div, show 1 % 8 = 1 by decide,
            show ¬ (3 ≤ 1 ∨ 1 = 0) by decide, show ¬ (5 ≤ 1 ∨ 1 = 0) by decide,
            show ¬ (7 ≤ 1 ∨ 1 = 0) by decide, ite_true, ite_false]
          simp only [pipe8Init, getSpec, pipe8Spec, Function.iterate_zero, id_eq, g0]
        · -- Top cell `i = M - 1`, `t = 0`: computes `g0` locally!
          have hM1 : ((i.1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
          have hM2 : ((i.1 : ℕ) : ℤ) - 1 = (M : ℤ) - 2 := by omega
          have hM3 : ((i.1 : ℕ) : ℤ) - 2 = (M : ℤ) - 3 := by omega
          have hM4 : ((i.1 : ℕ) : ℤ) - 3 = (M : ℤ) - 4 := by omega
          have hg0_eq : selectBcast (pipe8Init (BVal := BVal) defaultVal init i).val
              (pipe8Init (BVal := BVal) defaultVal init i).nb1
              (pipe8Init (BVal := BVal) defaultVal init i).nb2
              (pipe8Init (BVal := BVal) defaultVal init i).nb3 = g0 := by
            dsimp only [g0, getSpec, pipe8Init, pipe8Spec]
            simp only [Function.iterate_zero, id_eq]
            rw [hM2, hM3, hM4, hM1]
          have hC_act : (pipe8Init (BVal := BVal) defaultVal init i).active = false := rfl
          simp only [hiR, dite_false, hC, hC_act, Bool.not_false, ite_true, hg0_eq, hval1]
          unfold pipe8Exact
          have hgt' : ¬ (t + 1 ≤ M - 1 - i.1) := by omega
          have hdt' : t + 1 - (M - 1 - i.1) = 1 := by omega
          simp only [hgt', ite_false, hdt', Nat.sub_self, Nat.zero_div, show 1 % 8 = 1 by decide,
            show ¬ (3 ≤ 1 ∨ 1 = 0) by decide, show ¬ (5 ≤ 1 ∨ 1 = 0) by decide,
            show ¬ (7 ≤ 1 ∨ 1 = 0) by decide, ite_true, ite_false]
          simp only [pipe8Init, getSpec, pipe8Spec, Function.iterate_zero, id_eq, g0]
      · -- Active cell `t > d`: split on `ph = (t - d) % 8 ∈ {0, 1, 2, 3, 4, 5, 6, 7}`!
        have hgt : ¬ (t ≤ M - 1 - i.1) := by omega
        have hgt' : ¬ (t + 1 ≤ M - 1 - i.1) := by omega
        set dt := t - (M - 1 - i.1)
        set k := (dt - 1) / 8
        set ph := dt % 8
        have hdt_pos : 1 ≤ dt := by omega
        have hdt_succ : t + 1 - (M - 1 - i.1) = dt + 1 := by omega
        have hph_lt : ph < 8 := Nat.mod_lt _ (by omega)
        have hC_eq : pipe8Exact defaultVal selectBcast updateVal hM init t i =
            { phase  := ⟨ph, hph_lt⟩
              active := true
              val    := getSpec (k + 1) i.1
              nb1    := getSpec (if 3 ≤ ph ∨ ph = 0 then k + 1 else k) (i.1 - 1)
              nb2    := getSpec (if 5 ≤ ph ∨ ph = 0 then k + 1 else k) (i.1 - 2)
              nb3    := getSpec (if 7 ≤ ph ∨ ph = 0 then k + 1 else k) (i.1 - 3)
              bcast  := if ph = 1 then
                some (selectBcast (getSpec k (M - 1)) (getSpec k (M - 2))
                  (getSpec k (M - 3)) (getSpec k (M - 4))) else none } := by
          unfold pipe8Exact; simp only [hgt, ite_false, dt, k, ph, getSpec]
        rw [hC_eq]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        interval_cases hph : ph
        · -- `ph = 0`: start of round `k + 1`! All `(val, nb1, nb2, nb3)` are at round `k + 1`!
          have hk' : ((dt + 1) - 1) / 8 = k + 1 := by omega
          have hph' : (dt + 1) % 8 = 1 := by omega
          have hg_next : (match (if h : i.1 + 1 < M then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 + 1, h⟩) else none) with
              | none => some (selectBcast (getSpec (k + 1) i.1)
                  (getSpec (if 3 ≤ 0 ∨ 0 = 0 then k + 1 else k) (i.1 - 1))
                  (getSpec (if 5 ≤ 0 ∨ 0 = 0 then k + 1 else k) (i.1 - 2))
                  (getSpec (if 7 ≤ 0 ∨ 0 = 0 then k + 1 else k) (i.1 - 3)))
              | some cR => cR.bcast) =
              some (selectBcast (getSpec (k + 1) (M - 1)) (getSpec (k + 1) (M - 2))
                (getSpec (k + 1) (M - 3)) (getSpec (k + 1) (M - 4))) := by
            by_cases hiR : i.1 + 1 < M
            · simp only [hiR, dite_true]
              unfold pipe8Exact
              have hRgt : ¬ (t ≤ M - 1 - (i.1 + 1)) := by omega
              have hRdt : t - (M - 1 - (i.1 + 1)) = dt + 1 := by omega
              simp only [hRgt, ite_false, hRdt, hk', hph', ite_true, getSpec]
            · simp only [hiR, dite_false, or_true, ite_true]
              have hM1 : ((i.1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
              have hM2 : ((i.1 : ℕ) : ℤ) - 1 = (M : ℤ) - 2 := by omega
              have hM3 : ((i.1 : ℕ) : ℤ) - 2 = (M : ℤ) - 3 := by omega
              have hM4 : ((i.1 : ℕ) : ℤ) - 3 = (M : ℤ) - 4 := by omega
              rw [hM2, hM3, hM4, hM1]
          rw [hg_next]
          unfold pipe8Exact
          simp only [hgt', ite_false, hdt_succ, hk', hph',
            show (0 + 1) % 8 = 1 by decide,
            show ¬ (3 ≤ 1 ∨ 1 = 0) by decide, show ¬ (5 ≤ 1 ∨ 1 = 0) by decide,
            show ¬ (7 ≤ 1 ∨ 1 = 0) by decide, or_true, ite_true, ite_false, getSpec]
          refine Pipe8Cell.ext rfl rfl ?_ rfl rfl rfl rfl
          simpa [getSpec, show (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (M : ℤ) by omega] using
            (hspec_succ (k + 1) i).symm
        · -- `ph = 1 → 2` (wait tick)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 2 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 2 → 3`: latch `nb1 ← L.val` (which is at `rVal = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 3 := by omega
          have hLval : (match (if h : 0 < i.1 then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 - 1, by omega⟩) else none) with
              | some cL => cL.val | none => defaultVal) = getSpec (k + 1) (i.1 - 1) := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, dite_true]
              unfold pipe8Exact
              have hLgt : ¬ (t ≤ M - 1 - (i.1 - 1)) := by omega
              have hLk : (t - (M - 1 - (i.1 - 1)) - 1) / 8 = k := by omega
              simp only [hLgt, ite_false, hLk, getSpec]
              have hcast : ((i.1 - 1 : ℕ) : ℤ) = (i.1 : ℤ) - 1 := by omega
              rw [hcast]
            · have hi0' : i.1 = 0 := by omega
              simp [hi0', getSpec]
          rw [hLval]
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 3 → 4` (wait tick)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 4 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 4 → 5`: latch `nb2 ← L.nb1` (`L` is at `ph = 3`, so `rNb1 = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 5 := by omega
          have hLnb1 : (match (if h : 0 < i.1 then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 - 1, by omega⟩) else none) with
              | some cL => cL.nb1 | none => defaultVal) = getSpec (k + 1) (i.1 - 2) := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, dite_true]
              unfold pipe8Exact
              have hLgt : ¬ (t ≤ M - 1 - (i.1 - 1)) := by omega
              have hLk : (t - (M - 1 - (i.1 - 1)) - 1) / 8 = k := by omega
              have hLph : (t - (M - 1 - (i.1 - 1))) % 8 = 3 := by omega
              simp only [hLgt, ite_false, hLk, hLph, show 3 ≤ 3 ∨ 3 = 0 by decide, ite_true, getSpec]
              have hcast : ((i.1 - 1 : ℕ) : ℤ) - 1 = (i.1 : ℤ) - 2 := by omega
              rw [hcast]
            · have hi0' : i.1 = 0 := by omega
              simp [hi0', getSpec]
          rw [hLnb1]
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 5 → 6` (wait tick)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 6 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 6 → 7`: latch `nb3 ← L.nb2` (`L` is at `ph = 5`, so `rNb2 = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 7 := by omega
          have hLnb2 : (match (if h : 0 < i.1 then some (pipe8Exact defaultVal selectBcast updateVal hM init t ⟨i.1 - 1, by omega⟩) else none) with
              | some cL => cL.nb2 | none => defaultVal) = getSpec (k + 1) (i.1 - 3) := by
            by_cases hi0 : 0 < i.1
            · simp only [hi0, dite_true]
              unfold pipe8Exact
              have hLgt : ¬ (t ≤ M - 1 - (i.1 - 1)) := by omega
              have hLk : (t - (M - 1 - (i.1 - 1)) - 1) / 8 = k := by omega
              have hLph : (t - (M - 1 - (i.1 - 1))) % 8 = 5 := by omega
              simp only [hLgt, ite_false, hLk, hLph, show 5 ≤ 5 ∨ 5 = 0 by decide, ite_true, getSpec]
              have hcast : ((i.1 - 1 : ℕ) : ℤ) - 2 = (i.1 : ℤ) - 3 := by omega
              rw [hcast]
            · have hi0' : i.1 = 0 := by omega
              simp [hi0', getSpec]
          rw [hLnb2]
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]
        · -- `ph = 7 → 0`: advance to phase `0` of next round (`k` stays `k`, `ph' = 0` so all `r = k + 1`!)
          have hk' : dt / 8 = k := by omega
          have hph' : (dt + 1) % 8 = 0 := by omega
          unfold pipe8Exact
          simp [hgt', hdt_succ, hk', hph', getSpec]

end Gacs.Sec09.Interpreter
