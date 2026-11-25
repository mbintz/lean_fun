import Gacs.Sec09.Interp.Compiler
import Gacs.Sec09.BasicSim

/-!
# Theorem 9.2: Concrete Finite-Alphabet Radius-1 Rule-Language Interpreter & `theorem_9_2`

Constructs the concrete finite-alphabet radius-1 computing medium `ruleInterprMedium`
by instantiating `MacroCA.toMedium ruleInterprSpec`, proving:

1. **`boot_setup_correct`**: exact `O(W)` boot discovery of `L`, `Cap`, `N_unif`, `paramEnd`,
   `rL, rC, rR`, `acc := rC`, `pc := paramEnd + 2`, `condOk := true` via `thirdSplit` and
   `BounceConv`.
2. **`exec_fetch_opcode_correct` & `exec_instr_correct`**: exact `O(W)` execution of all 21
   bytecode instructions (`resetCond`, `clearAccPN`, `loadImmA/B/C`, `readSliceA`, `swapAB`,
   `addAB`, `subAB`, `mulAB`, `divAB`, `modAB`, `addToAccPos`, `addToAccNeg`, `checkLeBound`,
   `lookupParam`, `lookupMyRules`, `writeSliceIfCond`) under `StepSafe (unifWidth P Cap)`.
3. **`ruleInterprMedium_correct`**: exact `O((|P_enc| + 1) * (|P_enc| + 3 * Cap + 1))` evaluation
   of every `RuleProgram` (including `Write`, `Param`, and self-referential `My-rules`).
4. **`theorem_9_2`**, **`theorem_9_2_stmt`** (via `RuleStmt.desugar_equiv`),
   **`theorem_9_2_computesWithBounds`** (Def. 9.3), and **`theorem_9_3_eval_bridge`** (discharging
   `BasicSim.theorem_9_3_sim`'s `hUniv_eval`).
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04
open Gacs.Sec09

/-! ## Section 1: Concrete Finite Register, Micro-Op, Wave-Cell, and Controller Types -/

/-- Bit-register selector for `binToBj` (`regA`, `regB`, `regC`). -/
inductive RegBitSel : Type
  | regA | regB | regC
  deriving DecidableEq, Repr

instance : Fintype RegBitSel where
  elems := {.regA, .regB, .regC}
  complete x := by cases x <;> simp

/-- Source bit selector for `BounceConv` / `BounceConvR`. -/
inductive ConvSrc : Type
  | inpBit   -- `symToBool r.inp`
  | regA     -- `r.regA && r.isUnif`
  | regB     -- `r.regB && r.isUnif`
  | tmp1     -- `r.tmp1`
  | const0   -- `false` (when only `filled` mask is needed)
  deriving DecidableEq, Repr

instance : Fintype ConvSrc where
  elems := {.inpBit, .regA, .regB, .tmp1, .const0}
  complete x := by cases x <;> simp

/-- Segment `(inSeg, trig)` selector for `BounceConv`. -/
inductive ConvSegSel : Type
  | tmp1_tmp2   -- `inSeg := tmp1, trig := tmp2`
  | tmp4_tmp1   -- `inSeg := tmp4, trig := tmp1` (boot `rL`)
  | tmp4_tmp2   -- `inSeg := tmp4, trig := tmp2` (boot `rC`)
  | tmp4_tmp3   -- `inSeg := tmp4, trig := tmp3` (boot `rR`)
  | tmp3_tmp2   -- `inSeg := tmp3, trig := tmp2` (div gap)
  | unif_tmp2   -- `inSeg := isUnif, trig := tmp2` (mul `regB` right-align)
  | tmp4_tmp2m  -- `inSeg := tmp4, trig := tmp2` (mod remainder extract)
  deriving DecidableEq, Repr

instance : Fintype ConvSegSel where
  elems := {.tmp1_tmp2, .tmp4_tmp1, .tmp4_tmp2, .tmp4_tmp3, .tmp3_tmp2, .unif_tmp2, .tmp4_tmp2m}
  complete x := by cases x <;> simp

/-- Destination commit selector for `BounceConv` / `BounceConvR`. -/
inductive ConvDst : Type
  | toRLCap     -- `rL := dst, isCap := filled`
  | toRCAcc     -- `rC := dst, acc := dst`
  | toRR        -- `rR := dst`
  | toRegA      -- `regA := dst`
  | toRegB      -- `regB := dst`
  | toRegC      -- `regC := dst`
  | toTmp1      -- `tmp1 := dst`
  | toTmp2      -- `tmp2 := dst`
  | toTmp34     -- `tmp3 := dst, tmp4 := filled` (`Ysh` + mask)
  | toTmp1Fill  -- `tmp1 := filled`
  deriving DecidableEq, Repr

instance : Fintype ConvDst where
  elems := {.toRLCap, .toRCAcc, .toRR, .toRegA, .toRegB, .toRegC, .toTmp1, .toTmp2, .toTmp34, .toTmp1Fill}
  complete x := by cases x <;> simp

/-- Budget mask selector for `BoundedBjShift`. -/
inductive BudSel : Type
  | cap    -- `r.isCap` (`B = Cap`)
  | prog   -- `r.inProg` (`B = L`)
  deriving DecidableEq, Repr

instance : Fintype BudSel where
  elems := {.cap, .prog}
  complete x := by cases x <;> simp

/-- Bit-track selector for `BoundedBjShift` `v1`/`v2` inputs. -/
inductive BitTrack : Type
  | rL | rC | rR | tmp1 | tmp2 | const0
  deriving DecidableEq, Repr

instance : Fintype BitTrack where
  elems := {.rL, .rC, .rR, .tmp1, .tmp2, .const0}
  complete x := by cases x <;> simp

/-- Commit target for `BoundedBjShift`. -/
inductive BjDst : Type
  | toTmp1      -- `tmp1 := val`
  | toTmp2      -- `tmp2 := val`
  | toTmp12     -- `tmp1 := val, tmp2 := val2`
  deriving DecidableEq, Repr

instance : Fintype BjDst where
  elems := {.toTmp1, .toTmp2, .toTmp12}
  complete x := by cases x <;> simp

/-- Concrete finite per-cell register state of `ruleInterprMedium`. -/
structure InterprReg where
  inp         : StdSym
  -- Immutable boot geometry
  isZero      : Bool
  isLast      : Bool
  inProg      : Bool
  isParamArea : Bool
  isCap       : Bool
  isUnif      : Bool
  isTailN     : Bool
  isTail2Np1  : Bool
  rL          : Bool
  rC          : Bool
  rR          : Bool
  -- Persistent VM state
  pc          : Bool
  regA        : Bool
  regB        : Bool
  regC        : Bool
  accPos      : Bool
  accNeg      : Bool
  condOk      : Bool
  acc         : Bool
  -- Scratch tracks
  tmp1        : Bool
  tmp2        : Bool
  tmp3        : Bool
  tmp4        : Bool
  bjD         : Fin 3
  sd1         : SD
  sd2         : SD
  deriving DecidableEq

instance : Fintype InterprReg := by
  let e : InterprReg ≃
      (StdSym × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) ×
      (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) ×
      (Bool × Bool × Bool × Bool × Fin 3 × SD × SD) :=
    { toFun := fun r =>
        ((r.inp, r.isZero, r.isLast, r.inProg, r.isParamArea, r.isCap, r.isUnif, r.isTailN,
          r.isTail2Np1, r.rL, r.rC, r.rR),
         (r.pc, r.regA, r.regB, r.regC, r.accPos, r.accNeg, r.condOk, r.acc),
         (r.tmp1, r.tmp2, r.tmp3, r.tmp4, r.bjD, r.sd1, r.sd2))
      invFun := fun ((i, z, la, ip, ipa, ic, iu, tn, t2, rl, rc, rr),
                     (pc, ra, rb, rgc, ap, an, co, ac),
                     (t1, t2s, t3, t4, bd, s1, s2)) =>
        ⟨i, z, la, ip, ipa, ic, iu, tn, t2, rl, rc, rr, pc, ra, rb, rgc, ap, an, co, ac,
         t1, t2s, t3, t4, bd, s1, s2⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

def initInterprReg (a : StdSym) : InterprReg :=
  { inp := a, isZero := false, isLast := false, inProg := false, isParamArea := false,
    isCap := false, isUnif := false, isTailN := false, isTail2Np1 := false,
    rL := false, rC := false, rR := false,
    pc := false, regA := false, regB := false, regC := false,
    accPos := false, accNeg := false, condOk := false, acc := false,
    tmp1 := false, tmp2 := false, tmp3 := false, tmp4 := false,
    bjD := 0, sd1 := .zero, sd2 := .zero }

def selRegBit (s : RegBitSel) (r : InterprReg) : Bool :=
  match s with
  | .regA => r.regA
  | .regB => r.regB
  | .regC => r.regC

def selBitTrack (t : BitTrack) (r : InterprReg) : Bool :=
  match t with
  | .rL     => r.rL
  | .rC     => r.rC
  | .rR     => r.rR
  | .tmp1   => r.tmp1
  | .tmp2   => r.tmp2
  | .const0 => false

def selConvSrc (s : ConvSrc) (r : InterprReg) : Bool :=
  match s with
  | .inpBit => symToBool r.inp
  | .regA   => r.regA && r.isUnif
  | .regB   => r.regB && r.isUnif
  | .tmp1   => r.tmp1
  | .const0 => false

/-- Rightward sweep micro-operations (`InterprROp`). -/
inductive InterprROp : Type
  | rMark0
  | rMarkL
  | rSegRL
  | rSegRC
  | rSegRR
  | rSetTmp1Zero
  | rShiftTmp1R
  | rMarkTailN
  | rMarkTail2Np1
  | rFindAdjStar
  | rFirstTmp1ToTmp2
  | rFirstTmp3ToTmp2
  | rFirstTmp4ToTmp2
  | rSetPcAfterTmp2
  | rReadInpAtPc
  | rShiftPcR
  | rResetCond
  | rClearCond
  | rCheckCond
  | rClearAccPN
  | rClearRegA
  | rSwapAB
  | rCommitOut
  | rMarkImmSeg
  | rAddAB
  | rSubABToTmp1
  | rCopyTmp1ToRegA
  | rAddAToAccPos
  | rAddAToAccNeg
  | rAddAccNegAToTmp1
  | rAddAccPosAToTmp1
  | rCmpAccPosLeTmp1
  | rCmpTmp1LeAccNeg
  | rSd1ToRegA
  | rCheckRegBNZ
  | rDecRegA
  | rPrepGapSeg
  | rFlipTmp1
  | rSd2ToTmp1Tail
  | rAddYshToTmp1Tail
  | rBinToBj (src : RegBitSel)
  | rReadSliceMask
  | rMaskRegAToTmp2
  | rWriteAccIfTmp1
  | rMarkTblHdrs
  | rMarkTblBody
  | rMarkEntHdrs
  | rMarkEntVal
  | rPrepMyRules
  | rReadTmp1At0
  | rCopyAccPosToB
  | rSetRegA2Bits (b0 b1 : Bool)
  deriving DecidableEq, Repr

instance : Fintype InterprROp := by
  let e : InterprROp ≃ Fin 50 ⊕ RegBitSel ⊕ (Bool × Bool) :=
    { toFun := fun
        | .rMark0 => .inl 0 | .rMarkL => .inl 1 | .rSegRL => .inl 2 | .rSegRC => .inl 3
        | .rSegRR => .inl 4 | .rSetTmp1Zero => .inl 5 | .rShiftTmp1R => .inl 6
        | .rMarkTailN => .inl 7 | .rMarkTail2Np1 => .inl 8 | .rFindAdjStar => .inl 9
        | .rFirstTmp1ToTmp2 => .inl 10 | .rFirstTmp3ToTmp2 => .inl 11 | .rFirstTmp4ToTmp2 => .inl 12
        | .rSetPcAfterTmp2 => .inl 13 | .rReadInpAtPc => .inl 14 | .rShiftPcR => .inl 15
        | .rResetCond => .inl 16 | .rClearCond => .inl 17 | .rCheckCond => .inl 18
        | .rClearAccPN => .inl 19 | .rClearRegA => .inl 20 | .rSwapAB => .inl 21
        | .rCommitOut => .inl 22 | .rMarkImmSeg => .inl 23 | .rAddAB => .inl 24
        | .rSubABToTmp1 => .inl 25 | .rCopyTmp1ToRegA => .inl 26 | .rAddAToAccPos => .inl 27
        | .rAddAToAccNeg => .inl 28 | .rAddAccNegAToTmp1 => .inl 29 | .rAddAccPosAToTmp1 => .inl 30
        | .rCmpAccPosLeTmp1 => .inl 31 | .rCmpTmp1LeAccNeg => .inl 32 | .rSd1ToRegA => .inl 33
        | .rCheckRegBNZ => .inl 34 | .rDecRegA => .inl 35 | .rPrepGapSeg => .inl 36
        | .rFlipTmp1 => .inl 37 | .rSd2ToTmp1Tail => .inl 38 | .rAddYshToTmp1Tail => .inl 39
        | .rReadSliceMask => .inl 40 | .rMaskRegAToTmp2 => .inl 41 | .rWriteAccIfTmp1 => .inl 42
        | .rMarkTblHdrs => .inl 43 | .rMarkTblBody => .inl 44 | .rMarkEntHdrs => .inl 45
        | .rMarkEntVal => .inl 46 | .rPrepMyRules => .inl 47 | .rReadTmp1At0 => .inl 48
        | .rCopyAccPosToB => .inl 49
        | .rBinToBj s => .inr (.inl s)
        | .rSetRegA2Bits b0 b1 => .inr (.inr (b0, b1))
      invFun := fun
        | .inl ⟨0, _⟩ => .rMark0 | .inl ⟨1, _⟩ => .rMarkL | .inl ⟨2, _⟩ => .rSegRL
        | .inl ⟨3, _⟩ => .rSegRC | .inl ⟨4, _⟩ => .rSegRR | .inl ⟨5, _⟩ => .rSetTmp1Zero
        | .inl ⟨6, _⟩ => .rShiftTmp1R | .inl ⟨7, _⟩ => .rMarkTailN | .inl ⟨8, _⟩ => .rMarkTail2Np1
        | .inl ⟨9, _⟩ => .rFindAdjStar | .inl ⟨10, _⟩ => .rFirstTmp1ToTmp2
        | .inl ⟨11, _⟩ => .rFirstTmp3ToTmp2 | .inl ⟨12, _⟩ => .rFirstTmp4ToTmp2
        | .inl ⟨13, _⟩ => .rSetPcAfterTmp2 | .inl ⟨14, _⟩ => .rReadInpAtPc
        | .inl ⟨15, _⟩ => .rShiftPcR | .inl ⟨16, _⟩ => .rResetCond | .inl ⟨17, _⟩ => .rClearCond
        | .inl ⟨18, _⟩ => .rCheckCond | .inl ⟨19, _⟩ => .rClearAccPN | .inl ⟨20, _⟩ => .rClearRegA
        | .inl ⟨21, _⟩ => .rSwapAB | .inl ⟨22, _⟩ => .rCommitOut | .inl ⟨23, _⟩ => .rMarkImmSeg
        | .inl ⟨24, _⟩ => .rAddAB | .inl ⟨25, _⟩ => .rSubABToTmp1 | .inl ⟨26, _⟩ => .rCopyTmp1ToRegA
        | .inl ⟨27, _⟩ => .rAddAToAccPos | .inl ⟨28, _⟩ => .rAddAToAccNeg
        | .inl ⟨29, _⟩ => .rAddAccNegAToTmp1 | .inl ⟨30, _⟩ => .rAddAccPosAToTmp1
        | .inl ⟨31, _⟩ => .rCmpAccPosLeTmp1 | .inl ⟨32, _⟩ => .rCmpTmp1LeAccNeg
        | .inl ⟨33, _⟩ => .rSd1ToRegA | .inl ⟨34, _⟩ => .rCheckRegBNZ | .inl ⟨35, _⟩ => .rDecRegA
        | .inl ⟨36, _⟩ => .rPrepGapSeg | .inl ⟨37, _⟩ => .rFlipTmp1 | .inl ⟨38, _⟩ => .rSd2ToTmp1Tail
        | .inl ⟨39, _⟩ => .rAddYshToTmp1Tail | .inl ⟨40, _⟩ => .rReadSliceMask
        | .inl ⟨41, _⟩ => .rMaskRegAToTmp2 | .inl ⟨42, _⟩ => .rWriteAccIfTmp1
        | .inl ⟨43, _⟩ => .rMarkTblHdrs | .inl ⟨44, _⟩ => .rMarkTblBody
        | .inl ⟨45, _⟩ => .rMarkEntHdrs | .inl ⟨46, _⟩ => .rMarkEntVal
        | .inl ⟨47, _⟩ => .rPrepMyRules | .inl ⟨48, _⟩ => .rReadTmp1At0
        | .inl ⟨49, _⟩ => .rCopyAccPosToB
        | .inl ⟨_, _⟩ => .rMark0
        | .inr (.inl s) => .rBinToBj s
        | .inr (.inr (b0, b1)) => .rSetRegA2Bits b0 b1
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨k, hk⟩ | s | ⟨b0, b1⟩
        · interval_cases k <;> rfl
        · rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Leftward sweep micro-operations (`InterprLOp`). -/
inductive InterprLOp : Type
  | lMarkLast
  | lMarkProg
  | lShiftTmp2L
  | lShiftTmp3L
  | lShiftTmp4L
  | lMarkUnif
  | lMarkParamArea
  | lLastTmp1ToTmp2
  | lLastUnifToTmp2
  | lMarkRegBMask
  | lHasAbove (src : RegBitSel)
  deriving DecidableEq, Repr

instance : Fintype InterprLOp := by
  let e : InterprLOp ≃ Fin 10 ⊕ RegBitSel :=
    { toFun := fun
        | .lMarkLast => .inl 0 | .lMarkProg => .inl 1 | .lShiftTmp2L => .inl 2
        | .lShiftTmp3L => .inl 3 | .lShiftTmp4L => .inl 4 | .lMarkUnif => .inl 5
        | .lMarkParamArea => .inl 6 | .lLastTmp1ToTmp2 => .inl 7 | .lLastUnifToTmp2 => .inl 8
        | .lMarkRegBMask => .inl 9 | .lHasAbove s => .inr s
      invFun := fun
        | .inl ⟨0, _⟩ => .lMarkLast | .inl ⟨1, _⟩ => .lMarkProg | .inl ⟨2, _⟩ => .lShiftTmp2L
        | .inl ⟨3, _⟩ => .lShiftTmp3L | .inl ⟨4, _⟩ => .lShiftTmp4L | .inl ⟨5, _⟩ => .lMarkUnif
        | .inl ⟨6, _⟩ => .lMarkParamArea | .inl ⟨7, _⟩ => .lLastTmp1ToTmp2
        | .inl ⟨8, _⟩ => .lLastUnifToTmp2 | .inl ⟨9, _⟩ => .lMarkRegBMask
        | .inr s => .lHasAbove s
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨k, hk⟩ | s
        · interval_cases k <;> rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Synchronous wave micro-operations (`InterprWOp`). -/
inductive InterprWOp : Type
  | wThirdSplit
  | wConvL (src : ConvSrc) (seg : ConvSegSel) (dst : ConvDst)
  | wConvR (src : ConvSrc) (seg : ConvSegSel) (dst : ConvDst)
  | wBoundedBj (mode : ShiftMode) (bud : BudSel) (v1 v2 : BitTrack) (dst : BjDst)
  | wPipe8Mul
  | wPipe8Div
  deriving DecidableEq, Repr

instance : Fintype InterprWOp := by
  let e : InterprWOp ≃
      Unit ⊕ (ConvSrc × ConvSegSel × ConvDst) ⊕ (ConvSrc × ConvSegSel × ConvDst) ⊕
      (ShiftMode × BudSel × BitTrack × BitTrack × BjDst) ⊕ Unit ⊕ Unit :=
    { toFun := fun
        | .wThirdSplit => .inl ()
        | .wConvL s g d => .inr (.inl (s, g, d))
        | .wConvR s g d => .inr (.inr (.inl (s, g, d)))
        | .wBoundedBj m b v1 v2 d => .inr (.inr (.inr (.inl (m, b, v1, v2, d))))
        | .wPipe8Mul => .inr (.inr (.inr (.inr (.inl ()))))
        | .wPipe8Div => .inr (.inr (.inr (.inr (.inr ()))))
      invFun := fun
        | .inl () => .wThirdSplit
        | .inr (.inl (s, g, d)) => .wConvL s g d
        | .inr (.inr (.inl (s, g, d))) => .wConvR s g d
        | .inr (.inr (.inr (.inl (m, b, v1, v2, d)))) => .wBoundedBj m b v1 v2 d
        | .inr (.inr (.inr (.inr (.inl ())))) => .wPipe8Mul
        | .inr (.inr (.inr (.inr (.inr ())))) => .wPipe8Div
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨s, g, d⟩ | ⟨s, g, d⟩ | ⟨m, b, v1, v2, d⟩ | ⟨⟩ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

instance : Fintype ThirdCell := by
  let e : ThirdCell ≃ Option Bool × Bool × Bool × Option Bool × Bool × Bool × Bool :=
    { toFun := fun c => (c.wA, c.wB, c.wC, c.wD, c.markC, c.markR, c.done0)
      invFun := fun (a, b, c, d, f, g, h) => ⟨a, b, c, d, f, g, h⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

instance {PVal BVal : Type*} [Fintype PVal] [Fintype BVal] : Fintype (Pipe8Cell PVal BVal) := by
  let e : Pipe8Cell PVal BVal ≃ Fin 8 × Bool × PVal × PVal × PVal × PVal × Option BVal :=
    { toFun := fun c => (c.phase, c.active, c.val, c.nb1, c.nb2, c.nb3, c.bcast)
      invFun := fun (p, a, v, n1, n2, n3, b) => ⟨p, a, v, n1, n2, n3, b⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- 3-tick radius-1 local warmup wrapper around `Pipe8Cell`: shifts `val → nb1 → nb2 → nb3`
from left neighbors during ticks `0, 1, 2` so that at tick `3` every cell holds `pipe8Init`! -/
structure WarmPipe8Cell (PVal BVal : Type*) where
  warm : Fin 4
  cell : Pipe8Cell PVal BVal
  deriving DecidableEq

instance {PVal BVal : Type*} [Fintype PVal] [Fintype BVal] : Fintype (WarmPipe8Cell PVal BVal) := by
  let e : WarmPipe8Cell PVal BVal ≃ Fin 4 × Pipe8Cell PVal BVal :=
    { toFun := fun c => (c.warm, c.cell)
      invFun := fun (w, c) => ⟨w, c⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

def warmPipe8Init {PVal BVal : Type*} (defV : PVal) (v : PVal) : WarmPipe8Cell PVal BVal :=
  { warm := 0
    cell := { phase := 0, active := false, val := v, nb1 := defV, nb2 := defV, nb3 := defV, bcast := none } }

def warmPipe8Step {PVal BVal : Type*} (defV : PVal)
    (sel : PVal → PVal → PVal → PVal → BVal)
    (upd : BVal → PVal → PVal → PVal → PVal → PVal)
    (L : Option (WarmPipe8Cell PVal BVal)) (C : WarmPipe8Cell PVal BVal)
    (R : Option (WarmPipe8Cell PVal BVal)) : WarmPipe8Cell PVal BVal :=
  match C.warm.1 with
  | 0 =>
      let vL := match L with | some cL => cL.cell.val | none => defV
      { warm := 1, cell := { C.cell with nb1 := vL } }
  | 1 =>
      let vL := match L with | some cL => cL.cell.nb1 | none => defV
      { warm := 2, cell := { C.cell with nb2 := vL } }
  | 2 =>
      let vL := match L with | some cL => cL.cell.nb2 | none => defV
      { warm := 3, cell := { C.cell with nb3 := vL } }
  | _ =>
      { warm := 3, cell := pipe8Step defV sel upd (L.map WarmPipe8Cell.cell) C.cell (R.map WarmPipe8Cell.cell) }

/-- Disjoint sum of all 5 synchronous wave cell types. -/
inductive InterprWCell : Type
  | third (c : ThirdCell)
  | conv  (c : BounceConvCell)
  | bbj   (c : BoundedBjShiftCell)
  | mul   (c : WarmPipe8Cell MulPVal MulBVal)
  | div   (c : WarmPipe8Cell DivPVal DivBVal)
  deriving DecidableEq

instance : Fintype InterprWCell := by
  let e : InterprWCell ≃
      ThirdCell ⊕ BounceConvCell ⊕ BoundedBjShiftCell ⊕
      WarmPipe8Cell MulPVal MulBVal ⊕ WarmPipe8Cell DivPVal DivBVal :=
    { toFun := fun
        | .third c => .inl c
        | .conv c  => .inr (.inl c)
        | .bbj c   => .inr (.inr (.inl c))
        | .mul c   => .inr (.inr (.inr (.inl c)))
        | .div c   => .inr (.inr (.inr (.inr c)))
      invFun := fun
        | .inl c => .third c
        | .inr (.inl c) => .conv c
        | .inr (.inr (.inl c)) => .bbj c
        | .inr (.inr (.inr (.inl c))) => .mul c
        | .inr (.inr (.inr (.inr c))) => .div c
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with c | c | c | c | c <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Finite controller states of `ruleInterprMedium`. -/
inductive InterprCtrl : Type
  | boot       (step : Fin 29)
  | fetchRead  (bit : Fin 5) (acc : Fin 32)
  | fetchAdv   (bit : Fin 5) (acc : Fin 32)
  | dispatchOp (acc : Fin 32)
  | execImm    (dst : RegBitSel) (step : Fin 4)
  | execRead   (j : NbOffset) (step : Fin 7)
  | execSub    (step : Fin 3)
  | execMul    (step : Fin 4)
  | execDivMod (isMod : Bool) (step : Fin 22)
  | execChkLe  (neg : Bool) (step : Fin 3)
  | execParam  (step : Fin 14)
  | execMyRule (step : Fin 9) (b0 : Bool)
  | execWrite  (step : Fin 9)
  | commitOut
  | halt
  deriving DecidableEq, Repr

instance : Fintype NbOffset where
  elems := {.left, .self, .right}
  complete x := by cases x <;> simp

instance : Fintype InterprCtrl := by
  let e : InterprCtrl ≃
      Fin 29 ⊕ (Fin 5 × Fin 32) ⊕ (Fin 5 × Fin 32) ⊕ Fin 32 ⊕ (RegBitSel × Fin 4) ⊕
      (NbOffset × Fin 7) ⊕ Fin 3 ⊕ Fin 4 ⊕ (Bool × Fin 22) ⊕ (Bool × Fin 3) ⊕
      Fin 14 ⊕ (Fin 9 × Bool) ⊕ Fin 9 ⊕ Unit ⊕ Unit :=
    { toFun := fun
        | .boot s => .inl s
        | .fetchRead b a => .inr (.inl (b, a))
        | .fetchAdv b a => .inr (.inr (.inl (b, a)))
        | .dispatchOp a => .inr (.inr (.inr (.inl a)))
        | .execImm d s => .inr (.inr (.inr (.inr (.inl (d, s)))))
        | .execRead j s => .inr (.inr (.inr (.inr (.inr (.inl (j, s))))))
        | .execSub s => .inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))
        | .execMul s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))
        | .execDivMod m s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (m, s)))))))))
        | .execChkLe n s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (n, s))))))))))
        | .execParam s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))))))
        | .execMyRule s b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, b))))))))))))
        | .execWrite s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))))))))
        | .commitOut => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))
        | .halt => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))))))
      invFun := fun
        | .inl s => .boot s
        | .inr (.inl (b, a)) => .fetchRead b a
        | .inr (.inr (.inl (b, a))) => .fetchAdv b a
        | .inr (.inr (.inr (.inl a))) => .dispatchOp a
        | .inr (.inr (.inr (.inr (.inl (d, s))))) => .execImm d s
        | .inr (.inr (.inr (.inr (.inr (.inl (j, s)))))) => .execRead j s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))) => .execSub s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))) => .execMul s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (m, s))))))))) => .execDivMod m s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (n, s)))))))))) => .execChkLe n s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))))) => .execParam s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, b)))))))))))) => .execMyRule s b
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))))))) => .execWrite s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))) => .commitOut
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))))) => .halt
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with s | ⟨b, a⟩ | ⟨b, a⟩ | a | ⟨d, s⟩ | ⟨j, s⟩ | s | s | ⟨m, s⟩ | ⟨n, s⟩ | s | ⟨s, b⟩ | s | ⟨⟩ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-! ## Section 2: Concrete `ruleInterprSpec : MacroSpec` and `ruleInterprMedium` -/

def interprRStep (op : InterprROp) (r : InterprReg) (c : Bool) : InterprReg × Bool :=
  match op with
  | .rMark0 => ({ r with isZero := c, tmp1 := c }, false)
  | .rMarkL => ({ r with tmp1 := c && !r.inProg }, r.inProg)
  | .rSegRL => let v := (c || r.tmp1) && !r.tmp2; ({ r with tmp4 := v }, v)
  | .rSegRC => let v := (c || r.tmp2) && !r.tmp3; ({ r with tmp4 := v }, v)
  | .rSegRR => let v := c || r.tmp3; ({ r with tmp4 := v }, v)
  | .rSetTmp1Zero => ({ r with tmp1 := r.isZero }, false)
  | .rShiftTmp1R => ({ r with tmp1 := c }, r.tmp1)
  | .rMarkTailN => let v := c || r.tmp3; ({ r with isTailN := v }, v)
  | .rMarkTail2Np1 => let v := c || r.tmp2; ({ r with isTail2Np1 := v }, v)
  | .rFindAdjStar => ({ r with tmp1 := c && (r.inp == .star) }, r.inp == .star)
  | .rFirstTmp1ToTmp2 => ({ r with tmp2 := r.tmp1 && !c }, c || r.tmp1)
  | .rFirstTmp3ToTmp2 => ({ r with tmp2 := r.tmp3 && !c }, c || r.tmp3)
  | .rFirstTmp4ToTmp2 => ({ r with tmp2 := r.tmp4 && !c }, c || r.tmp4)
  | .rSetPcAfterTmp2 => ({ r with pc := c }, r.tmp2)
  | .rReadInpAtPc => (r, if r.pc then symToBool r.inp else c)
  | .rShiftPcR => ({ r with pc := c }, r.pc)
  | .rResetCond => ({ r with condOk := true }, false)
  | .rClearCond => ({ r with condOk := false }, false)
  | .rCheckCond => (r, r.condOk)
  | .rClearAccPN => ({ r with accPos := false, accNeg := false }, false)
  | .rClearRegA => ({ r with regA := false }, false)
  | .rSwapAB => ({ r with regA := r.regB, regB := r.regA }, false)
  | .rCommitOut => (r, false)
  | .rMarkImmSeg =>
      let act := c || r.pc
      let inI := act && !(r.inp == .star)
      ({ r with tmp1 := inI, tmp2 := act && (r.inp == .star) }, inI)
  | .rAddAB =>
      if r.isUnif then
        let (s, c') := addBinStep (r.regA, r.regB) c
        ({ r with regA := s }, c')
      else ({ r with regA := false }, c)
  | .rSubABToTmp1 =>
      if r.isUnif then
        let (d, b') := subBinStep (r.regA, r.regB) c
        ({ r with tmp1 := d }, b')
      else ({ r with tmp1 := false }, c)
  | .rCopyTmp1ToRegA => ({ r with regA := r.tmp1 && r.isUnif }, false)
  | .rAddAToAccPos =>
      if r.isUnif then
        let (s, c') := addBinStep (r.accPos, r.regA) c
        ({ r with accPos := s }, c')
      else ({ r with accPos := false }, c)
  | .rAddAToAccNeg =>
      if r.isUnif then
        let (s, c') := addBinStep (r.accNeg, r.regA) c
        ({ r with accNeg := s }, c')
      else ({ r with accNeg := false }, c)
  | .rAddAccNegAToTmp1 =>
      if r.isUnif then
        let (s, c') := addBinStep (r.accNeg, r.regA) c
        ({ r with tmp1 := s }, c')
      else ({ r with tmp1 := false }, c)
  | .rAddAccPosAToTmp1 =>
      if r.isUnif then
        let (s, c') := addBinStep (r.accPos, r.regA) c
        ({ r with tmp1 := s }, c')
      else ({ r with tmp1 := false }, c)
  | .rCmpAccPosLeTmp1 =>
      if r.isUnif then
        let (_, b') := subBinStep (r.tmp1, r.accPos) c
        (r, b')
      else (r, c)
  | .rCmpTmp1LeAccNeg =>
      if r.isUnif then
        let (_, b') := subBinStep (r.accNeg, r.tmp1) c
        (r, b')
      else (r, c)
  | .rSd1ToRegA =>
      let (b, c') := sdToBinStep r.sd1 c
      ({ r with regA := b && r.isUnif }, c')
  | .rCheckRegBNZ => (r, c || (r.regB && r.isUnif))
  | .rDecRegA =>
      if r.isUnif then
        let (d, b') := subBinStep (r.regA, false) c
        ({ r with regA := d }, b')
      else ({ r with regA := false }, c)
  | .rPrepGapSeg => ({ r with tmp1 := !r.tmp1 && !r.isTailN }, false)
  | .rFlipTmp1 => ({ r with tmp1 := !r.tmp1 }, false)
  | .rSd2ToTmp1Tail =>
      if r.isTail2Np1 then
        let (b, c') := sdToBinStep r.sd2 c
        ({ r with tmp1 := b }, c')
      else ({ r with tmp1 := false }, false)
  | .rAddYshToTmp1Tail =>
      if r.isTail2Np1 then
        let (s, c') := addBinStep (r.tmp1, r.tmp3) c
        ({ r with tmp1 := s }, c')
      else ({ r with tmp1 := false }, false)
  | .rBinToBj src =>
      let (d', c') := binToBjStep (selRegBit src r, r.tmp4) c
      ({ r with bjD := d' }, c')
  | .rReadSliceMask => ({ r with regA := r.tmp1 && r.tmp2 && r.isCap }, false)
  | .rMaskRegAToTmp2 => ({ r with tmp2 := r.regA && r.tmp1 }, false)
  | .rWriteAccIfTmp1 => ({ r with acc := if r.isCap && r.tmp1 then r.tmp2 else r.acc }, false)
  | .rMarkTblHdrs => ({ r with tmp1 := r.isParamArea && c && (r.inp == .one) }, r.inp == .star)
  | .rMarkTblBody =>
      let inT := (c || r.tmp2) && !(r.tmp1 && !r.tmp2) && r.isParamArea
      ({ r with tmp3 := inT }, inT)
  | .rMarkEntHdrs => ({ r with tmp1 := r.tmp3 && c && (r.inp == .zero) }, r.tmp3 && (r.inp == .star))
  | .rMarkEntVal =>
      let inV := c && !(r.inp == .star)
      ({ r with tmp1 := inV }, inV || r.tmp2)
  | .rPrepMyRules => ({ r with tmp1 := r.inProg && (r.inp == .one), tmp2 := r.inProg && (r.inp == .star) }, false)
  | .rReadTmp1At0 => (r, if r.isZero then r.tmp1 else c)
  | .rCopyAccPosToB => ({ r with regB := r.accPos }, false)
  | .rSetRegA2Bits b0 b1 =>
      ({ r with regA := if r.isZero then b0 else if c then b1 else false }, r.isZero)

def interprLStep (op : InterprLOp) (r : InterprReg) (c : Bool) : InterprReg × Bool :=
  match op with
  | .lMarkLast => ({ r with isLast := !c }, true)
  | .lMarkProg => let c' := c || (r.inp == .star); ({ r with inProg := c' }, c')
  | .lShiftTmp2L => ({ r with tmp2 := c }, r.tmp2)
  | .lShiftTmp3L => ({ r with tmp3 := c }, r.tmp3)
  | .lShiftTmp4L => ({ r with tmp4 := c }, r.tmp4)
  | .lMarkUnif => ({ r with isUnif := c }, c || r.tmp2)
  | .lMarkParamArea => ({ r with isParamArea := c }, c || r.tmp2)
  | .lLastTmp1ToTmp2 => ({ r with tmp2 := r.tmp1 && !c }, c || r.tmp1)
  | .lLastUnifToTmp2 => ({ r with tmp2 := r.isUnif && !c }, c || r.isUnif)
  | .lMarkRegBMask => let c' := c || (r.regB && r.isUnif); ({ r with tmp1 := c' }, c')
  | .lHasAbove src =>
      let ((_, ha), c') := hasAboveStep (selRegBit src r, false) c
      ({ r with tmp4 := ha }, c')

def convSegPair (seg : ConvSegSel) (r : InterprReg) : Bool × Bool :=
  match seg with
  | .tmp1_tmp2  => (r.tmp1, r.tmp2)
  | .tmp4_tmp1  => (r.tmp4, r.tmp1)
  | .tmp4_tmp2  => (r.tmp4, r.tmp2)
  | .tmp4_tmp3  => (r.tmp4, r.tmp3)
  | .tmp3_tmp2  => (r.tmp3, r.tmp2)
  | .unif_tmp2  => (r.isUnif, r.tmp2)
  | .tmp4_tmp2m => (r.tmp4, r.tmp2)

def interprWInit (op : InterprWOp) (r : InterprReg) : InterprWCell :=
  match op with
  | .wThirdSplit =>
      .third { wA := if r.tmp1 then some false else none
               wB := r.isLast
               wC := r.tmp1
               wD := if r.isLast then some false else none
               markC := false, markR := false, done0 := false }
  | .wConvL src seg _ | .wConvR src seg _ =>
      let (inS, tr) := convSegPair seg r
      .conv { conv := { src := selConvSrc src r, inSeg := inS, trig := tr,
                        pkt := none, dst := false, filled := false }
              goR := r.isZero, goL := false, done0 := false }
  | .wBoundedBj _ bud v1 v2 _ =>
      let bBit := match bud with | .cap => r.isCap | .prog => r.inProg
      .bbj { isZero := r.isZero, d := r.bjD, b := false, parity := false,
             val := selBitTrack v1 r, val2 := selBitTrack v2 r, tok := none,
             bud := bBit, ended := false, stopR := false, done0 := false, exceeded := false }
  | .wPipe8Mul =>
      let pv : MulPVal := (SD.zero, r.regA && r.isUnif, r.tmp1 && r.isTailN, r.isTailN)
      .mul (warmPipe8Init (SD.zero, false, false, false) pv)
  | .wPipe8Div =>
      let pv : DivPVal :=
        (if r.isTail2Np1 then boolToSD r.tmp2 else .zero,
         if r.isTail2Np1 then boolToSD r.tmp3 else .zero,
         SD.zero, r.isTailN, r.isLast, r.isZero)
      .div (warmPipe8Init (SD.zero, SD.zero, SD.zero, false, false, false) pv)

def interprWStep (op : InterprWOp) (L : Option InterprWCell) (C : InterprWCell)
    (R : Option InterprWCell) : InterprWCell :=
  match op, C with
  | .wThirdSplit, .third c =>
      .third (thirdSplitStep
        (L.bind fun | .third x => some x | _ => none) c
        (R.bind fun | .third x => some x | _ => none))
  | .wConvL _ _ _, .conv c =>
      .conv (bounceConvStep false
        (L.bind fun | .conv x => some x | _ => none) c
        (R.bind fun | .conv x => some x | _ => none))
  | .wConvR _ _ _, .conv c =>
      .conv (bounceConvStep true
        (L.bind fun | .conv x => some x | _ => none) c
        (R.bind fun | .conv x => some x | _ => none))
  | .wBoundedBj mode _ _ _ _, .bbj c =>
      .bbj (boundedBjShiftStep mode
        (L.bind fun | .bbj x => some x | _ => none) c
        (R.bind fun | .bbj x => some x | _ => none))
  | .wPipe8Mul, .mul c =>
      .mul (warmPipe8Step (SD.zero, false, false, false) mulSelect mulUpdate
        (L.bind fun | .mul x => some x | _ => none) c
        (R.bind fun | .mul x => some x | _ => none))
  | .wPipe8Div, .div c =>
      .div (warmPipe8Step (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate
        (L.bind fun | .div x => some x | _ => none) c
        (R.bind fun | .div x => some x | _ => none))
  | _, c => c

def interprWIsDone (op : InterprWOp) (C : InterprWCell) : Bool :=
  match op, C with
  | .wThirdSplit, .third c => c.done0
  | .wConvL _ _ _, .conv c => c.done0
  | .wConvR _ _ _, .conv c => c.done0
  | .wBoundedBj _ _ _ _ _, .bbj c => c.done0
  | .wPipe8Mul, .mul c =>
      decide (c.warm.1 = 3) && (match c.cell.bcast with | some (_, false) => true | _ => false)
  | .wPipe8Div, .div c =>
      decide (c.warm.1 = 3) && (match c.cell.bcast with | some (_, false) => true | _ => false)
  | _, _ => true

def commitConvDst (dst : ConvDst) (r : InterprReg) (cc : ConvCell) : InterprReg :=
  match dst with
  | .toRLCap    => { r with rL := cc.dst, isCap := cc.filled }
  | .toRCAcc    => { r with rC := cc.dst, acc := cc.dst }
  | .toRR       => { r with rR := cc.dst }
  | .toRegA     => { r with regA := cc.dst }
  | .toRegB     => { r with regB := cc.dst }
  | .toRegC     => { r with regC := cc.dst }
  | .toTmp1     => { r with tmp1 := cc.dst }
  | .toTmp2     => { r with tmp2 := cc.dst }
  | .toTmp34    => { r with tmp3 := cc.dst, tmp4 := cc.filled }
  | .toTmp1Fill => { r with tmp1 := cc.filled }

def interprWCommit (op : InterprWOp) (r : InterprReg) (C : InterprWCell) : InterprReg :=
  match op, C with
  | .wThirdSplit, .third c => { r with tmp2 := c.markC, tmp3 := c.markR }
  | .wConvL _ _ dst, .conv c => commitConvDst dst r c.conv
  | .wConvR _ _ dst, .conv c => commitConvDst dst r c.conv
  | .wBoundedBj _ _ _ _ dst, .bbj c =>
      match dst with
      | .toTmp1  => { r with tmp1 := c.val }
      | .toTmp2  => { r with tmp2 := c.val }
      | .toTmp12 => { r with tmp1 := c.val, tmp2 := c.val2 }
  | .wPipe8Mul, .mul c => { r with sd1 := c.cell.val.1 }
  | .wPipe8Div, .div c => { r with sd1 := c.cell.val.2.2.1, sd2 := c.cell.val.1 }
  | _, _ => r

/-- Next controller state when all 5 opcode bits `acc : Fin 32` have been read. -/
def dispatchOpcode (acc : Fin 32) :
    Sum (InterprROp × Bool × InterprCtrl × InterprCtrl)
    (Sum (InterprLOp × Bool × InterprCtrl × InterprCtrl)
    (Sum (InterprWOp × InterprCtrl) Unit)) :=
  match acc.1 with
  | 0  => .inl (.rCommitOut, false, .halt, .halt)
  | 1  => .inl (.rResetCond, false, .fetchRead 0 0, .fetchRead 0 0)
  | 2  => .inl (.rClearAccPN, false, .fetchRead 0 0, .fetchRead 0 0)
  | 3  => .inl (.rMarkImmSeg, false, .execImm .regA 1, .execImm .regA 1)
  | 4  => .inl (.rMarkImmSeg, false, .execImm .regB 1, .execImm .regB 1)
  | 5  => .inl (.rMarkImmSeg, false, .execImm .regC 1, .execImm .regC 1)
  | 6  => .inr (.inl (.lHasAbove .regC, false, .execRead .left 1, .execRead .left 1))
  | 7  => .inr (.inl (.lHasAbove .regC, false, .execRead .self 1, .execRead .self 1))
  | 8  => .inr (.inl (.lHasAbove .regC, false, .execRead .right 1, .execRead .right 1))
  | 9  => .inl (.rSwapAB, false, .fetchRead 0 0, .fetchRead 0 0)
  | 10 => .inl (.rAddAB, false, .fetchRead 0 0, .fetchRead 0 0)
  | 11 => .inl (.rSubABToTmp1, false, .execSub 1, .execSub 2)
  | 12 => .inr (.inl (.lLastUnifToTmp2, false, .execMul 1, .execMul 1))
  | 13 => .inl (.rCheckRegBNZ, false, .execDivMod false 0, .execDivMod false 1)
  | 14 => .inl (.rCheckRegBNZ, false, .fetchRead 0 0, .execDivMod true 1)
  | 15 => .inl (.rAddAToAccPos, false, .fetchRead 0 0, .fetchRead 0 0)
  | 16 => .inl (.rAddAToAccNeg, false, .fetchRead 0 0, .fetchRead 0 0)
  | 17 => .inl (.rAddAccNegAToTmp1, false, .execChkLe false 1, .execChkLe false 1)
  | 18 => .inl (.rAddAccPosAToTmp1, false, .execChkLe true 1, .execChkLe true 1)
  | 19 => .inl (.rMarkTblHdrs, false, .execParam 1, .execParam 1)
  | 20 => .inl (.rPrepMyRules, false, .execMyRule 1 false, .execMyRule 1 false)
  | 21 => .inl (.rCheckCond, false, .fetchRead 0 0, .execWrite 1)
  | 22 => .inl (.rCopyAccPosToB, false, .fetchRead 0 0, .fetchRead 0 0)
  | _  => .inl (.rCommitOut, false, .halt, .halt)

def nbTrack : NbOffset → BitTrack
  | .left  => .rL
  | .self  => .rC
  | .right => .rR

def immConvDst : RegBitSel → ConvDst
  | .regA => .toRegA
  | .regB => .toRegB
  | .regC => .toRegC

/-- Complete deterministic micro-program dispatch table of `ruleInterprMedium`. -/
def interprDispatch (c : InterprCtrl) :
    Sum (InterprROp × Bool × InterprCtrl × InterprCtrl)
    (Sum (InterprLOp × Bool × InterprCtrl × InterprCtrl)
    (Sum (InterprWOp × InterprCtrl) Unit)) :=
  match c with
  -- === Boot sequence (29 micro-steps) ===
  | .boot ⟨0, _⟩  => .inl (.rMark0, true, .boot 1, .boot 1)
  | .boot ⟨1, _⟩  => .inr (.inl (.lMarkLast, false, .boot 2, .boot 2))
  | .boot ⟨2, _⟩  => .inr (.inl (.lMarkProg, false, .boot 3, .boot 3))
  | .boot ⟨3, _⟩  => .inl (.rMarkL, true, .boot 4, .boot 4)
  | .boot ⟨4, _⟩  => .inr (.inr (.inl (.wThirdSplit, .boot 5)))
  | .boot ⟨5, _⟩  => .inl (.rSegRL, false, .boot 6, .boot 6)
  | .boot ⟨6, _⟩  => .inr (.inr (.inl (.wConvL .inpBit .tmp4_tmp1 .toRLCap, .boot 7)))
  | .boot ⟨7, _⟩  => .inl (.rSegRC, false, .boot 8, .boot 8)
  | .boot ⟨8, _⟩  => .inr (.inr (.inl (.wConvL .inpBit .tmp4_tmp2 .toRCAcc, .boot 9)))
  | .boot ⟨9, _⟩  => .inl (.rSegRR, false, .boot 10, .boot 10)
  | .boot ⟨10, _⟩ => .inr (.inr (.inl (.wConvL .inpBit .tmp4_tmp3 .toRR, .boot 11)))
  | .boot ⟨11, _⟩ => .inl (.rSetTmp1Zero, false, .boot 12, .boot 12)
  | .boot ⟨12, _⟩ => .inl (.rShiftTmp1R, false, .boot 13, .boot 13)
  | .boot ⟨13, _⟩ => .inl (.rShiftTmp1R, false, .boot 14, .boot 14)
  | .boot ⟨14, _⟩ => .inl (.rShiftTmp1R, false, .boot 15, .boot 15)
  | .boot ⟨15, _⟩ => .inl (.rShiftTmp1R, false, .boot 16, .boot 16)
  | .boot ⟨16, _⟩ => .inr (.inr (.inl (.wThirdSplit, .boot 17)))
  | .boot ⟨17, _⟩ => .inl (.rMarkTailN, false, .boot 18, .boot 18)
  | .boot ⟨18, _⟩ => .inr (.inl (.lShiftTmp2L, false, .boot 19, .boot 19))
  | .boot ⟨19, _⟩ => .inl (.rMarkTail2Np1, false, .boot 20, .boot 20)
  | .boot ⟨20, _⟩ => .inr (.inl (.lShiftTmp2L, false, .boot 21, .boot 21))
  | .boot ⟨21, _⟩ => .inr (.inl (.lShiftTmp2L, false, .boot 22, .boot 22))
  | .boot ⟨22, _⟩ => .inr (.inl (.lShiftTmp2L, false, .boot 23, .boot 23))
  | .boot ⟨23, _⟩ => .inr (.inl (.lMarkUnif, false, .boot 24, .boot 24))
  | .boot ⟨24, _⟩ => .inl (.rFindAdjStar, false, .boot 25, .boot 25)
  | .boot ⟨25, _⟩ => .inl (.rFirstTmp1ToTmp2, false, .boot 26, .boot 26)
  | .boot ⟨26, _⟩ => .inl (.rSetPcAfterTmp2, false, .boot 27, .boot 27)
  | .boot ⟨27, _⟩ => .inr (.inl (.lShiftTmp2L, false, .boot 28, .boot 28))
  | .boot ⟨28, _⟩ => .inr (.inl (.lMarkParamArea, false, .fetchRead 0 0, .fetchRead 0 0))
  | .boot _       => .inl (.rCommitOut, false, .halt, .halt)
  -- === 5-bit little-endian opcode fetch ===
  | .fetchRead k acc =>
      let acc1 : Fin 32 := ⟨(acc.1 + 2 ^ k.1) % 32, Nat.mod_lt _ (by decide)⟩
      .inl (.rReadInpAtPc, false, .fetchAdv k acc, .fetchAdv k acc1)
  | .fetchAdv k acc =>
      if h : k.1 < 4 then
        .inl (.rShiftPcR, false, .fetchRead ⟨k.1 + 1, by omega⟩ acc, .fetchRead ⟨k.1 + 1, by omega⟩ acc)
      else
        .inl (.rShiftPcR, false, .dispatchOp acc, .dispatchOp acc)
  | .dispatchOp acc => dispatchOpcode acc
  -- === `loadImmA / B / C` (4 steps; step 0 already ran `rMarkImmSeg`) ===
  | .execImm dst ⟨1, _⟩ => .inl (.rSetPcAfterTmp2, false, .execImm dst 2, .execImm dst 2)
  | .execImm dst ⟨2, _⟩ => .inl (.rFirstTmp1ToTmp2, false, .execImm dst 3, .execImm dst 3)
  | .execImm dst ⟨3, _⟩ => .inr (.inr (.inl (.wConvL .inpBit .tmp1_tmp2 (immConvDst dst), .fetchRead 0 0)))
  | .execImm _ _        => .inl (.rCommitOut, false, .halt, .halt)
  -- === `readSliceA j` (7 steps; step 0 already ran `lHasAbove .regC`) ===
  | .execRead j ⟨1, _⟩ => .inl (.rBinToBj .regC, false, .execRead j 2, .execRead j 2)
  | .execRead j ⟨2, _⟩ => .inr (.inr (.inl (.wBoundedBj .shiftLeft .cap (nbTrack j) .const0 .toTmp1, .execRead j 3)))
  | .execRead j ⟨3, _⟩ => .inr (.inl (.lHasAbove .regB, false, .execRead j 4, .execRead j 4))
  | .execRead j ⟨4, _⟩ => .inl (.rBinToBj .regB, false, .execRead j 5, .execRead j 5)
  | .execRead j ⟨5, _⟩ => .inr (.inr (.inl (.wBoundedBj .fillMask .cap .const0 .const0 .toTmp2, .execRead j 6)))
  | .execRead _ ⟨6, _⟩ => .inl (.rReadSliceMask, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execRead _ _      => .inl (.rCommitOut, false, .halt, .halt)
  -- === `subAB` (step 1 = no borrow → copy tmp1; step 2 = borrow → clear regA) ===
  | .execSub ⟨1, _⟩ => .inl (.rCopyTmp1ToRegA, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execSub ⟨2, _⟩ => .inl (.rClearRegA, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execSub _      => .inl (.rCommitOut, false, .halt, .halt)
  -- === `mulAB` (step 0 ran `lLastUnifToTmp2`) ===
  | .execMul ⟨1, _⟩ => .inr (.inr (.inl (.wConvR .regB .unif_tmp2 .toTmp1, .execMul 2)))
  | .execMul ⟨2, _⟩ => .inr (.inr (.inl (.wPipe8Mul, .execMul 3)))
  | .execMul ⟨3, _⟩ => .inl (.rSd1ToRegA, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execMul _      => .inl (.rCommitOut, false, .halt, .halt)
  -- === `divAB` / `modAB` (zero-`bjShift` SRT division!) ===
  | .execDivMod false ⟨0, _⟩ => .inl (.rClearRegA, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execDivMod m ⟨1, _⟩  => .inr (.inl (.lMarkRegBMask, false, .execDivMod m 2, .execDivMod m 2))
  | .execDivMod m ⟨2, _⟩  => .inr (.inl (.lLastTmp1ToTmp2, false, .execDivMod m 3, .execDivMod m 3))
  | .execDivMod m ⟨3, _⟩  => .inr (.inr (.inl (.wConvR .regB .tmp1_tmp2 .toTmp34, .execDivMod m 4)))
  | .execDivMod m ⟨4, _⟩  => .inr (.inl (.lShiftTmp3L, false, .execDivMod m 5, .execDivMod m 5))
  | .execDivMod m ⟨5, _⟩  => .inr (.inl (.lShiftTmp4L, false, .execDivMod m 6, .execDivMod m 6))
  | .execDivMod m ⟨6, _⟩  => .inl (.rPrepGapSeg, false, .execDivMod m 7, .execDivMod m 7)
  | .execDivMod m ⟨7, _⟩  => .inl (.rFirstTmp1ToTmp2, false, .execDivMod m 8, .execDivMod m 8)
  | .execDivMod m ⟨8, _⟩  => .inr (.inr (.inl (.wConvL .const0 .tmp1_tmp2 .toTmp1Fill, .execDivMod m 9)))
  | .execDivMod m ⟨9, _⟩  => .inl (.rFlipTmp1, false, .execDivMod m 10, .execDivMod m 10)
  | .execDivMod m ⟨10, _⟩ => .inl (.rFirstTmp1ToTmp2, false, .execDivMod m 11, .execDivMod m 11)
  | .execDivMod m ⟨11, _⟩ => .inr (.inr (.inl (.wConvL .const0 .tmp1_tmp2 .toTmp1Fill, .execDivMod m 12)))
  | .execDivMod m ⟨12, _⟩ => .inr (.inl (.lLastTmp1ToTmp2, false, .execDivMod m 13, .execDivMod m 13))
  | .execDivMod m ⟨13, _⟩ => .inr (.inr (.inl (.wConvR .regA .tmp1_tmp2 .toTmp2, .execDivMod m 14)))
  | .execDivMod m ⟨14, _⟩ => .inr (.inl (.lShiftTmp2L, false, .execDivMod m 15, .execDivMod m 15))
  | .execDivMod m ⟨15, _⟩ => .inr (.inr (.inl (.wPipe8Div, .execDivMod m 16)))
  | .execDivMod false ⟨16, _⟩ => .inl (.rSd1ToRegA, false, .execDivMod false 17, .execDivMod false 17)
  | .execDivMod false ⟨17, _⟩ => .inl (.rSd2ToTmp1Tail, false, .fetchRead 0 0, .execDivMod false 18)
  | .execDivMod false ⟨18, _⟩ => .inl (.rDecRegA, true, .fetchRead 0 0, .fetchRead 0 0)
  | .execDivMod true ⟨16, _⟩  => .inl (.rSd2ToTmp1Tail, false, .execDivMod true 19, .execDivMod true 18)
  | .execDivMod true ⟨18, _⟩  => .inl (.rAddYshToTmp1Tail, false, .execDivMod true 19, .execDivMod true 19)
  | .execDivMod true ⟨19, _⟩  => .inl (.rFirstTmp4ToTmp2, false, .execDivMod true 20, .execDivMod true 20)
  | .execDivMod true ⟨20, _⟩  => .inr (.inr (.inl (.wConvL .tmp1 .tmp4_tmp2m .toRegA, .fetchRead 0 0)))
  | .execDivMod _ _ => .inl (.rCommitOut, false, .halt, .halt)
  -- === `checkLeBound neg` ===
  | .execChkLe false ⟨1, _⟩ => .inl (.rCmpAccPosLeTmp1, false, .fetchRead 0 0, .execChkLe false 2)
  | .execChkLe true ⟨1, _⟩  => .inl (.rCmpTmp1LeAccNeg, false, .fetchRead 0 0, .execChkLe true 2)
  | .execChkLe _ ⟨2, _⟩     => .inl (.rClearCond, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execChkLe _ _          => .inl (.rCommitOut, false, .halt, .halt)
  -- === `lookupParam` (step 0 ran `rMarkTblHdrs`) ===
  | .execParam ⟨1, _⟩  => .inr (.inl (.lHasAbove .regB, false, .execParam 2, .execParam 2))
  | .execParam ⟨2, _⟩  => .inl (.rBinToBj .regB, false, .execParam 3, .execParam 3)
  | .execParam ⟨3, _⟩  => .inr (.inr (.inl (.wBoundedBj .consumeDelim .prog .tmp1 .const0 .toTmp1, .execParam 4)))
  | .execParam ⟨4, _⟩  => .inl (.rFirstTmp1ToTmp2, false, .execParam 13, .execParam 5)
  | .execParam ⟨5, _⟩  => .inl (.rMarkTblBody, false, .execParam 6, .execParam 6)
  | .execParam ⟨6, _⟩  => .inl (.rMarkEntHdrs, false, .execParam 7, .execParam 7)
  | .execParam ⟨7, _⟩  => .inr (.inl (.lHasAbove .regA, false, .execParam 8, .execParam 8))
  | .execParam ⟨8, _⟩  => .inl (.rBinToBj .regA, false, .execParam 9, .execParam 9)
  | .execParam ⟨9, _⟩  => .inr (.inr (.inl (.wBoundedBj .consumeDelim .prog .tmp1 .const0 .toTmp1, .execParam 10)))
  | .execParam ⟨10, _⟩ => .inl (.rFirstTmp1ToTmp2, false, .execParam 13, .execParam 11)
  | .execParam ⟨11, _⟩ => .inl (.rMarkEntVal, false, .execParam 12, .execParam 12)
  | .execParam ⟨12, _⟩ => .inl (.rFirstTmp1ToTmp2, false, .execImm .regA 3, .execImm .regA 3)
  | .execParam ⟨13, _⟩ => .inl (.rClearRegA, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execParam _       => .inl (.rCommitOut, false, .halt, .halt)
  -- === `lookupMyRules` (step 0 ran `rPrepMyRules`) ===
  | .execMyRule ⟨1, _⟩ _  => .inr (.inl (.lHasAbove .regA, false, .execMyRule 2 false, .execMyRule 2 false))
  | .execMyRule ⟨2, _⟩ _  => .inl (.rBinToBj .regA, false, .execMyRule 3 false, .execMyRule 3 false)
  | .execMyRule ⟨3, _⟩ _  => .inr (.inr (.inl (.wBoundedBj .shiftLeft .prog .tmp1 .const0 .toTmp1, .execMyRule 4 false)))
  | .execMyRule ⟨4, _⟩ _  => .inl (.rReadTmp1At0, false, .execMyRule 5 false, .execMyRule 5 true)
  | .execMyRule ⟨5, _⟩ b0 => .inr (.inr (.inl (.wBoundedBj .shiftLeft .prog .tmp2 .const0 .toTmp1, .execMyRule 6 b0)))
  | .execMyRule ⟨6, _⟩ b0 => .inl (.rReadTmp1At0, false, .execMyRule 7 b0, .execMyRule 8 b0)
  | .execMyRule ⟨7, _⟩ b0 => .inl (.rSetRegA2Bits b0 false, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execMyRule ⟨8, _⟩ b0 => .inl (.rSetRegA2Bits b0 true, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execMyRule _ _       => .inl (.rCommitOut, false, .halt, .halt)
  -- === `writeSliceIfCond` (step 0 ran `rCheckCond` and branched here only on `true`) ===
  | .execWrite ⟨1, _⟩ => .inr (.inl (.lHasAbove .regB, false, .execWrite 2, .execWrite 2))
  | .execWrite ⟨2, _⟩ => .inl (.rBinToBj .regB, false, .execWrite 3, .execWrite 3)
  | .execWrite ⟨3, _⟩ => .inr (.inr (.inl (.wBoundedBj .fillMask .cap .const0 .const0 .toTmp1, .execWrite 4)))
  | .execWrite ⟨4, _⟩ => .inl (.rMaskRegAToTmp2, false, .execWrite 5, .execWrite 5)
  | .execWrite ⟨5, _⟩ => .inr (.inl (.lHasAbove .regC, false, .execWrite 6, .execWrite 6))
  | .execWrite ⟨6, _⟩ => .inl (.rBinToBj .regC, false, .execWrite 7, .execWrite 7)
  | .execWrite ⟨7, _⟩ => .inr (.inr (.inl (.wBoundedBj .shiftRight .cap .tmp1 .tmp2 .toTmp12, .execWrite 8)))
  | .execWrite ⟨8, _⟩ => .inl (.rWriteAccIfTmp1, false, .fetchRead 0 0, .fetchRead 0 0)
  | .execWrite _      => .inl (.rCommitOut, false, .halt, .halt)
  -- === Output commit & halt ===
  | .commitOut => .inl (.rCommitOut, false, .halt, .halt)
  | .halt      => .inr (.inr (.inr ()))

/-- Concrete `MacroSpec` for the rule-language interpreter medium. -/
@[reducible] def ruleInterprSpec : MacroSpec where
  Reg        := InterprReg
  Ctrl       := InterprCtrl
  ROp        := InterprROp
  LOp        := InterprLOp
  WOp        := InterprWOp
  WCell      := InterprWCell
  initReg    := initInterprReg
  ctrl0      := .boot 0
  rStep      := interprRStep
  lStep      := interprLStep
  wInit      := interprWInit
  wStep      := interprWStep
  wIsDone    := interprWIsDone
  wCommit    := interprWCommit
  rWritesOut := fun op => decide (op = .rCommitOut)
  outOfReg   := fun r => r.acc
  dispatch   := interprDispatch

/-- **Concrete finite-alphabet radius-1 Rule-Language Interpreter Computing Medium** (`Theorem 9.2`). -/
def ruleInterprMedium : ComputingMedium (MacroCell ruleInterprSpec) :=
  MacroCA.toMedium ruleInterprSpec

/-! ## Section 3: Invariants (`TapeGeom`, `VMInv`) & Generic Sweep/Wave Lifting Lemmas -/

/-- Full input tape string `X = encodeProgram P ++ encodeBits rL ++ encodeBits rC ++ encodeBits rR`. -/
def interprInput {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) : List StdSym :=
  encodeProgram P ++ encodeBits r.1 ++ encodeBits r.2.1 ++ encodeBits r.2.2

theorem interprInput_length {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (interprInput P r).length = (encodeProgram P).length + 3 * Cap := by
  unfold interprInput
  simp only [List.length_append, encodeBits_length]
  omega

theorem interprInput_no_hash {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    ∀ a ∈ interprInput P r, a ≠ .hash := by
  intro a ha
  unfold interprInput at ha
  simp only [List.mem_append] at ha
  rcases ha with ((h1 | h2) | h3) | h4
  · exact encodeProgram_no_hash P a h1
  · exact encodeBits_no_hash r.1 a h2
  · exact encodeBits_no_hash r.2.1 a h3
  · exact encodeBits_no_hash r.2.2 a h4

/-- Parameter-body byte length `paramEnd` before the unique first `[.star, .star]` marker. -/
def paramBodyLen (P : RuleProgram) : ℕ :=
  (P.params.flatMap encodeParamTable).length

/-- Immutable tape geometry established once by Boot and preserved forever afterward. -/
structure TapeGeom {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg) : Prop where
  inp_eq        : ∀ i, (regs i).inp = (interprInput P r).getD i.1 .star
  isZero_eq     : ∀ i, (regs i).isZero = decide (i.1 = 0)
  isLast_eq     : ∀ i, (regs i).isLast = decide (i.1 + 1 = (encodeProgram P).length + 3 * Cap)
  inProg_eq     : ∀ i, (regs i).inProg = decide (i.1 < (encodeProgram P).length)
  isParamArea_eq : ∀ i, (regs i).isParamArea = decide (i.1 < paramBodyLen P)
  isCap_eq      : ∀ i, (regs i).isCap = decide (i.1 < Cap)
  isUnif_eq     : ∀ i, (regs i).isUnif = decide (i.1 < unifWidth P Cap)
  isTailN_eq    : ∀ i, (regs i).isTailN =
                    decide ((encodeProgram P).length + 3 * Cap - unifWidth P Cap ≤ i.1)
  isTail2Np1_eq : ∀ i, (regs i).isTail2Np1 =
                    decide ((encodeProgram P).length + 3 * Cap - 1 - 2 * unifWidth P Cap ≤ i.1)
  rL_eq         : ∀ i, (regs i).rL = if h : i.1 < Cap then r.1 ⟨i.1, h⟩ else false
  rC_eq         : ∀ i, (regs i).rC = if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false
  rR_eq         : ∀ i, (regs i).rR = if h : i.1 < Cap then r.2.2 ⟨i.1, h⟩ else false

/-- `N`-bit register representation predicate: low `N` bits decode to `v % 2 ^ N`,
and all cells `≥ N` are `false`. -/
def RegRepr {W : ℕ} (N : ℕ) (bits : Fin W → Bool) (v : ℕ) : Prop :=
  natVal N (fun k => if h : k < W then bits ⟨k, h⟩ else false) = v % 2 ^ N ∧
  (∀ i : Fin W, N ≤ i.1 → bits i = false)

/-- Full architectural invariant relating tape registers `regs` to `(pcPos, st : VMState Cap)`. -/
structure VMInv {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (pcPos : ℕ) (st : VMState Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg) : Prop where
  geom    : TapeGeom P r regs
  pc_eq   : ∀ i, (regs i).pc = decide (i.1 = pcPos)
  regA_eq : RegRepr (unifWidth P Cap) (fun i => (regs i).regA) st.regA
  regB_eq : RegRepr (unifWidth P Cap) (fun i => (regs i).regB) st.regB
  regC_eq : RegRepr (unifWidth P Cap) (fun i => (regs i).regC) st.regC
  accP_eq : RegRepr (unifWidth P Cap) (fun i => (regs i).accPos) st.accPos
  accN_eq : RegRepr (unifWidth P Cap) (fun i => (regs i).accNeg) st.accNeg
  cond_eq : ∀ i, (regs i).condOk = st.condOk
  acc_eq  : ∀ i, (regs i).acc = if h : i.1 < Cap then st.acc ⟨i.1, h⟩ else false

/-! ### 3.1 Generic `syncRun` Embedding & Sweep Helpers -/

/-- Functoriality of `syncRun` along any cell embedding `inj : α → β`. -/
theorem syncRun_map {α β : Type*} (inj : α → β)
    (f : Option α → α → Option α → α) (g : Option β → β → Option β → β)
    (hcomm : ∀ L C R, g (L.map inj) (inj C) (R.map inj) = inj (f L C R))
    {W : ℕ} (init : Fin W → α) :
    ∀ t : ℕ, syncRun g (fun i => inj (init i)) t = fun i => inj (syncRun f init t i) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [syncRun_succ, ih]
    funext i
    rw [syncRun_succ]
    unfold syncStep
    have hL : (if h : 0 < i.1 then some (inj (syncRun f init t ⟨i.1 - 1, by omega⟩)) else none) =
        (if h : 0 < i.1 then some (syncRun f init t ⟨i.1 - 1, by omega⟩) else none).map inj := by
      split_ifs <;> rfl
    have hR : (if h : i.1 + 1 < W then some (inj (syncRun f init t ⟨i.1 + 1, h⟩)) else none) =
        (if h : i.1 + 1 < W then some (syncRun f init t ⟨i.1 + 1, h⟩) else none).map inj := by
      split_ifs <;> rfl
    rw [hL, hR, hcomm]

/-- Pointwise rightward sweep when carry is constant `false` (ignores incoming carry). -/
lemma sweepFoldR_pointwise {R : Type*} (g : R → R) {W : ℕ} (regs : Fin W → R) :
    sweepFoldR (fun r _ => (g r, false)) false regs = (fun i => g (regs i), false) := by
  have hc : ∀ k, sweepCarryR (fun r _ => (g r, false)) false regs k = false := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      unfold sweepCarryR
      split_ifs
      · rfl
      · exact ih
  unfold sweepFoldR; exact Prod.ext (funext fun i => rfl) (hc W)

/-- Rightward one-cell shift sweep (`(upd r c, sel r)`): carries `sel (i - 1)` into cell `i`. -/
lemma sweepCarryR_shift1 {R : Type*} (upd : R → Bool → R) (sel : R → Bool)
    {W : ℕ} (c0 : Bool) (regs : Fin W → R) (k : ℕ) (hk : k ≤ W) :
    sweepCarryR (fun r c => (upd r c, sel r)) c0 regs k =
      if h : 0 < k then sel (regs ⟨k - 1, by omega⟩) else c0 := by
  cases k with
  | zero => simp [sweepCarryR]
  | succ k =>
    unfold sweepCarryR
    have hlt : k < W := by omega
    simp [hlt]

/-- Leftward one-cell shift sweep (`(upd r c, sel r)`): carries `sel (i + 1)` into cell `i`. -/
lemma sweepCarryL_shift1 {R : Type*} (upd : R → Bool → R) (sel : R → Bool)
    {W : ℕ} (c0 : Bool) (regs : Fin W → R) (k : ℕ) (hk : k ≤ W) :
    sweepCarryL (fun r c => (upd r c, sel r)) c0 regs k =
      if h : 0 < k then sel (regs ⟨W - k, by omega⟩) else c0 := by
  cases k with
  | zero => simp [sweepCarryL]
  | succ k =>
    unfold sweepCarryL
    have hlt : W - 1 - k < W := by omega
    simp only [hlt, dite_true, Nat.succ_pos]
    have heq : (⟨W - 1 - k, hlt⟩ : Fin W) = ⟨W - (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq]

/-- Rightward prefix-OR sweep (`(upd r c, c || sel r)`): carry at `k` is `∃ j < k, sel j`. -/
lemma sweepCarryR_prefixOr {R : Type*} (upd : R → Bool → R) (sel : R → Bool)
    {W : ℕ} (regs : Fin W → R) :
    ∀ k ≤ W, sweepCarryR (fun r c => (upd r c, c || sel r)) false regs k = true ↔
      ∃ j : Fin W, j.1 < k ∧ sel (regs j) = true := by
  intro k hk
  induction k with
  | zero => simp [sweepCarryR]
  | succ k ih =>
    rw [sweepCarryR]
    have hlt : k < W := by omega
    simp only [hlt, dite_true, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨j, hj, hs⟩ | hs)
      · exact ⟨j, by omega, hs⟩
      · exact ⟨⟨k, hlt⟩, by dsimp only; omega, hs⟩
    · rintro ⟨j, hj, hs⟩
      by_cases hjk : j.1 < k
      · exact Or.inl ⟨j, hjk, hs⟩
      · right; have : j = ⟨k, hlt⟩ := Fin.ext (by dsimp only; omega); rwa [← this]

/-- Leftward suffix-OR sweep (`(upd r c, c || sel r)`): carry at `k` is `∃ j ≥ W - k, sel j`. -/
lemma sweepCarryL_suffixOr {R : Type*} (upd : R → Bool → R) (sel : R → Bool)
    {W : ℕ} (regs : Fin W → R) :
    ∀ k ≤ W, sweepCarryL (fun r c => (upd r c, c || sel r)) false regs k = true ↔
      ∃ j : Fin W, W - k ≤ j.1 ∧ sel (regs j) = true := by
  intro k hk
  induction k with
  | zero =>
    simp only [sweepCarryL, Nat.sub_zero, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj; have := j.isLt; omega
  | succ k ih =>
    rw [sweepCarryL]
    have hlt : W - 1 - k < W := by omega
    simp only [hlt, dite_true, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨j, hj, hs⟩ | hs)
      · exact ⟨j, by omega, hs⟩
      · exact ⟨⟨W - 1 - k, hlt⟩, by dsimp only; omega, hs⟩
    · rintro ⟨j, hj, hs⟩
      by_cases hge : W - k ≤ j.1
      · exact Or.inl ⟨j, hge, hs⟩
      · right; have : j = ⟨W - 1 - k, hlt⟩ := Fin.ext (by dsimp only; omega); rwa [← this]

/-- Rightward interval sweep (`v = (c || start r) && !stop r`) for `start = (i = a)`, `stop = (i = b)` (`a ≤ b ≤ W`). -/
lemma sweepCarryR_interval {R : Type*} (upd : R → Bool → R) (start stop : R → Bool)
    {W a b : ℕ} (hab : a ≤ b) (_hbW : b ≤ W) (regs : Fin W → R)
    (hstart : ∀ i : Fin W, start (regs i) = decide (i.1 = a))
    (hstop : ∀ i : Fin W, stop (regs i) = decide (i.1 = b)) :
    ∀ k ≤ W, sweepCarryR (fun r c => let v := (c || start r) && !stop r; (upd r v, v)) false regs k =
      decide (a < k ∧ k ≤ b) := by
  intro k hk
  induction k with
  | zero => simp [sweepCarryR]
  | succ k ih =>
    rw [sweepCarryR]
    have hlt : k < W := by omega
    simp only [hlt, dite_true, ih (by omega), hstart ⟨k, hlt⟩, hstop ⟨k, hlt⟩]
    by_cases h1 : a ≤ k ∧ k < b
    · have hnb : k ≠ b := by omega
      have hnext : a < k + 1 ∧ k + 1 ≤ b := by omega
      by_cases hlt' : a < k
      · simp [hlt', hnb, hnext, show k ≤ b by omega]
      · have heq : k = a := by omega
        subst heq
        simp only [hnb, decide_true, decide_false, Bool.or_true, Bool.not_false, Bool.and_true]
        symm; exact decide_eq_true (by omega)
    · have hno : ¬ (a < k + 1 ∧ k + 1 ≤ b) := by omega
      by_cases hkb : k = b
      · simp only [hkb, decide_true, Bool.not_true, Bool.and_false]
        symm; exact decide_eq_false (by omega)
      · have hna : ¬ (a < k ∧ k ≤ b) := by omega
        have hka : k ≠ a := by omega
        simp only [hna, hka, hkb, decide_false, Bool.or_false, Bool.false_and]
        symm; exact decide_eq_false hno

/-- Rightward prefix-carry equivalence: two rightward folds whose step agrees on carry for `i < N`
produce identical carries for all `k ≤ N`! -/
lemma sweepCarryR_congr_prefix {R₁ R₂ C : Type*}
    (f₁ : R₁ → C → R₁ × C) (f₂ : R₂ → C → R₂ × C)
    {W₁ W₂ N : ℕ} (h1 : N ≤ W₁) (h2 : N ≤ W₂) (c0 : C)
    (r₁ : Fin W₁ → R₁) (r₂ : Fin W₂ → R₂)
    (hstep : ∀ (j : ℕ) (hj : j < N) (c : C), (f₁ (r₁ ⟨j, by omega⟩) c).2 = (f₂ (r₂ ⟨j, by omega⟩) c).2) :
    ∀ k ≤ N, sweepCarryR f₁ c0 r₁ k = sweepCarryR f₂ c0 r₂ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweepCarryR, sweepCarryR]
    have hk1 : k < W₁ := by omega
    have hk2 : k < W₂ := by omega
    simp only [hk1, hk2, dite_true, ih (by omega)]
    exact hstep k (by omega) _

/-- Leftward suffix-carry equivalence when `f₁, f₂` agree on carry at every cell `i : Fin W`. -/
lemma sweepCarryL_congr {R₁ R₂ C : Type*}
    (f₁ : R₁ → C → R₁ × C) (f₂ : R₂ → C → R₂ × C)
    {W : ℕ} (c0 : C) (r₁ : Fin W → R₁) (r₂ : Fin W → R₂)
    (hstep : ∀ (i : Fin W) (c : C), (f₁ (r₁ i) c).2 = (f₂ (r₂ i) c).2) :
    ∀ k ≤ W, sweepCarryL f₁ c0 r₁ k = sweepCarryL f₂ c0 r₂ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweepCarryL, sweepCarryL]
    have hlt : W - 1 - k < W := by omega
    simp only [hlt, dite_true, ih (by omega)]
    exact hstep ⟨W - 1 - k, hlt⟩ _

/-- Carry preservation when `f r c = (_, c)` for `k ≥ N`. -/
lemma sweepCarryR_const_above {R C : Type*} (f : R → C → R × C)
    {W N : ℕ} (_hNW : N ≤ W) (c0 : C) (regs : Fin W → R)
    (hconst : ∀ (i : Fin W) (c : C), N ≤ i.1 → (f (regs i) c).2 = c) :
    ∀ k, N ≤ k → k ≤ W → sweepCarryR f c0 regs k = sweepCarryR f c0 regs N := by
  intro k hNk hkW
  induction k with
  | zero =>
    have hN0 : N = 0 := by omega
    rw [hN0]
  | succ k ih =>
    by_cases hN : N ≤ k
    · rw [sweepCarryR]
      have hlt : k < W := by omega
      simp only [hlt, dite_true, hconst ⟨k, hlt⟩ _ hN, ih hN (by omega)]
    · have : k + 1 = N := by omega
      rw [this]

/-- Helper: `natVal N` agrees with `natVal W` whenever bits are `false` for `i ≥ N`. -/
lemma natVal_eq_of_zero_above {N W : ℕ} (hNW : N ≤ W) (b : ℕ → Bool)
    (hz : ∀ i, N ≤ i → i < W → b i = false) :
    natVal W b = natVal N b := by
  unfold natVal
  have hsplit : Finset.range W = Finset.range N ∪ Finset.Ico N W := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have h0 : ∑ i ∈ Finset.Ico N W, (if b i = true then 2 ^ i else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    simp only [Finset.mem_Ico] at hi; simp [hz i hi.1 hi.2]
  omega

/-- Helper: `natVal N` mod `2 ^ N` agrees on low `N` bits of a `W`-bit number (`N ≤ W`). -/
lemma natVal_prefix_eq_mod {N W : ℕ} (hNW : N ≤ W) (b : ℕ → Bool) :
    natVal N b = natVal W b % 2 ^ N := by
  have hsplit : natVal W b = natVal N b + 2 ^ N * natVal (W - N) (fun j => b (N + j)) := by
    unfold natVal
    have hu : Finset.range W = Finset.range N ∪ Finset.Ico N W := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i - N) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
    · intro a ha b' hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨N + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi
      dsimp only
      have hadd : N + (i - N) = i := by omega
      simp only [hadd]
      split_ifs
      · rw [← Nat.pow_add, hadd]
      · simp
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (natVal_lt_two_pow N b)]

/-- Helper: `Nat.testBit (natVal N b) j = b j` for `j < N`. -/
lemma testBit_natVal_lt {N : ℕ} (b : ℕ → Bool) {j : ℕ} (hj : j < N) :
    Nat.testBit (natVal N b) j = b j := by
  induction N generalizing j b with
  | zero => omega
  | succ N ih =>
    have hstep : natVal (N + 1) b = (if b 0 then 1 else 0) + 2 * natVal N (fun k => b (k + 1)) := by
      unfold natVal; rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ, mul_comm _ 2]
      have hmul : ∑ x ∈ Finset.range N, (if b (x + 1) = true then 2 * 2 ^ x else 0) =
          2 * ∑ x ∈ Finset.range N, (if b (x + 1) = true then 2 ^ x else 0) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
      rw [hmul, Nat.add_comm]
    rw [hstep]
    cases j with
    | zero =>
      rw [Nat.testBit_zero]; cases b 0 <;> simp
    | succ j' =>
      rw [Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * natVal N (fun k => b (k + 1))) / 2 =
          natVal N (fun k => b (k + 1)) := by cases b 0 <;> simp; omega
      rw [hdiv]
      exact ih (fun k => b (k + 1)) (by omega)

/-- Helper: `testBit (v % 2 ^ N) j = testBit v j` for `j < N`. -/
lemma testBit_mod_two_pow_lt (v N j : ℕ) (hj : j < N) :
    Nat.testBit (v % 2 ^ N) j = Nat.testBit v j := by
  rw [Nat.testBit_mod_two_pow]; simp [hj]

/-! ### 3.2 Concrete Wave Execution Wrappers (`exec_thirdSplit`, `exec_convL/R`, `exec_boundedBj`, `exec_pipe8Mul/Div`) -/

/-- Execute `wThirdSplit` wave on `[p, W)` where `W = p + 3 * m` (`1 ≤ m`, `2 ≤ W`). -/
theorem exec_thirdSplit {W p m : ℕ} (hW : 2 ≤ W) (hm : 1 ≤ m) (hW_eq : W = p + 3 * m)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inr (.inl (.wThirdSplit, nextC))))
    (htmp1 : ∀ i : Fin W, (regs i).tmp1 = decide (i.1 = p))
    (hlast : ∀ i : Fin W, (regs i).isLast = decide (i.1 + 1 = W)) :
    MacroCA.ReadyAt ruleInterprSpec X (t + (4 * W + 1))
      (fun i => { regs i with tmp2 := decide (i.1 = p + m), tmp3 := decide (i.1 = p + 2 * m) })
      outs nextC := by
  have hinit : (fun j : Fin W => interprWInit .wThirdSplit (regs j)) =
      fun j => InterprWCell.third (thirdSplitInit p j) := by
    funext j; simp [interprWInit, thirdSplitInit, htmp1 j, hlast j]
  have hcomm : ∀ L C R, interprWStep .wThirdSplit (L.map InterprWCell.third) (.third C) (R.map InterprWCell.third) =
      .third (thirdSplitStep L C R) := by
    intro L C R; cases L <;> cases R <;> rfl
  have hrun : ∀ k, syncRun (interprWStep .wThirdSplit) (fun j => interprWInit .wThirdSplit (regs j)) k =
      fun j => .third (thirdSplitExact hW_eq hm k j) := by
    intro k; rw [hinit, syncRun_map InterprWCell.third thirdSplitStep (interprWStep .wThirdSplit) hcomm]
    funext j; rw [thirdSplit_exact hW_eq hm k]
  have hW1 : 1 ≤ W := by omega
  have hbef : ∀ k < W, interprWIsDone .wThirdSplit
      (syncRun (interprWStep .wThirdSplit) (fun j => interprWInit .wThirdSplit (regs j)) k ⟨0, by omega⟩) = false := by
    intro k hk; rw [hrun k]; simp [interprWIsDone, thirdSplitExact, show ¬ (W ≤ k) by omega]
  have hat : interprWIsDone .wThirdSplit
      (syncRun (interprWStep .wThirdSplit) (fun j => interprWInit .wThirdSplit (regs j)) W ⟨0, by omega⟩) = true := by
    rw [hrun W]; simp [interprWIsDone, thirdSplitExact]
  have hw := MacroCA.exec_wave ruleInterprSpec hW hW1 X t regs outs ctrl .wThirdSplit nextC hR hD hbef hat
  dsimp only [ruleInterprSpec] at hw
  rw [show 2 * W + 2 * W + 1 = 4 * W + 1 by omega] at hw
  have hcm : (fun i : Fin W => interprWCommit .wThirdSplit (regs i)
      (syncRun (interprWStep .wThirdSplit) (fun j => interprWInit .wThirdSplit (regs j)) W i)) =
      fun i => { regs i with tmp2 := decide (i.1 = p + m), tmp3 := decide (i.1 = p + 2 * m) } := by
    funext i; rw [hrun W]
    simp [interprWCommit, thirdSplitExact, show 2 * m ≤ W by omega]
  rwa [hcm] at hw

/-- Execute `wConvL` wave shifting `src[p .. p + len)` to `[0 .. len)` in `6 * W + 1` ticks! -/
theorem exec_convL {W p len : ℕ} (hW : 2 ≤ W) (hpl : p + len ≤ W)
    (src : ConvSrc) (seg : ConvSegSel) (dst : ConvDst)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inr (.inl (.wConvL src seg dst, nextC))))
    (hzero : ∀ i : Fin W, (regs i).isZero = decide (i.1 = 0))
    (hinS : ∀ i : Fin W, (convSegPair seg (regs i)).1 = decide (p ≤ i.1 ∧ i.1 < p + len))
    (htrig : ∀ i : Fin W, (convSegPair seg (regs i)).2 = decide (i.1 = p ∧ 0 < len)) :
    MacroCA.ReadyAt ruleInterprSpec X (t + (6 * W + 1))
      (fun i => commitConvDst dst (regs i)
        { src := selConvSrc src (regs i), inSeg := decide (p ≤ i.1 ∧ i.1 < p + len),
          trig := false, pkt := none,
          dst := if h : i.1 < len then selConvSrc src (regs ⟨p + i.1, by omega⟩) else false,
          filled := decide (i.1 < len) })
      outs nextC := by
  let srcFn : Fin W → Bool := fun j => selConvSrc src (regs j)
  have hinit : (fun j : Fin W => interprWInit (.wConvL src seg dst) (regs j)) =
      fun j => InterprWCell.conv (bounceConvInit (convInit srcFn p len) j) := by
    funext j; simp [interprWInit, bounceConvInit, convInit, srcFn, hzero j, hinS j, htrig j]
  have hcomm : ∀ L C R, interprWStep (.wConvL src seg dst) (L.map InterprWCell.conv) (.conv C) (R.map InterprWCell.conv) =
      .conv (bounceConvStep false L C R) := by
    intro L C R; cases L <;> cases R <;> rfl
  have hrun : ∀ k, syncRun (interprWStep (.wConvL src seg dst)) (fun j => interprWInit (.wConvL src seg dst) (regs j)) k =
      fun j => .conv (syncRun (bounceConvStep false) (bounceConvInit (convInit srcFn p len)) k j) := by
    intro k; rw [hinit, syncRun_map InterprWCell.conv (bounceConvStep false) _ hcomm]
  have hbc := bounceConv_done (by omega : 1 ≤ W) srcFn p len hpl
  have hbef : ∀ k < 2 * W, interprWIsDone (.wConvL src seg dst)
      (syncRun (interprWStep (.wConvL src seg dst)) (fun j => interprWInit (.wConvL src seg dst) (regs j)) k ⟨0, by omega⟩) = false := by
    intro k hk; rw [hrun k]; exact hbc.1 k hk
  have hat : interprWIsDone (.wConvL src seg dst)
      (syncRun (interprWStep (.wConvL src seg dst)) (fun j => interprWInit (.wConvL src seg dst) (regs j)) (2 * W) ⟨0, by omega⟩) = true := by
    rw [hrun (2 * W)]; exact hbc.2.1
  have hw := MacroCA.exec_wave ruleInterprSpec hW (by omega : 1 ≤ 2 * W) X t regs outs ctrl
    (.wConvL src seg dst) nextC hR hD hbef hat
  dsimp only [ruleInterprSpec] at hw
  rw [show 2 * (2 * W) + 2 * W + 1 = 6 * W + 1 by omega] at hw
  have hcm : (fun i : Fin W => interprWCommit (.wConvL src seg dst) (regs i)
      (syncRun (interprWStep (.wConvL src seg dst)) (fun j => interprWInit (.wConvL src seg dst) (regs j)) (2 * W) i)) =
      fun i => commitConvDst dst (regs i)
        { src := srcFn i, inSeg := decide (p ≤ i.1 ∧ i.1 < p + len), trig := false, pkt := none,
          dst := if h : i.1 < len then srcFn ⟨p + i.1, by omega⟩ else false,
          filled := decide (i.1 < len) } := by
    funext i; rw [hrun (2 * W)]; dsimp only [interprWCommit]
    obtain ⟨hf, hd⟩ := hbc.2.2 i
    cases dst <;> simp [commitConvDst, hf, hd]
  rwa [hcm] at hw

/-- Execute `wConvR` wave right-aligning `src[p .. p + len)` to `[W - len .. W)` in `6 * W + 1` ticks! -/
theorem exec_convR {W p len : ℕ} (hW : 2 ≤ W) (hpl : p + len ≤ W)
    (src : ConvSrc) (seg : ConvSegSel) (dst : ConvDst)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inr (.inl (.wConvR src seg dst, nextC))))
    (hzero : ∀ i : Fin W, (regs i).isZero = decide (i.1 = 0))
    (hinS : ∀ i : Fin W, (convSegPair seg (regs i)).1 = decide (p ≤ i.1 ∧ i.1 < p + len))
    (htrig : ∀ i : Fin W, (convSegPair seg (regs i)).2 = decide (i.1 + 1 = p + len ∧ 0 < len)) :
    MacroCA.ReadyAt ruleInterprSpec X (t + (6 * W + 1))
      (fun i => commitConvDst dst (regs i)
        { src := selConvSrc src (regs i), inSeg := decide (p ≤ i.1 ∧ i.1 < p + len),
          trig := false, pkt := none,
          dst := if h : W - len ≤ i.1 then selConvSrc src (regs ⟨p + (i.1 - (W - len)), by have := i.isLt; omega⟩) else false,
          filled := decide (W - len ≤ i.1) })
      outs nextC := by
  let srcFn : Fin W → Bool := fun j => selConvSrc src (regs j)
  let revSrc : Fin W → Bool := fun k => srcFn ⟨W - 1 - k.1, by have := k.isLt; omega⟩
  let mInit : Fin W → ConvCell := fun j =>
    convInit revSrc (W - (p + len)) len ⟨W - 1 - j.1, by have := j.isLt; omega⟩
  have hinit : (fun j : Fin W => interprWInit (.wConvR src seg dst) (regs j)) =
      fun j => InterprWCell.conv (bounceConvInit mInit j) := by
    funext j
    simp only [interprWInit, bounceConvInit, mInit, convInit, revSrc, hzero j, hinS j, htrig j]
    refine congrArg InterprWCell.conv (congrArg (fun c => BounceConvCell.mk c (decide (j.1 = 0)) false false) ?_)
    have h1 : srcFn j = srcFn ⟨W - 1 - (W - 1 - j.1), by have := j.isLt; omega⟩ := by
      congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)
    have h2 : decide (p ≤ j.1 ∧ j.1 < p + len) =
        decide (W - (p + len) ≤ W - 1 - j.1 ∧ W - 1 - j.1 < W - (p + len) + len) :=
      decide_eq_decide.mpr (by have := j.isLt; omega)
    have h3 : decide (j.1 + 1 = p + len ∧ 0 < len) = decide (W - 1 - j.1 = W - (p + len) ∧ 0 < len) :=
      decide_eq_decide.mpr (by have := j.isLt; omega)
    dsimp only [srcFn] at h1 ⊢
    rw [h1, h2, h3]
  have hcomm : ∀ L C R, interprWStep (.wConvR src seg dst) (L.map InterprWCell.conv) (.conv C) (R.map InterprWCell.conv) =
      .conv (bounceConvStep true L C R) := by
    intro L C R; cases L <;> cases R <;> rfl
  have hrun : ∀ k, syncRun (interprWStep (.wConvR src seg dst)) (fun j => interprWInit (.wConvR src seg dst) (regs j)) k =
      fun j => .conv (syncRun (bounceConvStep true) (bounceConvInit mInit) k j) := by
    intro k; rw [hinit, syncRun_map InterprWCell.conv (bounceConvStep true) _ hcomm]
  have hbc := bounceConvR_done (by omega : 1 ≤ W) srcFn p len hpl
  have hbef : ∀ k < 2 * W, interprWIsDone (.wConvR src seg dst)
      (syncRun (interprWStep (.wConvR src seg dst)) (fun j => interprWInit (.wConvR src seg dst) (regs j)) k ⟨0, by omega⟩) = false := by
    intro k hk; rw [hrun k]; exact hbc.1 k hk
  have hat : interprWIsDone (.wConvR src seg dst)
      (syncRun (interprWStep (.wConvR src seg dst)) (fun j => interprWInit (.wConvR src seg dst) (regs j)) (2 * W) ⟨0, by omega⟩) = true := by
    rw [hrun (2 * W)]; exact hbc.2.1
  have hw := MacroCA.exec_wave ruleInterprSpec hW (by omega : 1 ≤ 2 * W) X t regs outs ctrl
    (.wConvR src seg dst) nextC hR hD hbef hat
  dsimp only [ruleInterprSpec] at hw
  rw [show 2 * (2 * W) + 2 * W + 1 = 6 * W + 1 by omega] at hw
  have hcm : (fun i : Fin W => interprWCommit (.wConvR src seg dst) (regs i)
      (syncRun (interprWStep (.wConvR src seg dst)) (fun j => interprWInit (.wConvR src seg dst) (regs j)) (2 * W) i)) =
      fun i => commitConvDst dst (regs i)
        { src := srcFn i, inSeg := decide (p ≤ i.1 ∧ i.1 < p + len), trig := false, pkt := none,
          dst := if h : W - len ≤ i.1 then srcFn ⟨p + (i.1 - (W - len)), by have := i.isLt; omega⟩ else false,
          filled := decide (W - len ≤ i.1) } := by
    funext i; rw [hrun (2 * W)]; dsimp only [interprWCommit, mInit, revSrc]
    obtain ⟨hd, hf⟩ := hbc.2.2 i
    cases dst <;> simp [commitConvDst, hf, hd]
  rwa [hcm] at hw

/-- Execute `wBoundedBj` wave with budget `B ≤ W` in `4 * min N B + 6 * W + 1 ≤ 10 * W + 1` ticks! -/
theorem exec_boundedBj {W N B : ℕ} (hW : 2 ≤ W) (hBW : B ≤ W)
    (mode : ShiftMode) (bud : BudSel) (v1 v2 : BitTrack) (dst : BjDst)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inr (.inl (.wBoundedBj mode bud v1 v2 dst, nextC))))
    (hzero : ∀ i : Fin W, (regs i).isZero = decide (i.1 = 0))
    (hbud : ∀ i : Fin W, (match bud with | .cap => (regs i).isCap | .prog => (regs i).inProg) = decide (i.1 < B))
    (st0 : BjState) (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (hval : bjVal W st0 = (N : ℤ))
    (hd_eq : ∀ i : Fin W, (regs i).bjD = st0.d i.1)
    (hb_all : ∀ i : Fin W, st0.b i.1 = false) :
    let M := min N B
    let v1Fn : Fin W → Bool := fun j => selBitTrack v1 (regs j)
    let v2Fn : Fin W → Bool := fun j => selBitTrack v2 (regs j)
    MacroCA.ReadyAt ruleInterprSpec X (t + (4 * M + 6 * W + 1))
      (fun i =>
        let res1 : Bool :=
          match mode with
          | .consumeDelim => decide (v1Fn i = true ∧ M ≤ delimRank v1Fn i.1)
          | _ => (shiftApply mode v1Fn v2Fn M i).1
        let res2 : Bool :=
          match mode with
          | .consumeDelim => (syncRun (boundedBjShiftStep .consumeDelim) (boundedBjShiftInit st0 v1Fn v2Fn B) (2 * M + 2 * W) i).val2
          | _ => (shiftApply mode v1Fn v2Fn M i).2
        match dst with
        | .toTmp1  => { regs i with tmp1 := res1 }
        | .toTmp2  => { regs i with tmp2 := res1 }
        | .toTmp12 => { regs i with tmp1 := res1, tmp2 := res2 })
      outs nextC := by
  intro M v1Fn v2Fn
  have hinit : (fun j : Fin W => interprWInit (.wBoundedBj mode bud v1 v2 dst) (regs j)) =
      fun j => InterprWCell.bbj (boundedBjShiftInit st0 v1Fn v2Fn B j) := by
    funext j
    cases bud <;> simp only [interprWInit, boundedBjShiftInit, hzero j, hd_eq j, hb_all j, v1Fn, v2Fn] <;>
      rw [hbud j]
  have hcomm : ∀ L C R, interprWStep (.wBoundedBj mode bud v1 v2 dst) (L.map InterprWCell.bbj) (.bbj C) (R.map InterprWCell.bbj) =
      .bbj (boundedBjShiftStep mode L C R) := by
    intro L C R; cases L <;> cases R <;> rfl
  have hrun : ∀ k, syncRun (interprWStep (.wBoundedBj mode bud v1 v2 dst)) (fun j => interprWInit (.wBoundedBj mode bud v1 v2 dst) (regs j)) k =
      fun j => .bbj (syncRun (boundedBjShiftStep mode) (boundedBjShiftInit st0 v1Fn v2Fn B) k j) := by
    intro k; rw [hinit, syncRun_map InterprWCell.bbj (boundedBjShiftStep mode) _ hcomm]
  have hbj := boundedBjShift_exact mode (by omega : 1 ≤ W) hBW st0 hV hb0 hb1 hval v1Fn v2Fn
  let K := 2 * M + 2 * W
  have hbef : ∀ k < K, interprWIsDone (.wBoundedBj mode bud v1 v2 dst)
      (syncRun (interprWStep (.wBoundedBj mode bud v1 v2 dst)) (fun j => interprWInit (.wBoundedBj mode bud v1 v2 dst) (regs j)) k ⟨0, by omega⟩) = false := by
    intro k hk; rw [hrun k]; exact hbj.1 k hk
  have hat : interprWIsDone (.wBoundedBj mode bud v1 v2 dst)
      (syncRun (interprWStep (.wBoundedBj mode bud v1 v2 dst)) (fun j => interprWInit (.wBoundedBj mode bud v1 v2 dst) (regs j)) K ⟨0, by omega⟩) = true := by
    rw [hrun K]; exact hbj.2.1
  have hw := MacroCA.exec_wave ruleInterprSpec hW (by omega : 1 ≤ K) X t regs outs ctrl
    (.wBoundedBj mode bud v1 v2 dst) nextC hR hD hbef hat
  rw [show 2 * K + 2 * W + 1 = 4 * M + 6 * W + 1 by dsimp only [K]; omega] at hw
  have hcm : (fun i : Fin W => interprWCommit (.wBoundedBj mode bud v1 v2 dst) (regs i)
      (syncRun (interprWStep (.wBoundedBj mode bud v1 v2 dst)) (fun j => interprWInit (.wBoundedBj mode bud v1 v2 dst) (regs j)) K i)) =
      fun i =>
        let res1 : Bool :=
          match mode with
          | .consumeDelim => decide (v1Fn i = true ∧ M ≤ delimRank v1Fn i.1)
          | _ => (shiftApply mode v1Fn v2Fn M i).1
        let res2 : Bool :=
          match mode with
          | .consumeDelim => (syncRun (boundedBjShiftStep .consumeDelim) (boundedBjShiftInit st0 v1Fn v2Fn B) (2 * M + 2 * W) i).val2
          | _ => (shiftApply mode v1Fn v2Fn M i).2
        match dst with
        | .toTmp1  => { regs i with tmp1 := res1 }
        | .toTmp2  => { regs i with tmp2 := res1 }
        | .toTmp12 => { regs i with tmp1 := res1, tmp2 := res2 } := by
    funext i; rw [hrun K]; dsimp only [interprWCommit]
    have hi := hbj.2.2.2 i
    cases mode with
    | consumeDelim =>
      dsimp only [K, M] at hi ⊢
      cases dst <;> simp only [hi]
    | shiftLeft | shiftRight | fillMask =>
      dsimp only [K, M] at hi ⊢
      have h1 : (syncRun (boundedBjShiftStep _) (boundedBjShiftInit st0 v1Fn v2Fn B) (2 * min N B + 2 * W) i).val =
          (shiftApply _ v1Fn v2Fn (min N B) i).1 := congrArg Prod.fst hi
      have h2 : (syncRun (boundedBjShiftStep _) (boundedBjShiftInit st0 v1Fn v2Fn B) (2 * min N B + 2 * W) i).val2 =
          (shiftApply _ v1Fn v2Fn (min N B) i).2 := congrArg Prod.snd hi
      cases dst <;> simp only [h1, h2]
  rwa [hcm] at hw

/-- 2-sweep `binToBj` helper (`lHasAbove src` + `rBinToBj src`, `4 * W` ticks):
produces a valid `BjState` in `bjD` of exact value `natVal W (selRegBit src)`! -/
theorem exec_binToBj {W : ℕ} (hW : 2 ≤ W) (src : RegBitSel)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl midC nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD1 : interprDispatch ctrl = .inr (.inl (.lHasAbove src, false, midC, midC)))
    (hD2 : interprDispatch midC = .inl (.rBinToBj src, false, nextC, nextC)) :
    ∃ (regs' : Fin W → InterprReg) (st : BjState),
      MacroCA.ReadyAt ruleInterprSpec X (t + 4 * W) regs' outs nextC ∧
      BjValid W st ∧ st.b 0 = false ∧ st.b 1 = false ∧
      bjVal W st = ((natVal W (fun k => if h : k < W then selRegBit src (regs ⟨k, h⟩) else false) : ℕ) : ℤ) ∧
      (∀ i : Fin W, (regs' i).bjD = st.d i.1 ∧ st.b i.1 = false) ∧
      (∀ i : Fin W, regs' i = { regs i with tmp4 := (regs' i).tmp4, bjD := (regs' i).bjD }) := by
  let bits : Fin W → Bool := fun i => selRegBit src (regs i)
  have h1 := MacroCA.exec_sweepL ruleInterprSpec hW X t regs outs ctrl (.lHasAbove src) midC midC hR hD1
  simp only [ite_self] at h1
  set regs1 := (sweepFoldL (interprLStep (.lHasAbove src)) false regs).1
  have h2 := MacroCA.exec_sweepR ruleInterprSpec hW X (t + 2 * W) regs1 outs midC (.rBinToBj src) false nextC nextC h1 hD2
  have hout2 : (fun i : Fin W => MacroCA.writeOutMono ruleInterprSpec (outs i)
      ((sweepFoldR (interprRStep (.rBinToBj src)) false regs1).1 i) (ruleInterprSpec.rWritesOut (.rBinToBj src))) = outs := by
    funext i; simp [MacroCA.writeOutMono, ruleInterprSpec]
  rw [hout2] at h2
  simp only [ite_self] at h2
  set regs2 := (sweepFoldR (interprRStep (.rBinToBj src)) false regs1).1
  have hspec := binToBj_spec bits
  let step1 := (sweepFoldL hasAboveStep false (fun i => (bits i, false))).1
  let f2 := fun (r : Bool × Bool × Fin 3) (c : Bool) =>
    let (d', c') := binToBjStep (r.1, r.2.1) c; ((r.1, r.2.1, d'), c')
  let step2 := (sweepFoldR f2 false (fun i => (bits i, (step1 i).2, (0 : Fin 3)))).1
  let st : BjState := ⟨fun i => if h : i < W then (step2 ⟨i, h⟩).2.2 else 0, fun _ => false⟩
  have hcL : ∀ k ≤ W,
      sweepCarryL (interprLStep (.lHasAbove src)) false regs k =
      sweepCarryL hasAboveStep false (fun i => (bits i, false)) k :=
    sweepCarryL_congr _ _ false regs (fun i => (bits i, false))
      (fun i c => by simp [interprLStep, hasAboveStep, bits])
  have hregs1 : ∀ i : Fin W, regs1 i = { regs i with tmp4 := (step1 i).2 } := by
    intro i; dsimp only [regs1, sweepFoldL, interprLStep, step1]
    rw [hcL (W - 1 - i.1) (by omega)]
  have hcR : ∀ k ≤ W,
      sweepCarryR (interprRStep (.rBinToBj src)) false regs1 k =
      sweepCarryR f2 false (fun i => (bits i, (step1 i).2, (0 : Fin 3))) k :=
    sweepCarryR_congr_prefix _ _ (le_refl W) (le_refl W) false regs1 _ (fun j hj c => by
      simp only [interprRStep, f2, hregs1 ⟨j, hj⟩]
      have hsel : selRegBit src { regs ⟨j, hj⟩ with tmp4 := (step1 ⟨j, hj⟩).2 } = bits ⟨j, hj⟩ := by
        cases src <;> rfl
      rw [hsel])
  have hregs2 : ∀ i : Fin W, regs2 i = { regs i with tmp4 := (step1 i).2, bjD := (step2 i).2.2 } := by
    intro i; dsimp only [regs2, sweepFoldR, interprRStep, step2]
    rw [hcR i.1 (le_of_lt i.isLt), hregs1 i]
    have hsel : selRegBit src { regs i with tmp4 := (step1 i).2 } = bits i := by cases src <;> rfl
    simp [f2, hsel]
  refine ⟨regs2, st, ?_, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, ?_, ?_⟩
  · rwa [show t + 2 * W + 2 * W = t + 4 * W by omega] at h2
  · intro i; rw [hregs2 i]; simp [st, i.isLt]
  · intro i; rw [hregs2 i]

/-- Exact 3-tick warmup theorem: after 3 ticks of `warmPipe8Step`, every cell has `warm = 3`
and `cell = pipe8Init defV init i`, and for all `k ≥ 0` at tick `3 + k` its `cell` equals
`syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k i`! -/
private lemma warmPipe8_exact {PVal BVal : Type*} (defV : PVal)
    (sel : PVal → PVal → PVal → PVal → BVal)
    (upd : BVal → PVal → PVal → PVal → PVal → PVal)
    {W : ℕ} (init : Fin W → PVal) :
    let run := syncRun (warmPipe8Step defV sel upd) (fun i => warmPipe8Init defV (init i))
    (∀ t < 3, ∀ i : Fin W, (run t i).warm.1 = t) ∧
    (∀ k : ℕ, ∀ i : Fin W,
      run (3 + k) i = { warm := 3, cell := syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k i }) := by
  intro run
  have h0 : ∀ i : Fin W, run 0 i = warmPipe8Init defV (init i) := fun _ => rfl
  have hstep : ∀ t i, run (t + 1) i = syncStep (warmPipe8Step defV sel upd) (run t) i := by
    intro t i; dsimp only [run]; rw [syncRun_succ]
  have h1 : ∀ i : Fin W, run 1 i = { warm := 1, cell := {
      phase := 0, active := false, val := init i,
      nb1 := if h : 0 < i.1 then init ⟨i.1 - 1, by omega⟩ else defV,
      nb2 := defV, nb3 := defV, bcast := none } } := by
    intro i; rw [hstep 0 i]; unfold syncStep warmPipe8Step
    by_cases hi : 0 < i.1 <;> simp [hi, run, warmPipe8Init]
  have h2 : ∀ i : Fin W, run 2 i = { warm := 2, cell := {
      phase := 0, active := false, val := init i,
      nb1 := if h : 0 < i.1 then init ⟨i.1 - 1, by omega⟩ else defV,
      nb2 := if h : 1 < i.1 then init ⟨i.1 - 2, by omega⟩ else defV,
      nb3 := defV, bcast := none } } := by
    intro i; rw [hstep 1 i]; unfold syncStep warmPipe8Step
    rw [h1 i]; dsimp only
    by_cases hi : 0 < i.1
    · simp only [hi, dite_true, h1 ⟨i.1 - 1, by omega⟩]
      by_cases hi1 : 1 < i.1
      · have hpos : 0 < i.1 - 1 := by omega
        simp only [hi1, hpos, dite_true]; congr 3
      · have hnp : ¬ (0 < i.1 - 1) := by omega
        simp [hi1, hnp]
    · simp [hi, show ¬ (1 < i.1) by omega]
  have h3 : ∀ i : Fin W, run 3 i = { warm := 3, cell := pipe8Init (BVal := BVal) defV init i } := by
    intro i; rw [hstep 2 i]; unfold syncStep warmPipe8Step
    rw [h2 i]; dsimp only
    have hget0 : init i = (pipe8Init (BVal := BVal) defV init i).val := by
      simp [pipe8Init, i.isLt]
    have hget1 : (if h : 0 < i.1 then init ⟨i.1 - 1, by omega⟩ else defV) = (pipe8Init (BVal := BVal) defV init i).nb1 := by
      unfold pipe8Init; dsimp only
      by_cases hi : 0 < i.1
      · have h1' : 0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < (W : ℤ) := by have := i.isLt; omega
        simp only [hi, h1', dite_true]; congr 1; exact Fin.ext (by dsimp only; omega)
      · have h1' : ¬ (0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < (W : ℤ)) := by omega
        simp [hi, h1']
    have hget2 : (if h : 1 < i.1 then init ⟨i.1 - 2, by omega⟩ else defV) = (pipe8Init (BVal := BVal) defV init i).nb2 := by
      unfold pipe8Init; dsimp only
      by_cases hi : 1 < i.1
      · have h2' : 0 ≤ (i.1 : ℤ) - 2 ∧ (i.1 : ℤ) - 2 < (W : ℤ) := by have := i.isLt; omega
        simp only [hi, h2', dite_true]; congr 1; exact Fin.ext (by dsimp only; omega)
      · have h2' : ¬ (0 ≤ (i.1 : ℤ) - 2 ∧ (i.1 : ℤ) - 2 < (W : ℤ)) := by omega
        simp [hi, h2']
    have hget3 : (match (if h : 0 < i.1 then some (run 2 ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.cell.nb2 | none => defV) = (pipe8Init (BVal := BVal) defV init i).nb3 := by
      unfold pipe8Init; dsimp only
      by_cases hi : 0 < i.1
      · simp only [hi, dite_true, h2 ⟨i.1 - 1, by omega⟩]
        by_cases hi2 : 2 < i.1
        · have h3a : 1 < i.1 - 1 := by omega
          have h3b : 0 ≤ (i.1 : ℤ) - 3 ∧ (i.1 : ℤ) - 3 < (W : ℤ) := by have := i.isLt; omega
          simp only [h3a, h3b, dite_true]; congr 1; exact Fin.ext (by dsimp only; omega)
        · have h3a : ¬ (1 < i.1 - 1) := by omega
          have h3b : ¬ (0 ≤ (i.1 : ℤ) - 3 ∧ (i.1 : ℤ) - 3 < (W : ℤ)) := by omega
          simp [h3a, h3b]
      · have h3b : ¬ (0 ≤ (i.1 : ℤ) - 3 ∧ (i.1 : ℤ) - 3 < (W : ℤ)) := by omega
        simp [hi, h3b]
    change ({ warm := 3, cell := {
      phase := 0, active := false, val := init i,
      nb1 := if h : 0 < i.1 then init ⟨i.1 - 1, by omega⟩ else defV,
      nb2 := if h : 1 < i.1 then init ⟨i.1 - 2, by omega⟩ else defV,
      nb3 := match (if h : 0 < i.1 then some (run 2 ⟨i.1 - 1, by omega⟩) else none) with
        | some cL => cL.cell.nb2 | none => defV,
      bcast := none } } : WarmPipe8Cell PVal BVal) = { warm := 3, cell := pipe8Init defV init i }
    rw [hget0, hget1, hget2, hget3]; rfl
  refine ⟨fun t ht i => ?_, fun k => ?_⟩
  · interval_cases t
    · rfl
    · rw [h1 i]; rfl
    · rw [h2 i]; rfl
  · induction k with
    | zero => intro i; exact h3 i
    | succ k ih =>
      intro i
      rw [show 3 + (k + 1) = (3 + k) + 1 by omega, hstep (3 + k) i]
      rw [syncRun_succ]; unfold syncStep warmPipe8Step
      rw [ih i]; dsimp only
      have hL : (if h : 0 < i.1 then some (run (3 + k) ⟨i.1 - 1, by omega⟩) else none).map WarmPipe8Cell.cell =
          if h : 0 < i.1 then some (syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k ⟨i.1 - 1, by omega⟩) else none := by
        by_cases h : 0 < i.1
        · simp [h, ih ⟨i.1 - 1, by omega⟩]
        · simp [h]
      have hR : (if h : i.1 + 1 < W then some (run (3 + k) ⟨i.1 + 1, h⟩) else none).map WarmPipe8Cell.cell =
          if h : i.1 + 1 < W then some (syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k ⟨i.1 + 1, h⟩) else none := by
        by_cases h : i.1 + 1 < W
        · simp [h, ih ⟨i.1 + 1, h⟩]
        · simp [h]
      have hcel : WarmPipe8Cell.mk (3 : Fin 4) (pipe8Step defV sel upd
        ((if h : 0 < i.1 then some (run (3 + k) ⟨i.1 - 1, by omega⟩) else none).map WarmPipe8Cell.cell)
        (syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k i)
        ((if h : i.1 + 1 < W then some (run (3 + k) ⟨i.1 + 1, h⟩) else none).map WarmPipe8Cell.cell)) =
        WarmPipe8Cell.mk (3 : Fin 4) (pipe8Step defV sel upd
          (if h : 0 < i.1 then some (syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k ⟨i.1 - 1, by omega⟩) else none)
          (syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k i)
          (if h : i.1 + 1 < W then some (syncRun (pipe8Step defV sel upd) (pipe8Init defV init) k ⟨i.1 + 1, h⟩) else none)) := by
        rw [hL, hR]
      exact hcel

/-- Execute `wPipe8Mul` wave computing `sd1` with `sdVal W sd1 = x * y` in `16 * N + 4 * W + 7` ticks! -/
theorem exec_pipe8Mul {W N : ℕ} (hW : 2 ≤ W) (hNW : 3 * N + 2 ≤ W)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inr (.inl (.wPipe8Mul, nextC))))
    (x y : ℕ → Bool)
    (hregA : ∀ i : Fin W, ((regs i).regA && (regs i).isUnif) = if i.1 < N then x i.1 else false)
    (htmp1 : ∀ i : Fin W, ((regs i).tmp1 && (regs i).isTailN) = if W - N ≤ i.1 then y (i.1 - (W - N)) else false)
    (htailN : ∀ i : Fin W, (regs i).isTailN = decide (W - N ≤ i.1)) :
    ∃ regs' : Fin W → InterprReg,
      MacroCA.ReadyAt ruleInterprSpec X (t + (16 * N + 4 * W + 7)) regs' outs nextC ∧
      sdVal W (fun i => if h : i < W then (regs' ⟨i, h⟩).sd1 else .zero) =
        ((natVal N x * natVal N y : ℕ) : ℤ) ∧
      (∀ i : Fin W, regs' i = { regs i with sd1 := (regs' i).sd1 }) := by
  let defV : MulPVal := (SD.zero, false, false, false)
  let wstp := warmPipe8Step defV mulSelect mulUpdate
  let stp := pipe8Step defV mulSelect mulUpdate
  let wini : Fin W → WarmPipe8Cell MulPVal MulBVal := fun j => warmPipe8Init defV (mulPipeInit (W := W) N x y j)
  have hinit : (fun j : Fin W => interprWInit .wPipe8Mul (regs j)) =
      fun j => InterprWCell.mul (wini j) := by
    funext j; dsimp only [interprWInit, wini, defV, mulPipeInit]
    rw [hregA j, htmp1 j, htailN j]
  have hcomm : ∀ L C R, interprWStep .wPipe8Mul (L.map InterprWCell.mul) (.mul C) (R.map InterprWCell.mul) =
      .mul (wstp L C R) := by
    intro L C R; cases L <;> cases R <;> rfl
  have hrun : ∀ k, syncRun (interprWStep .wPipe8Mul) (fun j => interprWInit .wPipe8Mul (regs j)) k =
      fun j => .mul (syncRun wstp wini k j) := by
    intro k; rw [hinit, syncRun_map InterprWCell.mul wstp _ hcomm]
  have hwm := warmPipe8_exact defV mulSelect mulUpdate (mulPipeInit (W := W) N x y)
  have hm := pipe8Mul_exact (by omega : 1 ≤ W) hNW x y
  let K := 8 * N + W
  have hbef : ∀ k < 3 + K, interprWIsDone .wPipe8Mul
      (syncRun (interprWStep .wPipe8Mul) (fun j => interprWInit .wPipe8Mul (regs j)) k ⟨0, by omega⟩) = false := by
    intro k hk; rw [hrun k]; dsimp only [interprWIsDone, wini, wstp]
    by_cases hk3 : k < 3
    · have hw := hwm.1 k hk3 ⟨0, by omega⟩
      rw [hw]; simp [show k ≠ 3 by omega]
    · have heq := hwm.2 (k - 3) ⟨0, by omega⟩
      rw [show 3 + (k - 3) = k by omega] at heq
      rw [heq]
      exact hm.1 (k - 3) (by omega)
  have hat : interprWIsDone .wPipe8Mul
      (syncRun (interprWStep .wPipe8Mul) (fun j => interprWInit .wPipe8Mul (regs j)) (3 + K) ⟨0, by omega⟩) = true := by
    rw [hrun (3 + K)]; dsimp only [interprWIsDone, wini, wstp]
    rw [hwm.2 K ⟨0, by omega⟩]
    exact hm.2.1
  have hw := MacroCA.exec_wave ruleInterprSpec hW (by omega : 1 ≤ 3 + K) X t regs outs ctrl
    .wPipe8Mul nextC hR hD hbef hat
  rw [show 2 * (3 + K) + 2 * W + 1 = 16 * N + 4 * W + 7 by dsimp only [K]; omega] at hw
  set regs' := fun i : Fin W => interprWCommit .wPipe8Mul (regs i)
      (syncRun (interprWStep .wPipe8Mul) (fun j => interprWInit .wPipe8Mul (regs j)) (3 + K) i)
  refine ⟨regs', hw, ?_, ?_⟩
  · have hsd : (fun i => if h : i < W then (regs' ⟨i, h⟩).sd1 else .zero) =
        (fun i => if h : i < W then (syncRun stp (pipe8Init defV (mulPipeInit (W := W) N x y)) K ⟨i, h⟩).val.1 else .zero) := by
      funext i; split_ifs with h
      · simp only [regs', hrun (3 + K), interprWCommit, wini, wstp, stp]
        rw [hwm.2 K ⟨i, h⟩]
      · rfl
    rw [hsd]; exact hm.2.2
  · intro i; simp [regs', hrun (3 + K), interprWCommit]

/-- Execute `wPipe8Div` wave computing `sd1` (`Q_raw`) and `sd2` (`R_raw`) in `16 * N + 4 * W + 7` ticks! -/
theorem exec_pipe8Div {W N : ℕ} (hN : 1 ≤ N) (hNW : 2 * N + 4 ≤ W)
    (X : List StdSym) (t : ℕ) (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextC : InterprCtrl)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inr (.inl (.wPipe8Div, nextC))))
    (Ysh R₀ : ℕ → SD)
    (hY_supp : ∀ i, 2 * N ≤ i → Ysh i = .zero)
    (hY_lo : (2 : ℤ) ^ (2 * N - 1) ≤ sdVal W Ysh)
    (hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * N))
    (hR₀_supp : ∀ i, 2 * N + 1 ≤ i → R₀ i = .zero)
    (hR₀_bound : |sdVal W R₀| < sdVal W Ysh)
    (htmp2 : ∀ i : Fin W, (if (regs i).isTail2Np1 then boolToSD (regs i).tmp2 else .zero) =
      if W - 1 - 2 * N ≤ i.1 then R₀ (i.1 - (W - 1 - 2 * N)) else .zero)
    (htmp3 : ∀ i : Fin W, (if (regs i).isTail2Np1 then boolToSD (regs i).tmp3 else .zero) =
      if W - 1 - 2 * N ≤ i.1 then Ysh (i.1 - (W - 1 - 2 * N)) else .zero)
    (htailN : ∀ i : Fin W, (regs i).isTailN = decide (W - N ≤ i.1))
    (hlast : ∀ i : Fin W, (regs i).isLast = decide (i.1 = W - 1))
    (hzero : ∀ i : Fin W, (regs i).isZero = decide (i.1 = 0)) :
    let res := srtDivLoop N Ysh N 0 R₀
    let off := W - 1 - 2 * N
    ∃ regs' : Fin W → InterprReg,
      MacroCA.ReadyAt ruleInterprSpec X (t + (16 * N + 4 * W + 7)) regs' outs nextC ∧
      sdVal N (fun i => if h : i < W then (regs' ⟨i, h⟩).sd1 else .zero) = res.1 ∧
      (∀ (j : ℕ) (hj : j ≤ 2 * N), (regs' ⟨off + j, by omega⟩).sd2 = res.2 j) ∧
      (∀ i : Fin W, i.1 < off → (regs' i).sd2 = .zero) ∧
      (∀ i : Fin W, regs' i = { regs i with sd1 := (regs' i).sd1, sd2 := (regs' i).sd2 }) := by
  intro res off
  let defV : DivPVal := (SD.zero, SD.zero, SD.zero, false, false, false)
  let wstp := warmPipe8Step defV divSelect divUpdate
  let stp := pipe8Step defV divSelect divUpdate
  let wini : Fin W → WarmPipe8Cell DivPVal DivBVal := fun j => warmPipe8Init defV (divPipeInit (W := W) N R₀ Ysh j)
  have hinit : (fun j : Fin W => interprWInit .wPipe8Div (regs j)) =
      fun j => InterprWCell.div (wini j) := by
    funext j
    simp only [interprWInit, wini, defV, divPipeInit, htmp2 j, htmp3 j, htailN j, hlast j, hzero j]
  have hcomm : ∀ L C R, interprWStep .wPipe8Div (L.map InterprWCell.div) (.div C) (R.map InterprWCell.div) =
      .div (wstp L C R) := by
    intro L C R; cases L <;> cases R <;> rfl
  have hrun : ∀ k, syncRun (interprWStep .wPipe8Div) (fun j => interprWInit .wPipe8Div (regs j)) k =
      fun j => .div (syncRun wstp wini k j) := by
    intro k; rw [hinit, syncRun_map InterprWCell.div wstp _ hcomm]
  have hwm := warmPipe8_exact defV divSelect divUpdate (divPipeInit (W := W) N R₀ Ysh)
  have hd := pipe8Div_exact hN hNW Ysh R₀ hY_supp hY_lo hY_hi hR₀_supp hR₀_bound
  let K := 8 * N + W
  have hbef : ∀ k < 3 + K, interprWIsDone .wPipe8Div
      (syncRun (interprWStep .wPipe8Div) (fun j => interprWInit .wPipe8Div (regs j)) k ⟨0, by omega⟩) = false := by
    intro k hk; rw [hrun k]; dsimp only [interprWIsDone, wini, wstp]
    by_cases hk3 : k < 3
    · have hw := hwm.1 k hk3 ⟨0, by omega⟩
      rw [hw]; simp [show k ≠ 3 by omega]
    · have heq := hwm.2 (k - 3) ⟨0, by omega⟩
      rw [show 3 + (k - 3) = k by omega] at heq
      rw [heq]
      exact hd.1 (k - 3) (by omega)
  have hat : interprWIsDone .wPipe8Div
      (syncRun (interprWStep .wPipe8Div) (fun j => interprWInit .wPipe8Div (regs j)) (3 + K) ⟨0, by omega⟩) = true := by
    rw [hrun (3 + K)]; dsimp only [interprWIsDone, wini, wstp]
    rw [hwm.2 K ⟨0, by omega⟩]
    exact hd.2.1
  have hw := MacroCA.exec_wave ruleInterprSpec (by omega : 2 ≤ W) (by omega : 1 ≤ 3 + K) X t regs outs ctrl
    .wPipe8Div nextC hR hD hbef hat
  rw [show 2 * (3 + K) + 2 * W + 1 = 16 * N + 4 * W + 7 by dsimp only [K]; omega] at hw
  set regs' := fun i : Fin W => interprWCommit .wPipe8Div (regs i)
      (syncRun (interprWStep .wPipe8Div) (fun j => interprWInit .wPipe8Div (regs j)) (3 + K) i)
  refine ⟨regs', hw, ?_, ?_, ?_, ?_⟩
  · have hq : (fun i => if h : i < W then (regs' ⟨i, h⟩).sd1 else .zero) =
        (fun i => if h : i < W then (syncRun stp (pipe8Init defV (divPipeInit (W := W) N R₀ Ysh)) K ⟨i, h⟩).val.2.2.1 else .zero) := by
      funext i; split_ifs with h
      · simp only [regs', hrun (3 + K), interprWCommit, wini, wstp, stp]
        rw [hwm.2 K ⟨i, h⟩]
      · rfl
    rw [hq]; exact hd.2.2.1
  · intro j hj; simp only [regs', hrun (3 + K), interprWCommit, wini, wstp]
    rw [hwm.2 K ⟨off + j, by omega⟩]; exact hd.2.2.2.1 j hj
  · intro i hi; simp only [regs', hrun (3 + K), interprWCommit, wini, wstp]
    rw [hwm.2 K i]; exact hd.2.2.2.2 i hi
  · intro i; simp [regs', hrun (3 + K), interprWCommit]

/-! ### 3.3 Rightward Arithmetic Sweep Helpers on `isUnif` and `isTail2Np1` -/

/-- Execute `addBin` on `isUnif` (`[0, N)`) writing `dst` (with carry preserved above `N`). -/
lemma sweepFoldR_addBin_unif {W N : ℕ} (hNW : N ≤ W)
    (upd : InterprReg → Bool → InterprReg) (aSel bSel : InterprReg → Bool)
    (_hupd_a : ∀ r s, (upd r s).isUnif = r.isUnif)
    (regs : Fin W → InterprReg)
    (hunif : ∀ i : Fin W, (regs i).isUnif = decide (i.1 < N))
    (_ha : ∀ i : Fin W, N ≤ i.1 → aSel (regs i) = false)
    (_hb : ∀ i : Fin W, N ≤ i.1 → bSel (regs i) = false)
    (f : InterprReg → Bool → InterprReg × Bool)
    (hf : ∀ r c, f r c = if r.isUnif then
        let (s, c') := addBinStep (aSel r, bSel r) c; (upd r s, c')
      else (upd r false, c)) :
    let res := sweepFoldR f false regs
    let aVal := natVal N (fun k => if h : k < W then aSel (regs ⟨k, h⟩) else false)
    let bVal := natVal N (fun k => if h : k < W then bSel (regs ⟨k, h⟩) else false)
    ∀ (outSel : InterprReg → Bool), (∀ r s, outSel (upd r s) = s) →
      (∀ i : Fin W, N ≤ i.1 → outSel (res.1 i) = false) ∧
      natVal N (fun k => if h : k < W then outSel (res.1 ⟨k, h⟩) else false) +
        (if res.2 then 2 ^ N else 0) = aVal + bVal := by
  intro res aVal bVal outSel hout
  let fStd := fun (p : Bool × Bool) (c : Bool) => let (s, c') := addBinStep p c; ((s, false), c')
  let aN : Fin N → Bool := fun j => aSel (regs ⟨j.1, by omega⟩)
  let bN : Fin N → Bool := fun j => bSel (regs ⟨j.1, by omega⟩)
  have hc_pref : ∀ k ≤ N, sweepCarryR f false regs k = sweepCarryR fStd false (fun j => (aN j, bN j)) k :=
    sweepCarryR_congr_prefix f fStd hNW (le_refl N) false regs _ (fun j hj c => by
      rw [hf]; simp [hunif ⟨j, by omega⟩, hj, fStd, aN, bN])
  have hc_top : res.2 = sweepCarryR fStd false (fun j => (aN j, bN j)) N := by
    change sweepCarryR f false regs W = _
    rw [sweepCarryR_const_above f hNW false regs (fun i c hi => by
      rw [hf]; simp [hunif i, show ¬ (i.1 < N) by omega]) W hNW (le_refl W)]
    exact hc_pref N (le_refl N)
  refine ⟨?_, ?_⟩
  · intro i hi
    dsimp only [res, sweepFoldR]; rw [hf]
    simp [hunif i, show ¬ (i.1 < N) by omega, hout]
  · have hadd := addBin_val aN bN
    have hout_eq : ∀ k (hk : k < N), outSel (res.1 ⟨k, by omega⟩) =
        ((sweepFoldR fStd false (fun j => (aN j, bN j))).1 ⟨k, hk⟩).1 := by
      intro k hk
      dsimp only [res, sweepFoldR]
      rw [hf, hunif ⟨k, by omega⟩]
      simp only [hk, decide_true, ite_true, hout, hc_pref k (le_of_lt hk), fStd, aN, bN]
    have hL : natVal N (fun k => if h : k < W then outSel (res.1 ⟨k, h⟩) else false) =
        natVal N (fun k => if h : k < N then ((sweepFoldR fStd false (fun j => (aN j, bN j))).1 ⟨k, h⟩).1 else false) := by
      unfold natVal; apply Finset.sum_congr rfl; intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      simp [hlt, show k < W by omega, hout_eq k hlt]
    have hA : natVal N (fun k => if h : k < N then aN ⟨k, h⟩ else false) = aVal := by
      unfold natVal aVal; apply Finset.sum_congr rfl; intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      simp [hlt, show k < W by omega, aN]
    have hB : natVal N (fun k => if h : k < N then bN ⟨k, h⟩ else false) = bVal := by
      unfold natVal bVal; apply Finset.sum_congr rfl; intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      simp [hlt, show k < W by omega, bN]
    rw [hL, hc_top]; rw [hA, hB] at hadd; exact hadd

/-- Execute `subBin` on `isUnif` (`[0, N)`), returning exact difference + borrow flag `res.2 = true ↔ aVal < bVal`! -/
lemma sweepFoldR_subBin_unif {W N : ℕ} (hNW : N ≤ W)
    (upd : InterprReg → Bool → InterprReg) (aSel bSel : InterprReg → Bool)
    (regs : Fin W → InterprReg)
    (hunif : ∀ i : Fin W, (regs i).isUnif = decide (i.1 < N))
    (f : InterprReg → Bool → InterprReg × Bool)
    (hf : ∀ r c, f r c = if r.isUnif then
        let (d, b') := subBinStep (aSel r, bSel r) c; (upd r d, b')
      else (upd r false, c)) :
    let res := sweepFoldR f false regs
    let aVal := natVal N (fun k => if h : k < W then aSel (regs ⟨k, h⟩) else false)
    let bVal := natVal N (fun k => if h : k < W then bSel (regs ⟨k, h⟩) else false)
    ∀ (outSel : InterprReg → Bool), (∀ r s, outSel (upd r s) = s) →
      (∀ i : Fin W, N ≤ i.1 → outSel (res.1 i) = false) ∧
      ((natVal N (fun k => if h : k < W then outSel (res.1 ⟨k, h⟩) else false) : ℕ) : ℤ) -
        (if res.2 then (2 : ℤ) ^ N else 0) = (aVal : ℤ) - (bVal : ℤ) := by
  intro res aVal bVal outSel hout
  let fStd := fun (p : Bool × Bool) (c : Bool) => let (d, c') := subBinStep p c; ((d, false), c')
  let aN : Fin N → Bool := fun j => aSel (regs ⟨j.1, by omega⟩)
  let bN : Fin N → Bool := fun j => bSel (regs ⟨j.1, by omega⟩)
  have hc_pref : ∀ k ≤ N, sweepCarryR f false regs k = sweepCarryR fStd false (fun j => (aN j, bN j)) k :=
    sweepCarryR_congr_prefix f fStd hNW (le_refl N) false regs _ (fun j hj c => by
      rw [hf]; simp [hunif ⟨j, by omega⟩, hj, fStd, aN, bN])
  have hc_top : res.2 = sweepCarryR fStd false (fun j => (aN j, bN j)) N := by
    change sweepCarryR f false regs W = _
    rw [sweepCarryR_const_above f hNW false regs (fun i c hi => by
      rw [hf]; simp [hunif i, show ¬ (i.1 < N) by omega]) W hNW (le_refl W)]
    exact hc_pref N (le_refl N)
  refine ⟨?_, ?_⟩
  · intro i hi
    dsimp only [res, sweepFoldR]; rw [hf]
    simp [hunif i, show ¬ (i.1 < N) by omega, hout]
  · have hsub := subBin_val aN bN
    have hout_eq : ∀ k (hk : k < N), outSel (res.1 ⟨k, by omega⟩) =
        ((sweepFoldR fStd false (fun j => (aN j, bN j))).1 ⟨k, hk⟩).1 := by
      intro k hk
      dsimp only [res, sweepFoldR]
      rw [hf, hunif ⟨k, by omega⟩]
      simp only [hk, decide_true, ite_true, hout, hc_pref k (le_of_lt hk), fStd, aN, bN]
    have hL : natVal N (fun k => if h : k < W then outSel (res.1 ⟨k, h⟩) else false) =
        natVal N (fun k => if h : k < N then ((sweepFoldR fStd false (fun j => (aN j, bN j))).1 ⟨k, h⟩).1 else false) := by
      unfold natVal; apply Finset.sum_congr rfl; intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      simp [hlt, show k < W by omega, hout_eq k hlt]
    have hA : natVal N (fun k => if h : k < N then aN ⟨k, h⟩ else false) = aVal := by
      unfold natVal aVal; apply Finset.sum_congr rfl; intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      simp [hlt, show k < W by omega, aN]
    have hB : natVal N (fun k => if h : k < N then bN ⟨k, h⟩ else false) = bVal := by
      unfold natVal bVal; apply Finset.sum_congr rfl; intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      simp [hlt, show k < W by omega, bN]
    rw [hL, hc_top]; rw [hA, hB] at hsub; exact hsub

/-- Execute `rDecRegA` (`subBinStep (regA, false)` with initial borrow `c0 = true`) on `isUnif`:
for `1 ≤ aVal < 2 ^ N`, computes exact `aVal - 1`! -/
lemma sweepFoldR_decRegA {W N : ℕ} (hNW : N ≤ W) (regs : Fin W → InterprReg)
    (hunif : ∀ i : Fin W, (regs i).isUnif = decide (i.1 < N))
    (ha : 1 ≤ natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regA else false)) :
    let res := sweepFoldR (interprRStep .rDecRegA) true regs
    (∀ i : Fin W, N ≤ i.1 → (res.1 i).regA = false) ∧
    natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).regA else false) =
      natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regA else false) - 1 := by
  intro res
  let fN : Bool → Bool → Bool × Bool := fun a c => subBinStep (a, false) c
  let aN : Fin N → Bool := fun j => (regs ⟨j.1, by omega⟩).regA
  have hc_pref : ∀ k ≤ N,
      sweepCarryR (interprRStep .rDecRegA) true regs k = sweepCarryR fN true aN k :=
    sweepCarryR_congr_prefix _ _ hNW (le_refl N) true regs aN (fun j hj c => by
      simp [interprRStep, hunif ⟨j, by omega⟩, hj, fN, aN])
  have htel := sweepFoldR_telescope fN
    (fun a => if a then (1 : ℤ) else 0)
    (fun a => if a then (1 : ℤ) else 0)
    (fun c => if c then (1 : ℤ) else 0)
    (fun a c => by cases a <;> cases c <;> decide)
    true aN N (le_refl N)
  have hsum_in : (∑ i ∈ Finset.range N, (if h : i < N then if aN ⟨i, h⟩ = true then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i) =
      ((natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regA else false) : ℕ) : ℤ) := by
    unfold natVal; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < N := Finset.mem_range.mp hk
    simp only [hlt, show k < W by omega, dite_true, aN]
    by_cases hbit : (regs ⟨k, by omega⟩).regA = true <;> simp [hbit]
  have hsum_out : (∑ i ∈ Finset.range N, (if h : i < N then if (sweepFoldR fN true aN).1 ⟨i, h⟩ = true then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i) =
      ((natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).regA else false) : ℕ) : ℤ) := by
    unfold natVal; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < N := Finset.mem_range.mp hk
    have hbit : (res.1 ⟨k, by omega⟩).regA = (sweepFoldR fN true aN).1 ⟨k, hlt⟩ := by
      dsimp only [res, sweepFoldR, interprRStep]
      rw [hunif ⟨k, by omega⟩, hc_pref k (le_of_lt hlt)]
      simp [hlt, fN, aN]
    simp only [hlt, show k < W by omega, dite_true, hbit]
    by_cases hb : (sweepFoldR fN true aN).1 ⟨k, hlt⟩ = true <;> simp [hb]
  refine ⟨fun i hi => by
    dsimp only [res, sweepFoldR, interprRStep]
    simp [hunif i, show ¬ (i.1 < N) by omega], ?_⟩
  rw [hsum_in, hsum_out] at htel
  have hlt_out : natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).regA else false) < 2 ^ N :=
    natVal_lt_two_pow _ _
  have hlt_in : natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regA else false) < 2 ^ N :=
    natVal_lt_two_pow _ _
  have hpow : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by push_cast; rfl
  cases hb : sweepCarryR fN true aN N <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at htel <;> omega

/-- Execute `rSd1ToRegA` (`sdToBinStep r.sd1 c`, masked to `isUnif`):
- If `0 ≤ sdVal N sd1 < 2 ^ N`, computes exact `natVal N regA = (sdVal N sd1).toNat`.
- More generally, if `0 ≤ sdVal W sd1 < 2 ^ W`, computes exact `natVal N regA = (sdVal W sd1).toNat % 2 ^ N`! -/
lemma sweepFoldR_sd1ToRegA_mod {W N : ℕ} (hNW : N ≤ W) (regs : Fin W → InterprReg)
    (hunif : ∀ i : Fin W, (regs i).isUnif = decide (i.1 < N))
    (V : ℕ) (_hV_lt : V < 2 ^ W)
    (hsd : sdVal W (fun i => if h : i < W then (regs ⟨i, h⟩).sd1 else .zero) = (V : ℤ)) :
    let res := sweepFoldR (interprRStep .rSd1ToRegA) false regs
    RegRepr N (fun i => (res.1 i).regA) V := by
  intro res
  let sdW : Fin W → SD := fun i => (regs i).sd1
  let fStd := fun (d : SD) (c : Bool) => let (b, c') := sdToBinStep d c; (if b then SD.pos else .zero, c')
  have hc_eq : ∀ k ≤ W, sweepCarryR (interprRStep .rSd1ToRegA) false regs k = sweepCarryR fStd false sdW k :=
    sweepCarryR_congr_prefix _ _ (le_refl W) (le_refl W) false regs sdW
      (fun j hj c => by simp [interprRStep, fStd, sdW])
  have hconv := sdToBin_val sdW
  dsimp only at hconv
  have hsd_eq : sdVal W (fun i => if h : i < W then sdW ⟨i, h⟩ else .zero) = (V : ℤ) := hsd
  rw [hsd_eq] at hconv
  set binW : ℕ → Bool := fun i =>
    if h : i < W then (sdToBinStep (sdW ⟨i, h⟩) (sweepCarryR fStd false sdW i)).1 else false
  have hbinW_eq : natVal W (fun i => if h : i < W then ((sweepFoldR fStd false sdW).1 ⟨i, h⟩ == .pos) else false) =
      natVal W binW := by
    unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < W := Finset.mem_range.mp hk
    simp only [hlt, dite_true, sweepFoldR, fStd, binW]
    cases (sdToBinStep (sdW ⟨k, hlt⟩) (sweepCarryR fStd false sdW k)).1 <;> simp
  change ((natVal W (fun i => if h : i < W then ((sweepFoldR fStd false sdW).1 ⟨i, h⟩ == .pos) else false) : ℕ) : ℤ) -
      (if (sweepFoldR fStd false sdW).2 = true then (2 : ℤ) ^ W else 0) = (V : ℤ) at hconv
  rw [hbinW_eq] at hconv
  have hlt_bin : natVal W binW < 2 ^ W := natVal_lt_two_pow W binW
  have hpowW : ((2 ^ W : ℕ) : ℤ) = (2 : ℤ) ^ W := by push_cast; rfl
  have hV_eq : natVal W binW = V := by
    cases hb : (sweepFoldR fStd false sdW).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hconv <;> omega
  refine ⟨?_, fun i hi => by
    dsimp only [res, sweepFoldR, interprRStep]
    simp [hunif i, show ¬ (i.1 < N) by omega]⟩
  have hpref : natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).regA else false) = natVal N binW := by
    unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < N := Finset.mem_range.mp hk
    have hkW : k < W := by omega
    simp only [hkW, dite_true, res, sweepFoldR, interprRStep, hunif ⟨k, hkW⟩, hlt, decide_true,
      Bool.and_true, hc_eq k (le_of_lt hkW), binW, sdW]
  rw [hpref, natVal_prefix_eq_mod hNW binW, hV_eq]

/-- Execute `rSd1ToRegA` on a `0 ≤ V < 2 ^ N` value whose `sdVal N` equals `V` (e.g. SRT quotient)! -/
lemma sweepFoldR_sd1ToRegA_exact {W N : ℕ} (hNW : N ≤ W) (regs : Fin W → InterprReg)
    (hunif : ∀ i : Fin W, (regs i).isUnif = decide (i.1 < N))
    (V : ℕ) (hV_lt : V < 2 ^ N)
    (hsd : sdVal N (fun i => if h : i < W then (regs ⟨i, h⟩).sd1 else .zero) = (V : ℤ)) :
    let res := sweepFoldR (interprRStep .rSd1ToRegA) false regs
    RegRepr N (fun i => (res.1 i).regA) V := by
  intro res
  let sdN : Fin N → SD := fun i => (regs ⟨i.1, by omega⟩).sd1
  let fStd := fun (d : SD) (c : Bool) => let (b, c') := sdToBinStep d c; (if b then SD.pos else .zero, c')
  have hc_pref : ∀ k ≤ N, sweepCarryR (interprRStep .rSd1ToRegA) false regs k = sweepCarryR fStd false sdN k :=
    sweepCarryR_congr_prefix _ _ hNW (le_refl N) false regs sdN
      (fun j hj c => by simp [interprRStep, fStd, sdN])
  have hconv := sdToBin_val sdN
  dsimp only at hconv
  have hsd_eq : sdVal N (fun i => if h : i < N then sdN ⟨i, h⟩ else .zero) = (V : ℤ) := by
    rw [← hsd]; unfold sdVal; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < N := Finset.mem_range.mp hk
    simp [hlt, show k < W by omega, sdN]
  rw [hsd_eq] at hconv
  set binN : ℕ → Bool := fun k =>
    if h : k < W then (res.1 ⟨k, h⟩).regA else false
  have hbin_eq : natVal N (fun i => if h : i < N then ((sweepFoldR fStd false sdN).1 ⟨i, h⟩ == .pos) else false) =
      natVal N binN := by
    unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < N := Finset.mem_range.mp hk
    have hkW : k < W := by omega
    simp only [hlt, hkW, dite_true, res, sweepFoldR, interprRStep, hunif ⟨k, hkW⟩, decide_true,
      Bool.and_true, hc_pref k (le_of_lt hlt), fStd, binN, sdN]
    cases (sdToBinStep (regs ⟨k, hkW⟩).sd1 (sweepCarryR fStd false sdN k)).1 <;> simp
  change ((natVal N (fun i => if h : i < N then ((sweepFoldR fStd false sdN).1 ⟨i, h⟩ == .pos) else false) : ℕ) : ℤ) -
      (if (sweepFoldR fStd false sdN).2 = true then (2 : ℤ) ^ N else 0) = (V : ℤ) at hconv
  rw [hbin_eq] at hconv
  have hlt_bin : natVal N binN < 2 ^ N := natVal_lt_two_pow N binN
  have hpowN : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by push_cast; rfl
  refine ⟨?_, fun i hi => by
    dsimp only [res, sweepFoldR, interprRStep]
    simp [hunif i, show ¬ (i.1 < N) by omega]⟩
  rw [Nat.mod_eq_of_lt hV_lt]
  change natVal N binN = V
  cases hb : (sweepFoldR fStd false sdN).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hconv <;> omega

/-- Execute `rSd2ToTmp1Tail` on the tail `[off, W)` of width `M = 2 * N + 1` (`off = W - M`):
returns two's-complement bits in `tmp1[off..W)` and final borrow `res.2 = decide (R_val < 0)`! -/
lemma sweepFoldR_sd2ToTmp1Tail {W N : ℕ} (hNW : 2 * N + 1 ≤ W) (regs : Fin W → InterprReg)
    (htail : ∀ i : Fin W, (regs i).isTail2Np1 = decide (W - 1 - 2 * N ≤ i.1)) :
    let off := W - 1 - 2 * N
    let M := 2 * N + 1
    let res := sweepFoldR (interprRStep .rSd2ToTmp1Tail) false regs
    let Rval := sdVal M (fun j => if h : off + j < W then (regs ⟨off + j, h⟩).sd2 else .zero)
    (∀ i : Fin W, i.1 < off → (res.1 i).tmp1 = false) ∧
    ((natVal M (fun j => if h : off + j < W then (res.1 ⟨off + j, h⟩).tmp1 else false) : ℕ) : ℤ) -
      (if res.2 then (2 : ℤ) ^ M else 0) = Rval := by
  intro off M res Rval
  let sdM : Fin M → SD := fun j => (regs ⟨off + j.1, by omega⟩).sd2
  let fStd := fun (d : SD) (c : Bool) => let (b, c') := sdToBinStep d c; (if b then SD.pos else .zero, c')
  have hc_zero : ∀ k ≤ off, sweepCarryR (interprRStep .rSd2ToTmp1Tail) false regs k = false := by
    intro k hk; induction k with
    | zero => rfl
    | succ k _ =>
      rw [sweepCarryR]; have hlt : k < W := by omega
      simp only [hlt, dite_true, interprRStep, htail ⟨k, hlt⟩, show ¬ (W - 1 - 2 * N ≤ k) by dsimp only [off] at hk; omega,
        decide_false, Bool.false_eq_true, ite_false]
  have hc_shift : ∀ j ≤ M,
      sweepCarryR (interprRStep .rSd2ToTmp1Tail) false regs (off + j) = sweepCarryR fStd false sdM j := by
    intro j hj; induction j with
    | zero => simp only [Nat.add_zero, sweepCarryR]; exact hc_zero off (le_refl off)
    | succ j ih =>
      rw [show off + (j + 1) = (off + j) + 1 by omega, sweepCarryR, sweepCarryR]
      have h1 : off + j < W := by omega
      have h2 : j < M := by omega
      simp only [h1, h2, dite_true, ih (by omega), interprRStep, htail ⟨off + j, h1⟩,
        show W - 1 - 2 * N ≤ off + j by dsimp only [off]; omega, decide_true, ite_true, fStd, sdM]
  have htop : res.2 = (sweepFoldR fStd false sdM).2 := by
    change sweepCarryR (interprRStep .rSd2ToTmp1Tail) false regs W = sweepCarryR fStd false sdM M
    convert hc_shift M (le_refl M); omega
  have hconv := sdToBin_val sdM
  dsimp only at hconv
  change ((natVal M (fun j => if h : j < M then ((sweepFoldR fStd false sdM).1 ⟨j, h⟩ == .pos) else false) : ℕ) : ℤ) -
      (if (sweepFoldR fStd false sdM).2 = true then (2 : ℤ) ^ M else 0) =
      sdVal M (fun j => if h : j < M then sdM ⟨j, h⟩ else .zero) at hconv
  have hsd_eq : sdVal M (fun j => if h : j < M then sdM ⟨j, h⟩ else .zero) = Rval := by
    unfold sdVal Rval; refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < M := Finset.mem_range.mp hj
    simp [hlt, show off + j < W by omega, sdM]
  have hbin_eq : natVal M (fun j => if h : j < M then ((sweepFoldR fStd false sdM).1 ⟨j, h⟩ == .pos) else false) =
      natVal M (fun j => if h : off + j < W then (res.1 ⟨off + j, h⟩).tmp1 else false) := by
    unfold natVal; refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < M := Finset.mem_range.mp hj
    have hW' : off + j < W := by omega
    simp only [hlt, hW', dite_true, res, sweepFoldR, interprRStep, htail ⟨off + j, hW'⟩,
      show W - 1 - 2 * N ≤ off + j by dsimp only [off]; omega, decide_true, ite_true, hc_shift j (le_of_lt hlt), fStd, sdM]
    cases (sdToBinStep (regs ⟨off + j, hW'⟩).sd2 (sweepCarryR fStd false sdM j)).1 <;> simp
  refine ⟨fun i hi => by
    dsimp only [res, sweepFoldR, interprRStep]
    simp only [htail i, show ¬ (W - 1 - 2 * N ≤ i.1) by dsimp only [off] at hi; omega,
      decide_false, Bool.false_eq_true, ite_false], ?_⟩
  rw [htop, ← hbin_eq, ← hsd_eq]; exact hconv

/-- Execute `rAddYshToTmp1Tail` on `[off, W)` of width `M = 2 * N + 1`:
adds `tmp3` to `tmp1` on `[off, W)` modulo `2 ^ M`! -/
lemma sweepFoldR_addYshToTmp1Tail {W N : ℕ} (hNW : 2 * N + 1 ≤ W) (regs : Fin W → InterprReg)
    (htail : ∀ i : Fin W, (regs i).isTail2Np1 = decide (W - 1 - 2 * N ≤ i.1)) :
    let off := W - 1 - 2 * N
    let M := 2 * N + 1
    let res := sweepFoldR (interprRStep .rAddYshToTmp1Tail) false regs
    (∀ i : Fin W, i.1 < off → (res.1 i).tmp1 = false) ∧
    natVal M (fun j => if h : off + j < W then (res.1 ⟨off + j, h⟩).tmp1 else false) +
      (if res.2 then 2 ^ M else 0) =
      natVal M (fun j => if h : off + j < W then (regs ⟨off + j, h⟩).tmp1 else false) +
      natVal M (fun j => if h : off + j < W then (regs ⟨off + j, h⟩).tmp3 else false) := by
  intro off M res
  let aM : Fin M → Bool := fun j => (regs ⟨off + j.1, by omega⟩).tmp1
  let bM : Fin M → Bool := fun j => (regs ⟨off + j.1, by omega⟩).tmp3
  let fStd := fun (p : Bool × Bool) (c : Bool) => let (s, c') := addBinStep p c; ((s, false), c')
  have hc_zero : ∀ k ≤ off, sweepCarryR (interprRStep .rAddYshToTmp1Tail) false regs k = false := by
    intro k hk; induction k with
    | zero => rfl
    | succ k _ =>
      rw [sweepCarryR]; have hlt : k < W := by omega
      simp only [hlt, dite_true, interprRStep, htail ⟨k, hlt⟩, show ¬ (W - 1 - 2 * N ≤ k) by dsimp only [off] at hk; omega,
        decide_false, Bool.false_eq_true, ite_false]
  have hc_shift : ∀ j ≤ M,
      sweepCarryR (interprRStep .rAddYshToTmp1Tail) false regs (off + j) =
      sweepCarryR fStd false (fun q => (aM q, bM q)) j := by
    intro j hj; induction j with
    | zero => simp only [Nat.add_zero, sweepCarryR]; exact hc_zero off (le_refl off)
    | succ j ih =>
      rw [show off + (j + 1) = (off + j) + 1 by omega, sweepCarryR, sweepCarryR]
      have h1 : off + j < W := by omega
      have h2 : j < M := by omega
      simp only [h1, h2, dite_true, ih (by omega), interprRStep, htail ⟨off + j, h1⟩,
        show W - 1 - 2 * N ≤ off + j by dsimp only [off]; omega, decide_true, ite_true, fStd, aM, bM]
  have htop : res.2 = (sweepFoldR fStd false (fun q => (aM q, bM q))).2 := by
    change sweepCarryR (interprRStep .rAddYshToTmp1Tail) false regs W = _
    have hW_eq : off + M = W := by omega
    exact (congrArg (sweepCarryR (interprRStep .rAddYshToTmp1Tail) false regs) hW_eq.symm).trans
      (hc_shift M (le_refl M))
  have hadd := addBin_val aM bM
  have hout_eq : natVal M (fun j => if h : off + j < W then (res.1 ⟨off + j, h⟩).tmp1 else false) =
      natVal M (fun j => if h : j < M then ((sweepFoldR fStd false (fun q => (aM q, bM q))).1 ⟨j, h⟩).1 else false) := by
    unfold natVal; refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < M := Finset.mem_range.mp hj
    have hW' : off + j < W := by omega
    simp only [hlt, hW', dite_true, res, sweepFoldR, interprRStep, htail ⟨off + j, hW'⟩,
      show W - 1 - 2 * N ≤ off + j by dsimp only [off]; omega, decide_true, ite_true, hc_shift j (le_of_lt hlt), fStd, aM, bM]
  have hA : natVal M (fun j => if h : j < M then aM ⟨j, h⟩ else false) =
      natVal M (fun j => if h : off + j < W then (regs ⟨off + j, h⟩).tmp1 else false) := by
    unfold natVal; refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < M := Finset.mem_range.mp hj
    simp [hlt, show off + j < W by omega, aM]
  have hB : natVal M (fun j => if h : j < M then bM ⟨j, h⟩ else false) =
      natVal M (fun j => if h : off + j < W then (regs ⟨off + j, h⟩).tmp3 else false) := by
    unfold natVal; refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < M := Finset.mem_range.mp hj
    simp [hlt, show off + j < W by omega, bM]
  refine ⟨fun i hi => by
    dsimp only [res, sweepFoldR, interprRStep]
    simp only [htail i, show ¬ (W - 1 - 2 * N ≤ i.1) by dsimp only [off] at hi; omega,
      decide_false, Bool.false_eq_true, ite_false], ?_⟩
  rw [hout_eq, htop, ← hA, ← hB]; exact hadd

/-! ## Section 4: Exact Boot Sequence Verification (`boot_setup_correct`) -/

private lemma getD_interprInput_prog {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) {k : ℕ}
    (hk : k < (encodeProgram P).length) :
    (interprInput P r).getD k .star = (encodeProgram P).getD k .star := by
  unfold interprInput
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hk]

private lemma getD_interprInput_rL {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) {j : ℕ} (hj : j < Cap) :
    (interprInput P r).getD ((encodeProgram P).length + j) .star = boolToSym (r.1 ⟨j, hj⟩) := by
  unfold interprInput
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [hj])]
  simp [encodeBits, hj]

private lemma getD_interprInput_rC {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) {j : ℕ} (hj : j < Cap) :
    (interprInput P r).getD ((encodeProgram P).length + Cap + j) .star = boolToSym (r.2.1 ⟨j, hj⟩) := by
  unfold interprInput
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by simp)]
  have hsub : (encodeProgram P).length + Cap + j - (encodeProgram P ++ encodeBits r.1).length = j := by
    simp
  rw [hsub, List.getElem?_append_left (by simp [hj])]
  simp [encodeBits, hj]

private lemma getD_interprInput_rR {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) {j : ℕ} (hj : j < Cap) :
    (interprInput P r).getD ((encodeProgram P).length + 2 * Cap + j) .star = boolToSym (r.2.2 ⟨j, hj⟩) := by
  unfold interprInput
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  have hsub : (encodeProgram P).length + 2 * Cap + j -
      (encodeProgram P ++ encodeBits r.1 ++ encodeBits r.2.1).length = j := by
    simp; omega
  rw [hsub]
  simp [encodeBits, hj]

private lemma interprInput_ne_star_of_ge_L {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) {k : ℕ}
    (hkL : (encodeProgram P).length ≤ k) (hkW : k < (encodeProgram P).length + 3 * Cap) :
    (interprInput P r).getD k .star ≠ .star := by
  by_cases h1 : k < (encodeProgram P).length + Cap
  · have := getD_interprInput_rL P r (j := k - (encodeProgram P).length) (by omega)
    rw [show (encodeProgram P).length + (k - (encodeProgram P).length) = k by omega] at this
    rw [this]; exact boolToSym_ne_star _
  · by_cases h2 : k < (encodeProgram P).length + 2 * Cap
    · have := getD_interprInput_rC P r (j := k - ((encodeProgram P).length + Cap)) (by omega)
      rw [show (encodeProgram P).length + Cap + (k - ((encodeProgram P).length + Cap)) = k by omega] at this
      rw [this]; exact boolToSym_ne_star _
    · have := getD_interprInput_rR P r (j := k - ((encodeProgram P).length + 2 * Cap)) (by omega)
      rw [show (encodeProgram P).length + 2 * Cap + (k - ((encodeProgram P).length + 2 * Cap)) = k by omega] at this
      rw [this]; exact boolToSym_ne_star _

private lemma paramBodyLen_add_two_le_raw (P : RuleProgram) :
    paramBodyLen P + 2 ≤ (encodeRaw P).length := by
  unfold paramBodyLen encodeRaw encodeParams
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Helper: `rFirstTmp1ToTmp2` finds the unique smallest index `m` where `tmp1` is `true`! -/
private lemma sweepFoldR_firstTrue {W : ℕ}
    (sel : InterprReg → Bool) (upd : InterprReg → Bool → InterprReg)
    (regs : Fin W → InterprReg) (m : ℕ) (hm : m < W)
    (hbefore : ∀ j : Fin W, j.1 < m → sel (regs j) = false)
    (hat : sel (regs ⟨m, hm⟩) = true) :
    let f : InterprReg → Bool → InterprReg × Bool := fun r c => (upd r (sel r && !c), c || sel r)
    (∀ i : Fin W, (sweepFoldR f false regs).1 i = upd (regs i) (decide (i.1 = m))) ∧
    (sweepFoldR f false regs).2 = true := by
  intro f
  have hcarry : ∀ k ≤ W, sweepCarryR f false regs k = decide (m < k) := by
    intro k hk
    have hor := sweepCarryR_prefixOr (fun r c => upd r (sel r && !c)) sel regs k hk
    by_cases hmk : m < k
    · simp only [hmk, decide_true]
      exact hor.mpr ⟨⟨m, hm⟩, hmk, hat⟩
    · simp only [hmk, decide_false]
      cases hc : sweepCarryR f false regs k with
      | false => rfl
      | true =>
        obtain ⟨j, hjk, hj⟩ := hor.mp hc
        have hjm : j.1 < m := by omega
        rw [hbefore j hjm] at hj; cases hj
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only [sweepFoldR, f]
    rw [hcarry i.1 (le_of_lt i.isLt)]
    congr 1
    by_cases him : i.1 = m
    · have hi_eq : i = ⟨m, hm⟩ := Fin.ext him
      subst hi_eq; simp [hat]
    · by_cases hlt : i.1 < m
      · simp [hbefore i hlt, him]
      · simp [show m < i.1 by omega, him]
  · change sweepCarryR f false regs W = true
    rw [hcarry W (le_refl W)]; simp [hm]

/-- Helper: `rFirstTmp1ToTmp2` when `sel` is `false` everywhere returns carry `false` and clears target! -/
private lemma sweepFoldR_firstTrue_none {W : ℕ}
    (sel : InterprReg → Bool) (upd : InterprReg → Bool → InterprReg)
    (regs : Fin W → InterprReg)
    (hnone : ∀ j : Fin W, sel (regs j) = false) :
    let f : InterprReg → Bool → InterprReg × Bool := fun r c => (upd r (sel r && !c), c || sel r)
    (∀ i : Fin W, (sweepFoldR f false regs).1 i = upd (regs i) false) ∧
    (sweepFoldR f false regs).2 = false := by
  intro f
  have hcarry : ∀ k ≤ W, sweepCarryR f false regs k = false := by
    intro k hk
    cases hc : sweepCarryR f false regs k with
    | false => rfl
    | true =>
      obtain ⟨j, _, hj⟩ := (sweepCarryR_prefixOr (fun r c => upd r (sel r && !c)) sel regs k hk).mp hc
      rw [hnone j] at hj; cases hj
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only [sweepFoldR, f]; simp [hnone i]
  · exact hcarry W (le_refl W)

/-- Helper: `lLastTmp1ToTmp2` / `lLastUnifToTmp2` finds the unique largest index `m` where `sel` is `true`! -/
private lemma sweepFoldL_lastTrue {W : ℕ}
    (sel : InterprReg → Bool) (upd : InterprReg → Bool → InterprReg)
    (regs : Fin W → InterprReg) (m : ℕ) (hm : m < W)
    (hafter : ∀ j : Fin W, m < j.1 → sel (regs j) = false)
    (hat : sel (regs ⟨m, hm⟩) = true) :
    let f : InterprReg → Bool → InterprReg × Bool := fun r c => (upd r (sel r && !c), c || sel r)
    (∀ i : Fin W, (sweepFoldL f false regs).1 i = upd (regs i) (decide (i.1 = m))) ∧
    (sweepFoldL f false regs).2 = true := by
  intro f
  have hcarry : ∀ k ≤ W, sweepCarryL f false regs k = decide (W - k ≤ m) := by
    intro k hk
    have hor := sweepCarryL_suffixOr (fun r c => upd r (sel r && !c)) sel regs k hk
    by_cases hmk : W - k ≤ m
    · simp only [hmk, decide_true]
      exact hor.mpr ⟨⟨m, hm⟩, hmk, hat⟩
    · simp only [hmk, decide_false]
      cases hc : sweepCarryL f false regs k with
      | false => rfl
      | true =>
        obtain ⟨j, hjk, hj⟩ := hor.mp hc
        have hmj : m < j.1 := by omega
        rw [hafter j hmj] at hj; cases hj
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only [sweepFoldL, f]
    rw [hcarry (W - 1 - i.1) (by omega)]
    congr 1
    have hsub : W - (W - 1 - i.1) = i.1 + 1 := by omega
    rw [hsub]
    by_cases him : i.1 = m
    · have hi_eq : i = ⟨m, hm⟩ := Fin.ext him
      subst hi_eq; simp [hat]
    · by_cases hgt : m < i.1
      · simp [hafter i hgt, him]
      · simp [show i.1 + 1 ≤ m by omega, him]
  · change sweepCarryL f false regs W = true
    rw [hcarry W (le_refl W)]; simp

/-- Helper: `lMarkUnif` / `lMarkParamArea` marks `[0, m)` given `tmp2 = decide (i = m)`! -/
private lemma sweepFoldL_markLt {W m : ℕ} (hm : m < W)
    (upd : InterprReg → Bool → InterprReg) (sel : InterprReg → Bool)
    (regs : Fin W → InterprReg)
    (hsel : ∀ i : Fin W, sel (regs i) = decide (i.1 = m)) :
    let f : InterprReg → Bool → InterprReg × Bool := fun r c => (upd r c, c || sel r)
    ∀ i : Fin W, (sweepFoldL f false regs).1 i = upd (regs i) (decide (i.1 < m)) := by
  intro f i
  dsimp only [sweepFoldL, f]
  have hor := sweepCarryL_suffixOr upd sel regs (W - 1 - i.1) (by omega)
  have hsub : W - (W - 1 - i.1) = i.1 + 1 := by omega
  congr 1
  by_cases him : i.1 < m
  · simp only [him, decide_true]
    exact hor.mpr ⟨⟨m, hm⟩, by dsimp only; omega, by rw [hsel]; simp⟩
  · simp only [him, decide_false]
    cases hc : sweepCarryL f false regs (W - 1 - i.1) with
    | false => rfl
    | true =>
      obtain ⟨j, hji, hj⟩ := hor.mp hc
      rw [hsel j] at hj; simp only [decide_eq_true_eq] at hj; omega

/-- Helper: `rMarkTailN` / `rMarkTail2Np1` / `rSegRR` marks `[m, W)` given `sel = decide (i = m)`! -/
private lemma sweepFoldR_markGe {W m : ℕ} (hm : m < W)
    (upd : InterprReg → Bool → InterprReg) (sel : InterprReg → Bool)
    (regs : Fin W → InterprReg)
    (hsel : ∀ i : Fin W, sel (regs i) = decide (i.1 = m)) :
    let f : InterprReg → Bool → InterprReg × Bool := fun r c => let v := c || sel r; (upd r v, v)
    ∀ i : Fin W, (sweepFoldR f false regs).1 i = upd (regs i) (decide (m ≤ i.1)) := by
  intro f i
  have hcarry : ∀ k ≤ W, sweepCarryR f false regs k = decide (m < k) := by
    intro k hk
    have hor := sweepCarryR_prefixOr (fun r c => upd r (c || sel r)) sel regs k hk
    by_cases hmk : m < k
    · simp only [hmk, decide_true]; exact hor.mpr ⟨⟨m, hm⟩, hmk, by rw [hsel]; simp⟩
    · simp only [hmk, decide_false]
      cases hc : sweepCarryR f false regs k with
      | false => rfl
      | true =>
        obtain ⟨j, hjk, hj⟩ := hor.mp hc
        rw [hsel j] at hj; simp only [decide_eq_true_eq] at hj; omega
  dsimp only [sweepFoldR, f]
  rw [hcarry i.1 (le_of_lt i.isLt), hsel i]
  congr 1
  by_cases h : m ≤ i.1
  · rcases eq_or_lt_of_le h with rfl | hlt <;> simp [h, hlt]
  · simp [h, show ¬ (m < i.1) by omega, show ¬ (i.1 = m) by omega]

/-- Helper: `rShiftTmp1R` / `rShiftPcR` shifts a 1-hot marker `decide (i = m)` right to `decide (i = m + 1)`. -/
private lemma sweepFoldR_shift1_pos {W m : ℕ}
    (upd : InterprReg → Bool → InterprReg) (sel : InterprReg → Bool)
    (regs : Fin W → InterprReg)
    (hsel : ∀ i : Fin W, sel (regs i) = decide (i.1 = m)) :
    ∀ i : Fin W, (sweepFoldR (fun r c => (upd r c, sel r)) false regs).1 i =
      upd (regs i) (decide (i.1 = m + 1)) := by
  intro i
  dsimp only [sweepFoldR]
  rw [sweepCarryR_shift1 upd sel false regs i.1 (le_of_lt i.isLt)]
  congr 1
  by_cases hi0 : 0 < i.1
  · simp only [hi0, dite_true, hsel ⟨i.1 - 1, by omega⟩]
    exact decide_eq_decide.mpr (by omega)
  · simp only [hi0, dite_false]
    symm; exact decide_eq_false (by omega)

/-- Helper: `lShiftTmp2L` / `lShiftTmp3L` / `lShiftTmp4L` shifts a 1-hot marker `decide (i = m + 1)` left to `decide (i = m)`. -/
private lemma sweepFoldL_shift1_pos {W m : ℕ} (hm : m + 1 < W)
    (upd : InterprReg → Bool → InterprReg) (sel : InterprReg → Bool)
    (regs : Fin W → InterprReg)
    (hsel : ∀ i : Fin W, sel (regs i) = decide (i.1 = m + 1)) :
    ∀ i : Fin W, (sweepFoldL (fun r c => (upd r c, sel r)) false regs).1 i =
      upd (regs i) (decide (i.1 = m)) := by
  intro i
  dsimp only [sweepFoldL]
  rw [sweepCarryL_shift1 upd sel false regs (W - 1 - i.1) (by omega)]
  congr 1
  by_cases hiR : i.1 + 1 < W
  · have hpos : 0 < W - 1 - i.1 := by omega
    simp only [hpos, dite_true, hsel ⟨W - (W - 1 - i.1), by omega⟩]
    exact decide_eq_decide.mpr (by omega)
  · have h0 : ¬ (0 < W - 1 - i.1) := by omega
    simp only [h0, dite_false]
    symm; exact decide_eq_false (by omega)

/-- Helper: `exec_sweepR` specialized to `ruleInterprSpec` when `op ≠ .rCommitOut` (preserves `outs`)! -/
lemma exec_rStep {W : ℕ} (hW : 2 ≤ W) (X : List StdSym) (t : ℕ)
    (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextF nextT : InterprCtrl) (op : InterprROp) (c0 : Bool)
    (hop : op ≠ .rCommitOut)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inl (op, c0, nextF, nextT)) :
    MacroCA.ReadyAt ruleInterprSpec X (t + 2 * W)
      (sweepFoldR (interprRStep op) c0 regs).1 outs
      (if (sweepFoldR (interprRStep op) c0 regs).2 then nextT else nextF) := by
  have h := MacroCA.exec_sweepR ruleInterprSpec hW X t regs outs ctrl op c0 nextF nextT hR hD
  dsimp only at h
  have hout : (fun i : Fin W => MacroCA.writeOutMono ruleInterprSpec (outs i)
      ((sweepFoldR (interprRStep op) c0 regs).1 i) (ruleInterprSpec.rWritesOut op)) = outs := by
    funext i; simp [MacroCA.writeOutMono, hop]
  rwa [hout] at h

/-- Helper: `exec_sweepL` specialized to `ruleInterprSpec`! -/
lemma exec_lStep {W : ℕ} (hW : 2 ≤ W) (X : List StdSym) (t : ℕ)
    (regs : Fin W → InterprReg) (outs : Fin W → StdSym)
    (ctrl nextF nextT : InterprCtrl) (op : InterprLOp)
    (hR : MacroCA.ReadyAt ruleInterprSpec X t regs outs ctrl)
    (hD : interprDispatch ctrl = .inr (.inl (op, false, nextF, nextT))) :
    MacroCA.ReadyAt ruleInterprSpec X (t + 2 * W)
      (sweepFoldL (interprLStep op) false regs).1 outs
      (if (sweepFoldL (interprLStep op) false regs).2 then nextT else nextF) :=
  MacroCA.exec_sweepL ruleInterprSpec hW X t regs outs ctrl op nextF nextT hR hD

/-- **Boot Sequence Exactness (`boot_setup_correct`):**
Starting from `MacroCA.boot_ready` at `t = 1`, in `74 * W + 6` ticks `ruleInterprSpec` reaches
`.fetchRead 0 0` with exact `VMInv P r (paramBodyLen P + 2) stInit regs`, where `stInit.acc = r.2.1`
and all arithmetic registers are `0`! -/
theorem boot_setup_correct {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    let L := (encodeProgram P).length
    let W := L + 3 * Cap
    let X := interprInput P r
    let stInit : VMState Cap :=
      { regA := 0, regB := 0, regC := 0, accPos := 0, accNeg := 0, condOk := false, acc := r.2.1 }
    ∃ regs : Fin W → InterprReg,
      MacroCA.ReadyAt ruleInterprSpec X (74 * W + 6) regs (fun _ => .star) (.fetchRead 0 0) ∧
      VMInv P r (paramBodyLen P + 2) stInit regs := by
  intro L W X stInit
  have hL : L = 6 * (encodeRaw P).length + 19 := encodeProgram_length P
  have hW2 : 2 ≤ W := by omega
  have hgeom := unifWidth_geom P Cap
  set N := unifWidth P Cap
  have hW_eq_4_3N : W = 4 + 3 * N := by omega
  have hN1 : 1 ≤ N := by omega
  have hXlen : X.length = W := interprInput_length P r
  have hR0 : MacroCA.ReadyAt ruleInterprSpec X 1
      (fun i : Fin W => initInterprReg (X.getD i.1 .star)) (fun _ => .star) (.boot 0) :=
    MacroCA.boot_ready ruleInterprSpec (by omega : 1 ≤ W) X (interprInput_no_hash P r)
  -- Step 0: `rMark0` (`c0 = true`)
  have hR1 := exec_rStep hW2 X 1 _ _ (.boot 0) (.boot 1) (.boot 1) .rMark0 true (by decide) hR0 rfl
  simp only [ite_self] at hR1
  have h1_eq : (sweepFoldR (interprRStep .rMark0) true (fun i : Fin W => initInterprReg (X.getD i.1 .star))).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with isZero := decide (i.1 = 0), tmp1 := decide (i.1 = 0) } := by
    funext i; dsimp only [sweepFoldR, interprRStep]
    have hc : ∀ k ≤ W, sweepCarryR (interprRStep .rMark0) true (fun j : Fin W => initInterprReg (X.getD j.1 .star)) k = decide (k = 0) := by
      intro k hk; cases k with
      | zero => rfl
      | succ k => unfold sweepCarryR; simp [show k < W by omega, interprRStep]
    rw [hc i.1 (le_of_lt i.isLt)]
  rw [h1_eq] at hR1
  -- Step 1: `lMarkLast`
  have hR2 := exec_lStep hW2 X (1 + 2 * W) _ _ (.boot 1) (.boot 2) (.boot 2) .lMarkLast hR1 rfl
  simp only [ite_self] at hR2
  have h2_eq : (sweepFoldL (interprLStep .lMarkLast) false _).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), tmp1 := decide (i.1 = 0), isLast := decide (i.1 + 1 = W) } := by
    funext i; dsimp only [sweepFoldL, interprLStep]
    have hc : ∀ k ≤ W, sweepCarryL (interprLStep .lMarkLast) false
        (fun j : Fin W => { initInterprReg (X.getD j.1 .star) with isZero := decide (j.1 = 0), tmp1 := decide (j.1 = 0) }) k =
        decide (0 < k) := by
      intro k hk; cases k with
      | zero => rfl
      | succ k => unfold sweepCarryL; simp [show k < W by omega, interprLStep]
    rw [hc (W - 1 - i.1) (by omega)]
    congr 1; exact (by by_cases h : i.1 + 1 = W <;> simp [h, show (0 < W - 1 - i.1) ↔ i.1 + 1 ≠ W by omega])
  rw [h2_eq] at hR2
  -- Step 2: `lMarkProg`
  have hR3 := exec_lStep hW2 X _ _ _ (.boot 2) (.boot 3) (.boot 3) .lMarkProg hR2 rfl
  simp only [ite_self] at hR3
  have hL_star : X.getD (L - 1) .star = .star := by
    rw [getD_interprInput_prog P r (by omega)]
    have hlast := encodeProgram_last_star P
    rw [List.getD_eq_getElem?_getD] at hlast ⊢
    rw [List.getElem?_eq_getElem (by omega)] at hlast ⊢
    simpa using hlast
  have h3_eq : (sweepFoldL (interprLStep .lMarkProg) false _).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), tmp1 := decide (i.1 = 0),
        isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L) } := by
    funext i; dsimp only [sweepFoldL, interprLStep]
    have hor := sweepCarryL_suffixOr
      (fun r c => { r with inProg := c || (r.inp == .star) })
      (fun r => r.inp == .star)
      (fun j : Fin W => { initInterprReg (X.getD j.1 .star) with
        isZero := decide (j.1 = 0), tmp1 := decide (j.1 = 0), isLast := decide (j.1 + 1 = W) })
      (W - 1 - i.1) (by omega)
    congr 1
    by_cases hiL : i.1 < L
    · simp only [hiL, decide_true]
      by_cases hstar : X.getD i.1 .star = .star
      · simp [initInterprReg, hstar]
      · have hlt : i.1 < L - 1 := by
          by_contra hge
          have heq : i.1 = L - 1 := by omega
          exact hstar (heq ▸ hL_star)
        have hc : sweepCarryL (interprLStep .lMarkProg) false _ (W - 1 - i.1) = true :=
          hor.mpr ⟨⟨L - 1, by omega⟩, by dsimp only; omega, by simp [initInterprReg, hL_star]⟩
        simp [hc]
    · simp only [hiL, decide_false]
      have hns : (X.getD i.1 .star == .star) = false := by
        simp [interprInput_ne_star_of_ge_L P r (by omega) i.isLt]
      have hc : sweepCarryL (interprLStep .lMarkProg) false _ (W - 1 - i.1) = false := by
        cases hcv : sweepCarryL (interprLStep .lMarkProg) false _ (W - 1 - i.1) with
        | false => rfl
        | true =>
          obtain ⟨j, hji, hj⟩ := hor.mp hcv
          simp only [initInterprReg, beq_iff_eq] at hj
          exact absurd hj (interprInput_ne_star_of_ge_L P r (by omega) j.isLt)
      simp [initInterprReg, hns, hc]
  rw [h3_eq] at hR3
  -- Step 3: `rMarkL` (`c0 = true`) → `tmp1 = decide (i = L)`
  have hR4 := exec_rStep hW2 X _ _ _ (.boot 3) (.boot 4) (.boot 4) .rMarkL true (by decide) hR3 rfl
  simp only [ite_self] at hR4
  have h4_eq : (sweepFoldR (interprRStep .rMarkL) true _).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), tmp1 := decide (i.1 = L),
        isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L) } := by
    funext i; dsimp only [sweepFoldR, interprRStep]
    rw [sweepCarryR_shift1 (fun r c => { r with tmp1 := c && !r.inProg }) (fun r => r.inProg) true _ i.1 (le_of_lt i.isLt)]
    congr 1
    by_cases hi0 : 0 < i.1
    · simp only [hi0, dite_true]
      by_cases hiL : i.1 = L
      · simp [hiL, show L - 1 < L by omega]
      · by_cases hlt : i.1 < L
        · simp [hiL, hlt]
        · simp [hiL, hlt, show ¬ (i.1 - 1 < L) by omega]
    · simp [show i.1 = 0 by omega, show ¬ (0 = L) by omega, show 0 < L by omega]
  rw [h4_eq] at hR4
  -- Step 4: `wThirdSplit` on `[L, W)` (`W = L + 3 * Cap`)
  have hR5 := exec_thirdSplit hW2 hCap (show W = L + 3 * Cap from rfl) X _ _ _ (.boot 4) (.boot 5)
    hR4 rfl (fun i => rfl) (fun i => rfl)
  -- Step 5: `rSegRL` → `tmp4 = decide (L ≤ i ∧ i < L + Cap)`
  have hR6 := exec_rStep hW2 X _ _ _ (.boot 5) (.boot 6) (.boot 6) .rSegRL false (by decide) hR5 rfl
  simp only [ite_self] at hR6
  have h6_eq : (sweepFoldR (interprRStep .rSegRL) false _).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L),
        tmp1 := decide (i.1 = L), tmp2 := decide (i.1 = L + Cap), tmp3 := decide (i.1 = L + 2 * Cap),
        tmp4 := decide (L ≤ i.1 ∧ i.1 < L + Cap) } := by
    funext i; dsimp only [sweepFoldR, interprRStep]
    rw [sweepCarryR_interval (fun r v => { r with tmp4 := v }) (fun r => r.tmp1) (fun r => r.tmp2)
      (by omega : L ≤ L + Cap) (by omega : L + Cap ≤ W) _ (fun _ => rfl) (fun _ => rfl) i.1 (le_of_lt i.isLt)]
    congr 1
    by_cases h : L ≤ i.1 ∧ i.1 < L + Cap
    · have : (L < i.1 ∧ i.1 ≤ L + Cap) ∨ i.1 = L := by omega
      have hne : i.1 ≠ L + Cap := by omega
      rcases this with h1 | rfl <;> simp [h, h1, hne]
    · by_cases heq : i.1 = L + Cap
      · simp [h, heq]
      · simp [h, heq, show ¬ (L < i.1 ∧ i.1 ≤ L + Cap) by omega, show ¬ (i.1 = L) by omega]
  rw [h6_eq] at hR6
  -- Step 6: `wConvL .inpBit .tmp4_tmp1 .toRLCap`
  have hR7 := exec_convL hW2 (by omega : L + Cap ≤ W) .inpBit .tmp4_tmp1 .toRLCap X _ _ _
    (.boot 6) (.boot 7) hR6 rfl (fun _ => rfl) (fun _ => rfl) (fun i => by simp [convSegPair, hCap])
  have h7_eq : (fun i : Fin W => commitConvDst .toRLCap _ _) =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L),
        isCap := decide (i.1 < Cap), rL := if h : i.1 < Cap then r.1 ⟨i.1, h⟩ else false,
        tmp1 := decide (i.1 = L), tmp2 := decide (i.1 = L + Cap), tmp3 := decide (i.1 = L + 2 * Cap),
        tmp4 := decide (L ≤ i.1 ∧ i.1 < L + Cap) } := by
    funext i; simp only [commitConvDst, selConvSrc, initInterprReg]
    congr 1; split_ifs with h
    · rw [getD_interprInput_rL P r h, symToBool_boolToSym]
    · rfl
  rw [h7_eq] at hR7
  -- Step 7: `rSegRC` → `tmp4 = decide (L + Cap ≤ i ∧ i < L + 2 * Cap)`
  have hR8 := exec_rStep hW2 X _ _ _ (.boot 7) (.boot 8) (.boot 8) .rSegRC false (by decide) hR7 rfl
  simp only [ite_self] at hR8
  have h8_eq : (sweepFoldR (interprRStep .rSegRC) false _).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L),
        isCap := decide (i.1 < Cap), rL := if h : i.1 < Cap then r.1 ⟨i.1, h⟩ else false,
        tmp1 := decide (i.1 = L), tmp2 := decide (i.1 = L + Cap), tmp3 := decide (i.1 = L + 2 * Cap),
        tmp4 := decide (L + Cap ≤ i.1 ∧ i.1 < L + 2 * Cap) } := by
    funext i; dsimp only [sweepFoldR, interprRStep]
    rw [sweepCarryR_interval (fun r v => { r with tmp4 := v }) (fun r => r.tmp2) (fun r => r.tmp3)
      (by omega : L + Cap ≤ L + 2 * Cap) (by omega : L + 2 * Cap ≤ W) _ (fun _ => rfl) (fun _ => rfl) i.1 (le_of_lt i.isLt)]
    congr 1
    by_cases h : L + Cap ≤ i.1 ∧ i.1 < L + 2 * Cap
    · have : (L + Cap < i.1 ∧ i.1 ≤ L + 2 * Cap) ∨ i.1 = L + Cap := by omega
      have hne : i.1 ≠ L + 2 * Cap := by omega
      rcases this with h1 | rfl <;> simp [h, h1, hne]
    · by_cases heq : i.1 = L + 2 * Cap
      · simp [h, heq]
      · simp [h, heq, show ¬ (L + Cap < i.1 ∧ i.1 ≤ L + 2 * Cap) by omega, show ¬ (i.1 = L + Cap) by omega]
  rw [h8_eq] at hR8
  -- Step 8: `wConvL .inpBit .tmp4_tmp2 .toRCAcc`
  have hR9 := exec_convL hW2 (by omega : (L + Cap) + Cap ≤ W) .inpBit .tmp4_tmp2 .toRCAcc X _ _ _
    (.boot 8) (.boot 9) hR8 rfl (fun _ => rfl)
    (fun i => by simp only [convSegPair, show L + Cap + Cap = L + 2 * Cap by omega])
    (fun i => by simp [convSegPair, hCap])
  have h9_eq : (fun i : Fin W => commitConvDst .toRCAcc _ _) =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L),
        isCap := decide (i.1 < Cap), rL := if h : i.1 < Cap then r.1 ⟨i.1, h⟩ else false,
        rC := if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false,
        acc := if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false,
        tmp1 := decide (i.1 = L), tmp2 := decide (i.1 = L + Cap), tmp3 := decide (i.1 = L + 2 * Cap),
        tmp4 := decide (L + Cap ≤ i.1 ∧ i.1 < L + 2 * Cap) } := by
    funext i; simp only [commitConvDst, selConvSrc, initInterprReg]
    congr 1 <;> (split_ifs with h; · rw [getD_interprInput_rC P r h, symToBool_boolToSym]; · rfl)
  rw [h9_eq] at hR9
  -- Step 9: `rSegRR` → `tmp4 = decide (L + 2 * Cap ≤ i)`
  have hR10 := exec_rStep hW2 X _ _ _ (.boot 9) (.boot 10) (.boot 10) .rSegRR false (by decide) hR9 rfl
  simp only [ite_self] at hR10
  have h10_eq : (sweepFoldR (interprRStep .rSegRR) false _).1 =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L),
        isCap := decide (i.1 < Cap), rL := if h : i.1 < Cap then r.1 ⟨i.1, h⟩ else false,
        rC := if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false,
        acc := if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false,
        tmp1 := decide (i.1 = L), tmp2 := decide (i.1 = L + Cap), tmp3 := decide (i.1 = L + 2 * Cap),
        tmp4 := decide (L + 2 * Cap ≤ i.1) } := by
    funext i
    exact sweepFoldR_markGe (by omega : L + 2 * Cap < W) (fun r v => { r with tmp4 := v }) (fun r => r.tmp3) _ (fun _ => rfl) i
  rw [h10_eq] at hR10
  -- Step 10: `wConvL .inpBit .tmp4_tmp3 .toRR`
  have hR11 := exec_convL hW2 (by omega : (L + 2 * Cap) + Cap ≤ W) .inpBit .tmp4_tmp3 .toRR X _ _ _
    (.boot 10) (.boot 11) hR10 rfl (fun _ => rfl)
    (fun i => by simp only [convSegPair]; exact decide_eq_decide.mpr (by have := i.isLt; omega))
    (fun i => by simp [convSegPair, hCap])
  have h11_eq : (fun i : Fin W => commitConvDst .toRR _ _) =
      fun i : Fin W => { initInterprReg (X.getD i.1 .star) with
        isZero := decide (i.1 = 0), isLast := decide (i.1 + 1 = W), inProg := decide (i.1 < L),
        isCap := decide (i.1 < Cap), rL := if h : i.1 < Cap then r.1 ⟨i.1, h⟩ else false,
        rC := if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false,
        rR := if h : i.1 < Cap then r.2.2 ⟨i.1, h⟩ else false,
        acc := if h : i.1 < Cap then r.2.1 ⟨i.1, h⟩ else false,
        tmp1 := decide (i.1 = L), tmp2 := decide (i.1 = L + Cap), tmp3 := decide (i.1 = L + 2 * Cap),
        tmp4 := decide (L + 2 * Cap ≤ i.1) } := by
    funext i; simp only [commitConvDst, selConvSrc, initInterprReg]
    congr 1; split_ifs with h
    · rw [getD_interprInput_rR P r h, symToBool_boolToSym]
    · rfl
  rw [h11_eq] at hR11
  -- Steps 11..15: `rSetTmp1Zero` + 4 × `rShiftTmp1R` → `tmp1 = decide (i = 4)`
  have hR12 := exec_rStep hW2 X _ _ _ (.boot 11) (.boot 12) (.boot 12) .rSetTmp1Zero false (by decide) hR11 rfl
  simp only [ite_self] at hR12
  rw [show (sweepFoldR (interprRStep .rSetTmp1Zero) false _).1 = fun i : Fin W => { _ with tmp1 := decide (i.1 = 0) } from
    congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with tmp1 := r.isZero }) _)] at hR12
  have hR13 := exec_rStep hW2 X _ _ _ (.boot 12) (.boot 13) (.boot 13) .rShiftTmp1R false (by decide) hR12 rfl
  simp only [ite_self] at hR13
  rw [funext (sweepFoldR_shift1_pos (m := 0) (fun r c => { r with tmp1 := c }) (fun r => r.tmp1) _ (fun _ => rfl))] at hR13
  have hR14 := exec_rStep hW2 X _ _ _ (.boot 13) (.boot 14) (.boot 14) .rShiftTmp1R false (by decide) hR13 rfl
  simp only [ite_self] at hR14
  rw [funext (sweepFoldR_shift1_pos (m := 1) (fun r c => { r with tmp1 := c }) (fun r => r.tmp1) _ (fun _ => rfl))] at hR14
  have hR15 := exec_rStep hW2 X _ _ _ (.boot 14) (.boot 15) (.boot 15) .rShiftTmp1R false (by decide) hR14 rfl
  simp only [ite_self] at hR15
  rw [funext (sweepFoldR_shift1_pos (m := 2) (fun r c => { r with tmp1 := c }) (fun r => r.tmp1) _ (fun _ => rfl))] at hR15
  have hR16 := exec_rStep hW2 X _ _ _ (.boot 15) (.boot 16) (.boot 16) .rShiftTmp1R false (by decide) hR15 rfl
  simp only [ite_self] at hR16
  rw [funext (sweepFoldR_shift1_pos (m := 3) (fun r c => { r with tmp1 := c }) (fun r => r.tmp1) _ (fun _ => rfl))] at hR16
  -- Step 16: `wThirdSplit` on `[4, W)` (`W = 4 + 3 * N`) → `tmp2 = (4 + N)`, `tmp3 = (4 + 2 * N) = (W - N)`
  have hR17 := exec_thirdSplit hW2 hN1 hW_eq_4_3N X _ _ _ (.boot 16) (.boot 17)
    hR16 rfl (fun _ => rfl) (fun _ => rfl)
  -- Step 17: `rMarkTailN` → `isTailN = decide (W - N ≤ i)`
  have hR18 := exec_rStep hW2 X _ _ _ (.boot 17) (.boot 18) (.boot 18) .rMarkTailN false (by decide) hR17 rfl
  simp only [ite_self] at hR18
  rw [funext (sweepFoldR_markGe (m := W - N) (by omega) (fun r v => { r with isTailN := v }) (fun r => r.tmp3) _
    (fun i => by dsimp only; exact decide_eq_decide.mpr (by omega)))] at hR18
  -- Step 18: `lShiftTmp2L` → `tmp2 = (3 + N) = (W - 1 - 2 * N)`
  have hR19 := exec_lStep hW2 X _ _ _ (.boot 18) (.boot 19) (.boot 19) .lShiftTmp2L hR18 rfl
  simp only [ite_self] at hR19
  rw [funext (sweepFoldL_shift1_pos (m := 3 + N) (by omega) (fun r c => { r with tmp2 := c }) (fun r => r.tmp2) _
    (fun i => by dsimp only; exact decide_eq_decide.mpr (by omega)))] at hR19
  -- Step 19: `rMarkTail2Np1` → `isTail2Np1 = decide (W - 1 - 2 * N ≤ i)`
  have hR20 := exec_rStep hW2 X _ _ _ (.boot 19) (.boot 20) (.boot 20) .rMarkTail2Np1 false (by decide) hR19 rfl
  simp only [ite_self] at hR20
  rw [funext (sweepFoldR_markGe (m := W - 1 - 2 * N) (by omega) (fun r v => { r with isTail2Np1 := v }) (fun r => r.tmp2) _
    (fun i => by dsimp only; exact decide_eq_decide.mpr (by omega)))] at hR20
  -- Steps 20..22: 3 × `lShiftTmp2L` → `tmp2 = decide (i = N)`
  have hR21 := exec_lStep hW2 X _ _ _ (.boot 20) (.boot 21) (.boot 21) .lShiftTmp2L hR20 rfl
  simp only [ite_self] at hR21
  rw [funext (sweepFoldL_shift1_pos (m := 2 + N) (by omega) (fun r c => { r with tmp2 := c }) (fun r => r.tmp2) _
    (fun i => by dsimp only; exact decide_eq_decide.mpr (by omega)))] at hR21
  have hR22 := exec_lStep hW2 X _ _ _ (.boot 21) (.boot 22) (.boot 22) .lShiftTmp2L hR21 rfl
  simp only [ite_self] at hR22
  rw [funext (sweepFoldL_shift1_pos (m := 1 + N) (by omega) (fun r c => { r with tmp2 := c }) (fun r => r.tmp2) _
    (fun i => by dsimp only; exact decide_eq_decide.mpr (by omega)))] at hR22
  have hR23 := exec_lStep hW2 X _ _ _ (.boot 22) (.boot 23) (.boot 23) .lShiftTmp2L hR22 rfl
  simp only [ite_self] at hR23
  rw [funext (sweepFoldL_shift1_pos (m := N) (by omega) (fun r c => { r with tmp2 := c }) (fun r => r.tmp2) _
    (fun i => by dsimp only; exact decide_eq_decide.mpr (by omega)))] at hR23
  -- Step 23: `lMarkUnif` → `isUnif = decide (i < N)`
  have hR24 := exec_lStep hW2 X _ _ _ (.boot 23) (.boot 24) (.boot 24) .lMarkUnif hR23 rfl
  simp only [ite_self] at hR24
  rw [funext (sweepFoldL_markLt (m := N) (by omega) (fun r c => { r with isUnif := c }) (fun r => r.tmp2) _
    (fun _ => rfl))] at hR24
  -- Step 24: `rFindAdjStar` → `tmp1 = decide (0 < i ∧ X[i - 1] = .star ∧ X[i] = .star)`
  have hR25 := exec_rStep hW2 X _ _ _ (.boot 24) (.boot 25) (.boot 25) .rFindAdjStar false (by decide) hR24 rfl
  simp only [ite_self] at hR25
  set regs25 := (sweepFoldR (interprRStep .rFindAdjStar) false _).1
  have hPB_lt : paramBodyLen P + 2 ≤ (encodeRaw P).length := paramBodyLen_add_two_le_raw P
  have h25_tmp1 : ∀ i : Fin W, (regs25 i).tmp1 =
      ((if h : 0 < i.1 then (X.getD (i.1 - 1) .star == .star) else false) && (X.getD i.1 .star == .star)) := by
    intro i; dsimp only [regs25, sweepFoldR, interprRStep]
    rw [sweepCarryR_shift1 (fun r c => { r with tmp1 := c && (r.inp == .star) })
      (fun r => r.inp == .star) false _ i.1 (le_of_lt i.isLt)]
    simp [initInterprReg]
  have hX_param : ∀ k < (encodeParams P.params).length,
      X.getD k .star = (encodeParams P.params)[k]'(by omega) := by
    intro k hk
    have hk_raw : k < (encodeRaw P).length := by unfold encodeRaw; simp only [List.length_append]; omega
    rw [getD_interprInput_prog P r (by omega), encodeProgram_getElem_of_lt_raw P hk_raw]
    unfold encodeRaw
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hk,
      List.getElem?_eq_getElem hk]; rfl
  have h25_before : ∀ j : Fin W, j.1 < paramBodyLen P + 1 → (regs25 j).tmp1 = false := by
    intro j hj
    rw [h25_tmp1 j]
    by_cases hj0 : 0 < j.1
    · simp only [hj0, dite_true]
      have hno := encodeParams_no_adj_star_inside P.params
      have hlen_p : (encodeParams P.params).length = paramBodyLen P + 2 := by
        unfold encodeParams paramBodyLen; simp
      have h1 : X.getD (j.1 - 1) .star = (P.params.flatMap encodeParamTable)[j.1 - 1]'(by unfold paramBodyLen at hj; omega) := by
        rw [hX_param (j.1 - 1) (by omega)]
        unfold encodeParams; rw [List.getElem_append_left (by unfold paramBodyLen at hj; omega)]
      by_cases hjeq : j.1 = paramBodyLen P
      · have hpos : (P.params.flatMap encodeParamTable).length > 0 := by unfold paramBodyLen at hjeq; omega
        have hne := hno.2 hpos
        have h1' : X.getD (j.1 - 1) .star ≠ .star := by
          rw [h1]; convert hne using 3; unfold paramBodyLen at hjeq; omega
        simp [h1']
      · have hjlt : j.1 < paramBodyLen P := by omega
        have h2 : X.getD j.1 .star = (P.params.flatMap encodeParamTable)[j.1]'hjlt := by
          rw [hX_param j.1 (by omega)]
          unfold encodeParams; rw [List.getElem_append_left hjlt]
        rw [h1, h2]
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
        have h2' : (P.params.flatMap encodeParamTable)[(j.1 - 1) + 1]'(by omega) = .star := by
          convert hc.2 using 2; omega
        exact hno.1 (j.1 - 1) (by unfold paramBodyLen at hjlt; omega) ⟨hc.1, h2'⟩
    · simp [hj0]
  have h25_at : (regs25 ⟨paramBodyLen P + 1, by omega⟩).tmp1 = true := by
    rw [h25_tmp1]
    have hlen_p : (encodeParams P.params).length = paramBodyLen P + 2 := by
      unfold encodeParams paramBodyLen; simp
    have h1 : X.getD (paramBodyLen P) .star = .star := by
      rw [hX_param (paramBodyLen P) (by omega)]
      unfold encodeParams; rw [List.getElem_append_right (by unfold paramBodyLen; omega)]
      simp [paramBodyLen]
    have h2 : X.getD (paramBodyLen P + 1) .star = .star := by
      rw [hX_param (paramBodyLen P + 1) (by omega)]
      unfold encodeParams; rw [List.getElem_append_right (by unfold paramBodyLen; omega)]
      have hsub : paramBodyLen P + 1 - (P.params.flatMap encodeParamTable).length = 1 := by
        unfold paramBodyLen; omega
      simp [hsub]
    simp [h1, h2]
  -- Step 25: `rFirstTmp1ToTmp2` → `tmp2 = decide (i = paramBodyLen P + 1)`
  have hR26 := exec_rStep hW2 X _ _ _ (.boot 25) (.boot 26) (.boot 26) .rFirstTmp1ToTmp2 false (by decide) hR25 rfl
  simp only [ite_self] at hR26
  have h26_eq := (sweepFoldR_firstTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v })
    regs25 (paramBodyLen P + 1) (by omega) h25_before h25_at).1
  rw [funext h26_eq] at hR26
  -- Step 26: `rSetPcAfterTmp2` → `pc = decide (i = paramBodyLen P + 2)`
  have hR27 := exec_rStep hW2 X _ _ _ (.boot 26) (.boot 27) (.boot 27) .rSetPcAfterTmp2 false (by decide) hR26 rfl
  simp only [ite_self] at hR27
  rw [funext (sweepFoldR_shift1_pos (m := paramBodyLen P + 1) (fun r c => { r with pc := c }) (fun r => r.tmp2) _
    (fun _ => rfl))] at hR27
  -- Step 27: `lShiftTmp2L` → `tmp2 = decide (i = paramBodyLen P)`
  have hR28 := exec_lStep hW2 X _ _ _ (.boot 27) (.boot 28) (.boot 28) .lShiftTmp2L hR27 rfl
  simp only [ite_self] at hR28
  rw [funext (sweepFoldL_shift1_pos (m := paramBodyLen P) (by omega) (fun r c => { r with tmp2 := c }) (fun r => r.tmp2) _
    (fun _ => rfl))] at hR28
  -- Step 28: `lMarkParamArea` → `isParamArea = decide (i < paramBodyLen P)` & jump to `.fetchRead 0 0`!
  have hR29 := exec_lStep hW2 X _ _ _ (.boot 28) (.fetchRead 0 0) (.fetchRead 0 0) .lMarkParamArea hR28 rfl
  simp only [ite_self] at hR29
  rw [funext (sweepFoldL_markLt (m := paramBodyLen P) (by omega) (fun r c => { r with isParamArea := c }) (fun r => r.tmp2) _
    (fun _ => rfl))] at hR29
  -- Total time arithmetic: `74 * W + 5`!
  refine ⟨_, ?_, ?_⟩
  · convert hR29 using 2; omega
  · have hzeroRepr : RegRepr N (fun _ : Fin W => false) 0 := ⟨by simp [natVal], fun _ _ => rfl⟩
    refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
             fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
             fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
            fun _ => rfl, hzeroRepr, hzeroRepr, hzeroRepr, hzeroRepr, hzeroRepr,
            fun _ => rfl, fun _ => rfl⟩

/-! ## Section 5: Opcode Fetch & Instruction Execution (`exec_fetch_opcode_correct`, `exec_instr_correct`, `exec_prog_correct`) -/

/-- Exact 5-bit little-endian opcode fetch: in `20 * W` ticks, reads `encodeOpcode op` starting at
`pcPos` (`op < 32`, `pcPos + 5 ≤ (encodeRaw P).length`), advances `pcPos` by `5`, and arrives at
`.dispatchOp ⟨op, hop⟩` with all other registers untouched! -/
theorem exec_fetch_opcode_correct {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (t pcPos op : ℕ) (hop : op < 32)
    (hpc : pcPos + 5 ≤ (encodeProgram P).length)
    (hbits : ∀ k < 5, (encodeProgram P).getD (pcPos + k) .star = boolToSym (Nat.testBit op k))
    (st : VMState Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.fetchRead 0 0))
    (hInv : VMInv P r pcPos st regs) :
    ∃ regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg,
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + 20 * ((encodeProgram P).length + 3 * Cap))
        regs' outs (.dispatchOp ⟨op, hop⟩) ∧
      VMInv P r (pcPos + 5) st regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hW2 : 2 ≤ W := by omega
  -- Helper: single bit fetch+advance step `k < 5`
  have hbit_step : ∀ (k : Fin 5) (acc : Fin 32) (t0 : ℕ) (rg : Fin W → InterprReg),
      MacroCA.ReadyAt ruleInterprSpec X t0 rg outs (.fetchRead k acc) →
      VMInv P r (pcPos + k.1) st rg →
      let nextAcc : Fin 32 :=
        if Nat.testBit op k.1 then ⟨(acc.1 + 2 ^ k.1) % 32, Nat.mod_lt _ (by decide)⟩ else acc
      let nextCtrl : InterprCtrl :=
        if h : k.1 < 4 then .fetchRead ⟨k.1 + 1, by omega⟩ nextAcc else .dispatchOp nextAcc
      MacroCA.ReadyAt ruleInterprSpec X (t0 + 4 * W)
        (fun i => { rg i with pc := decide (i.1 = pcPos + k.1 + 1) }) outs nextCtrl := by
    intro k acc t0 rg hRk hIk
    have h1 := exec_rStep hW2 X t0 rg outs (.fetchRead k acc)
      (.fetchAdv k acc) (.fetchAdv k ⟨(acc.1 + 2 ^ k.1) % 32, Nat.mod_lt _ (by decide)⟩)
      .rReadInpAtPc false (by decide) hRk rfl
    have hrg_eq : (sweepFoldR (interprRStep .rReadInpAtPc) false rg).1 = rg := by
      funext i; rfl
    have hcar : (sweepFoldR (interprRStep .rReadInpAtPc) false rg).2 = Nat.testBit op k.1 := by
      have hch : ∀ m ≤ W, sweepCarryR (interprRStep .rReadInpAtPc) false rg m =
          if pcPos + k.1 < m then Nat.testBit op k.1 else false := by
        intro m hm
        induction m with
        | zero => simp [sweepCarryR]
        | succ m ih =>
          rw [sweepCarryR]
          have hmW : m < W := by omega
          simp only [hmW, dite_true, interprRStep, ih (by omega), hIk.pc_eq ⟨m, hmW⟩]
          by_cases hmeq : m = pcPos + k.1
          · simp only [hmeq, decide_true, ite_true, show pcPos + k.1 < pcPos + k.1 + 1 by omega]
            rw [hIk.geom.inp_eq ⟨pcPos + k.1, by omega⟩, getD_interprInput_prog P r (by dsimp only; omega),
              hbits k.1 k.isLt, symToBool_boolToSym]
          · simp only [hmeq, decide_false, Bool.false_eq_true, ite_false]
            by_cases hlt : pcPos + k.1 < m
            · simp [hlt, show pcPos + k.1 < m + 1 by omega]
            · simp [hlt, show ¬ (pcPos + k.1 < m + 1) by omega]
      change sweepCarryR (interprRStep .rReadInpAtPc) false rg W = _
      rw [hch W (le_refl W)]; simp [show pcPos + k.1 < W by omega]
    rw [hrg_eq, hcar] at h1
    set nextAcc : Fin 32 :=
      if Nat.testBit op k.1 then ⟨(acc.1 + 2 ^ k.1) % 32, Nat.mod_lt _ (by decide)⟩ else acc
    have h1' : MacroCA.ReadyAt ruleInterprSpec X (t0 + 2 * W) rg outs (.fetchAdv k nextAcc) := by
      cases htb : Nat.testBit op k.1 <;> simpa [nextAcc, htb] using h1
    by_cases hk4 : k.1 < 4
    · have hD : interprDispatch (.fetchAdv k nextAcc) =
          .inl (.rShiftPcR, false, .fetchRead ⟨k.1 + 1, by omega⟩ nextAcc, .fetchRead ⟨k.1 + 1, by omega⟩ nextAcc) := by
        simp [interprDispatch, hk4]
      have h2 := exec_rStep hW2 X (t0 + 2 * W) rg outs (.fetchAdv k nextAcc) _ _ .rShiftPcR false (by decide) h1' hD
      simp only [ite_self] at h2
      dsimp only [interprRStep] at h2
      rw [funext (sweepFoldR_shift1_pos (m := pcPos + k.1) (fun r c => { r with pc := c }) (fun r => r.pc) rg hIk.pc_eq)] at h2
      simpa [hk4, show t0 + 2 * W + 2 * W = t0 + 4 * W by omega] using h2
    · have hD : interprDispatch (.fetchAdv k nextAcc) =
          .inl (.rShiftPcR, false, .dispatchOp nextAcc, .dispatchOp nextAcc) := by
        simp [interprDispatch, hk4]
      have h2 := exec_rStep hW2 X (t0 + 2 * W) rg outs (.fetchAdv k nextAcc) _ _ .rShiftPcR false (by decide) h1' hD
      simp only [ite_self] at h2
      dsimp only [interprRStep] at h2
      rw [funext (sweepFoldR_shift1_pos (m := pcPos + k.1) (fun r c => { r with pc := c }) (fun r => r.pc) rg hIk.pc_eq)] at h2
      simpa [hk4, show t0 + 2 * W + 2 * W = t0 + 4 * W by omega] using h2
  -- Helper: updating only `pc` preserves `VMInv`
  have hupd_inv : ∀ (p0 p1 : ℕ) (rg : Fin W → InterprReg), VMInv P r p0 st rg →
      VMInv P r p1 st (fun i => { rg i with pc := decide (i.1 = p1) }) := by
    intro p0 p1 rg hI
    exact ⟨⟨hI.geom.inp_eq, hI.geom.isZero_eq, hI.geom.isLast_eq, hI.geom.inProg_eq,
            hI.geom.isParamArea_eq, hI.geom.isCap_eq, hI.geom.isUnif_eq, hI.geom.isTailN_eq,
            hI.geom.isTail2Np1_eq, hI.geom.rL_eq, hI.geom.rC_eq, hI.geom.rR_eq⟩,
           fun _ => rfl, hI.regA_eq, hI.regB_eq, hI.regC_eq, hI.accP_eq, hI.accN_eq,
           hI.cond_eq, hI.acc_eq⟩
  -- Unroll the 5 bits `0, 1, 2, 3, 4`!
  have hs0 := hbit_step 0 0 t regs hR (by simpa using hInv)
  dsimp only at hs0
  set a1 : Fin 32 := if Nat.testBit op 0 then ⟨(0 + 1) % 32, by decide⟩ else 0
  set rg1 : Fin W → InterprReg := fun i => { regs i with pc := decide (i.1 = pcPos + 1) }
  have hI1 : VMInv P r (pcPos + 1) st rg1 := hupd_inv pcPos (pcPos + 1) regs hInv
  have hs1 := hbit_step 1 a1 (t + 4 * W) rg1 (by simpa [a1, rg1] using hs0) hI1
  dsimp only at hs1
  set a2 : Fin 32 := if Nat.testBit op 1 then ⟨(a1.1 + 2) % 32, Nat.mod_lt _ (by decide)⟩ else a1
  set rg2 : Fin W → InterprReg := fun i => { rg1 i with pc := decide (i.1 = pcPos + 2) }
  have hI2 : VMInv P r (pcPos + 2) st rg2 := hupd_inv (pcPos + 1) (pcPos + 2) rg1 hI1
  have hs2 := hbit_step 2 a2 (t + 4 * W + 4 * W) rg2 (by simpa [a2, rg2] using hs1) hI2
  dsimp only at hs2
  set a3 : Fin 32 := if Nat.testBit op 2 then ⟨(a2.1 + 4) % 32, Nat.mod_lt _ (by decide)⟩ else a2
  set rg3 : Fin W → InterprReg := fun i => { rg2 i with pc := decide (i.1 = pcPos + 3) }
  have hI3 : VMInv P r (pcPos + 3) st rg3 := hupd_inv (pcPos + 2) (pcPos + 3) rg2 hI2
  have hs3 := hbit_step 3 a3 (t + 4 * W + 4 * W + 4 * W) rg3 (by simpa [a3, rg3] using hs2) hI3
  dsimp only at hs3
  set a4 : Fin 32 := if Nat.testBit op 3 then ⟨(a3.1 + 8) % 32, Nat.mod_lt _ (by decide)⟩ else a3
  set rg4 : Fin W → InterprReg := fun i => { rg3 i with pc := decide (i.1 = pcPos + 4) }
  have hI4 : VMInv P r (pcPos + 4) st rg4 := hupd_inv (pcPos + 3) (pcPos + 4) rg3 hI3
  have hs4 := hbit_step 4 a4 (t + 4 * W + 4 * W + 4 * W + 4 * W) rg4 (by simpa [a4, rg4] using hs3) hI4
  dsimp only at hs4
  set a5 : Fin 32 := if Nat.testBit op 4 then ⟨(a4.1 + 16) % 32, Nat.mod_lt _ (by decide)⟩ else a4
  set rg5 : Fin W → InterprReg := fun i => { rg4 i with pc := decide (i.1 = pcPos + 5) }
  have hI5 : VMInv P r (pcPos + 5) st rg5 := hupd_inv (pcPos + 4) (pcPos + 5) rg4 hI4
  have ha5_eq : a5 = ⟨op, hop⟩ := by
    have h5 : ∀ (n : ℕ) (hn : n < 32),
        let b1 : Fin 32 := if Nat.testBit n 0 then ⟨(0 + 1) % 32, by decide⟩ else 0
        let b2 : Fin 32 := if Nat.testBit n 1 then ⟨(b1.1 + 2) % 32, Nat.mod_lt _ (by decide)⟩ else b1
        let b3 : Fin 32 := if Nat.testBit n 2 then ⟨(b2.1 + 4) % 32, Nat.mod_lt _ (by decide)⟩ else b2
        let b4 : Fin 32 := if Nat.testBit n 3 then ⟨(b3.1 + 8) % 32, Nat.mod_lt _ (by decide)⟩ else b3
        let b5 : Fin 32 := if Nat.testBit n 4 then ⟨(b4.1 + 16) % 32, Nat.mod_lt _ (by decide)⟩ else b4
        b5 = ⟨n, hn⟩ := by
      intro n hn; interval_cases n <;> decide
    exact h5 op hop
  refine ⟨rg5, ?_, hI5⟩
  have htime : t + 4 * W + 4 * W + 4 * W + 4 * W + 4 * W = t + 20 * W := by omega
  have hs4' : MacroCA.ReadyAt ruleInterprSpec X (t + 4 * W + 4 * W + 4 * W + 4 * W + 4 * W) rg5 outs (.dispatchOp a5) := hs4
  rw [htime, ha5_eq] at hs4'
  exact hs4'

/-! ### 5.1 Helper Lemmas for Complex Bytecode Instructions -/

/-- Opcode for `loadImm` targeting `dst`. -/
def RegBitSel.immOp : RegBitSel → Fin 32
  | .regA => 3
  | .regB => 4
  | .regC => 5

/-- Execute `loadImmA / loadImmB / loadImmC` from `.dispatchOp` (`12 * W + 1` ticks)! -/
private lemma exec_instr_loadImm {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (dst : RegBitSel) (v : ℕ) (t pcPos : ℕ)
    (hpc : pcPos + (encodeNatLE v).length + 1 ≤ (encodeProgram P).length)
    (hv_len : (encodeNatLE v).length ≤ unifWidth P Cap)
    (hv_lt : v < 2 ^ unifWidth P Cap)
    (hbits : ∀ (k : ℕ) (hk : k < (encodeNatLE v).length),
      (encodeProgram P).getD (pcPos + k) .star = (encodeNatLE v)[k]'hk)
    (hstar : (encodeProgram P).getD (pcPos + (encodeNatLE v).length) .star = .star)
    (st : VMState Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.dispatchOp dst.immOp))
    (hInv : VMInv P r pcPos st regs) :
    let st' : VMState Cap := match dst with
      | .regA => { st with regA := v }
      | .regB => { st with regB := v }
      | .regC => { st with regC := v }
    ∃ regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg,
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r)
        (t + (12 * ((encodeProgram P).length + 3 * Cap) + 1)) regs' outs (.fetchRead 0 0) ∧
      VMInv P r (pcPos + (encodeNatLE v).length + 1) st' regs' := by
  intro st'
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  let len := (encodeNatLE v).length
  have hL := encodeProgram_length P
  have hW2 : 2 ≤ W := by omega
  -- Step 0: `rMarkImmSeg`
  have hD0 : interprDispatch (.dispatchOp dst.immOp) = .inl (.rMarkImmSeg, false, .execImm dst 1, .execImm dst 1) := by
    cases dst <;> rfl
  have hR1 := exec_rStep hW2 X t regs outs _ _ _ .rMarkImmSeg false (by decide) hR hD0
  simp only [ite_self] at hR1
  have hcar0 : ∀ k ≤ W, sweepCarryR (interprRStep .rMarkImmSeg) false regs k =
      decide (pcPos < k ∧ k ≤ pcPos + len) := by
    intro k hk
    induction k with
    | zero => simp [sweepCarryR]
    | succ k ih =>
      rw [sweepCarryR]
      have hkW : k < W := by omega
      simp only [hkW, dite_true, interprRStep, ih (by omega), hInv.pc_eq ⟨k, hkW⟩]
      by_cases h1 : pcPos ≤ k ∧ k < pcPos + len
      · have hact : (decide (pcPos < k ∧ k ≤ pcPos + len) || decide (k = pcPos)) = true := by
          by_cases hke : k = pcPos
          · simp [hke]
          · simp [show pcPos < k ∧ k ≤ pcPos + len by omega]
        have hns : (regs ⟨k, hkW⟩).inp ≠ .star := by
          rw [hInv.geom.inp_eq ⟨k, hkW⟩, getD_interprInput_prog P r (by omega),
            show k = pcPos + (k - pcPos) by omega, hbits (k - pcPos) (by omega)]
          exact encodeNatLE_no_star v _ (List.getElem_mem _)
        simp [hact, hns, show pcPos < k + 1 ∧ k + 1 ≤ pcPos + len by omega]
      · by_cases heq : k = pcPos + len
        · have hst : (regs ⟨k, hkW⟩).inp = .star := by
            rw [hInv.geom.inp_eq ⟨k, hkW⟩, getD_interprInput_prog P r (by omega), heq, hstar]
          simp [hst, show ¬ (pcPos < k + 1 ∧ k + 1 ≤ pcPos + len) by omega]
        · simp [show ¬ (pcPos < k ∧ k ≤ pcPos + len) by omega, show ¬ (k = pcPos) by omega,
                show ¬ (pcPos < k + 1 ∧ k + 1 ≤ pcPos + len) by omega]
  have h1_eq : (sweepFoldR (interprRStep .rMarkImmSeg) false regs).1 =
      fun i : Fin W => { regs i with
        tmp1 := decide (pcPos ≤ i.1 ∧ i.1 < pcPos + len),
        tmp2 := decide (i.1 = pcPos + len) } := by
    funext i; dsimp only [sweepFoldR, interprRStep]
    rw [hcar0 i.1 (le_of_lt i.isLt), hInv.pc_eq i]
    congr 1
    · by_cases h1 : pcPos ≤ i.1 ∧ i.1 < pcPos + len
      · have hact : (decide (pcPos < i.1 ∧ i.1 ≤ pcPos + len) || decide (i.1 = pcPos)) = true := by
          by_cases hie : i.1 = pcPos
          · simp [hie]
          · simp [show pcPos < i.1 ∧ i.1 ≤ pcPos + len by omega]
        have hns : (regs i).inp ≠ .star := by
          rw [hInv.geom.inp_eq i, getD_interprInput_prog P r (by omega),
            show i.1 = pcPos + (i.1 - pcPos) by omega, hbits (i.1 - pcPos) (by omega)]
          exact encodeNatLE_no_star v _ (List.getElem_mem _)
        simp [hact, hns, h1]
      · by_cases heq : i.1 = pcPos + len
        · have hst : (regs i).inp = .star := by
            rw [hInv.geom.inp_eq i, getD_interprInput_prog P r (by omega), heq, hstar]
          simp [hst, h1]
        · simp [h1, show ¬ (pcPos < i.1 ∧ i.1 ≤ pcPos + len) by omega, show ¬ (i.1 = pcPos) by omega]
    · by_cases heq : i.1 = pcPos + len
      · have hact : (decide (pcPos < i.1 ∧ i.1 ≤ pcPos + len) || decide (i.1 = pcPos)) = true := by
          by_cases hl0 : len = 0
          · simp [heq, hl0]
          · simp [heq, show pcPos < pcPos + len by omega]
        have hst : (regs i).inp = .star := by
          rw [hInv.geom.inp_eq i, getD_interprInput_prog P r (by omega), heq, hstar]
        simp [hact, hst, heq]
      · by_cases h1 : pcPos ≤ i.1 ∧ i.1 < pcPos + len
        · have hns : (regs i).inp ≠ .star := by
            rw [hInv.geom.inp_eq i, getD_interprInput_prog P r (by omega),
              show i.1 = pcPos + (i.1 - pcPos) by omega, hbits (i.1 - pcPos) (by omega)]
            exact encodeNatLE_no_star v _ (List.getElem_mem _)
          simp [hns, heq]
        · simp [heq, show ¬ (pcPos < i.1 ∧ i.1 ≤ pcPos + len) by omega, show ¬ (i.1 = pcPos) by omega]
  rw [h1_eq] at hR1
  -- Step 1: `rSetPcAfterTmp2` → `pc = decide (i = pcPos + len + 1)`
  have hR2 := exec_rStep hW2 X _ _ outs (.execImm dst 1) (.execImm dst 2) (.execImm dst 2)
    .rSetPcAfterTmp2 false (by decide) hR1 rfl
  simp only [ite_self] at hR2
  rw [funext (sweepFoldR_shift1_pos (m := pcPos + len) (fun r c => { r with pc := c }) (fun r => r.tmp2) _
    (fun _ => rfl))] at hR2
  -- Step 2: `rFirstTmp1ToTmp2` → `tmp2 = decide (i = pcPos ∧ 0 < len)`
  have hR3 := exec_rStep hW2 X _ _ outs (.execImm dst 2) (.execImm dst 3) (.execImm dst 3)
    .rFirstTmp1ToTmp2 false (by decide) hR2 rfl
  simp only [ite_self] at hR3
  have h3_eq : (sweepFoldR (interprRStep .rFirstTmp1ToTmp2) false _).1 =
      fun i : Fin W => { regs i with
        pc := decide (i.1 = pcPos + len + 1),
        tmp1 := decide (pcPos ≤ i.1 ∧ i.1 < pcPos + len),
        tmp2 := decide (i.1 = pcPos ∧ 0 < len) } := by
    by_cases hl0 : 0 < len
    · have hft := (sweepFoldR_firstTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v })
        (fun i : Fin W => { regs i with
          pc := decide (i.1 = pcPos + len + 1),
          tmp1 := decide (pcPos ≤ i.1 ∧ i.1 < pcPos + len),
          tmp2 := decide (i.1 = pcPos + len) })
        pcPos (by omega)
        (fun j hj => by simp [show ¬ (pcPos ≤ j.1) by omega])
        (by simp [hl0])).1
      funext i; rw [hft i]; simp [hl0]
    · have hfn := (sweepFoldR_firstTrue_none (fun r => r.tmp1) (fun r v => { r with tmp2 := v })
        (fun i : Fin W => { regs i with
          pc := decide (i.1 = pcPos + len + 1),
          tmp1 := decide (pcPos ≤ i.1 ∧ i.1 < pcPos + len),
          tmp2 := decide (i.1 = pcPos + len) })
        (fun j => by simp [show ¬ (pcPos ≤ j.1 ∧ j.1 < pcPos + len) by omega])).1
      funext i; rw [hfn i]; simp [hl0]
  rw [h3_eq] at hR3
  -- Step 3: `wConvL .inpBit .tmp1_tmp2 (immConvDst dst)` → shifts bits to `[0..len)` in `dst`!
  have hR4 := exec_convL hW2 (by omega : pcPos + len ≤ W) .inpBit .tmp1_tmp2 (immConvDst dst)
    X _ _ outs (.execImm dst 3) (.fetchRead 0 0) hR3 rfl
    (fun i => hInv.geom.isZero_eq i) (fun _ => rfl) (fun _ => rfl)
  -- Show the committed register satisfies `RegRepr N _ v`!
  have hbits_val : RegRepr N (fun i : Fin W =>
      if h : i.1 < len then symToBool (regs ⟨pcPos + i.1, by omega⟩).inp else false) v := by
    refine ⟨?_, fun i hi => by simp [show ¬ (i.1 < len) by omega]⟩
    rw [Nat.mod_eq_of_lt hv_lt]
    have heq : natVal N (fun k => if h : k < W then
        (if h2 : k < len then symToBool (regs ⟨pcPos + k, by omega⟩).inp else false) else false) =
        natVal N (fun k => symToBool ((encodeNatLE v).getD k .zero)) := by
      unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hkW : k < W := by have := (unifWidth_geom P Cap).2.1; omega
      by_cases hkl : k < len
      · simp only [hkW, hkl, dite_true]
        rw [hInv.geom.inp_eq ⟨pcPos + k, by omega⟩, getD_interprInput_prog P r (by omega), hbits k hkl]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
      · simp only [hkW, hkl, dite_true, dite_false]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (encodeNatLE v).length ≤ k), symToBool]
    rw [heq, natVal_encodeNatLE v N hv_len]
  refine ⟨_, ?_, ?_⟩
  · convert hR4 using 2; omega
  · cases dst <;>
    · refine ⟨⟨fun i => hInv.geom.inp_eq i, fun i => hInv.geom.isZero_eq i, fun i => hInv.geom.isLast_eq i,
               fun i => hInv.geom.inProg_eq i, fun i => hInv.geom.isParamArea_eq i, fun i => hInv.geom.isCap_eq i,
               fun i => hInv.geom.isUnif_eq i, fun i => hInv.geom.isTailN_eq i, fun i => hInv.geom.isTail2Np1_eq i,
               fun i => hInv.geom.rL_eq i, fun i => hInv.geom.rC_eq i, fun i => hInv.geom.rR_eq i⟩,
              fun _ => rfl, ?_, ?_, ?_, hInv.accP_eq, hInv.accN_eq, hInv.cond_eq, hInv.acc_eq⟩
      all_goals first | exact hInv.regA_eq | exact hInv.regB_eq | exact hInv.regC_eq | exact hbits_val

/-- Opcode for `readSliceA j`. -/
def NbOffset.readOp : NbOffset → Fin 32
  | .left  => 6
  | .self  => 7
  | .right => 8

/-- Execute `readSliceA j` from `.dispatchOp` (`≤ 30 * W + 2` ticks)! -/
private lemma exec_instr_readSliceA {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (j : NbOffset) (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : st.regB < 2 ^ unifWidth P Cap ∧ st.regC < 2 ^ unifWidth P Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.dispatchOp j.readOp))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 30 * ((encodeProgram P).length + 3 * Cap) + 2 ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r pcPos { st with regA := (FieldSlice.mk st.regC st.regB).readNat (j.select r) } regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW : N ≤ W := by omega
  have hCW : Cap ≤ W := by omega
  -- Steps 0-1: `exec_binToBj .regC`
  have hD0 : interprDispatch (.dispatchOp j.readOp) = .inr (.inl (.lHasAbove .regC, false, .execRead j 1, .execRead j 1)) := by
    cases j <;> rfl
  obtain ⟨regs1, stC, hR1, hVC, hb0C, hb1C, hvalC, hbjC, hupd1⟩ :=
    exec_binToBj hW2 .regC X t regs outs _ (.execRead j 1) (.execRead j 2) hR hD0 rfl
  have hvalC' : bjVal W stC = (st.regC : ℤ) := by
    rw [hvalC]; congr 1
    rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
      simp [hk2, selRegBit, hInv.regC_eq.2 ⟨k, hk2⟩ hk1])]
    simpa [selRegBit, Nat.mod_eq_of_lt hsafe.2] using hInv.regC_eq.1
  -- Step 2: `wBoundedBj .shiftLeft .cap (nbTrack j) .const0 .toTmp1`
  have hR2 := exec_boundedBj hW2 hCW .shiftLeft .cap (nbTrack j) .const0 .toTmp1 X (t + 4 * W)
    regs1 outs (.execRead j 2) (.execRead j 3) hR1 rfl
    (fun i => by rw [hupd1 i]; exact hInv.geom.isZero_eq i)
    (fun i => by rw [hupd1 i]; exact hInv.geom.isCap_eq i)
    stC hVC hb0C hb1C hvalC' (fun i => (hbjC i).1) (fun i => (hbjC i).2)
  set MC := min st.regC Cap
  set regs2 := fun i : Fin W => { regs1 i with
    tmp1 := (shiftApply .shiftLeft (fun q => selBitTrack (nbTrack j) (regs1 q)) (fun _ => false) MC i).1 }
  -- Steps 3-4: `exec_binToBj .regB`
  obtain ⟨regs3, stB, hR3, hVB, hb0B, hb1B, hvalB, hbjB, hupd3⟩ :=
    exec_binToBj hW2 .regB X (t + 4 * W + (4 * MC + 6 * W + 1)) regs2 outs
      (.execRead j 3) (.execRead j 4) (.execRead j 5) hR2 rfl rfl
  have hvalB' : bjVal W stB = (st.regB : ℤ) := by
    rw [hvalB]; congr 1
    have hregB_eq : ∀ q : Fin W, (regs2 q).regB = (regs q).regB := by
      intro q; dsimp only [regs2]; rw [hupd1 q]
    rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
      simp [hk2, selRegBit, hregB_eq ⟨k, hk2⟩, hInv.regB_eq.2 ⟨k, hk2⟩ hk1])]
    have hsum : natVal N (fun k => if h : k < W then selRegBit .regB (regs2 ⟨k, h⟩) else false) =
        natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regB else false) := by
      unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
      have hkW : k < W := by have := Finset.mem_range.mp hk; omega
      simp [hkW, selRegBit, hregB_eq ⟨k, hkW⟩]
    rw [hsum, hInv.regB_eq.1, Nat.mod_eq_of_lt hsafe.1]
  -- Step 5: `wBoundedBj .fillMask .cap .const0 .const0 .toTmp2`
  have hR4 := exec_boundedBj hW2 hCW .fillMask .cap .const0 .const0 .toTmp2 X _
    regs3 outs (.execRead j 5) (.execRead j 6) hR3 rfl
    (fun i => by rw [hupd3 i]; dsimp only [regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
    (fun i => by rw [hupd3 i]; dsimp only [regs2]; rw [hupd1 i]; exact hInv.geom.isCap_eq i)
    stB hVB hb0B hb1B hvalB' (fun i => (hbjB i).1) (fun i => (hbjB i).2)
  set MB := min st.regB Cap
  set regs4 := fun i : Fin W => { regs3 i with
    tmp2 := (shiftApply .fillMask (fun _ => false) (fun _ => false) MB i).1 }
  -- Step 6: `rReadSliceMask`
  have hR5 := exec_rStep hW2 X _ regs4 outs (.execRead j 6) (.fetchRead 0 0) (.fetchRead 0 0)
    .rReadSliceMask false (by decide) hR4 rfl
  simp only [ite_self] at hR5
  dsimp only [interprRStep] at hR5
  rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := r.tmp1 && r.tmp2 && r.isCap }) regs4)] at hR5
  set regs5 := fun i : Fin W => { regs4 i with regA := (regs4 i).tmp1 && (regs4 i).tmp2 && (regs4 i).isCap }
  -- Compute exact bit values of `regs5`!
  have hnb_eq : ∀ q : Fin W, selBitTrack (nbTrack j) (regs1 q) =
      if h : q.1 < Cap then (j.select r) ⟨q.1, h⟩ else false := by
    intro q; rw [hupd1 q]
    cases j with
    | left  => simpa [nbTrack, selBitTrack, NbOffset.select] using hInv.geom.rL_eq q
    | self  => simpa [nbTrack, selBitTrack, NbOffset.select] using hInv.geom.rC_eq q
    | right => simpa [nbTrack, selBitTrack, NbOffset.select] using hInv.geom.rR_eq q
  have hregA_bit : ∀ i : Fin W, (regs5 i).regA =
      if h : i.1 < st.regB ∧ st.regC + i.1 < Cap then (j.select r) ⟨st.regC + i.1, h.2⟩ else false := by
    intro i
    have htmp1 : (regs4 i).tmp1 = if h : i.1 + MC < W then selBitTrack (nbTrack j) (regs1 ⟨i.1 + MC, h⟩) else false := by
      dsimp only [regs4]; rw [hupd3 i]; dsimp only [regs2, shiftApply]
    have htmp2 : (regs4 i).tmp2 = decide (i.1 < MB) := by
      dsimp only [regs4, shiftApply]
    have hisC : (regs4 i).isCap = decide (i.1 < Cap) := by
      dsimp only [regs4]; rw [hupd3 i]; dsimp only [regs2]; rw [hupd1 i]; exact hInv.geom.isCap_eq i
    dsimp only [regs5]; rw [htmp1, htmp2, hisC]
    by_cases hcond : i.1 < st.regB ∧ st.regC + i.1 < Cap
    · have hMC : MC = st.regC := Nat.min_eq_left (by omega)
      have h1 : i.1 + MC < W := by omega
      have h2 : i.1 < MB := by dsimp only [MB]; omega
      have h3 : i.1 < Cap := by omega
      simp only [hcond, h1, h2, h3, dite_true, decide_true, Bool.and_true, hnb_eq ⟨i.1 + MC, h1⟩]
      have h4 : i.1 + MC < Cap := by omega
      simp only [h4, dite_true]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · simp only [hcond, dite_false]
      by_cases h1 : i.1 + MC < W
      · simp only [h1, dite_true, hnb_eq ⟨i.1 + MC, h1⟩]
        by_cases h2 : i.1 < MB
        · by_cases h3 : i.1 < Cap
          · have h4 : ¬ (i.1 + MC < Cap) := by dsimp only [MC, MB] at h2 ⊢; omega
            simp [h4]
          · simp [h3]
        · simp [h2]
      · simp [h1]
  have hregA_repr : RegRepr N (fun i => (regs5 i).regA) ((FieldSlice.mk st.regC st.regB).readNat (j.select r)) := by
    have hlt_read : (FieldSlice.mk st.regC st.regB).readNat (j.select r) < 2 ^ N :=
      lt_of_lt_of_le (FieldSlice.readNat_lt_two_pow_cap _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨?_, fun i hi => by rw [hregA_bit i]; simp [show ¬ (i.1 < st.regB ∧ st.regC + i.1 < Cap) by omega]⟩
    rw [Nat.mod_eq_of_lt hlt_read]
    unfold natVal FieldSlice.readNat
    have hsplit : ∑ k ∈ Finset.range N, (if h : k < W then (if (regs5 ⟨k, h⟩).regA = true then 2 ^ k else 0) else 0) =
        ∑ k ∈ Finset.range (min N st.regB),
          (if h : st.regC + k < Cap then (if (j.select r) ⟨st.regC + k, h⟩ = true then 2 ^ k else 0) else 0) := by
      have hsub : Finset.range (min N st.regB) ⊆ Finset.range N :=
        Finset.range_mono (Nat.min_le_left _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < min N st.regB := Finset.mem_range.mp hk
        have hkW : k < W := by omega
        have hkB : k < st.regB := by omega
        simp only [hkW, dite_true, hregA_bit ⟨k, hkW⟩]
        by_cases hC : st.regC + k < Cap
        · simp [hkB, hC]
        · simp [hC]
      · intro k hk hnot
        have hkN : k < N := Finset.mem_range.mp hk
        have hkW : k < W := by omega
        have hgeB : st.regB ≤ k := by simp only [Finset.mem_range] at hnot; omega
        simp [hkW, hregA_bit ⟨k, hkW⟩, show ¬ (k < st.regB ∧ st.regC + k < Cap) by omega]
    rw [hsplit]
    have hsub2 : Finset.range (min N st.regB) ⊆ Finset.range st.regB :=
      Finset.range_mono (Nat.min_le_right _ _)
    rw [Finset.sum_subset hsub2]
    intro k hk hnot
    have hkN : N ≤ k := by simp only [Finset.mem_range] at hk hnot; omega
    simp [show ¬ (st.regC + k < Cap) by omega]
  have hdt : 4 * W + (4 * MC + 6 * W + 1) + 4 * W + (4 * MB + 6 * W + 1) + 2 * W ≤ 30 * W + 2 := by
    have : MC ≤ W := le_trans (Nat.min_le_right _ _) hCW
    have : MB ≤ W := le_trans (Nat.min_le_right _ _) hCW
    omega
  refine ⟨4 * W + (4 * MC + 6 * W + 1) + 4 * W + (4 * MB + 6 * W + 1) + 2 * W, regs5, hdt, ?_, ?_⟩
  · convert hR5 using 2; omega
  · have hpres : ∀ i : Fin W,
        (regs5 i).inp = (regs i).inp ∧ (regs5 i).isZero = (regs i).isZero ∧
        (regs5 i).isLast = (regs i).isLast ∧ (regs5 i).inProg = (regs i).inProg ∧
        (regs5 i).isParamArea = (regs i).isParamArea ∧ (regs5 i).isCap = (regs i).isCap ∧
        (regs5 i).isUnif = (regs i).isUnif ∧ (regs5 i).isTailN = (regs i).isTailN ∧
        (regs5 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs5 i).rL = (regs i).rL ∧
        (regs5 i).rC = (regs i).rC ∧ (regs5 i).rR = (regs i).rR ∧
        (regs5 i).pc = (regs i).pc ∧ (regs5 i).regB = (regs i).regB ∧
        (regs5 i).regC = (regs i).regC ∧ (regs5 i).accPos = (regs i).accPos ∧
        (regs5 i).accNeg = (regs i).accNeg ∧ (regs5 i).condOk = (regs i).condOk ∧
        (regs5 i).acc = (regs i).acc := by
      intro i; dsimp only [regs5, regs4]; rw [hupd3 i]; dsimp only [regs2]; rw [hupd1 i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
             fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
             fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
             fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
             fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
             fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
             fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
            hregA_repr,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩

/-- Execute `mulAB` from `.dispatchOp 12` (`≤ 20 * W + 8` ticks)! -/
private lemma exec_instr_mulAB {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : st.regA < 2 ^ unifWidth P Cap ∧ st.regB < 2 ^ unifWidth P Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.dispatchOp 12))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 20 * ((encodeProgram P).length + 3 * Cap) + 8 ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r pcPos { st with regA := st.regA * st.regB } regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW3 : 3 * N + 2 ≤ W := hgeom.2.1
  -- Step 0: `lLastUnifToTmp2` → `tmp2 = decide (i = N - 1)`
  have hR1 := exec_lStep hW2 X t regs outs (.dispatchOp 12) (.execMul 1) (.execMul 1) .lLastUnifToTmp2 hR rfl
  simp only [ite_self] at hR1
  have h1_eq := (sweepFoldL_lastTrue (fun r => r.isUnif) (fun r v => { r with tmp2 := v })
    regs (N - 1) (by omega)
    (fun j hj => by rw [hInv.geom.isUnif_eq j]; exact decide_eq_false (by dsimp only [N] at hj; omega))
    (by rw [hInv.geom.isUnif_eq ⟨N - 1, by omega⟩]; exact decide_eq_true (by dsimp only [N]; omega))).1
  dsimp only [interprLStep] at hR1
  rw [funext h1_eq] at hR1
  -- Step 1: `wConvR .regB .unif_tmp2 .toTmp1` → right-aligns `regB[0..N)` into `tmp1[W - N..W)`
  have hR2 := exec_convR hW2 (by omega : 0 + N ≤ W) .regB .unif_tmp2 .toTmp1 X _ _ outs
    (.execMul 1) (.execMul 2) hR1 rfl
    (fun i => hInv.geom.isZero_eq i)
    (fun i => by simp [convSegPair, hInv.geom.isUnif_eq i])
    (fun i => by simp only [convSegPair]; exact decide_eq_decide.mpr (by omega))
  set regs2 := fun i : Fin W => { regs i with
    tmp2 := decide (i.1 = N - 1),
    tmp1 := if h : W - N ≤ i.1 then (regs ⟨i.1 - (W - N), by have := i.isLt; omega⟩).regB &&
        (regs ⟨i.1 - (W - N), by have := i.isLt; omega⟩).isUnif else false }
  have hR2' : MacroCA.ReadyAt ruleInterprSpec X (t + 2 * W + (6 * W + 1)) regs2 outs (.execMul 2) := by
    convert hR2 using 2; funext i; simp [regs2, commitConvDst, selConvSrc]
  -- Step 2: `exec_pipe8Mul`
  let xFn : ℕ → Bool := fun k => if h : k < W then (regs ⟨k, h⟩).regA else false
  let yFn : ℕ → Bool := fun k => if h : k < W then (regs ⟨k, h⟩).regB else false
  obtain ⟨regs3, hR3, hsd3, hupd3⟩ := exec_pipe8Mul hW2 hNW3 X _ regs2 outs (.execMul 2) (.execMul 3)
    hR2' rfl xFn yFn
    (fun i => by
      dsimp only [regs2, xFn]
      rw [hInv.geom.isUnif_eq i]
      by_cases hi : i.1 < N <;> simp [hi, i.isLt])
    (fun i => by
      dsimp only [regs2, yFn]
      rw [hInv.geom.isTailN_eq i]
      by_cases hi : W - N ≤ i.1
      · have hltW : i.1 - (W - N) < W := by have := i.isLt; omega
        have hltN : i.1 - (W - N) < N := by have := i.isLt; omega
        simp [hi, hltW, hInv.geom.isUnif_eq ⟨i.1 - (W - N), hltW⟩, hltN]
      · simp [hi])
    (fun i => hInv.geom.isTailN_eq i)
  have hmul_val : natVal N xFn * natVal N yFn = st.regA * st.regB := by
    have hx : natVal N xFn = st.regA := by simpa [xFn, Nat.mod_eq_of_lt hsafe.1] using hInv.regA_eq.1
    have hy : natVal N yFn = st.regB := by simpa [yFn, Nat.mod_eq_of_lt hsafe.2] using hInv.regB_eq.1
    rw [hx, hy]
  rw [hmul_val] at hsd3
  -- Step 3: `rSd1ToRegA`
  have hR4 := exec_rStep hW2 X _ regs3 outs (.execMul 3) (.fetchRead 0 0) (.fetchRead 0 0)
    .rSd1ToRegA false (by decide) hR3 rfl
  simp only [ite_self] at hR4
  set regs4 := (sweepFoldR (interprRStep .rSd1ToRegA) false regs3).1
  have hprod_lt : st.regA * st.regB < 2 ^ W := by
    have h1 : st.regA * st.regB < 2 ^ N * 2 ^ N := Nat.mul_lt_mul'' hsafe.1 hsafe.2
    rw [← Nat.pow_add] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hregA_repr : RegRepr N (fun i => (regs4 i).regA) (st.regA * st.regB) :=
    sweepFoldR_sd1ToRegA_mod (by omega : N ≤ W) regs3
      (fun i => by rw [hupd3 i]; exact hInv.geom.isUnif_eq i)
      (st.regA * st.regB) hprod_lt hsd3
  refine ⟨2 * W + (6 * W + 1) + (16 * N + 4 * W + 7) + 2 * W, regs4, by omega, ?_, ?_⟩
  · convert hR4 using 2; omega
  · have hpres : ∀ i : Fin W,
        (regs4 i).inp = (regs i).inp ∧ (regs4 i).isZero = (regs i).isZero ∧
        (regs4 i).isLast = (regs i).isLast ∧ (regs4 i).inProg = (regs i).inProg ∧
        (regs4 i).isParamArea = (regs i).isParamArea ∧ (regs4 i).isCap = (regs i).isCap ∧
        (regs4 i).isUnif = (regs i).isUnif ∧ (regs4 i).isTailN = (regs i).isTailN ∧
        (regs4 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs4 i).rL = (regs i).rL ∧
        (regs4 i).rC = (regs i).rC ∧ (regs4 i).rR = (regs i).rR ∧
        (regs4 i).pc = (regs i).pc ∧ (regs4 i).regB = (regs i).regB ∧
        (regs4 i).regC = (regs i).regC ∧ (regs4 i).accPos = (regs i).accPos ∧
        (regs4 i).accNeg = (regs i).accNeg ∧ (regs4 i).condOk = (regs i).condOk ∧
        (regs4 i).acc = (regs i).acc := by
      intro i; dsimp only [regs4, sweepFoldR, interprRStep]; rw [hupd3 i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
             fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
             fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
             fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
             fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
             fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
             fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
            hregA_repr,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩

/-- Execute `writeSliceIfCond` from `.dispatchOp 21` (`≤ 34 * W + 2` ticks)! -/
private lemma exec_instr_writeSlice {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : st.regB < 2 ^ unifWidth P Cap ∧ st.regC < 2 ^ unifWidth P Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.dispatchOp 21))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 34 * ((encodeProgram P).length + 3 * Cap) + 2 ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r pcPos (execInstr P.env r st .writeSliceIfCond) regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW : N ≤ W := by omega
  have hCW : Cap ≤ W := by omega
  -- Step 0: `rCheckCond`
  have hR0 := exec_rStep hW2 X t regs outs (.dispatchOp 21) (.fetchRead 0 0) (.execWrite 1)
    .rCheckCond false (by decide) hR rfl
  have hregs0 : (sweepFoldR (interprRStep .rCheckCond) false regs).1 = regs := funext fun _ => rfl
  have hcar0 : (sweepFoldR (interprRStep .rCheckCond) false regs).2 = st.condOk := by
    change sweepCarryR (interprRStep .rCheckCond) false regs W = st.condOk
    have hW1 : W = (W - 1) + 1 := by omega
    rw [show sweepCarryR (interprRStep .rCheckCond) false regs W =
        sweepCarryR (interprRStep .rCheckCond) false regs ((W - 1) + 1) from congrArg _ hW1, sweepCarryR]
    simp [interprRStep, hInv.cond_eq ⟨W - 1, by omega⟩]
  rw [hregs0, hcar0] at hR0
  cases hcond : st.condOk with
  | false =>
    simp only [hcond, Bool.false_eq_true, ite_false] at hR0
    exact ⟨2 * W, regs, by omega, hR0, by simpa [execInstr, hcond] using hInv⟩
  | true =>
    simp only [hcond, ite_true] at hR0
    -- Steps 1-2: `exec_binToBj .regB`
    obtain ⟨regs1, stB, hR1, hVB, hb0B, hb1B, hvalB, hbjB, hupd1⟩ :=
      exec_binToBj hW2 .regB X (t + 2 * W) regs outs (.execWrite 1) (.execWrite 2) (.execWrite 3) hR0 rfl rfl
    have hvalB' : bjVal W stB = (st.regB : ℤ) := by
      rw [hvalB]; congr 1
      rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
        simp [hk2, selRegBit, hInv.regB_eq.2 ⟨k, hk2⟩ hk1])]
      simpa [selRegBit, Nat.mod_eq_of_lt hsafe.1] using hInv.regB_eq.1
    -- Step 3: `wBoundedBj .fillMask .cap .const0 .const0 .toTmp1`
    have hR2 := exec_boundedBj hW2 hCW .fillMask .cap .const0 .const0 .toTmp1 X _ regs1 outs
      (.execWrite 3) (.execWrite 4) hR1 rfl
      (fun i => by rw [hupd1 i]; exact hInv.geom.isZero_eq i)
      (fun i => by rw [hupd1 i]; exact hInv.geom.isCap_eq i)
      stB hVB hb0B hb1B hvalB' (fun i => (hbjB i).1) (fun i => (hbjB i).2)
    set MB := min st.regB Cap
    set regs2 := fun i : Fin W => { regs1 i with tmp1 := decide (i.1 < MB) }
    have hregs2_eq : (fun i : Fin W => { regs1 i with
        tmp1 := (shiftApply .fillMask (fun _ => false) (fun _ => false) MB i).1 }) = regs2 :=
      funext fun i => by simp [regs2, shiftApply]
    rw [hregs2_eq] at hR2
    -- Step 4: `rMaskRegAToTmp2`
    have hR3 := exec_rStep hW2 X _ regs2 outs (.execWrite 4) (.execWrite 5) (.execWrite 5)
      .rMaskRegAToTmp2 false (by decide) hR2 rfl
    simp only [ite_self] at hR3
    dsimp only [interprRStep] at hR3
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with tmp2 := r.regA && r.tmp1 }) regs2)] at hR3
    set regs3 := fun i : Fin W => { regs2 i with tmp2 := (regs2 i).regA && (regs2 i).tmp1 }
    -- Steps 5-6: `exec_binToBj .regC`
    obtain ⟨regs4, stC, hR4, hVC, hb0C, hb1C, hvalC, hbjC, hupd4⟩ :=
      exec_binToBj hW2 .regC X _ regs3 outs (.execWrite 5) (.execWrite 6) (.execWrite 7) hR3 rfl rfl
    have hvalC' : bjVal W stC = (st.regC : ℤ) := by
      rw [hvalC]; congr 1
      have hregC_eq : ∀ q : Fin W, (regs3 q).regC = (regs q).regC := by
        intro q; dsimp only [regs3, regs2]; rw [hupd1 q]
      rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
        simp [hk2, selRegBit, hregC_eq ⟨k, hk2⟩, hInv.regC_eq.2 ⟨k, hk2⟩ hk1])]
      have hsum : natVal N (fun k => if h : k < W then selRegBit .regC (regs3 ⟨k, h⟩) else false) =
          natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regC else false) := by
        unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
        have hkW : k < W := by have := Finset.mem_range.mp hk; omega
        simp [hkW, selRegBit, hregC_eq ⟨k, hkW⟩]
      rw [hsum, hInv.regC_eq.1, Nat.mod_eq_of_lt hsafe.2]
    -- Step 7: `wBoundedBj .shiftRight .cap .tmp1 .tmp2 .toTmp12`
    have hR5 := exec_boundedBj hW2 hCW .shiftRight .cap .tmp1 .tmp2 .toTmp12 X _ regs4 outs
      (.execWrite 7) (.execWrite 8) hR4 rfl
      (fun i => by rw [hupd4 i]; dsimp only [regs3, regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
      (fun i => by rw [hupd4 i]; dsimp only [regs3, regs2]; rw [hupd1 i]; exact hInv.geom.isCap_eq i)
      stC hVC hb0C hb1C hvalC' (fun i => (hbjC i).1) (fun i => (hbjC i).2)
    set MC := min st.regC Cap
    set regs5 := fun i : Fin W => { regs4 i with
      tmp1 := (shiftApply .shiftRight (fun q => (regs4 q).tmp1) (fun q => (regs4 q).tmp2) MC i).1,
      tmp2 := (shiftApply .shiftRight (fun q => (regs4 q).tmp1) (fun q => (regs4 q).tmp2) MC i).2 }
    -- Step 8: `rWriteAccIfTmp1`
    have hR6 := exec_rStep hW2 X _ regs5 outs (.execWrite 8) (.fetchRead 0 0) (.fetchRead 0 0)
      .rWriteAccIfTmp1 false (by decide) hR5 rfl
    simp only [ite_self] at hR6
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with acc := if r.isCap && r.tmp1 then r.tmp2 else r.acc }) regs5)] at hR6
    set regs6 := fun i : Fin W => { regs5 i with
      acc := if (regs5 i).isCap && (regs5 i).tmp1 then (regs5 i).tmp2 else (regs5 i).acc }
    -- Verify exact `acc` bit equation!
    have hacc_eq : ∀ i : Fin W, (regs6 i).acc =
        if h : i.1 < Cap then (FieldSlice.mk st.regC st.regB).writeNat st.regA st.acc ⟨i.1, h⟩ else false := by
      intro i
      have hpres_i : (regs5 i).isCap = decide (i.1 < Cap) ∧ (regs5 i).acc = (regs i).acc := by
        dsimp only [regs5]; rw [hupd4 i]; dsimp only [regs3, regs2]; rw [hupd1 i]
        exact ⟨hInv.geom.isCap_eq i, rfl⟩
      dsimp only [regs6]; rw [hpres_i.1, hpres_i.2, hInv.acc_eq i]
      by_cases hiC : i.1 < Cap
      · simp only [hiC, decide_true, Bool.true_and, dite_true, FieldSlice.writeNat]
        have htmp1_5 : (regs5 i).tmp1 = decide (MC ≤ i.1 ∧ i.1 - MC < MB) := by
          dsimp only [regs5, shiftApply]
          by_cases hle : MC ≤ i.1
          · simp only [hle, dite_true]; rw [hupd4 ⟨i.1 - MC, by omega⟩]; simp [regs3, regs2, hle]
          · simp [hle]
        rw [htmp1_5]
        by_cases hrange : st.regC ≤ i.1 ∧ i.1 < st.regC + st.regB
        · have hMC : MC = st.regC := Nat.min_eq_left (by omega)
          have hcond_t : MC ≤ i.1 ∧ i.1 - MC < MB := by dsimp only [MB]; omega
          simp only [hrange, hcond_t, decide_true, ite_true]
          have htmp2_5 : (regs5 i).tmp2 = (regs ⟨i.1 - st.regC, by omega⟩).regA := by
            dsimp only [regs5, shiftApply]
            have hle : MC ≤ i.1 := by omega
            simp only [hle, dite_true]
            rw [hupd4 ⟨i.1 - MC, by omega⟩]; dsimp only [regs3, regs2]
            rw [hupd1 ⟨i.1 - MC, by omega⟩]
            simp [hMC, show i.1 - st.regC < MB by dsimp only [MB]; omega]
          rw [htmp2_5]
          have htb := testBit_natVal_lt (N := N) (fun k => if h : k < W then (regs ⟨k, h⟩).regA else false)
            (j := i.1 - st.regC) (by omega)
          rw [hInv.regA_eq.1, testBit_mod_two_pow_lt st.regA N (i.1 - st.regC) (by omega)] at htb
          simp only [show i.1 - st.regC < W by omega, dite_true] at htb
          exact htb.symm
        · have hcond_f : ¬ (MC ≤ i.1 ∧ i.1 - MC < MB) := by dsimp only [MC, MB]; omega
          simp [hrange, hcond_f]
      · simp [hiC]
    have hdt : 2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 4 * W + (4 * MC + 6 * W + 1) + 2 * W ≤ 34 * W + 2 := by
      have : MB ≤ W := le_trans (Nat.min_le_right _ _) hCW
      have : MC ≤ W := le_trans (Nat.min_le_right _ _) hCW
      omega
    refine ⟨2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 4 * W + (4 * MC + 6 * W + 1) + 2 * W, regs6, hdt, ?_, ?_⟩
    · convert hR6 using 2; omega
    · have hpres : ∀ i : Fin W,
          (regs6 i).inp = (regs i).inp ∧ (regs6 i).isZero = (regs i).isZero ∧
          (regs6 i).isLast = (regs i).isLast ∧ (regs6 i).inProg = (regs i).inProg ∧
          (regs6 i).isParamArea = (regs i).isParamArea ∧ (regs6 i).isCap = (regs i).isCap ∧
          (regs6 i).isUnif = (regs i).isUnif ∧ (regs6 i).isTailN = (regs i).isTailN ∧
          (regs6 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs6 i).rL = (regs i).rL ∧
          (regs6 i).rC = (regs i).rC ∧ (regs6 i).rR = (regs i).rR ∧
          (regs6 i).pc = (regs i).pc ∧ (regs6 i).regA = (regs i).regA ∧
          (regs6 i).regB = (regs i).regB ∧ (regs6 i).regC = (regs i).regC ∧
          (regs6 i).accPos = (regs i).accPos ∧ (regs6 i).accNeg = (regs i).accNeg ∧
          (regs6 i).condOk = (regs i).condOk := by
        intro i; dsimp only [regs6, regs5]; rw [hupd4 i]; dsimp only [regs3, regs2]; rw [hupd1 i]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [execInstr, hcond, ite_true]
      refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
               fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
               fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
               fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
               fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
               fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
               fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regA_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.cond_eq i),
              hacc_eq⟩

/-- Execute `lookupMyRules` from `.dispatchOp 20` (`≤ 32 * W + 2` ticks)! -/
private lemma exec_instr_lookupMyRules {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : st.regA < 2 ^ unifWidth P Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.dispatchOp 20))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 32 * ((encodeProgram P).length + 3 * Cap) + 2 ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r pcPos { st with regA := P.env.myRules.getD st.regA 0 } regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW : N ≤ W := by omega
  have hLW : L ≤ W := by omega
  -- Step 0: `rPrepMyRules`
  have hR0 := exec_rStep hW2 X t regs outs (.dispatchOp 20) (.execMyRule 1 false) (.execMyRule 1 false)
    .rPrepMyRules false (by decide) hR rfl
  simp only [ite_self] at hR0
  dsimp only [interprRStep] at hR0
  rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r =>
    { r with tmp1 := r.inProg && (r.inp == .one), tmp2 := r.inProg && (r.inp == .star) }) regs)] at hR0
  set regs0 := fun i : Fin W => { regs i with
    tmp1 := (regs i).inProg && ((regs i).inp == .one),
    tmp2 := (regs i).inProg && ((regs i).inp == .star) }
  -- Steps 1-2: `exec_binToBj .regA`
  obtain ⟨regs1, stA, hR1, hVA, hb0A, hb1A, hvalA, hbjA, hupd1⟩ :=
    exec_binToBj hW2 .regA X (t + 2 * W) regs0 outs (.execMyRule 1 false) (.execMyRule 2 false)
      (.execMyRule 3 false) hR0 rfl rfl
  have hvalA' : bjVal W stA = (st.regA : ℤ) := by
    rw [hvalA]; congr 1
    have hregA_eq : ∀ q : Fin W, (regs0 q).regA = (regs q).regA := fun _ => rfl
    rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
      simp [hk2, selRegBit, hregA_eq ⟨k, hk2⟩, hInv.regA_eq.2 ⟨k, hk2⟩ hk1])]
    simpa [selRegBit, Nat.mod_eq_of_lt hsafe] using hInv.regA_eq.1
  -- Step 3: `wBoundedBj .shiftLeft .prog .tmp1 .const0 .toTmp1`
  have hR2 := exec_boundedBj hW2 hLW .shiftLeft .prog .tmp1 .const0 .toTmp1 X _ regs1 outs
    (.execMyRule 3 false) (.execMyRule 4 false) hR1 rfl
    (fun i => by rw [hupd1 i]; exact hInv.geom.isZero_eq i)
    (fun i => by rw [hupd1 i]; exact hInv.geom.inProg_eq i)
    stA hVA hb0A hb1A hvalA' (fun i => (hbjA i).1) (fun i => (hbjA i).2)
  set MA := min st.regA L
  set regs2 := fun i : Fin W => { regs1 i with
    tmp1 := (shiftApply .shiftLeft (fun q => (regs1 q).tmp1) (fun _ => false) MA i).1 }
  -- Step 4: `rReadTmp1At0`
  have hR3 := exec_rStep hW2 X _ regs2 outs (.execMyRule 4 false) (.execMyRule 5 false) (.execMyRule 5 true)
    .rReadTmp1At0 false (by decide) hR2 rfl
  have hregs3 : (sweepFoldR (interprRStep .rReadTmp1At0) false regs2).1 = regs2 := funext fun _ => rfl
  have hread0 : ∀ (rg : Fin W → InterprReg), (∀ i, (rg i).isZero = decide (i.1 = 0)) →
      (sweepFoldR (interprRStep .rReadTmp1At0) false rg).2 = (rg ⟨0, by omega⟩).tmp1 := by
    intro rg hz
    have hch : ∀ m, 1 ≤ m → m ≤ W → sweepCarryR (interprRStep .rReadTmp1At0) false rg m = (rg ⟨0, by omega⟩).tmp1 := by
      intro m hm1 hmW
      induction m with
      | zero => omega
      | succ m ih =>
        rw [sweepCarryR]; have hmLt : m < W := by omega
        simp only [hmLt, dite_true, interprRStep, hz ⟨m, hmLt⟩]
        cases m with
        | zero => simp
        | succ m' => simp [ih (by omega) (by omega)]
    exact hch W (by omega) (le_refl W)
  have hb0_car := hread0 regs2 (fun i => by dsimp only [regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
  rw [hregs3, hb0_car] at hR3
  set b0 := (regs2 ⟨0, by omega⟩).tmp1
  have hR3' : MacroCA.ReadyAt ruleInterprSpec X _ regs2 outs (.execMyRule 5 b0) := by
    cases hb : b0 <;> simpa [hb] using hR3
  -- Step 5: `wBoundedBj .shiftLeft .prog .tmp2 .const0 .toTmp1` (reusing `bjD` = `stA`!)
  have hR4 := exec_boundedBj hW2 hLW .shiftLeft .prog .tmp2 .const0 .toTmp1 X _ regs2 outs
    (.execMyRule 5 b0) (.execMyRule 6 b0) hR3' rfl
    (fun i => by dsimp only [regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
    (fun i => by dsimp only [regs2]; rw [hupd1 i]; exact hInv.geom.inProg_eq i)
    stA hVA hb0A hb1A hvalA' (fun i => (hbjA i).1) (fun i => (hbjA i).2)
  set regs4 := fun i : Fin W => { regs2 i with
    tmp1 := (shiftApply .shiftLeft (fun q => (regs2 q).tmp2) (fun _ => false) MA i).1 }
  -- Step 6: `rReadTmp1At0`
  have hR5 := exec_rStep hW2 X _ regs4 outs (.execMyRule 6 b0) (.execMyRule 7 b0) (.execMyRule 8 b0)
    .rReadTmp1At0 false (by decide) hR4 rfl
  have hregs5 : (sweepFoldR (interprRStep .rReadTmp1At0) false regs4).1 = regs4 := funext fun _ => rfl
  have hb1_car := hread0 regs4 (fun i => by dsimp only [regs4, regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
  rw [hregs5, hb1_car] at hR5
  set b1 := (regs4 ⟨0, by omega⟩).tmp1
  -- Step 7/8: `rSetRegA2Bits b0 b1`
  have hR6 : MacroCA.ReadyAt ruleInterprSpec X _
      (sweepFoldR (interprRStep (.rSetRegA2Bits b0 b1)) false regs4).1 outs (.fetchRead 0 0) := by
    cases hb : b1 with
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at hR5
      have h := exec_rStep hW2 X _ regs4 outs (.execMyRule 7 b0) (.fetchRead 0 0) (.fetchRead 0 0)
        (.rSetRegA2Bits b0 false) false (by decide) hR5 rfl
      simpa using h
    | true =>
      simp only [hb, ite_true] at hR5
      have h := exec_rStep hW2 X _ regs4 outs (.execMyRule 8 b0) (.fetchRead 0 0) (.fetchRead 0 0)
        (.rSetRegA2Bits b0 true) false (by decide) hR5 rfl
      simpa using h
  set regs6 := (sweepFoldR (interprRStep (.rSetRegA2Bits b0 b1)) false regs4).1
  have hreg6_bit : ∀ i : Fin W, (regs6 i).regA =
      if i.1 = 0 then b0 else if i.1 = 1 then b1 else false := by
    intro i; dsimp only [regs6, sweepFoldR, interprRStep]
    rw [sweepCarryR_shift1 (fun r c => { r with regA := if r.isZero then b0 else if c then b1 else false })
      (fun r => r.isZero) false regs4 i.1 (le_of_lt i.isLt)]
    have hz : ∀ j : Fin W, (regs4 j).isZero = decide (j.1 = 0) := by
      intro j; dsimp only [regs4, regs2]; rw [hupd1 j]; exact hInv.geom.isZero_eq j
    rw [hz i]
    cases hi : i.1 with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false, Nat.succ_pos, dite_true,
        hz ⟨m, by omega⟩]
      cases m with
      | zero => simp
      | succ m' => simp
  -- Prove `b0, b1` equal the two low bits of `P.env.myRules.getD st.regA 0`!
  have hb01_eq : (if b0 then 1 else 0) + (if b1 then 2 else 0) = P.env.myRules.getD st.regA 0 := by
    have hb0' : b0 = if h : MA < L then ((encodeProgram P).getD MA .star == .one) else false := by
      dsimp only [b0, regs2, shiftApply]
      simp only [Nat.zero_add, show MA < W by omega, dite_true]
      rw [hupd1 ⟨MA, by omega⟩]; dsimp only [regs0]
      rw [hInv.geom.inProg_eq ⟨MA, by omega⟩, hInv.geom.inp_eq ⟨MA, by omega⟩]
      by_cases hlt : MA < L
      · simp [hlt, getD_interprInput_prog P r hlt]
      · simp [hlt]
    have hb1' : b1 = if h : MA < L then ((encodeProgram P).getD MA .star == .star) else false := by
      dsimp only [b1, regs4, shiftApply]
      simp only [Nat.zero_add, show MA < W by omega, dite_true]
      dsimp only [regs2]; rw [hupd1 ⟨MA, by omega⟩]; dsimp only [regs0]
      rw [hInv.geom.inProg_eq ⟨MA, by omega⟩, hInv.geom.inp_eq ⟨MA, by omega⟩]
      by_cases hlt : MA < L
      · simp [hlt, getD_interprInput_prog P r hlt]
      · simp [hlt]
    rw [hb0', hb1']
    by_cases hlt : st.regA < L
    · have hMA : MA = st.regA := Nat.min_eq_left (le_of_lt hlt)
      simp only [hMA, hlt, dite_true]
      have hsym : (encodeProgram P).getD st.regA .star = (encodeProgram P)[st.regA]'hlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have hmy : P.env.myRules.getD st.regA 0 = symToNat ((encodeProgram P)[st.regA]'hlt) := by
        simp [RuleProgram.env, RuleProgram.myRules, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hlt)]
      have hne_hash := encodeProgram_no_hash P _ (List.getElem_mem hlt)
      rw [hsym, hmy]
      cases hch : (encodeProgram P)[st.regA]'hlt with
      | zero => rfl
      | one  => rfl
      | star => rfl
      | hash => exact absurd hch hne_hash
    · have hMA : MA = L := Nat.min_eq_right (by omega)
      simp only [hMA, lt_irrefl, dite_false]
      have hmy : P.env.myRules.getD st.regA 0 = 0 := by
        simp [RuleProgram.env, RuleProgram.myRules, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]
      simp [hmy]
  have hregA_repr : RegRepr N (fun i => (regs6 i).regA) (P.env.myRules.getD st.regA 0) := by
    have hlt_my : P.env.myRules.getD st.regA 0 < 2 ^ N := by
      rw [← hb01_eq]; have : 4 ≤ 2 ^ N := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
      split_ifs <;> omega
    refine ⟨?_, fun i hi => by rw [hreg6_bit i]; simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]⟩
    rw [Nat.mod_eq_of_lt hlt_my, ← hb01_eq]
    have hsum : natVal N (fun k => if h : k < W then (regs6 ⟨k, h⟩).regA else false) =
        natVal 2 (fun k => if h : k < W then (regs6 ⟨k, h⟩).regA else false) :=
      natVal_eq_of_zero_above (by omega : 2 ≤ N) _ (fun k hk1 hk2 => by
        simp only [show k < W by omega, dite_true, hreg6_bit ⟨k, by omega⟩]
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega])
    rw [hsum]; unfold natVal
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add,
      show 0 < W by omega, show 1 < W by omega, dite_true, hreg6_bit ⟨0, by omega⟩,
      hreg6_bit ⟨1, by omega⟩, pow_zero, pow_one]
    simp
  have hdt : 2 * W + 4 * W + (4 * MA + 6 * W + 1) + 2 * W + (4 * MA + 6 * W + 1) + 2 * W + 2 * W ≤ 32 * W + 2 := by
    have : MA ≤ W := le_trans (Nat.min_le_right _ _) hLW
    omega
  refine ⟨2 * W + 4 * W + (4 * MA + 6 * W + 1) + 2 * W + (4 * MA + 6 * W + 1) + 2 * W + 2 * W, regs6, hdt, ?_, ?_⟩
  · convert hR6 using 2; omega
  · have hpres : ∀ i : Fin W,
        (regs6 i).inp = (regs i).inp ∧ (regs6 i).isZero = (regs i).isZero ∧
        (regs6 i).isLast = (regs i).isLast ∧ (regs6 i).inProg = (regs i).inProg ∧
        (regs6 i).isParamArea = (regs i).isParamArea ∧ (regs6 i).isCap = (regs i).isCap ∧
        (regs6 i).isUnif = (regs i).isUnif ∧ (regs6 i).isTailN = (regs i).isTailN ∧
        (regs6 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs6 i).rL = (regs i).rL ∧
        (regs6 i).rC = (regs i).rC ∧ (regs6 i).rR = (regs i).rR ∧
        (regs6 i).pc = (regs i).pc ∧ (regs6 i).regB = (regs i).regB ∧
        (regs6 i).regC = (regs i).regC ∧ (regs6 i).accPos = (regs i).accPos ∧
        (regs6 i).accNeg = (regs i).accNeg ∧ (regs6 i).condOk = (regs i).condOk ∧
        (regs6 i).acc = (regs i).acc := by
      intro i; dsimp only [regs6, sweepFoldR, interprRStep, regs4, regs2]; rw [hupd1 i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
             fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
             fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
             fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
             fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
             fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
             fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
            hregA_repr,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
            by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩

/-- Helper: `paramTableOff` is strictly monotone on `0..ps.length` and `≤ paramBodyLen`. -/
private lemma paramTableOff_mono (ps : List (List ℕ)) :
    (∀ a b, a < b → b < ps.length → paramTableOff ps a + 1 < paramTableOff ps b + 1) ∧
    (∀ idx (h : idx < ps.length),
      paramTableOff ps idx + (encodeParamTable (ps[idx]'h)).length ≤ (ps.flatMap encodeParamTable).length) := by
  have hsplit : ∀ (idx : ℕ) (h : idx < ps.length),
      ps.flatMap encodeParamTable =
        (ps.take idx).flatMap encodeParamTable ++ encodeParamTable (ps[idx]'h) ++
        (ps.drop (idx + 1)).flatMap encodeParamTable := by
    intro idx h
    have hps : ps = ps.take idx ++ [ps[idx]'h] ++ ps.drop (idx + 1) := by
      rw [List.append_assoc, ← List.cons_eq_singleton_append]
      have hd : ps.drop idx = (ps[idx]'h) :: ps.drop (idx + 1) := List.drop_eq_getElem_cons h
      rw [← hd, List.take_append_drop]
    conv_lhs => rw [hps]
    simp [List.flatMap_append, List.append_assoc]
  constructor
  · intro a b hab hb
    unfold paramTableOff
    have htake : ps.take b = ps.take a ++ (ps.drop a).take (b - a) := by
      have h1 : ps.take b = (ps.take b).take a ++ (ps.take b).drop a := (List.take_append_drop a _).symm
      rw [h1, List.take_take, Nat.min_eq_left (le_of_lt hab), List.drop_take]
    have hne : 0 < ((ps.drop a).take (b - a)).length := by simp; omega
    have hge2 : 2 ≤ (((ps.drop a).take (b - a)).flatMap encodeParamTable).length := by
      cases hdt : (ps.drop a).take (b - a) with
      | nil => simp [hdt] at hne
      | cons tbl rest => simp [List.flatMap_cons, encodeParamTable]
    rw [htake, List.flatMap_append, List.length_append]; omega
  · intro idx h
    unfold paramTableOff
    have := congrArg List.length (hsplit idx h)
    simp only [List.length_append] at this; omega

/-- Helper: `paramEntryOff` is strictly monotone on `0..tbl.length` and `≤ (tbl.flatMap encodeParamEntry).length`. -/
private lemma paramEntryOff_mono (tbl : List ℕ) :
    (∀ a b, a < b → b < tbl.length → paramEntryOff tbl a + 1 < paramEntryOff tbl b + 1) ∧
    (∀ k (h : k < tbl.length),
      paramEntryOff tbl k + (encodeParamEntry (tbl[k]'h)).length ≤ (tbl.flatMap encodeParamEntry).length) := by
  have hsplit : ∀ (k : ℕ) (h : k < tbl.length),
      tbl.flatMap encodeParamEntry =
        (tbl.take k).flatMap encodeParamEntry ++ encodeParamEntry (tbl[k]'h) ++
        (tbl.drop (k + 1)).flatMap encodeParamEntry := by
    intro k h
    have htb : tbl = tbl.take k ++ [tbl[k]'h] ++ tbl.drop (k + 1) := by
      rw [List.append_assoc, ← List.cons_eq_singleton_append]
      have hd : tbl.drop k = (tbl[k]'h) :: tbl.drop (k + 1) := List.drop_eq_getElem_cons h
      rw [← hd, List.take_append_drop]
    conv_lhs => rw [htb]
    simp [List.flatMap_append, List.append_assoc]
  constructor
  · intro a b hab hb
    unfold paramEntryOff
    have htake : tbl.take b = tbl.take a ++ (tbl.drop a).take (b - a) := by
      have h1 : tbl.take b = (tbl.take b).take a ++ (tbl.take b).drop a := (List.take_append_drop a _).symm
      rw [h1, List.take_take, Nat.min_eq_left (le_of_lt hab), List.drop_take]
    have hne : 0 < ((tbl.drop a).take (b - a)).length := by simp; omega
    have hge2 : 2 ≤ (((tbl.drop a).take (b - a)).flatMap encodeParamEntry).length := by
      cases hdt : (tbl.drop a).take (b - a) with
      | nil => simp [hdt] at hne
      | cons v rest => simp [List.flatMap_cons, encodeParamEntry]
    rw [htake, List.flatMap_append, List.length_append]; omega
  · intro k h
    unfold paramEntryOff
    have := congrArg List.length (hsplit k h)
    simp only [List.length_append] at this; omega

/-- Execute `lookupParam` from `.dispatchOp 19` (`≤ 54 * W + 3` ticks)! -/
private lemma exec_instr_lookupParam {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : st.regA < 2 ^ unifWidth P Cap ∧ st.regB < 2 ^ unifWidth P Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.dispatchOp 19))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 54 * ((encodeProgram P).length + 3 * Cap) + 3 ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r pcPos { st with regA := (P.params.getD st.regB []).getD st.regA 0 } regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  let body := P.params.flatMap encodeParamTable
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW : N ≤ W := by omega
  have hLW : L ≤ W := by omega
  have hPB : paramBodyLen P + 2 ≤ (encodeRaw P).length := paramBodyLen_add_two_le_raw P
  have hPB_def : paramBodyLen P = body.length := rfl
  -- Helper: `X.getD k .star` for `k < paramBodyLen P + 2`
  have hlen_ep : (encodeParams P.params).length = body.length + 2 := by
    unfold encodeParams; rw [List.length_append]; rfl
  have hX_param : ∀ k (hk : k < paramBodyLen P + 2),
      X.getD k .star = (encodeParams P.params)[k]'(by omega) := by
    intro k hk
    have hk_raw : k < (encodeRaw P).length := by omega
    rw [getD_interprInput_prog P r (by omega), encodeProgram_getElem_of_lt_raw P hk_raw]
    unfold encodeRaw
    have hk_p : k < (encodeParams P.params).length := by omega
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hk_p,
      List.getElem?_eq_getElem hk_p]; rfl
  have hX_body : ∀ k (hk : k < body.length), X.getD k .star = body[k]'hk := by
    intro k hk
    rw [hX_param k (by omega)]
    unfold encodeParams; rw [List.getElem_append_left hk]
  -- Step 0: `rMarkTblHdrs` → `tmp1 i = true ↔ ∃ idx < P.params.length, i.1 = paramTableOff P.params idx + 1`
  have hR0 := exec_rStep hW2 X t regs outs (.dispatchOp 19) (.execParam 1) (.execParam 1)
    .rMarkTblHdrs false (by decide) hR rfl
  simp only [ite_self] at hR0
  set regs0 := (sweepFoldR (interprRStep .rMarkTblHdrs) false regs).1
  have h0_tmp1 : ∀ i : Fin W, (regs0 i).tmp1 = true ↔ ∃ idx < P.params.length, i.1 = paramTableOff P.params idx + 1 := by
    intro i
    have ht1 : (regs0 i).tmp1 = ((regs i).isParamArea &&
        (if h : 0 < i.1 then ((regs ⟨i.1 - 1, by omega⟩).inp == .star) else false) &&
        ((regs i).inp == .one)) := by
      dsimp only [regs0, sweepFoldR, interprRStep]
      rw [sweepCarryR_shift1 (fun r c => { r with tmp1 := r.isParamArea && c && (r.inp == .one) })
        (fun r => r.inp == .star) false regs i.1 (le_of_lt i.isLt)]
    rw [ht1, hInv.geom.isParamArea_eq i]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hiB, hprev⟩, hcur⟩ := h
      have hi0 : 0 < i.1 := by by_contra h0; simp [h0] at hprev
      simp only [hi0, dite_true, beq_iff_eq] at hprev
      rw [hInv.geom.inp_eq ⟨i.1 - 1, by omega⟩, hX_body (i.1 - 1) (by omega)] at hprev
      rw [hInv.geom.inp_eq i, hX_body i.1 (by omega)] at hcur
      exact (paramTableHdr_iff P.params i.1 (by omega)).mp ⟨hi0, hprev, hcur⟩
    · rintro ⟨idx, hidx, hi_eq⟩
      have hhi : i.1 < body.length := by
        have h2 := (paramTableOff_mono P.params).2 idx hidx
        have hlen_t : 2 ≤ (encodeParamTable (P.params[idx]'hidx)).length := by simp [encodeParamTable]
        omega
      obtain ⟨hi0, hprev, hcur⟩ := (paramTableHdr_iff P.params i.1 hhi).mpr ⟨idx, hidx, hi_eq⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hi0, dite_true]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [hInv.geom.inp_eq ⟨i.1 - 1, by omega⟩, hX_body (i.1 - 1) (by omega)]; exact hprev
      · rw [hInv.geom.inp_eq i, hX_body i.1 hhi]; exact hcur
  -- Steps 1-2: `exec_binToBj .regB`
  obtain ⟨regs1, stB, hR1, hVB, hb0B, hb1B, hvalB, hbjB, hupd1⟩ :=
    exec_binToBj hW2 .regB X (t + 2 * W) regs0 outs (.execParam 1) (.execParam 2) (.execParam 3) hR0 rfl rfl
  have hvalB' : bjVal W stB = (st.regB : ℤ) := by
    rw [hvalB]; congr 1
    have hregB_eq : ∀ q : Fin W, (regs0 q).regB = (regs q).regB := fun _ => rfl
    rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
      simp [hk2, selRegBit, hregB_eq ⟨k, hk2⟩, hInv.regB_eq.2 ⟨k, hk2⟩ hk1])]
    simpa [selRegBit, Nat.mod_eq_of_lt hsafe.2] using hInv.regB_eq.1
  -- Step 3: `wBoundedBj .consumeDelim .prog .tmp1 .const0 .toTmp1`
  have hR2 := exec_boundedBj hW2 hLW .consumeDelim .prog .tmp1 .const0 .toTmp1 X _ regs1 outs
    (.execParam 3) (.execParam 4) hR1 rfl
    (fun i => by rw [hupd1 i]; exact hInv.geom.isZero_eq i)
    (fun i => by rw [hupd1 i]; exact hInv.geom.inProg_eq i)
    stB hVB hb0B hb1B hvalB' (fun i => (hbjB i).1) (fun i => (hbjB i).2)
  set MB := min st.regB L
  set regs2 := fun i : Fin W => { regs1 i with
    tmp1 := decide ((regs1 i).tmp1 = true ∧ MB ≤ delimRank (fun q => (regs1 q).tmp1) i.1) }
  have h2_tmp1 : ∀ i : Fin W, (regs2 i).tmp1 = true ↔
      ∃ idx < P.params.length, MB ≤ idx ∧ i.1 = paramTableOff P.params idx + 1 := by
    intro i
    have h1t : ∀ q : Fin W, (regs1 q).tmp1 = (regs0 q).tmp1 := fun q => by rw [hupd1 q]
    have hrank : ∀ idx < P.params.length, ∀ hW' : paramTableOff P.params idx + 1 < W,
        delimRank (fun q => (regs1 q).tmp1) (paramTableOff P.params idx + 1) = idx :=
      delimRank_strictMono (fun idx => paramTableOff P.params idx + 1) (fun q => (regs1 q).tmp1)
        (paramTableOff_mono P.params).1 (fun q => by rw [h1t q]; exact h0_tmp1 q)
    dsimp only [regs2]; simp only [decide_eq_true_eq, h1t i]
    constructor
    · rintro ⟨hmem, hge⟩
      obtain ⟨idx, hidx, hi_eq⟩ := (h0_tmp1 i).mp hmem
      rw [hi_eq, hrank idx hidx (by omega)] at hge
      exact ⟨idx, hidx, hge, hi_eq⟩
    · rintro ⟨idx, hidx, hge, hi_eq⟩
      refine ⟨(h0_tmp1 i).mpr ⟨idx, hidx, hi_eq⟩, ?_⟩
      rw [hi_eq, hrank idx hidx (by omega)]; exact hge
  -- Helper: `P.params.length ≤ body.length < L`
  have hplen_le : P.params.length ≤ body.length := by
    have : ∀ ps : List (List ℕ), ps.length ≤ (ps.flatMap encodeParamTable).length := by
      intro ps; induction ps with
      | nil => simp
      | cons hd tl ih => simp [List.flatMap_cons, encodeParamTable]; omega
    exact this P.params
  -- Step 4: `rFirstTmp1ToTmp2`
  have hR3 := exec_rStep hW2 X _ regs2 outs (.execParam 4) (.execParam 13) (.execParam 5)
    .rFirstTmp1ToTmp2 false (by decide) hR2 rfl
  -- Branch on `st.regB < P.params.length`!
  by_cases hidx_lt : st.regB < P.params.length
  · -- Table `st.regB` EXISTS!
    have hMB : MB = st.regB := Nat.min_eq_left (by omega)
    set tbl := P.params[st.regB]'hidx_lt
    set tStart := paramTableOff P.params st.regB
    have hlen_tbl : 2 ≤ (encodeParamTable tbl).length := by simp [encodeParamTable]
    have htEnd_le : tStart + (encodeParamTable tbl).length ≤ body.length :=
      (paramTableOff_mono P.params).2 st.regB hidx_lt
    have h3_ft := sweepFoldR_firstTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v })
      regs2 (tStart + 1) (by omega)
      (fun j hj => by
        cases hval : (regs2 j).tmp1 with
        | false => rfl
        | true =>
          obtain ⟨idx, hidx, hge, hjeq⟩ := (h2_tmp1 j).mp hval
          rw [hMB] at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := (paramTableOff_mono P.params).1 st.regB idx hlt hidx; omega)
      ((h2_tmp1 ⟨tStart + 1, by omega⟩).mpr ⟨st.regB, hidx_lt, by omega, rfl⟩)
    rw [funext h3_ft.1, h3_ft.2] at hR3
    simp only [ite_true] at hR3
    set regs3 := fun i : Fin W => { regs2 i with tmp2 := decide (i.1 = tStart + 1) }
    -- Helper: slice of `body` at `[tStart, tStart + (encodeParamTable tbl).length)` is `encodeParamTable tbl`!
    have hbody_tbl : ∀ u (hu : u < (encodeParamTable tbl).length),
        body[tStart + u]'(by omega) = (encodeParamTable tbl)[u]'hu := by
      intro u hu
      have hps : P.params = P.params.take st.regB ++ [tbl] ++ P.params.drop (st.regB + 1) := by
        rw [List.append_assoc, ← List.cons_eq_singleton_append]
        have hd : P.params.drop st.regB = tbl :: P.params.drop (st.regB + 1) := List.drop_eq_getElem_cons hidx_lt
        rw [← hd, List.take_append_drop]
      have hbm : body = (P.params.take st.regB).flatMap encodeParamTable ++ encodeParamTable tbl ++
          (P.params.drop (st.regB + 1)).flatMap encodeParamTable := by
        dsimp only [body]; conv_lhs => rw [hps]; simp [List.flatMap_append]
      have hlen_pre : ((P.params.take st.regB).flatMap encodeParamTable).length = tStart := rfl
      have hget : (body)[tStart + u]'(by omega) =
          ((P.params.take st.regB).flatMap encodeParamTable ++ encodeParamTable tbl ++
            (P.params.drop (st.regB + 1)).flatMap encodeParamTable)[tStart + u]'(by rw [← hbm]; omega) := by
        congr 1
      rw [hget, List.getElem_append_left (by simp only [List.length_append, hlen_pre]; omega),
          List.getElem_append_right (by omega)]
      congr 1; omega
    -- Next table boundary: `tEnd := tStart + (encodeParamTable tbl).length`.
    set tEnd := tStart + (encodeParamTable tbl).length
    have hnext_tbl : ∀ i : Fin W, (regs2 i).tmp1 = true → i.1 ≠ tStart + 1 → tEnd + 1 ≤ i.1 := by
      intro i hi hne
      obtain ⟨idx, hidx, hge, hieq⟩ := (h2_tmp1 i).mp hi
      rw [hMB] at hge
      have hgt : st.regB + 1 ≤ idx := by
        by_contra hle; have heq : idx = st.regB := by omega; subst heq; exact hne hieq
      have htake : P.params.take idx = P.params.take (st.regB + 1) ++ (P.params.drop (st.regB + 1)).take (idx - (st.regB + 1)) := by
        have h1 : P.params.take idx = (P.params.take idx).take (st.regB + 1) ++ (P.params.take idx).drop (st.regB + 1) :=
          (List.take_append_drop _ _).symm
        rw [h1, List.take_take, Nat.min_eq_left hgt, List.drop_take]
      have htake1 : P.params.take (st.regB + 1) = P.params.take st.regB ++ [tbl] := by
        simpa [tbl] using List.take_succ_eq_append_getElem hidx_lt
      have hoff_ge : tEnd ≤ paramTableOff P.params idx := by
        unfold paramTableOff; rw [htake, htake1]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
        change tStart + (encodeParamTable tbl).length ≤ tStart + _ + _; omega
      omega
    have hnext_at : tEnd < body.length → (regs2 ⟨tEnd + 1, by omega⟩).tmp1 = true := by
      intro hlt_b
      have hst1 : st.regB + 1 < P.params.length := by
        by_contra hge
        have hdrop : P.params.drop (st.regB + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hps : P.params = P.params.take st.regB ++ [tbl] := by
          have := List.take_append_drop (st.regB + 1) P.params
          rw [hdrop, List.append_nil, List.take_succ_eq_append_getElem hidx_lt] at this
          exact this.symm
        have hblen : body.length = tEnd := by
          dsimp only [body, tEnd, tStart, paramTableOff]
          conv_lhs => rw [hps]; simp [List.flatMap_append, tbl]
        omega
      have hoff1 : paramTableOff P.params (st.regB + 1) = tEnd := by
        unfold paramTableOff; rw [List.take_succ_eq_append_getElem hidx_lt]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
        rfl
      exact (h2_tmp1 ⟨tEnd + 1, by omega⟩).mpr ⟨st.regB + 1, hst1, by omega, by dsimp only; omega⟩
    -- Step 5: `rMarkTblBody` → `tmp3 i = decide (tStart + 1 ≤ i.1 ∧ i.1 < min (tEnd + 1) body.length)`!
    have hR4 := exec_rStep hW2 X _ regs3 outs (.execParam 5) (.execParam 6) (.execParam 6)
      .rMarkTblBody false (by decide) hR3 rfl
    simp only [ite_self] at hR4
    set regs4 := (sweepFoldR (interprRStep .rMarkTblBody) false regs3).1
    set tStop := min (tEnd + 1) body.length
    have hcar4 : ∀ k ≤ W, sweepCarryR (interprRStep .rMarkTblBody) false regs3 k =
        decide (tStart + 1 < k ∧ k ≤ tStop) := by
      intro k hk
      induction k with
      | zero => simp [sweepCarryR]
      | succ k ih =>
        rw [sweepCarryR]; have hkW : k < W := by omega
        simp only [hkW, dite_true, interprRStep, ih (by omega)]
        have hpa : (regs3 ⟨k, hkW⟩).isParamArea = decide (k < body.length) := by
          dsimp only [regs3, regs2]; rw [hupd1 ⟨k, hkW⟩]; exact hInv.geom.isParamArea_eq ⟨k, hkW⟩
        have ht2 : (regs3 ⟨k, hkW⟩).tmp2 = decide (k = tStart + 1) := rfl
        have ht1 : (regs3 ⟨k, hkW⟩).tmp1 = (regs2 ⟨k, hkW⟩).tmp1 := rfl
        rw [hpa, ht2, ht1]
        by_cases h1 : tStart + 1 ≤ k ∧ k < tStop
        · have hor : (decide (tStart + 1 < k ∧ k ≤ tStop) || decide (k = tStart + 1)) = true := by
            by_cases hke : k = tStart + 1 <;> simp [hke, show tStart + 1 < k ∧ k ≤ tStop by omega]
          have hnot : ((regs2 ⟨k, hkW⟩).tmp1 && !decide (k = tStart + 1)) = false := by
            cases hv : (regs2 ⟨k, hkW⟩).tmp1 with
            | false => simp
            | true =>
              by_cases hke : k = tStart + 1
              · simp [hke]
              · have := hnext_tbl ⟨k, hkW⟩ hv hke; omega
          simp [hor, hnot, show k < body.length by omega, show tStart + 1 < k + 1 ∧ k + 1 ≤ tStop by omega]
        · by_cases hkb : k < body.length
          · by_cases hks : k = tStop
            · have hte : tEnd < body.length := by omega
              have hke : k = tEnd + 1 := by omega
              have hne : k ≠ tStart + 1 := by omega
              have ht1t : (regs2 ⟨k, hkW⟩).tmp1 = true := by
                have := hnext_at hte; convert this using 2
              simp [ht1t, hne, show ¬ (tStart + 1 < k + 1 ∧ k + 1 ≤ tStop) by omega]
            · simp [show ¬ (tStart + 1 < k ∧ k ≤ tStop) by omega, show ¬ (k = tStart + 1) by omega,
                    show ¬ (tStart + 1 < k + 1 ∧ k + 1 ≤ tStop) by omega]
          · simp [hkb, show ¬ (tStart + 1 < k + 1 ∧ k + 1 ≤ tStop) by omega]
    have h4_tmp3 : ∀ i : Fin W, (regs4 i).tmp3 = decide (tStart + 1 ≤ i.1 ∧ i.1 < tStop) := by
      intro i; dsimp only [regs4, sweepFoldR, interprRStep]
      rw [hcar4 i.1 (le_of_lt i.isLt)]
      have hpa : (regs3 i).isParamArea = decide (i.1 < body.length) := by
        dsimp only [regs3, regs2]; rw [hupd1 i]; exact hInv.geom.isParamArea_eq i
      rw [hpa]
      change ((decide (tStart + 1 < i.1 ∧ i.1 ≤ tStop) || decide (i.1 = tStart + 1)) &&
        !((regs2 i).tmp1 && !decide (i.1 = tStart + 1)) && decide (i.1 < body.length)) = _
      by_cases h1 : tStart + 1 ≤ i.1 ∧ i.1 < tStop
      · have hor : (decide (tStart + 1 < i.1 ∧ i.1 ≤ tStop) || decide (i.1 = tStart + 1)) = true := by
          by_cases hie : i.1 = tStart + 1 <;> simp [hie, show tStart + 1 < i.1 ∧ i.1 ≤ tStop by omega]
        have hnot : ((regs2 i).tmp1 && !decide (i.1 = tStart + 1)) = false := by
          cases hv : (regs2 i).tmp1 with
          | false => simp
          | true =>
            by_cases hie : i.1 = tStart + 1
            · simp [hie]
            · have := hnext_tbl i hv hie; omega
        simp [hor, hnot, h1, show i.1 < body.length by omega]
      · by_cases hib : i.1 < body.length
        · by_cases his : i.1 = tStop
          · have hte : tEnd < body.length := by omega
            have hie : i.1 = tEnd + 1 := by omega
            have hne : i.1 ≠ tStart + 1 := by omega
            have ht1t : (regs2 i).tmp1 = true := by
              have := hnext_at hte; convert this using 2; exact Fin.ext (by dsimp only; omega)
            simp [ht1t, hne, h1]
          · simp [h1, show ¬ (tStart + 1 < i.1 ∧ i.1 ≤ tStop) by omega, show ¬ (i.1 = tStart + 1) by omega]
        · simp [hib, h1]
    -- Step 6: `rMarkEntHdrs` → `tmp1 i = true ↔ ∃ k < tbl.length, i.1 = tStart + 2 + paramEntryOff tbl k + 1`!
    have hR5 := exec_rStep hW2 X _ regs4 outs (.execParam 6) (.execParam 7) (.execParam 7)
      .rMarkEntHdrs false (by decide) hR4 rfl
    simp only [ite_self] at hR5
    set regs5 := (sweepFoldR (interprRStep .rMarkEntHdrs) false regs4).1
    have h5_tmp1 : ∀ i : Fin W, (regs5 i).tmp1 = true ↔
        ∃ k < tbl.length, i.1 = tStart + 2 + paramEntryOff tbl k + 1 := by
      intro i
      have ht1 : (regs5 i).tmp1 = ((regs4 i).tmp3 &&
          (if h : 0 < i.1 then (regs4 ⟨i.1 - 1, by omega⟩).tmp3 && ((regs4 ⟨i.1 - 1, by omega⟩).inp == .star) else false) &&
          ((regs4 i).inp == .zero)) := by
        dsimp only [regs5, sweepFoldR, interprRStep]
        rw [sweepCarryR_shift1 (fun r c => { r with tmp1 := r.tmp3 && c && (r.inp == .zero) })
          (fun r => r.tmp3 && (r.inp == .star)) false regs4 i.1 (le_of_lt i.isLt)]
      have hinp4 : ∀ q : Fin W, (regs4 q).inp = (regs q).inp := by
        intro q; dsimp only [regs4, sweepFoldR, interprRStep, regs3, regs2]; rw [hupd1 q]
      rw [ht1, h4_tmp3 i, hinp4 i]
      constructor
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨hlo, hhi⟩, hprev⟩, hcur⟩ := h
        have hi0 : 0 < i.1 := by omega
        simp only [hi0, dite_true, Bool.and_eq_true, h4_tmp3 ⟨i.1 - 1, by omega⟩, decide_eq_true_eq,
          beq_iff_eq, hinp4 ⟨i.1 - 1, by omega⟩] at hprev
        have hgt2 : tStart + 2 ≤ i.1 := by omega
        -- Cannot have `i.1 = tEnd` because `X[tEnd] = .star ≠ .zero` (if `tEnd < body.length`, next table starts with `.star`; if `tEnd = body.length`, `i.1 < tStop = body.length` rules it out!).
        have hlt_end : i.1 < tEnd := by
          by_contra hge
          have heq : i.1 = tEnd := by omega
          have hlt_b : tEnd < body.length := by omega
          -- `i.1 = tEnd < body.length` means next table starts at `tEnd`, so `X[tEnd] = .star ≠ .zero`!
          have hst1 : st.regB + 1 < P.params.length := by
            by_contra hno
            have hdrop : P.params.drop (st.regB + 1) = [] := List.drop_eq_nil_of_le (by omega)
            have hps : P.params = P.params.take st.regB ++ [tbl] := by
              have := List.take_append_drop (st.regB + 1) P.params
              rw [hdrop, List.append_nil, List.take_succ_eq_append_getElem hidx_lt] at this
              exact this.symm
            have hblen : body.length = tEnd := by
              dsimp only [body, tEnd, tStart, paramTableOff]
              conv_lhs => rw [hps]; simp [List.flatMap_append, tbl]
            omega
          have hoff1 : paramTableOff P.params (st.regB + 1) = tEnd := by
            unfold paramTableOff; rw [List.take_succ_eq_append_getElem hidx_lt]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]; rfl
          have hhdr := (paramTableHdr_iff P.params (tEnd + 1) (by
            have h2 := (paramTableOff_mono P.params).2 (st.regB + 1) hst1
            have : 2 ≤ (encodeParamTable (P.params[st.regB + 1]'hst1)).length := by simp [encodeParamTable]
            omega)).mpr ⟨st.regB + 1, hst1, by omega⟩
          rw [hInv.geom.inp_eq i, hX_body i.1 (by omega)] at hcur
          have hstar_end : body[tEnd]'(by omega) = .star := by simpa using hhdr.2.1
          have hzero_end : body[tEnd]'(by omega) = .zero := by convert hcur using 2
          rw [hstar_end] at hzero_end; cases hzero_end
        have hnot2 : i.1 ≠ tStart + 2 := by
          intro heq
          have h1 := hprev.2
          rw [hInv.geom.inp_eq ⟨i.1 - 1, by omega⟩, hX_body (i.1 - 1) (by omega)] at h1
          have hb1 : body[tStart + 1]'(by omega) = .one := by
            rw [hbody_tbl 1 (by omega)]; simp [encodeParamTable]
          have hb1' : body[tStart + 1]'(by omega) = .star := by convert h1 using 2; omega
          rw [hb1] at hb1'; cases hb1'
        set u := i.1 - (tStart + 2)
        have hu_pos : 0 < u := by omega
        have hu_lt : u < (tbl.flatMap encodeParamEntry).length := by
          have : (encodeParamTable tbl).length = 2 + (tbl.flatMap encodeParamEntry).length := by simp [encodeParamTable]
          omega
        have hprev_e : (tbl.flatMap encodeParamEntry)[u - 1]'(by omega) = .star := by
          have h1 := hprev.2
          rw [hInv.geom.inp_eq ⟨i.1 - 1, by omega⟩, hX_body (i.1 - 1) (by omega)] at h1
          have hb : body[tStart + (u + 1)]'(by omega) = .star := by convert h1 using 2; omega
          rw [hbody_tbl (u + 1) (by simp [encodeParamTable]; omega)] at hb
          unfold encodeParamTable at hb
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ u + 1 by simp; omega)] at hb
          convert hb using 2; simp; omega
        have hcur_e : (tbl.flatMap encodeParamEntry)[u]'hu_lt = .zero := by
          rw [hInv.geom.inp_eq i, hX_body i.1 (by omega)] at hcur
          have hb : body[tStart + (u + 2)]'(by omega) = .zero := by convert hcur using 2; omega
          rw [hbody_tbl (u + 2) (by simp [encodeParamTable]; omega)] at hb
          unfold encodeParamTable at hb
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ u + 2 by simp; omega)] at hb
          convert hb using 2; simp; omega
        obtain ⟨k, hk, hu_eq⟩ := (paramEntryHdr_iff tbl u hu_lt).mp ⟨hu_pos, hprev_e, hcur_e⟩
        exact ⟨k, hk, by omega⟩
      · rintro ⟨k, hk, hi_eq⟩
        have hke_lt : paramEntryOff tbl k + 1 < (tbl.flatMap encodeParamEntry).length := by
          have h2 := (paramEntryOff_mono tbl).2 k hk
          have : 2 ≤ (encodeParamEntry (tbl[k]'hk)).length := by simp [encodeParamEntry]
          omega
        have htbl_len : (encodeParamTable tbl).length = 2 + (tbl.flatMap encodeParamEntry).length := by
          simp [encodeParamTable]
        obtain ⟨hu_pos, hprev_e, hcur_e⟩ := (paramEntryHdr_iff tbl (paramEntryOff tbl k + 1) hke_lt).mpr ⟨k, hk, rfl⟩
        have hi0 : 0 < i.1 := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hi0, dite_true,
          h4_tmp3 ⟨i.1 - 1, by omega⟩, hinp4 ⟨i.1 - 1, by omega⟩]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ?_⟩⟩, ?_⟩
        · rw [hInv.geom.inp_eq ⟨i.1 - 1, by omega⟩, hX_body (i.1 - 1) (by omega)]
          have : body[i.1 - 1]'(by omega) = body[tStart + (paramEntryOff tbl k + 2)]'(by omega) := by congr 1; omega
          rw [this, hbody_tbl (paramEntryOff tbl k + 2) (by omega)]
          unfold encodeParamTable
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ paramEntryOff tbl k + 2 by simp)]
          convert hprev_e using 2; simp
        · rw [hInv.geom.inp_eq i, hX_body i.1 (by omega)]
          have : body[i.1]'(by omega) = body[tStart + (paramEntryOff tbl k + 3)]'(by omega) := by congr 1; omega
          rw [this, hbody_tbl (paramEntryOff tbl k + 3) (by omega)]
          unfold encodeParamTable
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ paramEntryOff tbl k + 3 by simp)]
          convert hcur_e using 2; simp
    -- Steps 7-8: `exec_binToBj .regA`
    obtain ⟨regs6, stA, hR6, hVA, hb0A, hb1A, hvalA, hbjA, hupd6⟩ :=
      exec_binToBj hW2 .regA X _ regs5 outs (.execParam 7) (.execParam 8) (.execParam 9) hR5 rfl rfl
    have hregA_eq5 : ∀ q : Fin W, (regs5 q).regA = (regs q).regA := by
      intro q; dsimp only [regs5, sweepFoldR, interprRStep, regs4, regs3, regs2]; rw [hupd1 q]
    have hvalA' : bjVal W stA = (st.regA : ℤ) := by
      rw [hvalA]; congr 1
      rw [natVal_eq_of_zero_above hNW _ (fun k hk1 hk2 => by
        simp [hk2, selRegBit, hregA_eq5 ⟨k, hk2⟩, hInv.regA_eq.2 ⟨k, hk2⟩ hk1])]
      have hsum : natVal N (fun k => if h : k < W then selRegBit .regA (regs5 ⟨k, h⟩) else false) =
          natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regA else false) := by
        unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
        have hkW : k < W := by have := Finset.mem_range.mp hk; omega
        simp [hkW, selRegBit, hregA_eq5 ⟨k, hkW⟩]
      rw [hsum, hInv.regA_eq.1, Nat.mod_eq_of_lt hsafe.1]
    -- Step 9: `wBoundedBj .consumeDelim .prog .tmp1 .const0 .toTmp1`
    have hR7 := exec_boundedBj hW2 hLW .consumeDelim .prog .tmp1 .const0 .toTmp1 X _ regs6 outs
      (.execParam 9) (.execParam 10) hR6 rfl
      (fun i => by rw [hupd6 i]; dsimp only [regs5, sweepFoldR, interprRStep, regs4, regs3, regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
      (fun i => by rw [hupd6 i]; dsimp only [regs5, sweepFoldR, interprRStep, regs4, regs3, regs2]; rw [hupd1 i]; exact hInv.geom.inProg_eq i)
      stA hVA hb0A hb1A hvalA' (fun i => (hbjA i).1) (fun i => (hbjA i).2)
    set MA := min st.regA L
    set regs7 := fun i : Fin W => { regs6 i with
      tmp1 := decide ((regs6 i).tmp1 = true ∧ MA ≤ delimRank (fun q => (regs6 q).tmp1) i.1) }
    have h7_tmp1 : ∀ i : Fin W, (regs7 i).tmp1 = true ↔
        ∃ k < tbl.length, MA ≤ k ∧ i.1 = tStart + 2 + paramEntryOff tbl k + 1 := by
      intro i
      have h6t : ∀ q : Fin W, (regs6 q).tmp1 = (regs5 q).tmp1 := fun q => by rw [hupd6 q]
      have hrank : ∀ k < tbl.length, ∀ hW' : tStart + 2 + paramEntryOff tbl k + 1 < W,
          delimRank (fun q => (regs6 q).tmp1) (tStart + 2 + paramEntryOff tbl k + 1) = k :=
        delimRank_strictMono (fun k => tStart + 2 + paramEntryOff tbl k + 1) (fun q => (regs6 q).tmp1)
          (fun a b hab hb => by have := (paramEntryOff_mono tbl).1 a b hab hb; omega)
          (fun q => by rw [h6t q]; exact h5_tmp1 q)
      dsimp only [regs7]; simp only [decide_eq_true_eq, h6t i]
      constructor
      · rintro ⟨hmem, hge⟩
        obtain ⟨k, hk, hi_eq⟩ := (h5_tmp1 i).mp hmem
        rw [hi_eq, hrank k hk (by omega)] at hge
        exact ⟨k, hk, hge, hi_eq⟩
      · rintro ⟨k, hk, hge, hi_eq⟩
        refine ⟨(h5_tmp1 i).mpr ⟨k, hk, hi_eq⟩, ?_⟩
        rw [hi_eq, hrank k hk (by omega)]; exact hge
    have htlen_le : tbl.length ≤ (tbl.flatMap encodeParamEntry).length := by
      have : ∀ xs : List ℕ, xs.length ≤ (xs.flatMap encodeParamEntry).length := by
        intro xs; induction xs with
        | nil => simp
        | cons hd tl ih => simp [List.flatMap_cons, encodeParamEntry]; omega
      exact this tbl
    -- Step 10: `rFirstTmp1ToTmp2`
    have hR8 := exec_rStep hW2 X _ regs7 outs (.execParam 10) (.execParam 13) (.execParam 11)
      .rFirstTmp1ToTmp2 false (by decide) hR7 rfl
    have hget_tbl : P.params.getD st.regB [] = tbl := by
      simp [tbl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
    by_cases hk_lt : st.regA < tbl.length
    · -- Entry `st.regA` EXISTS!
      have hMA : MA = st.regA := Nat.min_eq_left (by have : (encodeParamTable tbl).length = 2 + (tbl.flatMap encodeParamEntry).length := by simp [encodeParamTable]; omega)
      set v := tbl[st.regA]'hk_lt
      set eStart := tStart + 2 + paramEntryOff tbl st.regA
      set vLen := (encodeNatLE v).length
      have htbl_len : (encodeParamTable tbl).length = 2 + (tbl.flatMap encodeParamEntry).length := by
        simp [encodeParamTable]
      have heEnd_le : paramEntryOff tbl st.regA + (encodeParamEntry v).length ≤ (tbl.flatMap encodeParamEntry).length :=
        (paramEntryOff_mono tbl).2 st.regA hk_lt
      have heLen : (encodeParamEntry v).length = 2 + vLen := by simp [encodeParamEntry, vLen]
      have h8_ft := sweepFoldR_firstTrue (fun r => r.tmp1) (fun r u => { r with tmp2 := u })
        regs7 (eStart + 1) (by omega)
        (fun j hj => by
          cases hval : (regs7 j).tmp1 with
          | false => rfl
          | true =>
            obtain ⟨k, hk, hge, hjeq⟩ := (h7_tmp1 j).mp hval
            rw [hMA] at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · omega
            · have := (paramEntryOff_mono tbl).1 st.regA k hlt hk; omega)
        ((h7_tmp1 ⟨eStart + 1, by omega⟩).mpr ⟨st.regA, hk_lt, by omega, rfl⟩)
      rw [funext h8_ft.1, h8_ft.2] at hR8
      simp only [ite_true] at hR8
      set regs8 := fun i : Fin W => { regs7 i with tmp2 := decide (i.1 = eStart + 1) }
      -- Exact symbol values at `[eStart + 2, eStart + 2 + vLen]`!
      have hX_ent_bit : ∀ u (hu : u < vLen),
          X.getD (eStart + 2 + u) .star = (encodeNatLE v)[u]'hu := by
        intro u hu
        rw [hX_body (eStart + 2 + u) (by omega)]
        have : body[eStart + 2 + u]'(by omega) = body[tStart + (2 + (paramEntryOff tbl st.regA + (2 + u)))]'(by omega) := by
          congr 1; omega
        rw [this, hbody_tbl (2 + (paramEntryOff tbl st.regA + (2 + u))) (by omega)]
        unfold encodeParamTable
        rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ 2 + (paramEntryOff tbl st.regA + (2 + u)) by simp)]
        have htb_sp : tbl = tbl.take st.regA ++ [v] ++ tbl.drop (st.regA + 1) := by
          rw [List.append_assoc, ← List.cons_eq_singleton_append]
          have hd : tbl.drop st.regA = v :: tbl.drop (st.regA + 1) := List.drop_eq_getElem_cons hk_lt
          rw [← hd, List.take_append_drop]
        have hfm : tbl.flatMap encodeParamEntry =
            (tbl.take st.regA).flatMap encodeParamEntry ++ encodeParamEntry v ++
            (tbl.drop (st.regA + 1)).flatMap encodeParamEntry := by
          conv_lhs => rw [htb_sp]; simp [List.flatMap_append]
        have hsub : 2 + (paramEntryOff tbl st.regA + (2 + u)) - [StdSym.star, StdSym.one].length =
            paramEntryOff tbl st.regA + (2 + u) := by simp
        have hget : (tbl.flatMap encodeParamEntry)[2 + (paramEntryOff tbl st.regA + (2 + u)) - [StdSym.star, StdSym.one].length]'(by omega) =
            ((tbl.take st.regA).flatMap encodeParamEntry ++ encodeParamEntry v ++
              (tbl.drop (st.regA + 1)).flatMap encodeParamEntry)[paramEntryOff tbl st.regA + (2 + u)]'(by rw [← hfm]; omega) := by
          congr 1
        rw [hget, List.getElem_append_left (by simp only [List.length_append]; change paramEntryOff tbl st.regA + (2 + u) < paramEntryOff tbl st.regA + _; omega),
            List.getElem_append_right (by change paramEntryOff tbl st.regA ≤ _; omega)]
        have hsub2 : paramEntryOff tbl st.regA + (2 + u) - ((tbl.take st.regA).flatMap encodeParamEntry).length = 2 + u := by
          unfold paramEntryOff; omega
        have hget2 : (encodeParamEntry v)[paramEntryOff tbl st.regA + (2 + u) - ((tbl.take st.regA).flatMap encodeParamEntry).length]'(by omega) =
            (encodeParamEntry v)[2 + u]'(by omega) := by congr 1
        rw [hget2]; unfold encodeParamEntry
        rw [List.getElem_append_right (show [StdSym.star, StdSym.zero].length ≤ 2 + u by simp)]
        congr 1; simp
      have hX_ent_star : X.getD (eStart + 2 + vLen) .star = .star := by
        by_cases hmore_e : st.regA + 1 < tbl.length
        · have hoff_e : paramEntryOff tbl (st.regA + 1) = paramEntryOff tbl st.regA + (2 + vLen) := by
            unfold paramEntryOff; rw [List.take_succ_eq_append_getElem hk_lt]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
            change paramEntryOff tbl st.regA + (encodeParamEntry v).length = _; omega
          have h2 := (paramEntryOff_mono tbl).2 (st.regA + 1) hmore_e
          have : 2 ≤ (encodeParamEntry (tbl[st.regA + 1]'hmore_e)).length := by simp [encodeParamEntry]
          have hhdr := (paramEntryHdr_iff tbl (paramEntryOff tbl (st.regA + 1) + 1) (by omega)).mpr ⟨st.regA + 1, hmore_e, rfl⟩
          rw [hX_body (eStart + 2 + vLen) (by omega)]
          have : body[eStart + 2 + vLen]'(by omega) = body[tStart + (2 + paramEntryOff tbl (st.regA + 1))]'(by omega) := by
            congr 1; omega
          rw [this, hbody_tbl (2 + paramEntryOff tbl (st.regA + 1)) (by omega)]
          unfold encodeParamTable
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ 2 + paramEntryOff tbl (st.regA + 1) by simp)]
          convert hhdr.2.1 using 2; simp
        · -- Last entry of table `st.regB`, so `eStart + 2 + vLen = tEnd`!
          have hdrop_e : tbl.drop (st.regA + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have htb_eq : tbl = tbl.take st.regA ++ [v] := by
            have := List.take_append_drop (st.regA + 1) tbl
            rw [hdrop_e, List.append_nil, List.take_succ_eq_append_getElem hk_lt] at this; exact this.symm
          have hend_eq : eStart + 2 + vLen = tEnd := by
            have hfm : (tbl.flatMap encodeParamEntry).length = paramEntryOff tbl st.regA + (2 + vLen) := by
              conv_lhs => rw [htb_eq]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
              change paramEntryOff tbl st.regA + (encodeParamEntry v).length = _; omega
            omega
          rw [hend_eq]
          by_cases hmore_t : st.regB + 1 < P.params.length
          · have hoff_t : paramTableOff P.params (st.regB + 1) = tEnd := by
              unfold paramTableOff; rw [List.take_succ_eq_append_getElem hidx_lt]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]; rfl
            have h2 := (paramTableOff_mono P.params).2 (st.regB + 1) hmore_t
            have : 2 ≤ (encodeParamTable (P.params[st.regB + 1]'hmore_t)).length := by simp [encodeParamTable]
            have hhdr := (paramTableHdr_iff P.params (tEnd + 1) (by omega)).mpr ⟨st.regB + 1, hmore_t, by omega⟩
            rw [hX_body tEnd (by omega)]; simpa using hhdr.2.1
          · have hdrop_t : P.params.drop (st.regB + 1) = [] := List.drop_eq_nil_of_le (by omega)
            have hps_eq : P.params = P.params.take st.regB ++ [tbl] := by
              have := List.take_append_drop (st.regB + 1) P.params
              rw [hdrop_t, List.append_nil, List.take_succ_eq_append_getElem hidx_lt] at this; exact this.symm
            have htEnd_body : tEnd = body.length := by
              dsimp only [body, tEnd, tStart, paramTableOff]
              conv_rhs => rw [hps_eq]; simp [List.flatMap_append, tbl]
            rw [htEnd_body, hX_param body.length (by omega)]
            unfold encodeParams; rw [List.getElem_append_right (le_refl _)]; simp
      -- Step 11: `rMarkEntVal` → `tmp1 i = decide (eStart + 2 ≤ i.1 ∧ i.1 < eStart + 2 + vLen)`!
      have hR9 := exec_rStep hW2 X _ regs8 outs (.execParam 11) (.execParam 12) (.execParam 12)
        .rMarkEntVal false (by decide) hR8 rfl
      simp only [ite_self] at hR9
      set regs9 := (sweepFoldR (interprRStep .rMarkEntVal) false regs8).1
      have hinp8 : ∀ q : Fin W, (regs8 q).inp = (regs q).inp := by
        intro q; dsimp only [regs8, regs7]; rw [hupd6 q]
        dsimp only [regs5, sweepFoldR, interprRStep, regs4, regs3, regs2]; rw [hupd1 q]
      have hcar9 : ∀ k ≤ W, sweepCarryR (interprRStep .rMarkEntVal) false regs8 k =
          decide (eStart + 1 < k ∧ k ≤ eStart + 2 + vLen) := by
        intro k hk
        induction k with
        | zero => simp [sweepCarryR]
        | succ k ih =>
          rw [sweepCarryR]; have hkW : k < W := by omega
          simp only [hkW, dite_true, interprRStep, ih (by omega), hinp8 ⟨k, hkW⟩]
          change (decide (eStart + 1 < k ∧ k ≤ eStart + 2 + vLen) && !((regs ⟨k, hkW⟩).inp == .star) ||
            decide (k = eStart + 1)) = _
          by_cases hke : k = eStart + 1
          · simp [hke]
          · by_cases h1 : eStart + 2 ≤ k ∧ k < eStart + 2 + vLen
            · have hns : (regs ⟨k, hkW⟩).inp ≠ .star := by
                rw [hInv.geom.inp_eq ⟨k, hkW⟩, show k = eStart + 2 + (k - (eStart + 2)) by omega,
                  hX_ent_bit (k - (eStart + 2)) (by omega)]
                exact encodeNatLE_no_star v _ (List.getElem_mem _)
              simp [hns, show eStart + 1 < k ∧ k ≤ eStart + 2 + vLen by omega,
                    show eStart + 1 < k + 1 ∧ k + 1 ≤ eStart + 2 + vLen by omega]
            · by_cases heq : k = eStart + 2 + vLen
              · have hst : (regs ⟨k, hkW⟩).inp = .star := by
                  rw [hInv.geom.inp_eq ⟨k, hkW⟩, heq, hX_ent_star]
                simp [hst, hke, show ¬ (eStart + 1 < k + 1 ∧ k + 1 ≤ eStart + 2 + vLen) by omega]
              · simp [hke, show ¬ (eStart + 1 < k ∧ k ≤ eStart + 2 + vLen) by omega,
                      show ¬ (eStart + 1 < k + 1 ∧ k + 1 ≤ eStart + 2 + vLen) by omega]
      have h9_tmp1 : ∀ i : Fin W, (regs9 i).tmp1 = decide (eStart + 2 ≤ i.1 ∧ i.1 < eStart + 2 + vLen) := by
        intro i; dsimp only [regs9, sweepFoldR, interprRStep]
        rw [hcar9 i.1 (le_of_lt i.isLt), hinp8 i]
        by_cases h1 : eStart + 2 ≤ i.1 ∧ i.1 < eStart + 2 + vLen
        · have hns : (regs i).inp ≠ .star := by
            rw [hInv.geom.inp_eq i, show i.1 = eStart + 2 + (i.1 - (eStart + 2)) by omega,
              hX_ent_bit (i.1 - (eStart + 2)) (by omega)]
            exact encodeNatLE_no_star v _ (List.getElem_mem _)
          simp [hns, h1, show eStart + 1 < i.1 ∧ i.1 ≤ eStart + 2 + vLen by omega]
        · by_cases heq : i.1 = eStart + 2 + vLen
          · have hst : (regs i).inp = .star := by rw [hInv.geom.inp_eq i, heq, hX_ent_star]
            simp [hst, h1]
          · simp [h1, show ¬ (eStart + 1 < i.1 ∧ i.1 ≤ eStart + 2 + vLen) by omega]
      -- Step 12: `rFirstTmp1ToTmp2` → jumps to `.execImm .regA 3` (`wConvL .inpBit .tmp1_tmp2 .toRegA`)!
      have hR10 := exec_rStep hW2 X _ regs9 outs (.execParam 12) (.execImm .regA 3) (.execImm .regA 3)
        .rFirstTmp1ToTmp2 false (by decide) hR9 rfl
      simp only [ite_self] at hR10
      have h10_eq : (sweepFoldR (interprRStep .rFirstTmp1ToTmp2) false regs9).1 =
          fun i : Fin W => { regs9 i with tmp2 := decide (i.1 = eStart + 2 ∧ 0 < vLen) } := by
        by_cases hl0 : 0 < vLen
        · have hft := (sweepFoldR_firstTrue (fun r => r.tmp1) (fun r u => { r with tmp2 := u })
            regs9 (eStart + 2) (by omega)
            (fun j hj => by rw [h9_tmp1 j]; simp [show ¬ (eStart + 2 ≤ j.1) by omega])
            (by rw [h9_tmp1 ⟨eStart + 2, by omega⟩]; simp [hl0])).1
          funext i; rw [hft i]; simp [hl0]
        · have hfn := (sweepFoldR_firstTrue_none (fun r => r.tmp1) (fun r u => { r with tmp2 := u })
            regs9 (fun j => by rw [h9_tmp1 j]; simp [show ¬ (eStart + 2 ≤ j.1 ∧ j.1 < eStart + 2 + vLen) by omega])).1
          funext i; rw [hfn i]; simp [hl0]
      rw [h10_eq] at hR10
      set regs10 := fun i : Fin W => { regs9 i with tmp2 := decide (i.1 = eStart + 2 ∧ 0 < vLen) }
      -- Step 13 (`.execImm .regA 3`): `wConvL .inpBit .tmp1_tmp2 .toRegA`
      have hR11 := exec_convL hW2 (by omega : (eStart + 2) + vLen ≤ W) .inpBit .tmp1_tmp2 .toRegA
        X _ regs10 outs (.execImm .regA 3) (.fetchRead 0 0) hR10 rfl
        (fun i => by dsimp only [regs10, regs9, sweepFoldR, interprRStep, regs8, regs7]; rw [hupd6 i]; dsimp only [regs5, regs4, regs3, regs2]; rw [hupd1 i]; exact hInv.geom.isZero_eq i)
        (fun i => by dsimp only [convSegPair, regs10]; exact h9_tmp1 i)
        (fun _ => rfl)
      set regs11 := fun i : Fin W => commitConvDst .toRegA (regs10 i)
        { src := selConvSrc .inpBit (regs10 i), inSeg := decide (eStart + 2 ≤ i.1 ∧ i.1 < eStart + 2 + vLen),
          trig := false, pkt := none,
          dst := if h : i.1 < vLen then selConvSrc .inpBit (regs10 ⟨eStart + 2 + i.1, by omega⟩) else false,
          filled := decide (i.1 < vLen) }
      have hv_lt : v < 2 ^ N := by
        have h1 := param_entry_lt_two_pow_raw P st.regB st.regA
        rw [hget_tbl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some] at h1
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by dsimp only [N, unifWidth]; omega))
      have hvLen_le_N : vLen ≤ N := by dsimp only [N, unifWidth]; omega
      have hregA_repr : RegRepr N (fun i => (regs11 i).regA) ((P.params.getD st.regB []).getD st.regA 0) := by
        rw [hget_tbl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        refine ⟨?_, fun i hi => by dsimp only [regs11, commitConvDst]; simp [show ¬ (i.1 < vLen) by omega]⟩
        rw [Nat.mod_eq_of_lt hv_lt]
        have heq : natVal N (fun k => if h : k < W then (regs11 ⟨k, h⟩).regA else false) =
            natVal N (fun k => symToBool ((encodeNatLE v).getD k .zero)) := by
          unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          have hkW : k < W := by omega
          by_cases hkl : k < vLen
          · simp only [hkW, dite_true, regs11, commitConvDst, hkl, selConvSrc]
            have hinp10 : (regs10 ⟨eStart + 2 + k, by omega⟩).inp = X.getD (eStart + 2 + k) .star := by
              dsimp only [regs10, regs9, sweepFoldR, interprRStep]
              rw [hinp8 ⟨eStart + 2 + k, by omega⟩]; exact hInv.geom.inp_eq _
            rw [hinp10, hX_ent_bit k hkl]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
          · simp only [hkW, dite_true, regs11, commitConvDst, hkl, dite_false]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (encodeNatLE v).length ≤ k), symToBool]
        rw [heq, natVal_encodeNatLE v N hvLen_le_N]
      have hdt : 2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 2 * W + 2 * W + 4 * W +
          (4 * MA + 6 * W + 1) + 2 * W + 2 * W + 2 * W + (6 * W + 1) ≤ 54 * W + 3 := by
        have : MB ≤ W := le_trans (Nat.min_le_right _ _) hLW
        have : MA ≤ W := le_trans (Nat.min_le_right _ _) hLW
        omega
      refine ⟨2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 2 * W + 2 * W + 4 * W +
          (4 * MA + 6 * W + 1) + 2 * W + 2 * W + 2 * W + (6 * W + 1), regs11, hdt, ?_, ?_⟩
      · convert hR11 using 2; omega
      · have hpres : ∀ i : Fin W,
            (regs11 i).inp = (regs i).inp ∧ (regs11 i).isZero = (regs i).isZero ∧
            (regs11 i).isLast = (regs i).isLast ∧ (regs11 i).inProg = (regs i).inProg ∧
            (regs11 i).isParamArea = (regs i).isParamArea ∧ (regs11 i).isCap = (regs i).isCap ∧
            (regs11 i).isUnif = (regs i).isUnif ∧ (regs11 i).isTailN = (regs i).isTailN ∧
            (regs11 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs11 i).rL = (regs i).rL ∧
            (regs11 i).rC = (regs i).rC ∧ (regs11 i).rR = (regs i).rR ∧
            (regs11 i).pc = (regs i).pc ∧ (regs11 i).regB = (regs i).regB ∧
            (regs11 i).regC = (regs i).regC ∧ (regs11 i).accPos = (regs i).accPos ∧
            (regs11 i).accNeg = (regs i).accNeg ∧ (regs11 i).condOk = (regs i).condOk ∧
            (regs11 i).acc = (regs i).acc := by
          intro i; dsimp only [regs11, commitConvDst, regs10, regs9, sweepFoldR, interprRStep, regs8, regs7]
          rw [hupd6 i]; dsimp only [regs5, sweepFoldR, interprRStep, regs4, regs3, regs2]; rw [hupd1 i]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
                 fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
                 fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
                 fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
                 fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
                 fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
                fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
                hregA_repr,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
                fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
                fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩
    · -- Entry `st.regA` out of bounds → `rFirstTmp1ToTmp2` returns `false` → `.execParam 13` (`rClearRegA`)!
      have hMA_ge : tbl.length ≤ MA := by
        have : (encodeParamTable tbl).length = 2 + (tbl.flatMap encodeParamEntry).length := by simp [encodeParamTable]
        dsimp only [MA]; omega
      have h8_fn := sweepFoldR_firstTrue_none (fun r => r.tmp1) (fun r u => { r with tmp2 := u })
        regs7 (fun j => by
          cases hv : (regs7 j).tmp1 with
          | false => rfl
          | true => obtain ⟨k, hk, hge, _⟩ := (h7_tmp1 j).mp hv; omega)
      rw [funext h8_fn.1, h8_fn.2] at hR8
      simp only [Bool.false_eq_true, ite_false] at hR8
      have hR9 := exec_rStep hW2 X _ _ outs (.execParam 13) (.fetchRead 0 0) (.fetchRead 0 0)
        .rClearRegA false (by decide) hR8 rfl
      simp only [ite_self] at hR9
      rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := false }) _)] at hR9
      set regs9 := fun i : Fin W => { regs7 i with tmp2 := false, regA := false }
      have hget0 : (P.params.getD st.regB []).getD st.regA 0 = 0 := by
        rw [hget_tbl, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      have hdt : 2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 2 * W + 2 * W + 4 * W +
          (4 * MA + 6 * W + 1) + 2 * W + 2 * W ≤ 54 * W + 3 := by
        have : MB ≤ W := le_trans (Nat.min_le_right _ _) hLW
        have : MA ≤ W := le_trans (Nat.min_le_right _ _) hLW
        omega
      refine ⟨2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 2 * W + 2 * W + 4 * W +
          (4 * MA + 6 * W + 1) + 2 * W + 2 * W, regs9, hdt, ?_, ?_⟩
      · convert hR9 using 2; omega
      · have hpres : ∀ i : Fin W,
            (regs9 i).inp = (regs i).inp ∧ (regs9 i).isZero = (regs i).isZero ∧
            (regs9 i).isLast = (regs i).isLast ∧ (regs9 i).inProg = (regs i).inProg ∧
            (regs9 i).isParamArea = (regs i).isParamArea ∧ (regs9 i).isCap = (regs i).isCap ∧
            (regs9 i).isUnif = (regs i).isUnif ∧ (regs9 i).isTailN = (regs i).isTailN ∧
            (regs9 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs9 i).rL = (regs i).rL ∧
            (regs9 i).rC = (regs i).rC ∧ (regs9 i).rR = (regs i).rR ∧
            (regs9 i).pc = (regs i).pc ∧ (regs9 i).regB = (regs i).regB ∧
            (regs9 i).regC = (regs i).regC ∧ (regs9 i).accPos = (regs i).accPos ∧
            (regs9 i).accNeg = (regs i).accNeg ∧ (regs9 i).condOk = (regs i).condOk ∧
            (regs9 i).acc = (regs i).acc := by
          intro i; dsimp only [regs9, regs7]; rw [hupd6 i]
          dsimp only [regs5, sweepFoldR, interprRStep, regs4, regs3, regs2]; rw [hupd1 i]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hget0]
        refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
                 fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
                 fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
                 fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
                 fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
                 fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
                 fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
                fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
                ⟨by simp [regs9, natVal], fun _ _ => rfl⟩,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
                by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
                fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
                fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩
  · -- Table `st.regB` out of bounds → `rFirstTmp1ToTmp2` returns `false` → `.execParam 13` (`rClearRegA`)!
    have hMB_ge : P.params.length ≤ MB := by dsimp only [MB]; omega
    have h3_fn := sweepFoldR_firstTrue_none (fun r => r.tmp1) (fun r u => { r with tmp2 := u })
      regs2 (fun j => by
        cases hv : (regs2 j).tmp1 with
        | false => rfl
        | true => obtain ⟨idx, hidx, hge, _⟩ := (h2_tmp1 j).mp hv; omega)
    rw [funext h3_fn.1, h3_fn.2] at hR3
    simp only [Bool.false_eq_true, ite_false] at hR3
    have hR4 := exec_rStep hW2 X _ _ outs (.execParam 13) (.fetchRead 0 0) (.fetchRead 0 0)
      .rClearRegA false (by decide) hR3 rfl
    simp only [ite_self] at hR4
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := false }) _)] at hR4
    set regs4 := fun i : Fin W => { regs2 i with tmp2 := false, regA := false }
    have hget0 : (P.params.getD st.regB []).getD st.regA 0 = 0 := by
      conv_lhs => arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rfl
    have hdt : 2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 2 * W ≤ 54 * W + 3 := by
      have : MB ≤ W := le_trans (Nat.min_le_right _ _) hLW
      omega
    refine ⟨2 * W + 4 * W + (4 * MB + 6 * W + 1) + 2 * W + 2 * W, regs4, hdt, ?_, ?_⟩
    · convert hR4 using 2; omega
    · have hpres : ∀ i : Fin W,
          (regs4 i).inp = (regs i).inp ∧ (regs4 i).isZero = (regs i).isZero ∧
          (regs4 i).isLast = (regs i).isLast ∧ (regs4 i).inProg = (regs i).inProg ∧
          (regs4 i).isParamArea = (regs i).isParamArea ∧ (regs4 i).isCap = (regs i).isCap ∧
          (regs4 i).isUnif = (regs i).isUnif ∧ (regs4 i).isTailN = (regs i).isTailN ∧
          (regs4 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs4 i).rL = (regs i).rL ∧
          (regs4 i).rC = (regs i).rC ∧ (regs4 i).rR = (regs i).rR ∧
          (regs4 i).pc = (regs i).pc ∧ (regs4 i).regB = (regs i).regB ∧
          (regs4 i).regC = (regs i).regC ∧ (regs4 i).accPos = (regs i).accPos ∧
          (regs4 i).accNeg = (regs i).accNeg ∧ (regs4 i).condOk = (regs i).condOk ∧
          (regs4 i).acc = (regs i).acc := by
        intro i; dsimp only [regs4, regs2]; rw [hupd1 i]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hget0]
      refine ⟨⟨fun i => (hpres i).1.trans (hInv.geom.inp_eq i),
               fun i => (hpres i).2.1.trans (hInv.geom.isZero_eq i),
               fun i => (hpres i).2.2.1.trans (hInv.geom.isLast_eq i),
               fun i => (hpres i).2.2.2.1.trans (hInv.geom.inProg_eq i),
               fun i => (hpres i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
               fun i => (hpres i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
               fun i => (hpres i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
               fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
              ⟨by simp [regs4, natVal], fun _ _ => rfl⟩,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
              by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩

/-- Helper: `srtDivLoop` preserves `∀ i, 2 * n + 1 ≤ i → R i = .zero` and `|sdVal W R| < sdVal W Ysh`. -/
private lemma srtDivLoop_inv {n W : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (Ysh : ℕ → SD) (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh) (hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n)) :
    ∀ (k : ℕ) (Q : ℤ) (R : ℕ → SD),
      (∀ i, 2 * n + 1 ≤ i → R i = .zero) →
      |sdVal W R| < sdVal W Ysh →
      let (Qf, Rf) := srtDivLoop n Ysh k Q R
      (∀ i, 2 * n + 1 ≤ i → Rf i = .zero) ∧ |sdVal W Rf| < sdVal W Ysh ∧
      Qf * sdVal W Ysh + sdVal W Rf = (2 : ℤ) ^ k * (Q * sdVal W Ysh + sdVal W R) := by
  intro k
  induction k with
  | zero => intro Q R hs hb; exact ⟨hs, hb, by simp [srtDivLoop]⟩
  | succ k ih =>
    intro Q R hs hb
    unfold srtDivLoop
    have hst := srtDivStep_spec hn hW Ysh R hY_supp hY_lo hY_hi hs hb
    rcases heq : srtDivStep n Ysh R with ⟨q, R'⟩
    rw [heq] at hst
    obtain ⟨hval', hb', hs'⟩ := hst
    obtain ⟨hsf, hbf, hvf⟩ := ih (2 * Q + q.toInt) R' hs' hb'
    refine ⟨hsf, hbf, ?_⟩
    rw [hvf, hval']
    have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := by ring
    rw [hpow]; ring

/-- Execute `divAB` (`isMod = false`) or `modAB` (`isMod = true`) from `.dispatchOp` (`≤ 80 * W + 12` ticks)! -/
private lemma exec_instr_divmod {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (isMod : Bool) (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : st.regA < 2 ^ unifWidth P Cap ∧ st.regB < 2 ^ unifWidth P Cap)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs
      (.dispatchOp ⟨if isMod then 14 else 13, by cases isMod <;> decide⟩))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 80 * ((encodeProgram P).length + 3 * Cap) + 12 ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r pcPos { st with regA := if isMod then st.regA % st.regB else st.regA / st.regB } regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW : N ≤ W := by omega
  have h2N4 : 2 * N + 4 ≤ W := hgeom.2.2.1
  have h3N2 : 3 * N + 2 ≤ W := hgeom.2.1
  have hN1 : 1 ≤ N := by omega
  -- Step 0: `rCheckRegBNZ` → carry = `decide (0 < st.regB)`
  have hD0 : interprDispatch (.dispatchOp ⟨if isMod then 14 else 13, by cases isMod <;> decide⟩) =
      .inl (.rCheckRegBNZ, false, if isMod then .fetchRead 0 0 else .execDivMod false 0, .execDivMod isMod 1) := by
    cases isMod <;> rfl
  have hR0 := exec_rStep hW2 X t regs outs _ _ _ .rCheckRegBNZ false (by decide) hR hD0
  have hregs0 : (sweepFoldR (interprRStep .rCheckRegBNZ) false regs).1 = regs := funext fun _ => rfl
  have hcar0 : (sweepFoldR (interprRStep .rCheckRegBNZ) false regs).2 = decide (0 < st.regB) := by
    have hor := sweepCarryR_prefixOr (fun r _ => r) (fun r => r.regB && r.isUnif) regs W (le_refl W)
    have hregB_val : natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regB else false) = st.regB := by
      simpa [Nat.mod_eq_of_lt hsafe.2] using hInv.regB_eq.1
    by_cases hpos : 0 < st.regB
    · simp only [hpos, decide_true]
      apply hor.mpr
      by_contra hno
      push Not at hno
      have hz : natVal N (fun k => if h : k < W then (regs ⟨k, h⟩).regB else false) = 0 := by
        unfold natVal; apply Finset.sum_eq_zero; intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hkW : k < W := by omega
        have hf := hno ⟨k, hkW⟩ hkW
        rw [hInv.geom.isUnif_eq ⟨k, hkW⟩] at hf
        simp only [hkN, decide_true, Bool.and_true] at hf
        simp [hkW, hf]
      omega
    · simp only [hpos, decide_false]
      cases hc : sweepCarryR (interprRStep .rCheckRegBNZ) false regs W with
      | false => rfl
      | true =>
        obtain ⟨j, _, hj⟩ := hor.mp hc
        rw [Bool.and_eq_true, hInv.geom.isUnif_eq j, decide_eq_true_eq] at hj
        have hge : 2 ^ j.1 ≤ st.regB := by
          rw [← hregB_val]; unfold natVal
          have hmem : j.1 ∈ Finset.range N := Finset.mem_range.mpr hj.2
          have hle := Finset.single_le_sum (f := fun k => if (if h : k < W then (regs ⟨k, h⟩).regB else false) = true then 2 ^ k else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simpa [j.isLt, hj.1] using hle
        have : 1 ≤ 2 ^ j.1 := Nat.one_le_two_pow
        omega
  rw [hregs0, hcar0] at hR0
  by_cases hB0 : st.regB = 0
  · -- Zero divisor fast path!
    simp only [hB0, lt_irrefl, decide_false, Bool.false_eq_true, ite_false] at hR0
    cases isMod with
    | true =>
      simp only [ite_true] at hR0
      exact ⟨2 * W, regs, by omega, hR0, by simpa [hB0] using hInv⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hR0
      have hR1 := exec_rStep hW2 X (t + 2 * W) regs outs (.execDivMod false 0) (.fetchRead 0 0) (.fetchRead 0 0)
        .rClearRegA false (by decide) hR0 rfl
      simp only [ite_self] at hR1
      rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := false }) regs)] at hR1
      refine ⟨4 * W, fun i => { regs i with regA := false }, by omega, ?_, ?_⟩
      · convert hR1 using 2; omega
      · simp only [hB0, Nat.div_zero]
        exact ⟨⟨hInv.geom.inp_eq, hInv.geom.isZero_eq, hInv.geom.isLast_eq, hInv.geom.inProg_eq,
                hInv.geom.isParamArea_eq, hInv.geom.isCap_eq, hInv.geom.isUnif_eq, hInv.geom.isTailN_eq,
                hInv.geom.isTail2Np1_eq, hInv.geom.rL_eq, hInv.geom.rC_eq, hInv.geom.rR_eq⟩,
               hInv.pc_eq, ⟨by simp [natVal], fun _ _ => rfl⟩,
               hInv.regB_eq, hInv.regC_eq, hInv.accP_eq, hInv.accN_eq, hInv.cond_eq, hInv.acc_eq⟩
  · -- Positive divisor `0 < st.regB < 2 ^ N`!
    have hBpos : 0 < st.regB := by omega
    simp only [hBpos, decide_true, ite_true] at hR0
    set k := Nat.log 2 st.regB
    have h2k_le : 2 ^ k ≤ st.regB := Nat.pow_log_le_self 2 hB0
    have hB_lt2k1 : st.regB < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) st.regB
    have hkN : k < N := by
      by_contra hge
      have : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    set s := N - 1 - k
    set off := W - 1 - 2 * N
    have hks : k + s = N - 1 := by omega
    have hsN : s < N := by omega
    have hY_lo_nat : 2 ^ (N - 1) ≤ st.regB * 2 ^ s := by
      calc 2 ^ (N - 1) = 2 ^ k * 2 ^ s := by rw [← Nat.pow_add, hks]
        _ ≤ st.regB * 2 ^ s := Nat.mul_le_mul_right _ h2k_le
    have hY_hi_nat : st.regB * 2 ^ s < 2 ^ N := by
      calc st.regB * 2 ^ s < 2 ^ (k + 1) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hB_lt2k1 (Nat.two_pow_pos s)
        _ = 2 ^ N := by rw [← Nat.pow_add]; congr 1; omega
    -- Exact bit characterization of `regB` and `regA`!
    have hregB_bit : ∀ i : Fin W, (regs i).regB = Nat.testBit st.regB i.1 := by
      intro i
      by_cases hiN : i.1 < N
      · have htb := testBit_natVal_lt (N := N) (fun q => if h : q < W then (regs ⟨q, h⟩).regB else false) hiN
        rw [hInv.regB_eq.1, Nat.mod_eq_of_lt hsafe.2] at htb
        simpa [i.isLt] using htb.symm
      · rw [hInv.regB_eq.2 i (by omega)]
        symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsafe.2 (Nat.pow_le_pow_right (by decide) (by omega)))
    have hregA_bit : ∀ i : Fin W, (regs i).regA = Nat.testBit st.regA i.1 := by
      intro i
      by_cases hiN : i.1 < N
      · have htb := testBit_natVal_lt (N := N) (fun q => if h : q < W then (regs ⟨q, h⟩).regA else false) hiN
        rw [hInv.regA_eq.1, Nat.mod_eq_of_lt hsafe.1] at htb
        simpa [i.isLt] using htb.symm
      · rw [hInv.regA_eq.2 i (by omega)]
        symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsafe.1 (Nat.pow_le_pow_right (by decide) (by omega)))
    have hBk_true : Nat.testBit st.regB k = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : st.regB / 2 ^ k = 1 := by
        have h1 : 1 ≤ st.regB / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
        have h2 : st.regB / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [pow_succ] at hB_lt2k1; omega)
        omega
      simp [hdiv]
    have hBgt_false : ∀ j, k < j → Nat.testBit st.regB j = false := by
      intro j hj
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hB_lt2k1 (Nat.pow_le_pow_right (by decide) (by omega)))
    -- Step 1: `lMarkRegBMask` → `tmp1 i = decide (i.1 ≤ k)`
    have hR1 := exec_lStep hW2 X (t + 2 * W) regs outs (.execDivMod isMod 1) (.execDivMod isMod 2) (.execDivMod isMod 2)
      .lMarkRegBMask hR0 rfl
    simp only [ite_self] at hR1
    have h1_eq : (sweepFoldL (interprLStep .lMarkRegBMask) false regs).1 =
        fun i : Fin W => { regs i with tmp1 := decide (i.1 ≤ k) } := by
      funext i; dsimp only [sweepFoldL, interprLStep]
      have hor := sweepCarryL_suffixOr (fun r c => { r with tmp1 := c || (r.regB && r.isUnif) })
        (fun r => r.regB && r.isUnif) regs (W - 1 - i.1) (by omega)
      congr 1
      by_cases hik : i.1 ≤ k
      · simp only [hik, decide_true]
        rcases eq_or_lt_of_le hik with rfl | hlt
        · rw [hregB_bit i, hInv.geom.isUnif_eq i]; simp [hBk_true, hkN]
        · have hc : sweepCarryL (interprLStep .lMarkRegBMask) false regs (W - 1 - i.1) = true :=
            hor.mpr ⟨⟨k, by omega⟩, by dsimp only; omega, by
              rw [hregB_bit ⟨k, by omega⟩, hInv.geom.isUnif_eq ⟨k, by omega⟩]; simp [hBk_true, hkN]⟩
          simp [hc]
      · simp only [hik, decide_false]
        have hself : (regs i).regB = false := by rw [hregB_bit i]; exact hBgt_false i.1 (by omega)
        have hc : sweepCarryL (interprLStep .lMarkRegBMask) false regs (W - 1 - i.1) = false := by
          cases hcv : sweepCarryL (interprLStep .lMarkRegBMask) false regs (W - 1 - i.1) with
          | false => rfl
          | true =>
            obtain ⟨j, hji, hj⟩ := hor.mp hcv
            rw [Bool.and_eq_true, hregB_bit j] at hj
            rw [hBgt_false j.1 (by omega)] at hj; cases hj.1
        simp [hself, hc]
    rw [h1_eq] at hR1
    -- Step 2: `lLastTmp1ToTmp2` → `tmp2 = decide (i = k)`
    have hR2 := exec_lStep hW2 X _ _ outs (.execDivMod isMod 2) (.execDivMod isMod 3) (.execDivMod isMod 3)
      .lLastTmp1ToTmp2 hR1 rfl
    simp only [ite_self] at hR2
    have h2_eq := (sweepFoldL_lastTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v })
      (fun i : Fin W => { regs i with tmp1 := decide (i.1 ≤ k) }) k (by omega)
      (fun j hj => by simp [show ¬ (j.1 ≤ k) by omega]) (by simp)).1
    rw [funext h2_eq] at hR2
    -- Step 3: `wConvR .regB .tmp1_tmp2 .toTmp34` → `tmp3[W-(k+1)..W) = regB[0..k+1)`, `tmp4 = [W-(k+1)..W)`
    have hR3 := exec_convR hW2 (by omega : 0 + (k + 1) ≤ W) .regB .tmp1_tmp2 .toTmp34 X _ _ outs
      (.execDivMod isMod 3) (.execDivMod isMod 4) hR2 rfl
      (fun i => hInv.geom.isZero_eq i)
      (fun i => by simp only [convSegPair]; exact decide_eq_decide.mpr (by omega))
      (fun i => by simp only [convSegPair]; exact decide_eq_decide.mpr (by omega))
    -- Steps 4-5: `lShiftTmp3L`, `lShiftTmp4L` → shift both left by 1!
    have hR4 := exec_lStep hW2 X _ _ outs (.execDivMod isMod 4) (.execDivMod isMod 5) (.execDivMod isMod 5)
      .lShiftTmp3L hR3 rfl
    simp only [ite_self] at hR4
    have h4_eq : (sweepFoldL (interprLStep .lShiftTmp3L) false _).1 =
        fun i : Fin W => { regs i with
          tmp1 := decide (i.1 ≤ k), tmp2 := decide (i.1 = k),
          tmp3 := if W - 2 - k ≤ i.1 ∧ i.1 < W - 1 then Nat.testBit st.regB (i.1 - (W - 2 - k)) else false,
          tmp4 := decide (W - (k + 1) ≤ i.1) } := by
      funext i; dsimp only [sweepFoldL, interprLStep]
      rw [sweepCarryL_shift1 (fun r c => { r with tmp3 := c }) (fun r => r.tmp3) false _ (W - 1 - i.1) (by omega)]
      simp only [commitConvDst, selConvSrc]
      congr 1
      by_cases hiR : i.1 + 1 < W
      · have hpos : 0 < W - 1 - i.1 := by omega
        simp only [hpos, dite_true]
        have hsub : W - (W - 1 - i.1) = i.1 + 1 := by omega
        by_cases hcond : W - 2 - k ≤ i.1 ∧ i.1 < W - 1
        · have hge : W - (k + 1) ≤ W - (W - 1 - i.1) := by omega
          simp only [hcond, hge, dite_true, ite_true]
          have hltW : W - (W - 1 - i.1) - (W - (k + 1)) < W := by omega
          rw [hregB_bit ⟨_, hltW⟩, hInv.geom.isUnif_eq ⟨_, hltW⟩]
          simp only [show W - (W - 1 - i.1) - (W - (k + 1)) < N by omega, decide_true, Bool.and_true]
          congr 1; dsimp only; omega
        · have hnge : ¬ (W - (k + 1) ≤ W - (W - 1 - i.1)) := by omega
          simp [hcond, hnge]
      · have h0 : ¬ (0 < W - 1 - i.1) := by omega
        simp [h0, show ¬ (W - 2 - k ≤ i.1 ∧ i.1 < W - 1) by omega]
    rw [h4_eq] at hR4
    have hR5 := exec_lStep hW2 X _ _ outs (.execDivMod isMod 5) (.execDivMod isMod 6) (.execDivMod isMod 6)
      .lShiftTmp4L hR4 rfl
    simp only [ite_self] at hR5
    have h5_eq : (sweepFoldL (interprLStep .lShiftTmp4L) false _).1 =
        fun i : Fin W => { regs i with
          tmp1 := decide (i.1 ≤ k), tmp2 := decide (i.1 = k),
          tmp3 := if W - 2 - k ≤ i.1 ∧ i.1 < W - 1 then Nat.testBit st.regB (i.1 - (W - 2 - k)) else false,
          tmp4 := decide (W - 2 - k ≤ i.1 ∧ i.1 < W - 1) } := by
      funext i; dsimp only [sweepFoldL, interprLStep]
      rw [sweepCarryL_shift1 (fun r c => { r with tmp4 := c }) (fun r => r.tmp4) false _ (W - 1 - i.1) (by omega)]
      congr 1
      by_cases hiR : i.1 + 1 < W
      · have hpos : 0 < W - 1 - i.1 := by omega
        simp only [hpos, dite_true]
        exact decide_eq_decide.mpr (by omega)
      · have h0 : ¬ (0 < W - 1 - i.1) := by omega
        simp only [h0, dite_false]
        symm; exact decide_eq_false (by omega)
    rw [h5_eq] at hR5
    -- Step 6: `rPrepGapSeg` → `tmp1 = decide (k + 1 ≤ i ∧ i < W - N)`
    set G := W - N - (k + 1)
    have hG_pos : 0 < G := by omega
    have hR6 := exec_rStep hW2 X _ _ outs (.execDivMod isMod 6) (.execDivMod isMod 7) (.execDivMod isMod 7)
      .rPrepGapSeg false (by decide) hR5 rfl
    simp only [ite_self] at hR6
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with tmp1 := !r.tmp1 && !r.isTailN }) _)] at hR6
    have h6_tmp1 : ∀ i : Fin W, (!decide (i.1 ≤ k) && !(regs i).isTailN) = decide (k + 1 ≤ i.1 ∧ i.1 < k + 1 + G) := by
      intro i; rw [hInv.geom.isTailN_eq i]
      by_cases h1 : k + 1 ≤ i.1 ∧ i.1 < k + 1 + G
      · simp [h1, show ¬ (i.1 ≤ k) by omega, show ¬ (W - N ≤ i.1) by omega]
      · by_cases h2 : i.1 ≤ k
        · simp [h1, h2]
        · simp [h1, h2, show W - N ≤ i.1 by omega]
    -- Step 7-8: `rFirstTmp1ToTmp2` + `wConvL .const0 .tmp1_tmp2 .toTmp1Fill` → `tmp1 = decide (i < G)`
    have hR7 := exec_rStep hW2 X _ _ outs (.execDivMod isMod 7) (.execDivMod isMod 8) (.execDivMod isMod 8)
      .rFirstTmp1ToTmp2 false (by decide) hR6 rfl
    simp only [ite_self] at hR7
    have h7_eq := (sweepFoldR_firstTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v }) _ (k + 1) (by omega)
      (fun j hj => by simp [h6_tmp1 j, show ¬ (k + 1 ≤ j.1) by omega])
      (by simp [h6_tmp1 ⟨k + 1, by omega⟩, hG_pos])).1
    rw [funext h7_eq] at hR7
    have hR8 := exec_convL hW2 (by omega : (k + 1) + G ≤ W) .const0 .tmp1_tmp2 .toTmp1Fill X _ _ outs
      (.execDivMod isMod 8) (.execDivMod isMod 9) hR7 rfl
      (fun i => hInv.geom.isZero_eq i)
      (fun i => by simp [convSegPair, h6_tmp1 i])
      (fun i => by simp [convSegPair, hG_pos])
    -- Step 9: `rFlipTmp1` → `tmp1 = decide (G ≤ i ∧ i < W)` (length `N + k + 1`)
    have hR9 := exec_rStep hW2 X _ _ outs (.execDivMod isMod 9) (.execDivMod isMod 10) (.execDivMod isMod 10)
      .rFlipTmp1 false (by decide) hR8 rfl
    simp only [ite_self] at hR9
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with tmp1 := !r.tmp1 }) _)] at hR9
    have h9_tmp1 : ∀ i : Fin W, (!decide (i.1 < G)) = decide (G ≤ i.1 ∧ i.1 < G + (N + k + 1)) := by
      intro i; have := i.isLt
      by_cases h : i.1 < G <;> simp [h, show (G ≤ i.1 ∧ i.1 < G + (N + k + 1)) ↔ ¬ (i.1 < G) by omega]
    -- Steps 10-11: `rFirstTmp1ToTmp2` + `wConvL .const0 .tmp1_tmp2 .toTmp1Fill` → `tmp1 = decide (i < N + k + 1)`
    have hR10 := exec_rStep hW2 X _ _ outs (.execDivMod isMod 10) (.execDivMod isMod 11) (.execDivMod isMod 11)
      .rFirstTmp1ToTmp2 false (by decide) hR9 rfl
    simp only [ite_self] at hR10
    have h10_eq := (sweepFoldR_firstTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v }) _ G (by omega)
      (fun j hj => by simp [commitConvDst, show j.1 < G by omega])
      (by simp [commitConvDst])).1
    rw [funext h10_eq] at hR10
    have hR11 := exec_convL hW2 (by omega : G + (N + k + 1) ≤ W) .const0 .tmp1_tmp2 .toTmp1Fill X _ _ outs
      (.execDivMod isMod 11) (.execDivMod isMod 12) hR10 rfl
      (fun i => hInv.geom.isZero_eq i)
      (fun i => by simp [convSegPair, commitConvDst, h9_tmp1 i])
      (fun i => by simp [convSegPair, show 0 < N + k + 1 by omega])
    -- Step 12: `lLastTmp1ToTmp2` → `tmp2 = decide (i = N + k)`
    have hR12 := exec_lStep hW2 X _ _ outs (.execDivMod isMod 12) (.execDivMod isMod 13) (.execDivMod isMod 13)
      .lLastTmp1ToTmp2 hR11 rfl
    simp only [ite_self] at hR12
    have h12_eq := (sweepFoldL_lastTrue (fun r => r.tmp1) (fun r v => { r with tmp2 := v }) _ (N + k) (by omega)
      (fun j hj => by simp [commitConvDst, show ¬ (j.1 < N + k + 1) by omega])
      (by simp [commitConvDst])).1
    rw [funext h12_eq] at hR12
    -- Step 13: `wConvR .regA .tmp1_tmp2 .toTmp2` → right-aligns `regA[0..N+k+1)` to `tmp2[W-(N+k+1)..W)`
    have hR13 := exec_convR hW2 (by omega : 0 + (N + k + 1) ≤ W) .regA .tmp1_tmp2 .toTmp2 X _ _ outs
      (.execDivMod isMod 13) (.execDivMod isMod 14) hR12 rfl
      (fun i => hInv.geom.isZero_eq i)
      (fun i => by simp [convSegPair, commitConvDst])
      (fun i => by simp only [convSegPair]; exact decide_eq_decide.mpr (by omega))
    -- Step 14: `lShiftTmp2L` → shifts `tmp2` left by 1 into `[W - 2 - N - k, W - 1)`!
    have hR14 := exec_lStep hW2 X _ _ outs (.execDivMod isMod 14) (.execDivMod isMod 15) (.execDivMod isMod 15)
      .lShiftTmp2L hR13 rfl
    simp only [ite_self] at hR14
    set regs14 := fun i : Fin W => { regs i with
      tmp1 := decide (i.1 < N + k + 1),
      tmp2 := if W - 2 - N - k ≤ i.1 ∧ i.1 < W - 1 then Nat.testBit st.regA (i.1 - (W - 2 - N - k)) else false,
      tmp3 := if W - 2 - k ≤ i.1 ∧ i.1 < W - 1 then Nat.testBit st.regB (i.1 - (W - 2 - k)) else false,
      tmp4 := decide (W - 2 - k ≤ i.1 ∧ i.1 < W - 1) }
    have h14_eq : (sweepFoldL (interprLStep .lShiftTmp2L) false _).1 = regs14 := by
      funext i; dsimp only [sweepFoldL, interprLStep, regs14]
      rw [sweepCarryL_shift1 (fun r c => { r with tmp2 := c }) (fun r => r.tmp2) false _ (W - 1 - i.1) (by omega)]
      simp only [commitConvDst, selConvSrc]
      congr 1
      by_cases hiR : i.1 + 1 < W
      · have hpos : 0 < W - 1 - i.1 := by omega
        simp only [hpos, dite_true]
        by_cases hcond : W - 2 - N - k ≤ i.1 ∧ i.1 < W - 1
        · have hge : W - (N + k + 1) ≤ W - (W - 1 - i.1) := by omega
          simp only [hcond, hge, dite_true, ite_true]
          have hltW : W - (W - 1 - i.1) - (W - (N + k + 1)) < W := by omega
          rw [hregA_bit ⟨_, hltW⟩, hInv.geom.isUnif_eq ⟨_, hltW⟩]
          by_cases hltN : W - (W - 1 - i.1) - (W - (N + k + 1)) < N
          · simp only [hltN, decide_true, Bool.and_true]; congr 1; dsimp only; omega
          · simp only [hltN, decide_false, Bool.and_false]
            symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsafe.1 (Nat.pow_le_pow_right (by decide) (by omega)))
        · have hnge : ¬ (W - (N + k + 1) ≤ W - (W - 1 - i.1)) := by omega
          simp [hcond, hnge]
      · have h0 : ¬ (0 < W - 1 - i.1) := by omega
        simp [h0, show ¬ (W - 2 - N - k ≤ i.1 ∧ i.1 < W - 1) by omega]
    rw [h14_eq] at hR14
    -- Define `Ysh` and `R₀` and prove their exact `sdVal` equations!
    let Ysh : ℕ → SD := fun j => if N + s ≤ j ∧ j < 2 * N then boolToSD (Nat.testBit st.regB (j - (N + s))) else .zero
    let R₀ : ℕ → SD := fun j => if s ≤ j ∧ j < 2 * N then boolToSD (Nat.testBit st.regA (j - s)) else .zero
    have hY_supp : ∀ j, 2 * N ≤ j → Ysh j = .zero := fun j hj => by simp [Ysh, show ¬ (j < 2 * N) by omega]
    have hR₀_supp : ∀ j, 2 * N + 1 ≤ j → R₀ j = .zero := fun j hj => by simp [R₀, show ¬ (j < 2 * N) by omega]
    have hY_val : sdVal W Ysh = ((st.regB * 2 ^ s : ℕ) : ℤ) * (2 : ℤ) ^ N := by
      have h1 : sdVal W Ysh = (2 : ℤ) ^ (N + s) * ((natVal (k + 1) (Nat.testBit st.regB) : ℕ) : ℤ) := by
        unfold sdVal natVal
        rw [Nat.cast_sum, Finset.mul_sum]
        have hsub : Finset.Ico (N + s) (2 * N) ⊆ Finset.range W := fun j hj => by
          simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_bij (fun j _ => j - (N + s)) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
          · intro u hu; simp only [Finset.mem_range] at hu
            exact ⟨N + s + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Ico] at hj
            simp only [Ysh, hj.1, hj.2, and_self, ite_true]
            have hpow : (2 : ℤ) ^ j = (2 : ℤ) ^ (N + s) * (2 : ℤ) ^ (j - (N + s)) := by
              rw [← pow_add]; congr 1; omega
            cases Nat.testBit st.regB (j - (N + s)) <;> simp [boolToSD, SD.toInt, hpow]
        · intro j hj hnot
          simp only [Finset.mem_Ico] at hnot
          simp [Ysh, hnot, SD.toInt]
      rw [h1, natVal_testBit (k + 1) st.regB hB_lt2k1]
      push_cast; rw [pow_add]; ring
    have hR₀_val : sdVal W R₀ = ((st.regA * 2 ^ s : ℕ) : ℤ) := by
      have h1 : sdVal W R₀ = (2 : ℤ) ^ s * ((natVal N (Nat.testBit st.regA) : ℕ) : ℤ) := by
        unfold sdVal natVal
        rw [Nat.cast_sum, Finset.mul_sum]
        have hsub : Finset.Ico s (s + N) ⊆ Finset.range W := fun j hj => by
          simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_bij (fun j _ => j - s) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
          · intro u hu; simp only [Finset.mem_range] at hu
            exact ⟨s + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Ico] at hj
            simp only [R₀, hj.1, show j < 2 * N by omega, and_self, ite_true]
            have hpow : (2 : ℤ) ^ j = (2 : ℤ) ^ s * (2 : ℤ) ^ (j - s) := by
              rw [← pow_add]; congr 1; omega
            cases Nat.testBit st.regA (j - s) <;> simp [boolToSD, SD.toInt, hpow]
        · intro j hj hnot
          simp only [Finset.mem_Ico] at hnot
          by_cases h1 : s ≤ j ∧ j < 2 * N
          · have hge : N ≤ j - s := by omega
            have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hsafe.1 (Nat.pow_le_pow_right (by decide) hge))
            simp [R₀, h1, hf, boolToSD, SD.toInt]
          · simp [R₀, h1, SD.toInt]
      rw [h1, natVal_testBit N st.regA hsafe.1]
      push_cast; ring
    have hY_lo : (2 : ℤ) ^ (2 * N - 1) ≤ sdVal W Ysh := by
      rw [hY_val]
      have h1 : (2 : ℤ) ^ (N - 1) ≤ ((st.regB * 2 ^ s : ℕ) : ℤ) := by exact_mod_cast hY_lo_nat
      have h2 : (2 : ℤ) ^ (2 * N - 1) = (2 : ℤ) ^ (N - 1) * (2 : ℤ) ^ N := by rw [← pow_add]; congr 1; omega
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * N) := by
      rw [hY_val]
      have h1 : ((st.regB * 2 ^ s : ℕ) : ℤ) < (2 : ℤ) ^ N := by exact_mod_cast hY_hi_nat
      have h2 : (2 : ℤ) ^ (2 * N) = (2 : ℤ) ^ N * (2 : ℤ) ^ N := by rw [← pow_add]; congr 1; omega
      rw [h2]; exact mul_lt_mul_of_pos_right h1 (by positivity)
    have hR₀_bound : |sdVal W R₀| < sdVal W Ysh := by
      rw [hR₀_val, abs_of_nonneg (by positivity)]
      have h1 : st.regA * 2 ^ s < 2 ^ (2 * N - 1) := by
        have h2s : 2 ^ s ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hxs : st.regA * 2 ^ s < 2 ^ N * 2 ^ (N - 1) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsafe.1 (Nat.two_pow_pos s)) (Nat.mul_le_mul_left _ h2s)
        rwa [← Nat.pow_add, show N + (N - 1) = 2 * N - 1 by omega] at hxs
      have h1' : ((st.regA * 2 ^ s : ℕ) : ℤ) < (2 : ℤ) ^ (2 * N - 1) := by exact_mod_cast h1
      linarith
    -- Step 15: `exec_pipe8Div`!
    obtain ⟨regs15, hR15, hsd1_15, hsd2_15, _, hupd15⟩ := exec_pipe8Div hN1 h2N4 X _ regs14 outs
      (.execDivMod isMod 15) (.execDivMod isMod 16) hR14 rfl Ysh R₀ hY_supp hY_lo hY_hi hR₀_supp hR₀_bound
      (fun i => by
        dsimp only [regs14]; rw [hInv.geom.isTail2Np1_eq i]
        by_cases htail : off ≤ i.1
        · simp only [htail, decide_true, ite_true, R₀]
          by_cases hc : W - 2 - N - k ≤ i.1 ∧ i.1 < W - 1
          · have hc2 : s ≤ i.1 - off ∧ i.1 - off < 2 * N := by omega
            simp only [hc, hc2, and_self, ite_true]; congr 2; omega
          · have hc2 : ¬ (s ≤ i.1 - off ∧ i.1 - off < 2 * N) := by omega
            simp [hc, hc2, boolToSD]
        · simp [htail])
      (fun i => by
        dsimp only [regs14]; rw [hInv.geom.isTail2Np1_eq i]
        by_cases htail : off ≤ i.1
        · simp only [htail, decide_true, ite_true, Ysh]
          by_cases hc : W - 2 - k ≤ i.1 ∧ i.1 < W - 1
          · have hc2 : N + s ≤ i.1 - off ∧ i.1 - off < 2 * N := by omega
            simp only [hc, hc2, and_self, ite_true]; congr 2; omega
          · have hc2 : ¬ (N + s ≤ i.1 - off ∧ i.1 - off < 2 * N) := by omega
            simp [hc, hc2, boolToSD]
        · simp [htail])
      (fun i => hInv.geom.isTailN_eq i)
      (fun i => by rw [hInv.geom.isLast_eq i]; exact decide_eq_decide.mpr (by omega))
      (fun i => hInv.geom.isZero_eq i)
    -- Apply `srtDiv_exact` and `srtDivLoop_inv`!
    set res := srtDivLoop N Ysh N 0 R₀
    have hsrt := srtDiv_exact hN1 h2N4 hsafe.1 hBpos hsN hY_lo_nat hY_hi_nat Ysh R₀ hY_supp hY_val hR₀_supp hR₀_val
    obtain ⟨hRraw_supp, hRraw_bound, hRraw_eq⟩ := srtDivLoop_inv hN1 h2N4 Ysh hY_supp hY_lo hY_hi N 0 R₀ hR₀_supp hR₀_bound
    have hRraw_val_eq : sdVal (2 * N + 1) (fun j => if h : off + j < W then (regs15 ⟨off + j, h⟩).sd2 else .zero) =
        sdVal W res.2 := by
      have h1 : sdVal (2 * N + 1) (fun j => if h : off + j < W then (regs15 ⟨off + j, h⟩).sd2 else .zero) =
          sdVal (2 * N + 1) res.2 := by
        unfold sdVal; refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < 2 * N + 1 := Finset.mem_range.mp hj
        simp [show off + j < W by omega, hsd2_15 j (by omega)]
      rw [h1]; unfold sdVal
      have hsub : Finset.range (2 * N + 1) ⊆ Finset.range W := Finset.range_mono (by omega)
      rw [Finset.sum_subset hsub]
      intro j _ hnot; simp only [Finset.mem_range] at hnot
      simp [hRraw_supp j (by omega), SD.toInt]
    -- Prove `0 ≤ res.1 < 2 ^ N`!
    have hQ_ge0 : 0 ≤ res.1 := by
      have h1 := hsrt.1; dsimp only at h1; split_ifs at h1 <;> omega
    have hQ_lt : res.1 < (2 : ℤ) ^ N := by
      simp only [zero_mul, zero_add] at hRraw_eq
      rw [abs_lt] at hRraw_bound
      have hmul : res.1 * sdVal W Ysh < (2 : ℤ) ^ N * sdVal W Ysh := by
        have h1 : (2 : ℤ) ^ N * sdVal W R₀ = ((st.regA : ℤ)) * (2 : ℤ) ^ (N + s) := by
          rw [hR₀_val]; push_cast; rw [pow_add]; ring
        have h2 : sdVal W Ysh = (st.regB : ℤ) * (2 : ℤ) ^ (N + s) := by
          rw [hY_val]; push_cast; rw [pow_add]; ring
        have h3 : (st.regA : ℤ) + (st.regB : ℤ) ≤ (2 : ℤ) ^ N * (st.regB : ℤ) := by
          have ha : (st.regA : ℤ) ≤ (2 : ℤ) ^ N - 1 := by exact_mod_cast (show st.regA ≤ 2 ^ N - 1 by omega)
          have hb : (1 : ℤ) ≤ (st.regB : ℤ) := by exact_mod_cast hBpos
          nlinarith
        have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (N + s) := by positivity
        nlinarith
      exact lt_of_mul_lt_mul_right hmul (by linarith)
    -- Now split on `isMod = false` (`divAB`) vs `isMod = true` (`modAB`)!
    cases isMod with
    | false =>
      -- Step 16 (`divAB`): `rSd1ToRegA`
      have hR16 := exec_rStep hW2 X _ regs15 outs (.execDivMod false 16) (.execDivMod false 17) (.execDivMod false 17)
        .rSd1ToRegA false (by decide) hR15 rfl
      simp only [ite_self] at hR16
      set regs16 := (sweepFoldR (interprRStep .rSd1ToRegA) false regs15).1
      have hregA16 : RegRepr N (fun i => (regs16 i).regA) res.1.toNat :=
        sweepFoldR_sd1ToRegA_exact hNW regs15
          (fun i => by rw [hupd15 i]; exact hInv.geom.isUnif_eq i)
          res.1.toNat (by omega) (by rw [hsd1_15]; omega)
      -- Step 17 (`divAB`): `rSd2ToTmp1Tail` → carry = `decide (sdVal W res.2 < 0)`!
      have hR17 := exec_rStep hW2 X _ regs16 outs (.execDivMod false 17) (.fetchRead 0 0) (.execDivMod false 18)
        .rSd2ToTmp1Tail false (by decide) hR16 rfl
      have hsd2_16 : ∀ i : Fin W, (regs16 i).sd2 = (regs15 i).sd2 := fun _ => rfl
      have htail16 : ∀ i : Fin W, (regs16 i).isTail2Np1 = decide (W - 1 - 2 * N ≤ i.1) := by
        intro i; dsimp only [regs16, sweepFoldR, interprRStep]; rw [hupd15 i]; exact hInv.geom.isTail2Np1_eq i
      have h17_spec := sweepFoldR_sd2ToTmp1Tail (by omega : 2 * N + 1 ≤ W) regs16 htail16
      set res17 := sweepFoldR (interprRStep .rSd2ToTmp1Tail) false regs16
      have hRval16 : sdVal (2 * N + 1) (fun j => if h : off + j < W then (regs16 ⟨off + j, h⟩).sd2 else .zero) =
          sdVal W res.2 := by
        rw [← hRraw_val_eq]; unfold sdVal; refine Finset.sum_congr rfl fun j _ => by simp [hsd2_16]
      have h17_eq := h17_spec.2
      rw [hRval16] at h17_eq
      have hbor_iff : res17.2 = decide (sdVal W res.2 < 0) := by
        have hlt_m : natVal (2 * N + 1) (fun j => if h : off + j < W then (res17.1 ⟨off + j, h⟩).tmp1 else false) < 2 ^ (2 * N + 1) :=
          natVal_lt_two_pow _ _
        have hpow2 : (2 : ℤ) ^ (2 * N) < (2 : ℤ) ^ (2 * N + 1) := by
          rw [pow_succ]; positivity
        rw [abs_lt] at hRraw_bound
        cases hb : res17.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h17_eq
        · symm; exact decide_eq_false (by omega)
        · symm; exact decide_eq_true (by omega)
      have hpres17 : ∀ i : Fin W,
          (res17.1 i).inp = (regs i).inp ∧ (res17.1 i).isZero = (regs i).isZero ∧
          (res17.1 i).isLast = (regs i).isLast ∧ (res17.1 i).inProg = (regs i).inProg ∧
          (res17.1 i).isParamArea = (regs i).isParamArea ∧ (res17.1 i).isCap = (regs i).isCap ∧
          (res17.1 i).isUnif = (regs i).isUnif ∧ (res17.1 i).isTailN = (regs i).isTailN ∧
          (res17.1 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (res17.1 i).rL = (regs i).rL ∧
          (res17.1 i).rC = (regs i).rC ∧ (res17.1 i).rR = (regs i).rR ∧
          (res17.1 i).pc = (regs i).pc ∧ (res17.1 i).regA = (regs16 i).regA ∧
          (res17.1 i).regB = (regs i).regB ∧ (res17.1 i).regC = (regs i).regC ∧
          (res17.1 i).accPos = (regs i).accPos ∧ (res17.1 i).accNeg = (regs i).accNeg ∧
          (res17.1 i).condOk = (regs i).condOk ∧ (res17.1 i).acc = (regs i).acc := by
        intro i; dsimp only [res17, regs16, sweepFoldR, interprRStep]
        by_cases ht : (regs15 i).isTail2Np1 = true <;>
        · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [hupd15 i]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      by_cases hneg : sdVal W res.2 < 0
      · -- Negative remainder → Step 18: `rDecRegA` (`c0 = true`)!
        have hbor : res17.2 = true := by rw [hbor_iff]; simp [hneg]
        change MacroCA.ReadyAt ruleInterprSpec X _ res17.1 outs (if res17.2 then .execDivMod false 18 else .fetchRead 0 0) at hR17
        rw [hbor, if_pos rfl] at hR17
        have hR18 := exec_rStep hW2 X _ res17.1 outs (.execDivMod false 18) (.fetchRead 0 0) (.fetchRead 0 0)
          .rDecRegA true (by decide) hR17 rfl
        simp only [ite_self] at hR18
        have hQ_eq : res.1 - 1 = (st.regA / st.regB : ℕ) := by
          have h1 := hsrt.1; dsimp only at h1; simp only [hneg, ite_true] at h1; exact h1
        have hregA17_val : natVal N (fun q => if h : q < W then (res17.1 ⟨q, h⟩).regA else false) = res.1.toNat := by
          have h1 := hregA16.1
          rw [Nat.mod_eq_of_lt (by omega : res.1.toNat < 2 ^ N)] at h1
          rw [← h1]; unfold natVal; refine Finset.sum_congr rfl fun q _ => by
            split_ifs with hq <;> simp [(hpres17 _).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hdec := sweepFoldR_decRegA hNW res17.1
          (fun i => (hpres17 i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i))
          (by rw [hregA17_val]; omega)
        set regs18 := (sweepFoldR (interprRStep .rDecRegA) true res17.1).1
        have hregA18 : RegRepr N (fun i => (regs18 i).regA) (st.regA / st.regB) := by
          refine ⟨?_, hdec.1⟩
          rw [hdec.2, hregA17_val, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hsafe.1)]; omega
        refine ⟨_, regs18, by omega, ?_, ?_⟩
        · convert hR18 using 2; omega
        · have hpres18 : ∀ i : Fin W,
              (regs18 i).inp = (regs i).inp ∧ (regs18 i).isZero = (regs i).isZero ∧
              (regs18 i).isLast = (regs i).isLast ∧ (regs18 i).inProg = (regs i).inProg ∧
              (regs18 i).isParamArea = (regs i).isParamArea ∧ (regs18 i).isCap = (regs i).isCap ∧
              (regs18 i).isUnif = (regs i).isUnif ∧ (regs18 i).isTailN = (regs i).isTailN ∧
              (regs18 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs18 i).rL = (regs i).rL ∧
              (regs18 i).rC = (regs i).rC ∧ (regs18 i).rR = (regs i).rR ∧
              (regs18 i).pc = (regs i).pc ∧ (regs18 i).regB = (regs i).regB ∧
              (regs18 i).regC = (regs i).regC ∧ (regs18 i).accPos = (regs i).accPos ∧
              (regs18 i).accNeg = (regs i).accNeg ∧ (regs18 i).condOk = (regs i).condOk ∧
              (regs18 i).acc = (regs i).acc := by
            intro i; dsimp only [regs18, sweepFoldR, interprRStep]
            by_cases hu : (res17.1 i).isUnif = true <;>
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              have hp := hpres17 i
              exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨fun i => (hpres18 i).1.trans (hInv.geom.inp_eq i),
                   fun i => (hpres18 i).2.1.trans (hInv.geom.isZero_eq i),
                   fun i => (hpres18 i).2.2.1.trans (hInv.geom.isLast_eq i),
                   fun i => (hpres18 i).2.2.2.1.trans (hInv.geom.inProg_eq i),
                   fun i => (hpres18 i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
                   fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
                  fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
                  hregA18,
                  by simpa [fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
                  by simpa [fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
                  by simpa [fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
                  by simpa [fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
                  fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
                  fun i => (hpres18 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩
      · -- Nonnegative remainder → already at `.fetchRead 0 0`!
        have hbor : res17.2 = false := by rw [hbor_iff]; simp [hneg]
        change MacroCA.ReadyAt ruleInterprSpec X _ res17.1 outs (if res17.2 then .execDivMod false 18 else .fetchRead 0 0) at hR17
        rw [hbor, if_neg Bool.false_ne_true] at hR17
        have hQ_eq : res.1.toNat = st.regA / st.regB := by
          have h1 := hsrt.1; dsimp only at h1; simp only [hneg, ite_false] at h1; omega
        have hregA17 : RegRepr N (fun i => (res17.1 i).regA) (st.regA / st.regB) := by
          rw [← hQ_eq]
          simpa [fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hregA16
        refine ⟨_, res17.1, by omega, ?_, ?_⟩
        · convert hR17 using 2; omega
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨fun i => (hpres17 i).1.trans (hInv.geom.inp_eq i),
                   fun i => (hpres17 i).2.1.trans (hInv.geom.isZero_eq i),
                   fun i => (hpres17 i).2.2.1.trans (hInv.geom.isLast_eq i),
                   fun i => (hpres17 i).2.2.2.1.trans (hInv.geom.inProg_eq i),
                   fun i => (hpres17 i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
                   fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
                  fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
                  hregA17,
                  by simpa [fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
                  by simpa [fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
                  by simpa [fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
                  by simpa [fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
                  fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
                  fun i => (hpres17 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩
    | true =>
      -- `modAB`: Step 16: `rSd2ToTmp1Tail` → if neg, Step 18 `rAddYshToTmp1Tail`, then Step 19-20 extract `[W - 2 - k, W - 1)`!
      have hR16 := exec_rStep hW2 X _ regs15 outs (.execDivMod true 16) (.execDivMod true 19) (.execDivMod true 18)
        .rSd2ToTmp1Tail false (by decide) hR15 rfl
      have htail15 : ∀ i : Fin W, (regs15 i).isTail2Np1 = decide (W - 1 - 2 * N ≤ i.1) := by
        intro i; rw [hupd15 i]; exact hInv.geom.isTail2Np1_eq i
      have h16_spec := sweepFoldR_sd2ToTmp1Tail (by omega : 2 * N + 1 ≤ W) regs15 htail15
      set res16 := sweepFoldR (interprRStep .rSd2ToTmp1Tail) false regs15
      have h16_eq := h16_spec.2
      rw [hRraw_val_eq] at h16_eq
      have hbor_iff : res16.2 = decide (sdVal W res.2 < 0) := by
        have hlt_m : natVal (2 * N + 1) (fun j => if h : off + j < W then (res16.1 ⟨off + j, h⟩).tmp1 else false) < 2 ^ (2 * N + 1) :=
          natVal_lt_two_pow _ _
        have hpow2 : (2 : ℤ) ^ (2 * N) < (2 : ℤ) ^ (2 * N + 1) := by rw [pow_succ]; positivity
        rw [abs_lt] at hRraw_bound
        cases hb : res16.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h16_eq
        · symm; exact decide_eq_false (by omega)
        · symm; exact decide_eq_true (by omega)
      -- Unify `regs19` arriving at `.execDivMod true 19` with exact `tmp1` tail value `(st.regA % st.regB) * 2^(N + s)`!
      have hreach19 : ∃ (dt19 : ℕ) (regs19 : Fin W → InterprReg),
          dt19 ≤ 4 * W ∧
          MacroCA.ReadyAt ruleInterprSpec X
            (t + 2 * W + 2 * W + 2 * W + (6 * W + 1) + 2 * W + 2 * W + 2 * W + 2 * W + (6 * W + 1) +
             2 * W + 2 * W + (6 * W + 1) + 2 * W + (6 * W + 1) + 2 * W + (16 * N + 4 * W + 7) + dt19)
            regs19 outs (.execDivMod true 19) ∧
          natVal (2 * N + 1) (fun j => if h : off + j < W then (regs19 ⟨off + j, h⟩).tmp1 else false) =
            (st.regA % st.regB) * 2 ^ (N + s) ∧
          (∀ i : Fin W, (regs19 i).tmp4 = decide (W - 2 - k ≤ i.1 ∧ i.1 < W - 1)) ∧
          (∀ i : Fin W,
            (regs19 i).inp = (regs i).inp ∧ (regs19 i).isZero = (regs i).isZero ∧
            (regs19 i).isLast = (regs i).isLast ∧ (regs19 i).inProg = (regs i).inProg ∧
            (regs19 i).isParamArea = (regs i).isParamArea ∧ (regs19 i).isCap = (regs i).isCap ∧
            (regs19 i).isUnif = (regs i).isUnif ∧ (regs19 i).isTailN = (regs i).isTailN ∧
            (regs19 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (regs19 i).rL = (regs i).rL ∧
            (regs19 i).rC = (regs i).rC ∧ (regs19 i).rR = (regs i).rR ∧
            (regs19 i).pc = (regs i).pc ∧ (regs19 i).regB = (regs i).regB ∧
            (regs19 i).regC = (regs i).regC ∧ (regs19 i).accPos = (regs i).accPos ∧
            (regs19 i).accNeg = (regs i).accNeg ∧ (regs19 i).condOk = (regs i).condOk ∧
            (regs19 i).acc = (regs i).acc) := by
        have hpres16 : ∀ i : Fin W,
            (res16.1 i).tmp3 = (regs14 i).tmp3 ∧ (res16.1 i).tmp4 = (regs14 i).tmp4 ∧
            (res16.1 i).inp = (regs i).inp ∧ (res16.1 i).isZero = (regs i).isZero ∧
            (res16.1 i).isLast = (regs i).isLast ∧ (res16.1 i).inProg = (regs i).inProg ∧
            (res16.1 i).isParamArea = (regs i).isParamArea ∧ (res16.1 i).isCap = (regs i).isCap ∧
            (res16.1 i).isUnif = (regs i).isUnif ∧ (res16.1 i).isTailN = (regs i).isTailN ∧
            (res16.1 i).isTail2Np1 = (regs i).isTail2Np1 ∧ (res16.1 i).rL = (regs i).rL ∧
            (res16.1 i).rC = (regs i).rC ∧ (res16.1 i).rR = (regs i).rR ∧
            (res16.1 i).pc = (regs i).pc ∧ (res16.1 i).regB = (regs i).regB ∧
            (res16.1 i).regC = (regs i).regC ∧ (res16.1 i).accPos = (regs i).accPos ∧
            (res16.1 i).accNeg = (regs i).accNeg ∧ (res16.1 i).condOk = (regs i).condOk ∧
            (res16.1 i).acc = (regs i).acc := by
          intro i; dsimp only [res16, sweepFoldR, interprRStep]
          by_cases ht : (regs15 i).isTail2Np1 = true <;>
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [hupd15 i]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        by_cases hneg : sdVal W res.2 < 0
        · have hbor : res16.2 = true := by rw [hbor_iff]; simp [hneg]
          change MacroCA.ReadyAt ruleInterprSpec X _ res16.1 outs (if res16.2 then .execDivMod true 18 else .execDivMod true 19) at hR16
          rw [hbor, if_pos rfl] at hR16
          have hR18 := exec_rStep hW2 X _ res16.1 outs (.execDivMod true 18) (.execDivMod true 19) (.execDivMod true 19)
            .rAddYshToTmp1Tail false (by decide) hR16 rfl
          simp only [ite_self] at hR18
          have hadd := sweepFoldR_addYshToTmp1Tail (by omega : 2 * N + 1 ≤ W) res16.1
            (fun i => (hpres16 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i))
          set res18 := sweepFoldR (interprRStep .rAddYshToTmp1Tail) false res16.1
          have htmp3_val : ((natVal (2 * N + 1) (fun j => if h : off + j < W then (res16.1 ⟨off + j, h⟩).tmp3 else false) : ℕ) : ℤ) =
              sdVal W Ysh := by
            have h1 : sdVal W Ysh = sdVal (2 * N + 1) Ysh := by
              unfold sdVal; rw [Finset.sum_subset (Finset.range_mono (by omega : 2 * N + 1 ≤ W))]
              intro j _ hnot; simp only [Finset.mem_range] at hnot; simp [hY_supp j (by omega), SD.toInt]
            rw [h1]; unfold natVal sdVal; rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < 2 * N + 1 := Finset.mem_range.mp hj
            have hW' : off + j < W := by omega
            simp only [hW', dite_true, (hpres16 ⟨off + j, hW'⟩).1, regs14, Ysh]
            by_cases hc : W - 2 - k ≤ off + j ∧ off + j < W - 1
            · have hc2 : N + s ≤ j ∧ j < 2 * N := by omega
              have hidx : off + j - (W - 2 - k) = j - (N + s) := by omega
              simp only [hc, hc2, and_self, ite_true, hidx]
              cases Nat.testBit st.regB (j - (N + s)) <;> simp [boolToSD, SD.toInt]
            · have hc2 : ¬ (N + s ≤ j ∧ j < 2 * N) := by omega
              simp [hc, hc2, SD.toInt]
          have hRadj_eq : sdVal W res.2 + sdVal W Ysh = ((st.regA % st.regB : ℕ) : ℤ) * (2 : ℤ) ^ (N + s) := by
            have h2 := hsrt.2; dsimp only at h2; simp only [hneg, ite_true] at h2; exact h2
          have hval18 : natVal (2 * N + 1) (fun j => if h : off + j < W then (res18.1 ⟨off + j, h⟩).tmp1 else false) =
              (st.regA % st.regB) * 2 ^ (N + s) := by
            have haddZ : ((natVal (2 * N + 1) (fun j => if h : off + j < W then (res18.1 ⟨off + j, h⟩).tmp1 else false) : ℕ) : ℤ) +
                (if res18.2 then (2 : ℤ) ^ (2 * N + 1) else 0) =
                ((natVal (2 * N + 1) (fun j => if h : off + j < W then (res16.1 ⟨off + j, h⟩).tmp1 else false) : ℕ) : ℤ) +
                sdVal W Ysh := by
              rw [← htmp3_val]; exact_mod_cast hadd.2
            rw [hbor, if_pos rfl] at h16_eq
            have hlt18 : natVal (2 * N + 1) (fun j => if h : off + j < W then (res18.1 ⟨off + j, h⟩).tmp1 else false) < 2 ^ (2 * N + 1) :=
              natVal_lt_two_pow _ _
            have hmod_lt : (st.regA % st.regB) * 2 ^ (N + s) < 2 ^ (2 * N + 1) := by
              have h1 : st.regA % st.regB < st.regB := Nat.mod_lt _ hBpos
              have h2 : (st.regA % st.regB) * 2 ^ (N + s) < 2 ^ (2 * N) := by
                calc (st.regA % st.regB) * 2 ^ (N + s)
                    < st.regB * 2 ^ (N + s) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
                  _ = (st.regB * 2 ^ s) * 2 ^ N := by rw [Nat.pow_add]; ring
                  _ < 2 ^ N * 2 ^ N := Nat.mul_lt_mul_of_pos_right hY_hi_nat (Nat.two_pow_pos N)
                  _ = 2 ^ (2 * N) := by rw [← Nat.pow_add]; congr 1; omega
              exact lt_trans h2 (Nat.pow_lt_pow_right (by decide) (by omega))
            have hpow_cast : (((st.regA % st.regB) * 2 ^ (N + s) : ℕ) : ℤ) =
                ((st.regA % st.regB : ℕ) : ℤ) * (2 : ℤ) ^ (N + s) := by push_cast; rfl
            cases hc : res18.2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at haddZ <;> omega
          refine ⟨4 * W, res18.1, by omega, ?_, hval18, ?_, ?_⟩
          · convert hR18 using 2; omega
          · intro i; dsimp only [res18, sweepFoldR, interprRStep]
            by_cases ht : (res16.1 i).isTail2Np1 = true <;>
            · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact (hpres16 i).2.1
          · intro i; dsimp only [res18, sweepFoldR, interprRStep]
            by_cases ht : (res16.1 i).isTail2Np1 = true <;>
            · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact (hpres16 i).2.2
        · have hbor : res16.2 = false := by rw [hbor_iff]; simp [hneg]
          change MacroCA.ReadyAt ruleInterprSpec X _ res16.1 outs (if res16.2 then .execDivMod true 18 else .execDivMod true 19) at hR16
          rw [hbor, if_neg Bool.false_ne_true] at hR16
          have hRadj_eq : sdVal W res.2 = ((st.regA % st.regB : ℕ) : ℤ) * (2 : ℤ) ^ (N + s) := by
            have h2 := hsrt.2; dsimp only at h2; simp only [hneg, ite_false] at h2; exact h2
          rw [hbor, if_neg Bool.false_ne_true, sub_zero, hRadj_eq] at h16_eq
          have hval16 : natVal (2 * N + 1) (fun j => if h : off + j < W then (res16.1 ⟨off + j, h⟩).tmp1 else false) =
              (st.regA % st.regB) * 2 ^ (N + s) := by
            have hcast : (((st.regA % st.regB) * 2 ^ (N + s) : ℕ) : ℤ) =
                ((st.regA % st.regB : ℕ) : ℤ) * (2 : ℤ) ^ (N + s) := by push_cast; rfl
            omega
          refine ⟨2 * W, res16.1, by omega, ?_, hval16, fun i => (hpres16 i).2.1, fun i => (hpres16 i).2.2⟩
          convert hR16 using 2; omega
      obtain ⟨dt19, regs19, hdt19, hR19, hval19, htmp4_19, hpres19⟩ := hreach19
      -- Step 19: `rFirstTmp4ToTmp2` → `tmp2 = decide (i = W - 2 - k)`
      have hR20 := exec_rStep hW2 X _ regs19 outs (.execDivMod true 19) (.execDivMod true 20) (.execDivMod true 20)
        .rFirstTmp4ToTmp2 false (by decide) hR19 rfl
      simp only [ite_self] at hR20
      have h20_eq := (sweepFoldR_firstTrue (fun r => r.tmp4) (fun r v => { r with tmp2 := v })
        regs19 (W - 2 - k) (by omega)
        (fun j hj => by rw [htmp4_19 j]; simp [show ¬ (W - 2 - k ≤ j.1) by omega])
        (by rw [htmp4_19 ⟨W - 2 - k, by omega⟩]; simp [show W - 2 - k < W - 1 by omega])).1
      rw [funext h20_eq] at hR20
      -- Step 20: `wConvL .tmp1 .tmp4_tmp2m .toRegA` → copies `tmp1[W - 2 - k .. W - 1)` into `regA[0 .. k + 1)`!
      have hR21 := exec_convL hW2 (by omega : (W - 2 - k) + (k + 1) ≤ W) .tmp1 .tmp4_tmp2m .toRegA
        X _ _ outs (.execDivMod true 20) (.fetchRead 0 0) hR20 rfl
        (fun i => (hpres19 i).2.1.trans (hInv.geom.isZero_eq i))
        (fun i => by simp only [convSegPair, htmp4_19 i]; exact decide_eq_decide.mpr (by omega))
        (fun i => by simp only [convSegPair]; exact decide_eq_decide.mpr (by omega))
      set regs21 := fun i : Fin W => commitConvDst .toRegA { regs19 i with tmp2 := decide (i.1 = W - 2 - k) }
        { src := selConvSrc .tmp1 { regs19 i with tmp2 := decide (i.1 = W - 2 - k) },
          inSeg := decide (W - 2 - k ≤ i.1 ∧ i.1 < W - 2 - k + (k + 1)),
          trig := false, pkt := none,
          dst := if h : i.1 < k + 1 then selConvSrc .tmp1 { regs19 ⟨W - 2 - k + i.1, by omega⟩ with tmp2 := _ } else false,
          filled := decide (i.1 < k + 1) }
      have hmod_lt_k1 : st.regA % st.regB < 2 ^ (k + 1) := lt_trans (Nat.mod_lt _ hBpos) hB_lt2k1
      have hmod_lt_N : st.regA % st.regB < 2 ^ N :=
        lt_of_lt_of_le hmod_lt_k1 (Nat.pow_le_pow_right (by decide) (by omega))
      have hregA21 : RegRepr N (fun i => (regs21 i).regA) (st.regA % st.regB) := by
        refine ⟨?_, fun i hi => by dsimp only [regs21, commitConvDst]; simp [show ¬ (i.1 < k + 1) by omega]⟩
        rw [Nat.mod_eq_of_lt hmod_lt_N]
        have hzero_above := natVal_eq_of_zero_above (by omega : k + 1 ≤ N)
          (fun q => if h : q < W then (regs21 ⟨q, h⟩).regA else false)
          (fun q hq1 hq2 => by simp [show q < W by omega, regs21, commitConvDst, show ¬ (q < k + 1) by omega])
        rw [hzero_above]
        have hbits_eq : natVal (k + 1) (fun q => if h : q < W then (regs21 ⟨q, h⟩).regA else false) =
            natVal (k + 1) (Nat.testBit (st.regA % st.regB)) := by
          unfold natVal; refine Finset.sum_congr rfl fun q hq => ?_
          have hqk : q < k + 1 := Finset.mem_range.mp hq
          have hqW : q < W := by omega
          simp only [hqW, dite_true, regs21, commitConvDst, hqk, selConvSrc]
          have htb := testBit_natVal_lt (N := 2 * N + 1)
            (fun j => if h : off + j < W then (regs19 ⟨off + j, h⟩).tmp1 else false)
            (j := N + s + q) (by omega)
          rw [hval19, show (st.regA % st.regB) * 2 ^ (N + s) = 2 ^ (N + s) * (st.regA % st.regB) by ring,
              Nat.testBit_two_pow_mul_add _ _ 0 (by omega)] at htb
          simp only [Nat.add_zero, Nat.testBit_two_pow_mul] at htb
          have hge : N + s ≤ N + s + q := by omega
          simp only [show off + (N + s + q) < W by omega, dite_true] at htb
          have hidx : (⟨W - 2 - k + q, by omega⟩ : Fin W) = ⟨off + (N + s + q), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, htb.symm, Nat.testBit_two_pow_mul]
          simp [hge]
        rw [hbits_eq, natVal_testBit (k + 1) (st.regA % st.regB) hmod_lt_k1]
      refine ⟨_, regs21, by omega, ?_, ?_⟩
      · convert hR21 using 2; omega
      · simp only [ite_true]
        refine ⟨⟨fun i => (hpres19 i).1.trans (hInv.geom.inp_eq i),
                 fun i => (hpres19 i).2.1.trans (hInv.geom.isZero_eq i),
                 fun i => (hpres19 i).2.2.1.trans (hInv.geom.isLast_eq i),
                 fun i => (hpres19 i).2.2.2.1.trans (hInv.geom.inProg_eq i),
                 fun i => (hpres19 i).2.2.2.2.1.trans (hInv.geom.isParamArea_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.1.trans (hInv.geom.isCap_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.2.1.trans (hInv.geom.isUnif_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.2.2.1.trans (hInv.geom.isTailN_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.2.2.2.1.trans (hInv.geom.isTail2Np1_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rL_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rC_eq i),
                 fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.geom.rR_eq i)⟩,
                fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.pc_eq i),
                hregA21,
                by simpa [fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regB_eq,
                by simpa [fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.regC_eq,
                by simpa [fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accP_eq,
                by simpa [fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInv.accN_eq,
                fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInv.cond_eq i),
                fun i => (hpres19 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInv.acc_eq i)⟩

/-! ### 5.2 Complete Single-Instruction & Whole-Program Exactness (`exec_instr_correct`, `exec_prog_correct`) -/

/-- **Complete Single-Instruction Execution (`exec_instr_correct`):**
Every one of the 22 `Instr` constructors executes from `.fetchRead 0 0` back to `.fetchRead 0 0`
in `dt ≤ 102 * W` ticks, advancing `pcPos` by `(encodeInstr ins).length` and updating `VMInv`
exactly according to `execInstr P.env r st ins`! -/
theorem exec_instr_correct {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (ins : Instr) (t pcPos : ℕ) (st : VMState Cap)
    (hsafe : StepSafe (unifWidth P Cap) st ins)
    (hpc : pcPos + (encodeInstr ins).length ≤ (encodeRaw P).length)
    (hcode : ∀ (k : ℕ) (hk : k < (encodeInstr ins).length),
      (encodeProgram P).getD (pcPos + k) .star = (encodeInstr ins)[k]'hk)
    (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
    (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym)
    (hR : MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.fetchRead 0 0))
    (hInv : VMInv P r pcPos st regs) :
    ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
      dt ≤ 102 * ((encodeProgram P).length + 3 * Cap) ∧
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
      VMInv P r (pcPos + (encodeInstr ins).length) (execInstr P.env r st ins) regs' := by
  let L := (encodeProgram P).length
  let W := L + 3 * Cap
  let N := unifWidth P Cap
  let X := interprInput P r
  have hL := encodeProgram_length P
  have hgeom := unifWidth_geom P Cap
  have hW2 : 2 ≤ W := by omega
  have hNW : N ≤ W := by omega
  have hop_lt : ins.opcode < 32 := by
    cases ins with
    | readSliceA j => cases j <;> simp [Instr.opcode]
    | checkLeBound b => cases b <;> simp [Instr.opcode]
    | _ => simp [Instr.opcode]
  have hlen_ge5 : 5 ≤ (encodeInstr ins).length := encodeInstr_length_ge ins
  have hcode_op : ∀ (op k : ℕ) (hk : k < 5), (encodeOpcode op)[k]'(by simp [hk]) = boolToSym (Nat.testBit op k) := by
    intro op k hk; interval_cases k <;> rfl
  have hbits5 : ∀ k < 5, (encodeProgram P).getD (pcPos + k) .star = boolToSym (Nat.testBit ins.opcode k) := by
    intro k hk
    rw [hcode k (by omega)]
    cases ins with
    | loadImmA v | loadImmB v | loadImmC v =>
      simp only [encodeInstr, List.append_assoc, List.getElem_append_left (show k < (encodeOpcode _).length by simp [hk])]
      exact hcode_op _ k hk
    | _ =>
      simpa only [encodeInstr] using hcode_op _ k hk
  -- Fetch 5-bit opcode (`20 * W` ticks) → `.dispatchOp ⟨ins.opcode, hop_lt⟩`!
  obtain ⟨rgD, hRD, hInvD⟩ := exec_fetch_opcode_correct hCap P r t pcPos ins.opcode hop_lt
    (by omega) hbits5 st regs outs hR hInv
  cases ins with
  | resetCond =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨1, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rResetCond false (by decide) hRD rfl
    simp only [ite_self] at h1
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with condOk := true }) rgD)] at h1
    refine ⟨22 * W, _, by omega, by convert h1 using 2; omega, ?_⟩
    exact ⟨hInvD.geom, hInvD.pc_eq, hInvD.regA_eq, hInvD.regB_eq, hInvD.regC_eq,
      hInvD.accP_eq, hInvD.accN_eq, fun _ => rfl, hInvD.acc_eq⟩
  | clearAccPN =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨2, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rClearAccPN false (by decide) hRD rfl
    simp only [ite_self] at h1
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with accPos := false, accNeg := false }) rgD)] at h1
    refine ⟨22 * W, _, by omega, by convert h1 using 2; omega, ?_⟩
    exact ⟨hInvD.geom, hInvD.pc_eq, hInvD.regA_eq, hInvD.regB_eq, hInvD.regC_eq,
      ⟨by simp [natVal], fun _ _ => rfl⟩, ⟨by simp [natVal], fun _ _ => rfl⟩, hInvD.cond_eq, hInvD.acc_eq⟩
  | loadImmA v =>
    have hv_len : (encodeNatLE v).length ≤ N := by
      simp only [encodeInstr, List.length_append, encodeOpcode_length, List.length_singleton] at hpc
      dsimp only [N, unifWidth]; omega
    obtain ⟨rg', hR', hInv'⟩ := exec_instr_loadImm hCap P r .regA v (t + 20 * W) (pcPos + 5)
      (by simp [encodeInstr] at hpc; omega) hv_len hsafe
      (fun k hk => by
        rw [show pcPos + 5 + k = pcPos + (5 + k) by omega, hcode (5 + k) (by simp [encodeInstr]; omega)]
        simp only [encodeInstr, List.append_assoc,
          List.getElem_append_right (show (encodeOpcode 3).length ≤ 5 + k by simp),
          encodeOpcode_length, Nat.add_sub_cancel_left, List.getElem_append_left hk])
      (by
        rw [show pcPos + 5 + (encodeNatLE v).length = pcPos + (5 + (encodeNatLE v).length) by omega,
            hcode (5 + (encodeNatLE v).length) (by simp [encodeInstr])]
        simp only [encodeInstr, List.getElem_append_right (show (encodeOpcode 3 ++ encodeNatLE v).length ≤
          5 + (encodeNatLE v).length by simp)]
        simp)
      st rgD outs hRD hInvD
    refine ⟨20 * W + (12 * W + 1), rg', by omega, by convert hR' using 2; omega, ?_⟩
    convert hInv' using 1; simp [encodeInstr]; omega
  | loadImmB v =>
    have hv_len : (encodeNatLE v).length ≤ N := by
      simp only [encodeInstr, List.length_append, encodeOpcode_length, List.length_singleton] at hpc
      dsimp only [N, unifWidth]; omega
    obtain ⟨rg', hR', hInv'⟩ := exec_instr_loadImm hCap P r .regB v (t + 20 * W) (pcPos + 5)
      (by simp [encodeInstr] at hpc; omega) hv_len hsafe
      (fun k hk => by
        rw [show pcPos + 5 + k = pcPos + (5 + k) by omega, hcode (5 + k) (by simp [encodeInstr]; omega)]
        simp only [encodeInstr, List.append_assoc,
          List.getElem_append_right (show (encodeOpcode 4).length ≤ 5 + k by simp),
          encodeOpcode_length, Nat.add_sub_cancel_left, List.getElem_append_left hk])
      (by
        rw [show pcPos + 5 + (encodeNatLE v).length = pcPos + (5 + (encodeNatLE v).length) by omega,
            hcode (5 + (encodeNatLE v).length) (by simp [encodeInstr]; omega)]
        simp only [encodeInstr, List.getElem_append_right (show (encodeOpcode 4 ++ encodeNatLE v).length ≤
          5 + (encodeNatLE v).length by simp)]
        simp)
      st rgD outs hRD hInvD
    refine ⟨20 * W + (12 * W + 1), rg', by omega, by convert hR' using 2; omega, ?_⟩
    convert hInv' using 1; simp [encodeInstr]; omega
  | loadImmC v =>
    have hv_len : (encodeNatLE v).length ≤ N := by
      simp only [encodeInstr, List.length_append, encodeOpcode_length, List.length_singleton] at hpc
      dsimp only [N, unifWidth]; omega
    obtain ⟨rg', hR', hInv'⟩ := exec_instr_loadImm hCap P r .regC v (t + 20 * W) (pcPos + 5)
      (by simp [encodeInstr] at hpc; omega) hv_len hsafe
      (fun k hk => by
        rw [show pcPos + 5 + k = pcPos + (5 + k) by omega, hcode (5 + k) (by simp [encodeInstr]; omega)]
        simp only [encodeInstr, List.append_assoc,
          List.getElem_append_right (show (encodeOpcode 5).length ≤ 5 + k by simp),
          encodeOpcode_length, Nat.add_sub_cancel_left, List.getElem_append_left hk])
      (by
        rw [show pcPos + 5 + (encodeNatLE v).length = pcPos + (5 + (encodeNatLE v).length) by omega,
            hcode (5 + (encodeNatLE v).length) (by simp [encodeInstr]; omega)]
        simp only [encodeInstr, List.getElem_append_right (show (encodeOpcode 5 ++ encodeNatLE v).length ≤
          5 + (encodeNatLE v).length by simp)]
        simp)
      st rgD outs hRD hInvD
    refine ⟨20 * W + (12 * W + 1), rg', by omega, by convert hR' using 2; omega, ?_⟩
    convert hInv' using 1; simp [encodeInstr]; omega
  | readSliceA j =>
    have hRD' : MacroCA.ReadyAt ruleInterprSpec X (t + 20 * W) rgD outs
        (.dispatchOp ⟨match j with | .left => 6 | .self => 7 | .right => 8, by cases j <;> decide⟩) := by
      cases j <;> exact hRD
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_readSliceA hCap P r j (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD' hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr, execInstr] using hInv'⟩
  | swapAB =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨9, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rSwapAB false (by decide) hRD rfl
    simp only [ite_self] at h1
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := r.regB, regB := r.regA }) rgD)] at h1
    refine ⟨22 * W, _, by omega, by convert h1 using 2; omega, ?_⟩
    exact ⟨hInvD.geom, hInvD.pc_eq, hInvD.regB_eq, hInvD.regA_eq, hInvD.regC_eq,
      hInvD.accP_eq, hInvD.accN_eq, hInvD.cond_eq, hInvD.acc_eq⟩
  | addAB =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨10, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rAddAB false (by decide) hRD rfl
    simp only [ite_self] at h1
    have hadd := sweepFoldR_addBin_unif hNW (fun r s => { r with regA := s }) (fun r => r.regA) (fun r => r.regB)
      (fun _ _ => rfl) rgD hInvD.geom.isUnif_eq hInvD.regA_eq.2 hInvD.regB_eq.2
      (interprRStep .rAddAB) (fun _ _ => rfl) (fun r => r.regA) (fun _ _ => rfl)
    set res := sweepFoldR (interprRStep .rAddAB) false rgD
    have hA_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regA else false) = st.regA := by
      simpa [Nat.mod_eq_of_lt (by omega : st.regA < 2 ^ N)] using hInvD.regA_eq.1
    have hB_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regB else false) = st.regB := by
      simpa [Nat.mod_eq_of_lt (by omega : st.regB < 2 ^ N)] using hInvD.regB_eq.1
    have hregA' : RegRepr N (fun i => (res.1 i).regA) (st.regA + st.regB) := by
      refine ⟨?_, hadd.1⟩
      have h2 := hadd.2; rw [hA_val, hB_val] at h2
      rw [Nat.mod_eq_of_lt hsafe]
      cases hc : res.2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
    refine ⟨22 * W, res.1, by omega, by convert h1 using 2; omega, ?_⟩
    have hpres : ∀ i : Fin W, (res.1 i).inp = (rgD i).inp ∧ (res.1 i).isZero = (rgD i).isZero ∧
        (res.1 i).isLast = (rgD i).isLast ∧ (res.1 i).inProg = (rgD i).inProg ∧
        (res.1 i).isParamArea = (rgD i).isParamArea ∧ (res.1 i).isCap = (rgD i).isCap ∧
        (res.1 i).isUnif = (rgD i).isUnif ∧ (res.1 i).isTailN = (rgD i).isTailN ∧
        (res.1 i).isTail2Np1 = (rgD i).isTail2Np1 ∧ (res.1 i).rL = (rgD i).rL ∧
        (res.1 i).rC = (rgD i).rC ∧ (res.1 i).rR = (rgD i).rR ∧ (res.1 i).pc = (rgD i).pc ∧
        (res.1 i).regB = (rgD i).regB ∧ (res.1 i).regC = (rgD i).regC ∧
        (res.1 i).accPos = (rgD i).accPos ∧ (res.1 i).accNeg = (rgD i).accNeg ∧
        (res.1 i).condOk = (rgD i).condOk ∧ (res.1 i).acc = (rgD i).acc := by
      intro i; dsimp only [res, sweepFoldR, interprRStep]
      by_cases hu : (rgD i).isUnif = true <;> simp [hu]
    exact ⟨⟨fun i => (hpres i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres i).2.1.trans (hInvD.geom.isZero_eq i),
            fun i => (hpres i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
            fun i => (hpres i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
            fun i => (hpres i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i), hregA',
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
  | subAB =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨11, by decide⟩) (.execSub 1) (.execSub 2)
      .rSubABToTmp1 false (by decide) hRD rfl
    have hsub := sweepFoldR_subBin_unif hNW (fun r s => { r with tmp1 := s }) (fun r => r.regA) (fun r => r.regB)
      rgD hInvD.geom.isUnif_eq (interprRStep .rSubABToTmp1) (fun _ _ => rfl) (fun r => r.tmp1) (fun _ _ => rfl)
    set res := sweepFoldR (interprRStep .rSubABToTmp1) false rgD
    have hA_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regA else false) = st.regA := by
      simpa [Nat.mod_eq_of_lt hsafe.1] using hInvD.regA_eq.1
    have hB_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regB else false) = st.regB := by
      simpa [Nat.mod_eq_of_lt hsafe.2] using hInvD.regB_eq.1
    have h2 := hsub.2; rw [hA_val, hB_val] at h2
    have hlt_res : natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).tmp1 else false) < 2 ^ N := natVal_lt_two_pow _ _
    have hpres : ∀ i : Fin W, (res.1 i).inp = (rgD i).inp ∧ (res.1 i).isZero = (rgD i).isZero ∧
        (res.1 i).isLast = (rgD i).isLast ∧ (res.1 i).inProg = (rgD i).inProg ∧
        (res.1 i).isParamArea = (rgD i).isParamArea ∧ (res.1 i).isCap = (rgD i).isCap ∧
        (res.1 i).isUnif = (rgD i).isUnif ∧ (res.1 i).isTailN = (rgD i).isTailN ∧
        (res.1 i).isTail2Np1 = (rgD i).isTail2Np1 ∧ (res.1 i).rL = (rgD i).rL ∧
        (res.1 i).rC = (rgD i).rC ∧ (res.1 i).rR = (rgD i).rR ∧ (res.1 i).pc = (rgD i).pc ∧
        (res.1 i).regB = (rgD i).regB ∧ (res.1 i).regC = (rgD i).regC ∧
        (res.1 i).accPos = (rgD i).accPos ∧ (res.1 i).accNeg = (rgD i).accNeg ∧
        (res.1 i).condOk = (rgD i).condOk ∧ (res.1 i).acc = (rgD i).acc := by
      intro i; dsimp only [res, sweepFoldR, interprRStep]
      by_cases hu : (rgD i).isUnif = true <;> simp [hu]
    cases hb : res.2 with
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at h1 h2
      have hge : st.regB ≤ st.regA := by omega
      have hR2 := exec_rStep hW2 X _ res.1 outs (.execSub 1) (.fetchRead 0 0) (.fetchRead 0 0)
        .rCopyTmp1ToRegA false (by decide) h1 rfl
      simp only [ite_self] at hR2
      rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := r.tmp1 && r.isUnif }) res.1)] at hR2
      refine ⟨24 * W, _, by omega, by convert hR2 using 2; omega, ?_⟩
      have hregA' : RegRepr N (fun i => (res.1 i).tmp1 && (res.1 i).isUnif) (st.regA - st.regB) := by
        refine ⟨?_, fun i hi => by rw [(hpres i).2.2.2.2.2.2.1, hInvD.geom.isUnif_eq i]; simp [show ¬ (i.1 < N) by omega]⟩
        rw [Nat.mod_eq_of_lt (by omega : st.regA - st.regB < 2 ^ N)]
        have heq : natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).tmp1 && (res.1 ⟨k, h⟩).isUnif else false) =
            natVal N (fun k => if h : k < W then (res.1 ⟨k, h⟩).tmp1 else false) := by
          unfold natVal; refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          have hkW : k < W := by omega
          simp [hkW, (hpres ⟨k, hkW⟩).2.2.2.2.2.2.1, hInvD.geom.isUnif_eq ⟨k, hkW⟩, hkN]
        rw [heq]; omega
      exact ⟨⟨fun i => (hpres i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres i).2.1.trans (hInvD.geom.isZero_eq i),
              fun i => (hpres i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
              fun i => (hpres i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
              fun i => (hpres i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
              fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i), hregA',
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
    | true =>
      simp only [hb, ite_true] at h1 h2
      have hsub0 : st.regA - st.regB = 0 := by omega
      have hR2 := exec_rStep hW2 X _ res.1 outs (.execSub 2) (.fetchRead 0 0) (.fetchRead 0 0)
        .rClearRegA false (by decide) h1 rfl
      simp only [ite_self] at hR2
      rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regA := false }) res.1)] at hR2
      refine ⟨24 * W, _, by omega, by convert hR2 using 2; omega, ?_⟩
      simp only [execInstr, hsub0]
      exact ⟨⟨fun i => (hpres i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres i).2.1.trans (hInvD.geom.isZero_eq i),
              fun i => (hpres i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
              fun i => (hpres i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
              fun i => (hpres i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
              fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
              fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
             ⟨by simp [natVal], fun _ _ => rfl⟩,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
             by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
             fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
  | mulAB =>
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_mulAB hCap P r (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr, execInstr] using hInv'⟩
  | divAB =>
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_divmod hCap P r false (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr, execInstr] using hInv'⟩
  | modAB =>
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_divmod hCap P r true (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr, execInstr] using hInv'⟩
  | addToAccPos =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨15, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rAddAToAccPos false (by decide) hRD rfl
    simp only [ite_self] at h1
    have hadd := sweepFoldR_addBin_unif hNW (fun r s => { r with accPos := s }) (fun r => r.accPos) (fun r => r.regA)
      (fun _ _ => rfl) rgD hInvD.geom.isUnif_eq hInvD.accP_eq.2 hInvD.regA_eq.2
      (interprRStep .rAddAToAccPos) (fun _ _ => rfl) (fun r => r.accPos) (fun _ _ => rfl)
    set res := sweepFoldR (interprRStep .rAddAToAccPos) false rgD
    have hP_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).accPos else false) = st.accPos := by
      simpa [Nat.mod_eq_of_lt (by omega : st.accPos < 2 ^ N)] using hInvD.accP_eq.1
    have hA_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regA else false) = st.regA := by
      simpa [Nat.mod_eq_of_lt (by omega : st.regA < 2 ^ N)] using hInvD.regA_eq.1
    have haccP' : RegRepr N (fun i => (res.1 i).accPos) (st.accPos + st.regA) := by
      refine ⟨?_, hadd.1⟩
      have h2 := hadd.2; rw [hP_val, hA_val] at h2
      rw [Nat.mod_eq_of_lt hsafe]
      cases hc : res.2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
    refine ⟨22 * W, res.1, by omega, by convert h1 using 2; omega, ?_⟩
    have hpres : ∀ i : Fin W, (res.1 i).inp = (rgD i).inp ∧ (res.1 i).isZero = (rgD i).isZero ∧
        (res.1 i).isLast = (rgD i).isLast ∧ (res.1 i).inProg = (rgD i).inProg ∧
        (res.1 i).isParamArea = (rgD i).isParamArea ∧ (res.1 i).isCap = (rgD i).isCap ∧
        (res.1 i).isUnif = (rgD i).isUnif ∧ (res.1 i).isTailN = (rgD i).isTailN ∧
        (res.1 i).isTail2Np1 = (rgD i).isTail2Np1 ∧ (res.1 i).rL = (rgD i).rL ∧
        (res.1 i).rC = (rgD i).rC ∧ (res.1 i).rR = (rgD i).rR ∧ (res.1 i).pc = (rgD i).pc ∧
        (res.1 i).regA = (rgD i).regA ∧ (res.1 i).regB = (rgD i).regB ∧ (res.1 i).regC = (rgD i).regC ∧
        (res.1 i).accNeg = (rgD i).accNeg ∧ (res.1 i).condOk = (rgD i).condOk ∧ (res.1 i).acc = (rgD i).acc := by
      intro i; dsimp only [res, sweepFoldR, interprRStep]
      by_cases hu : (rgD i).isUnif = true <;> simp [hu]
    exact ⟨⟨fun i => (hpres i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres i).2.1.trans (hInvD.geom.isZero_eq i),
            fun i => (hpres i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
            fun i => (hpres i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
            fun i => (hpres i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regA_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
           haccP',
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
  | addToAccNeg =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨16, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rAddAToAccNeg false (by decide) hRD rfl
    simp only [ite_self] at h1
    have hadd := sweepFoldR_addBin_unif hNW (fun r s => { r with accNeg := s }) (fun r => r.accNeg) (fun r => r.regA)
      (fun _ _ => rfl) rgD hInvD.geom.isUnif_eq hInvD.accN_eq.2 hInvD.regA_eq.2
      (interprRStep .rAddAToAccNeg) (fun _ _ => rfl) (fun r => r.accNeg) (fun _ _ => rfl)
    set res := sweepFoldR (interprRStep .rAddAToAccNeg) false rgD
    have hN_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).accNeg else false) = st.accNeg := by
      simpa [Nat.mod_eq_of_lt (by omega : st.accNeg < 2 ^ N)] using hInvD.accN_eq.1
    have hA_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regA else false) = st.regA := by
      simpa [Nat.mod_eq_of_lt (by omega : st.regA < 2 ^ N)] using hInvD.regA_eq.1
    have haccN' : RegRepr N (fun i => (res.1 i).accNeg) (st.accNeg + st.regA) := by
      refine ⟨?_, hadd.1⟩
      have h2 := hadd.2; rw [hN_val, hA_val] at h2
      rw [Nat.mod_eq_of_lt hsafe]
      cases hc : res.2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
    refine ⟨22 * W, res.1, by omega, by convert h1 using 2; omega, ?_⟩
    have hpres : ∀ i : Fin W, (res.1 i).inp = (rgD i).inp ∧ (res.1 i).isZero = (rgD i).isZero ∧
        (res.1 i).isLast = (rgD i).isLast ∧ (res.1 i).inProg = (rgD i).inProg ∧
        (res.1 i).isParamArea = (rgD i).isParamArea ∧ (res.1 i).isCap = (rgD i).isCap ∧
        (res.1 i).isUnif = (rgD i).isUnif ∧ (res.1 i).isTailN = (rgD i).isTailN ∧
        (res.1 i).isTail2Np1 = (rgD i).isTail2Np1 ∧ (res.1 i).rL = (rgD i).rL ∧
        (res.1 i).rC = (rgD i).rC ∧ (res.1 i).rR = (rgD i).rR ∧ (res.1 i).pc = (rgD i).pc ∧
        (res.1 i).regA = (rgD i).regA ∧ (res.1 i).regB = (rgD i).regB ∧ (res.1 i).regC = (rgD i).regC ∧
        (res.1 i).accPos = (rgD i).accPos ∧ (res.1 i).condOk = (rgD i).condOk ∧ (res.1 i).acc = (rgD i).acc := by
      intro i; dsimp only [res, sweepFoldR, interprRStep]
      by_cases hu : (rgD i).isUnif = true <;> simp [hu]
    exact ⟨⟨fun i => (hpres i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres i).2.1.trans (hInvD.geom.isZero_eq i),
            fun i => (hpres i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
            fun i => (hpres i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
            fun i => (hpres i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
            fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regA_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
           by simpa [fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
           haccN',
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
           fun i => (hpres i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
  | checkLeBound neg =>
    cases neg with
    | false =>
      have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨17, by decide⟩) (.execChkLe false 1) (.execChkLe false 1)
        .rAddAccNegAToTmp1 false (by decide) hRD rfl
      simp only [ite_self] at h1
      have hadd := sweepFoldR_addBin_unif hNW (fun r s => { r with tmp1 := s }) (fun r => r.accNeg) (fun r => r.regA)
        (fun _ _ => rfl) rgD hInvD.geom.isUnif_eq hInvD.accN_eq.2 hInvD.regA_eq.2
        (interprRStep .rAddAccNegAToTmp1) (fun _ _ => rfl) (fun r => r.tmp1) (fun _ _ => rfl)
      set res1 := sweepFoldR (interprRStep .rAddAccNegAToTmp1) false rgD
      have hN_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).accNeg else false) = st.accNeg := by
        simpa [Nat.mod_eq_of_lt (by omega : st.accNeg < 2 ^ N)] using hInvD.accN_eq.1
      have hA_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regA else false) = st.regA := by
        simpa [Nat.mod_eq_of_lt (by omega : st.regA < 2 ^ N)] using hInvD.regA_eq.1
      have htmp1_val : natVal N (fun k => if h : k < W then (res1.1 ⟨k, h⟩).tmp1 else false) = st.accNeg + st.regA := by
        have h2 := hadd.2; rw [hN_val, hA_val] at h2
        cases hc : res1.2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
      have hpres1 : ∀ i : Fin W, (res1.1 i).inp = (rgD i).inp ∧ (res1.1 i).isZero = (rgD i).isZero ∧
          (res1.1 i).isLast = (rgD i).isLast ∧ (res1.1 i).inProg = (rgD i).inProg ∧
          (res1.1 i).isParamArea = (rgD i).isParamArea ∧ (res1.1 i).isCap = (rgD i).isCap ∧
          (res1.1 i).isUnif = (rgD i).isUnif ∧ (res1.1 i).isTailN = (rgD i).isTailN ∧
          (res1.1 i).isTail2Np1 = (rgD i).isTail2Np1 ∧ (res1.1 i).rL = (rgD i).rL ∧
          (res1.1 i).rC = (rgD i).rC ∧ (res1.1 i).rR = (rgD i).rR ∧ (res1.1 i).pc = (rgD i).pc ∧
          (res1.1 i).regA = (rgD i).regA ∧ (res1.1 i).regB = (rgD i).regB ∧ (res1.1 i).regC = (rgD i).regC ∧
          (res1.1 i).accPos = (rgD i).accPos ∧ (res1.1 i).accNeg = (rgD i).accNeg ∧
          (res1.1 i).condOk = (rgD i).condOk ∧ (res1.1 i).acc = (rgD i).acc := by
        intro i; dsimp only [res1, sweepFoldR, interprRStep]
        by_cases hu : (rgD i).isUnif = true <;> simp [hu]
      have hR2 := exec_rStep hW2 X _ res1.1 outs (.execChkLe false 1) (.fetchRead 0 0) (.execChkLe false 2)
        .rCmpAccPosLeTmp1 false (by decide) h1 rfl
      have hrg2_eq : (sweepFoldR (interprRStep .rCmpAccPosLeTmp1) false res1.1).1 = res1.1 := by
        funext i; dsimp only [sweepFoldR, interprRStep]; split_ifs <;> rfl
      have hsub := sweepFoldR_subBin_unif hNW (fun r _ => r) (fun r => r.tmp1) (fun r => r.accPos)
        res1.1 (fun i => (hpres1 i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i))
        (interprRStep .rCmpAccPosLeTmp1) (fun r c => by simp [interprRStep]) (fun _ => false) (fun _ _ => rfl)
      have hbor : (sweepFoldR (interprRStep .rCmpAccPosLeTmp1) false res1.1).2 = decide (st.accNeg + st.regA < st.accPos) := by
        -- Compare carry directly with `subBin_val` on `tmp1 - accPos`!
        let fStd := fun (p : Bool × Bool) (c : Bool) => let (d, c') := subBinStep p c; ((d, false), c')
        let aN : Fin N → Bool := fun j => (res1.1 ⟨j.1, by omega⟩).tmp1
        let bN : Fin N → Bool := fun j => (res1.1 ⟨j.1, by omega⟩).accPos
        have hc_pref : ∀ m ≤ N, sweepCarryR (interprRStep .rCmpAccPosLeTmp1) false res1.1 m =
            sweepCarryR fStd false (fun j => (aN j, bN j)) m :=
          sweepCarryR_congr_prefix _ _ hNW (le_refl N) false res1.1 _ (fun j hj c => by
            simp [interprRStep, (hpres1 ⟨j, by omega⟩).2.2.2.2.2.2.1, hInvD.geom.isUnif_eq ⟨j, by omega⟩, hj, fStd, aN, bN])
        have hc_top : (sweepFoldR (interprRStep .rCmpAccPosLeTmp1) false res1.1).2 =
            (sweepFoldR fStd false (fun j => (aN j, bN j))).2 := by
          change sweepCarryR (interprRStep .rCmpAccPosLeTmp1) false res1.1 W = _
          rw [sweepCarryR_const_above _ hNW false res1.1 (fun i c hi => by
            simp [interprRStep, (hpres1 i).2.2.2.2.2.2.1, hInvD.geom.isUnif_eq i, show ¬ (i.1 < N) by omega]) W hNW (le_refl W)]
          exact hc_pref N (le_refl N)
        have hsb := subBin_val aN bN
        have hA : natVal N (fun k => if h : k < N then aN ⟨k, h⟩ else false) = st.accNeg + st.regA := by
          rw [← htmp1_val]; unfold natVal; refine Finset.sum_congr rfl fun k hk => by
            have hkN : k < N := Finset.mem_range.mp hk; simp [hkN, show k < W by omega, aN]
        have hB : natVal N (fun k => if h : k < N then bN ⟨k, h⟩ else false) = st.accPos := by
          have hP := hInvD.accP_eq.1; rw [Nat.mod_eq_of_lt hsafe.1] at hP; rw [← hP]
          unfold natVal; refine Finset.sum_congr rfl fun k hk => by
            have hkN : k < N := Finset.mem_range.mp hk; have hkW : k < W := by omega
            simp [hkN, hkW, bN, (hpres1 ⟨k, hkW⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hA, hB] at hsb; rw [hc_top]
        have hlt_out : natVal N (fun k => if h : k < N then ((sweepFoldR fStd false (fun j => (aN j, bN j))).1 ⟨k, h⟩).1 else false) < 2 ^ N :=
          natVal_lt_two_pow _ _
        cases hb : (sweepFoldR fStd false (fun j => (aN j, bN j))).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsb
        · symm; exact decide_eq_false (by omega)
        · symm; exact decide_eq_true (by omega)
      rw [hrg2_eq, hbor] at hR2
      by_cases hlt : st.accNeg + st.regA < st.accPos
      · simp only [hlt, decide_true, ite_true] at hR2
        have hR3 := exec_rStep hW2 X _ res1.1 outs (.execChkLe false 2) (.fetchRead 0 0) (.fetchRead 0 0)
          .rClearCond false (by decide) hR2 rfl
        simp only [ite_self] at hR3
        rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with condOk := false }) res1.1)] at hR3
        refine ⟨26 * W, _, by omega, by convert hR3 using 2; omega, ?_⟩
        simp only [execInstr, show ¬ (st.accPos ≤ st.accNeg + st.regA) by omega, decide_false, Bool.and_false]
        exact ⟨⟨fun i => (hpres1 i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres1 i).2.1.trans (hInvD.geom.isZero_eq i),
                fun i => (hpres1 i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres1 i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
                fun i => (hpres1 i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres1 i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regA_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
               fun _ => rfl,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hR2
        refine ⟨24 * W, res1.1, by omega, by convert hR2 using 2; omega, ?_⟩
        simp only [execInstr, show st.accPos ≤ st.accNeg + st.regA by omega, decide_true, Bool.and_true]
        exact ⟨⟨fun i => (hpres1 i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres1 i).2.1.trans (hInvD.geom.isZero_eq i),
                fun i => (hpres1 i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres1 i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
                fun i => (hpres1 i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres1 i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regA_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
    | true =>
      have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨18, by decide⟩) (.execChkLe true 1) (.execChkLe true 1)
        .rAddAccPosAToTmp1 false (by decide) hRD rfl
      simp only [ite_self] at h1
      have hadd := sweepFoldR_addBin_unif hNW (fun r s => { r with tmp1 := s }) (fun r => r.accPos) (fun r => r.regA)
        (fun _ _ => rfl) rgD hInvD.geom.isUnif_eq hInvD.accP_eq.2 hInvD.regA_eq.2
        (interprRStep .rAddAccPosAToTmp1) (fun _ _ => rfl) (fun r => r.tmp1) (fun _ _ => rfl)
      set res1 := sweepFoldR (interprRStep .rAddAccPosAToTmp1) false rgD
      have hP_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).accPos else false) = st.accPos := by
        simpa [Nat.mod_eq_of_lt (by omega : st.accPos < 2 ^ N)] using hInvD.accP_eq.1
      have hA_val : natVal N (fun k => if h : k < W then (rgD ⟨k, h⟩).regA else false) = st.regA := by
        simpa [Nat.mod_eq_of_lt (by omega : st.regA < 2 ^ N)] using hInvD.regA_eq.1
      have htmp1_val : natVal N (fun k => if h : k < W then (res1.1 ⟨k, h⟩).tmp1 else false) = st.accPos + st.regA := by
        have h2 := hadd.2; rw [hP_val, hA_val] at h2
        cases hc : res1.2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
      have hpres1 : ∀ i : Fin W, (res1.1 i).inp = (rgD i).inp ∧ (res1.1 i).isZero = (rgD i).isZero ∧
          (res1.1 i).isLast = (rgD i).isLast ∧ (res1.1 i).inProg = (rgD i).inProg ∧
          (res1.1 i).isParamArea = (rgD i).isParamArea ∧ (res1.1 i).isCap = (rgD i).isCap ∧
          (res1.1 i).isUnif = (rgD i).isUnif ∧ (res1.1 i).isTailN = (rgD i).isTailN ∧
          (res1.1 i).isTail2Np1 = (rgD i).isTail2Np1 ∧ (res1.1 i).rL = (rgD i).rL ∧
          (res1.1 i).rC = (rgD i).rC ∧ (res1.1 i).rR = (rgD i).rR ∧ (res1.1 i).pc = (rgD i).pc ∧
          (res1.1 i).regA = (rgD i).regA ∧ (res1.1 i).regB = (rgD i).regB ∧ (res1.1 i).regC = (rgD i).regC ∧
          (res1.1 i).accPos = (rgD i).accPos ∧ (res1.1 i).accNeg = (rgD i).accNeg ∧
          (res1.1 i).condOk = (rgD i).condOk ∧ (res1.1 i).acc = (rgD i).acc := by
        intro i; dsimp only [res1, sweepFoldR, interprRStep]
        by_cases hu : (rgD i).isUnif = true <;> simp [hu]
      have hR2 := exec_rStep hW2 X _ res1.1 outs (.execChkLe true 1) (.fetchRead 0 0) (.execChkLe true 2)
        .rCmpTmp1LeAccNeg false (by decide) h1 rfl
      have hrg2_eq : (sweepFoldR (interprRStep .rCmpTmp1LeAccNeg) false res1.1).1 = res1.1 := by
        funext i; dsimp only [sweepFoldR, interprRStep]; split_ifs <;> rfl
      have hbor : (sweepFoldR (interprRStep .rCmpTmp1LeAccNeg) false res1.1).2 = decide (st.accNeg < st.accPos + st.regA) := by
        let fStd := fun (p : Bool × Bool) (c : Bool) => let (d, c') := subBinStep p c; ((d, false), c')
        let aN : Fin N → Bool := fun j => (res1.1 ⟨j.1, by omega⟩).accNeg
        let bN : Fin N → Bool := fun j => (res1.1 ⟨j.1, by omega⟩).tmp1
        have hc_pref : ∀ m ≤ N, sweepCarryR (interprRStep .rCmpTmp1LeAccNeg) false res1.1 m =
            sweepCarryR fStd false (fun j => (aN j, bN j)) m :=
          sweepCarryR_congr_prefix _ _ hNW (le_refl N) false res1.1 _ (fun j hj c => by
            simp [interprRStep, (hpres1 ⟨j, by omega⟩).2.2.2.2.2.2.1, hInvD.geom.isUnif_eq ⟨j, by omega⟩, hj, fStd, aN, bN])
        have hc_top : (sweepFoldR (interprRStep .rCmpTmp1LeAccNeg) false res1.1).2 =
            (sweepFoldR fStd false (fun j => (aN j, bN j))).2 := by
          change sweepCarryR (interprRStep .rCmpTmp1LeAccNeg) false res1.1 W = _
          rw [sweepCarryR_const_above _ hNW false res1.1 (fun i c hi => by
            simp [interprRStep, (hpres1 i).2.2.2.2.2.2.1, hInvD.geom.isUnif_eq i, show ¬ (i.1 < N) by omega]) W hNW (le_refl W)]
          exact hc_pref N (le_refl N)
        have hsb := subBin_val aN bN
        have hA : natVal N (fun k => if h : k < N then aN ⟨k, h⟩ else false) = st.accNeg := by
          have hN' := hInvD.accN_eq.1; rw [Nat.mod_eq_of_lt hsafe.2] at hN'; rw [← hN']
          unfold natVal; refine Finset.sum_congr rfl fun k hk => by
            have hkN : k < N := Finset.mem_range.mp hk; have hkW : k < W := by omega
            simp [hkN, hkW, aN, (hpres1 ⟨k, hkW⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hB : natVal N (fun k => if h : k < N then bN ⟨k, h⟩ else false) = st.accPos + st.regA := by
          rw [← htmp1_val]; unfold natVal; refine Finset.sum_congr rfl fun k hk => by
            have hkN : k < N := Finset.mem_range.mp hk; simp [hkN, show k < W by omega, bN]
        rw [hA, hB] at hsb; rw [hc_top]
        have hlt_out : natVal N (fun k => if h : k < N then ((sweepFoldR fStd false (fun j => (aN j, bN j))).1 ⟨k, h⟩).1 else false) < 2 ^ N :=
          natVal_lt_two_pow _ _
        cases hb : (sweepFoldR fStd false (fun j => (aN j, bN j))).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsb
        · symm; exact decide_eq_false (by omega)
        · symm; exact decide_eq_true (by omega)
      rw [hrg2_eq, hbor] at hR2
      by_cases hlt : st.accNeg < st.accPos + st.regA
      · simp only [hlt, decide_true, ite_true] at hR2
        have hR3 := exec_rStep hW2 X _ res1.1 outs (.execChkLe true 2) (.fetchRead 0 0) (.fetchRead 0 0)
          .rClearCond false (by decide) hR2 rfl
        simp only [ite_self] at hR3
        rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with condOk := false }) res1.1)] at hR3
        refine ⟨26 * W, _, by omega, by convert hR3 using 2; omega, ?_⟩
        simp only [execInstr, show ¬ (st.accPos + st.regA ≤ st.accNeg) by omega, decide_false, Bool.and_false]
        exact ⟨⟨fun i => (hpres1 i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres1 i).2.1.trans (hInvD.geom.isZero_eq i),
                fun i => (hpres1 i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres1 i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
                fun i => (hpres1 i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres1 i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regA_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
               fun _ => rfl,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hR2
        refine ⟨24 * W, res1.1, by omega, by convert hR2 using 2; omega, ?_⟩
        simp only [execInstr, show st.accPos + st.regA ≤ st.accNeg by omega, decide_true, Bool.and_true]
        exact ⟨⟨fun i => (hpres1 i).1.trans (hInvD.geom.inp_eq i), fun i => (hpres1 i).2.1.trans (hInvD.geom.isZero_eq i),
                fun i => (hpres1 i).2.2.1.trans (hInvD.geom.isLast_eq i), fun i => (hpres1 i).2.2.2.1.trans (hInvD.geom.inProg_eq i),
                fun i => (hpres1 i).2.2.2.2.1.trans (hInvD.geom.isParamArea_eq i), fun i => (hpres1 i).2.2.2.2.2.1.trans (hInvD.geom.isCap_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.1.trans (hInvD.geom.isUnif_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.1.trans (hInvD.geom.isTailN_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.1.trans (hInvD.geom.isTail2Np1_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rL_eq i),
                fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rC_eq i), fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.geom.rR_eq i)⟩,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.pc_eq i),
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regA_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regB_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.regC_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accP_eq,
               by simpa [fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hInvD.accN_eq,
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hInvD.cond_eq i),
               fun i => (hpres1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hInvD.acc_eq i)⟩
  | lookupParam =>
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_lookupParam hCap P r (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr, execInstr] using hInv'⟩
  | lookupMyRules =>
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_lookupMyRules hCap P r (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr, execInstr] using hInv'⟩
  | writeSliceIfCond =>
    obtain ⟨dt, rg', hdt, hR', hInv'⟩ := exec_instr_writeSlice hCap P r (t + 20 * W) (pcPos + 5) st hsafe rgD outs hRD hInvD
    exact ⟨20 * W + dt, rg', by omega, by convert hR' using 2; omega, by simpa [encodeInstr] using hInv'⟩
  | copyAccPosToB =>
    have h1 := exec_rStep hW2 X (t + 20 * W) rgD outs (.dispatchOp ⟨22, by decide⟩) (.fetchRead 0 0) (.fetchRead 0 0)
      .rCopyAccPosToB false (by decide) hRD rfl
    simp only [ite_self] at h1
    rw [congrArg Prod.fst (sweepFoldR_pointwise (fun r => { r with regB := r.accPos }) rgD)] at h1
    refine ⟨22 * W, _, by omega, by convert h1 using 2; omega, ?_⟩
    exact ⟨hInvD.geom, hInvD.pc_eq, hInvD.regA_eq, hInvD.accP_eq, hInvD.regC_eq,
      hInvD.accP_eq, hInvD.accN_eq, hInvD.cond_eq, hInvD.acc_eq⟩

/-- Execute an arbitrary `ProgSafe` instruction sequence `prog` (`≤ 102 * prog.length * W` ticks)! -/
theorem exec_prog_correct {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (prog : List Instr) :
    ∀ (t pcPos : ℕ) (st : VMState Cap)
      (regs : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg)
      (outs : Fin ((encodeProgram P).length + 3 * Cap) → StdSym),
      ProgSafe (unifWidth P Cap) P.env r st prog →
      pcPos + (prog.flatMap encodeInstr).length ≤ (encodeRaw P).length →
      (∀ k < (prog.flatMap encodeInstr).length,
        (encodeProgram P).getD (pcPos + k) .star = (prog.flatMap encodeInstr)[k]'(by omega)) →
      MacroCA.ReadyAt ruleInterprSpec (interprInput P r) t regs outs (.fetchRead 0 0) →
      VMInv P r pcPos st regs →
      ∃ (dt : ℕ) (regs' : Fin ((encodeProgram P).length + 3 * Cap) → InterprReg),
        dt ≤ 102 * prog.length * ((encodeProgram P).length + 3 * Cap) ∧
        MacroCA.ReadyAt ruleInterprSpec (interprInput P r) (t + dt) regs' outs (.fetchRead 0 0) ∧
        VMInv P r (pcPos + (prog.flatMap encodeInstr).length) (execProg P.env r st prog) regs' := by
  induction prog with
  | nil =>
    intro t pcPos st regs outs _ _ _ hR hInv
    exact ⟨0, regs, by simp, by simpa using hR, by simpa using hInv⟩
  | cons ins rest ih =>
    intro t pcPos st regs outs hsafe hpc hcode hR hInv
    simp only [List.flatMap_cons, List.length_append] at hpc hcode ⊢
    obtain ⟨dt1, rg1, hdt1, hR1, hInv1⟩ := exec_instr_correct hCap P r ins t pcPos st hsafe.1 (by omega)
      (fun k hk => by
        rw [hcode k (by omega), List.getElem_append_left hk])
      regs outs hR hInv
    obtain ⟨dt2, rg2, hdt2, hR2, hInv2⟩ := ih (t + dt1) (pcPos + (encodeInstr ins).length)
      (execInstr P.env r st ins) rg1 outs hsafe.2 (by omega)
      (fun k hk => by
        rw [show pcPos + (encodeInstr ins).length + k = pcPos + ((encodeInstr ins).length + k) by omega,
            hcode ((encodeInstr ins).length + k) (by omega),
            List.getElem_append_right (by omega)]
        congr 1; omega)
      hR1 hInv1
    refine ⟨dt1 + dt2, rg2, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · convert hR2 using 2; omega
    · convert hInv2 using 1; omega

/-! ## Section 6: Headline Theorems — `ruleInterprMedium_correct`, `theorem_9_2`, `theorem_9_2_stmt`, `theorem_9_2_computesWithBounds`, `theorem_9_3_eval_bridge` -/

/-- **Concrete Rule-Interpreter Exactness (`ruleInterprMedium_correct`):**
On `X = interprInput P r = encodeProgram P ++ encodeBits rL ++ encodeBits rC ++ encodeBits rR`
with space `s = (encodeProgram P).length + 3 * Cap + 1`, `ruleInterprMedium` halts with
output prefix `encodeBits (P.eval r)` within time `100 * ((encodeProgram P).length + 1) * s`! -/
theorem ruleInterprMedium_correct {Cap : ℕ} (hCap : 1 ≤ Cap) (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    let L := (encodeProgram P).length
    let s := L + 3 * Cap + 1
    let T := 100 * (L + 1) * s
    ∃ w : List StdSym,
      ruleInterprMedium.compResult (interprInput P r) s T = some w ∧
      w.take Cap = encodeBits (P.eval r) := by
  intro L s T
  set W := L + 3 * Cap
  set X := interprInput P r
  have hL := encodeProgram_length P
  have hW2 : 2 ≤ W := by omega
  have hW_eq : s - 1 = W := by omega
  -- 1. Boot (`74 * W + 6` ticks)
  obtain ⟨rgBoot, hRBoot, hInvBoot⟩ := boot_setup_correct hCap P r
  set stInit : VMState Cap :=
    { regA := 0, regB := 0, regC := 0, accPos := 0, accNeg := 0, condOk := false, acc := r.2.1 }
  -- 2. Execute `compileProgram P` (`≤ 102 * (compileProgram P).length * W` ticks)
  have hprog_pc : paramBodyLen P + 2 + ((compileProgram P).flatMap encodeInstr).length + 5 = (encodeRaw P).length := by
    unfold encodeRaw encodeParams paramBodyLen
    simp only [List.length_append, List.length_cons, List.length_nil, encodeOpcode_length]; omega
  have hprog_code : ∀ k < ((compileProgram P).flatMap encodeInstr).length,
      (encodeProgram P).getD (paramBodyLen P + 2 + k) .star = ((compileProgram P).flatMap encodeInstr)[k]'(by omega) := by
    intro k hk
    rw [encodeProgram_getElem_of_lt_raw P (by omega)]
    unfold encodeRaw
    have hlen_p : (encodeParams P.params).length = paramBodyLen P + 2 := by
      unfold encodeParams paramBodyLen; simp
    rw [List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (by omega),
        show paramBodyLen P + 2 + k - (encodeParams P.params).length = k by omega,
        List.getElem?_append_left hk, List.getElem?_eq_getElem hk]; rfl
  obtain ⟨dtP, rgProg, hdtP, hRProg, hInvProg⟩ := exec_prog_correct hCap P r (compileProgram P)
    (74 * W + 6) (paramBodyLen P + 2) stInit rgBoot (fun _ => .star)
    (compileProgram_safe P r stInit) (by omega) hprog_code hRBoot hInvBoot
  -- 3. Fetch `HALT` opcode (`00000`, `20 * W` ticks)
  set pcHalt := paramBodyLen P + 2 + ((compileProgram P).flatMap encodeInstr).length
  have hhalt_bits : ∀ k < 5, (encodeProgram P).getD (pcHalt + k) .star = boolToSym (Nat.testBit 0 k) := by
    intro k hk
    rw [encodeProgram_getElem_of_lt_raw P (by omega)]
    unfold encodeRaw
    have hlen_pre : (encodeParams P.params ++ (compileProgram P).flatMap encodeInstr).length = pcHalt := by
      unfold encodeParams paramBodyLen at *; simp [pcHalt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show pcHalt + k - (encodeParams P.params ++ (compileProgram P).flatMap encodeInstr).length = k by omega,
        List.getElem?_eq_getElem (by simp [hk])]
    simp [encodeOpcode, hk]
  obtain ⟨rgHalt, hRHalt, hInvHalt⟩ := exec_fetch_opcode_correct hCap P r (74 * W + 6 + dtP) pcHalt 0
    (by decide) (by omega) hhalt_bits (execProg P.env r stInit (compileProgram P)) rgProg (fun _ => .star)
    hRProg hInvProg
  -- 4. Execute `rCommitOut` (`2 * W` ticks) → writes `boolToSym (rgHalt i).acc` into `outs`!
  have hRCommit := MacroCA.exec_sweepR ruleInterprSpec hW2 X (74 * W + 6 + dtP + 20 * W) rgHalt
    (fun _ => .star) (.dispatchOp ⟨0, by decide⟩) .rCommitOut false .halt .halt hRHalt rfl
  simp only [ite_self] at hRCommit
  have hrgC_eq : (sweepFoldR (interprRStep .rCommitOut) false rgHalt).1 = rgHalt := funext fun _ => rfl
  rw [hrgC_eq] at hRCommit
  have houts_fn : (fun i : Fin W => MacroCA.writeOutMono ruleInterprSpec .star (rgHalt i) (ruleInterprSpec.rWritesOut .rCommitOut)) =
      fun i : Fin W => boolToSym (rgHalt i).acc := by
    funext i; dsimp only [MacroCA.writeOutMono, ruleInterprSpec]
    simp only [decide_true, ite_true, beq_self_eq_true]
  rw [houts_fn] at hRCommit
  -- 5. Extract `compResult` at time `tDone ≤ T` and extend to `T` via `compResult_stable`!
  set tDone := 74 * W + 6 + dtP + 20 * W + 2 * W
  have hcomp_done := MacroCA.compResult_of_ready ruleInterprSpec X tDone rgHalt (fun i => (rgHalt i).acc) .halt
    hRCommit
  have hcomp_s : ruleInterprMedium.compResult X s tDone = some (List.ofFn fun i : Fin W => boolToSym (rgHalt i).acc) := by
    simpa [ruleInterprMedium, s, W] using hcomp_done
  have hdtP_le : dtP ≤ 21 * (encodeRaw P).length * W := by
    have h5 := compileProgram_length_le_raw P
    have h1 : 5 * dtP ≤ 102 * (5 * (compileProgram P).length) * W := by nlinarith
    have h2 : 102 * (5 * (compileProgram P).length) * W ≤ 102 * (encodeRaw P).length * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left 102 h5)
    omega
  have htDone_le : tDone ≤ T := by
    have hWs : W ≤ s := by omega
    have h1 : tDone ≤ (97 + 21 * (encodeRaw P).length) * W := by
      dsimp only [tDone]; have : 6 ≤ W := by omega; omega
    have h2 : 97 + 21 * (encodeRaw P).length ≤ 100 * (L + 1) := by omega
    have h3 : (97 + 21 * (encodeRaw P).length) * W ≤ 100 * (L + 1) * s := Nat.mul_le_mul h2 hWs
    exact le_trans h1 h3
  have hcomp_T := ruleInterprMedium.compResult_stable hcomp_s htDone_le
  refine ⟨List.ofFn fun i : Fin W => boolToSym (rgHalt i).acc, hcomp_T, ?_⟩
  -- Verify `(List.ofFn outsFinal).take Cap = encodeBits (P.eval r)`!
  have hacc_eval : (execProg P.env r stInit (compileProgram P)).acc = P.eval r :=
    compileProgram_correct P r stInit rfl
  apply List.ext_getElem
  · simp [encodeBits, show Cap ≤ W by omega]
  · intro i h1 h2
    have hiC : i < Cap := by simpa [encodeBits] using h2
    have hiW : i < W := by omega
    simp only [List.getElem_take, List.getElem_ofFn, encodeBits]
    rw [hInvHalt.acc_eq ⟨i, hiW⟩, dif_pos hiC, hacc_eval]

/-- **Theorem 9.2 (Rule-Language Interpreter on any Efficiently Universal Medium, Gács §9.2, p. 89):**
For EVERY efficiently universal computing medium `Univ` over finite alphabet `U`, there exist a
fixed interpreter program `Interpr : List StdSym` and constant `interpr_coe ≥ 1` such that for
every rule-language program `P : RuleProgram` (covering all 11 `LinTimeOp`s, linear conditions,
`Param` tables, `Write`, and self-referential `My-rules`), every cell capacity `Cap ≥ 1`, and
every neighbor triple `r = (rL, rC, rR)`:
- space `s' ≤ interpr_coe * (|P_enc| + Cap + 1)`,
- time `t' = interpr_coe * (|P_enc| + 1)^2 * Cap`,
`Univ` evaluates `P` on `Interpr ++ interprInput P r` and outputs `encodeBits (P.eval r)` in
the first `Cap` cells! -/
theorem theorem_9_2 {U : Type*} [Fintype U] (Univ : ComputingMedium U)
    (hUniv : EfficientlyUniversal Univ) :
    ∃ (Interpr : List StdSym) (interpr_coe : ℕ), 1 ≤ interpr_coe ∧
      ∀ (P : RuleProgram) {Cap : ℕ} (_hCap : 1 ≤ Cap)
        (r : BitString Cap × BitString Cap × BitString Cap),
        let L := (encodeProgram P).length
        ∃ s' ≤ interpr_coe * (L + Cap + 1),
          ∃ w' : List StdSym,
            Univ.compResult (Interpr ++ interprInput P r) s' (interpr_coe * (L + 1) ^ 2 * Cap) = some w' ∧
            w'.take Cap = encodeBits (P.eval r) := by
  obtain ⟨prog, c, d, hc, hd, hsim⟩ := hUniv (MacroCell ruleInterprSpec) ruleInterprMedium
  refine ⟨prog, max (4 * c) (404 * d), by omega, ?_⟩
  intro P Cap hCap r
  set L := (encodeProgram P).length
  set s := L + 3 * Cap + 1
  set T := 100 * (L + 1) * s
  have hL := encodeProgram_length P
  obtain ⟨w, hw_res, hw_take⟩ := ruleInterprMedium_correct hCap P r
  have hs2 : 2 ≤ s := by omega
  have hXlen : (interprInput P r).length ≤ s - 1 := by
    rw [interprInput_length P r]; omega
  obtain ⟨w', hw'_res, hw'_take⟩ := hsim (interprInput P r) s T w hs2 hXlen
    (interprInput_no_hash P r) hw_res
  set coe := max (4 * c) (404 * d)
  have hs'_le : c * s ≤ coe * (L + Cap + 1) := by
    have h1 : s ≤ 4 * (L + Cap + 1) := by omega
    have h2 : c * s ≤ c * (4 * (L + Cap + 1)) := Nat.mul_le_mul_left c h1
    have h3 : 4 * c ≤ coe := le_max_left _ _
    have h4 : c * (4 * (L + Cap + 1)) = (4 * c) * (L + Cap + 1) := by ring
    nlinarith
  have ht'_le : d * (s + T) ≤ coe * (L + 1) ^ 2 * Cap := by
    have hs_le : s ≤ 4 * (L + 1) * Cap := by
      have : L + 3 * Cap + 1 ≤ (L + 1) * Cap + 3 * (L + 1) * Cap := by nlinarith
      nlinarith
    have hst_le : s + T ≤ 404 * (L + 1) ^ 2 * Cap := by
      have h1 : s + T = (100 * (L + 1) + 1) * s := by dsimp only [T]; ring
      have h2 : 100 * (L + 1) + 1 ≤ 101 * (L + 1) := by omega
      have h3 : (100 * (L + 1) + 1) * s ≤ (101 * (L + 1)) * (4 * (L + 1) * Cap) :=
        Nat.mul_le_mul h2 hs_le
      have h4 : (101 * (L + 1)) * (4 * (L + 1) * Cap) = 404 * (L + 1) ^ 2 * Cap := by ring
      omega
    have h5 : d * (s + T) ≤ d * (404 * (L + 1) ^ 2 * Cap) := Nat.mul_le_mul_left d hst_le
    have h6 : 404 * d ≤ coe := le_max_right _ _
    have h7 : d * (404 * (L + 1) ^ 2 * Cap) = (404 * d) * ((L + 1) ^ 2 * Cap) := by ring
    have h8 : coe * (L + 1) ^ 2 * Cap = coe * ((L + 1) ^ 2 * Cap) := by ring
    nlinarith
  have hw'_stab := Univ.compResult_stable hw'_res ht'_le
  refine ⟨c * s, hs'_le, w', hw'_stab, ?_⟩
  have hCap_le : Cap ≤ s - 1 := by omega
  calc w'.take Cap = (w'.take (s - 1)).take Cap := by rw [List.take_take, Nat.min_eq_left hCap_le]
    _ = w.take Cap := by rw [hw'_take]
    _ = encodeBits (P.eval r) := hw_take

/-- **Structured `RuleStmt` Corollary (`theorem_9_2_stmt`):**
Directly evaluates any structured `RuleStmt` (`guard`, `ite`, `par`, `seqAge`, `cfor`, `pfor`,
`writeRun`, `writeParam`, `writeMyRules`) via `RuleStmt.desugar_equiv` on any efficiently
universal medium `Univ`! -/
theorem theorem_9_2_stmt {U : Type*} [Fintype U] (Univ : ComputingMedium U)
    (hUniv : EfficientlyUniversal Univ) :
    ∃ (Interpr : List StdSym) (interpr_coe : ℕ), 1 ≤ interpr_coe ∧
      ∀ (params : List (List ℕ)) (stmt : RuleStmt) {Cap : ℕ} (_hCap : 1 ≤ Cap)
        (r : BitString Cap × BitString Cap × BitString Cap),
        let P := RuleProgram.ofStmt params stmt
        let L := (encodeProgram P).length
        ∃ s' ≤ interpr_coe * (L + Cap + 1),
          ∃ w' : List StdSym,
            Univ.compResult (Interpr ++ interprInput P r) s' (interpr_coe * (L + 1) ^ 2 * Cap) = some w' ∧
            w'.take Cap = encodeBits (stmt.eval P.env r r.2.1) := by
  obtain ⟨Interpr, coe, hcoe, h92⟩ := theorem_9_2 Univ hUniv
  refine ⟨Interpr, coe, hcoe, fun params stmt Cap hCap r => ?_⟩
  obtain ⟨s', hs', w', hw'_res, hw'_take⟩ := h92 (RuleProgram.ofStmt params stmt) hCap r
  rw [RuleProgram.eval_ofStmt] at hw'_take
  exact ⟨s', hs', w', hw'_res, hw'_take⟩

/-- **Definition 9.3 (`ComputesWithBounds`) Form of Theorem 9.2:**
For any fixed `P : RuleProgram` and `Cap ≥ 1`, `Interpr ++ encodeProgram P` computes
`encodeBits (P.eval r)` on `Univ` over the encoded triple domain `E` within `ComputesWithBounds`! -/
theorem theorem_9_2_computesWithBounds {U : Type*} [Fintype U] (Univ : ComputingMedium U)
    (hUniv : EfficientlyUniversal Univ) :
    ∃ (Interpr : List StdSym) (interpr_coe : ℕ), 1 ≤ interpr_coe ∧
      ∀ (P : RuleProgram) {Cap : ℕ} (_hCap : 1 ≤ Cap),
        let L := (encodeProgram P).length
        ∃ s_const ≤ interpr_coe * (L + Cap + 1),
          ComputesWithBounds Univ (Interpr ++ encodeProgram P)
            (E := { X : List StdSym | ∃ r : BitString Cap × BitString Cap × BitString Cap,
              X = encodeBits r.1 ++ encodeBits r.2.1 ++ encodeBits r.2.2 })
            (fun X =>
              if h : ∃ r : BitString Cap × BitString Cap × BitString Cap,
                  X = encodeBits r.1 ++ encodeBits r.2.1 ++ encodeBits r.2.2
              then encodeBits (P.eval (Classical.choose h)) else [])
            (fun _ => s_const)
            (fun _ => interpr_coe * (L + 1) ^ 2 * Cap) := by
  obtain ⟨prog, c, d, hc, hd, hsim⟩ := hUniv (MacroCell ruleInterprSpec) ruleInterprMedium
  set coe := max (4 * c) (404 * d)
  refine ⟨prog, coe, by omega, fun P Cap hCap => ?_⟩
  set L := (encodeProgram P).length
  set s := L + 3 * Cap + 1
  set T := 100 * (L + 1) * s
  have hs'_le : c * s ≤ coe * (L + Cap + 1) := by
    have h1 : s ≤ 4 * (L + Cap + 1) := by omega
    have h2 : c * s ≤ c * (4 * (L + Cap + 1)) := Nat.mul_le_mul_left c h1
    have h3 : 4 * c ≤ coe := le_max_left _ _
    have h4 : c * (4 * (L + Cap + 1)) = (4 * c) * (L + Cap + 1) := by ring
    nlinarith
  refine ⟨c * s, hs'_le, fun X hX => ?_⟩
  simp only [Set.mem_setOf_eq] at hX
  set r := Classical.choose hX
  have hr : X = encodeBits r.1 ++ encodeBits r.2.1 ++ encodeBits r.2.2 := Classical.choose_spec hX
  have hL := encodeProgram_length P
  obtain ⟨w, hw_res, hw_take⟩ := ruleInterprMedium_correct hCap P r
  have hs2 : 2 ≤ s := by omega
  have hXlen : (interprInput P r).length ≤ s - 1 := by rw [interprInput_length P r]; omega
  obtain ⟨w', hw'_res, hw'_take⟩ := hsim (interprInput P r) s T w hs2 hXlen
    (interprInput_no_hash P r) hw_res
  have ht'_le : d * (s + T) ≤ coe * (L + 1) ^ 2 * Cap := by
    have hs_le : s ≤ 4 * (L + 1) * Cap := by
      have : L + 3 * Cap + 1 ≤ (L + 1) * Cap + 3 * (L + 1) * Cap := by nlinarith
      nlinarith
    have hst_le : s + T ≤ 404 * (L + 1) ^ 2 * Cap := by
      have h1 : s + T = (100 * (L + 1) + 1) * s := by dsimp only [T]; ring
      have h2 : 100 * (L + 1) + 1 ≤ 101 * (L + 1) := by omega
      have h3 : (100 * (L + 1) + 1) * s ≤ (101 * (L + 1)) * (4 * (L + 1) * Cap) :=
        Nat.mul_le_mul h2 hs_le
      have h4 : (101 * (L + 1)) * (4 * (L + 1) * Cap) = 404 * (L + 1) ^ 2 * Cap := by ring
      omega
    have h5 : d * (s + T) ≤ d * (404 * (L + 1) ^ 2 * Cap) := Nat.mul_le_mul_left d hst_le
    have h6 : 404 * d ≤ coe := le_max_right _ _
    have h7 : d * (404 * (L + 1) ^ 2 * Cap) = (404 * d) * ((L + 1) ^ 2 * Cap) := by ring
    have h8 : coe * (L + 1) ^ 2 * Cap = coe * ((L + 1) ^ 2 * Cap) := by ring
    nlinarith
  have hw'_stab := Univ.compResult_stable hw'_res ht'_le
  have hcat : prog ++ encodeProgram P ++ X = prog ++ interprInput P r := by
    rw [hr]; unfold interprInput; simp [List.append_assoc]
  refine ⟨w', by rwa [hcat], ?_⟩
  simp only [hX, dite_true, encodeBits_length]
  have hCap_le : Cap ≤ s - 1 := by omega
  calc w'.take Cap = (w'.take (s - 1)).take Cap := by rw [List.take_take, Nat.min_eq_left hCap_le]
    _ = w.take Cap := by rw [hw'_take]
    _ = encodeBits (P.eval r) := hw_take

/-- **Theorem 9.3 Evaluation Bridge (`theorem_9_3_eval_bridge`):**
Directly discharges the `hUniv_eval` hypothesis of `BasicSim.theorem_9_3_sim` using our concrete
finite-alphabet radius-1 `ruleInterprMedium` at the EXACT `sCpt = progP.length + 3 * Cap₂ + 1`
layout required by `BasicSim`, for ANY bit-encoded CA transition function `Tr₂` specified by a
`RuleProgram P`! -/
theorem theorem_9_3_eval_bridge {Cap₂ : ℕ} (hCap : 1 ≤ Cap₂) (P : RuleProgram)
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hTr₂ : ∀ (rL rC rR : BitString Cap₂),
      Tr₂ (fun i => boolToSym (rL i), fun i => boolToSym (rC i), fun i => boolToSym (rR i)) =
        fun i => boolToSym (P.eval (rL, rC, rR) i)) :
    let progP := encodeProgram P
    let sCpt := progP.length + 3 * Cap₂ + 1
    let T_eval := 100 * (progP.length + 1) * sCpt
    ∀ (rL rC rR : BitString Cap₂),
      let inp := progP ++ stateToList (fun i => boolToSym (rL i)) ++
        stateToList (fun i => boolToSym (rC i)) ++ stateToList (fun i => boolToSym (rR i))
      ∃ w' : List StdSym,
        ruleInterprMedium.compResult inp sCpt T_eval = some w' ∧
        w'.take Cap₂ =
          stateToList (Tr₂ (fun i => boolToSym (rL i), fun i => boolToSym (rC i), fun i => boolToSym (rR i))) := by
  intro progP sCpt T_eval rL rC rR
  obtain ⟨w, hw_res, hw_take⟩ := ruleInterprMedium_correct hCap P (rL, rC, rR)
  have hst : ∀ v : BitString Cap₂, stateToList (fun i => boolToSym (v i)) = encodeBits v :=
    fun _ => rfl
  refine ⟨w, ?_, ?_⟩
  · simpa [progP, sCpt, T_eval, hst, interprInput] using hw_res
  · rw [hTr₂ rL rC rR, hst]; exact hw_take

end Gacs.Sec09.Interpreter


