import Gacs.Sec09.RuleSyntax
import Gacs.Sec09.Interp.MacroCA

/-!
# Theorem 9.2 Bytecode Compiler & Bounded CA Helpers

Compiles any `RuleProgram` (parameter tables `params : List (List ℕ)` plus `rules : List ElemRule`,
with self-referential `My-rules := (encodeProgram P).map symToNat`) into a `#`-free `StdSym`
bytecode string `encodeProgram P` of length `L = 6 * (encodeRaw P).length + 19`:

1. **`encodeNatLE` & `encodeProgram`**: `#`-free self-delimiting bytecode with rightmost `.star`
   uniquely at `L - 1`, `W - L = 3 * Cap`, and `W - 4 = 3 * N_unif` (both exact multiples of 3!).
2. **Flat Register-Machine VM (`Instr`, `VMState`, `compileProgram`)**:
   Compiles `RuleProgram` to a flat 21-opcode instruction stream (5-bit fixed opcodes + optional
   `.star`-terminated little-endian binary immediates), proving **`compileProgram_correct`**
   (exact equivalence with `RuleProgram.eval`) AND **`compileProgram_valid`** (all intermediate
   operands strictly `< 2 ^ N_unif` with zero overflow!).
3. **Self-Terminating Conveyor (`BounceConvCell`) & Budget-Bounded Shift (`BoundedBjShiftCell`)**:
   - `bounceConv_exact` / `bounceConvR_exact`: `conveyor` / `conveyorR` terminating at `2 * W`.
   - `boundedBjShift_exact`: `bjShift` capped by unary budget `B ≤ W`, terminating at exact tick
     `2 * min N B + 2 * W ≤ 4 * W` for arbitrary `N : ℕ`!
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04
open Gacs.Sec09

/-! ## Section 1: `RuleProgram`, `encodeNatLE`, and Flat VM Instructions -/

/-- Canonical numeric code of `StdSym` for `My-rules` (Definition 9.14). -/
def symToNat : StdSym → ℕ
  | .zero => 0
  | .one  => 1
  | .star => 2
  | .hash => 3

/-- Little-endian binary encoding of `n : ℕ` into `{.zero, .one}` (empty list for `0`,
no trailing zeros). -/
def encodeNatLE : ℕ → List StdSym
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      boolToSym ((n + 1) % 2 == 1) :: encodeNatLE ((n + 1) / 2)
termination_by n => n

theorem encodeNatLE_zero : encodeNatLE 0 = [] := by rw [encodeNatLE]

theorem encodeNatLE_pos {n : ℕ} (hn : 0 < n) :
    encodeNatLE n = boolToSym (n % 2 == 1) :: encodeNatLE (n / 2) := by
  cases n with
  | zero => omega
  | succ k => rw [encodeNatLE]

theorem encodeNatLE_no_hash : ∀ n : ℕ, ∀ a ∈ encodeNatLE n, a ≠ .hash := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [encodeNatLE_zero]
    | succ k =>
      rw [encodeNatLE_pos (Nat.succ_pos k)]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | htl
      · exact boolToSym_ne_hash _
      · exact ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by decide)) a htl

theorem encodeNatLE_no_star : ∀ n : ℕ, ∀ a ∈ encodeNatLE n, a ≠ .star := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [encodeNatLE_zero]
    | succ k =>
      rw [encodeNatLE_pos (Nat.succ_pos k)]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | htl
      · exact boolToSym_ne_star _
      · exact ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by decide)) a htl

/-- Positional value of `encodeNatLE n` equals `n` for every width `W ≥ (encodeNatLE n).length`. -/
theorem natVal_encodeNatLE : ∀ (n W : ℕ), (encodeNatLE n).length ≤ W →
    natVal W (fun i => symToBool ((encodeNatLE n).getD i .zero)) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hW
    cases n with
    | zero =>
      simp only [encodeNatLE_zero, List.getD_nil, symToBool]
      unfold natVal
      simp
    | succ k =>
      rw [encodeNatLE_pos (by omega)] at hW ⊢
      simp only [List.length_cons] at hW
      have hW1 : 1 ≤ W := by omega
      have hsplit : natVal W (fun i => symToBool ((boolToSym ((k + 1) % 2 == 1) :: encodeNatLE ((k + 1) / 2)).getD i .zero)) =
          (if ((k + 1) % 2 == 1) then 1 else 0) +
          2 * natVal (W - 1) (fun i => symToBool ((encodeNatLE ((k + 1) / 2)).getD i .zero)) := by
        unfold natVal
        rw [show W = (W - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [pow_zero, List.getD_cons_zero, symToBool_boolToSym, List.getD_cons_succ,
          pow_succ, mul_comm _ 2]
        have hmul : ∑ x ∈ Finset.range (W - 1),
            (if symToBool ((encodeNatLE ((k + 1) / 2)).getD x .zero) = true then 2 * 2 ^ x else 0) =
            2 * ∑ x ∈ Finset.range (W - 1),
              (if symToBool ((encodeNatLE ((k + 1) / 2)).getD x .zero) = true then 2 ^ x else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _; split_ifs <;> ring
        rw [hmul, Nat.add_comm, Nat.add_sub_cancel]
      rw [hsplit, ih ((k + 1) / 2) (Nat.div_lt_self (by omega) (by decide)) (W - 1) (by omega)]
      by_cases hodd : (k + 1) % 2 = 1
      · simp [hodd]; omega
      · have hev : (k + 1) % 2 = 0 := by omega
        simp [hev]; omega

theorem lt_two_pow_encodeNatLE_length (n : ℕ) : n < 2 ^ (encodeNatLE n).length := by
  have h := natVal_encodeNatLE n (encodeNatLE n).length (le_refl _)
  calc n = natVal (encodeNatLE n).length (fun i => symToBool ((encodeNatLE n).getD i .zero)) := h.symm
    _ < 2 ^ (encodeNatLE n).length := natVal_lt_two_pow _ _

/-- A complete rule-language program: named parameter tables `params` and elementary rules `rules`
(`My-rules` is automatically bound to `(encodeProgram P).map symToNat`). -/
structure RuleProgram where
  params : List (List ℕ)
  rules  : List ElemRule
  deriving DecidableEq, Repr

/-- Flat register-machine bytecode instructions (22 instructions, opcodes `1..22`; `0` = `HALT`). -/
inductive Instr : Type
  | resetCond
  | clearAccPN
  | loadImmA (v : ℕ)
  | loadImmB (v : ℕ)
  | loadImmC (v : ℕ)
  | readSliceA (j : NbOffset)
  | swapAB
  | addAB
  | subAB
  | mulAB
  | divAB
  | modAB
  | addToAccPos
  | addToAccNeg
  | checkLeBound (neg : Bool)
  | lookupParam
  | lookupMyRules
  | writeSliceIfCond
  | copyAccPosToB
  deriving DecidableEq, Repr

/-- Opcode number `1..22` for each `Instr` (`0` is reserved for `HALT`). -/
def Instr.opcode : Instr → ℕ
  | .resetCond          => 1
  | .clearAccPN         => 2
  | .loadImmA _         => 3
  | .loadImmB _         => 4
  | .loadImmC _         => 5
  | .readSliceA .left   => 6
  | .readSliceA .self   => 7
  | .readSliceA .right  => 8
  | .swapAB             => 9
  | .addAB              => 10
  | .subAB              => 11
  | .mulAB              => 12
  | .divAB              => 13
  | .modAB              => 14
  | .addToAccPos        => 15
  | .addToAccNeg        => 16
  | .checkLeBound false => 17
  | .checkLeBound true  => 18
  | .lookupParam        => 19
  | .lookupMyRules      => 20
  | .writeSliceIfCond   => 21
  | .copyAccPosToB      => 22

/-- Fixed 5-bit little-endian opcode encoding (`.zero`/`.one` only, length 5). -/
def encodeOpcode (k : ℕ) : List StdSym :=
  List.ofFn fun i : Fin 5 => boolToSym (Nat.testBit k i.1)

@[simp] theorem encodeOpcode_length (k : ℕ) : (encodeOpcode k).length = 5 := by
  simp [encodeOpcode]

theorem encodeOpcode_no_hash (k : ℕ) : ∀ a ∈ encodeOpcode k, a ≠ .hash := by
  intro a ha; simp only [encodeOpcode, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩; exact boolToSym_ne_hash _

theorem encodeOpcode_no_star (k : ℕ) : ∀ a ∈ encodeOpcode k, a ≠ .star := by
  intro a ha; simp only [encodeOpcode, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩; exact boolToSym_ne_star _

/-- Self-delimiting encoding of a single instruction: 5-bit opcode, plus `encodeNatLE v ++ [.star]`
for the three `loadImm` instructions. -/
def encodeInstr : Instr → List StdSym
  | .loadImmA v => encodeOpcode 3 ++ encodeNatLE v ++ [.star]
  | .loadImmB v => encodeOpcode 4 ++ encodeNatLE v ++ [.star]
  | .loadImmC v => encodeOpcode 5 ++ encodeNatLE v ++ [.star]
  | ins         => encodeOpcode ins.opcode

theorem encodeInstr_no_hash (ins : Instr) : ∀ a ∈ encodeInstr ins, a ≠ .hash := by
  cases ins with
  | loadImmA v | loadImmB v | loadImmC v =>
    intro a ha; simp only [encodeInstr, List.mem_append, List.mem_singleton] at ha
    rcases ha with (h1 | h2) | rfl
    · exact encodeOpcode_no_hash _ a h1
    · exact encodeNatLE_no_hash v a h2
    · decide
  | _ => exact encodeOpcode_no_hash _

theorem encodeInstr_length_ge (ins : Instr) : 5 ≤ (encodeInstr ins).length := by
  cases ins <;> simp [encodeInstr]

/-- Encode a single parameter entry: `.star, .zero` followed by little-endian binary bits. -/
def encodeParamEntry (v : ℕ) : List StdSym :=
  [.star, .zero] ++ encodeNatLE v

/-- Encode a parameter table: `.star, .one` followed by all encoded entries. -/
def encodeParamTable (tbl : List ℕ) : List StdSym :=
  [.star, .one] ++ tbl.flatMap encodeParamEntry

/-- Encode all parameter tables, terminated by `[.star, .star]`. -/
def encodeParams (ps : List (List ℕ)) : List StdSym :=
  ps.flatMap encodeParamTable ++ [.star, .star]

theorem encodeParams_no_hash (ps : List (List ℕ)) : ∀ a ∈ encodeParams ps, a ≠ .hash := by
  intro a ha
  simp only [encodeParams, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with ⟨tbl, _, htbl⟩ | rfl | rfl
  · simp only [encodeParamTable, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at htbl
    rcases htbl with (rfl | rfl) | ⟨v, _, hv⟩
    · decide
    · decide
    · simp only [encodeParamEntry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl) | hnat
      · decide
      · decide
      · exact encodeNatLE_no_hash v a hnat
  · decide
  · decide

/-! ## Section 2: Compiler `compileProgram`, Bytecode `encodeProgram`, and VM Correctness -/

/-- Compile a single linear condition `∑ a_i * val(F_i^{j_i}) ≤ b` into flat VM instructions. -/
def compileLinCond (c : LinCond) : List Instr :=
  .clearAccPN ::
  (c.terms.flatMap fun (a, j, F) =>
    [ .loadImmC F.start,
      .loadImmB F.len,
      .readSliceA j,
      .loadImmB a.natAbs,
      .mulAB,
      if 0 ≤ a then .addToAccPos else .addToAccNeg ]) ++
  [ .loadImmA c.bound.natAbs,
    .checkLeBound (decide (c.bound < 0)) ]

/-- Compile any of the 11 `LinTimeOp`s so the resulting value lands in `regA`. -/
def compileOp : LinTimeOp → List Instr
  | .const v => [.loadImmA v]
  | .copy j F => [.loadImmC F.start, .loadImmB F.len, .readSliceA j]
  | .addConst j F c =>
      [.loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB c, .addAB]
  | .addMod j F c m =>
      if m = 0 then [.loadImmA 0]
      else [.loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB c, .addAB, .loadImmB m, .modAB]
  | .add j₁ F₁ j₂ F₂ =>
      [.clearAccPN, .loadImmC F₂.start, .loadImmB F₂.len, .readSliceA j₂, .addToAccPos,
       .loadImmC F₁.start, .loadImmB F₁.len, .readSliceA j₁, .copyAccPosToB, .addAB]
  | .sub j₁ F₁ j₂ F₂ =>
      [.clearAccPN, .loadImmC F₂.start, .loadImmB F₂.len, .readSliceA j₂, .addToAccPos,
       .loadImmC F₁.start, .loadImmB F₁.len, .readSliceA j₁, .copyAccPosToB, .subAB]
  | .mul j₁ F₁ j₂ F₂ =>
      [.clearAccPN, .loadImmC F₂.start, .loadImmB F₂.len, .readSliceA j₂, .addToAccPos,
       .loadImmC F₁.start, .loadImmB F₁.len, .readSliceA j₁, .copyAccPosToB, .mulAB]
  | .div j₁ F₁ j₂ F₂ =>
      [.clearAccPN, .loadImmC F₂.start, .loadImmB F₂.len, .readSliceA j₂, .addToAccPos,
       .loadImmC F₁.start, .loadImmB F₁.len, .readSliceA j₁, .copyAccPosToB, .divAB]
  | .mod j₁ F₁ j₂ F₂ =>
      [.clearAccPN, .loadImmC F₂.start, .loadImmB F₂.len, .readSliceA j₂, .addToAccPos,
       .loadImmC F₁.start, .loadImmB F₁.len, .readSliceA j₁, .copyAccPosToB, .modAB]
  | .paramAt idx aF off =>
      [.loadImmC aF.start, .loadImmB aF.len, .readSliceA .self,
       .loadImmB off, .subAB, .loadImmB idx, .lookupParam]
  | .myRulesAt aF off =>
      [.loadImmC aF.start, .loadImmB aF.len, .readSliceA .self,
       .loadImmB off, .subAB, .lookupMyRules]

/-- Compile a single elementary rule `if C_1 ∧ ... ∧ C_k then target ← rhs`. -/
def compileRule (rl : ElemRule) : List Instr :=
  .resetCond :: rl.conds.flatMap compileLinCond ++
  compileOp rl.rhs ++
  [.loadImmC rl.target.start, .loadImmB rl.target.len, .writeSliceIfCond]

/-- Compile a complete `RuleProgram` to a flat instruction list. -/
def compileProgram (P : RuleProgram) : List Instr :=
  P.rules.flatMap compileRule

/-- Unpadded bytecode body: parameter tables + flat instructions + 5-bit `HALT` opcode (`00000`). -/
def encodeRaw (P : RuleProgram) : List StdSym :=
  encodeParams P.params ++ (compileProgram P).flatMap encodeInstr ++ encodeOpcode 0

/-- Final `#`-free self-delimiting program bytecode of length `L = 6 * (encodeRaw P).length + 19`.
- Ends with a unique rightmost `.star` at index `L - 1`.
- Satisfies `L = 3 * (2 * raw.length + 5) + 4`, so for every `Cap ≥ 1` and `W = L + 3 * Cap`,
  BOTH `W - L = 3 * Cap` AND `W - 4 = 3 * (2 * raw.length + 5 + Cap)` are exact multiples of 3! -/
def encodeProgram (P : RuleProgram) : List StdSym :=
  let raw := encodeRaw P
  raw ++ List.replicate (5 * raw.length + 18) .zero ++ [.star]

/-- Self-referential `My-rules` sequence for `P` (Definition 9.14). -/
def RuleProgram.myRules (P : RuleProgram) : List ℕ :=
  (encodeProgram P).map symToNat

/-- Full parameter environment of `P`, binding `My-rules` to `(encodeProgram P).map symToNat`. -/
def RuleProgram.env (P : RuleProgram) : ParamEnv :=
  { params := P.params, myRules := P.myRules }

/-- Exact denotational semantics of a `RuleProgram` on `(rL, rC, rR)`. -/
def RuleProgram.eval {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) : BitString Cap :=
  evalElemRules P.env P.rules r r.2.1

/-- Build a `RuleProgram` from a structured `RuleStmt` (via `RuleStmt.desugar`). -/
def RuleProgram.ofStmt (params : List (List ℕ)) (s : RuleStmt) : RuleProgram :=
  { params := params, rules := s.desugar }

theorem RuleProgram.eval_ofStmt {Cap : ℕ} (params : List (List ℕ)) (s : RuleStmt)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (RuleProgram.ofStmt params s).eval r =
      s.eval (RuleProgram.ofStmt params s).env r r.2.1 :=
  RuleStmt.desugar_equiv _ s r r.2.1

theorem encodeRaw_no_hash (P : RuleProgram) : ∀ a ∈ encodeRaw P, a ≠ .hash := by
  intro a ha
  simp only [encodeRaw, List.mem_append, List.mem_flatMap] at ha
  rcases ha with (h1 | ⟨ins, _, h2⟩) | h3
  · exact encodeParams_no_hash P.params a h1
  · exact encodeInstr_no_hash ins a h2
  · exact encodeOpcode_no_hash 0 a h3

theorem encodeProgram_length (P : RuleProgram) :
    (encodeProgram P).length = 6 * (encodeRaw P).length + 19 := by
  unfold encodeProgram
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem encodeProgram_no_hash (P : RuleProgram) : ∀ a ∈ encodeProgram P, a ≠ .hash := by
  intro a ha
  unfold encodeProgram at ha
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
  rcases ha with (h1 | ⟨_, rfl⟩) | rfl
  · exact encodeRaw_no_hash P a h1
  · decide
  · decide

theorem encodeProgram_last_star (P : RuleProgram) :
    (encodeProgram P).getD ((encodeProgram P).length - 1) .zero = .star := by
  have hlen := encodeProgram_length P
  have h1 : (encodeRaw P ++ List.replicate (5 * (encodeRaw P).length + 18) StdSym.zero).length =
      (encodeProgram P).length - 1 := by
    simp only [List.length_append, List.length_replicate, hlen]; omega
  rw [← h1]
  unfold encodeProgram
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

theorem encodeProgram_getElem_of_lt_raw (P : RuleProgram) {k : ℕ} (hk : k < (encodeRaw P).length) :
    (encodeProgram P).getD k .star = (encodeRaw P).getD k .star := by
  unfold encodeProgram
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hk]

theorem compileProgram_length_le_raw (P : RuleProgram) :
    5 * (compileProgram P).length ≤ (encodeRaw P).length := by
  have hflat : ∀ (is : List Instr), 5 * is.length ≤ (is.flatMap encodeInstr).length := by
    intro is
    induction is with
    | nil => simp
    | cons ins rest ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have h5 := encodeInstr_length_ge ins
      omega
  have h1 := hflat (compileProgram P)
  unfold encodeRaw
  simp only [List.length_append]
  omega

/-! ### Exact Flat VM Semantics & Proof of `compileProgram_correct` -/

/-- Architectural state of the flat register-machine VM. -/
structure VMState (Cap : ℕ) where
  regA   : ℕ
  regB   : ℕ
  regC   : ℕ
  accPos : ℕ
  accNeg : ℕ
  condOk : Bool
  acc    : BitString Cap

/-- Execute a single `Instr` on `VMState Cap`. -/
def execInstr {Cap : ℕ} (env : ParamEnv) (r : BitString Cap × BitString Cap × BitString Cap)
    (st : VMState Cap) : Instr → VMState Cap
  | .resetCond          => { st with condOk := true }
  | .clearAccPN         => { st with accPos := 0, accNeg := 0 }
  | .loadImmA v         => { st with regA := v }
  | .loadImmB v         => { st with regB := v }
  | .loadImmC v         => { st with regC := v }
  | .readSliceA j       => { st with regA := (FieldSlice.mk st.regC st.regB).readNat (j.select r) }
  | .swapAB             => { st with regA := st.regB, regB := st.regA }
  | .addAB              => { st with regA := st.regA + st.regB }
  | .subAB              => { st with regA := st.regA - st.regB }
  | .mulAB              => { st with regA := st.regA * st.regB }
  | .divAB              => { st with regA := st.regA / st.regB }
  | .modAB              => { st with regA := st.regA % st.regB }
  | .addToAccPos        => { st with accPos := st.accPos + st.regA }
  | .addToAccNeg        => { st with accNeg := st.accNeg + st.regA }
  | .checkLeBound false => { st with condOk := st.condOk && decide (st.accPos ≤ st.accNeg + st.regA) }
  | .checkLeBound true  => { st with condOk := st.condOk && decide (st.accPos + st.regA ≤ st.accNeg) }
  | .lookupParam        => { st with regA := (env.params.getD st.regB []).getD st.regA 0 }
  | .lookupMyRules      => { st with regA := env.myRules.getD st.regA 0 }
  | .writeSliceIfCond   =>
      if st.condOk then
        { st with acc := (FieldSlice.mk st.regC st.regB).writeNat st.regA st.acc }
      else st
  | .copyAccPosToB      => { st with regB := st.accPos }

/-- Execute a sequence of instructions left-to-right. -/
def execProg {Cap : ℕ} (env : ParamEnv) (r : BitString Cap × BitString Cap × BitString Cap)
    (st : VMState Cap) (prog : List Instr) : VMState Cap :=
  prog.foldl (execInstr env r) st

@[simp] theorem execProg_nil {Cap : ℕ} (env : ParamEnv) (r : BitString Cap × BitString Cap × BitString Cap)
    (st : VMState Cap) : execProg env r st [] = st := rfl

@[simp] theorem execProg_cons {Cap : ℕ} (env : ParamEnv) (r : BitString Cap × BitString Cap × BitString Cap)
    (st : VMState Cap) (ins : Instr) (rest : List Instr) :
    execProg env r st (ins :: rest) = execProg env r (execInstr env r st ins) rest := rfl

theorem execProg_append {Cap : ℕ} (env : ParamEnv) (r : BitString Cap × BitString Cap × BitString Cap)
    (st : VMState Cap) (p₁ p₂ : List Instr) :
    execProg env r st (p₁ ++ p₂) = execProg env r (execProg env r st p₁) p₂ := by
  simp [execProg, List.foldl_append]

/-- Helper: executing the term-accumulation loop of `compileLinCond`. -/
private lemma execProg_linCond_terms {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (terms : List (ℤ × NbOffset × FieldSlice)) (st : VMState Cap) :
    let st' := execProg env r st (terms.flatMap fun (a, j, F) =>
      [ .loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB a.natAbs, .mulAB,
        if 0 ≤ a then .addToAccPos else .addToAccNeg ])
    st'.condOk = st.condOk ∧
    st'.acc = st.acc ∧
    (st'.accPos : ℤ) - (st'.accNeg : ℤ) =
      (st.accPos : ℤ) - (st.accNeg : ℤ) +
      (terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum ∧
    st'.accPos + st'.accNeg =
      st.accPos + st.accNeg +
      (terms.map fun (a, j, F) => a.natAbs * F.readNat (j.select r)).sum := by
  induction terms generalizing st with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, j, F⟩
    simp only [List.flatMap_cons, execProg_append, List.map_cons, List.sum_cons]
    have hstep : execProg env r st
        [ .loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB a.natAbs, .mulAB,
          if 0 ≤ a then .addToAccPos else .addToAccNeg ] =
        if 0 ≤ a then
          { st with regA := F.readNat (j.select r) * a.natAbs, regB := a.natAbs, regC := F.start,
                    accPos := st.accPos + F.readNat (j.select r) * a.natAbs }
        else
          { st with regA := F.readNat (j.select r) * a.natAbs, regB := a.natAbs, regC := F.start,
                    accNeg := st.accNeg + F.readNat (j.select r) * a.natAbs } := by
      split_ifs <;> rfl
    rw [hstep]
    split_ifs with ha
    · have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
      obtain ⟨h1, h2, h3, h4⟩ := ih _
      refine ⟨h1, h2, ?_, ?_⟩
      · dsimp only at h3 ⊢; simp only [Nat.cast_add, Nat.cast_mul, ha_eq] at h3; linarith
      · dsimp only at h4 ⊢
        have hcomm : F.readNat (j.select r) * a.natAbs = a.natAbs * F.readNat (j.select r) := Nat.mul_comm _ _
        omega
    · have ha_neg : a < 0 := by omega
      have ha_eq : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt ha_neg)
      obtain ⟨h1, h2, h3, h4⟩ := ih _
      refine ⟨h1, h2, ?_, ?_⟩
      · dsimp only at h3 ⊢; simp only [Nat.cast_add, Nat.cast_mul, ha_eq] at h3; linarith
      · dsimp only at h4 ⊢
        have hcomm : F.readNat (j.select r) * a.natAbs = a.natAbs * F.readNat (j.select r) := Nat.mul_comm _ _
        omega

theorem execProg_compileLinCond {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (c : LinCond) (st : VMState Cap) :
    let st' := execProg env r st (compileLinCond c)
    st'.condOk = (st.condOk && c.eval r) ∧ st'.acc = st.acc := by
  dsimp only
  unfold compileLinCond
  rw [List.cons_append, execProg_cons, execProg_append]
  have h1 := execProg_linCond_terms env r c.terms (execInstr env r st .clearAccPN)
  dsimp only [execInstr] at h1 ⊢
  obtain ⟨hc, hacc, hdiff, _⟩ := h1
  set mid := execProg env r { st with accPos := 0, accNeg := 0 } _
  have hdiff' : (mid.accPos : ℤ) - (mid.accNeg : ℤ) =
      (c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum := by
    simpa using hdiff
  by_cases hb : c.bound < 0
  · have hbeq : (c.bound.natAbs : ℤ) = -c.bound := Int.ofNat_natAbs_of_nonpos (le_of_lt hb)
    simp only [hb, decide_true, execProg_cons, execProg_nil, execInstr, hc, hacc, and_true]
    congr 1
    unfold LinCond.eval
    rw [← hdiff']
    apply decide_eq_decide.mpr
    omega
  · have hbeq : (c.bound.natAbs : ℤ) = c.bound := Int.natAbs_of_nonneg (by omega)
    simp only [hb, decide_false, execProg_cons, execProg_nil, execInstr, hc, hacc, and_true]
    congr 1
    unfold LinCond.eval
    rw [← hdiff']
    apply decide_eq_decide.mpr
    omega

theorem execProg_compileOp {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (op : LinTimeOp) (st : VMState Cap) :
    let st' := execProg env r st (compileOp op)
    st'.regA = op.eval env r ∧ st'.condOk = st.condOk ∧ st'.acc = st.acc := by
  cases op with
  | const v => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | copy j F => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | addConst j F c => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | addMod j F c m =>
    by_cases hm : m = 0
    · simp [compileOp, hm, execProg, execInstr, LinTimeOp.eval]
    · simp [compileOp, hm, execProg, execInstr, LinTimeOp.eval]
  | add j₁ F₁ j₂ F₂ => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | sub j₁ F₁ j₂ F₂ => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | mul j₁ F₁ j₂ F₂ => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | div j₁ F₁ j₂ F₂ => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | mod j₁ F₁ j₂ F₂ => simp [compileOp, execProg, execInstr, LinTimeOp.eval]
  | paramAt idx aF off => simp [compileOp, execProg, execInstr, LinTimeOp.eval, NbOffset.select]
  | myRulesAt aF off => simp [compileOp, execProg, execInstr, LinTimeOp.eval, NbOffset.select]

theorem execProg_compileRule {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap)
    (rl : ElemRule) (st : VMState Cap) :
    (execProg env r st (compileRule rl)).acc = rl.apply env r st.acc := by
  unfold compileRule
  rw [List.cons_append, List.cons_append, execProg_cons, execProg_append, execProg_append]
  have hconds : ∀ (cs : List LinCond) (s : VMState Cap),
      (execProg env r s (cs.flatMap compileLinCond)).condOk = (s.condOk && cs.all (·.eval r)) ∧
      (execProg env r s (cs.flatMap compileLinCond)).acc = s.acc := by
    intro cs
    induction cs with
    | nil => intro s; simp
    | cons c rest ih =>
      intro s
      rw [List.flatMap_cons, execProg_append]
      obtain ⟨h1, h2⟩ := execProg_compileLinCond env r c s
      obtain ⟨h3, h4⟩ := ih (execProg env r s (compileLinCond c))
      simp [h1, h2, h3, h4, Bool.and_assoc]
  obtain ⟨hc1, hacc1⟩ := hconds rl.conds (execInstr env r st .resetCond)
  dsimp only [execInstr] at hc1 hacc1 ⊢
  simp only [Bool.true_and] at hc1
  obtain ⟨hregA, hc2, hacc2⟩ := execProg_compileOp env r rl.rhs
    (execProg env r { st with condOk := true } (rl.conds.flatMap compileLinCond))
  rw [hc1] at hc2
  rw [hacc1] at hacc2
  simp only [execProg_cons, execProg_nil, execInstr, hc2, hacc2, hregA, ElemRule.apply]
  split_ifs <;> rfl

/-- **Compiler Functional Correctness (`compileProgram_correct`):**
Executing `compileProgram P` from initial VM state (`acc := r.2.1`) computes `P.eval r`! -/
theorem compileProgram_correct {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) (st0 : VMState Cap)
    (hacc : st0.acc = r.2.1) :
    (execProg P.env r st0 (compileProgram P)).acc = P.eval r := by
  unfold compileProgram RuleProgram.eval evalElemRules
  have hgen : ∀ (rs : List ElemRule) (st : VMState Cap),
      (execProg P.env r st (rs.flatMap compileRule)).acc =
        rs.foldl (fun s rl => rl.apply P.env r s) st.acc := by
    intro rs
    induction rs with
    | nil => intro st; simp
    | cons rl rest ih =>
      intro st
      rw [List.flatMap_cons, execProg_append, List.foldl_cons, ih, execProg_compileRule]
  rw [hgen P.rules st0, hacc]

/-! ### Zero-Overflow Operand Bound Invariant (`StepSafe N_unif`) -/

/-- Exact arithmetic non-overflow precondition at width `N` for executing one `Instr`. -/
def StepSafe (N : ℕ) {Cap : ℕ} (st : VMState Cap) : Instr → Prop
  | .loadImmA v         => v < 2 ^ N
  | .loadImmB v         => v < 2 ^ N
  | .loadImmC v         => v < 2 ^ N
  | .addAB              => st.regA + st.regB < 2 ^ N
  | .subAB              => st.regA < 2 ^ N ∧ st.regB < 2 ^ N
  | .mulAB              => st.regA < 2 ^ N ∧ st.regB < 2 ^ N
  | .divAB              => st.regA < 2 ^ N ∧ st.regB < 2 ^ N
  | .modAB              => st.regA < 2 ^ N ∧ st.regB < 2 ^ N
  | .addToAccPos        => st.accPos + st.regA < 2 ^ N
  | .addToAccNeg        => st.accNeg + st.regA < 2 ^ N
  | .checkLeBound false => st.accPos < 2 ^ N ∧ st.accNeg + st.regA < 2 ^ N
  | .checkLeBound true  => st.accPos + st.regA < 2 ^ N ∧ st.accNeg < 2 ^ N
  | .lookupParam        => st.regA < 2 ^ N ∧ st.regB < 2 ^ N
  | .lookupMyRules      => st.regA < 2 ^ N
  | .readSliceA _       => st.regB < 2 ^ N ∧ st.regC < 2 ^ N
  | .writeSliceIfCond   => st.regB < 2 ^ N ∧ st.regC < 2 ^ N
  | .copyAccPosToB      => st.accPos < 2 ^ N
  | _                   => True

/-- Every step of `prog` satisfies `StepSafe N` along the VM execution trace. -/
def ProgSafe (N : ℕ) {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    VMState Cap → List Instr → Prop
  | _, [] => True
  | st, ins :: rest => StepSafe N st ins ∧ ProgSafe N env r (execInstr env r st ins) rest

theorem ProgSafe_append {N Cap : ℕ} {env : ParamEnv}
    {r : BitString Cap × BitString Cap × BitString Cap}
    {st : VMState Cap} {p₁ p₂ : List Instr}
    (h₁ : ProgSafe N env r st p₁)
    (h₂ : ProgSafe N env r (execProg env r st p₁) p₂) :
    ProgSafe N env r st (p₁ ++ p₂) := by
  induction p₁ generalizing st with
  | nil => exact h₂
  | cons ins rest ih =>
    exact ⟨h₁.1, ih h₁.2 h₂⟩

private lemma nat_sum_lt_two_pow_sum_len (ns : List ℕ) (lens : List ℕ)
    (hzip : ns.length = lens.length)
    (hlt : ∀ (i : ℕ) (h1 : i < ns.length) (h2 : i < lens.length), ns[i] < 2 ^ lens[i] ∧ 1 ≤ lens[i]) :
    ns.sum < 2 ^ lens.sum := by
  induction ns generalizing lens with
  | nil =>
    cases lens with
    | nil => simp
    | cons _ _ => simp at hzip
  | cons a rest ih =>
    cases lens with
    | nil => simp at hzip
    | cons l lrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hzip
      have ha := hlt 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at ha
      have hrest := ih lrest hzip (fun i h1 h2 => by
        have := hlt (i + 1) (by simp; omega) (by simp; omega)
        simpa using this)
      simp only [List.sum_cons]
      have hpow : 2 ^ l + 2 ^ lrest.sum ≤ 2 ^ (l + lrest.sum) + 1 := by
        cases hlr : lrest.sum with
        | zero =>
          simp only [pow_zero, add_zero]; omega
        | succ m =>
          have h1 : 2 ^ l ≤ 2 ^ (l + m) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ (m + 1) ≤ 2 ^ (l + m) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : 2 ^ (l + (m + 1)) = 2 ^ (l + m) + 2 ^ (l + m) := by
            rw [show l + (m + 1) = (l + m) + 1 by omega, pow_succ]; omega
          omega
      omega

private lemma mem_encodeInstr_imm_le {is : List Instr} {ins : Instr} (hmem : ins ∈ is) :
    (encodeInstr ins).length ≤ (is.flatMap encodeInstr).length := by
  induction is with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hmem with rfl | htl
    · omega
    · have := ih htl; omega

private lemma linCond_abs_sum_lt {c : LinCond} :
    (c.terms.map fun (a, _, _) => a.natAbs).sum <
      2 ^ ((compileLinCond c).flatMap encodeInstr).length := by
  let ns := c.terms.map fun (a, _, _) => a.natAbs
  let lens := c.terms.map fun (a, _, _) => (encodeNatLE a.natAbs).length + 1
  have h1 : ns.sum < 2 ^ lens.sum :=
    nat_sum_lt_two_pow_sum_len ns lens (by simp [ns, lens]) (fun i h1 h2 => by
      simp only [ns, lens, List.getElem_map]
      have hlt := lt_two_pow_encodeNatLE_length (c.terms[i]'(by simp [ns] at h1; exact h1)).1.natAbs
      have hpow : 2 ^ (encodeNatLE (c.terms[i]'(by simp [ns] at h1; exact h1)).1.natAbs).length ≤
          2 ^ ((encodeNatLE (c.terms[i]'(by simp [ns] at h1; exact h1)).1.natAbs).length + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨by omega, by omega⟩)
  have hle : lens.sum ≤ ((compileLinCond c).flatMap encodeInstr).length := by
    have hterms : ∀ ts : List (ℤ × NbOffset × FieldSlice),
        (ts.map fun (a, _, _) => (encodeNatLE a.natAbs).length + 1).sum ≤
        ((ts.flatMap fun (a, j, F) =>
          [ .loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB a.natAbs, .mulAB,
            if 0 ≤ a then .addToAccPos else .addToAccNeg ]).flatMap encodeInstr).length := by
      intro ts
      induction ts with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨a, j, F⟩
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.flatMap_append, List.length_append]
        have hlen_hd : ([Instr.loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB a.natAbs,
            .mulAB, if 0 ≤ a then .addToAccPos else .addToAccNeg].flatMap encodeInstr).length ≥
            (encodeNatLE a.natAbs).length + 1 := by
          split_ifs <;>
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
              encodeInstr, encodeOpcode_length, List.length_singleton] <;>
            omega
        dsimp only at ih ⊢
        omega
    unfold compileLinCond
    rw [List.cons_append, List.flatMap_cons, List.flatMap_append, List.length_append, List.length_append]
    have hterms_c := hterms c.terms
    dsimp only [lens] at hterms_c ⊢
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hle)

/-- **Uniform Arithmetic Width (`N_unif`):**
For every `RuleProgram P` and `1 ≤ Cap`, `N_unif P Cap = 2 * (encodeRaw P).length + 5 + Cap`.
Every instruction of `compileProgram P` executes with `StepSafe (N_unif P Cap)` — ZERO overflow! -/
def unifWidth (P : RuleProgram) (Cap : ℕ) : ℕ :=
  2 * (encodeRaw P).length + 5 + Cap

theorem unifWidth_geom (P : RuleProgram) (Cap : ℕ) :
    let L := (encodeProgram P).length
    let W := L + 3 * Cap
    let N := unifWidth P Cap
    W - 4 = 3 * N ∧ 3 * N + 2 ≤ W ∧ 2 * N + 4 ≤ W ∧ 5 ≤ N ∧ Cap + 5 ≤ N := by
  have hL := encodeProgram_length P
  dsimp only [unifWidth]
  omega

/-- Helper: every immediate `v` inside `loadImmA/B/C v` of `is ⊆ compileProgram P` satisfies
`v < 2 ^ (encodeRaw P).length`. -/
private lemma imm_lt_two_pow_raw {P : RuleProgram} {is : List Instr}
    (hsub : ∀ x ∈ is, x ∈ compileProgram P) :
    (∀ v, .loadImmA v ∈ is → v < 2 ^ (encodeRaw P).length) ∧
    (∀ v, .loadImmB v ∈ is → v < 2 ^ (encodeRaw P).length) ∧
    (∀ v, .loadImmC v ∈ is → v < 2 ^ (encodeRaw P).length) := by
  have hle : ∀ ins ∈ compileProgram P, (encodeInstr ins).length ≤ (encodeRaw P).length := by
    intro ins hmem
    have h1 := mem_encodeInstr_imm_le hmem
    unfold encodeRaw; simp only [List.length_append]; omega
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := hle (.loadImmA v) (hsub _ hv)
    simp only [encodeInstr, List.length_append, encodeOpcode_length, List.length_singleton] at h1
    exact lt_of_lt_of_le (lt_two_pow_encodeNatLE_length v) (Nat.pow_le_pow_right (by decide) (by omega))
  · have h1 := hle (.loadImmB v) (hsub _ hv)
    simp only [encodeInstr, List.length_append, encodeOpcode_length, List.length_singleton] at h1
    exact lt_of_lt_of_le (lt_two_pow_encodeNatLE_length v) (Nat.pow_le_pow_right (by decide) (by omega))
  · have h1 := hle (.loadImmC v) (hsub _ hv)
    simp only [encodeInstr, List.length_append, encodeOpcode_length, List.length_singleton] at h1
    exact lt_of_lt_of_le (lt_two_pow_encodeNatLE_length v) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Every entry in `P.params` is strictly `< 2 ^ (encodeRaw P).length`. -/
theorem param_entry_lt_two_pow_raw (P : RuleProgram) (idx k : ℕ) :
    (P.params.getD idx []).getD k 0 < 2 ^ (encodeRaw P).length := by
  by_cases h1 : idx < P.params.length
  · conv_lhs => arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    by_cases h2 : k < (P.params[idx]'h1).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      set v := (P.params[idx]'h1)[k]'h2
      have hv_mem : v ∈ P.params[idx]'h1 := List.getElem_mem h2
      have htbl_mem : P.params[idx]'h1 ∈ P.params := List.getElem_mem h1
      have hle_tbl : (encodeParamEntry v).length ≤ (encodeParamTable (P.params[idx]'h1)).length := by
        unfold encodeParamTable
        simp only [List.length_append]
        have : ∀ (xs : List ℕ), v ∈ xs → (encodeParamEntry v).length ≤ (xs.flatMap encodeParamEntry).length := by
          intro xs; induction xs with
          | nil => intro h; cases h
          | cons hd tl ih =>
            intro h; simp only [List.flatMap_cons, List.length_append]
            rcases List.mem_cons.mp h with rfl | htl
            · omega
            · have := ih htl; omega
        have := this _ hv_mem; omega
      have hle_ps : (encodeParamTable (P.params[idx]'h1)).length ≤ (encodeParams P.params).length := by
        unfold encodeParams
        simp only [List.length_append]
        have : ∀ (ps : List (List ℕ)), (P.params[idx]'h1) ∈ ps →
            (encodeParamTable (P.params[idx]'h1)).length ≤ (ps.flatMap encodeParamTable).length := by
          intro ps; induction ps with
          | nil => intro h; cases h
          | cons hd tl ih =>
            intro h; simp only [List.flatMap_cons, List.length_append]
            rcases List.mem_cons.mp h with rfl | htl
            · omega
            · have := ih htl; omega
        have := this _ htbl_mem; omega
      have hle_raw : (encodeNatLE v).length ≤ (encodeRaw P).length := by
        unfold encodeRaw
        unfold encodeParamEntry at hle_tbl
        simp only [List.length_append, List.length_cons, List.length_nil] at hle_tbl ⊢
        omega
      exact lt_of_lt_of_le (lt_two_pow_encodeNatLE_length v) (Nat.pow_le_pow_right (by decide) hle_raw)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  · conv_lhs => arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    simp

/-- **Zero-Overflow Verification (`compileProgram_safe`):**
Every instruction in `compileProgram P` executes within `StepSafe (unifWidth P Cap)`! -/
theorem compileProgram_safe {Cap : ℕ} (P : RuleProgram)
    (r : BitString Cap × BitString Cap × BitString Cap) (st0 : VMState Cap) :
    ProgSafe (unifWidth P Cap) P.env r st0 (compileProgram P) := by
  set R := (encodeRaw P).length
  set N := unifWidth P Cap
  have hRN : R + Cap + 5 ≤ N := by dsimp only [N, unifWidth, R]; omega
  have h2R_lt : 2 ^ R < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2C_lt : 2 ^ Cap < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2RC_lt : 2 ^ (R + Cap + 1) < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
  have himm_lt : ∀ ins ∈ compileProgram P,
      (∀ v, ins = .loadImmA v → v < 2 ^ R) ∧
      (∀ v, ins = .loadImmB v → v < 2 ^ R) ∧
      (∀ v, ins = .loadImmC v → v < 2 ^ R) := by
    intro ins hmem
    have ⟨hA, hB, hC⟩ := imm_lt_two_pow_raw (P := P) (is := compileProgram P) (fun _ h => h)
    exact ⟨fun v hv => hA v (hv ▸ hmem), fun v hv => hB v (hv ▸ hmem), fun v hv => hC v (hv ▸ hmem)⟩
  -- Helper: prove `ProgSafe` for each `compileRule rl` where `rl ∈ P.rules`
  have hrule_safe : ∀ rl ∈ P.rules, ∀ st : VMState Cap,
      ProgSafe N P.env r st (compileRule rl) := by
    intro rl hrl st
    have hrl_sub : ∀ x ∈ compileRule rl, x ∈ compileProgram P := by
      intro x hx; unfold compileProgram; exact List.mem_flatMap.mpr ⟨rl, hrl, hx⟩
    have hA : ∀ v, .loadImmA v ∈ compileRule rl → v < 2 ^ R :=
      fun v hv => (himm_lt _ (hrl_sub _ hv)).1 v rfl
    have hB : ∀ v, .loadImmB v ∈ compileRule rl → v < 2 ^ R :=
      fun v hv => (himm_lt _ (hrl_sub _ hv)).2.1 v rfl
    have hC : ∀ v, .loadImmC v ∈ compileRule rl → v < 2 ^ R :=
      fun v hv => (himm_lt _ (hrl_sub _ hv)).2.2 v rfl
    unfold compileRule
    rw [List.cons_append, List.cons_append]
    refine ⟨trivial, ProgSafe_append (ProgSafe_append ?_ ?_) ?_⟩
    · -- 1. `rl.conds.flatMap compileLinCond`
      have hcs_sub : ∀ c ∈ rl.conds, ∀ x ∈ compileLinCond c, x ∈ compileRule rl := by
        intro c hc x hx; unfold compileRule
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact Or.inr (Or.inl (Or.inl ⟨c, hc, hx⟩))
      have hcs : ∀ (cs : List LinCond), (∀ c ∈ cs, c ∈ rl.conds) → ∀ s : VMState Cap,
          ProgSafe N P.env r s (cs.flatMap compileLinCond) := by
        intro cs
        induction cs with
        | nil => intro _ _; trivial
        | cons c rest ih =>
          intro hmem s
          rw [List.flatMap_cons]
          refine ProgSafe_append ?_ (ih (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc')) _)
          have hc_rl : c ∈ rl.conds := hmem c (List.mem_cons_self ..)
          -- Total `abs` sum of `c.terms` is `< 2^R`!
          have hlen_c : ((compileLinCond c).flatMap encodeInstr).length ≤ R := by
            have h1 : ∀ (cs' : List LinCond), c ∈ cs' →
                ((compileLinCond c).flatMap encodeInstr).length ≤
                  ((cs'.flatMap compileLinCond).flatMap encodeInstr).length := by
              intro cs'; induction cs' with
              | nil => intro h; cases h
              | cons hd tl ih' =>
                intro h; simp only [List.flatMap_cons, List.flatMap_append, List.length_append]
                rcases List.mem_cons.mp h with rfl | htl
                · omega
                · have := ih' htl; omega
            have h2 : ∀ (rs' : List ElemRule), rl ∈ rs' →
                ((compileRule rl).flatMap encodeInstr).length ≤
                  ((rs'.flatMap compileRule).flatMap encodeInstr).length := by
              intro rs'; induction rs' with
              | nil => intro h; cases h
              | cons hd tl ih' =>
                intro h; simp only [List.flatMap_cons, List.flatMap_append, List.length_append]
                rcases List.mem_cons.mp h with rfl | htl
                · omega
                · have := ih' htl; omega
            have h3 : ((compileLinCond c).flatMap encodeInstr).length ≤
                ((compileRule rl).flatMap encodeInstr).length := by
              unfold compileRule
              simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, List.length_append]
              have := h1 rl.conds hc_rl; omega
            have h4 := h2 P.rules hrl
            unfold R encodeRaw compileProgram
            simp only [List.length_append]; omega
          have habs_tot : (c.terms.map fun (a, _, _) => a.natAbs).sum < 2 ^ R :=
            lt_of_lt_of_le linCond_abs_sum_lt (Nat.pow_le_pow_right (by decide) hlen_c)
          have hbound_lt : c.bound.natAbs < 2 ^ R :=
            hA _ (hcs_sub c hc_rl _ (by simp [compileLinCond]))
          unfold compileLinCond
          refine ⟨trivial, ProgSafe_append ?_ ?_⟩
          · -- Term loop with invariant `accPos + accNeg + (rem.map |a| * 2^Cap) < 2^(R + Cap)`
            have hloop : ∀ (ts : List (ℤ × NbOffset × FieldSlice)) (st' : VMState Cap),
                (∀ t ∈ ts, t ∈ c.terms) →
                st'.accPos + st'.accNeg + (ts.map fun (a, _, _) => a.natAbs).sum * 2 ^ Cap < 2 ^ (R + Cap) →
                ProgSafe N P.env r st' (ts.flatMap fun (a, j, F) =>
                  [ .loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB a.natAbs, .mulAB,
                    if 0 ≤ a then .addToAccPos else .addToAccNeg ]) := by
              intro ts
              induction ts with
              | nil => intro _ _ _; trivial
              | cons hd tl iht =>
                intro st' hts hinv
                rcases hd with ⟨a, j, F⟩
                have hmem_t : (a, j, F) ∈ c.terms := hts _ (List.mem_cons_self ..)
                have hFs : F.start < 2 ^ R := hC _ (hcs_sub c hc_rl _ (by
                  unfold compileLinCond
                  rw [List.cons_append, List.mem_cons]
                  exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨(a, j, F), hmem_t, by simp⟩)))))
                have hFl : F.len < 2 ^ R := hB _ (hcs_sub c hc_rl _ (by
                  unfold compileLinCond
                  rw [List.cons_append, List.mem_cons]
                  exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨(a, j, F), hmem_t, by simp⟩)))))
                have ha_lt : a.natAbs < 2 ^ R := hB _ (hcs_sub c hc_rl _ (by
                  unfold compileLinCond
                  rw [List.cons_append, List.mem_cons]
                  exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨(a, j, F), hmem_t, by simp⟩)))))
                have hFval : F.readNat (j.select r) < 2 ^ Cap := FieldSlice.readNat_lt_two_pow_cap F _
                have hprod_le : F.readNat (j.select r) * a.natAbs ≤ a.natAbs * 2 ^ Cap := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (le_of_lt hFval)
                simp only [List.map_cons, List.sum_cons, Nat.add_mul] at hinv
                rw [List.flatMap_cons]
                refine ProgSafe_append ?_ (iht _ (fun t ht => hts t (List.mem_cons_of_mem _ ht)) ?_)
                · simp only [ProgSafe, StepSafe, execInstr, show FieldSlice.mk F.start F.len = F from rfl]
                  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩, ?_, trivial⟩
                  split_ifs <;> dsimp only [StepSafe] <;> omega
                · have hstep_eq : execProg P.env r st'
                      [ .loadImmC F.start, .loadImmB F.len, .readSliceA j, .loadImmB a.natAbs, .mulAB,
                        if 0 ≤ a then .addToAccPos else .addToAccNeg ] =
                      if 0 ≤ a then
                        { st' with regA := F.readNat (j.select r) * a.natAbs, regB := a.natAbs,
                                   regC := F.start, accPos := st'.accPos + F.readNat (j.select r) * a.natAbs }
                      else
                        { st' with regA := F.readNat (j.select r) * a.natAbs, regB := a.natAbs,
                                   regC := F.start, accNeg := st'.accNeg + F.readNat (j.select r) * a.natAbs } := by
                    split_ifs <;> rfl
                  rw [hstep_eq]; split_ifs <;> dsimp only <;> omega
            apply hloop c.terms (execInstr P.env r s .clearAccPN) (fun _ h => h)
            have hmul : (c.terms.map fun (a, _, _) => a.natAbs).sum * 2 ^ Cap < 2 ^ R * 2 ^ Cap :=
              Nat.mul_lt_mul_of_pos_right habs_tot (Nat.two_pow_pos Cap)
            rw [← Nat.pow_add] at hmul
            dsimp only [execInstr] at hmul ⊢
            omega
          · -- Final `loadImmA c.bound.natAbs`, `checkLeBound`
            have hsum_terms := (execProg_linCond_terms P.env r c.terms (execInstr P.env r s .clearAccPN)).2.2.2
            have hle_sum : (c.terms.map fun (a, j, F) => a.natAbs * F.readNat (j.select r)).sum ≤
                (c.terms.map fun (a, _, _) => a.natAbs).sum * 2 ^ Cap := by
              have : ∀ ts : List (ℤ × NbOffset × FieldSlice),
                  (ts.map fun (a, j, F) => a.natAbs * F.readNat (j.select r)).sum ≤
                  (ts.map fun (a, _, _) => a.natAbs).sum * 2 ^ Cap := by
                intro ts; induction ts with
                | nil => simp
                | cons hd tl iht =>
                  rcases hd with ⟨a, j, F⟩
                  rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul]
                  have h1 : a.natAbs * F.readNat (j.select r) ≤ a.natAbs * 2 ^ Cap :=
                    Nat.mul_le_mul_left _ (le_of_lt (FieldSlice.readNat_lt_two_pow_cap F _))
                  dsimp only at iht ⊢
                  omega
              exact this c.terms
            have hmul : (c.terms.map fun (a, _, _) => a.natAbs).sum * 2 ^ Cap < 2 ^ (R + Cap) := by
              rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right habs_tot (Nat.two_pow_pos Cap)
            have h2RC : 2 ^ (R + Cap) + 2 ^ R ≤ 2 ^ (R + Cap + 1) := by
              rw [pow_succ]; have : 2 ^ R ≤ 2 ^ (R + Cap) := Nat.pow_le_pow_right (by decide) (by omega); omega
            dsimp only [execInstr] at hsum_terms hle_sum hmul ⊢
            simp only [ProgSafe, StepSafe, execInstr]
            refine ⟨by omega, ?_, trivial⟩
            cases decide (c.bound < 0) <;> dsimp only [StepSafe] <;> omega
      exact hcs rl.conds (fun _ h => h) _
    · -- 2. `compileOp rl.rhs`
      have hop_sub : ∀ x ∈ compileOp rl.rhs, x ∈ compileRule rl := by
        intro x hx; unfold compileRule
        simp only [List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Or.inr hx))
      have h2C2 : 2 ^ Cap + 2 ^ Cap < 2 ^ N := by
        have : 2 ^ Cap + 2 ^ Cap = 2 ^ (Cap + 1) := by rw [pow_succ]; omega
        rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      have h2CR : 2 ^ Cap + 2 ^ R < 2 ^ N := by
        have h1 : 2 ^ Cap ≤ 2 ^ (R + Cap) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ R ≤ 2 ^ (R + Cap) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ (R + Cap) + 2 ^ (R + Cap) = 2 ^ (R + Cap + 1) := by rw [pow_succ]; omega
        omega
      cases hrop : rl.rhs with
      | const v =>
        have hv : v < 2 ^ R := hA v (hop_sub _ (by simp [hrop, compileOp]))
        simp [compileOp, ProgSafe, StepSafe]; omega
      | copy j F =>
        have hFs : F.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFl : F.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        simp [compileOp, ProgSafe, StepSafe, execInstr]; omega
      | addConst j F c =>
        have hFs : F.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFl : F.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hc : c < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFv := FieldSlice.readNat_lt_two_pow_cap F (j.select r)
        simp [compileOp, ProgSafe, StepSafe, execInstr, show FieldSlice.mk F.start F.len = F from rfl]; omega
      | addMod j F c m =>
        by_cases hm0 : m = 0
        · simp [compileOp, hm0, ProgSafe, StepSafe]
        · have hFs : F.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp, hm0]))
          have hFl : F.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp, hm0]))
          have hc : c < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp, hm0]))
          have hm : m < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp, hm0]))
          have hFv := FieldSlice.readNat_lt_two_pow_cap F (j.select r)
          simp [compileOp, hm0, ProgSafe, StepSafe, execInstr, show FieldSlice.mk F.start F.len = F from rfl]; omega
      | add j₁ F₁ j₂ F₂ | sub j₁ F₁ j₂ F₂ | mul j₁ F₁ j₂ F₂ | div j₁ F₁ j₂ F₂ | mod j₁ F₁ j₂ F₂ =>
        have hFs2 : F₂.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFl2 : F₂.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFs1 : F₁.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFl1 : F₁.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFv1 := FieldSlice.readNat_lt_two_pow_cap F₁ (j₁.select r)
        have hFv2 := FieldSlice.readNat_lt_two_pow_cap F₂ (j₂.select r)
        simp [compileOp, ProgSafe, StepSafe, execInstr,
          show FieldSlice.mk F₁.start F₁.len = F₁ from rfl,
          show FieldSlice.mk F₂.start F₂.len = F₂ from rfl]; omega
      | paramAt idx aF off =>
        have hFs : aF.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFl : aF.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hoff : off < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hidx : idx < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFv := FieldSlice.readNat_lt_two_pow_cap aF (NbOffset.self.select r)
        simp [compileOp, ProgSafe, StepSafe, execInstr, show FieldSlice.mk aF.start aF.len = aF from rfl]; omega
      | myRulesAt aF off =>
        have hFs : aF.start < 2 ^ R := hC _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFl : aF.len < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hoff : off < 2 ^ R := hB _ (hop_sub _ (by simp [hrop, compileOp]))
        have hFv := FieldSlice.readNat_lt_two_pow_cap aF (NbOffset.self.select r)
        simp [compileOp, ProgSafe, StepSafe, execInstr, show FieldSlice.mk aF.start aF.len = aF from rfl]; omega
    · -- 3. `loadImmC rl.target.start, loadImmB rl.target.len, writeSliceIfCond`
      have hts : rl.target.start < 2 ^ R := hC _ (by unfold compileRule; simp)
      have htl : rl.target.len < 2 ^ R := hB _ (by unfold compileRule; simp)
      simp [ProgSafe, StepSafe, execInstr]; omega
  -- Induct over `P.rules`
  have hgen : ∀ (rs : List ElemRule), (∀ rl ∈ rs, rl ∈ P.rules) → ∀ st : VMState Cap,
      ProgSafe N P.env r st (rs.flatMap compileRule) := by
    intro rs
    induction rs with
    | nil => intro _ _; trivial
    | cons rl rest ih =>
      intro hmem st
      rw [List.flatMap_cons]
      exact ProgSafe_append (hrule_safe rl (hmem rl (List.mem_cons_self ..)) st)
        (ih (fun rl' hrl' => hmem rl' (List.mem_cons_of_mem _ hrl')) _)
  exact hgen P.rules (fun _ h => h) st0

/-! ## Section 3: Bytecode Structural Decoding Lemmas -/

private lemma encodeParamEntry_last_ne_star (v : ℕ) :
    (encodeParamEntry v)[(encodeParamEntry v).length - 1]'(by simp [encodeParamEntry]) ≠ .star := by
  have hlen : (encodeParamEntry v).length = 2 + (encodeNatLE v).length := by
    simp [encodeParamEntry]; omega
  by_cases h0 : (encodeNatLE v).length = 0
  · have hnil : encodeNatLE v = [] := List.eq_nil_of_length_eq_zero h0
    simp [encodeParamEntry, hnil]
  · have hmem : (encodeParamEntry v)[(encodeParamEntry v).length - 1]'(by simp [encodeParamEntry]) ∈
        encodeNatLE v := by
      simp only [encodeParamEntry, List.getElem_append_right (show [StdSym.star, StdSym.zero].length ≤
        ([StdSym.star, StdSym.zero] ++ encodeNatLE v).length - 1 by simp; omega)]
      exact List.getElem_mem _
    exact encodeNatLE_no_star v _ hmem

/-- Exact position of the unique first `[.star, .star]` (`paramEnd`) in `encodeRaw P`. -/
theorem encodeParams_no_adj_star_inside (ps : List (List ℕ)) :
    let body := ps.flatMap encodeParamTable
    (∀ k (hk : k + 1 < body.length),
      ¬ (body[k]'(by omega) = .star ∧ body[k + 1]'hk = .star)) ∧
    (∀ (hpos : body.length > 0), body[body.length - 1]'(by omega) ≠ .star) := by
  have hEntry : ∀ v : ℕ,
      (∀ k (hk : k + 1 < (encodeParamEntry v).length),
        ¬ ((encodeParamEntry v)[k]'(by omega) = .star ∧ (encodeParamEntry v)[k + 1]'hk = .star)) ∧
      (encodeParamEntry v)[(encodeParamEntry v).length - 1]'(by simp [encodeParamEntry]) ≠ .star := by
    intro v
    refine ⟨?_, encodeParamEntry_last_ne_star v⟩
    intro k hk ⟨h1, h2⟩
    cases k with
    | zero => simp [encodeParamEntry] at h2
    | succ k' =>
      cases k' with
      | zero => simp [encodeParamEntry] at h1
      | succ k'' =>
        have hmem : (encodeParamEntry v)[k'' + 2]'(by omega) ∈ encodeNatLE v := by
          simp only [encodeParamEntry,
            List.getElem_append_right (show [StdSym.star, StdSym.zero].length ≤ k'' + 2 by simp)]
          exact List.getElem_mem _
        exact encodeNatLE_no_star v _ hmem h1
  have hTable : ∀ tbl : List ℕ,
      (∀ k (hk : k + 1 < (encodeParamTable tbl).length),
        ¬ ((encodeParamTable tbl)[k]'(by omega) = .star ∧ (encodeParamTable tbl)[k + 1]'hk = .star)) ∧
      (encodeParamTable tbl)[(encodeParamTable tbl).length - 1]'(by simp [encodeParamTable]) ≠ .star := by
    intro tbl
    have hflat : ∀ (xs : List ℕ),
        (∀ k (hk : k + 1 < (xs.flatMap encodeParamEntry).length),
          ¬ ((xs.flatMap encodeParamEntry)[k]'(by omega) = .star ∧
             (xs.flatMap encodeParamEntry)[k + 1]'hk = .star)) ∧
        (∀ (hpos : 0 < (xs.flatMap encodeParamEntry).length),
          (xs.flatMap encodeParamEntry)[(xs.flatMap encodeParamEntry).length - 1]'(by omega) ≠ .star) := by
      intro xs
      induction xs with
      | nil => simp
      | cons v rest ih =>
        have hv := hEntry v
        have hlen_v : 2 ≤ (encodeParamEntry v).length := by simp [encodeParamEntry]
        simp only [List.flatMap_cons]
        constructor
        · intro k hk ⟨h1, h2⟩
          by_cases hk1 : k + 1 < (encodeParamEntry v).length
          · rw [List.getElem_append_left (by omega)] at h1
            rw [List.getElem_append_left hk1] at h2
            exact hv.1 k hk1 ⟨h1, h2⟩
          · by_cases hk0 : k < (encodeParamEntry v).length
            · have hkeq : k = (encodeParamEntry v).length - 1 := by omega
              rw [List.getElem_append_left hk0] at h1
              have h1' : (encodeParamEntry v)[(encodeParamEntry v).length - 1]'(by omega) = .star := by
                convert h1 using 2; omega
              exact hv.2 h1'
            · rw [List.getElem_append_right (by omega)] at h1 h2
              have h2' : (rest.flatMap encodeParamEntry)[(k - (encodeParamEntry v).length) + 1]'(by
                  simp only [List.length_append] at hk; omega) = .star := by
                convert h2 using 2; omega
              exact ih.1 (k - (encodeParamEntry v).length) (by simp only [List.length_append] at hk; omega) ⟨h1, h2'⟩
        · intro hpos
          by_cases hrem : 0 < (rest.flatMap encodeParamEntry).length
          · simp only [List.length_append]
            rw [List.getElem_append_right (by omega)]
            have hne := ih.2 hrem
            convert hne using 2; omega
          · have hnil : rest.flatMap encodeParamEntry = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp only [hnil, List.append_nil]; exact hv.2
    have hf := hflat tbl
    unfold encodeParamTable
    constructor
    · intro k hk ⟨h1, h2⟩
      cases k with
      | zero => simp at h2
      | succ k' =>
        cases k' with
        | zero => simp at h1
        | succ k'' =>
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ k'' + 2 by simp)] at h1
          rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ k'' + 2 + 1 by simp)] at h2
          exact hf.1 k'' (by simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega) ⟨h1, h2⟩
    · by_cases hrem : 0 < (tbl.flatMap encodeParamEntry).length
      · have hidx_ge : [StdSym.star, StdSym.one].length ≤
            ([StdSym.star, StdSym.one] ++ tbl.flatMap encodeParamEntry).length - 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [List.getElem_append_right hidx_ge]
        have hne := hf.2 hrem
        have hidx_eq : ([StdSym.star, StdSym.one] ++ tbl.flatMap encodeParamEntry).length - 1 -
            [StdSym.star, StdSym.one].length = (tbl.flatMap encodeParamEntry).length - 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        simpa [hidx_eq] using hne
      · have hnil : tbl.flatMap encodeParamEntry = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hnil]
  -- Now induct over `ps`
  induction ps with
  | nil => simp
  | cons tbl rest ih =>
    have ht := hTable tbl
    have hlen_t : 2 ≤ (encodeParamTable tbl).length := by simp [encodeParamTable]
    simp only [List.flatMap_cons]
    constructor
    · intro k hk ⟨h1, h2⟩
      by_cases hk1 : k + 1 < (encodeParamTable tbl).length
      · rw [List.getElem_append_left (by omega)] at h1
        rw [List.getElem_append_left hk1] at h2
        exact ht.1 k hk1 ⟨h1, h2⟩
      · by_cases hk0 : k < (encodeParamTable tbl).length
        · have hkeq : k = (encodeParamTable tbl).length - 1 := by omega
          rw [List.getElem_append_left hk0] at h1
          have h1' : (encodeParamTable tbl)[(encodeParamTable tbl).length - 1]'(by omega) = .star := by
            convert h1 using 2; omega
          exact ht.2 h1'
        · rw [List.getElem_append_right (by omega)] at h1 h2
          have h2' : (rest.flatMap encodeParamTable)[(k - (encodeParamTable tbl).length) + 1]'(by
              simp only [List.length_append] at hk; omega) = .star := by
            convert h2 using 2; omega
          exact ih.1 (k - (encodeParamTable tbl).length) (by simp only [List.length_append] at hk; omega) ⟨h1, h2'⟩
    · intro hpos
      by_cases hrem : 0 < (rest.flatMap encodeParamTable).length
      · simp only [List.length_append]
        rw [List.getElem_append_right (by omega)]
        have hne := ih.2 hrem
        convert hne using 2; omega
      · have hnil : rest.flatMap encodeParamTable = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hnil, List.append_nil]; exact ht.2

/-- Exact byte offset of table `idx` inside `ps.flatMap encodeParamTable`. -/
def paramTableOff (ps : List (List ℕ)) (idx : ℕ) : ℕ :=
  ((ps.take idx).flatMap encodeParamTable).length

/-- Exact byte offset of entry `k` inside `tbl.flatMap encodeParamEntry`. -/
def paramEntryOff (tbl : List ℕ) (k : ℕ) : ℕ :=
  ((tbl.take k).flatMap encodeParamEntry).length

/-- Number of `[.star, .one]` headers strictly before position `x` inside `encodeParams ps`. -/
private lemma count_star_one_entry (v : ℕ) :
    ∀ k (hk : k + 1 < (encodeParamEntry v).length),
      ¬ ((encodeParamEntry v)[k]'(by omega) = .star ∧ (encodeParamEntry v)[k + 1]'hk = .one) := by
  intro k hk ⟨h1, h2⟩
  cases k with
  | zero => simp [encodeParamEntry] at h2
  | succ k' =>
    cases k' with
    | zero => simp [encodeParamEntry] at h1
    | succ k'' =>
      have hmem : (encodeParamEntry v)[k'' + 2]'(by omega) ∈ encodeNatLE v := by
        simp only [encodeParamEntry,
          List.getElem_append_right (show [StdSym.star, StdSym.zero].length ≤ k'' + 2 by simp)]
        exact List.getElem_mem _
      exact encodeNatLE_no_star v _ hmem h1

private lemma count_star_one_table (tbl : List ℕ) :
    (encodeParamTable tbl)[0]'(by simp [encodeParamTable]) = .star ∧
    (encodeParamTable tbl)[1]'(by simp [encodeParamTable]) = .one ∧
    (∀ k, 1 ≤ k → ∀ (hk : k + 1 < (encodeParamTable tbl).length),
      ¬ ((encodeParamTable tbl)[k]'(by omega) = .star ∧ (encodeParamTable tbl)[k + 1]'hk = .one)) := by
  refine ⟨by simp [encodeParamTable], by simp [encodeParamTable], ?_⟩
  have hflat : ∀ (xs : List ℕ) (k : ℕ) (hk : k + 1 < (xs.flatMap encodeParamEntry).length),
      ¬ ((xs.flatMap encodeParamEntry)[k]'(by omega) = .star ∧
         (xs.flatMap encodeParamEntry)[k + 1]'hk = .one) := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons v rest ih =>
      intro k hk ⟨h1, h2⟩
      have hlen_v : 2 ≤ (encodeParamEntry v).length := by simp [encodeParamEntry]
      simp only [List.flatMap_cons] at h1 h2 hk
      by_cases hk1 : k + 1 < (encodeParamEntry v).length
      · rw [List.getElem_append_left (by omega)] at h1
        rw [List.getElem_append_left hk1] at h2
        exact count_star_one_entry v k hk1 ⟨h1, h2⟩
      · by_cases hk0 : k < (encodeParamEntry v).length
        · have hkeq : k = (encodeParamEntry v).length - 1 := by omega
          rw [List.getElem_append_left hk0] at h1
          have h1' : (encodeParamEntry v)[(encodeParamEntry v).length - 1]'(by simp [encodeParamEntry]) = .star := by
            convert h1 using 2
            congr 1; omega
          exact encodeParamEntry_last_ne_star v h1'
        · rw [List.getElem_append_right (by omega)] at h1 h2
          have h2' : (rest.flatMap encodeParamEntry)[(k - (encodeParamEntry v).length) + 1]'(by
              simp only [List.length_append] at hk; omega) = .one := by
            convert h2 using 2; omega
          exact ih (k - (encodeParamEntry v).length) (by simp only [List.length_append] at hk; omega) ⟨h1, h2'⟩
  intro k hk1 hlt ⟨h1, h2⟩
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => simp [encodeParamTable] at h1
    | succ k'' =>
      unfold encodeParamTable at h1 h2 hlt
      rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ k'' + 2 by simp)] at h1
      rw [List.getElem_append_right (show [StdSym.star, StdSym.one].length ≤ k'' + 2 + 1 by simp)] at h2
      exact hflat tbl k'' (by simp only [List.length_append, List.length_cons, List.length_nil] at hlt; omega) ⟨h1, h2⟩

/-- Exact characterization of `[.star, .one]` table-header positions inside `ps.flatMap encodeParamTable`:
the `true` positions of `isTblHdr[i] := (0 < i ∧ i < body.length ∧ body[i-1] = .star ∧ body[i] = .one)`
are **EXACTLY** `{ paramTableOff ps idx + 1 | idx < ps.length }` (strictly increasing)! -/
theorem paramTableHdr_iff (ps : List (List ℕ)) (i : ℕ) (hi : i < (ps.flatMap encodeParamTable).length) :
    (0 < i ∧ (ps.flatMap encodeParamTable)[i - 1]'(by omega) = .star ∧
      (ps.flatMap encodeParamTable)[i]'hi = .one) ↔
    ∃ idx < ps.length, i = paramTableOff ps idx + 1 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons tbl rest ih =>
    have ht := count_star_one_table tbl
    have hlen_t : 2 ≤ (encodeParamTable tbl).length := by simp [encodeParamTable]
    simp only [List.flatMap_cons] at hi ⊢
    by_cases hlt : i < (encodeParamTable tbl).length
    · constructor
      · rintro ⟨hpos, h1, h2⟩
        rw [List.getElem_append_left (by omega)] at h1
        rw [List.getElem_append_left hlt] at h2
        by_cases hi1 : i = 1
        · exact ⟨0, by simp, by simp [paramTableOff, hi1]⟩
        · exfalso
          have h2' : (encodeParamTable tbl)[i - 1 + 1]'(by omega) = .one := by convert h2 using 2; omega
          exact ht.2.2 (i - 1) (by omega) (by omega) ⟨h1, h2'⟩
      · rintro ⟨idx, hidx, rfl⟩
        cases idx with
        | zero =>
          simp only [paramTableOff, List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact ⟨by omega, ht.1, ht.2.1⟩
        | succ idx' =>
          exfalso
          simp only [paramTableOff, List.take_succ_cons, List.flatMap_cons, List.length_append] at hlt
          omega
    · have hge : (encodeParamTable tbl).length ≤ i := by omega
      have hsub : i - (encodeParamTable tbl).length < (rest.flatMap encodeParamTable).length := by
        simp only [List.length_append] at hi; omega
      constructor
      · rintro ⟨hpos, h1, h2⟩
        by_cases heq : i = (encodeParamTable tbl).length
        · exfalso
          rw [List.getElem_append_left (by omega)] at h1
          have hne := (encodeParams_no_adj_star_inside [tbl]).2 (by simp; omega)
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hne
          exact hne (by convert h1 using 2; omega)
        · have hgt : (encodeParamTable tbl).length < i := by omega
          rw [List.getElem_append_right (by omega)] at h1
          rw [List.getElem_append_right hge] at h2
          have h1' : (rest.flatMap encodeParamTable)[(i - (encodeParamTable tbl).length) - 1]'(by omega) = .star := by
            convert h1 using 2; omega
          obtain ⟨idx', hidx', hEq⟩ := (ih (i - (encodeParamTable tbl).length) hsub).mp ⟨by omega, h1', h2⟩
          refine ⟨idx' + 1, by simp; omega, ?_⟩
          simp only [paramTableOff, List.take_succ_cons, List.flatMap_cons, List.length_append]
          unfold paramTableOff at hEq
          omega
      · rintro ⟨idx, hidx, rfl⟩
        cases idx with
        | zero =>
          simp only [paramTableOff, List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add] at hge
          omega
        | succ idx' =>
          have hidx' : idx' < rest.length := by simp at hidx; omega
          have hoff_eq : paramTableOff (tbl :: rest) (idx' + 1) + 1 - (encodeParamTable tbl).length =
              paramTableOff rest idx' + 1 := by
            simp only [paramTableOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
          obtain ⟨hp, h1, h2⟩ := (ih (paramTableOff rest idx' + 1) (by rw [← hoff_eq]; exact hsub)).mpr ⟨idx', hidx', rfl⟩
          have hpos : 0 < paramTableOff (tbl :: rest) (idx' + 1) + 1 := by omega
          refine ⟨hpos, ?_, ?_⟩
          · rw [List.getElem_append_right (by simp only [paramTableOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega)]
            convert h1 using 2
            simp only [paramTableOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
          · rw [List.getElem_append_right (by simp only [paramTableOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega)]
            convert h2 using 2

/-- Exact characterization of `[.star, .zero]` entry-header positions inside `tbl.flatMap encodeParamEntry`:
the `true` positions are **EXACTLY** `{ paramEntryOff tbl k + 1 | k < tbl.length }`! -/
theorem paramEntryHdr_iff (tbl : List ℕ) (i : ℕ) (hi : i < (tbl.flatMap encodeParamEntry).length) :
    (0 < i ∧ (tbl.flatMap encodeParamEntry)[i - 1]'(by omega) = .star ∧
      (tbl.flatMap encodeParamEntry)[i]'hi = .zero) ↔
    ∃ k < tbl.length, i = paramEntryOff tbl k + 1 := by
  induction tbl generalizing i with
  | nil => simp at hi
  | cons v rest ih =>
    have hlen_v : 2 ≤ (encodeParamEntry v).length := by simp [encodeParamEntry]
    simp only [List.flatMap_cons] at hi ⊢
    by_cases hlt : i < (encodeParamEntry v).length
    · constructor
      · rintro ⟨hpos, h1, h2⟩
        rw [List.getElem_append_left (by omega)] at h1
        rw [List.getElem_append_left hlt] at h2
        by_cases hi1 : i = 1
        · exact ⟨0, by simp, by simp [paramEntryOff, hi1]⟩
        · exfalso
          by_cases hi2 : i = 2
          · subst hi2; simp [encodeParamEntry] at h1
          · have hge3 : 3 ≤ i := by omega
            have hmem : (encodeParamEntry v)[i - 1]'(by omega) ∈ encodeNatLE v := by
              simp only [encodeParamEntry,
                List.getElem_append_right (show [StdSym.star, StdSym.zero].length ≤ i - 1 by simp; omega)]
              exact List.getElem_mem _
            exact encodeNatLE_no_star v _ hmem h1
      · rintro ⟨k, hk, rfl⟩
        cases k with
        | zero =>
          simp only [paramEntryOff, List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact ⟨by omega, by simp [encodeParamEntry], by simp [encodeParamEntry]⟩
        | succ k' =>
          exfalso
          simp only [paramEntryOff, List.take_succ_cons, List.flatMap_cons, List.length_append] at hlt
          omega
    · have hge : (encodeParamEntry v).length ≤ i := by omega
      have hsub : i - (encodeParamEntry v).length < (rest.flatMap encodeParamEntry).length := by
        simp only [List.length_append] at hi; omega
      constructor
      · rintro ⟨hpos, h1, h2⟩
        by_cases heq : i = (encodeParamEntry v).length
        · exfalso
          rw [List.getElem_append_left (by omega)] at h1
          have h1' : (encodeParamEntry v)[(encodeParamEntry v).length - 1]'(by simp [encodeParamEntry]) = .star := by
            convert h1 using 2
            congr 1; omega
          exact encodeParamEntry_last_ne_star v h1'
        · rw [List.getElem_append_right (by omega)] at h1
          rw [List.getElem_append_right hge] at h2
          have h1' : (rest.flatMap encodeParamEntry)[(i - (encodeParamEntry v).length) - 1]'(by omega) = .star := by
            convert h1 using 2; omega
          obtain ⟨k', hk', hEq⟩ := (ih (i - (encodeParamEntry v).length) hsub).mp ⟨by omega, h1', h2⟩
          refine ⟨k' + 1, by simp; omega, ?_⟩
          simp only [paramEntryOff, List.take_succ_cons, List.flatMap_cons, List.length_append]
          unfold paramEntryOff at hEq
          omega
      · rintro ⟨k, hk, rfl⟩
        cases k with
        | zero =>
          simp only [paramEntryOff, List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add] at hge
          omega
        | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have hoff_eq : paramEntryOff (v :: rest) (k' + 1) + 1 - (encodeParamEntry v).length =
              paramEntryOff rest k' + 1 := by
            simp only [paramEntryOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
          obtain ⟨hp, h1, h2⟩ := (ih (paramEntryOff rest k' + 1) (by rw [← hoff_eq]; exact hsub)).mpr ⟨k', hk', rfl⟩
          refine ⟨by omega, ?_, ?_⟩
          · rw [List.getElem_append_right (by simp only [paramEntryOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega)]
            convert h1 using 2
            simp only [paramEntryOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
          · rw [List.getElem_append_right (by simp only [paramEntryOff, List.take_succ_cons, List.flatMap_cons, List.length_append]; omega)]
            convert h2 using 2

/-- Helper: `delimRank` of a strictly increasing indicator `{ f 0 < f 1 < ... < f (m - 1) }`! -/
theorem delimRank_strictMono {W m : ℕ} (f : ℕ → ℕ) (v1 : Fin W → Bool)
    (hmono : ∀ a b, a < b → b < m → f a < f b)
    (hiff : ∀ i : Fin W, v1 i = true ↔ ∃ k < m, i.1 = f k) :
    ∀ k < m, ∀ (_hkW : f k < W), delimRank v1 (f k) = k := by
  intro k hk hkW
  unfold delimRank
  have hbij : (Finset.range (f k)).filter (fun j => if h : j < W then v1 ⟨j, h⟩ else false) =
      (Finset.range k).image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj_lt, hbj⟩
      have hjW : j < W := by omega
      simp only [hjW, dite_true] at hbj
      obtain ⟨r, hr, rfl⟩ := (hiff ⟨j, hjW⟩).mp hbj
      refine ⟨r, ?_, rfl⟩
      by_contra hge
      have hle : k ≤ r := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono k r hlt hr; omega
    · rintro ⟨r, hr, rfl⟩
      have hlt : f r < f k := hmono r k hr hk
      have hrW : f r < W := by omega
      refine ⟨hlt, ?_⟩
      simp only [hrW, dite_true]
      exact (hiff ⟨f r, hrW⟩).mpr ⟨r, by omega, rfl⟩
  rw [hbij, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have := hmono a b h1 (by omega); omega
    · have := hmono b a h2 (by omega); omega

/-! ## Section 4: Self-Terminating Conveyor (`BounceConv`) & Bounded Shift (`BoundedBjShift`) -/

/-! ### 4.1 Self-Terminating Bounce-Timed Conveyor (`BounceConvCell`) -/

instance : Fintype ConvCell := by
  let e : ConvCell ≃ Bool × Bool × Bool × Option Bool × Bool × Bool :=
    { toFun := fun c => (c.src, c.inSeg, c.trig, c.pkt, c.dst, c.filled)
      invFun := fun (a, b, c, d, f, g) => ⟨a, b, c, d, f, g⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Conveyor cell paired with a 1-bit round-trip bounce timer (`done0` at cell `0` at tick `2 * W`). -/
structure BounceConvCell where
  conv  : ConvCell
  goR   : Bool
  goL   : Bool
  done0 : Bool
  deriving DecidableEq

instance : Fintype BounceConvCell := by
  let e : BounceConvCell ≃ ConvCell × Bool × Bool × Bool :=
    { toFun := fun c => (c.conv, c.goR, c.goL, c.done0)
      invFun := fun (a, b, c, d) => ⟨a, b, c, d⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- One tick of the bounce timer component (`done0` latches at cell `0` at exact tick `2 * W`). -/
def bounceTimerStep (goR_L : Bool) (C_goR C_goL C_done0 : Bool) (R_isNone : Bool) (R_goL : Bool)
    (L_isNone : Bool) : Bool × Bool × Bool :=
  (goR_L, (C_goR && R_isNone) || R_goL, C_done0 || (C_goL && L_isNone))

def bounceConvStep (mir : Bool) (L : Option BounceConvCell) (C : BounceConvCell)
    (R : Option BounceConvCell) : BounceConvCell :=
  let conv' :=
    if mir then mirrorStep convStep (L.map BounceConvCell.conv) C.conv (R.map BounceConvCell.conv)
    else convStep (L.map BounceConvCell.conv) C.conv (R.map BounceConvCell.conv)
  let goR_L := match L with | some cL => cL.goR | none => false
  let goL_R := match R with | some cR => cR.goL | none => false
  let (gR, gL, d0) := bounceTimerStep goR_L C.goR C.goL C.done0 R.isNone goL_R L.isNone
  { conv := conv', goR := gR, goL := gL, done0 := d0 }

def bounceConvInit {W : ℕ} (cInit : Fin W → ConvCell) : Fin W → BounceConvCell :=
  fun i => { conv := cInit i, goR := decide (i.1 = 0), goL := false, done0 := false }

/-- Exact space-time trajectory of `bounceConvStep` (decoupling `conv` and timer!). -/
theorem bounceConv_exact (mir : Bool) {W : ℕ} (hW : 1 ≤ W) (cInit : Fin W → ConvCell) :
    ∀ (t : ℕ) (i : Fin W),
      let st := syncRun (bounceConvStep mir) (bounceConvInit cInit) t i
      st.conv = syncRun (if mir then mirrorStep convStep else convStep) cInit t i ∧
      st.goR = decide (i.1 = t) ∧
      st.goL = decide (t ≥ W ∧ i.1 + (t - W) = W - 1) ∧
      st.done0 = decide (i.1 = 0 ∧ 2 * W ≤ t) := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [syncRun, bounceConvInit, show ¬ (0 ≥ W) by omega, show ¬ (2 * W ≤ 0) by omega]
  | succ t ih =>
    intro i
    rw [syncRun_succ, syncRun_succ]
    generalize hcur : syncRun (bounceConvStep mir) (bounceConvInit cInit) t = cur at ih ⊢
    unfold syncStep bounceConvStep bounceTimerStep
    dsimp only
    have hconvL : (if h : 0 < i.1 then some (cur ⟨i.1 - 1, by omega⟩) else none).map BounceConvCell.conv =
        if h : 0 < i.1 then some (syncRun (if mir then mirrorStep convStep else convStep) cInit t ⟨i.1 - 1, by omega⟩) else none := by
      by_cases h : 0 < i.1
      · simp [h, (ih ⟨i.1 - 1, by omega⟩).1]
      · simp [h]
    have hconvR : (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none).map BounceConvCell.conv =
        if h : i.1 + 1 < W then some (syncRun (if mir then mirrorStep convStep else convStep) cInit t ⟨i.1 + 1, h⟩) else none := by
      by_cases h : i.1 + 1 < W
      · simp [h, (ih ⟨i.1 + 1, h⟩).1]
      · simp [h]
    have hconv : (if mir then mirrorStep convStep ((if h : 0 < i.1 then some (cur ⟨i.1 - 1, by omega⟩) else none).map BounceConvCell.conv)
          (cur i).conv ((if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none).map BounceConvCell.conv)
        else convStep ((if h : 0 < i.1 then some (cur ⟨i.1 - 1, by omega⟩) else none).map BounceConvCell.conv)
          (cur i).conv ((if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none).map BounceConvCell.conv)) =
        (if mir then mirrorStep convStep else convStep)
          (if h : 0 < i.1 then some (syncRun (if mir then mirrorStep convStep else convStep) cInit t ⟨i.1 - 1, by omega⟩) else none)
          (syncRun (if mir then mirrorStep convStep else convStep) cInit t i)
          (if h : i.1 + 1 < W then some (syncRun (if mir then mirrorStep convStep else convStep) cInit t ⟨i.1 + 1, h⟩) else none) := by
      rw [hconvL, hconvR, (ih i).1]; cases mir <;> rfl
    refine ⟨hconv, ?_, ?_, ?_⟩
    · -- `goR'`
      by_cases hi0 : 0 < i.1
      · simp only [hi0, dite_true, (ih ⟨i.1 - 1, by omega⟩).2.1]
        exact decide_eq_decide.mpr (by omega)
      · simp only [hi0, dite_false]
        symm; exact decide_eq_false (by omega)
    · -- `goL'`
      rw [(ih i).2.1]
      by_cases hiR : i.1 + 1 < W
      · simp only [hiR, dite_true, Option.isNone_some, Bool.and_false, Bool.false_or,
          (ih ⟨i.1 + 1, hiR⟩).2.2.1]
        exact decide_eq_decide.mpr (by omega)
      · simp only [hiR, dite_false, Option.isNone_none, Bool.and_true, Bool.or_false]
        exact decide_eq_decide.mpr (by omega)
    · -- `done0'`
      rw [(ih i).2.2.1, (ih i).2.2.2]
      by_cases hi0 : 0 < i.1
      · simp only [hi0, dite_true, Option.isNone_some, Bool.and_false, Bool.or_false]
        exact decide_eq_decide.mpr (by omega)
      · simp only [hi0, dite_false, Option.isNone_none, Bool.and_true]
        have hi0' : i.1 = 0 := by omega
        by_cases h2W : 2 * W ≤ t
        · simp [hi0', h2W, show 2 * W ≤ t + 1 by omega]
        · by_cases ht : t = 2 * W - 1
          · simp [hi0', ht, show ¬ (2 * W ≤ 2 * W - 1) by omega, show 2 * W - 1 ≥ W by omega,
              show 2 * W - 1 - W = W - 1 by omega, show 2 * W ≤ 2 * W - 1 + 1 by omega]
          · simp [hi0', h2W, show ¬ (t ≥ W ∧ t - W = W - 1) by omega, show ¬ (2 * W ≤ t + 1) by omega]

theorem bounceConv_done {W : ℕ} (hW : 1 ≤ W) (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W) :
    let run := syncRun (bounceConvStep false) (bounceConvInit (convInit src p len))
    (∀ t < 2 * W, (run t ⟨0, hW⟩).done0 = false) ∧
    (run (2 * W) ⟨0, hW⟩).done0 = true ∧
    (∀ i : Fin W,
      (run (2 * W) i).conv.filled = decide (i.1 < len) ∧
      (run (2 * W) i).conv.dst = if h : i.1 < len then src ⟨p + i.1, by omega⟩ else false) := by
  intro run
  have hex := bounceConv_exact false hW (convInit src p len)
  refine ⟨fun t ht => by simpa [run, show ¬ (2 * W ≤ t) by omega] using (hex t ⟨0, hW⟩).2.2.2,
    by simpa [run] using (hex (2 * W) ⟨0, hW⟩).2.2.2, fun i => ?_⟩
  have h1 := (hex (2 * W) i).1
  dsimp only [run]; rw [h1]
  exact conveyor_done src p len hpl (by omega) i

theorem bounceConvR_done {W : ℕ} (hW : 1 ≤ W) (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W) :
    let revSrc : Fin W → Bool := fun k => src ⟨W - 1 - k.1, by have := k.isLt; omega⟩
    let mInit : Fin W → ConvCell := fun j =>
      convInit revSrc (W - (p + len)) len ⟨W - 1 - j.1, by have := j.isLt; omega⟩
    let run := syncRun (bounceConvStep true) (bounceConvInit mInit)
    (∀ t < 2 * W, (run t ⟨0, hW⟩).done0 = false) ∧
    (run (2 * W) ⟨0, hW⟩).done0 = true ∧
    (∀ i : Fin W,
      (run (2 * W) i).conv.dst =
        (if h : W - len ≤ i.1 then src ⟨p + (i.1 - (W - len)), by have := i.isLt; omega⟩ else false) ∧
      (run (2 * W) i).conv.filled = decide (W - len ≤ i.1)) := by
  intro revSrc mInit run
  have hex := bounceConv_exact true hW mInit
  refine ⟨fun t ht => by simpa [run, show ¬ (2 * W ≤ t) by omega] using (hex t ⟨0, hW⟩).2.2.2,
    by simpa [run] using (hex (2 * W) ⟨0, hW⟩).2.2.2, fun i => ?_⟩
  have h1 := (hex (2 * W) i).1
  dsimp only [run]; rw [h1]
  exact conveyorR_done src p len hpl (by omega) i

/-! ### 4.2 Budget-Bounded Bijective Base-2 Shift (`BoundedBjShiftCell`) -/

/-- `BjShiftCell` augmented with a unary shift-budget track `bud` (initially `i < B`) and
`exceeded` flag (true at cell `0` iff `B ≤ N`). Terminates at exact tick `2 * min N B + 2 * W ≤ 4 * W`! -/
structure BoundedBjShiftCell where
  isZero   : Bool
  d        : Fin 3
  b        : Bool
  parity   : Bool
  val      : Bool
  val2     : Bool
  tok      : Option (Bool × Bool)
  bud      : Bool
  ended    : Bool
  stopR    : Bool
  done0    : Bool
  exceeded : Bool
  deriving DecidableEq

instance : Fintype BoundedBjShiftCell := by
  let e : BoundedBjShiftCell ≃
      Bool × Fin 3 × Bool × Bool × Bool × Bool × Option (Bool × Bool) × Bool × Bool × Bool × Bool × Bool :=
    { toFun := fun c => (c.isZero, c.d, c.b, c.parity, c.val, c.val2, c.tok, c.bud, c.ended, c.stopR, c.done0, c.exceeded)
      invFun := fun (iz, d, b, pa, v, v2, tk, bu, ed, sR, d0, ex) => ⟨iz, d, b, pa, v, v2, tk, bu, ed, sR, d0, ex⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

def boundedBjShiftStep (mode : ShiftMode)
    (L : Option BoundedBjShiftCell) (C : BoundedBjShiftCell) (R : Option BoundedBjShiftCell) :
    BoundedBjShiftCell :=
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
  -- `bud` shifts left by 1 on every even tick (`!C.parity`)
  let bud' : Bool := if inject then (match R with | some cR => cR.bud | none => false) else C.bud
  -- Shift-wave token arrival: identical to `bjShiftStep`, gated at cell 0 by `C.bud`!
  let incTok : Option (Bool × Bool) :=
    if C.isZero then
      if inject && decide (C.d ≠ 0) && C.bud then
        match mode with
        | .shiftLeft    => some (false, false)
        | .shiftRight   => some (false, false)
        | .fillMask     => some (true, false)
        | .consumeDelim => some (false, false)
      else none
    else
      L.bind BoundedBjShiftCell.tok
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
  let stop0 : Bool := C.isZero && inject && !C.ended && (decide (C.d = 0) || !C.bud)
  let ended' : Bool := C.ended || stop0
  let stopR' : Bool :=
    if C.isZero then stop0
    else match L with | some cL => cL.stopR | none => false
  let done0' : Bool :=
    C.done0 || (match R with | some cR => cR.done0 | none => C.stopR)
  let exceeded' : Bool := C.exceeded || (stop0 && !C.bud)
  { C with d := d', b := b', parity := !C.parity, val := val', val2 := val2',
           tok := tok', bud := bud', ended := ended', stopR := stopR', done0 := done0',
           exceeded := exceeded' }

def boundedBjShiftInit {W : ℕ} (st : BjState) (v1 v2 : Fin W → Bool) (B : ℕ) :
    Fin W → BoundedBjShiftCell :=
  fun i =>
    { isZero := decide (i.1 = 0), d := st.d i.1, b := st.b i.1, parity := false,
      val := v1 i, val2 := v2 i, tok := none, bud := decide (i.1 < B),
      ended := false, stopR := false, done0 := false, exceeded := false }

/-- Helper: `natVal W (fun i => Nat.testBit m i) = m` for all `m < 2^W`. -/
theorem natVal_testBit (W m : ℕ) (hm : m < 2 ^ W) :
    natVal W (fun i => Nat.testBit m i) = m := by
  induction W generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    subst this; unfold natVal; simp
  | succ W ih =>
    unfold natVal
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.testBit_zero, pow_succ, mul_comm _ 2]
    have hsum : ∑ x ∈ Finset.range W, (if Nat.testBit m (x + 1) = true then 2 * 2 ^ x else 0) =
        2 * natVal W (fun x => Nat.testBit (m / 2) x) := by
      unfold natVal
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hsum, ih (m / 2) (by rw [pow_succ] at hm; omega)]
    by_cases hodd : m % 2 = 1
    · have : decide (m % 2 = 1) = true := by simp [hodd]
      simp [this]; omega
    · have : decide (m % 2 = 1) = false := by simp [hodd]
      simp [this]; omega

/-- Track `parity`, `d`, `b`, and `bud` of `boundedBjShiftStep` against `bjIter` (for `B ≤ W`)! -/
private lemma boundedBjShift_tracks {W : ℕ} (mode : ShiftMode) (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (v1 v2 : Fin W → Bool) {B : ℕ} (hBW : B ≤ W) :
    ∀ (t : ℕ) (i : Fin W),
      let c := syncRun (boundedBjShiftStep mode) (boundedBjShiftInit st0 v1 v2 B) t i
      c.isZero = decide (i.1 = 0) ∧
      c.parity = decide (t % 2 = 1) ∧
      c.d = (bjIter st0 t).d i.1 ∧
      c.b = (bjIter st0 t).b i.1 ∧
      c.bud = decide (i.1 + (t + 1) / 2 < B) := by
  intro t
  induction t with
  | zero => intro i; simp [syncRun, boundedBjShiftInit, bjIter]
  | succ t ih =>
    intro i
    rw [syncRun_succ]
    generalize hcur : syncRun (boundedBjShiftStep mode) (boundedBjShiftInit st0 v1 v2 B) t = cur at ih ⊢
    unfold syncStep boundedBjShiftStep
    dsimp only
    obtain ⟨hiz, hpar, hd, hb, hbud⟩ := ih i
    have hpar' : (!((cur i).parity)) = decide ((t + 1) % 2 = 1) := by
      rw [hpar]
      by_cases hm : t % 2 = 1
      · simp [hm, show ¬ ((t + 1) % 2 = 1) by omega]
      · simp [hm, show (t + 1) % 2 = 1 by omega]
    have hbud' : (if !(cur i).parity = true then
          match (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none) with
          | some cR => cR.bud | none => false
        else (cur i).bud) = decide (i.1 + (t + 1 + 1) / 2 < B) := by
      rw [hpar]
      by_cases hm : t % 2 = 1
      · simp only [hm, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hbud]
        exact decide_eq_decide.mpr (by omega)
      · simp only [hm, decide_false]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, dite_true, (ih ⟨i.1 + 1, hiR⟩).2.2.2.2]
          exact decide_eq_decide.mpr (by omega)
        · simp only [hiR, dite_false]
          symm; exact decide_eq_false (by omega)
    have hbj := bjShift_tracks_bjIter mode st0 hV hb0 hb1 v1 v2
    have hbj_t := hbj t
    have hbj_s := hbj (t + 1) i
    rw [syncRun_succ] at hbj_s
    generalize hcurM : syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2) t = curM at hbj_t hbj_s
    have hdb_eq : ∀ j : Fin W, (cur j).isZero = (curM j).isZero ∧ (cur j).parity = (curM j).parity ∧
        (cur j).d = (curM j).d ∧ (cur j).b = (curM j).b := fun j =>
      ⟨(ih j).1.trans (hbj_t j).1.symm,
       (ih j).2.1.trans (by rw [(hbj_t j).2.1]; by_cases hm : t % 2 = 1 <;> simp [hm]),
       (ih j).2.2.1.trans (hbj_t j).2.2.1.symm, (ih j).2.2.2.1.trans (hbj_t j).2.2.2.symm⟩
    have hstep_d : (syncStep (bjShiftStep mode) curM i).d = (bjIter st0 (t + 1)).d i.1 := hbj_s.2.2.1
    have hstep_b : (syncStep (bjShiftStep mode) curM i).b = (bjIter st0 (t + 1)).b i.1 := hbj_s.2.2.2
    unfold syncStep bjShiftStep at hstep_d hstep_b
    dsimp only at hstep_d hstep_b
    have hR_d : (match (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none) with
          | some cR => cR.d | none => 0) =
        (match (if h : i.1 + 1 < W then some (curM ⟨i.1 + 1, h⟩) else none) with
          | some cR => cR.d | none => 0) := by
      by_cases h : i.1 + 1 < W
      · simp [h, (hdb_eq ⟨i.1 + 1, h⟩).2.2.1]
      · simp [h]
    have ⟨hiz_i, hp_i, hd_i, hb_i⟩ := hdb_eq i
    refine ⟨hiz, hpar', ?_, ?_, hbud'⟩
    · rw [← hstep_d, hiz_i, hp_i, hd_i, hb_i, hR_d]; rfl
    · rw [← hstep_b]
      by_cases hi0 : 0 < i.1
      · simp only [hi0, dite_true]
        have ⟨hizL, hpL, hdL, hbL⟩ := hdb_eq ⟨i.1 - 1, by omega⟩
        rw [hizL, hpL, hdL, hbL, hd_i]
      · simp [hi0]

/-- **Exactness of Budget-Bounded `BoundedBjShift` (`boundedBjShift_exact`):**
For ANY `N : ℕ` and budget `B ≤ W` (`1 ≤ W`), starting from valid `BjState` `st0` of value `N`:
1. `done0` at cell `0` FIRST becomes `true` at exact tick `K = 2 * min N B + 2 * W ≤ 4 * W`!
2. `exceeded` at cell `0` at tick `K` equals `decide (B ≤ N)`!
3. Every cell `i : Fin W` holds the exact `shiftApply` / `consumeDelim` result for `min N B`! -/
theorem boundedBjShift_exact (mode : ShiftMode) {W N B : ℕ} (hW : 1 ≤ W) (hBW : B ≤ W)
    (st0 : BjState) (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (hval : bjVal W st0 = (N : ℤ)) (v1 v2 : Fin W → Bool) :
    let M := min N B
    let K := 2 * M + 2 * W
    let run := syncRun (boundedBjShiftStep mode) (boundedBjShiftInit st0 v1 v2 B)
    (∀ t < K, (run t ⟨0, hW⟩).done0 = false) ∧
    (run K ⟨0, hW⟩).done0 = true ∧
    (run K ⟨0, hW⟩).exceeded = decide (B ≤ N) ∧
    (∀ i : Fin W,
      match mode with
      | .consumeDelim =>
          (run K i).val = decide (v1 i = true ∧ M ≤ delimRank v1 i.1)
      | _ =>
          ((run K i).val, (run K i).val2) = shiftApply mode v1 v2 M i) := by
  intro M K run
  -- Construct an equivalent valid `BjState` `stM` of exact value `M = min N B < 2^W` via `binToBj_spec`!
  have hMlt : M < 2 ^ W := lt_of_le_of_lt (le_trans (Nat.min_le_right N B) hBW) Nat.lt_two_pow_self
  let bitsM : Fin W → Bool := fun i => Nat.testBit M i.1
  have hbin := binToBj_spec bitsM
  let step1 := (sweepFoldL hasAboveStep false (fun i => (bitsM i, false))).1
  let step2 := (sweepFoldR (fun (r : Bool × Bool × Fin 3) (c : Bool) =>
      let (d', c') := binToBjStep (r.1, r.2.1) c; ((r.1, r.2.1, d'), c'))
      false (fun i => (bitsM i, (step1 i).2, (0 : Fin 3)))).1
  let stM : BjState := ⟨fun i => if h : i < W then (step2 ⟨i, h⟩).2.2 else 0, fun _ => false⟩
  have hVM : BjValid W stM := hbin.1
  have hb0M : stM.b 0 = false := hbin.2.1
  have hb1M : stM.b 1 = false := hbin.2.2.1
  have hvalM : bjVal W stM = (M : ℤ) := by
    rw [hbin.2.2.2]
    congr 1
    have heq : (fun i => if h : i < W then bitsM ⟨i, h⟩ else false) =
        (fun i => if i < W then Nat.testBit M i else false) := by
      funext i; split_ifs <;> rfl
    have hnat : natVal W (fun i => if h : i < W then bitsM ⟨i, h⟩ else false) =
        natVal W (fun i => Nat.testBit M i) := by
      unfold natVal; apply Finset.sum_congr rfl; intro i hi
      have hlt : i < W := Finset.mem_range.mp hi
      simp [hlt, bitsM]
    rw [hnat, natVal_testBit W M hMlt]
  -- Compare `run` (`boundedBjShiftStep` on `st0, B`) with `runM` (`bjShiftStep` on `stM`)!
  let runM := syncRun (bjShiftStep mode) (bjShiftInit stM v1 v2)
  have htrB := boundedBjShift_tracks mode st0 hV hb0 hb1 v1 v2 hBW
  have htrM := bjShift_tracks_bjIter mode stM hVM hb0M hb1M v1 v2
  have hd0B := bjIter_d0_even st0 hV hb0 hb1 hval
  have hd0M := bjIter_d0_even stM hVM hb0M hb1M hvalM
  -- Cell-0 `fire0` matches `runM` at every tick, so `(val, val2, tok)` are IDENTICAL to `runM`,
  -- while `(ended, stopR, done0, exceeded)` follow the exact closed-form space-time equations!
  have hcouple : ∀ (t : ℕ),
      (∀ i : Fin W,
        (run t i).val = (runM t i).val ∧
        (run t i).val2 = (runM t i).val2 ∧
        (run t i).tok = (runM t i).tok ∧
        (run t i).stopR = decide (t = 2 * M + 1 + i.1) ∧
        (run t i).done0 = decide (2 * M + 2 * W - i.1 ≤ t)) ∧
      ((run t ⟨0, hW⟩).ended = decide (2 * M < t)) ∧
      ((run t ⟨0, hW⟩).exceeded = decide (B ≤ N ∧ 2 * M < t)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => ?_, by simp [run, boundedBjShiftInit], by simp [run, boundedBjShiftInit]⟩
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · change false = decide (0 = 2 * M + 1 + i.1); simp [show ¬ (0 = 2 * M + 1 + i.1) by omega]
      · change false = decide (2 * M + 2 * W - i.1 ≤ 0); simp [show ¬ (2 * M + 2 * W - i.1 ≤ 0) by omega]
    | succ t ih =>
      obtain ⟨ih_all, ih_end0, ih_ex0⟩ := ih
      have hfire0_eq :
          (!(run t ⟨0, hW⟩).parity && decide ((run t ⟨0, hW⟩).d ≠ 0) && (run t ⟨0, hW⟩).bud) =
          (!(runM t ⟨0, hW⟩).parity && decide ((runM t ⟨0, hW⟩).d ≠ 0)) := by
        obtain ⟨_, hparB, hdB, _, hbudB⟩ := htrB t ⟨0, hW⟩
        obtain ⟨_, hparM, hdM, _⟩ := htrM t ⟨0, hW⟩
        rw [hparB, hparM, hdB, hdM, hbudB]
        by_cases hm : t % 2 = 1
        · simp [hm]
        · have ht2 : t = 2 * (t / 2) := by omega
          have hmod0 : t % 2 = 0 := by omega
          have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hdB' : ((bjIter st0 t).d 0 = 0) ↔ N ≤ t / 2 := by
            have h := hd0B (t / 2); rw [← ht2] at h
            constructor
            · intro hc; by_contra hlt; exact h.mpr (by omega) hc
            · intro hge; by_contra hne; have := h.mp hne; omega
          have hdM' : ((bjIter stM t).d 0 = 0) ↔ M ≤ t / 2 := by
            have h := hd0M (t / 2); rw [← ht2] at h
            constructor
            · intro hc; by_contra hlt; exact h.mpr (by omega) hc
            · intro hge; by_contra hne; have := h.mp hne; omega
          simp only [hmod0, Nat.zero_add, hdiv]
          by_cases hlt : t / 2 < M
          · have h1 : ¬ (N ≤ t / 2) := by dsimp only [M] at hlt; omega
            have h2 : t / 2 < B := by dsimp only [M] at hlt; omega
            have h3 : ¬ (M ≤ t / 2) := by omega
            simp [hdB', hdM', h1, h2, h3]
          · have h3 : M ≤ t / 2 := by omega
            by_cases h1 : N ≤ t / 2
            · simp [hdB', hdM', h1, h3]
            · have h2 : ¬ (t / 2 < B) := by dsimp only [M] at h3; omega
              simp [hdB', hdM', h1, h2, h3]
      have hstop0_eq :
          ((run t ⟨0, hW⟩).isZero && !(run t ⟨0, hW⟩).parity && !(run t ⟨0, hW⟩).ended &&
            (decide ((run t ⟨0, hW⟩).d = 0) || !(run t ⟨0, hW⟩).bud)) =
          decide (t = 2 * M) := by
        obtain ⟨hizB, hparB, hdB, _, hbudB⟩ := htrB t ⟨0, hW⟩
        rw [hizB, hparB, hdB, hbudB, ih_end0]
        simp only [decide_true, Bool.true_and, Nat.zero_add]
        by_cases hlt : 2 * M < t
        · simp [hlt, show ¬ (t = 2 * M) by omega]
        · by_cases heq : t = 2 * M
          · subst heq
            have h1 : (2 * M) % 2 = 0 := by omega
            have h2 : (2 * M + 1) / 2 = M := by omega
            have hd0' := hd0B M
            have hor : (decide ((bjIter st0 (2 * M)).d 0 = 0) || !decide (M < B)) = true := by
              by_cases hNB : N ≤ B
              · have hMN : M = N := Nat.min_eq_left hNB
                have hdzero : (bjIter st0 (2 * M)).d 0 = 0 := by
                  by_contra hne; have := hd0'.mp hne; omega
                simp [hdzero]
              · have hMB : M = B := Nat.min_eq_right (by omega); simp [hMB]
            simp [h1, h2, hor]
          · have hltM : t < 2 * M := by omega
            by_cases hm : t % 2 = 1
            · simp [hm, heq]
            · have ht2 : t = 2 * (t / 2) := by omega
              have hdiv : (t + 1) / 2 = t / 2 := by omega
              have hltN : t / 2 < N := by dsimp only [M] at hltM; omega
              have hltB : t / 2 < B := by dsimp only [M] at hltM; omega
              have hd0' : (bjIter st0 t).d 0 ≠ 0 := by
                have h := (hd0B (t / 2)).mpr hltN; rw [← ht2] at h; exact h
              simp [hm, hdiv, hd0', hltB, heq]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        have hinc_eq :
            (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0) && (run t i).bud) = true then
                match mode with
                | .shiftLeft => some (false, false) | .shiftRight => some (false, false)
                | .fillMask => some (true, false) | .consumeDelim => some (false, false)
              else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BoundedBjShiftCell.tok) =
            (if (runM t i).isZero = true then
              if (!(runM t i).parity && decide ((runM t i).d ≠ 0)) = true then
                match mode with
                | .shiftLeft => some (false, false) | .shiftRight => some (false, false)
                | .fillMask => some (true, false) | .consumeDelim => some (false, false)
              else none
            else (if h : 0 < i.1 then some (runM t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) := by
          obtain ⟨hizB, _, _, _, _⟩ := htrB t i
          obtain ⟨hizM, _, _, _⟩ := htrM t i
          rw [hizB, hizM]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            subst hi_eq; simp only [decide_true, ite_true, hfire0_eq]
          · have hpos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hpos, dite_true,
              Option.bind_some, (ih_all ⟨i.1 - 1, by omega⟩).2.2.1]
        have hR_val : (match (if h : i.1 + 1 < W then some (run t ⟨i.1 + 1, h⟩) else none) with
              | some cR => cR.val | none => false) =
            (match (if h : i.1 + 1 < W then some (runM t ⟨i.1 + 1, h⟩) else none) with
              | some cR => cR.val | none => false) := by
          by_cases h : i.1 + 1 < W
          · simp [h, (ih_all ⟨i.1 + 1, h⟩).1]
          · simp [h]
        obtain ⟨hizB, _, _, _, _⟩ := htrB t i
        obtain ⟨hv, hv2, _, hsR, hd0⟩ := ih_all i
        have hstepB : run (t + 1) i = syncStep (boundedBjShiftStep mode) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        have hstepM : runM (t + 1) i = syncStep (bjShiftStep mode) (runM t) i := by
          dsimp only [runM]; rw [syncRun_succ]
        rw [hstepB, hstepM]
        unfold syncStep boundedBjShiftStep bjShiftStep
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hinc_eq, hv, hv2, hR_val]; rfl
        · rw [hinc_eq, hv, hv2, hR_val]; rfl
        · rw [hinc_eq, hv, hv2, hR_val]; rfl
        · -- `stopR'`
          rw [hizB]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            subst hi_eq
            simp only [decide_true, ite_true, Bool.true_and]
            have hst := hstop0_eq; rw [(htrB t ⟨0, hW⟩).1] at hst
            simp only [decide_true, Bool.true_and] at hst
            rw [hst]; exact decide_eq_decide.mpr (by omega)
          · have hpos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hpos, dite_true,
              (ih_all ⟨i.1 - 1, by omega⟩).2.2.2.1]
            exact decide_eq_decide.mpr (by omega)
        · -- `done0'`
          rw [hd0]
          by_cases hiR : i.1 + 1 < W
          · simp only [hiR, dite_true, (ih_all ⟨i.1 + 1, hiR⟩).2.2.2.2]
            by_cases h1 : 2 * M + 2 * W - i.1 ≤ t
            · simp [h1, show 2 * M + 2 * W - i.1 ≤ t + 1 by omega]
            · by_cases h2 : 2 * M + 2 * W - (i.1 + 1) ≤ t
              · simp [h1, h2, show 2 * M + 2 * W - i.1 ≤ t + 1 by omega]
              · simp [h1, h2, show ¬ (2 * M + 2 * W - i.1 ≤ t + 1) by omega]
          · simp only [hiR, dite_false, hsR]
            have hiW : i.1 = W - 1 := by omega
            by_cases h1 : 2 * M + 2 * W - i.1 ≤ t
            · simp [h1, show 2 * M + 2 * W - i.1 ≤ t + 1 by omega]
            · by_cases h2 : t = 2 * M + 1 + i.1
              · simp only [h2, decide_true, Bool.or_true]
                symm; exact decide_eq_true (by omega)
              · simp [h1, h2, show ¬ (2 * M + 2 * W - i.1 ≤ t + 1) by omega]
      · -- `ended` at cell `0`
        have hstepB : run (t + 1) ⟨0, hW⟩ = syncStep (boundedBjShiftStep mode) (run t) ⟨0, hW⟩ := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstepB]; unfold syncStep boundedBjShiftStep; dsimp only
        rw [hstop0_eq, ih_end0]
        by_cases h1 : 2 * M < t
        · simp [h1, show 2 * M < t + 1 by omega]
        · by_cases h2 : t = 2 * M
          · simp [h2]
          · simp [h1, h2, show ¬ (2 * M < t + 1) by omega]
      · -- `exceeded` at cell `0`
        have hstepB : run (t + 1) ⟨0, hW⟩ = syncStep (boundedBjShiftStep mode) (run t) ⟨0, hW⟩ := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstepB]; unfold syncStep boundedBjShiftStep; dsimp only
        rw [ih_ex0, hstop0_eq, (htrB t ⟨0, hW⟩).2.2.2.2]
        simp only [Nat.zero_add]
        by_cases heq : t = 2 * M
        · subst heq
          have hdiv : (2 * M + 1) / 2 = M := by omega
          simp only [hdiv, lt_irrefl, and_false, decide_false, Bool.false_or, decide_true, Bool.true_and]
          by_cases hBN : B ≤ N
          · have hMB : M = B := Nat.min_eq_right hBN
            simp [hBN, hMB]
          · have hMN : M = N := Nat.min_eq_left (by omega)
            simp [hBN, hMN, show N < B by omega]
        · simp only [heq, decide_false, Bool.false_and, Bool.or_false]
          exact decide_eq_decide.mpr (by omega)
  have hbjM := bjShift_exact mode hW stM hVM hb0M hb1M hvalM v1 v2
  refine ⟨fun t ht => ?_, ?_, ?_, fun i => ?_⟩
  · dsimp only [K] at ht
    rw [(hcouple t).1 ⟨0, hW⟩ |>.2.2.2.2]; simp; exact ht
  · rw [(hcouple K).1 ⟨0, hW⟩ |>.2.2.2.2]; simp [K]
  · rw [(hcouple K).2.2]; simp [K, show 2 * M < 2 * M + 2 * W by omega]
  · have hci := (hcouple K).1 i
    have hmi := hbjM.2.2 i
    cases mode <;> simp only [hci.1, hci.2.1] <;> exact hmi

end Gacs.Sec09.Interpreter
