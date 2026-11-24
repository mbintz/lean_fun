import Gacs.Sec09.TapeMachine

/-!
# Theorem 9.1, part 1: definition of the universal medium `Univ.univMedium`

The concrete fixed-alphabet efficiently universal standard computing medium: program encoding
(`encodeProg`, `progLen`), per-stage cell states (`S1State`–`S4State`, `UnivCell`), the stage
step functions (`stepS1`–`stepS4`), the transition `univTr`, and `univMedium`.

The proof that `univMedium` is efficiently universal is split over `Gacs.Sec09.Univ.Stage1`
through `Gacs.Sec09.Univ.Stage4`, and assembled in `Gacs.Sec09.Univ.Theorem91`.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ## Concrete Fixed-Alphabet Efficiently Universal 1D Computing Medium (Theorem 9.1)

We construct a concrete finite-alphabet 1D `ComputingMedium UnivCell` (`univMedium`) and prove
`theorem_9_1 : EfficientlyUniversal univMedium` with repaired time `d * (s + t)`.

The architecture has four decoupled, one-way dataflow stages over `[0, L * s]` (colony width `L`,
`s - 1` complete colonies `[(k - 1) * L + 1, k * L]` plus an `(L - 1)`-cell right stub):
1. **Stage 1 (`S1State`):** Single-head copier scans `prog` on `[1, L]` (labeling `ProgMeta`:
   `progBit`, `isStart`, `isEnd`, `isEven`, `isSlotStart`, `slotKind`), copies `ProgMeta`
   periodically into `[1, L * s - 1]`, and marks `isFirstCol`, `isLastCol`, `isStub`.
2. **Stage 2 (`S2State`):** Collision-free 2-lane U-turn conveyor (`wakeX`, `lane1`, `lane2`)
   delivers `X[k - 1]` to colony `k`'s `isEnd` cell `k * L`, then `goSimL` carries `X[k - 1]`
   to colony `k`'s `isStart` cell and triggers Stage 3 at cell `1`.
3. **Stage 3 (`S3State`):** Wavefront-skewed simulation (`T(k, r) = T_sim0 + 2L + (k - 1)L + 6Lr`):
   each step of `M` takes `6 * L` ticks via speed-1 `(base, val)` + speed-`1/3` `probe` matching
   (`u_0 + 4q + 2j = u_0 + 6j ↔ j = q`), `evalW` table scan, and speed-1 `(tokBaseL/R, tokValL)`
   collision landing `curState` at offset `2 * d` in `hdr0` while delivering `M.output(b_k)` to `isEnd`.
4. **Stage 4 (`S4State`):** Monotonic left-to-right output compaction (`relR` + speed-1 `outPkt`
   stopping at cell `k`) followed by speed-`1/2` `padL` bounce filling `[s, L * s - 1]` with `.zero`.
-/

namespace Univ

/-- Bijective 2-bit encoding of `StdSym`. -/
def symToBits : StdSym → Bool × Bool
  | .star => (false, false)
  | .zero => (false, true)
  | .one  => (true,  false)
  | .hash => (true,  true)

def bitsToSym : Bool × Bool → StdSym
  | (false, false) => .star
  | (false, true)  => .zero
  | (true,  false) => .one
  | (true,  true)  => .hash

@[simp] theorem bitsToSym_symToBits (a : StdSym) : bitsToSym (symToBits a) = a := by
  cases a <;> rfl

/-- Slot kinds inside a width-`L` colony of `univMedium`. -/
inductive USlotKind : Type
  | hdr0 | hdr1 | hdr2 | hdr3 | hdr4 | hdr5
  | tblA | tblB | tblC | tblD | colEnd
  deriving DecidableEq, Repr

def USlotKind.next : USlotKind → USlotKind
  | .hdr0   => .hdr1
  | .hdr1   => .hdr2
  | .hdr2   => .hdr3
  | .hdr3   => .hdr4
  | .hdr4   => .hdr5
  | .hdr5   => .tblA
  | .tblA   => .tblB
  | .tblB   => .tblC
  | .tblC   => .tblD
  | .tblD   => .tblA
  | .colEnd => .colEnd

def USlotKind.toFin : USlotKind → Fin 11
  | .hdr0 => 0 | .hdr1 => 1 | .hdr2 => 2 | .hdr3 => 3 | .hdr4 => 4 | .hdr5 => 5
  | .tblA => 6 | .tblB => 7 | .tblC => 8 | .tblD => 9 | .colEnd => 10

def USlotKind.ofFin : Fin 11 → USlotKind
  | ⟨0, _⟩ => .hdr0 | ⟨1, _⟩ => .hdr1 | ⟨2, _⟩ => .hdr2 | ⟨3, _⟩ => .hdr3
  | ⟨4, _⟩ => .hdr4 | ⟨5, _⟩ => .hdr5 | ⟨6, _⟩ => .tblA | ⟨7, _⟩ => .tblB
  | ⟨8, _⟩ => .tblC | ⟨9, _⟩ => .tblD | ⟨10, _⟩ => .colEnd

instance : Fintype USlotKind :=
  Fintype.ofEquiv (Fin 11)
    { toFun := USlotKind.ofFin, invFun := USlotKind.toFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Which header slot encodes `M.initCell sym` (`sym ∈ {.zero, .one, .star}`). -/
def targetHdr : StdSym → USlotKind
  | .zero => .hdr0
  | .one  => .hdr1
  | _     => .hdr2

/-- Static per-cell metadata tiled periodically by Stage 1. -/
structure ProgMeta where
  progBit     : Bool
  isStart     : Bool
  isEnd       : Bool
  isEven      : Bool
  isSlotStart : Bool
  slotKind    : USlotKind
  deriving DecidableEq, Repr

def defaultMeta : ProgMeta :=
  ⟨false, false, false, false, false, .colEnd⟩

instance : Fintype ProgMeta :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × USlotKind)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun m => ⟨m.progBit, m.isStart, m.isEnd, m.isEven, m.isSlotStart, m.slotKind⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Encode a `Fin N → Bool` slot into `2 * N` symbols in `{.zero, .one}`:
even indices hold `f j`, odd indices hold `1` iff `j = N - 1` (slot-end marker). -/
def encodeSlot (N : ℕ) (f : Fin N → Bool) : List StdSym :=
  List.ofFn fun i : Fin (2 * N) =>
    if h : i.1 % 2 = 0 then
      if f ⟨i.1 / 2, by omega⟩ then .one else .zero
    else
      if i.1 / 2 + 1 = N then .one else .zero

def encodeOneHot (N : ℕ) (k : Fin N) : List StdSym :=
  encodeSlot N (fun j => j == k)

theorem encodeSlot_length (N : ℕ) (f : Fin N → Bool) :
    (encodeSlot N f).length = 2 * N := by
  simp [encodeSlot]

theorem encodeSlot_getElem (N : ℕ) (f : Fin N → Bool) (i : ℕ) (hi : i < 2 * N) :
    (encodeSlot N f)[i]'(by rw [encodeSlot_length]; exact hi) =
      if h : i % 2 = 0 then
        if f ⟨i / 2, by omega⟩ then .one else .zero
      else
        if i / 2 + 1 = N then .one else .zero := by
  simp [encodeSlot]

theorem encodeSlot_no_star_hash (N : ℕ) (f : Fin N → Bool) (a : StdSym)
    (ha : a ∈ encodeSlot N f) : a = .zero ∨ a = .one := by
  simp only [encodeSlot, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  split_ifs <;> simp

/-- Slot kind at slot index `s` (`0..5` = `hdr0..hdr5`, `6 + 4m + r` = `tblA/B/C/D`). -/
def slotKindOf : ℕ → USlotKind
  | 0 => .hdr0 | 1 => .hdr1 | 2 => .hdr2 | 3 => .hdr3 | 4 => .hdr4 | 5 => .hdr5
  | s + 6 =>
    match s % 4 with
    | 0 => .tblA | 1 => .tblB | 2 => .tblC | _ => .tblD

theorem slotKindOf_succ (s : ℕ) : (slotKindOf s).next = slotKindOf (s + 1) := by
  match s with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | k + 6 =>
    simp only [slotKindOf]
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, USlotKind.next, show (k + 1) % 4 = (k % 4 + 1) % 4 by omega]

/-- The `s`-th `Fin N → Bool` vector in `encodeProg` (`0..5`: header; `6 + 4m + r`: table entry `m`). -/
def slotFun {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N) (e : A ≃ Fin N)
    (s : ℕ) : Fin N → Bool :=
  match s with
  | 0 => fun j => j == e (M.initCell .zero)
  | 1 => fun j => j == e (M.initCell .one)
  | 2 => fun j => j == e (M.initCell .star)
  | 3 => fun j => j == e M.hashCell
  | 4 => fun j => (symToBits (M.output (e.symm j))).1
  | 5 => fun j => (symToBits (M.output (e.symm j))).2
  | s' + 6 =>
    let m := s' / 4
    let a : Fin N := ⟨(m / (N * N)) % N, Nat.mod_lt _ hN⟩
    let b : Fin N := ⟨(m / N) % N, Nat.mod_lt _ hN⟩
    let c : Fin N := ⟨m % N, Nat.mod_lt _ hN⟩
    match s' % 4 with
    | 0 => fun j => j == a
    | 1 => fun j => j == b
    | 2 => fun j => j == c
    | _ => fun j => j == e (M.Tr (e.symm a, e.symm b, e.symm c))

/-- Canonical triple index `m(a, b, c) = a * N^2 + b * N + c < N^3`. -/
def tripleIdx {N : ℕ} (a b c : Fin N) : ℕ := a.1 * (N * N) + b.1 * N + c.1

theorem tripleIdx_lt {N : ℕ} (a b c : Fin N) : tripleIdx a b c < N ^ 3 := by
  unfold tripleIdx
  have h1 : a.1 + 1 ≤ N := a.2
  have h2 : b.1 + 1 ≤ N := b.2
  have h3 : c.1 + 1 ≤ N := c.2
  have hN2 : (a.1 + 1) * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right _ h1
  have hN1 : (b.1 + 1) * N ≤ N * N := Nat.mul_le_mul_right _ h2
  have hpow : N ^ 3 = N * (N * N) := by ring
  nlinarith

theorem slotFun_table {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) (a b c : Fin N) :
    let m := tripleIdx a b c
    slotFun M hN e (6 + 4 * m)     = (fun j => j == a) ∧
    slotFun M hN e (6 + 4 * m + 1) = (fun j => j == b) ∧
    slotFun M hN e (6 + 4 * m + 2) = (fun j => j == c) ∧
    slotFun M hN e (6 + 4 * m + 3) = (fun j => j == e (M.Tr (e.symm a, e.symm b, e.symm c))) := by
  intro m
  have ha : (m / (N * N)) % N = a.1 := by
    have hbc : b.1 * N + c.1 < N * N := by nlinarith [b.2, c.2]
    have hdiv : m / (N * N) = a.1 := by
      dsimp only [m, tripleIdx]
      rw [add_assoc, show a.1 * (N * N) + (b.1 * N + c.1) = (b.1 * N + c.1) + (N * N) * a.1 by ring,
          Nat.add_mul_div_left _ _ (Nat.mul_pos hN hN), Nat.div_eq_of_lt hbc, zero_add]
    rw [hdiv, Nat.mod_eq_of_lt a.2]
  have hb : (m / N) % N = b.1 := by
    have hdiv : m / N = a.1 * N + b.1 := by
      dsimp only [m, tripleIdx]
      rw [show a.1 * (N * N) + b.1 * N + c.1 = c.1 + N * (a.1 * N + b.1) by ring,
          Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add]
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
  have hc : m % N = c.1 := by
    dsimp only [m, tripleIdx]
    rw [show a.1 * (N * N) + b.1 * N + c.1 = c.1 + N * (a.1 * N + b.1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
  have hfa : (⟨(m / (N * N)) % N, Nat.mod_lt _ hN⟩ : Fin N) = a := Fin.ext ha
  have hfb : (⟨(m / N) % N, Nat.mod_lt _ hN⟩ : Fin N) = b := Fin.ext hb
  have hfc : (⟨m % N, Nat.mod_lt _ hN⟩ : Fin N) = c := Fin.ext hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 6 + 4 * m = 4 * m + 6 by omega]
    simp only [slotFun, show (4 * m) / 4 = m by omega, show (4 * m) % 4 = 0 by omega, hfa]
  · rw [show 6 + 4 * m + 1 = (4 * m + 1) + 6 by omega]
    simp only [slotFun, show (4 * m + 1) / 4 = m by omega, show (4 * m + 1) % 4 = 1 by omega, hfb]
  · rw [show 6 + 4 * m + 2 = (4 * m + 2) + 6 by omega]
    simp only [slotFun, show (4 * m + 2) / 4 = m by omega, show (4 * m + 2) % 4 = 2 by omega, hfc]
  · rw [show 6 + 4 * m + 3 = (4 * m + 3) + 6 by omega]
    simp only [slotFun, show (4 * m + 3) / 4 = m by omega, show (4 * m + 3) % 4 = 3 by omega,
      hfa, hfb, hfc]

/-- Encode a finite-alphabet `ComputingMedium A` (with `e : A ≃ Fin N`) as a self-delimiting
program `prog : List StdSym` of length `L = 12 * N + 8 * N^4 + 1` with `prog[0..L-2] ∈ {.zero, .one}`
and `prog[L - 1] = .star` (zero `.hash` symbols). -/
def encodeProg {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N) (e : A ≃ Fin N) :
    List StdSym :=
  (List.range (6 + 4 * N ^ 3)).flatMap (fun s => encodeSlot N (slotFun M hN e s)) ++ [.star]

/-- Colony width `L(N) = 12 * N + 8 * N^4 + 1`. -/
def progLen (N : ℕ) : ℕ := 12 * N + 8 * N ^ 4 + 1

private theorem flatMap_range_constLen_length {α : Type*} (K W : ℕ) (f : ℕ → List α)
    (hW : ∀ s, (f s).length = W) :
    ((List.range K).flatMap f).length = K * W := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih, hW k]
    ring

private theorem flatMap_range_constLen_getElem {α : Type*} (K W : ℕ) (hWpos : 0 < W)
    (f : ℕ → List α) (hW : ∀ s, (f s).length = W) (i : ℕ) (hi : i < K * W) :
    ((List.range K).flatMap f)[i]'(by rw [flatMap_range_constLen_length K W f hW]; exact hi) =
      (f (i / W))[i % W]'(by rw [hW]; exact Nat.mod_lt _ hWpos) := by
  induction K with
  | zero => omega
  | succ k ih =>
    have hlen : ((List.range k).flatMap f).length = k * W := flatMap_range_constLen_length k W f hW
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : i < k * W
    · rw [List.getElem_append_left (by omega)]
      exact ih hlt
    · rw [List.getElem_append_right (by omega)]
      have hdiv : i / W = k := by
        have h1 : k * W ≤ i := by omega
        have h2 : i < (k + 1) * W := hi
        exact Nat.div_eq_of_lt_le h1 (by linarith)
      have hmod : i - k * W = i % W := by
        have hdm := Nat.div_add_mod i W
        rw [hdiv, mul_comm] at hdm; omega
      simp [hlen, hdiv, hmod]

theorem encodeProg_length {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) :
    (encodeProg M hN e).length = progLen N := by
  unfold encodeProg progLen
  rw [List.length_append, flatMap_range_constLen_length _ (2 * N) _ (fun _ => encodeSlot_length N _),
      List.length_singleton]
  ring

theorem encodeProg_getElem_lt {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) (i : ℕ) (hi : i < progLen N - 1) :
    (encodeProg M hN e)[i]'(by rw [encodeProg_length]; unfold progLen at hi ⊢; omega) =
      (encodeSlot N (slotFun M hN e (i / (2 * N))))[i % (2 * N)]'(by
        rw [encodeSlot_length]; exact Nat.mod_lt _ (by omega)) := by
  have hlen : ((List.range (6 + 4 * N ^ 3)).flatMap
      (fun s => encodeSlot N (slotFun M hN e s))).length = progLen N - 1 := by
    rw [flatMap_range_constLen_length _ (2 * N) _ (fun _ => encodeSlot_length N _)]
    unfold progLen; ring_nf; omega
  unfold encodeProg
  rw [List.getElem_append_left (by omega)]
  have hi' : i < (6 + 4 * N ^ 3) * (2 * N) := by
    have : (6 + 4 * N ^ 3) * (2 * N) = progLen N - 1 := by unfold progLen; ring_nf; omega
    omega
  exact flatMap_range_constLen_getElem (6 + 4 * N ^ 3) (2 * N) (by omega) _
    (fun _ => encodeSlot_length N _) i hi'

theorem encodeProg_last {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) :
    (encodeProg M hN e)[progLen N - 1]'(by rw [encodeProg_length]; unfold progLen; omega) = .star := by
  have hlen : ((List.range (6 + 4 * N ^ 3)).flatMap
      (fun s => encodeSlot N (slotFun M hN e s))).length = progLen N - 1 := by
    rw [flatMap_range_constLen_length _ (2 * N) _ (fun _ => encodeSlot_length N _)]
    unfold progLen; ring_nf; omega
  unfold encodeProg
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem encodeProg_lt_zero_or_one {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ}
    (hN : 0 < N) (e : A ≃ Fin N) (i : ℕ) (hi : i < progLen N - 1) :
    let a := (encodeProg M hN e)[i]'(by rw [encodeProg_length]; unfold progLen at hi ⊢; omega)
    a = .zero ∨ a = .one := by
  dsimp only
  rw [encodeProg_getElem_lt M hN e i hi]
  exact encodeSlot_no_star_hash N _ _ (List.getElem_mem _)

/-- Expected static `ProgMeta` at colony offset `u < progLen N`. -/
def expectedMeta {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) (u : ℕ) : ProgMeta :=
  if h : u < progLen N - 1 then
    let b := ((encodeProg M hN e)[u]'(by rw [encodeProg_length]; unfold progLen at h ⊢; omega) == .one)
    ⟨b, u == 0, false, u % 2 == 0, u % (2 * N) == 0, slotKindOf (u / (2 * N))⟩
  else
    ⟨false, false, true, false, false, .colEnd⟩

/-- Stage 1 head states (single-head periodic copier + boundary labeler). -/
inductive S1Head : Type
  | init      (isEven slotStart : Bool) (sk : USlotKind)
  | seekL
  | pick
  | carryR    (m : ProgMeta)
  | markStub
  | markLast
  | goHomeL
  | goCol1End
  deriving DecidableEq, Repr

instance : Fintype S1Head :=
  let T := (Bool × Bool × USlotKind) ⊕ ProgMeta ⊕ Fin 6
  Fintype.ofEquiv T
    { toFun := fun
        | .inl (a, b, c) => .init a b c
        | .inr (.inl m)  => .carryR m
        | .inr (.inr ⟨0, _⟩) => .seekL
        | .inr (.inr ⟨1, _⟩) => .pick
        | .inr (.inr ⟨2, _⟩) => .markStub
        | .inr (.inr ⟨3, _⟩) => .markLast
        | .inr (.inr ⟨4, _⟩) => .goHomeL
        | .inr (.inr ⟨5, _⟩) => .goCol1End
      invFun := fun
        | .init a b c => .inl (a, b, c)
        | .carryR m   => .inr (.inl m)
        | .seekL      => .inr (.inr 0)
        | .pick       => .inr (.inr 1)
        | .markStub   => .inr (.inr 2)
        | .markLast   => .inr (.inr 3)
        | .goHomeL    => .inr (.inr 4)
        | .goCol1End  => .inr (.inr 5)
      left_inv := fun x => by
        rcases x with ⟨a, b, c⟩ | m | i
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun h => by cases h <;> rfl }

/-- Stage 1 per-cell state. -/
structure S1State where
  isLeftEdge  : Bool
  isRightEdge : Bool
  head        : Option S1Head
  pmeta       : Option ProgMeta
  copied      : Bool
  isFirstCol  : Bool
  isLastCol   : Bool
  isStub      : Bool
  deriving DecidableEq

def s1Blank : S1State := ⟨false, false, none, none, false, false, false, false⟩

instance : Fintype S1State :=
  Fintype.ofEquiv (Bool × Bool × Option S1Head × Option ProgMeta × Bool × Bool × Bool × Bool)
    { toFun := fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩
      invFun := fun s => ⟨s.isLeftEdge, s.isRightEdge, s.head, s.pmeta, s.copied, s.isFirstCol, s.isLastCol, s.isStub⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }

/-- Stage 2 per-cell state (2-lane U-turn `X`-distributor + `goSimL`). -/
structure S2State where
  wakeX    : Bool
  lane1    : Option StdSym
  lane2    : Option StdSym
  cellX    : Option StdSym
  goSimL   : Option StdSym
  colInitX : Option StdSym
  deriving DecidableEq

def s2Blank : S2State := ⟨false, none, none, none, none, none⟩

instance : Fintype S2State :=
  Fintype.ofEquiv (Bool × Option StdSym × Option StdSym × Option StdSym × Option StdSym × Option StdSym)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun s => ⟨s.wakeX, s.lane1, s.lane2, s.cellX, s.goSimL, s.colInitX⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Stage 3 bouncing colony clock tokens (`2 * L` ticks per round, `6 * L` ticks per step). -/
inductive ClkTok : Type
  | initR | initPE | initL
  | r1R   | r1PE   | r1L
  | r2R   | r2PE   | r2L
  | r3R   | r3PE   | r3L
  deriving DecidableEq, Repr

instance : Fintype ClkTok :=
  Fintype.ofEquiv (Fin 12)
    { toFun := fun
        | ⟨0, _⟩ => .initR | ⟨1, _⟩ => .initPE | ⟨2, _⟩ => .initL
        | ⟨3, _⟩ => .r1R   | ⟨4, _⟩ => .r1PE   | ⟨5, _⟩ => .r1L
        | ⟨6, _⟩ => .r2R   | ⟨7, _⟩ => .r2PE   | ⟨8, _⟩ => .r2L
        | ⟨9, _⟩ => .r3R   | ⟨10, _⟩ => .r3PE  | ⟨11, _⟩ => .r3L
      invFun := fun
        | .initR => 0 | .initPE => 1 | .initL => 2
        | .r1R => 3   | .r1PE => 4   | .r1L => 5
        | .r2R => 6   | .r2PE => 7   | .r2L => 8
        | .r3R => 9   | .r3PE => 10  | .r3L => 11
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun c => by cases c <;> rfl }

/-- Two-bit output accumulator carried by `valB` from `hdr4`/`hdr5` to `isEnd`. -/
structure OutCarry where
  b0 : Bool
  b1 : Bool
  deriving DecidableEq, Repr

instance : Fintype OutCarry :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun ⟨a, b⟩ => ⟨a, b⟩, invFun := fun c => ⟨c.b0, c.b1⟩
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }

/-- Stage 3 table/header evaluation sweep token. -/
inductive EvalTok : Type
  | init (sym : StdSym)
  | step (mA mB mC : Bool)
  deriving DecidableEq, Repr

instance : Fintype EvalTok :=
  Fintype.ofEquiv (StdSym ⊕ (Bool × Bool × Bool))
    { toFun := fun | .inl s => .init s | .inr (a, b, c) => .step a b c
      invFun := fun | .init s => .inl s | .step a b c => .inr (a, b, c)
      left_inv := fun x => by rcases x with _ | ⟨_, _, _⟩ <;> rfl
      right_inv := fun e => by cases e <;> rfl }

/-- Stage 3 per-cell state (wavefront-skewed universal table simulation). -/
structure S3State where
  goInitR   : Bool
  clk       : Option ClkTok
  curState  : Bool
  hashMark  : Bool
  ping      : Bool
  echo      : Bool
  pingH     : Option Bool
  echoH     : Option Bool
  baseA     : Bool
  valA      : Bool
  probeA    : Option (Fin 3)
  baseB     : Bool
  valB      : Option OutCarry
  probeB    : Option (Fin 3)
  baseC     : Bool
  valC      : Bool
  probeC    : Option (Fin 3)
  txBaseR   : Bool
  txValR    : Bool
  txBaseL   : Bool
  txValL    : Bool
  hitA      : Bool
  hitB      : Bool
  hitC      : Bool
  evalW     : Option EvalTok
  tokBaseL  : Bool
  tokBaseR  : Bool
  tokValL   : Bool
  tokHBaseL : Bool
  tokHBaseR : Bool
  tokHValL  : Bool
  deriving DecidableEq

def s3Blank : S3State :=
  ⟨false, none, false, false, false, false, none, none,
   false, false, none, false, none, none, false, false, none,
   false, false, false, false, false, false, false, none,
   false, false, false, false, false, false⟩

instance : Fintype S3State :=
  let B6 := Bool × Bool × Bool × Bool × Bool × Option Bool × Option Bool
  let M1 := Bool × Bool × Option (Fin 3) × Bool × Option OutCarry × Option (Fin 3)
  let M2 := Bool × Bool × Option (Fin 3) × Bool × Bool × Bool × Bool
  let M3 := Bool × Bool × Bool × Option EvalTok × Bool × Bool × Bool × Bool × Bool × Bool
  Fintype.ofEquiv (Option ClkTok × B6 × M1 × M2 × M3)
    { toFun := fun ⟨clk, ⟨g, cs, hm, p, e, ph, eh⟩,
                    ⟨bA, vA, pA, bB, vB, pB⟩, ⟨bC, vC, pC, tBR, tVR, tBL, tVL⟩,
                    ⟨hA, hB, hC, ew, t1, t2, t3, t4, t5, t6⟩⟩ =>
        ⟨g, clk, cs, hm, p, e, ph, eh, bA, vA, pA, bB, vB, pB, bC, vC, pC,
         tBR, tVR, tBL, tVL, hA, hB, hC, ew, t1, t2, t3, t4, t5, t6⟩
      invFun := fun s =>
        ⟨s.clk, ⟨s.goInitR, s.curState, s.hashMark, s.ping, s.echo, s.pingH, s.echoH⟩,
         ⟨s.baseA, s.valA, s.probeA, s.baseB, s.valB, s.probeB⟩,
         ⟨s.baseC, s.valC, s.probeC, s.txBaseR, s.txValR, s.txBaseL, s.txValL⟩,
         ⟨s.hitA, s.hitB, s.hitC, s.evalW, s.tokBaseL, s.tokBaseR, s.tokValL,
          s.tokHBaseL, s.tokHBaseR, s.tokHValL⟩⟩
      left_inv := fun ⟨_, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩,
                       ⟨_, _, _, _, _, _, _, _, _, _⟩⟩ => rfl
      right_inv := fun s => by cases s; rfl }

/-- Stage 4 per-cell state (monotonic left-to-right output compaction + padding bounce). -/
@[ext] structure S4State where
  colOut  : StdSym
  relPrev : Bool
  relSent : Bool
  relR    : Bool
  outPkt  : Option StdSym
  padR    : Bool
  padL    : Option (Fin 2)
  deriving DecidableEq

def s4Blank : S4State := ⟨.star, false, false, false, none, false, none⟩

instance : Fintype S4State :=
  Fintype.ofEquiv (StdSym × Bool × Bool × Bool × Option StdSym × Bool × Option (Fin 2))
    { toFun := fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩
      invFun := fun s => ⟨s.colOut, s.relPrev, s.relSent, s.relR, s.outPkt, s.padR, s.padL⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

/-- Complete cell state of the concrete fixed-alphabet universal computing medium `univMedium`. -/
structure UnivCell where
  inp : StdSym
  out : StdSym
  s1  : S1State
  s2  : S2State
  s3  : S3State
  s4  : S4State
  deriving DecidableEq

instance : Fintype UnivCell :=
  Fintype.ofEquiv (StdSym × StdSym × S1State × S2State × S3State × S4State)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun u => ⟨u.inp, u.out, u.s1, u.s2, u.s3, u.s4⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Purely local Stage 1 head action depending ONLY on `(cInp, cS1)` (strictly radius-1!).
Returns `(updatedS1_without_head, nextHeadAndDir?, fireWakeX)`. -/
def s1Action (cInp : StdSym) (cS1 : S1State) (h : S1Head) :
    S1State × Option (S1Head × MoveDir) × Bool :=
  match h with
  | .init isEven slotStart sk =>
    if cInp = .star then
      let m : ProgMeta := ⟨false, false, true, false, false, .colEnd⟩
      ({ cS1 with pmeta := some m, isFirstCol := true, head := none },
       some (.seekL, .left), false)
    else
      let b := (cInp == .one)
      let m : ProgMeta := ⟨b, cS1.isLeftEdge, false, isEven, slotStart, sk⟩
      let endSlot := (!isEven) && b
      let sk' := if endSlot then sk.next else sk
      ({ cS1 with pmeta := some m, isFirstCol := true, head := none },
       some (.init (!isEven) endSlot sk', .right), false)
  | .seekL =>
    if cS1.copied then
      ({ cS1 with head := none }, some (.pick, .right), false)
    else if cS1.isLeftEdge then
      let m := cS1.pmeta.getD defaultMeta
      ({ cS1 with copied := true, head := none }, some (.carryR m, .right), false)
    else
      ({ cS1 with head := none }, some (.seekL, .left), false)
  | .pick =>
    let m := cS1.pmeta.getD defaultMeta
    ({ cS1 with copied := true, head := none }, some (.carryR m, .right), false)
  | .carryR m =>
    if cS1.pmeta.isSome then
      ({ cS1 with head := none }, some (.carryR m, .right), false)
    else if cS1.isRightEdge then
      ({ cS1 with pmeta := some m, isStub := true, head := none },
       some (.markStub, .left), false)
    else
      ({ cS1 with pmeta := some m, head := none }, some (.seekL, .left), false)
  | .markStub =>
    if cS1.pmeta.any (·.isEnd) then
      ({ cS1 with isLastCol := true, head := none }, some (.markLast, .left), false)
    else
      ({ cS1 with isStub := true, head := none }, some (.markStub, .left), false)
  | .markLast =>
    let c' := { cS1 with isLastCol := true, head := none }
    if cS1.pmeta.any (·.isStart) then
      if cS1.isLeftEdge then (c', some (.goCol1End, .right), false)
      else (c', some (.goHomeL, .left), false)
    else
      (c', some (.markLast, .left), false)
  | .goHomeL =>
    if cS1.isLeftEdge then
      ({ cS1 with head := none }, some (.goCol1End, .right), false)
    else
      ({ cS1 with head := none }, some (.goHomeL, .left), false)
  | .goCol1End =>
    if cS1.pmeta.any (·.isEnd) then
      ({ cS1 with head := none }, none, true)
    else
      ({ cS1 with head := none }, some (.goCol1End, .right), false)

/-- Local Stage 1 update (depends ONLY on `inp` and `s1` of `(rL, rC, rR)`).
Returns `(newS1, fireWakeX)`. -/
def stepS1 (rL rC rR : UnivCell) : S1State × Bool :=
  let s1Edge : S1State :=
    { rC.s1 with
      isLeftEdge  := rC.s1.isLeftEdge  || (rL.inp == .hash)
      isRightEdge := rC.s1.isRightEdge || (rR.inp == .hash) }
  if !rC.s1.isLeftEdge ∧ rL.inp = .hash then
    ({ s1Edge with head := some (.init true true .hdr0) }, false)
  else
    let (ownS1, fireWake) :=
      match rC.s1.head with
      | some h =>
        let (s', _, fw) := s1Action rC.inp s1Edge h
        (s', fw)
      | none => (s1Edge, false)
    let fromL : Option S1Head :=
      if rL.inp = .hash then none
      else match rL.s1.head with
      | some h =>
        match (s1Action rL.inp rL.s1 h).2.1 with
        | some (h', .right) => some h'
        | _ => none
      | none => none
    let fromR : Option S1Head :=
      if rR.inp = .hash then none
      else match rR.s1.head with
      | some h =>
        match (s1Action rR.inp rR.s1 h).2.1 with
        | some (h', .left) => some h'
        | _ => none
      | none => none
    ({ ownS1 with head := fromL.orElse (fun _ => fromR) }, fireWake)

/-- Local Stage 2 update (depends ONLY on `inp`, `s1`, `s2`, and `fireWakeX`). -/
def stepS2 (rL rC rR : UnivCell) (fireWakeX : Bool) : S2State :=
  let isCol1End := rC.s1.isFirstCol && rC.s1.pmeta.any (·.isEnd)
  let isColEnd  := rC.s1.pmeta.any (·.isEnd) && !rC.s1.isStub
  let isColStart := rC.s1.pmeta.any (·.isStart) && !rC.s1.isStub
  let wakeX' := fireWakeX || (rL.inp != .hash && rL.s2.wakeX)
  let lane1' : Option StdSym :=
    if rL.inp != .hash && rL.s2.wakeX then some rC.inp
    else if isCol1End || !rC.s1.isFirstCol then
      if rR.inp != .hash then rR.s2.lane1 else none
    else none
  let cellX' : Option StdSym :=
    if rC.s2.cellX.isSome then rC.s2.cellX
    else if isCol1End then rC.s2.lane1
    else if isColEnd && rL.inp != .hash then rL.s2.lane2
    else none
  let lane2' : Option StdSym :=
    if isCol1End then
      if rC.s2.cellX.isSome then rC.s2.lane1 else none
    else if !rC.s1.isFirstCol && rL.inp != .hash then
      if isColEnd && rC.s2.cellX.isNone then none else rL.s2.lane2
    else none
  let justLatchedLast := rC.s1.isLastCol && isColEnd && rC.s2.cellX.isNone && cellX'.isSome
  let goSimL' : Option StdSym :=
    if justLatchedLast then cellX'
    else if rR.inp != .hash && rR.s2.goSimL.isSome then
      if isColEnd then rC.s2.cellX else rR.s2.goSimL
    else none
  let colInitX' : Option StdSym :=
    if rC.s2.colInitX.isSome then rC.s2.colInitX
    else if isColStart && rR.inp != .hash then rR.s2.goSimL
    else none
  ⟨wakeX', lane1', lane2', cellX', goSimL', colInitX'⟩

/-- Helper for speed-`1/3` slot probe in Stage 3. -/
def stepProbe (inColC inColL isSC : Bool) (mC : ProgMeta) (wantSlot : USlotKind → Bool)
    (rLbase : Bool) (rLprobe rCprobe : Option (Fin 3)) : Option (Fin 3) :=
  if !inColC || !wantSlot mC.slotKind then none
  else if mC.isSlotStart then
    if !isSC && inColL && rLbase then some 0
    else match rCprobe with
      | some ⟨0, _⟩ => some 1
      | some ⟨1, _⟩ => some 2
      | _ => none
  else
    match rCprobe with
    | some ⟨0, _⟩ => some 1
    | some ⟨1, _⟩ => some 2
    | _ => if inColL && rLprobe == some 2 then some 0 else none

/-- Helper: does `evalW` trigger a `curState` bounce on slot `sk`? -/
def wantCurBounce : Option EvalTok → USlotKind → Bool
  | some (.init sym), sk => sk == targetHdr sym && sk != .hdr0
  | some (.step true true true), .tblD => true
  | _, _ => false

/-- Helper: does `evalW` trigger a `hashMark` bounce on slot `sk`? -/
def wantHashBounce : Option EvalTok → USlotKind → Bool
  | some (.init _), .hdr3 => true
  | _, _ => false

/-- Local Stage 3 update (depends ONLY on `s1`, `s2`, `s3`).
Returns `(newS3, outAtEnd?)`. -/
def stepS3 (rL rC rR : UnivCell) : S3State × Option StdSym :=
  let inColC := rC.s1.pmeta.isSome && !rC.s1.isStub
  let inColL := rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub
  let inColR := rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub
  let mC := rC.s1.pmeta.getD defaultMeta
  let mL := rL.s1.pmeta.getD defaultMeta
  let mR := rR.s1.pmeta.getD defaultMeta
  let isS := inColC && mC.isStart
  let isE := inColC && mC.isEnd
  let sameColR := inColR && !mR.isStart
  let fireInit := isS && ((rC.s1.isFirstCol && rC.s2.goSimL.isSome) || (inColL && rL.s3.goInitR))
  let fireR1   := isS && (rC.s3.clk == some .initL || rC.s3.clk == some .r3L)
  let fireR2   := isS && (rC.s3.clk == some .r1L)
  let fireR3   := isS && (rC.s3.clk == some .r2L)
  let goInitR' := inColC && (fireInit || (!isS && inColL && rL.s3.goInitR))
  let clk' : Option ClkTok :=
    if !inColC then none
    else if fireInit then some .initR
    else if fireR1 then some .r1R
    else if fireR2 then some .r2R
    else if fireR3 then some .r3R
    else if isE then
      match rC.s3.clk with
      | some .initR => some .initPE
      | some .r1R   => some .r1PE
      | some .r2R   => some .r2PE
      | some .r3R   => some .r3PE
      | _ =>
        if !isS && inColL then
          match rL.s3.clk with
          | some .initR => some .initR | some .r1R => some .r1R
          | some .r2R => some .r2R | some .r3R => some .r3R | _ => none
        else none
    else
      let fromL : Option ClkTok :=
        if !isS && inColL then
          match rL.s3.clk with
          | some .initR => some .initR | some .r1R => some .r1R
          | some .r2R => some .r2R | some .r3R => some .r3R | _ => none
        else none
      let fromR : Option ClkTok :=
        if sameColR then
          match rR.s3.clk with
          | some .initPE | some .initL => some .initL
          | some .r1PE   | some .r1L   => some .r1L
          | some .r2PE   | some .r2L   => some .r2L
          | some .r3PE   | some .r3L   => some .r3L
          | _ => none
        else none
      fromL.orElse (fun _ => fromR)
  let fireValB  := isS && ((fireR1 && rC.s3.curState) || (sameColR && rR.s3.echo))
  let fireValHA := isS && ((rC.s1.isFirstCol && fireR1 && rC.s3.hashMark) ||
                           (sameColR && rR.s3.echoH == some true))
  let fireValHC := isS && ((rC.s1.isLastCol && fireR2 && rC.s3.hashMark) ||
                           (sameColR && rR.s3.echoH == some false))
  let ping'  := inColC && ((fireR1 && !rC.s3.curState) ||
                           (!isS && inColL && rL.s3.ping && mC.slotKind == .hdr0))
  let echo'  := inColC && !isS && sameColR && (rR.s3.echo || (rR.s3.ping && rR.s3.curState))
  let pingH' : Option Bool :=
    if !inColC then none
    else if rC.s1.isFirstCol && fireR1 && !rC.s3.hashMark then some true
    else if rC.s1.isLastCol  && fireR2 && !rC.s3.hashMark then some false
    else if !isS && inColL && mC.slotKind == .hdr0 then rL.s3.pingH
    else none
  let echoH' : Option Bool :=
    if !inColC || isS || !sameColR then none
    else rR.s3.echoH.orElse (fun _ => if rR.s3.hashMark then rR.s3.pingH else none)
  let txBaseR' := inColC && !rC.s1.isLastCol  && (fireR1   || (!isS && inColL && rL.s3.txBaseR))
  let txValR'  := inColC && !rC.s1.isLastCol  && (fireValB || (!isS && inColL && rL.s3.txValR))
  let txBaseL' := inColC && ((fireR1   && !rC.s1.isFirstCol) || (!isS && inColR && rR.s3.txBaseL))
  let txValL'  := inColC && ((fireValB && !rC.s1.isFirstCol) || (!isS && inColR && rR.s3.txValL))
  let baseA' := inColC && ((isS && ((rC.s1.isFirstCol && fireR1) ||
                                    (!rC.s1.isFirstCol && inColL && rL.s3.txBaseR))) ||
                           (!isS && inColL && rL.s3.baseA))
  let valA'  := inColC && ((isS && (fireValHA || (!rC.s1.isFirstCol && inColL && rL.s3.txValR))) ||
                           (!isS && inColL && rL.s3.valA))
  let probeA' := stepProbe inColC inColL isS mC (· == .tblA) rL.s3.baseA rL.s3.probeA rC.s3.probeA
  let baseB' := inColC && (fireR1 || (!isS && inColL && rL.s3.baseB))
  let valB' : Option OutCarry :=
    if !inColC then none
    else if fireValB then some ⟨false, false⟩
    else if !isS && inColL then
      rL.s3.valB.map fun oc =>
        let oc1 := if mL.slotKind == .hdr4 && mL.isEven && rL.s3.probeB == some 0
                   then { oc with b0 := mL.progBit } else oc
        if mL.slotKind == .hdr5 && mL.isEven && rL.s3.probeB == some 0
        then { oc1 with b1 := mL.progBit } else oc1
    else none
  let probeB' := stepProbe inColC inColL isS mC
    (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) rL.s3.baseB rL.s3.probeB rC.s3.probeB
  let baseC' := inColC && ((isS && ((rC.s1.isLastCol && fireR2) ||
                                    (!rC.s1.isLastCol && sameColR && rR.s3.txBaseL))) ||
                           (!isS && inColL && rL.s3.baseC))
  let valC'  := inColC && ((isS && (fireValHC || (!rC.s1.isLastCol && sameColR && rR.s3.txValL))) ||
                           (!isS && inColL && rL.s3.valC))
  let probeC' := stepProbe inColC inColL isS mC (· == .tblC) rL.s3.baseC rL.s3.probeC rC.s3.probeC
  let hitA' :=
    if rC.s3.evalW.isSome then false
    else if inColC && mC.slotKind == .tblA && mC.isEven && mC.progBit &&
            rC.s3.valA && rC.s3.probeA == some 0 then true
    else rC.s3.hitA
  let hitB' :=
    if rC.s3.evalW.isSome then false
    else if inColC && mC.slotKind == .tblB && mC.isEven && mC.progBit &&
            rC.s3.valB.isSome && rC.s3.probeB == some 0 then true
    else rC.s3.hitB
  let hitC' :=
    if rC.s3.evalW.isSome then false
    else if inColC && mC.slotKind == .tblC && mC.isEven && mC.progBit &&
            rC.s3.valC && rC.s3.probeC == some 0 then true
    else rC.s3.hitC
  let evalW' : Option EvalTok :=
    if !inColC then none
    else if fireInit then some (.init (rC.s2.colInitX.getD .star))
    else if fireR3 then some (.step false false false)
    else if !isS && inColL then
      match rL.s3.evalW with
      | none => none
      | some (.init sym) => some (.init sym)
      | some (.step mA mB mC) =>
        match mL.slotKind with
        | .tblA =>
          let a0 := if mL.isSlotStart then false else mA
          let b0 := if mL.isSlotStart then false else mB
          let c0 := if mL.isSlotStart then false else mC
          some (.step (a0 || rL.s3.hitA) b0 c0)
        | .tblB => some (.step mA (mB || rL.s3.hitB) mC)
        | .tblC => some (.step mA mB (mC || rL.s3.hitC))
        | _     => some (.step mA mB mC)
    else none
  let tokBaseL' := inColC && sameColR &&
    (rR.s3.tokBaseL || (mR.isSlotStart && wantCurBounce rR.s3.evalW mR.slotKind))
  let tokBaseR' := inColC && !isS && mC.slotKind == .hdr0 && inColL &&
    ((mL.isStart && rL.s3.tokBaseL) || rL.s3.tokBaseR)
  let tokValL'  := inColC && sameColR &&
    (rR.s3.tokValL || (mR.isEven && mR.progBit && wantCurBounce rR.s3.evalW mR.slotKind))
  let curState' :=
    if !inColC || mC.slotKind != .hdr0 then false
    else if rC.s3.evalW == some (.init .zero) && mC.isEven && mC.progBit then true
    else if (match rC.s3.evalW with | some (.step _ _ _) => true | _ => false) then false
    else if (isS && rC.s3.tokBaseL && rC.s3.tokValL) ||
            (!isS && rC.s3.tokBaseR && rC.s3.tokValL) then true
    else rC.s3.curState
  let tokHBaseL' := inColC && sameColR &&
    (rR.s3.tokHBaseL || (mR.isSlotStart && wantHashBounce rR.s3.evalW mR.slotKind))
  let tokHBaseR' := inColC && !isS && mC.slotKind == .hdr0 && inColL &&
    ((mL.isStart && rL.s3.tokHBaseL) || rL.s3.tokHBaseR)
  let tokHValL'  := inColC && sameColR &&
    (rR.s3.tokHValL || (mR.isEven && mR.progBit && wantHashBounce rR.s3.evalW mR.slotKind))
  let hashMark' :=
    if !inColC || mC.slotKind != .hdr0 then false
    else if (isS && rC.s3.tokHBaseL && rC.s3.tokHValL) ||
            (!isS && rC.s3.tokHBaseR && rC.s3.tokHValL) then true
    else rC.s3.hashMark
  let outAtEnd? : Option StdSym :=
    if isE then rC.s3.valB.map (fun oc => bitsToSym (oc.b0, oc.b1)) else none
  (⟨goInitR', clk', curState', hashMark', ping', echo', pingH', echoH',
    baseA', valA', probeA', baseB', valB', probeB', baseC', valC', probeC',
    txBaseR', txValR', txBaseL', txValL', hitA', hitB', hitC', evalW',
    tokBaseL', tokBaseR', tokValL', tokHBaseL', tokHBaseR', tokHValL'⟩, outAtEnd?)

/-- The filter in `stepS3` that passes on a right-moving clock token from the left neighbour
(`initR`, `r1R`, `r2R`, `r3R`) returns `none` for every other input.

This is stated here, next to `stepS3`, so that its `match` reuses `stepS3`'s auxiliary matcher.
Lean's matcher cache is per module, so the same `match` restated in a later file elaborates to a
different (definitionally equal) constant that `rw` cannot find; see `Gacs/Sec09.lean`. -/
theorem clkRFilter_eq_none (o : Option ClkTok)
    (h : o ≠ some .initR ∧ o ≠ some .r1R ∧ o ≠ some .r2R ∧ o ≠ some .r3R) :
    ((match (generalizing := false) o with
      | some .initR => some .initR | some .r1R => some .r1R
      | some .r2R => some .r2R | some .r3R => some .r3R | _ => none) : Option ClkTok) = none := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases o with _ | c
  · rfl
  · cases c
    all_goals first
      | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4

/-- Restates an equation about `stepS3`'s test "is the evaluation token a `step` token?" using
`stepS3`'s own matcher. A later file can prove the equation with its own restated `match` and pass
it as `h` (the two matchers are definitionally equal, though they are different constants because
Lean's matcher cache is per module); the result can then be used with `rw`. See `Gacs/Sec09.lean`. -/
theorem evalW_isStep_cast (o : Option EvalTok) (v : Bool)
    (h : (match (generalizing := false) o with | some (.step _ _ _) => true | _ => false) = v) :
    (match (generalizing := false) o with | some (.step _ _ _) => true | _ => false) = v := h

/-- Local Stage 4 update (monotonic output compaction + speed-`1/2` padding bounce).
Returns `(newS4, outWrite?)`. -/
def stepS4 (rL rC rR : UnivCell) (outAtEnd? : Option StdSym) : S4State × Option StdSym :=
  let inColC := rC.s1.pmeta.isSome && !rC.s1.isStub
  let inColL := rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub
  let isE := inColC && rC.s1.pmeta.any (·.isEnd)
  let colOut' := if rC.s4.colOut != .star then rC.s4.colOut else outAtEnd?.getD .star
  let relPrev' := rC.s4.relPrev || (isE && (rC.s1.isFirstCol || (inColL && rL.s4.relR)))
  let canRelease := isE && !rC.s4.relSent && (rC.s4.colOut != .star) && rC.s4.relPrev
  let relSent' := rC.s4.relSent || canRelease
  let relR' := inColC && ((canRelease && !rC.s1.isLastCol) || (!isE && inColL && rL.s4.relR))
  let leftBlocked := rL.inp == .hash || rL.out != .star
  let outWrite? : Option StdSym :=
    if rC.out != .star then none
    else if rC.s4.outPkt.isSome && leftBlocked then rC.s4.outPkt
    else if rC.s4.padL == some 0 then some .zero
    else none
  let outPkt' : Option StdSym :=
    if canRelease then some rC.s4.colOut
    else if rR.inp != .hash && rC.out == .star then rR.s4.outPkt
    else none
  let padR' := (canRelease && rC.s1.isLastCol) || (rL.inp != .hash && rL.s4.padR)
  let padL' : Option (Fin 2) :=
    if rC.out != .star then none
    else if rC.s1.isRightEdge && rC.s4.padR then some 0
    else match rC.s4.padL with
      | some ⟨0, _⟩ => some 1
      | _ => if rR.inp != .hash && rR.s4.padL == some 1 then some 0 else none
  (⟨colOut', relPrev', relSent', relR', outPkt', padR', padL'⟩, outWrite?)

/-- Radius-1 transition function of the concrete fixed-alphabet universal computing medium. -/
def univTr : DetTr UnivCell := fun (rL, rC, rR) =>
  if rC.inp = .hash then rC
  else
    let (s1', fireWakeX) := stepS1 rL rC rR
    let s2' := stepS2 rL rC rR fireWakeX
    let (s3', outAtEnd?) := stepS3 rL rC rR
    let (s4', outWrite?) := stepS4 rL rC rR outAtEnd?
    { inp := rC.inp
      out := TapeMachine.applyOut rC.out outWrite?
      s1  := s1'
      s2  := s2'
      s3  := s3'
      s4  := s4' }

/-- **Concrete Fixed-Alphabet Universal 1D Standard Computing Medium (`Univ`, Theorem 9.1).** -/
def univMedium : ComputingMedium UnivCell where
  Tr := univTr
  input := UnivCell.inp
  output := UnivCell.out
  allStar := ⟨.star, .star, s1Blank, s2Blank, s3Blank, s4Blank⟩
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨rL, rC, rR⟩ => by
    dsimp only [univTr]; split_ifs <;> rfl
  output_mono := fun ⟨rL, rC, rR⟩ => by
    dsimp only [univTr]; split_ifs
    · exact StdSym.specLe_refl _
    · exact TapeMachine.applyOut_specLe _ _
  quiescent_hash := fun ⟨rL, rC, rR⟩ h => by dsimp at h ⊢; simp [univTr, h]
  quiescent_star := by
    simp [univTr, stepS1, stepS2, stepS3, stepS4, s1Blank, s2Blank, s3Blank, s4Blank,
          stepProbe, TapeMachine.applyOut]
  initCell := fun a => ⟨a, .star, s1Blank, s2Blank, s3Blank, s4Blank⟩
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

end Univ

end Gacs.Sec09
