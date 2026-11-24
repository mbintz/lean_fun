import Gacs.Sec02_Automata
import Gacs.Sec04_Codes
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Section 4.4: Block Simulations and Intrinsically Universal Cellular Automata (Theorem 4.1)

Faithful Lean 4 formalization of Section 4.4 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Definition 4.19 (Block simulation between deterministic CAs):** `tileConfig`, `blockDecode`,
  and `IsBlockSimulation` for `CA(Tr₁, 1, 1)` simulating `CA(Tr₂, Q, U)` via a `BlockCode`.
- **Example 4.21 (Aggregated transition `Tr^Q`):** `aggregatedTr` on `Fin Q → S` and proof
  that `CA(Tr, 1, 1)` block-simulates `CA(Tr^Q, Q, Q)`.
- **Definition 4.22 (Intrinsically universal CA):** `IsIntrinsicallyUniversal`.
- **Theorem 4.1 (Intrinsically universal cellular automata):**
  Explicit finite-state, radius-1 1D deterministic CA `UnivTr` over a fixed finite alphabet
  `UnivState` (independent of the simulated CA!) implementing Gács's colony table-lookup
  architecture from pp. 34–35:
  - Static `Prog` track demarcating colonies with `isBase` (`Addr = 0`) and storing all
    `2^(3L)` transition-table entries `(a, b, c) ↦ T(a, b, c)` of `Tr'`.
  - Dynamic self-sustaining systolic wave + speed-1/2 matcher executing a full table lookup
    and latching the new `L`-bit state in exact work period `U = 5Q + 2L + 1`.
  - Complete axiom-free proof of `theorem_4_1 : IsIntrinsicallyUniversal UnivTr` (with zero
    `sorry`, zero custom axioms, and zero `native_decide`).
-/

namespace Gacs.Sec04

/-! ### Definition 4.19: Block Simulations Between Deterministic Cellular Automata -/

/-- Tile a configuration `ξ : ℤ → S₂` into a configuration on `ℤ` of `S₁` using a block code
`ϕ : BlockCode S₁ S₂ Q` (each site `x = k * Q + j` holds `ϕ.enc (ξ k) j`). -/
def tileConfig {S₁ S₂ : Type*} {Q : ℕ} (hQ : 0 < Q)
    (ϕ : BlockCode S₁ S₂ Q) (ξ : Config 0 S₂) : Config 0 S₁ :=
  fun (x : ℤ) =>
    let k : ℤ := x / (Q : ℤ)
    let j : ℕ := (x % (Q : ℤ)).toNat
    have hj : j < Q := by
      have hQ0 : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
      have h1 : 0 ≤ x % (Q : ℤ) := Int.emod_nonneg x hQ0.ne'
      have h2 : x % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos x hQ0
      omega
    ϕ.enc (ξ k) ⟨j, hj⟩

theorem tileConfig_block {S₁ S₂ : Type*} {Q : ℕ} (hQ : 0 < Q)
    (ϕ : BlockCode S₁ S₂ Q) (ξ : Config 0 S₂) (k : ℤ) (j : Fin Q) :
    tileConfig hQ ϕ ξ (k * (Q : ℤ) + (j.1 : ℤ)) = ϕ.enc (ξ k) j := by
  have hQ0 : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  have hdiv : (k * (Q : ℤ) + (j.1 : ℤ)) / (Q : ℤ) = k := by
    rw [Int.mul_add_ediv_right k (j.1 : ℤ) hQ0.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2), add_zero]
  have hmod : (k * (Q : ℤ) + (j.1 : ℤ)) % (Q : ℤ) = (j.1 : ℤ) := by
    rw [Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)]
  unfold tileConfig
  simp only [hdiv, hmod, Int.toNat_natCast]

/-- Decode the `k`-th colony block `[k * Q, (k + 1) * Q)` of a configuration `ζ : ℤ → S₁`. -/
def blockDecode {S₁ S₂ : Type*} {Q : ℕ} (ϕ : BlockCode S₁ S₂ Q) (ζ : Config 0 S₁) :
    Config 0 S₂ :=
  fun (k : ℤ) => ϕ.dec (fun j : Fin Q => ζ (k * (Q : ℤ) + (j.1 : ℤ)))

theorem blockDecode_tileConfig {S₁ S₂ : Type*} {Q : ℕ} (hQ : 0 < Q)
    (ϕ : BlockCode S₁ S₂ Q) (ξ : Config 0 S₂) :
    blockDecode ϕ (tileConfig hQ ϕ ξ) = ξ := by
  funext (k : ℤ)
  unfold blockDecode
  have hfun : (fun j : Fin Q => tileConfig hQ ϕ ξ (k * (Q : ℤ) + (j.1 : ℤ))) = ϕ.enc (ξ k) :=
    funext fun j => tileConfig_block hQ ϕ ξ k j
  rw [hfun, ϕ.dec_enc]

/-- **Definition 4.19 (Block simulation between deterministic cellular automata):**
A block code `ϕ : BlockCode S₁ S₂ Q` is a `(Q, U)`-block simulation of `CA(Tr₂)` by `CA(Tr₁)`
if for every initial configuration `ξ : ℤ → S₂`, evolving `Tr₁` from `tileConfig ϕ ξ` and
decoding each colony block at every multiple `t * U` of the work period `U` yields the
deterministic trajectory `Tr₂.evolve ξ`. -/
def IsBlockSimulation {S₁ S₂ : Type*} {Q : ℕ} (hQ : 0 < Q) (U : ℕ)
    (Tr₁ : DetTr S₁) (Tr₂ : DetTr S₂) (ϕ : BlockCode S₁ S₂ Q) : Prop :=
  0 < U ∧
  ∀ (ξ : Config 0 S₂) (k : ℤ) (t : ℕ),
    blockDecode ϕ (fun x => Tr₁.evolve (tileConfig hQ ϕ ξ) x (t * U)) k =
      Tr₂.evolve ξ k t

/-- Strong one-period block invariance implies `IsBlockSimulation` for all `t : ℕ`. -/
theorem isBlockSimulation_of_step {S₁ S₂ : Type*} {Q : ℕ} (hQ : 0 < Q) {U : ℕ} (hU : 0 < U)
    (Tr₁ : DetTr S₁) (Tr₂ : DetTr S₂) (ϕ : BlockCode S₁ S₂ Q)
    (hstep : ∀ ξ : Config 0 S₂,
      Tr₁.stepConfig^[U] (tileConfig hQ ϕ ξ) = tileConfig hQ ϕ (Tr₂.stepConfig ξ)) :
    IsBlockSimulation hQ U Tr₁ Tr₂ ϕ := by
  refine ⟨hU, ?_⟩
  have hiter : ∀ (t : ℕ) (ξ : Config 0 S₂),
      Tr₁.stepConfig^[t * U] (tileConfig hQ ϕ ξ) = tileConfig hQ ϕ (Tr₂.stepConfig^[t] ξ) := by
    intro t
    induction t with
    | zero => intro ξ; simp
    | succ t ih =>
      intro ξ
      rw [Nat.succ_mul, Function.iterate_add_apply, hstep ξ, ih (Tr₂.stepConfig ξ),
          ← Function.iterate_succ_apply Tr₂.stepConfig t ξ]
  intro ξ k t
  have hcfg : (fun x => Tr₁.evolve (tileConfig hQ ϕ ξ) x (t * U)) =
      tileConfig hQ ϕ (Tr₂.stepConfig^[t] ξ) := by
    funext x
    exact congrFun (hiter t ξ) x
  rw [hcfg]
  exact congrFun (blockDecode_tileConfig hQ ϕ (Tr₂.stepConfig^[t] ξ)) k

/-! ### Example 4.21: Aggregated Transition Function `Tr^Q` -/

/-- Apply `Tr` once to a finite window of length `m + 2` to obtain a window of length `m`. -/
def shrinkStep {S : Type*} (Tr : DetTr S) {m : ℕ} (w : Fin (m + 2) → S) : Fin m → S :=
  fun i => Tr (w ⟨i.1, by omega⟩, w ⟨i.1 + 1, by omega⟩, w ⟨i.1 + 2, by omega⟩)

/-- Repeat `shrinkStep` `r` times, shrinking length `m + 2r` to length `m`. -/
def shrinkIter {S : Type*} (Tr : DetTr S) :
    ∀ {m : ℕ} (r : ℕ), (Fin (m + 2 * r) → S) → (Fin m → S)
  | _, 0, w => w
  | m, r + 1, w =>
    shrinkIter Tr r (shrinkStep Tr (fun i : Fin (m + 2 * r + 2) => w ⟨i.1, by omega⟩))

/-- Concatenate three length-`Q` blocks `(r_{-1}, r_0, r_1)` into a length-`3Q` window. -/
def concat3 {S : Type*} {Q : ℕ} (a b c : Fin Q → S) : Fin (Q + 2 * Q) → S :=
  fun i =>
    if h1 : i.1 < Q then a ⟨i.1, h1⟩
    else if h2 : i.1 < 2 * Q then b ⟨i.1 - Q, by omega⟩
    else c ⟨i.1 - 2 * Q, by omega⟩

/-- **Example 4.21 (Aggregated transition function `Tr^Q`):**
State space `Fin Q → S`, applying `Tr` `Q` times to the concatenated `3Q`-window `(a, b, c)`. -/
def aggregatedTr {S : Type*} (Q : ℕ) (Tr : DetTr S) : DetTr (Fin Q → S) :=
  fun ⟨a, b, c⟩ => shrinkIter Tr Q (concat3 a b c)

/-- Aggregation block code `ι_Q` (Example 4.8 / Example 4.21): identity encoding on `Fin Q → S`. -/
noncomputable def aggCode {S : Type*} [Nonempty S] (Q : ℕ) : BlockCode S (Fin Q → S) Q where
  enc s := s
  dec s := s
  vacant := {fun _ => Classical.arbitrary S}
  vac := fun _ => Classical.arbitrary S
  vac_mem := Set.mem_singleton _
  dec_enc _ := rfl

/-- Helper: `DetTr.stepConfig` on `Config 0 S` evaluated at an integer `z : ℤ`. -/
theorem stepConfig_zero_apply {S : Type*} (Tr : DetTr S) (ζ : Config 0 S) (z : ℤ) :
    Tr.stepConfig ζ z = Tr (ζ (z - 1 : ℤ), ζ z, ζ (z + 1 : ℤ)) := rfl

theorem shrinkIter_evolve {S : Type*} (Tr : DetTr S) :
    ∀ (r m : ℕ) (ζ : Config 0 S) (x₀ : ℤ) (i : Fin m),
      shrinkIter Tr r (fun j : Fin (m + 2 * r) => ζ (x₀ + (j.1 : ℤ))) i =
        (Tr.stepConfig^[r] ζ) (x₀ + (r : ℤ) + (i.1 : ℤ)) := by
  intro r
  induction r with
  | zero => intro m ζ x₀ i; simp [shrinkIter]
  | succ r ih =>
    intro m ζ x₀ i
    simp only [shrinkIter]
    have hstep_eq :
        shrinkStep Tr (fun j : Fin (m + 2 * r + 2) => ζ (x₀ + (j.1 : ℤ))) =
          fun j : Fin (m + 2 * r) => (Tr.stepConfig ζ) ((x₀ + 1 : ℤ) + (j.1 : ℤ)) := by
      funext j
      unfold shrinkStep
      rw [stepConfig_zero_apply]
      have h1 : (x₀ + 1 : ℤ) + (j.1 : ℤ) - 1 = x₀ + (j.1 : ℤ) := by ring
      have h3 : (x₀ + 1 : ℤ) + (j.1 : ℤ) + 1 = x₀ + ((j.1 + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (x₀ + 1 : ℤ) + (j.1 : ℤ) = x₀ + ((j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h3, h2]
    rw [hstep_eq, ih m (Tr.stepConfig ζ) (x₀ + 1) i, ← Function.iterate_succ_apply Tr.stepConfig r ζ]
    have hpt : (x₀ + 1 : ℤ) + (r : ℤ) + (i.1 : ℤ) = x₀ + ((r + 1 : ℕ) : ℤ) + (i.1 : ℤ) := by
      push_cast; ring
    rw [hpt]

/-- **Example 4.21:** For every `Q > 0`, `CA(Tr, 1, 1)` block-simulates `CA(Tr^Q, Q, Q)` via
the aggregation block code `ι_Q`. -/
theorem example_4_21_aggregated_sim {S : Type*} [Nonempty S] {Q : ℕ} (hQ : 0 < Q) (Tr : DetTr S) :
    IsBlockSimulation hQ Q Tr (aggregatedTr Q Tr) (aggCode Q) := by
  refine isBlockSimulation_of_step hQ hQ Tr (aggregatedTr Q Tr) (aggCode Q) ?_
  intro ξ
  funext (x : ℤ)
  have hQ0 : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  set k : ℤ := x / (Q : ℤ)
  set j : ℕ := (x % (Q : ℤ)).toNat
  have hj : j < Q := by
    have h1 := Int.emod_nonneg x hQ0.ne'
    have h2 := Int.emod_lt_of_pos x hQ0
    omega
  have hx : x = k * (Q : ℤ) + (j : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod x (Q : ℤ)
    have h1 := Int.emod_nonneg x hQ0.ne'
    have h2 : (j : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h1
    nlinarith
  have hRHS : tileConfig hQ (aggCode Q) ((aggregatedTr Q Tr).stepConfig ξ) x =
      shrinkIter Tr Q (concat3 (ξ (k - 1 : ℤ)) (ξ k) (ξ (k + 1 : ℤ))) ⟨j, hj⟩ := by
    rw [hx, tileConfig_block hQ (aggCode Q) ((aggregatedTr Q Tr).stepConfig ξ) k ⟨j, hj⟩]
    rfl
  rw [hRHS]
  have hconcat :
      concat3 (ξ (k - 1 : ℤ)) (ξ k) (ξ (k + 1 : ℤ)) =
        fun idx : Fin (Q + 2 * Q) =>
          tileConfig hQ (aggCode Q) ξ ((k - 1 : ℤ) * (Q : ℤ) + (idx.1 : ℤ)) := by
    funext idx
    unfold concat3
    split_ifs with h1 h2
    · exact (tileConfig_block hQ (aggCode Q) ξ (k - 1 : ℤ) ⟨idx.1, h1⟩).symm
    · have hpt : (k - 1 : ℤ) * (Q : ℤ) + (idx.1 : ℤ) = k * (Q : ℤ) + ((idx.1 - Q : ℕ) : ℤ) := by
        zify [show Q ≤ idx.1 by omega]; ring
      rw [hpt]
      exact (tileConfig_block hQ (aggCode Q) ξ k ⟨idx.1 - Q, by omega⟩).symm
    · have hpt : (k - 1 : ℤ) * (Q : ℤ) + (idx.1 : ℤ) = (k + 1 : ℤ) * (Q : ℤ) + ((idx.1 - 2 * Q : ℕ) : ℤ) := by
        zify [show 2 * Q ≤ idx.1 by omega]; ring
      rw [hpt]
      exact (tileConfig_block hQ (aggCode Q) ξ (k + 1 : ℤ) ⟨idx.1 - 2 * Q, by omega⟩).symm
  rw [hconcat, shrinkIter_evolve Tr Q Q (tileConfig hQ (aggCode Q) ξ) ((k - 1 : ℤ) * (Q : ℤ)) ⟨j, hj⟩]
  have hpt : (k - 1 : ℤ) * (Q : ℤ) + (Q : ℤ) + (j : ℤ) = x := by rw [hx]; ring
  rw [hpt]

/-! ### Definition 4.22: Intrinsically Universal Cellular Automata -/

/-- **Definition 4.22 (Intrinsically universal cellular automaton):**
A deterministic 1D transition function `Tr` over a finite state space `S` is *intrinsically
universal* if for every finite nonempty state space `S'` and every deterministic 1D transition
function `Tr' : DetTr S'`, there exist colony size `Q > 0`, work period `U > 0`, and a block code
`ϕ : BlockCode S S' Q` that is a `(Q, U)`-block simulation of `CA(Tr')` by `CA(Tr)`. -/
def IsIntrinsicallyUniversal {S : Type*} (Tr : DetTr S) : Prop :=
  ∀ (S' : Type) [Fintype S'] [Nonempty S'] (Tr' : DetTr S'),
    ∃ (Q U : ℕ) (hQ : 0 < Q) (ϕ : BlockCode S S' Q),
      IsBlockSimulation hQ U Tr Tr' ϕ

/-! ### Explicit Construction of the Intrinsically Universal CA `UnivTr` (Theorem 4.1) -/

/-- Static role of a cell inside a table-lookup colony (fixed 8-element finite type). -/
inductive EntryRole : Type
  | pad        : EntryRole  -- outside table entries
  | entryStart : EntryRole  -- offset `s = 0`: spawns matcher on `trig`, checks `(a[L-1], b[L-1])`
  | checkAB    : EntryRole  -- offset `s = 2i` (`1 ≤ i < L-1`): checks `(a[L-1-i], b[L-1-i])`
  | checkABC   : EntryRole  -- offset `s = 2L-2`: checks `(a[0], b[0], c[0])`
  | checkC     : EntryRole  -- offset `s = 2L-2+2j` (`1 ≤ j < L`): checks `c[j]`
  | emitHead   : EntryRole  -- offset `s = 4L-2`: emits `outHead` and `streamOut` with `valBit`
  | emitOut    : EntryRole  -- offset `s = 4L-2+2r` (`1 ≤ r < L`): emits `streamOut` with `valBit`
  | pass       : EntryRole  -- pass-through cell inside an entry (forwards matcher unchanged)
  deriving DecidableEq, Repr

instance : Fintype EntryRole where
  elems := {.pad, .entryStart, .checkAB, .checkABC, .checkC, .emitHead, .emitOut, .pass}
  complete x := by cases x <;> simp

/-- Static `Prog` track of a cell in `UnivTr` (fixed finite type, independent of `Tr'`). -/
structure UnivProg where
  isBase      : Bool
  isStateCell : Bool
  isStateEnd  : Bool
  role        : EntryRole
  ka          : Bool
  kb          : Bool
  kc          : Bool
  valBit      : Bool
  deriving DecidableEq, Repr

instance : Fintype UnivProg where
  elems :=
    Finset.univ.biUnion fun isBase =>
    Finset.univ.biUnion fun isStateCell =>
    Finset.univ.biUnion fun isStateEnd =>
    Finset.univ.biUnion fun role =>
    Finset.univ.biUnion fun ka =>
    Finset.univ.biUnion fun kb =>
    Finset.univ.biUnion fun kc =>
    Finset.univ.image fun valBit =>
      ⟨isBase, isStateCell, isStateEnd, role, ka, kb, kc, valBit⟩
  complete x := by
    cases x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- Dynamic working tracks of a cell in `UnivTr` (19 Boolean tracks, fixed finite type). -/
structure UnivDyn where
  stateBit  : Bool  -- stored `L`-bit state (at offsets `0 .. L-1`)
  p0R       : Bool  -- Phase-0 right-moving start clock
  p0L       : Bool  -- Phase-0 left-moving wave launching `streamA0`
  streamA0  : Bool  -- `a`-bits shifting right inside originating colony
  streamA   : Bool  -- `a`-bits active inside target colony (`Δ₂ = 2r`)
  p1R       : Bool  -- Phase-1 right-moving wave launching `streamCL0`
  p1L       : Bool  -- Phase-1 left-moving wave launching `streamB` and `trig`
  streamB   : Bool  -- `b`-bits moving right (`Δ₂ = 2r`)
  trig      : Bool  -- entry-start trigger moving right (`Δ₂ = 2L - 2`)
  streamCL0 : Bool  -- `c`-bits moving left inside originating colony
  streamCL  : Bool  -- `c`-bits moving left inside target colony
  streamC   : Bool  -- `c`-bits bounced right inside target colony (`Δ₂ = -2r`)
  mActive   : Bool  -- speed-1/2 table matcher active flag
  mPhase    : Bool  -- speed-1/2 table matcher hold-phase flag
  outHead   : Bool  -- leading output marker moving right (`Δ₂ = -2L - 1`)
  streamOut : Bool  -- output bits moving right (`Δ₂ = -2L - 1 - 2r`)
  retHead   : Bool  -- leading return marker moving left
  streamRet : Bool  -- returned output bits moving left
  latch     : Bool  -- right-moving latch pulse updating `stateBit` & triggering next period
  deriving DecidableEq, Repr

instance : Fintype UnivDyn :=
  Fintype.ofEquiv
    (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
     Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool)
    { toFun := fun ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ =>
        ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩
      invFun := fun ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ =>
        ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Fixed finite local state space of the intrinsically universal cellular automaton `UnivTr`. -/
abbrev UnivState : Type := UnivProg × UnivDyn

/-- Helper: local latch-now indicator at a cell `s`. -/
def latchNow (s : UnivState) : Bool :=
  (s.1.isBase && s.2.retHead) || s.2.latch

/-- Helper: local table-comparison check performed when the matcher enters cell `c`. -/
def matcherCheck (c : UnivState) : Bool :=
  match c.1.role with
  | .entryStart => decide (c.2.streamA = c.1.ka) && decide (c.2.streamB = c.1.kb)
  | .checkAB    => decide (c.2.streamA = c.1.ka) && decide (c.2.streamB = c.1.kb)
  | .checkABC   => decide (c.2.streamA = c.1.ka) && decide (c.2.streamB = c.1.kb) &&
                   decide (c.2.streamC = c.1.kc)
  | .checkC     => decide (c.2.streamC = c.1.kc)
  | .emitHead   => true
  | .emitOut    => true
  | .pass       => true
  | .pad        => false

/-- **The explicit radius-1 intrinsically universal 1D transition function `UnivTr`**
(Theorem 4.1, Gács Section 4.4, pp. 34–35). Static `Prog` track is preserved identically. -/
def UnivTr : DetTr UnivState :=
  fun ⟨l, c, r⟩ =>
    let p := c.1
    let d := c.2
    let lLatch := latchNow l
    let cLatch := latchNow c
    let incomingMatch : Bool := l.2.mActive && l.2.mPhase
    let (nextMActive, nextMPhase) : Bool × Bool :=
      match p.role with
      | .pad => (false, false)
      | .entryStart =>
        if d.trig then (matcherCheck c, false)
        else if d.mActive && !d.mPhase then (true, true)
        else (false, false)
      | _ =>
        if incomingMatch then (matcherCheck c, false)
        else if d.mActive && !d.mPhase then (true, true)
        else (false, false)
    let emitHeadHere : Bool := (p.role == .emitHead) && incomingMatch
    let emitOutHere : Bool :=
      ((p.role == .emitHead) || (p.role == .emitOut)) && incomingMatch && p.valBit
    (p,
      { stateBit  := if p.isStateCell && cLatch then d.streamRet else d.stateBit
        p0R       := if p.isBase then lLatch else l.2.p0R
        p0L       := if r.1.isBase then r.2.p0R else r.2.p0L
        streamA0  := if p.isStateCell && d.p0L then d.stateBit
                     else if p.isBase then false else l.2.streamA0
        streamA   := if p.isBase then l.2.streamA0 else l.2.streamA
        p1R       := if p.isBase then l.2.p0R else l.2.p1R
        p1L       := if r.1.isBase then r.2.p1R else r.2.p1L
        streamB   := if p.isStateCell && d.p1L then d.stateBit
                     else if p.isBase then false else l.2.streamB
        trig      := if p.isStateEnd && d.p1L then true
                     else if p.isBase then false else l.2.trig
        streamCL0 := if p.isStateCell && d.p1R then d.stateBit
                     else if r.1.isBase then false else r.2.streamCL0
        streamCL  := if r.1.isBase then r.2.streamCL0 else r.2.streamCL
        streamC   := if p.isBase then false
                     else if l.1.isBase then l.2.streamCL else l.2.streamC
        mActive   := nextMActive
        mPhase    := nextMPhase
        outHead   := if p.isBase then false else emitHeadHere || l.2.outHead
        streamOut := if p.isBase then false else emitOutHere || l.2.streamOut
        retHead   := if r.1.isBase then d.outHead else r.2.retHead
        streamRet := if r.1.isBase then d.streamOut else r.2.streamRet
        latch     := if p.isBase then false else lLatch })

/-! ### Binary Encoding Helpers & Table-Lookup Colony Construction -/

/-- Convert a natural number `< 2^L` to its `L`-bit binary representation. -/
def natToBits (L : ℕ) (n : ℕ) : Fin L → Bool :=
  fun i => Nat.testBit n i.1

/-- Convert an `L`-bit binary string back to a natural number `< 2^L`. -/
def bitsToNat {L : ℕ} (b : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if b i then 2 ^ i.1 else 0

theorem bitsToNat_lt {L : ℕ} (b : Fin L → Bool) : bitsToNat b < 2 ^ L := by
  induction L with
  | zero => simp [bitsToNat]
  | succ L ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin L, if b i.castSucc then 2 ^ i.1 else 0) < 2 ^ L :=
      ih (fun i => b i.castSucc)
    have hlast : (if b (Fin.last L) then 2 ^ L else 0) ≤ 2 ^ L := by
      split_ifs <;> omega
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem bitsToNat_natToBits (L : ℕ) : ∀ n < 2 ^ L, bitsToNat (natToBits L n) = n := by
  induction L with
  | zero => intro n hn; simp [bitsToNat]; omega
  | succ L ih =>
    intro n hn
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_zero, Nat.testBit_succ]
    have hhalf : n / 2 < 2 ^ L := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      omega
    have hsum : (∑ x : Fin L, if Nat.testBit (n / 2) x.1 then 2 ^ (x.1 + 1) else 0) =
        2 * bitsToNat (natToBits L (n / 2)) := by
      unfold bitsToNat natToBits
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsum, ih (n / 2) hhalf]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h <;> (simp [h]; omega)

theorem natToBits_bitsToNat {L : ℕ} (b : Fin L → Bool) :
    natToBits L (bitsToNat b) = b := by
  induction L with
  | zero => funext i; exact Fin.elim0 i
  | succ L ih =>
    funext i
    have hsplit : bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun x : Fin L => b x.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    refine Fin.cases ?_ ?_ i
    · dsimp [natToBits]
      rw [hsplit, Nat.testBit_zero]
      cases b 0 <;> simp
    · intro x
      dsimp [natToBits]
      rw [hsplit, Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat (fun y : Fin L => b y.succ)) / 2 =
          bitsToNat (fun y : Fin L => b y.succ) := by
        cases b 0 with
        | false => simp
        | true => simp; omega
      rw [hdiv]
      exact congrFun (ih (fun y : Fin L => b y.succ)) x

/-- Encode a triple `(a, b, c) ∈ (Fin L → Bool)³` as an entry index `e < 2^(3L)`. -/
def tripleToIdx {L : ℕ} (a b c : Fin L → Bool) : Fin (2 ^ (3 * L)) :=
  ⟨bitsToNat a + 2 ^ L * bitsToNat b + 2 ^ (2 * L) * bitsToNat c, by
    have ha := bitsToNat_lt a
    have hb := bitsToNat_lt b
    have hc := bitsToNat_lt c
    have h2 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
    have h3 : 2 ^ (3 * L) = 2 ^ (2 * L) * 2 ^ L := by
      rw [show 3 * L = 2 * L + L by omega, pow_add]
    nlinarith⟩

/-- Decode an entry index `e < 2^(3L)` back to `(a, b, c) ∈ (Fin L → Bool)³`. -/
def idxToTriple {L : ℕ} (e : Fin (2 ^ (3 * L))) :
    (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) :=
  let a := natToBits L (e.1 % 2 ^ L)
  let b := natToBits L ((e.1 / 2 ^ L) % 2 ^ L)
  let c := natToBits L (e.1 / 2 ^ (2 * L))
  (a, b, c)

theorem idxToTriple_tripleToIdx {L : ℕ} (a b c : Fin L → Bool) :
    idxToTriple (tripleToIdx a b c) = (a, b, c) := by
  have ha := bitsToNat_lt a
  have hb := bitsToNat_lt b
  have hc := bitsToNat_lt c
  have h2L : 0 < 2 ^ L := pow_pos (by norm_num) L
  have h22 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
  have hmod1 : (bitsToNat a + 2 ^ L * bitsToNat b + 2 ^ (2 * L) * bitsToNat c) % 2 ^ L =
      bitsToNat a := by
    rw [h22, show bitsToNat a + 2 ^ L * bitsToNat b + 2 ^ L * 2 ^ L * bitsToNat c =
      bitsToNat a + 2 ^ L * (bitsToNat b + 2 ^ L * bitsToNat c) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv1 : (bitsToNat a + 2 ^ L * bitsToNat b + 2 ^ (2 * L) * bitsToNat c) / 2 ^ L =
      bitsToNat b + 2 ^ L * bitsToNat c := by
    rw [h22, show bitsToNat a + 2 ^ L * bitsToNat b + 2 ^ L * 2 ^ L * bitsToNat c =
      bitsToNat a + 2 ^ L * (bitsToNat b + 2 ^ L * bitsToNat c) by ring,
      Nat.add_mul_div_left _ _ h2L, Nat.div_eq_of_lt ha, zero_add]
  have hmod2 : (bitsToNat b + 2 ^ L * bitsToNat c) % 2 ^ L = bitsToNat b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hdiv2 : (bitsToNat a + 2 ^ L * bitsToNat b + 2 ^ (2 * L) * bitsToNat c) / 2 ^ (2 * L) =
      bitsToNat c := by
    have hlt : bitsToNat a + 2 ^ L * bitsToNat b < 2 ^ (2 * L) := by rw [h22]; nlinarith
    rw [Nat.add_mul_div_left _ _ (pow_pos (by norm_num) (2 * L)), Nat.div_eq_of_lt hlt, zero_add]
  unfold idxToTriple tripleToIdx
  dsimp only
  rw [hmod1, hdiv1, hmod2, hdiv2, natToBits_bitsToNat, natToBits_bitsToNat, natToBits_bitsToNat]

theorem tripleToIdx_idxToTriple {L : ℕ} (e : Fin (2 ^ (3 * L))) :
    tripleToIdx (idxToTriple e).1 (idxToTriple e).2.1 (idxToTriple e).2.2 = e := by
  have h2L : 0 < 2 ^ L := pow_pos (by norm_num) L
  have h22 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
  have h3 : 2 ^ (3 * L) = 2 ^ (2 * L) * 2 ^ L := by
    rw [show 3 * L = 2 * L + L by omega, pow_add]
  have hc_lt : e.1 / 2 ^ (2 * L) < 2 ^ L := by
    set n : ℕ := e.1
    have h : n < 2 ^ (3 * L) := e.2
    rw [h3, mul_comm] at h
    exact (Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) (2 * L))).mpr h
  ext
  unfold tripleToIdx idxToTriple
  dsimp only
  rw [bitsToNat_natToBits L _ (Nat.mod_lt _ h2L),
      bitsToNat_natToBits L _ (Nat.mod_lt _ h2L),
      bitsToNat_natToBits L _ hc_lt]
  have h1 := Nat.div_add_mod e.1 (2 ^ L)
  have h2 := Nat.div_add_mod (e.1 / 2 ^ L) (2 ^ L)
  have h3' : (e.1 / 2 ^ L) / 2 ^ L = e.1 / 2 ^ (2 * L) := by rw [Nat.div_div_eq_div_mul, ← h22]
  rw [h3'] at h2
  nlinarith

/-! ### Colony Layout and Exact One-Period Verification of `UnivTr` -/

section UnivVerification

/-- Number of table entries `M = 2^(3L)`. -/
def numEntries (L : ℕ) : ℕ := 2 ^ (3 * L)

/-- Width of each table entry `E = 6L`. -/
def entryWidth (L : ℕ) : ℕ := 6 * L

/-- Colony size `Q = (6 + 6 * 2^(3L)) * L`. -/
def colonySize (L : ℕ) : ℕ := (6 + 6 * numEntries L) * L

/-- Work period `U = 5 * Q + 2 * L + 1`. -/
def workPeriod (L : ℕ) : ℕ := 5 * colonySize L + 2 * L + 1

/-- Latch time `U₀ = 4 * Q + 2 * L + 1`. -/
def latchTime (L : ℕ) : ℕ := 4 * colonySize L + 2 * L + 1

theorem colonySize_pos {L : ℕ} (hL : 2 ≤ L) : 0 < colonySize L := by
  unfold colonySize numEntries
  have : 1 ≤ 2 ^ (3 * L) := Nat.one_le_two_pow
  nlinarith

theorem workPeriod_pos {L : ℕ} (hL : 2 ≤ L) : 0 < workPeriod L := by
  unfold workPeriod; omega

theorem colonySize_bounds {L : ℕ} (hL : 2 ≤ L) :
    2 * L + numEntries L * entryWidth L + 4 * L = colonySize L ∧
    50 * L ≤ colonySize L := by
  unfold colonySize numEntries entryWidth
  have hpow : 64 ≤ 2 ^ (3 * L) := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor <;> nlinarith

/-- Static entry-specific fields `(role, ka, kb, kc, valBit)` for offset `s < 6L` inside entry `e`. -/
def mkEntryFields {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (e : Fin (numEntries L)) (s : ℕ) : EntryRole × Bool × Bool × Bool × Bool :=
  let tr := idxToTriple (L := L) e
  let a := tr.1
  let b := tr.2.1
  let c := tr.2.2
  let out := T (a, b, c)
  if s = 0 then
    (.entryStart, a ⟨L - 1, by omega⟩, b ⟨L - 1, by omega⟩, false, false)
  else if hAB : s % 2 = 0 ∧ s < 2 * L - 2 then
    (.checkAB, a ⟨L - 1 - s / 2, by omega⟩, b ⟨L - 1 - s / 2, by omega⟩, false, false)
  else if s = 2 * L - 2 then
    (.checkABC, a ⟨0, by omega⟩, b ⟨0, by omega⟩, c ⟨0, by omega⟩, false)
  else if hC : s % 2 = 0 ∧ 2 * L ≤ s ∧ s < 4 * L - 2 then
    (.checkC, false, false, c ⟨(s - (2 * L - 2)) / 2, by omega⟩, false)
  else if s = 4 * L - 2 then
    (.emitHead, false, false, false, out ⟨0, by omega⟩)
  else if hOut : s % 2 = 0 ∧ 4 * L ≤ s ∧ s < 6 * L - 2 then
    (.emitOut, false, false, false, out ⟨(s - (4 * L - 2)) / 2, by omega⟩)
  else
    (.pass, false, false, false, false)

/-- Static `Prog` track at offset `j < colonySize L` for transition table `T`. -/
def mkProg {L : ℕ} (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (j : ℕ) : UnivProg :=
  let f : EntryRole × Bool × Bool × Bool × Bool :=
    if hL2 : 2 ≤ L then
      if hEntry : 2 * L ≤ j ∧ j < 2 * L + numEntries L * entryWidth L then
        let rel := j - 2 * L
        let eIdx := rel / entryWidth L
        let s := rel % entryWidth L
        have hE : 0 < entryWidth L := by unfold entryWidth; omega
        have he : eIdx < numEntries L := (Nat.div_lt_iff_lt_mul hE).mpr (by omega)
        mkEntryFields hL2 T ⟨eIdx, he⟩ s
      else (.pad, false, false, false, false)
    else (.pad, false, false, false, false)
  ⟨decide (j = 0), decide (j < L), decide (j = L - 1), f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩

theorem mkProg_isBase {L : ℕ}
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool)) (j : ℕ) :
    (mkProg T j).isBase = decide (j = 0) := rfl

theorem mkProg_isStateCell {L : ℕ}
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool)) (j : ℕ) :
    (mkProg T j).isStateCell = decide (j < L) := rfl

theorem mkProg_isStateEnd {L : ℕ}
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool)) (j : ℕ) :
    (mkProg T j).isStateEnd = decide (j = L - 1) := rfl

theorem entry_decomp {L : ℕ} (hL : 2 ≤ L)
    (e : Fin (numEntries L)) {s : ℕ} (hs : s < entryWidth L) :
    let j := 2 * L + e.1 * entryWidth L + s
    2 * L ≤ j ∧ j < 2 * L + numEntries L * entryWidth L ∧
    (j - 2 * L) / entryWidth L = e.1 ∧ (j - 2 * L) % entryWidth L = s := by
  have hE : 0 < entryWidth L := by unfold entryWidth; omega
  have hrel : 2 * L + e.1 * entryWidth L + s - 2 * L = s + entryWidth L * e.1 := by ring_nf; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have he : e.1 + 1 ≤ numEntries L := e.2
    have h1 : e.1 * entryWidth L + s < (e.1 + 1) * entryWidth L := by
      rw [Nat.add_mul, one_mul]; omega
    have h2 : (e.1 + 1) * entryWidth L ≤ numEntries L * entryWidth L := Nat.mul_le_mul_right _ he
    omega
  · rw [hrel, Nat.add_mul_div_left s e.1 hE, Nat.div_eq_of_lt hs, zero_add]
  · rw [hrel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- Clean evaluation of `mkProg` inside entry `e` at offset `s < 6L`. -/
theorem mkProg_at_entry {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (e : Fin (numEntries L)) {s : ℕ} (hs : s < entryWidth L) :
    let j := 2 * L + e.1 * entryWidth L + s
    let f := mkEntryFields hL T e s
    mkProg T j =
      ⟨decide (j = 0), decide (j < L), decide (j = L - 1), f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩ := by
  have ⟨h1, h2, hdiv, hmod⟩ := entry_decomp hL e hs
  set j := 2 * L + e.1 * entryWidth L + s
  have h12 : 2 * L ≤ j ∧ j < 2 * L + numEntries L * entryWidth L := ⟨h1, h2⟩
  have hfin : (⟨(j - 2 * L) / entryWidth L, by
      have hE : 0 < entryWidth L := by unfold entryWidth; omega
      exact (Nat.div_lt_iff_lt_mul hE).mpr (by omega)⟩ : Fin (numEntries L)) = e :=
    Fin.ext hdiv
  unfold mkProg
  simp only [hL, dite_true, h12, and_self, hfin, hmod]

theorem mkProg_role_pad_iff {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool)) (j : ℕ) :
    (mkProg T j).role = .pad ↔ ¬(2 * L ≤ j ∧ j < 2 * L + numEntries L * entryWidth L) := by
  unfold mkProg
  simp only [hL, dite_true]
  split_ifs with hEntry
  · simp only [hEntry]
    unfold mkEntryFields
    split_ifs <;> decide
  · exact iff_of_true rfl hEntry

theorem mkProg_role_entryStart_iff {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool)) (j : ℕ) :
    (mkProg T j).role = .entryStart ↔
      ∃ e : Fin (numEntries L), j = 2 * L + e.1 * entryWidth L := by
  constructor
  · intro h
    unfold mkProg at h
    simp only [hL, dite_true] at h
    split_ifs at h with hEntry
    have hE : 0 < entryWidth L := by unfold entryWidth; omega
    have he : (j - 2 * L) / entryWidth L < numEntries L :=
      (Nat.div_lt_iff_lt_mul hE).mpr (by omega)
    have hs0 : (j - 2 * L) % entryWidth L = 0 := by
      unfold mkEntryFields at h
      split_ifs at h with h0
      exact h0
    refine ⟨⟨(j - 2 * L) / entryWidth L, he⟩, ?_⟩
    have hdm := Nat.div_add_mod (j - 2 * L) (entryWidth L)
    rw [hs0, add_zero, mul_comm] at hdm
    dsimp only
    omega
  · rintro ⟨e, rfl⟩
    have hprog := mkProg_at_entry hL T e (s := 0) (by unfold entryWidth; omega)
    dsimp only at hprog
    rw [add_zero] at hprog
    rw [hprog]
    unfold mkEntryFields
    simp

/-- Initial dynamic state at offset `j` for a colony encoding `L`-bit vector `v`. -/
def mkInitDyn {L : ℕ} (v : Fin L → Bool) (j : ℕ) : UnivDyn :=
  { stateBit  := if h : j < L then v ⟨j, h⟩ else false
    p0R       := decide (j = 0)
    p0L       := false
    streamA0  := false
    streamA   := false
    p1R       := false
    p1L       := false
    streamB   := false
    trig      := false
    streamCL0 := false
    streamCL  := false
    streamC   := false
    mActive   := false
    mPhase    := false
    outHead   := false
    streamOut := false
    retHead   := false
    streamRet := false
    latch     := false }

/-- Colony codeword for `L`-bit vector `v`. -/
def mkCodeword {L : ℕ} (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (v : Fin L → Bool) (j : Fin (colonySize L)) : UnivState :=
  (mkProg T j.1, mkInitDyn v j.1)

/-- Tiled initial configuration on `ℤ` for a bit-vector configuration `ξ : ℤ → (Fin L → Bool)`. -/
def mkTiledConfig {L : ℕ}
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) : Config 0 UnivState :=
  fun (x : ℤ) =>
    let Q := colonySize L
    let k : ℤ := x / (Q : ℤ)
    let j : ℕ := (x % (Q : ℤ)).toNat
    (mkProg T j, mkInitDyn (ξ k) j)

/-- Exact prefix-match predicate for entry `e` against `(a, b, c)` up to entry offset `s < 6L`. -/
def entryMatchUpTo {L : ℕ} (e : Fin (numEntries L))
    (a b c : Fin L → Bool) (s : ℕ) : Prop :=
  let tr := idxToTriple (L := L) e
  (∀ i : Fin L, 2 * i.1 ≤ s → a ⟨L - 1 - i.1, by omega⟩ = tr.1 ⟨L - 1 - i.1, by omega⟩ ∧
                                b ⟨L - 1 - i.1, by omega⟩ = tr.2.1 ⟨L - 1 - i.1, by omega⟩) ∧
  (∀ r : Fin L, 2 * L - 2 + 2 * r.1 ≤ s → c r = tr.2.2 r)

theorem entryMatchUpTo_full {L : ℕ} (hL : 2 ≤ L) (e : Fin (numEntries L))
    (a b c : Fin L → Bool) {s : ℕ} (hs : 4 * L - 4 ≤ s) :
    entryMatchUpTo e a b c s ↔ e = tripleToIdx a b c := by
  unfold entryMatchUpTo
  constructor
  · rintro ⟨hAB, hC⟩
    have htr : idxToTriple e = (a, b, c) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext idx
        have hidx := idx.2
        have h := (hAB ⟨L - 1 - idx.1, by omega⟩ (by omega)).1
        have heq : (⟨L - 1 - (L - 1 - idx.1), by omega⟩ : Fin L) = idx := Fin.ext (by dsimp; omega)
        rw [heq] at h; exact h.symm
      · funext idx
        have hidx := idx.2
        have h := (hAB ⟨L - 1 - idx.1, by omega⟩ (by omega)).2
        have heq : (⟨L - 1 - (L - 1 - idx.1), by omega⟩ : Fin L) = idx := Fin.ext (by dsimp; omega)
        rw [heq] at h; exact h.symm
      · funext idx
        have hidx := idx.2
        exact (hC idx (by omega)).symm
    rw [← tripleToIdx_idxToTriple e, htr]
  · rintro rfl
    rw [idxToTriple_tripleToIdx]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- Cell-level spacetime invariant for `UnivTr` at `(k, j, t)`, packaged as a named structure. -/
structure CellInv {L : ℕ}
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) (st : UnivState) (k : ℤ) (j t : ℕ) : Prop where
  prog      : st.1 = mkProg T j
  p0R       : st.2.p0R = true ↔ (t < colonySize L ∧ j = t) ∨ (t = workPeriod L ∧ j = 0)
  p0L       : st.2.p0L = true ↔ 1 ≤ t ∧ t ≤ colonySize L ∧ j + t = colonySize L
  streamA0  : st.2.streamA0 = true ↔
      ∃ r : Fin L, (t : ℤ) = (colonySize L : ℤ) + j - 2 * r.1 + 1 ∧ r.1 ≤ j ∧ ξ k r = true
  streamA   : st.2.streamA = true ↔
      ∃ r : Fin L, (t : ℤ) = 2 * (colonySize L : ℤ) + j - 2 * r.1 + 1 ∧ ξ (k - 1) r = true
  p1R       : st.2.p1R = true ↔ colonySize L ≤ t ∧ t < 2 * colonySize L ∧ j + colonySize L = t
  p1L       : st.2.p1L = true ↔ colonySize L + 1 ≤ t ∧ t ≤ 2 * colonySize L ∧ j + t = 2 * colonySize L
  streamB   : st.2.streamB = true ↔
      ∃ r : Fin L, (t : ℤ) = 2 * (colonySize L : ℤ) + j - 2 * r.1 + 1 ∧ r.1 ≤ j ∧ ξ k r = true
  trig      : st.2.trig = true ↔
      (t : ℤ) = 2 * (colonySize L : ℤ) + j - 2 * ((L - 1 : ℕ) : ℤ) + 1 ∧ L - 1 ≤ j
  streamCL0 : st.2.streamCL0 = true ↔
      ∃ r : Fin L, (t : ℤ) = (colonySize L : ℤ) + 2 * r.1 - j + 1 ∧ j ≤ r.1 ∧ ξ k r = true
  streamCL  : st.2.streamCL = true ↔
      ∃ r : Fin L, (t : ℤ) = 2 * (colonySize L : ℤ) + 2 * r.1 - j + 1 ∧ ξ (k + 1) r = true
  streamC   : st.2.streamC = true ↔
      ∃ r : Fin L, (t : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * r.1 + 1 ∧ 1 ≤ j ∧ ξ (k + 1) r = true
  mWait     : (st.2.mActive = true ∧ st.2.mPhase = false) ↔
      ∃ (e : Fin (numEntries L)) (s : ℕ), s < entryWidth L ∧
        j = 2 * L + e.1 * entryWidth L + s ∧
        (t : ℤ) = 2 * (colonySize L : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
          2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 2 ∧
        entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) s
  mReady    : (st.2.mActive = true ∧ st.2.mPhase = true) ↔
      ∃ (e : Fin (numEntries L)) (s : ℕ), s < entryWidth L ∧
        j = 2 * L + e.1 * entryWidth L + s ∧
        (t : ℤ) = 2 * (colonySize L : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
          2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 3 ∧
        entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) s
  outHead   : st.2.outHead = true ↔
      2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) ≤ j ∧
      (t : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2
  streamOut : st.2.streamOut = true ↔
      ∃ r : Fin L,
        2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) + 2 * r.1 ≤ j ∧
        (t : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2 + 2 * r.1 ∧
        T (ξ (k - 1), ξ k, ξ (k + 1)) r = true
  retHead   : st.2.retHead = true ↔ (t : ℤ) = (latchTime L : ℤ) - j
  streamRet : st.2.streamRet = true ↔
      ∃ r : Fin L, (t : ℤ) = (latchTime L : ℤ) + 2 * r.1 - j ∧
        T (ξ (k - 1), ξ k, ξ (k + 1)) r = true
  latch     : st.2.latch = true ↔ 1 ≤ j ∧ t = latchTime L + j
  stateBit  : st.2.stateBit = true ↔
      ∃ hjL : j < L,
        (if t ≤ latchTime L + j then ξ k ⟨j, hjL⟩ else T (ξ (k - 1), ξ k, ξ (k + 1)) ⟨j, hjL⟩) = true

/-- Configuration-wide spacetime invariant at time `t`. -/
def SpaceTimeInv {L : ℕ}
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) (ζ : Config 0 UnivState) (t : ℕ) : Prop :=
  ∀ (k : ℤ) (j : ℕ), j < colonySize L →
    CellInv T ξ (ζ (k * (colonySize L : ℤ) + (j : ℤ))) k j t

/-- Base case `t = 0`: `mkTiledConfig T ξ` satisfies `SpaceTimeInv T ξ _ 0`. -/
theorem spaceTimeInv_zero {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) :
    SpaceTimeInv T ξ (mkTiledConfig T ξ) 0 := by
  have hQpos : 0 < colonySize L := colonySize_pos hL
  have hQ0 : (0 : ℤ) < (colonySize L : ℤ) := Nat.cast_pos.mpr hQpos
  have ⟨_, hQbig⟩ := colonySize_bounds hL
  intro k j hj
  have hdiv : (k * (colonySize L : ℤ) + (j : ℤ)) / (colonySize L : ℤ) = k := by
    rw [Int.mul_add_ediv_right _ _ hQ0.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hj), add_zero]
  have hmod : ((k * (colonySize L : ℤ) + (j : ℤ)) % (colonySize L : ℤ)).toNat = j := by
    rw [Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hj), Int.toNat_natCast]
  have hst : mkTiledConfig T ξ (k * (colonySize L : ℤ) + (j : ℤ)) =
      (mkProg T j, mkInitDyn (ξ k) j) := by
    unfold mkTiledConfig; simp only [hdiv, hmod]
  rw [hst]
  refine
    { prog := rfl
      p0R := by simp only [mkInitDyn, decide_eq_true_eq, workPeriod]; omega
      p0L := by simp only [mkInitDyn, Bool.false_eq_true, false_iff]; omega
      streamA0 := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; have := r.2; omega
      streamA := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; have := r.2; omega
      p1R := by simp only [mkInitDyn, Bool.false_eq_true, false_iff]; omega
      p1L := by simp only [mkInitDyn, Bool.false_eq_true, false_iff]; omega
      streamB := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; have := r.2; omega
      trig := by simp only [mkInitDyn, Bool.false_eq_true, false_iff]; omega
      streamCL0 := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; have := r.2; omega
      streamCL := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; have := r.2; omega
      streamC := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; have := r.2; omega
      mWait := by
        simp only [mkInitDyn, Bool.false_eq_true, false_and, false_iff, not_exists]
        intro e s hs; omega
      mReady := by
        simp only [mkInitDyn, Bool.false_eq_true, and_self, false_iff, not_exists]
        intro e s hs; omega
      outHead := by simp only [mkInitDyn, Bool.false_eq_true, false_iff]; omega
      streamOut := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists]
        intro r h; omega
      retHead := by simp only [mkInitDyn, Bool.false_eq_true, false_iff, latchTime]; omega
      streamRet := by
        simp only [mkInitDyn, Bool.false_eq_true, false_iff, not_exists, latchTime]
        intro r h; omega
      latch := by simp only [mkInitDyn, Bool.false_eq_true, false_iff, latchTime]; omega
      stateBit := by
        simp only [mkInitDyn, latchTime]
        constructor
        · intro h
          by_cases hjL : j < L
          · simp only [hjL, dite_true] at h
            exact ⟨hjL, by simp [h]⟩
          · simp only [hjL, dite_false] at h
            exact absurd h (by decide)
        · rintro ⟨hjL, h⟩
          simp only [hjL, dite_true]
          simpa using h }

/-- Helper: `matcherCheck` at entry `(e, s)` evaluates the exact step check when `streamA`,
`streamB`, `streamC` satisfy `CellInv` at `t = t_entry + 2s`. -/
theorem matcherCheck_entry {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (a b c : Fin L → Bool) (e : Fin (numEntries L)) {s : ℕ} (hs : s < entryWidth L)
    (d : UnivDyn)
    (hA : d.streamA = true ↔ ∃ r : Fin L, (2 * s : ℤ) - 2 * ((L - 1 : ℕ) : ℤ) = (s : ℤ) - 2 * r.1 ∧ a r = true)
    (hB : d.streamB = true ↔ ∃ r : Fin L, (2 * s : ℤ) - 2 * ((L - 1 : ℕ) : ℤ) = (s : ℤ) - 2 * r.1 ∧ b r = true)
    (hC : d.streamC = true ↔ ∃ r : Fin L, (2 * s : ℤ) - 2 * ((L - 1 : ℕ) : ℤ) = (s : ℤ) + 2 * r.1 ∧ c r = true) :
    let j := 2 * L + e.1 * entryWidth L + s
    let tr := idxToTriple (L := L) e
    (matcherCheck (mkProg T j, d) = true ↔
      (if hAB : s % 2 = 0 ∧ s ≤ 2 * L - 2 then
         a ⟨L - 1 - s / 2, by omega⟩ = tr.1 ⟨L - 1 - s / 2, by omega⟩ ∧
         b ⟨L - 1 - s / 2, by omega⟩ = tr.2.1 ⟨L - 1 - s / 2, by omega⟩
       else True) ∧
      (if hC' : s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4 then
         c ⟨(s - (2 * L - 2)) / 2, by omega⟩ = tr.2.2 ⟨(s - (2 * L - 2)) / 2, by omega⟩
       else True)) := by
  have hStreamA_at : ∀ (hpar : s % 2 = 0) (hle : s ≤ 2 * L - 2),
      d.streamA = a ⟨L - 1 - s / 2, by omega⟩ := by
    intro hpar hle
    apply Bool.eq_iff_iff.mpr; rw [hA]
    constructor
    · rintro ⟨r, hr, ha⟩; have := r.2
      have hreq : r = ⟨L - 1 - s / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [← hreq]
    · intro ha; exact ⟨⟨L - 1 - s / 2, by omega⟩, by dsimp; omega, ha⟩
  have hStreamB_at : ∀ (hpar : s % 2 = 0) (hle : s ≤ 2 * L - 2),
      d.streamB = b ⟨L - 1 - s / 2, by omega⟩ := by
    intro hpar hle
    apply Bool.eq_iff_iff.mpr; rw [hB]
    constructor
    · rintro ⟨r, hr, hb⟩; have := r.2
      have hreq : r = ⟨L - 1 - s / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [← hreq]
    · intro hb; exact ⟨⟨L - 1 - s / 2, by omega⟩, by dsimp; omega, hb⟩
  have hStreamC_at : ∀ (hpar : s % 2 = 0) (hlo : 2 * L - 2 ≤ s) (hhi : s ≤ 4 * L - 4),
      d.streamC = c ⟨(s - (2 * L - 2)) / 2, by omega⟩ := by
    intro hpar hlo hhi
    apply Bool.eq_iff_iff.mpr; rw [hC]
    constructor
    · rintro ⟨r, hr, hc⟩; have := r.2
      have hreq : r = ⟨(s - (2 * L - 2)) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [← hreq]
    · intro hc; exact ⟨⟨(s - (2 * L - 2)) / 2, by omega⟩, by dsimp; omega, hc⟩
  dsimp only
  rw [mkProg_at_entry hL T e hs]
  by_cases hs0 : s = 0
  · subst hs0
    have hmk : mkEntryFields hL T e 0 =
        (.entryStart, (idxToTriple e).1 ⟨L - 1, by omega⟩,
          (idxToTriple e).2.1 ⟨L - 1, by omega⟩, false, false) := by
      unfold mkEntryFields; simp
    rw [hmk]
    have hA0 := hStreamA_at (by omega) (by omega)
    have hB0 := hStreamB_at (by omega) (by omega)
    have hAB0 : (0 % 2 = 0 ∧ 0 ≤ 2 * L - 2) := by omega
    have hC0 : ¬(0 % 2 = 0 ∧ 2 * L - 2 ≤ 0 ∧ 0 ≤ 4 * L - 4) := by omega
    rw [dite_eq_left hAB0, dite_eq_right hC0]
    simp only [matcherCheck, Bool.and_eq_true, decide_eq_true_eq, hA0, hB0, Nat.zero_div,
      Nat.sub_zero, and_true]
  · by_cases hsAB : s % 2 = 0 ∧ s < 2 * L - 2
    · have hmk : mkEntryFields hL T e s =
          (.checkAB, (idxToTriple e).1 ⟨L - 1 - s / 2, by omega⟩,
            (idxToTriple e).2.1 ⟨L - 1 - s / 2, by omega⟩, false, false) := by
        unfold mkEntryFields; rw [ite_eq_right hs0, dite_eq_left hsAB]
      rw [hmk]
      have hA' := hStreamA_at hsAB.1 (by omega)
      have hB' := hStreamB_at hsAB.1 (by omega)
      have hAB' : s % 2 = 0 ∧ s ≤ 2 * L - 2 := ⟨hsAB.1, by omega⟩
      have hCfalse : ¬(s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4) := by omega
      rw [dite_eq_left hAB', dite_eq_right hCfalse]
      simp only [matcherCheck, Bool.and_eq_true, decide_eq_true_eq, hA', hB', and_true]
    · by_cases hsABC : s = 2 * L - 2
      · have hmk : mkEntryFields hL T e s =
            (.checkABC, (idxToTriple e).1 ⟨0, by omega⟩,
              (idxToTriple e).2.1 ⟨0, by omega⟩, (idxToTriple e).2.2 ⟨0, by omega⟩, false) := by
          unfold mkEntryFields; rw [ite_eq_right hs0, dite_eq_right hsAB, ite_eq_left hsABC]
        rw [hmk]
        have hpar : s % 2 = 0 := by omega
        have hA' := hStreamA_at hpar (by omega)
        have hB' := hStreamB_at hpar (by omega)
        have hC' := hStreamC_at hpar (by omega) (by omega)
        have hidx1 : (⟨L - 1 - s / 2, by omega⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨(s - (2 * L - 2)) / 2, by omega⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hA' hB'; rw [hidx2] at hC'
        have hABt : s % 2 = 0 ∧ s ≤ 2 * L - 2 := ⟨hpar, by omega⟩
        have hCt : s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4 := ⟨hpar, by omega, by omega⟩
        rw [dite_eq_left hABt, dite_eq_left hCt]
        simp only [matcherCheck, Bool.and_eq_true, decide_eq_true_eq, hA', hB', hC',
          hidx1, hidx2]
      · by_cases hsC : s % 2 = 0 ∧ 2 * L ≤ s ∧ s < 4 * L - 2
        · have hmk : mkEntryFields hL T e s =
              (.checkC, false, false, (idxToTriple e).2.2 ⟨(s - (2 * L - 2)) / 2, by omega⟩, false) := by
            unfold mkEntryFields
            rw [ite_eq_right hs0, dite_eq_right hsAB, ite_eq_right hsABC, dite_eq_left hsC]
          rw [hmk]
          have hC' := hStreamC_at hsC.1 (by omega) (by omega)
          have hABf : ¬(s % 2 = 0 ∧ s ≤ 2 * L - 2) := by omega
          have hCt : s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4 := ⟨hsC.1, by omega, by omega⟩
          rw [dite_eq_right hABf, dite_eq_left hCt]
          simp only [matcherCheck, decide_eq_true_eq, hC', true_and]
        · have hABf : ¬(s % 2 = 0 ∧ s ≤ 2 * L - 2) := by omega
          have hCf : ¬(s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4) := by omega
          have htrue : matcherCheck (⟨decide (2 * L + e.1 * entryWidth L + s = 0),
              decide (2 * L + e.1 * entryWidth L + s < L),
              decide (2 * L + e.1 * entryWidth L + s = L - 1),
              (mkEntryFields hL T e s).1, (mkEntryFields hL T e s).2.1,
              (mkEntryFields hL T e s).2.2.1, (mkEntryFields hL T e s).2.2.2.1,
              (mkEntryFields hL T e s).2.2.2.2⟩, d) = true := by
            unfold mkEntryFields
            rw [ite_eq_right hs0, dite_eq_right hsAB, ite_eq_right hsABC, dite_eq_right hsC]
            split_ifs <;> rfl
          rw [dite_eq_right hABf, dite_eq_right hCf]
          simp only [htrue, and_self]

/-! #### Modular per-track step lemmas for `spaceTimeInv_step` -/

/-- Step lemma for the matcher tracks (`mWait` and `mReady`). -/
theorem step_matcher {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) {l c r : UnivState} {k : ℤ} {j t : ℕ}
    (_hj : j < colonySize L)
    (hC : CellInv T ξ c k j t)
    (hL_inv : CellInv T ξ l (if j = 0 then k - 1 else k) (if j = 0 then colonySize L - 1 else j - 1) t) :
    let st' := UnivTr (l, c, r)
    ((st'.2.mActive = true ∧ st'.2.mPhase = false) ↔
      ∃ (e : Fin (numEntries L)) (s : ℕ), s < entryWidth L ∧
        j = 2 * L + e.1 * entryWidth L + s ∧
        ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
          2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 2 ∧
        entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) s) ∧
    ((st'.2.mActive = true ∧ st'.2.mPhase = true) ↔
      ∃ (e : Fin (numEntries L)) (s : ℕ), s < entryWidth L ∧
        j = 2 * L + e.1 * entryWidth L + s ∧
        ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
          2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 3 ∧
        entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) s) := by
  set Q := colonySize L
  have ⟨_, hQbig⟩ := colonySize_bounds hL
  dsimp only [UnivTr]
  rw [hC.prog]
  by_cases hEntry : 2 * L ≤ j ∧ j < 2 * L + numEntries L * entryWidth L
  · have hE : 0 < entryWidth L := by unfold entryWidth; omega
    set eIdx := (j - 2 * L) / entryWidth L
    set s := (j - 2 * L) % entryWidth L
    have he : eIdx < numEntries L := (Nat.div_lt_iff_lt_mul hE).mpr (by omega)
    let e : Fin (numEntries L) := ⟨eIdx, he⟩
    have hs : s < entryWidth L := Nat.mod_lt _ hE
    have hj_eq : j = 2 * L + e.1 * entryWidth L + s := by
      have hdm := Nat.div_add_mod (j - 2 * L) (entryWidth L)
      rw [mul_comm] at hdm; dsimp only [e, eIdx, s]; omega
    have huniq : ∀ (e' : Fin (numEntries L)) (s' : ℕ), s' < entryWidth L →
        j = 2 * L + e'.1 * entryWidth L + s' → e' = e ∧ s' = s := by
      intro e' s' hs' hjeq'
      have ⟨_, _, hdiv', hmod'⟩ := entry_decomp hL e' hs'
      rw [← hjeq'] at hdiv' hmod'
      exact ⟨Fin.ext hdiv'.symm, hmod'.symm⟩
    have hMatchAt : (t : ℤ) = 2 * (Q : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
        2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 1 →
        (matcherCheck c = true ↔
          (if hAB : s % 2 = 0 ∧ s ≤ 2 * L - 2 then
             ξ (k - 1) ⟨L - 1 - s / 2, by omega⟩ = (idxToTriple e).1 ⟨L - 1 - s / 2, by omega⟩ ∧
             ξ k ⟨L - 1 - s / 2, by omega⟩ = (idxToTriple e).2.1 ⟨L - 1 - s / 2, by omega⟩
           else True) ∧
          (if hC' : s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4 then
             ξ (k + 1) ⟨(s - (2 * L - 2)) / 2, by omega⟩ =
               (idxToTriple e).2.2 ⟨(s - (2 * L - 2)) / 2, by omega⟩
           else True)) := by
      intro ht_eq
      have hA' : c.2.streamA = true ↔
          ∃ r : Fin L, (2 * s : ℤ) - 2 * ((L - 1 : ℕ) : ℤ) = (s : ℤ) - 2 * r.1 ∧
            ξ (k - 1) r = true := by
        rw [hC.streamA]; constructor <;> (rintro ⟨r, hr, h⟩; exact ⟨r, by omega, h⟩)
      have hB' : c.2.streamB = true ↔
          ∃ r : Fin L, (2 * s : ℤ) - 2 * ((L - 1 : ℕ) : ℤ) = (s : ℤ) - 2 * r.1 ∧
            ξ k r = true := by
        rw [hC.streamB]
        constructor
        · rintro ⟨r, hr, _, h⟩; exact ⟨r, by omega, h⟩
        · rintro ⟨r, hr, h⟩; have := r.2; exact ⟨r, by omega, by omega, h⟩
      have hC' : c.2.streamC = true ↔
          ∃ r : Fin L, (2 * s : ℤ) - 2 * ((L - 1 : ℕ) : ℤ) = (s : ℤ) + 2 * r.1 ∧
            ξ (k + 1) r = true := by
        rw [hC.streamC]
        constructor
        · rintro ⟨r, hr, _, h⟩; exact ⟨r, by omega, h⟩
        · rintro ⟨r, hr, h⟩; exact ⟨r, by omega, by omega, h⟩
      have hc_eq : c = (mkProg T (2 * L + e.1 * entryWidth L + s), c.2) := by
        rw [← hj_eq, ← hC.prog]
      rw [hc_eq]
      exact matcherCheck_entry hL T (ξ (k - 1)) (ξ k) (ξ (k + 1)) e hs c.2 hA' hB' hC'
    have hhold : (c.2.mActive && !c.2.mPhase) = true ↔
        ∃ (e' : Fin (numEntries L)) (s' : ℕ), s' < entryWidth L ∧
          j = 2 * L + e'.1 * entryWidth L + s' ∧
          (t : ℤ) = 2 * (Q : ℤ) + (2 * L + e'.1 * entryWidth L : ℕ) -
            2 * ((L - 1 : ℕ) : ℤ) + 2 * s' + 2 ∧
          entryMatchUpTo e' (ξ (k - 1)) (ξ k) (ξ (k + 1)) s' := by
      simp only [Bool.and_eq_true, Bool.not_eq_true']; exact hC.mWait
    by_cases hs0 : s = 0
    · have hrole : (mkProg T j).role = .entryStart :=
        (mkProg_role_entryStart_iff hL T j).mpr ⟨e, by omega⟩
      rw [hrole]; dsimp only
      have htrig_iff : c.2.trig = true ↔
          (t : ℤ) = 2 * (Q : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) - 2 * ((L - 1 : ℕ) : ℤ) + 1 := by
        rw [hC.trig]; omega
      constructor
      · constructor
        · intro h
          cases htr : c.2.trig
          · simp only [htr, Bool.false_eq_true, ite_false] at h
            split_ifs at h <;> simp at h
          · simp only [htr, ite_true, and_true] at h
            have ht_eq : (t : ℤ) = 2 * (Q : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
                2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 1 := by have := htrig_iff.mp htr; omega
            have hmc := (hMatchAt ht_eq).mp h
            refine ⟨e, s, hs, hj_eq, by omega, fun i hi => ?_, fun r hr => by omega⟩
            have hi0 : i.1 = 0 := by omega
            have hAB : s % 2 = 0 ∧ s ≤ 2 * L - 2 := by omega
            have h1' := hmc.1
            rw [dite_eq_left hAB] at h1'
            simp only [hs0, Nat.zero_div, Nat.sub_zero] at h1'
            simpa [hi0] using h1'
        · rintro ⟨e', s', hs', hjeq', ht_eq', hmatch⟩
          obtain ⟨rfl, rfl⟩ := huniq e' s' hs' hjeq'
          have htr : c.2.trig = true := htrig_iff.mpr (by omega)
          simp only [htr, ite_true, and_true]
          apply (hMatchAt (by omega)).mpr
          have hAB : s % 2 = 0 ∧ s ≤ 2 * L - 2 := by omega
          have hCf : ¬(s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4) := by omega
          have h0' := hmatch.1 ⟨0, by omega⟩ (by dsimp; omega)
          dsimp only at h0'
          rw [dite_eq_left hAB, dite_eq_right hCf]
          simp only [and_true, hs0, Nat.zero_div, Nat.sub_zero]
          exact h0'
      · have hdisj : (c.2.mActive && !c.2.mPhase) = true → c.2.trig = false := by
          intro h1
          rcases hhold.mp h1 with ⟨e', s', hs', hjeq', ht_eq', _⟩
          obtain ⟨rfl, rfl⟩ := huniq e' s' hs' hjeq'
          cases htr : c.2.trig
          · rfl
          · have := htrig_iff.mp htr; omega
        constructor
        · intro h
          cases htr : c.2.trig
          · simp only [htr, Bool.false_eq_true, ite_false] at h
            cases hh : (c.2.mActive && !c.2.mPhase)
            · simp [hh] at h
            · rcases hhold.mp hh with ⟨e', s', hs', hjeq', ht_eq', hm⟩
              exact ⟨e', s', hs', hjeq', by omega, hm⟩
          · simp [htr] at h
        · rintro ⟨e', s', hs', hjeq', ht_eq', hm⟩
          have hh : (c.2.mActive && !c.2.mPhase) = true := hhold.mpr ⟨e', s', hs', hjeq', by omega, hm⟩
          simp [hdisj hh, hh]
    · have hnotPad : (mkProg T j).role ≠ .pad :=
        mt (mkProg_role_pad_iff hL T j).mp (not_not.mpr hEntry)
      have hnotStart : (mkProg T j).role ≠ .entryStart := by
        intro hst
        rcases (mkProg_role_entryStart_iff hL T j).mp hst with ⟨e', heq'⟩
        obtain ⟨_, hs'⟩ := huniq e' 0 (by unfold entryWidth; omega) (by omega)
        exact hs0 hs'.symm
      have hbranch : ∀ (r : EntryRole) (a1 a2 : Bool × Bool),
          r ≠ .pad → r ≠ .entryStart →
          (match r with
            | .pad => (false, false)
            | .entryStart => a1
            | _ => a2) = a2 := by
        rintro (_ | _ | _ | _ | _ | _ | _ | _) a1 a2 h1 h2 <;>
          first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
      rw [hbranch _ _ _ hnotPad hnotStart]
      have hj_ne0 : j ≠ 0 := by omega
      have hL_match : (l.2.mActive && l.2.mPhase) = true ↔
          (t : ℤ) = 2 * (Q : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) - 2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 1 ∧
          entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) (s - 1) := by
        simp only [Bool.and_eq_true, hL_inv.mReady, hj_ne0, ↓reduceIte]
        constructor
        · rintro ⟨e', s', hs', hjeq', ht_eq', hm'⟩
          have hjeq1 : j = 2 * L + e'.1 * entryWidth L + (s' + 1) := by omega
          have hlt' : s' + 1 < entryWidth L := by
            by_contra hge
            have hjmod : (j - 2 * L) % entryWidth L = 0 := by
              have : j - 2 * L = (e'.1 + 1) * entryWidth L := by rw [Nat.add_mul, one_mul]; omega
              rw [this, Nat.mul_mod_left]
            exact hs0 hjmod
          obtain ⟨rfl, hs_eq⟩ := huniq e' (s' + 1) hlt' hjeq1
          exact ⟨by omega, by rwa [show s - 1 = s' by omega]⟩
        · rintro ⟨ht_eq', hm'⟩
          exact ⟨e, s - 1, by omega, by omega, by omega, hm'⟩
      constructor
      · constructor
        · intro h
          cases hinc : (l.2.mActive && l.2.mPhase)
          · simp only [hinc, Bool.false_eq_true, ite_false] at h
            split_ifs at h <;> simp at h
          · simp only [hinc, ite_true, and_true] at h
            obtain ⟨ht_eq, hprev⟩ := hL_match.mp hinc
            have hmc := (hMatchAt ht_eq).mp h
            refine ⟨e, s, hs, hj_eq, by omega, fun i hi => ?_, fun r hr => ?_⟩
            · by_cases hilt : 2 * i.1 ≤ s - 1
              · exact hprev.1 i hilt
              · have hpar : s % 2 = 0 ∧ s ≤ 2 * L - 2 := by have := i.2; omega
                have h1' := hmc.1; rw [dite_eq_left hpar] at h1'
                have hieq : s / 2 = i.1 := by omega
                simpa [hieq] using h1'
            · by_cases hrlt : 2 * L - 2 + 2 * r.1 ≤ s - 1
              · exact hprev.2 r hrlt
              · have hpar : s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4 := by have := r.2; omega
                have h2' := hmc.2; rw [dite_eq_left hpar] at h2'
                have hreq : (⟨(s - (2 * L - 2)) / 2, by omega⟩ : Fin L) = r := Fin.ext (by dsimp; omega)
                simpa [hreq] using h2'
        · rintro ⟨e', s', hs', hjeq', ht_eq', hm⟩
          obtain ⟨rfl, rfl⟩ := huniq e' s' hs' hjeq'
          have hprev : entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) (s - 1) :=
            ⟨fun i hi => hm.1 i (by omega), fun r hr => hm.2 r (by omega)⟩
          have hinc : (l.2.mActive && l.2.mPhase) = true := hL_match.mpr ⟨by omega, hprev⟩
          simp only [hinc, ite_true, and_true]
          apply (hMatchAt (by omega)).mpr
          constructor
          · by_cases hAB : s % 2 = 0 ∧ s ≤ 2 * L - 2
            · rw [dite_eq_left hAB]
              have h1 := hm.1 ⟨s / 2, by omega⟩ (by dsimp; omega)
              simpa using h1
            · rw [dite_eq_right hAB]; trivial
          · by_cases hC' : s % 2 = 0 ∧ 2 * L - 2 ≤ s ∧ s ≤ 4 * L - 4
            · rw [dite_eq_left hC']
              have h2 := hm.2 ⟨(s - (2 * L - 2)) / 2, by omega⟩ (by dsimp; omega)
              simpa using h2
            · rw [dite_eq_right hC']; trivial
      · have hdisj : (c.2.mActive && !c.2.mPhase) = true → (l.2.mActive && l.2.mPhase) = false := by
          intro h1
          rcases hhold.mp h1 with ⟨e', s', hs', hjeq', ht_eq', _⟩
          obtain ⟨rfl, rfl⟩ := huniq e' s' hs' hjeq'
          cases hinc : (l.2.mActive && l.2.mPhase)
          · rfl
          · have := (hL_match.mp hinc).1; omega
        constructor
        · intro h
          cases hinc : (l.2.mActive && l.2.mPhase)
          · simp only [hinc, Bool.false_eq_true, ite_false] at h
            cases hh : (c.2.mActive && !c.2.mPhase)
            · simp [hh] at h
            · rcases hhold.mp hh with ⟨e', s', hs', hjeq', ht_eq', hm⟩
              exact ⟨e', s', hs', hjeq', by omega, hm⟩
          · simp [hinc] at h
        · rintro ⟨e', s', hs', hjeq', ht_eq', hm⟩
          have hh : (c.2.mActive && !c.2.mPhase) = true := hhold.mpr ⟨e', s', hs', hjeq', by omega, hm⟩
          simp [hdisj hh, hh]
  · have hpad : (mkProg T j).role = .pad := (mkProg_role_pad_iff hL T j).mpr hEntry
    rw [hpad]
    constructor
    · simp only [Bool.false_eq_true, false_and, false_iff, not_exists]
      rintro e s ⟨hs, hjeq, _, _⟩
      have ⟨h1, h2, _, _⟩ := entry_decomp hL e hs
      exact hEntry ⟨by omega, by omega⟩
    · simp only [Bool.false_eq_true, and_self, false_iff, not_exists]
      rintro e s ⟨hs, hjeq, _, _⟩
      have ⟨h1, h2, _, _⟩ := entry_decomp hL e hs
      exact hEntry ⟨by omega, by omega⟩

/-- Characterization of `.emitHead` role in `mkEntryFields`. -/
theorem mkEntryFields_emitHead_iff {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (e : Fin (numEntries L)) (s : ℕ) :
    (mkEntryFields hL T e s).1 = .emitHead ↔ s = 4 * L - 2 := by
  constructor
  · intro h
    unfold mkEntryFields at h
    split_ifs at h with c1 c2 c3 c4 c5 c6
    exact c5
  · rintro rfl
    unfold mkEntryFields
    have hn1 : ¬(4 * L - 2 = 0) := by omega
    have hn2 : ¬((4 * L - 2) % 2 = 0 ∧ 4 * L - 2 < 2 * L - 2) := by omega
    have hn3 : ¬(4 * L - 2 = 2 * L - 2) := by omega
    have hn4 : ¬((4 * L - 2) % 2 = 0 ∧ 2 * L ≤ 4 * L - 2 ∧ 4 * L - 2 < 4 * L - 2) := by omega
    rw [ite_eq_right hn1, dite_eq_right hn2, ite_eq_right hn3, dite_eq_right hn4, ite_eq_left rfl]

/-- Characterization of output emission cells (`emitHead` or `emitOut` with `valBit = true`)
in `mkEntryFields`. -/
theorem mkEntryFields_emit_valBit_iff {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (e : Fin (numEntries L)) (s : ℕ) :
    (((mkEntryFields hL T e s).1 = .emitHead ∨ (mkEntryFields hL T e s).1 = .emitOut) ∧
      (mkEntryFields hL T e s).2.2.2.2 = true) ↔
    ∃ r : Fin L, s = 4 * L - 2 + 2 * r.1 ∧ T (idxToTriple e) r = true := by
  constructor
  · rintro ⟨hrole, hval⟩
    unfold mkEntryFields at hrole hval
    split_ifs at hrole hval with c1 c2 c3 c4 c5 c6
    · exact ⟨⟨0, by omega⟩, by dsimp; omega, by simpa using hval⟩
    · exact ⟨⟨(s - (4 * L - 2)) / 2, by omega⟩, by dsimp; omega, by simpa using hval⟩
  · rintro ⟨r, rfl, hTout⟩
    unfold mkEntryFields
    have hn1 : ¬(4 * L - 2 + 2 * r.1 = 0) := by omega
    have hn2 : ¬((4 * L - 2 + 2 * r.1) % 2 = 0 ∧ 4 * L - 2 + 2 * r.1 < 2 * L - 2) := by omega
    have hn3 : ¬(4 * L - 2 + 2 * r.1 = 2 * L - 2) := by omega
    have hn4 : ¬((4 * L - 2 + 2 * r.1) % 2 = 0 ∧ 2 * L ≤ 4 * L - 2 + 2 * r.1 ∧
        4 * L - 2 + 2 * r.1 < 4 * L - 2) := by omega
    by_cases hr0 : r.1 = 0
    · have hc5 : 4 * L - 2 + 2 * r.1 = 4 * L - 2 := by omega
      rw [ite_eq_right hn1, dite_eq_right hn2, ite_eq_right hn3, dite_eq_right hn4, ite_eq_left hc5]
      refine ⟨Or.inl rfl, ?_⟩
      have hr_eq : (⟨0, by omega⟩ : Fin L) = r := Fin.ext hr0.symm
      dsimp only; rwa [hr_eq]
    · have hn5 : ¬(4 * L - 2 + 2 * r.1 = 4 * L - 2) := by omega
      have hc6 : (4 * L - 2 + 2 * r.1) % 2 = 0 ∧ 4 * L ≤ 4 * L - 2 + 2 * r.1 ∧
          4 * L - 2 + 2 * r.1 < 6 * L - 2 := by have := r.2; omega
      rw [ite_eq_right hn1, dite_eq_right hn2, ite_eq_right hn3, dite_eq_right hn4,
        ite_eq_right hn5, dite_eq_left hc6]
      refine ⟨Or.inr rfl, ?_⟩
      have hr_eq : (⟨(4 * L - 2 + 2 * r.1 - (4 * L - 2)) / 2, by omega⟩ : Fin L) = r :=
        Fin.ext (by dsimp; omega)
      dsimp only; rwa [hr_eq]

/-- Step lemma for the `outHead` track. -/
theorem step_outHead {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) {l c r : UnivState} {k : ℤ} {j t : ℕ}
    (hC : CellInv T ξ c k j t)
    (hL_inv : CellInv T ξ l (if j = 0 then k - 1 else k) (if j = 0 then colonySize L - 1 else j - 1) t) :
    (UnivTr (l, c, r)).2.outHead = true ↔
      2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) ≤ j ∧
      ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2 := by
  have hBaseC : c.1.isBase = decide (j = 0) := by rw [hC.prog, mkProg_isBase]
  dsimp only [UnivTr]; rw [hBaseC]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [decide_true, ite_true, Bool.false_eq_true, false_iff]; omega
  · simp only [hj0, decide_false, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    rw [hL_inv.outHead]; simp only [hj0, ↓reduceIte]
    have hemit : (c.1.role = .emitHead ∧ (l.2.mActive = true ∧ l.2.mPhase = true)) ↔
        (j = 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) ∧
          ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2) := by
      rw [hC.prog, hL_inv.mReady]; simp only [hj0, ite_false]
      constructor
      · rintro ⟨hrole, e, s, hs, hjeq, ht_eq, hm⟩
        have h1' : j = 2 * L + e.1 * entryWidth L + (s + 1) := by omega
        have hlt' : s + 1 < entryWidth L := by
          by_contra hge
          have hmod0 : (j - 2 * L) % entryWidth L = 0 := by
            have : j - 2 * L = (e.1 + 1) * entryWidth L := by rw [Nat.add_mul, one_mul]; omega
            rw [this, Nat.mul_mod_left]
          unfold mkProg at hrole; simp only [hL, dite_true] at hrole
          split_ifs at hrole with hEntry
          unfold mkEntryFields at hrole; simp [hmod0] at hrole
        rw [h1', mkProg_at_entry hL T e hlt'] at hrole
        dsimp only at hrole
        have hs1 : s + 1 = 4 * L - 2 := (mkEntryFields_emitHead_iff hL T e (s + 1)).mp hrole
        have heq_e : e = tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1)) :=
          (entryMatchUpTo_full hL e _ _ _ (by omega)).mp hm
        subst heq_e
        exact ⟨by omega, by omega⟩
      · rintro ⟨rfl, ht_eq⟩
        set eStar := tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))
        have hs_lt : 4 * L - 2 < entryWidth L := by unfold entryWidth; omega
        have hrole : (mkProg T (2 * L + eStar.1 * entryWidth L + (4 * L - 2))).role = .emitHead := by
          rw [mkProg_at_entry hL T eStar hs_lt]
          exact (mkEntryFields_emitHead_iff hL T eStar (4 * L - 2)).mpr rfl
        refine ⟨hrole, eStar, 4 * L - 3, by unfold entryWidth; omega, by omega, by omega, ?_⟩
        exact (entryMatchUpTo_full hL eStar _ _ _ (by omega)).mpr rfl
    rw [hemit]
    constructor
    · rintro (⟨hjeq, ht_eq⟩ | ⟨hjle, ht_eq⟩) <;> exact ⟨by omega, by omega⟩
    · rintro ⟨hjle, ht_eq⟩
      by_cases hjeq : j = 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2)
      · exact Or.inl ⟨hjeq, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩

/-- Step lemma for the `streamOut` track. -/
theorem step_streamOut {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) {l c r : UnivState} {k : ℤ} {j t : ℕ}
    (hC : CellInv T ξ c k j t)
    (hL_inv : CellInv T ξ l (if j = 0 then k - 1 else k) (if j = 0 then colonySize L - 1 else j - 1) t) :
    (UnivTr (l, c, r)).2.streamOut = true ↔
      ∃ r : Fin L,
        2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) + 2 * r.1 ≤ j ∧
        ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2 + 2 * r.1 ∧
        T (ξ (k - 1), ξ k, ξ (k + 1)) r = true := by
  have hBaseC : c.1.isBase = decide (j = 0) := by rw [hC.prog, mkProg_isBase]
  dsimp only [UnivTr]; rw [hBaseC]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [decide_true, ite_true, Bool.false_eq_true, false_iff, not_exists]
    intro r; omega
  · simp only [hj0, decide_false, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    rw [hL_inv.streamOut]; simp only [hj0, ↓reduceIte]
    have hemit : (((c.1.role = .emitHead ∨ c.1.role = .emitOut) ∧
        (l.2.mActive = true ∧ l.2.mPhase = true)) ∧ c.1.valBit = true) ↔
        ∃ r : Fin L,
          j = 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) + 2 * r.1 ∧
          ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2 + 2 * r.1 ∧
          T (ξ (k - 1), ξ k, ξ (k + 1)) r = true := by
      rw [hC.prog, hL_inv.mReady]; simp only [hj0, ite_false]
      constructor
      · rintro ⟨⟨hrole, e, s, hs, hjeq, ht_eq, hm⟩, hval⟩
        have h1' : j = 2 * L + e.1 * entryWidth L + (s + 1) := by omega
        have hlt' : s + 1 < entryWidth L := by
          by_contra hge
          have hmod0 : (j - 2 * L) % entryWidth L = 0 := by
            have : j - 2 * L = (e.1 + 1) * entryWidth L := by rw [Nat.add_mul, one_mul]; omega
            rw [this, Nat.mul_mod_left]
          unfold mkProg at hrole; simp only [hL, dite_true] at hrole
          split_ifs at hrole with hEntry
          · unfold mkEntryFields at hrole; simp [hmod0] at hrole
          · simp at hrole
        rw [h1', mkProg_at_entry hL T e hlt'] at hrole hval
        dsimp only at hrole hval
        rcases (mkEntryFields_emit_valBit_iff hL T e (s + 1)).mp ⟨hrole, hval⟩ with ⟨r, hs1, hTout⟩
        have heq_e : e = tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1)) :=
          (entryMatchUpTo_full hL e _ _ _ (by omega)).mp hm
        subst heq_e; rw [idxToTriple_tripleToIdx] at hTout
        exact ⟨r, by omega, by omega, hTout⟩
      · rintro ⟨r, rfl, ht_eq, hTout⟩
        set eStar := tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))
        have hs_lt : 4 * L - 2 + 2 * r.1 < entryWidth L := by unfold entryWidth; have := r.2; omega
        have hjeq_assoc : 2 * L + eStar.1 * entryWidth L + (4 * L - 2) + 2 * r.1 =
            2 * L + eStar.1 * entryWidth L + (4 * L - 2 + 2 * r.1) := by omega
        have hm_full : entryMatchUpTo eStar (ξ (k - 1)) (ξ k) (ξ (k + 1)) (4 * L - 3 + 2 * r.1) :=
          (entryMatchUpTo_full hL eStar _ _ _ (by omega)).mpr rfl
        have hinc : ∃ (e : Fin (numEntries L)) (s : ℕ), s < entryWidth L ∧
            2 * L + eStar.1 * entryWidth L + (4 * L - 2) + 2 * r.1 - 1 = 2 * L + e.1 * entryWidth L + s ∧
            (t : ℤ) = 2 * (colonySize L : ℤ) + (2 * L + e.1 * entryWidth L : ℕ) -
              2 * ((L - 1 : ℕ) : ℤ) + 2 * s + 3 ∧
            entryMatchUpTo e (ξ (k - 1)) (ξ k) (ξ (k + 1)) s :=
          ⟨eStar, 4 * L - 3 + 2 * r.1, by omega, by omega, by omega, hm_full⟩
        have hprog : ((mkProg T (2 * L + eStar.1 * entryWidth L + (4 * L - 2) + 2 * r.1)).role = .emitHead ∨
            (mkProg T (2 * L + eStar.1 * entryWidth L + (4 * L - 2) + 2 * r.1)).role = .emitOut) ∧
            (mkProg T (2 * L + eStar.1 * entryWidth L + (4 * L - 2) + 2 * r.1)).valBit = true := by
          rw [hjeq_assoc, mkProg_at_entry hL T eStar hs_lt]
          exact (mkEntryFields_emit_valBit_iff hL T eStar (4 * L - 2 + 2 * r.1)).mpr
            ⟨r, rfl, by rwa [idxToTriple_tripleToIdx]⟩
        exact ⟨⟨hprog.1, hinc⟩, hprog.2⟩
    rw [hemit]
    constructor
    · rintro (⟨r, hjeq, ht_eq, hout⟩ | ⟨r, hjle, ht_eq, hout⟩)
      · exact ⟨r, by omega, by omega, hout⟩
      · exact ⟨r, by omega, by omega, hout⟩
    · rintro ⟨r, hjle, ht_eq, hout⟩
      by_cases hjeq : j = 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L + (4 * L - 2) + 2 * r.1
      · exact Or.inl ⟨r, hjeq, by omega, hout⟩
      · exact Or.inr ⟨r, by omega, by omega, hout⟩

/-- Step lemma for the output emission tracks (`outHead` and `streamOut`). -/
theorem step_output {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) {l c r : UnivState} {k : ℤ} {j t : ℕ}
    (hC : CellInv T ξ c k j t)
    (hL_inv : CellInv T ξ l (if j = 0 then k - 1 else k) (if j = 0 then colonySize L - 1 else j - 1) t) :
    let st' := UnivTr (l, c, r)
    let jStar := 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L
    (st'.2.outHead = true ↔
      jStar + (4 * L - 2) ≤ j ∧ ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2) ∧
    (st'.2.streamOut = true ↔
      ∃ r : Fin L, jStar + (4 * L - 2) + 2 * r.1 ≤ j ∧
        ((t + 1 : ℕ) : ℤ) = 2 * (colonySize L : ℤ) + j + 2 * L + 2 + 2 * r.1 ∧
        T (ξ (k - 1), ξ k, ξ (k + 1)) r = true) :=
  ⟨step_outHead hL T ξ hC hL_inv, step_streamOut hL T ξ hC hL_inv⟩

/-- **Inductive step of `SpaceTimeInv`:** for every `t < workPeriod L`, one synchronous step of
`UnivTr` advances `SpaceTimeInv T ξ ζ t` to `SpaceTimeInv T ξ (UnivTr.stepConfig ζ) (t + 1)`. -/
theorem spaceTimeInv_step {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) {ζ : Config 0 UnivState} {t : ℕ}
    (ht : t < workPeriod L) (hinv : SpaceTimeInv T ξ ζ t) :
    SpaceTimeInv T ξ (UnivTr.stepConfig ζ) (t + 1) := by
  have hQpos : 0 < colonySize L := colonySize_pos hL
  have ⟨hQeq, hQbig⟩ := colonySize_bounds hL
  have hU_eq : workPeriod L = 5 * colonySize L + 2 * L + 1 := rfl
  have hU₀_eq : latchTime L = 4 * colonySize L + 2 * L + 1 := rfl
  intro k j hj
  set x : ℤ := k * (colonySize L : ℤ) + (j : ℤ)
  have hC : CellInv T ξ (ζ x) k j t := hinv k j hj
  -- Left neighbor.
  set kL : ℤ := if j = 0 then k - 1 else k
  set jL : ℕ := if j = 0 then colonySize L - 1 else j - 1
  have hjL_lt : jL < colonySize L := by dsimp [jL]; split_ifs <;> omega
  have hxL : x - 1 = kL * (colonySize L : ℤ) + (jL : ℤ) := by
    dsimp [x, kL, jL]; split_ifs with h0
    · subst h0; zify [show 1 ≤ colonySize L by omega]; ring
    · zify [show 1 ≤ j by omega]; ring
  have hL_inv : CellInv T ξ (ζ (x - 1 : ℤ)) kL jL t := by
    rw [hxL]; exact hinv kL jL hjL_lt
  -- Right neighbor.
  set kR : ℤ := if j + 1 = colonySize L then k + 1 else k
  set jR : ℕ := if j + 1 = colonySize L then 0 else j + 1
  have hjR_lt : jR < colonySize L := by dsimp [jR]; split_ifs <;> omega
  have hxR : x + 1 = kR * (colonySize L : ℤ) + (jR : ℤ) := by
    dsimp [x, kR, jR]; split_ifs with hlast
    · have hjQ : (j : ℤ) + 1 = (colonySize L : ℤ) := by exact_mod_cast hlast
      calc k * (colonySize L : ℤ) + (j : ℤ) + 1 = k * (colonySize L : ℤ) + ((j : ℤ) + 1) := by ring
        _ = k * (colonySize L : ℤ) + (colonySize L : ℤ) := by rw [hjQ]
        _ = (k + 1) * (colonySize L : ℤ) + (0 : ℕ) := by push_cast; ring
    · push_cast; ring
  have hR_inv : CellInv T ξ (ζ (x + 1 : ℤ)) kR jR t := by
    rw [hxR]; exact hinv kR jR hjR_lt
  -- Static flags & `latchNow`.
  have hBaseC : (ζ x).1.isBase = decide (j = 0) := by rw [hC.prog, mkProg_isBase]
  have hStateC : (ζ x).1.isStateCell = decide (j < L) := by rw [hC.prog, mkProg_isStateCell]
  have hEndC : (ζ x).1.isStateEnd = decide (j = L - 1) := by rw [hC.prog, mkProg_isStateEnd]
  have hBaseL : (ζ (x - 1 : ℤ)).1.isBase = decide (jL = 0) := by rw [hL_inv.prog, mkProg_isBase]
  have hBaseR : (ζ (x + 1 : ℤ)).1.isBase = decide (jR = 0) := by rw [hR_inv.prog, mkProg_isBase]
  have hLatchNowC : latchNow (ζ x) = true ↔ t = latchTime L + j := by
    unfold latchNow
    simp only [Bool.or_eq_true, Bool.and_eq_true, hBaseC, decide_eq_true_eq, hC.retHead, hC.latch]
    omega
  have hLatchNowL : latchNow (ζ (x - 1 : ℤ)) = true ↔ t = latchTime L + jL := by
    unfold latchNow
    simp only [Bool.or_eq_true, Bool.and_eq_true, hBaseL, decide_eq_true_eq, hL_inv.retHead,
      hL_inv.latch]
    omega
  have hM := step_matcher hL T ξ (r := ζ (x + 1 : ℤ)) hj hC hL_inv
  have hO := step_output hL T ξ (r := ζ (x + 1 : ℤ)) hC hL_inv
  rw [stepConfig_zero_apply]
  refine
    { prog := hC.prog
      p0R := by
        dsimp only [UnivTr]; rw [hBaseC]
        by_cases hj0 : j = 0
        · simp only [hj0, decide_true, ite_true, hLatchNowL, and_true]
          have hjL_eq : jL = colonySize L - 1 := by simp [jL, hj0]
          rw [hjL_eq]; omega
        · simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hL_inv.p0R, and_false, or_false]
          have hjL_eq : jL = j - 1 := by simp [jL, hj0]
          rw [hjL_eq]; omega
      p0L := by
        dsimp only [UnivTr]; rw [hBaseR]
        by_cases hjl : j + 1 = colonySize L
        · have hjR0 : jR = 0 := by simp [jR, hjl]
          simp only [hjR0, decide_true, ite_true, hR_inv.p0R]; omega
        · have hjRne : jR ≠ 0 := by dsimp [jR]; simp [hjl]
          have hjR_eq : jR = j + 1 := by simp [jR, hjl]
          simp only [hjRne, decide_false, Bool.false_eq_true, ite_false, hR_inv.p0L]
          rw [hjR_eq]; omega
      streamA0 := by
        dsimp only [UnivTr]; rw [hStateC, hBaseC]
        by_cases htrig : j < L ∧ (ζ x).2.p0L = true
        · have hcond : (decide (j < L) && (ζ x).2.p0L) = true := by simp [htrig.1, htrig.2]
          simp only [hcond, ite_true, hC.stateBit]
          have hp0L := hC.p0L.mp htrig.2
          constructor
          · rintro ⟨hjL', hsb⟩
            have hle : t ≤ latchTime L + j := by omega
            simp only [hle, ↓reduceIte] at hsb
            exact ⟨⟨j, hjL'⟩, by dsimp; omega, le_refl _, hsb⟩
          · rintro ⟨r, hr, _, hbr⟩
            have hreq : r = ⟨j, htrig.1⟩ := Fin.ext (by dsimp; omega)
            rw [hreq] at hbr
            exact ⟨htrig.1, by simp [show t ≤ latchTime L + j by omega, hbr]⟩
        · have hcond : (decide (j < L) && (ζ x).2.p0L) = false := by
            cases hb : (ζ x).2.p0L with
            | false => simp
            | true => have hnot : ¬(j < L) := fun h => htrig ⟨h, hb⟩; simp [hnot]
          simp only [hcond, Bool.false_eq_true, ite_false]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [decide_true, ite_true, Bool.false_eq_true, false_iff, not_exists]
            rintro r ⟨hr, hr0, _⟩
            have hr0' : r.1 = 0 := by omega
            exact htrig ⟨by omega, hC.p0L.mpr (by omega)⟩
          · have hkL_eq : kL = k := by simp [kL, hj0]
            have hjL_eq : jL = j - 1 := by simp [jL, hj0]
            simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hL_inv.streamA0, hkL_eq,
              hjL_eq]
            constructor
            · rintro ⟨r, hr, hrle, hbr⟩; exact ⟨r, by omega, by omega, hbr⟩
            · rintro ⟨r, hr, hrle, hbr⟩
              have hlt : r.1 < j := by
                by_contra hge
                have hreq : r.1 = j := by omega
                have hjL' : j < L := by rw [← hreq]; exact r.2
                exact htrig ⟨hjL', hC.p0L.mpr (by omega)⟩
              exact ⟨r, by omega, by omega, hbr⟩
      streamA := by
        dsimp only [UnivTr]; rw [hBaseC]
        by_cases hj0 : j = 0
        · subst hj0
          have hkL_eq : kL = k - 1 := by simp [kL]
          have hjL_eq : jL = colonySize L - 1 := by simp [jL]
          simp only [decide_true, ite_true, hL_inv.streamA0, hkL_eq, hjL_eq]
          constructor
          · rintro ⟨r, hr, _, har⟩; exact ⟨r, by omega, har⟩
          · rintro ⟨r, hr, har⟩; have := r.2; exact ⟨r, by omega, by omega, har⟩
        · have hkL_eq : kL = k := by simp [kL, hj0]
          have hjL_eq : jL = j - 1 := by simp [jL, hj0]
          simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hL_inv.streamA, hkL_eq,
            hjL_eq]
          constructor
          · rintro ⟨r, hr, har⟩; exact ⟨r, by omega, har⟩
          · rintro ⟨r, hr, har⟩; exact ⟨r, by omega, har⟩
      p1R := by
        dsimp only [UnivTr]; rw [hBaseC]
        by_cases hj0 : j = 0
        · simp only [hj0, decide_true, ite_true, hL_inv.p0R]
          have hjL_eq : jL = colonySize L - 1 := by simp [jL, hj0]
          rw [hjL_eq]; omega
        · simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hL_inv.p1R]
          have hjL_eq : jL = j - 1 := by simp [jL, hj0]
          rw [hjL_eq]; omega
      p1L := by
        dsimp only [UnivTr]; rw [hBaseR]
        by_cases hjl : j + 1 = colonySize L
        · have hjR0 : jR = 0 := by simp [jR, hjl]
          simp only [hjR0, decide_true, ite_true, hR_inv.p1R]; omega
        · have hjRne : jR ≠ 0 := by dsimp [jR]; simp [hjl]
          have hjR_eq : jR = j + 1 := by simp [jR, hjl]
          simp only [hjRne, decide_false, Bool.false_eq_true, ite_false, hR_inv.p1L]
          rw [hjR_eq]; omega
      streamB := by
        dsimp only [UnivTr]; rw [hStateC, hBaseC]
        by_cases htrig : j < L ∧ (ζ x).2.p1L = true
        · have hcond : (decide (j < L) && (ζ x).2.p1L) = true := by simp [htrig.1, htrig.2]
          simp only [hcond, ite_true, hC.stateBit]
          have hp1L := hC.p1L.mp htrig.2
          constructor
          · rintro ⟨hjL', hsb⟩
            have hle : t ≤ latchTime L + j := by omega
            simp only [hle, ↓reduceIte] at hsb
            exact ⟨⟨j, hjL'⟩, by dsimp; omega, le_refl _, hsb⟩
          · rintro ⟨r, hr, _, hbr⟩
            have hreq : r = ⟨j, htrig.1⟩ := Fin.ext (by dsimp; omega)
            rw [hreq] at hbr
            exact ⟨htrig.1, by simp [show t ≤ latchTime L + j by omega, hbr]⟩
        · have hcond : (decide (j < L) && (ζ x).2.p1L) = false := by
            cases hb : (ζ x).2.p1L with
            | false => simp
            | true => have hnot : ¬(j < L) := fun h => htrig ⟨h, hb⟩; simp [hnot]
          simp only [hcond, Bool.false_eq_true, ite_false]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [decide_true, ite_true, Bool.false_eq_true, false_iff, not_exists]
            rintro r ⟨hr, hr0, _⟩
            have hr0' : r.1 = 0 := by omega
            exact htrig ⟨by omega, hC.p1L.mpr (by omega)⟩
          · have hkL_eq : kL = k := by simp [kL, hj0]
            have hjL_eq : jL = j - 1 := by simp [jL, hj0]
            simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hL_inv.streamB, hkL_eq,
              hjL_eq]
            constructor
            · rintro ⟨r, hr, hrle, hbr⟩; exact ⟨r, by omega, by omega, hbr⟩
            · rintro ⟨r, hr, hrle, hbr⟩
              have hlt : r.1 < j := by
                by_contra hge
                have hreq : r.1 = j := by omega
                have hjL' : j < L := by rw [← hreq]; exact r.2
                exact htrig ⟨hjL', hC.p1L.mpr (by omega)⟩
              exact ⟨r, by omega, by omega, hbr⟩
      trig := by
        dsimp only [UnivTr]; rw [hEndC, hBaseC]
        by_cases htrig : j = L - 1 ∧ (ζ x).2.p1L = true
        · have hcond : (decide (j = L - 1) && (ζ x).2.p1L) = true := by simp [htrig.1, htrig.2]
          simp only [hcond, ite_true, true_iff]
          have hp1L := hC.p1L.mp htrig.2
          omega
        · have hcond : (decide (j = L - 1) && (ζ x).2.p1L) = false := by
            cases hb : (ζ x).2.p1L with
            | false => simp
            | true => have hnot : ¬(j = L - 1) := fun h => htrig ⟨h, hb⟩; simp [hnot]
          simp only [hcond, Bool.false_eq_true, ite_false]
          by_cases hj0 : j = 0
          · subst hj0; simp only [decide_true, ite_true, Bool.false_eq_true, false_iff]; omega
          · have hjL_eq : jL = j - 1 := by simp [jL, hj0]
            simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hL_inv.trig, hjL_eq]
            constructor
            · intro h; omega
            · intro h
              have hgt : L - 1 < j := by
                by_contra hle
                have hjeq : j = L - 1 := by omega
                exact htrig ⟨hjeq, hC.p1L.mpr (by omega)⟩
              omega
      streamCL0 := by
        dsimp only [UnivTr]; rw [hStateC, hBaseR]
        by_cases htrig : j < L ∧ (ζ x).2.p1R = true
        · have hcond : (decide (j < L) && (ζ x).2.p1R) = true := by simp [htrig.1, htrig.2]
          simp only [hcond, ite_true, hC.stateBit]
          have hp1R := hC.p1R.mp htrig.2
          constructor
          · rintro ⟨hjL', hsb⟩
            have hle : t ≤ latchTime L + j := by omega
            simp only [hle, ↓reduceIte] at hsb
            exact ⟨⟨j, hjL'⟩, by dsimp; omega, le_refl _, hsb⟩
          · rintro ⟨r, hr, _, hbr⟩
            have hreq : r = ⟨j, htrig.1⟩ := Fin.ext (by dsimp; omega)
            rw [hreq] at hbr
            exact ⟨htrig.1, by simp [show t ≤ latchTime L + j by omega, hbr]⟩
        · have hcond : (decide (j < L) && (ζ x).2.p1R) = false := by
            cases hb : (ζ x).2.p1R with
            | false => simp
            | true => have hnot : ¬(j < L) := fun h => htrig ⟨h, hb⟩; simp [hnot]
          simp only [hcond, Bool.false_eq_true, ite_false]
          by_cases hjl : j + 1 = colonySize L
          · have hjR0 : jR = 0 := by simp [jR, hjl]
            simp only [hjR0, decide_true, ite_true, Bool.false_eq_true, false_iff, not_exists]
            rintro r ⟨_, hle, _⟩; have := r.2; omega
          · have hjRne : jR ≠ 0 := by dsimp [jR]; simp [hjl]
            have hkR_eq : kR = k := by simp [kR, hjl]
            have hjR_eq : jR = j + 1 := by simp [jR, hjl]
            simp only [hjRne, decide_false, Bool.false_eq_true, ite_false, hR_inv.streamCL0, hkR_eq]
            rw [hjR_eq]
            constructor
            · rintro ⟨r, hr, hrle, hbr⟩; exact ⟨r, by omega, by omega, hbr⟩
            · rintro ⟨r, hr, hrle, hbr⟩
              have hlt : j < r.1 := by
                by_contra hge
                have hreq : r.1 = j := by omega
                have hjL' : j < L := by rw [← hreq]; exact r.2
                exact htrig ⟨hjL', hC.p1R.mpr (by omega)⟩
              exact ⟨r, by omega, by omega, hbr⟩
      streamCL := by
        dsimp only [UnivTr]; rw [hBaseR]
        by_cases hjl : j + 1 = colonySize L
        · have hjR0 : jR = 0 := by simp [jR, hjl]
          have hkR_eq : kR = k + 1 := by simp [kR, hjl]
          simp only [hjR0, decide_true, ite_true, hR_inv.streamCL0, hkR_eq]
          constructor
          · rintro ⟨r, hr, _, hcr⟩; exact ⟨r, by omega, hcr⟩
          · rintro ⟨r, hr, hcr⟩; exact ⟨r, by omega, Nat.zero_le _, hcr⟩
        · have hjRne : jR ≠ 0 := by dsimp [jR]; simp [hjl]
          have hkR_eq : kR = k := by simp [kR, hjl]
          have hjR_eq : jR = j + 1 := by simp [jR, hjl]
          simp only [hjRne, decide_false, Bool.false_eq_true, ite_false, hR_inv.streamCL, hkR_eq]
          rw [hjR_eq]
          constructor
          · rintro ⟨r, hr, hcr⟩; exact ⟨r, by omega, hcr⟩
          · rintro ⟨r, hr, hcr⟩; exact ⟨r, by omega, hcr⟩
      streamC := by
        dsimp only [UnivTr]; rw [hBaseC, hBaseL]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [decide_true, ite_true, Bool.false_eq_true, false_iff, not_exists]
          rintro r ⟨_, h1, _⟩; omega
        · have hkL_eq : kL = k := by simp [kL, hj0]
          have hjL_eq : jL = j - 1 := by simp [jL, hj0]
          by_cases hj1 : j = 1
          · subst hj1
            have hjL0 : jL = 0 := by simp [hjL_eq]
            simp only [show (1 : ℕ) ≠ 0 by decide, decide_false, Bool.false_eq_true, ite_false,
              hjL0, decide_true, ite_true, hL_inv.streamCL, hkL_eq]
            constructor
            · rintro ⟨r, hr, hcr⟩; exact ⟨r, by omega, le_refl _, hcr⟩
            · rintro ⟨r, hr, _, hcr⟩; exact ⟨r, by omega, hcr⟩
          · have hjLne : jL ≠ 0 := by omega
            simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hjLne, hL_inv.streamC,
              hkL_eq]
            rw [hjL_eq]
            constructor
            · rintro ⟨r, hr, _, hcr⟩; exact ⟨r, by omega, by omega, hcr⟩
            · rintro ⟨r, hr, _, hcr⟩; exact ⟨r, by omega, by omega, hcr⟩
      mWait := hM.1
      mReady := hM.2
      outHead := hO.1
      streamOut := hO.2
      retHead := by
        dsimp only [UnivTr]; rw [hBaseR]
        by_cases hjl : j + 1 = colonySize L
        · have hjR0 : jR = 0 := by simp [jR, hjl]
          simp only [hjR0, decide_true, ite_true, hC.outHead]
          have hfit : 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L +
              (4 * L - 2) ≤ j := by
            have he := (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).2
            have h1 : ((tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 + 1) * entryWidth L ≤
                numEntries L * entryWidth L := Nat.mul_le_mul_right _ he
            rw [Nat.add_mul, one_mul] at h1
            unfold entryWidth at h1 hQeq ⊢
            omega
          omega
        · have hjRne : jR ≠ 0 := by dsimp [jR]; simp [hjl]
          have hjR_eq : jR = j + 1 := by simp [jR, hjl]
          simp only [hjRne, decide_false, Bool.false_eq_true, ite_false, hR_inv.retHead]
          rw [hjR_eq]; omega
      streamRet := by
        dsimp only [UnivTr]; rw [hBaseR]
        by_cases hjl : j + 1 = colonySize L
        · have hjR0 : jR = 0 := by simp [jR, hjl]
          simp only [hjR0, decide_true, ite_true, hC.streamOut]
          constructor
          · rintro ⟨r, _, ht_eq, hout⟩; exact ⟨r, by omega, hout⟩
          · rintro ⟨r, ht_eq, hout⟩
            have hfit : 2 * L + (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 * entryWidth L +
                (4 * L - 2) + 2 * r.1 ≤ j := by
              have he := (tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).2
              have hr := r.2
              have h1 : ((tripleToIdx (ξ (k - 1)) (ξ k) (ξ (k + 1))).1 + 1) * entryWidth L ≤
                  numEntries L * entryWidth L := Nat.mul_le_mul_right _ he
              rw [Nat.add_mul, one_mul] at h1
              unfold entryWidth at h1 hQeq ⊢
              omega
            exact ⟨r, hfit, by omega, hout⟩
        · have hjRne : jR ≠ 0 := by dsimp [jR]; simp [hjl]
          have hkR_eq : kR = k := by simp [kR, hjl]
          have hjR_eq : jR = j + 1 := by simp [jR, hjl]
          simp only [hjRne, decide_false, Bool.false_eq_true, ite_false, hR_inv.streamRet, hkR_eq]
          rw [hjR_eq]
          constructor
          · rintro ⟨r, ht_eq, hout⟩; exact ⟨r, by omega, hout⟩
          · rintro ⟨r, ht_eq, hout⟩; exact ⟨r, by omega, hout⟩
      latch := by
        dsimp only [UnivTr]; rw [hBaseC]
        by_cases hj0 : j = 0
        · simp only [hj0, decide_true, ite_true, Bool.false_eq_true, false_iff]; omega
        · simp only [hj0, decide_false, Bool.false_eq_true, ite_false, hLatchNowL]
          have hjL_eq : jL = j - 1 := by simp [jL, hj0]
          rw [hjL_eq]; omega
      stateBit := by
        dsimp only [UnivTr]; rw [hStateC]
        by_cases htrig : j < L ∧ latchNow (ζ x) = true
        · have hcond : (decide (j < L) && latchNow (ζ x)) = true := by simp [htrig.1, htrig.2]
          simp only [hcond, ite_true, hC.streamRet]
          have htU : t = latchTime L + j := hLatchNowC.mp htrig.2
          constructor
          · rintro ⟨r, ht_eq, hout⟩
            have hreq : r = ⟨j, htrig.1⟩ := Fin.ext (by dsimp; omega)
            rw [hreq] at hout
            exact ⟨htrig.1, by simp [show ¬(t + 1 ≤ latchTime L + j) by omega, hout]⟩
          · rintro ⟨hjL', hout⟩
            simp only [show ¬(t + 1 ≤ latchTime L + j) by omega, ↓reduceIte] at hout
            exact ⟨⟨j, hjL'⟩, by dsimp; omega, hout⟩
        · have hcond : (decide (j < L) && latchNow (ζ x)) = false := by
            cases hb : latchNow (ζ x) with
            | false => simp
            | true => have hnot : ¬(j < L) := fun h => htrig ⟨h, hb⟩; simp [hnot]
          simp only [hcond, Bool.false_eq_true, ite_false, hC.stateBit]
          constructor
          · rintro ⟨hjL', hsb⟩
            have hne : t ≠ latchTime L + j := fun heq => htrig ⟨hjL', hLatchNowC.mpr heq⟩
            refine ⟨hjL', ?_⟩
            by_cases hle : t ≤ latchTime L + j
            · simp only [hle, ↓reduceIte] at hsb
              simp [show t + 1 ≤ latchTime L + j by omega, hsb]
            · simp only [hle, ↓reduceIte] at hsb
              simp [show ¬(t + 1 ≤ latchTime L + j) by omega, hsb]
          · rintro ⟨hjL', hsb⟩
            have hne : t ≠ latchTime L + j := fun heq => htrig ⟨hjL', hLatchNowC.mpr heq⟩
            refine ⟨hjL', ?_⟩
            by_cases hle : t ≤ latchTime L + j
            · simp only [show t + 1 ≤ latchTime L + j by omega, ↓reduceIte] at hsb
              simp [hle, hsb]
            · simp only [show ¬(t + 1 ≤ latchTime L + j) by omega, ↓reduceIte] at hsb
              simp [hle, hsb] }

/-- By induction on `t`, `SpaceTimeInv` holds at every `t ≤ workPeriod L`. -/
theorem spaceTimeInv_iter {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) :
    ∀ t ≤ workPeriod L, SpaceTimeInv T ξ (UnivTr.stepConfig^[t] (mkTiledConfig T ξ)) t := by
  intro t
  induction t with
  | zero => intro _; simpa using spaceTimeInv_zero hL T ξ
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply']
    exact spaceTimeInv_step hL T ξ (by omega) (ih (by omega))

/-- Helper: if a cell satisfies `CellInv` at `t = workPeriod L` and has `mPhase = true → mActive = true`,
then its state equals `(mkProg T j, mkInitDyn (T (ξ(k-1), ξ k, ξ(k+1))) j)`. -/
theorem cellInv_at_workPeriod {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) {st : UnivState} {k : ℤ} {j : ℕ}
    (hj : j < colonySize L)
    (hC : CellInv T ξ st k j (workPeriod L))
    (hmp_imp : st.2.mPhase = true → st.2.mActive = true) :
    st = (mkProg T j, mkInitDyn (T (ξ (k - 1), ξ k, ξ (k + 1))) j) := by
  have hQpos : 0 < colonySize L := colonySize_pos hL
  have ⟨hQeq, hQbig⟩ := colonySize_bounds hL
  have hU_eq : workPeriod L = 5 * colonySize L + 2 * L + 1 := rfl
  have hU₀_eq : latchTime L = 4 * colonySize L + 2 * L + 1 := rfl
  have eq_false : ∀ {b : Bool}, (b = true → False) → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true => exact absurd rfl h
  refine Prod.ext hC.prog ?_
  cases hd : st.2 with
  | mk stateBit p0R p0L streamA0 streamA p1R p1L streamB trig streamCL0 streamCL streamC
       mActive mPhase outHead streamOut retHead streamRet latch =>
    have hsb := hC.stateBit; have hp0R := hC.p0R; have hp0L := hC.p0L
    have hsA0 := hC.streamA0; have hsA := hC.streamA; have hp1R := hC.p1R; have hp1L := hC.p1L
    have hsB := hC.streamB; have htr := hC.trig; have hsCL0 := hC.streamCL0
    have hsCL := hC.streamCL; have hsC := hC.streamC; have hmW := hC.mWait; have hmR := hC.mReady
    have hoH := hC.outHead; have hsO := hC.streamOut; have hrH := hC.retHead
    have hsR := hC.streamRet; have hla := hC.latch
    rw [hd] at hsb hp0R hp0L hsA0 hsA hp1R hp1L hsB htr hsCL0 hsCL hsC hmW hmR hoH hsO hrH hsR hla hmp_imp
    unfold mkInitDyn
    have h1 : stateBit = (if h : j < L then T (ξ (k - 1), ξ k, ξ (k + 1)) ⟨j, h⟩ else false) := by
      apply Bool.eq_iff_iff.mpr; rw [hsb]
      by_cases hjL : j < L
      · have hgt : ¬(workPeriod L ≤ latchTime L + j) := by omega
        constructor
        · rintro ⟨_, h⟩
          simp only [hjL, ↓reduceDIte]
          simpa [hgt] using h
        · intro h
          simp only [hjL, ↓reduceDIte] at h
          exact ⟨hjL, by simpa [hgt] using h⟩
      · simp [hjL]
    have h2 : p0R = decide (j = 0) := by
      apply Bool.eq_iff_iff.mpr; rw [hp0R]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨h1', _⟩ | ⟨_, h2'⟩)
        · omega
        · exact h2'
      · intro h0; exact Or.inr ⟨trivial, h0⟩
    have h3 : p0L = false := eq_false fun h => by have := hp0L.mp h; omega
    have h4 : streamA0 = false := eq_false fun h => by
      rcases hsA0.mp h with ⟨r, hr, _, _⟩; have := r.2; omega
    have h5 : streamA = false := eq_false fun h => by
      rcases hsA.mp h with ⟨r, hr, _⟩; have := r.2; omega
    have h6 : p1R = false := eq_false fun h => by have := hp1R.mp h; omega
    have h7 : p1L = false := eq_false fun h => by have := hp1L.mp h; omega
    have h8 : streamB = false := eq_false fun h => by
      rcases hsB.mp h with ⟨r, hr, _, _⟩; have := r.2; omega
    have h9 : trig = false := eq_false fun h => by have := htr.mp h; omega
    have h10 : streamCL0 = false := eq_false fun h => by
      rcases hsCL0.mp h with ⟨r, hr, _, _⟩; have := r.2; omega
    have h11 : streamCL = false := eq_false fun h => by
      rcases hsCL.mp h with ⟨r, hr, _⟩; have := r.2; omega
    have h12 : streamC = false := eq_false fun h => by
      rcases hsC.mp h with ⟨r, hr, _, _⟩; have := r.2; omega
    have h13 : mActive = false := eq_false fun hma => by
      cases hmp : mPhase
      · rcases hmW.mp ⟨hma, hmp⟩ with ⟨e, s, hs, hjeq, ht_eq, _⟩
        have he := e.2
        have h1' : (e.1 + 1) * entryWidth L ≤ numEntries L * entryWidth L :=
          Nat.mul_le_mul_right _ he
        rw [Nat.add_mul, one_mul] at h1'
        unfold entryWidth at hs h1' hQeq; omega
      · rcases hmR.mp ⟨hma, hmp⟩ with ⟨e, s, hs, hjeq, ht_eq, _⟩
        have he := e.2
        have h1' : (e.1 + 1) * entryWidth L ≤ numEntries L * entryWidth L :=
          Nat.mul_le_mul_right _ he
        rw [Nat.add_mul, one_mul] at h1'
        unfold entryWidth at hs h1' hQeq; omega
    have h14 : mPhase = false := eq_false fun hmp => by
      have := hmp_imp hmp; rw [h13] at this; exact Bool.false_ne_true this
    have h15 : outHead = false := eq_false fun h => by have := hoH.mp h; omega
    have h16 : streamOut = false := eq_false fun h => by
      rcases hsO.mp h with ⟨r, _, ht_eq, _⟩; have := r.2; omega
    have h17 : retHead = false := eq_false fun h => by have := hrH.mp h; omega
    have h18 : streamRet = false := eq_false fun h => by
      rcases hsR.mp h with ⟨r, ht_eq, _⟩; have := r.2; omega
    have h19 : latch = false := eq_false fun h => by have := hla.mp h; omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

/-- **Exact one-period theorem for `UnivTr`:**
After `U = workPeriod L` steps of `UnivTr`, `mkTiledConfig T ξ` transitions identically to
`mkTiledConfig T (fun k => T (ξ (k - 1), ξ k, ξ (k + 1)))`. -/
theorem univTr_one_period {L : ℕ} (hL : 2 ≤ L)
    (T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool))
    (ξ : ℤ → (Fin L → Bool)) :
    UnivTr.stepConfig^[workPeriod L] (mkTiledConfig T ξ) =
      mkTiledConfig T (fun k : ℤ => T (ξ (k - 1), ξ k, ξ (k + 1))) := by
  have hinv := spaceTimeInv_iter hL T ξ (workPeriod L) (le_refl _)
  have hQpos : 0 < colonySize L := colonySize_pos hL
  have hQ0 : (0 : ℤ) < (colonySize L : ℤ) := Nat.cast_pos.mpr hQpos
  have hUpos : 0 < workPeriod L := workPeriod_pos hL
  funext (x : ℤ)
  set Q := colonySize L
  set k : ℤ := x / (Q : ℤ)
  set j : ℕ := (x % (Q : ℤ)).toNat
  have hj : j < Q := by
    have h1 := Int.emod_nonneg x hQ0.ne'
    have h2 := Int.emod_lt_of_pos x hQ0
    omega
  have hx : x = k * (Q : ℤ) + (j : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod x (Q : ℤ)
    have h1 := Int.emod_nonneg x hQ0.ne'
    have h2 : (j : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h1
    nlinarith
  have hC : CellInv T ξ (UnivTr.stepConfig^[workPeriod L] (mkTiledConfig T ξ) x) k j (workPeriod L) := by
    rw [hx]; exact hinv k j hj
  have hmp_imp : (UnivTr.stepConfig^[workPeriod L] (mkTiledConfig T ξ) x).2.mPhase = true →
      (UnivTr.stepConfig^[workPeriod L] (mkTiledConfig T ξ) x).2.mActive = true := by
    set prev := UnivTr.stepConfig^[workPeriod L - 1] (mkTiledConfig T ξ)
    have hstep_eq : UnivTr.stepConfig^[workPeriod L] (mkTiledConfig T ξ) x =
        UnivTr.stepConfig prev x := by
      have hsucc : workPeriod L = (workPeriod L - 1) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply']
    rw [hstep_eq, stepConfig_zero_apply]
    dsimp only [UnivTr]
    cases (prev x).1.role <;> dsimp only
    · intro h; exact absurd h (by decide)
    · split_ifs <;> simp
    all_goals (split_ifs <;> simp)
  have hRHS : mkTiledConfig T (fun k : ℤ => T (ξ (k - 1), ξ k, ξ (k + 1))) x =
      (mkProg T j, mkInitDyn (T (ξ (k - 1), ξ k, ξ (k + 1))) j) := by
    unfold mkTiledConfig; rfl
  rw [hRHS]
  exact cellInv_at_workPeriod hL T ξ hj hC hmp_imp

end UnivVerification

/-! ### Theorem 4.1: `UnivTr` is Intrinsically Universal (with Overlap-Free Block Code) -/

/-- **Theorem 4.1 (Intrinsically universal cellular automata, Section 4.4, p. 35):**
The explicit finite-state radius-1 1D deterministic cellular automaton `UnivTr` over `UnivState`
is intrinsically universal: for every finite nonempty state space `S'` and every deterministic
transition function `Tr' : DetTr S'`, there exist `Q > 0`, `U > 0`, and an overlap-free block
code `ϕ : BlockCode UnivState S' Q` that is a `(Q, U)`-block simulation of `CA(Tr')` by
`CA(UnivTr)`. -/
theorem theorem_4_1_overlapFree :
    ∀ (S' : Type) [Fintype S'] [Nonempty S'] (Tr' : DetTr S'),
      ∃ (Q U : ℕ) (hQ : 0 < Q) (ϕ : BlockCode UnivState S' Q),
        ϕ.OverlapFree ∧ IsBlockSimulation hQ U UnivTr Tr' ϕ := by
  intro S' _ _ Tr'
  classical
  set N := Fintype.card S'
  have hNpos : 0 < N := Fintype.card_pos
  let eqv : S' ≃ Fin N := Fintype.equivFin S'
  let vac : S' := Classical.arbitrary S'
  set L := max 2 (Nat.clog 2 N)
  have hL : 2 ≤ L := le_max_left _ _
  have hN_le : N ≤ 2 ^ L :=
    (Nat.le_pow_clog (by norm_num) N).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  let encS : S' → (Fin L → Bool) := fun s => natToBits L (eqv s).1
  let decS : (Fin L → Bool) → S' := fun b =>
    if h : bitsToNat b < N then eqv.symm ⟨bitsToNat b, h⟩ else vac
  have hdec_enc : ∀ s : S', decS (encS s) = s := by
    intro s
    dsimp [decS, encS]
    have hlt : (eqv s).1 < 2 ^ L := lt_of_lt_of_le (eqv s).2 hN_le
    rw [bitsToNat_natToBits L (eqv s).1 hlt]
    simp [(eqv s).2]
  let T : (Fin L → Bool) × (Fin L → Bool) × (Fin L → Bool) → (Fin L → Bool) :=
    fun ⟨a, b, c⟩ => encS (Tr' (decS a, decS b, decS c))
  have hT_compat : ∀ s₁ s₂ s₃ : S', T (encS s₁, encS s₂, encS s₃) = encS (Tr' (s₁, s₂, s₃)) := by
    intro s₁ s₂ s₃; dsimp [T]; rw [hdec_enc, hdec_enc, hdec_enc]
  set Q := colonySize L
  set U := workPeriod L
  have hQ : 0 < Q := colonySize_pos hL
  have hU : 0 < U := workPeriod_pos hL
  have hLQ : L < Q := by have ⟨_, hbig⟩ := colonySize_bounds hL; omega
  let ϕ : BlockCode UnivState S' Q :=
    { enc := fun s => mkCodeword T (encS s)
      dec := fun w =>
        if (w ⟨0, hQ⟩).1.isBase = true ∧ (∀ j : Fin Q, 0 < j.1 → (w j).1.isBase = false)
        then decS (fun i : Fin L => (w ⟨i.1, lt_trans i.2 hLQ⟩).2.stateBit)
        else vac
      vacant := {vac}
      vac := vac
      vac_mem := Set.mem_singleton vac
      dec_enc := fun s => by
        have hbase0 : (mkCodeword T (encS s) ⟨0, hQ⟩).1.isBase = true := by
          unfold mkCodeword; rw [mkProg_isBase]; rfl
        have hbase_pos : ∀ j : Fin Q, 0 < j.1 → (mkCodeword T (encS s) j).1.isBase = false := by
          intro j hj
          have hne : j.1 ≠ 0 := by omega
          unfold mkCodeword; rw [mkProg_isBase]; simp [hne]
        have hbits : (fun i : Fin L =>
            (mkCodeword T (encS s) ⟨i.1, lt_trans i.2 hLQ⟩).2.stateBit) = encS s := by
          funext i; unfold mkCodeword mkInitDyn; simp [i.2]
        have hcond : (mkCodeword T (encS s) ⟨0, hQ⟩).1.isBase = true ∧
            (∀ j : Fin Q, 0 < j.1 → (mkCodeword T (encS s) j).1.isBase = false) :=
          ⟨hbase0, hbase_pos⟩
        rw [ite_eq_left hcond, hbits, hdec_enc] }
  refine ⟨Q, U, hQ, ϕ, ?_, ?_⟩
  · -- Overlap-freeness via `isBase` demarcation (`Addr = 0`).
    intro w x y hx hy hxy
    have hacc : ∀ z : ℤ, ϕ.accepted (fun i : Fin Q => w (z + i.1)) →
        (w z).1.isBase = true ∧ ∀ j : Fin Q, 0 < j.1 → (w (z + j.1)).1.isBase = false := by
      intro z hz
      unfold Code.accepted at hz
      dsimp [ϕ] at hz
      simp only [add_zero] at hz
      by_contra hnot
      simp only [hnot, ↓reduceIte, not_true_eq_false] at hz
    have ⟨hx0, hxpos⟩ := hacc x hx
    have ⟨hy0, hypos⟩ := hacc y hy
    by_contra hlt
    push Not at hlt
    rcases lt_or_gt_of_ne hxy with hlt_xy | hgt_xy
    · have hd : 0 < (y - x).toNat ∧ (y - x).toNat < Q := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_xy)] at hlt; omega
      have hbad := hxpos ⟨(y - x).toNat, hd.2⟩ hd.1
      have hpt : x + ((y - x).toNat : ℤ) = y := by omega
      rw [hpt, hy0] at hbad
      exact Bool.noConfusion hbad
    · have hd : 0 < (x - y).toNat ∧ (x - y).toNat < Q := by
        rw [abs_of_pos (sub_pos.mpr hgt_xy)] at hlt; omega
      have hbad := hypos ⟨(x - y).toNat, hd.2⟩ hd.1
      have hpt : y + ((x - y).toNat : ℤ) = x := by omega
      rw [hpt, hx0] at hbad
      exact Bool.noConfusion hbad
  · -- Block simulation via `univTr_one_period`.
    refine isBlockSimulation_of_step hQ hU UnivTr Tr' ϕ ?_
    intro ξ
    have htile_eq : ∀ (ξ' : Config 0 S'),
        tileConfig hQ ϕ ξ' = mkTiledConfig T (fun k : ℤ => encS (ξ' k)) := by
      intro ξ'
      funext (x : ℤ)
      unfold tileConfig mkTiledConfig ϕ mkCodeword
      rfl
    rw [htile_eq ξ, univTr_one_period hL T (fun k : ℤ => encS (ξ k)), htile_eq (Tr'.stepConfig ξ)]
    congr 1
    funext (k : ℤ)
    exact hT_compat (ξ (k - 1 : ℤ)) (ξ k) (ξ (k + 1 : ℤ))

/-- **Theorem 4.1 (Intrinsically universal cellular automata):**
There exists a finite-state 1D deterministic cellular automaton `UnivTr` that is intrinsically
universal in the sense of Definition 4.22. -/
theorem theorem_4_1 : IsIntrinsicallyUniversal UnivTr := by
  intro S' _ _ Tr'
  rcases theorem_4_1_overlapFree S' Tr' with ⟨Q, U, hQ, ϕ, _, hsim⟩
  exact ⟨Q, U, hQ, ϕ, hsim⟩

end Gacs.Sec04
