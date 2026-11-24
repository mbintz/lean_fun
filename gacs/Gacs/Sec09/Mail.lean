import Gacs.Sec09.ComputingMedium
import Gacs.Sec05_Hierarchy
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters

/-!
# Section 9.3: Mail tracks and the `Copy` rule

Gács, §9.3, pp. 91–94.

Mail track indices `MailIdx` (eq. (9.3)), the colony-edge predicate `Edge_j` (`EdgeKind`,
`edgeKindOf`), the literal neighbor/peer formula of eq. (9.4) (`peerPaper`) with the
machine-verified erratum `erratum_9_4_mail_trapped`, the repaired `peerRepaired`
(eqs. (9.4)–(9.5)), `Move-mail` (Algorithm 9.5, `moveMailStep`), and exact delivery for `Copy`
(Algorithm 9.6, `copy_neighbors_correct`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.

The imports of `Sec05_Hierarchy`, `Sec10_RobustMedia` and `Sec11_Parameters` are carried
over unchanged from the original file and are probably unnecessary.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ## Section 9.3: Basic Block Simulation (Algorithms 9.3–9.7, Condition 9.20, Theorem 9.3) -/

/-! ### Mail Tracks, Colony Edges, Erratum (9.4), and Exact Mail Delivery (`Copy`) -/

/-- Mail track family index `k ∈ {-1, 0, 1}` (eq. (9.3)). -/
inductive MailDir : Type
  | neg  : MailDir   -- -1 (mail flowing left)
  | zero : MailDir   --  0 (intra-colony mail)
  | pos  : MailDir   -- +1 (mail flowing right)
  deriving DecidableEq, Repr

/-- Mail track sense `d ∈ {-1, 1}` (eq. (9.3)): for `k ≠ 0`, `send (+1)` sends toward the
destination colony and `recv (-1)` receives from the source colony; for `k = 0`, `±1`
indicates left/right direction within the colony. -/
inductive MailSense : Type
  | recv : MailSense   -- -1
  | send : MailSense   -- +1
  deriving DecidableEq, Repr

/-- Mail track index `(k, d) ∈ Mail-ind = {-1, 0, 1} × {-1, 1}` (eq. (9.3)). -/
abbrev MailIdx : Type := MailDir × MailSense

instance : Fintype MailDir where
  elems := {.neg, .zero, .pos}
  complete := fun k => by cases k <;> simp

instance : Fintype MailSense where
  elems := {.recv, .send}
  complete := fun d => by cases d <;> simp

def MailDir.sign : MailDir → ℤ
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def MailSense.sign : MailSense → ℤ
  | .recv => -1
  | .send => 1

def MailSense.flip : MailSense → MailSense
  | .recv => .send
  | .send => .recv

/-- Colony-edge predicate `Edge_j(x) ∈ {0, 1, ∞}` (p. 91). -/
inductive EdgeKind : Type
  | sameCol  : EdgeKind   -- 0: x and x + j are in the same colony
  | adjCol   : EdgeKind   -- 1: x and x + j are endcells of two adjacent colonies
  | abnormal : EdgeKind   -- ∞: inconsistent addresses
  deriving DecidableEq, Repr

/-- Compute `Edge_j(x)` from `(addr(x), addr(x + j))` for colony size `Q` and step `j ∈ {-1, 1}`
(p. 91–92). -/
def edgeKindOf (Q : ℕ) (j : ℤ) (ax ay : ℕ) : EdgeKind :=
  if j = 1 then
    if ax + 1 = ay ∧ ay < Q then .sameCol
    else if ax + 1 = Q ∧ ay = 0 then .adjCol
    else .abnormal
  else if j = -1 then
    if ay + 1 = ax ∧ ax < Q then .sameCol
    else if ax = 0 ∧ ay + 1 = Q then .adjCol
    else .abnormal
  else
    .abnormal

/-- Gács's **literal** eq. (9.4) neighbor-direction & peer-track formula (p. 92, lines 4191–4196):
returns `some (j, peer(k, d))` when defined, else `none`. -/
def peerPaper (edgeL edgeR : EdgeKind) (k : MailDir) (d : MailSense) :
    Option (ℤ × MailIdx) :=
  let edgeAt (j : ℤ) : EdgeKind := if j = -1 then edgeL else edgeR
  match k with
  | .zero =>
      let j := -d.sign
      if edgeAt j = .sameCol then some (j, (.zero, d)) else none
  | .neg | .pos =>
      let kd := k.sign * d.sign
      if edgeAt (-kd) = .sameCol then some (-kd, (k, d))
      else if edgeAt kd ≠ .sameCol then some (kd, (k, d.flip))
      else none

/-- **Machine-Verified Erratum (eq. (9.4), p. 92):**
Under Gács's literal eq. (9.4), for `Q ≥ 3`, consider two adjacent aligned colonies
`A = [0, Q)` and `B = [Q, 2Q)`. On receiving track `(k = +1, d = -1)`:
- Cell `Q` (left endcell of `B`, with `Edge_{-1}(Q) = 1`, `Edge_{+1}(Q) = 0`) reads from
  `j = -1` (cell `Q - 1` of `A`, track `(+1, +1)`) — wait: actually `Edge_{-kd} = Edge_{+1} = 0`
  holds FIRST, so cell `Q` ALREADY reads from `j = +1` (cell `Q + 1`!) instead of `Q - 1`,
  AND cell `Q + 1` ALSO reads from `j = +1` (cell `Q + 2`) instead of `Q`!
Thus incoming mail on `(+1, -1)` moves **leftward** instead of rightward and NEVER propagates
from `A` across `B`. -/
theorem erratum_9_4_mail_trapped {Q : ℕ} (hQ : 3 ≤ Q) :
    let edgeL_Q  := edgeKindOf Q (-1) 0 (Q - 1)   -- adjCol (1)
    let edgeR_Q  := edgeKindOf Q 1    0 1         -- sameCol (0)
    let edgeL_Q1 := edgeKindOf Q (-1) 1 0         -- sameCol (0)
    let edgeR_Q1 := edgeKindOf Q 1    1 2         -- sameCol (0)
    peerPaper edgeL_Q  edgeR_Q  .pos .recv = some (1, (.pos, .recv)) ∧
    peerPaper edgeL_Q1 edgeR_Q1 .pos .recv = some (1, (.pos, .recv)) := by
  have h1 : edgeKindOf Q (-1) 0 (Q - 1) = .adjCol := by unfold edgeKindOf; simp; omega
  have h2 : edgeKindOf Q 1 0 1 = .sameCol := by unfold edgeKindOf; simp; omega
  have h3 : edgeKindOf Q (-1) 1 0 = .sameCol := by unfold edgeKindOf; simp; omega
  have h4 : edgeKindOf Q 1 1 2 = .sameCol := by unfold edgeKindOf; simp; omega
  simp [peerPaper, h1, h2, h3, h4, MailDir.sign, MailSense.sign]

/-- **Repaired eq. (9.4) (`peer(k, d)`):**
For `k = 0`, mail moves in direction `d` (reading from `j = -d`) within the same colony.
For `k ∈ {-1, 1}`, mail ALWAYS flows in direction `+k` (reading from `j = -k`):
- if `Edge_{-k}(x) = 0` (same colony): stay on track `(k, d)`;
- if `Edge_{-k}(x) = 1` (colony boundary) and `d = -1` (receiving track): cross from `(k, +1)`!
- otherwise undefined (stopping mail at colony boundaries so it crosses at most once). -/
def peerRepaired (edgeL edgeR : EdgeKind) (k : MailDir) (d : MailSense) :
    Option (ℤ × MailIdx) :=
  let edgeAt (j : ℤ) : EdgeKind := if j = -1 then edgeL else edgeR
  match k with
  | .zero =>
      let j := -d.sign
      if edgeAt j = .sameCol then some (j, (.zero, d)) else none
  | .neg | .pos =>
      let j := -k.sign
      match edgeAt j, d with
      | .sameCol, d => some (j, (k, d))
      | .adjCol, .recv => some (j, (k, .send))
      | _, _ => none

/-- Mail packet `(Toaddr, Info)` on a single mail track (`none` = empty/Undef). -/
abbrev MailPacket (Info : Type*) : Type _ := Option (ℕ × Info)

/-- One synchronous step of **Algorithm 9.5 (`Move-mail`)** on an aligned `Q`-colony lattice
(`addr(x) = (x % Q).toNat`) for a single track family `k ∈ {-1, 0, 1}` using `peerRepaired`. -/
def moveMailStep {Info : Type*} (Q : ℕ) (mail : ℤ → MailIdx → MailPacket Info) :
    ℤ → MailIdx → MailPacket Info :=
  fun x ⟨k, d⟩ =>
    let ax : ℕ := (x % (Q : ℤ)).toNat
    let aL : ℕ := ((x - 1) % (Q : ℤ)).toNat
    let aR : ℕ := ((x + 1) % (Q : ℤ)).toNat
    match peerRepaired (edgeKindOf Q (-1) ax aL) (edgeKindOf Q 1 ax aR) k d with
    | some (j, idx') => mail (x + j) idx'
    | none => none

lemma aligned_addr_eq {Q : ℕ} (hQ : 0 < Q) (y : ℤ) {i : ℕ} (hi : i < Q) :
    ((y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ)).toNat = i := by
  have h1 : (y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ) = (i : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]; omega

lemma aligned_edgeL_interior {Q : ℕ} (hQ : 0 < Q) (y : ℤ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < Q) :
    edgeKindOf Q (-1) ((y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + (i : ℤ) - 1) % (Q : ℤ)).toNat) = .sameCol := by
  rw [aligned_addr_eq hQ y h2]
  have hprev : y * (Q : ℤ) + (i : ℤ) - 1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
  rw [hprev, aligned_addr_eq hQ y (by omega)]
  unfold edgeKindOf; simp; omega

lemma aligned_edgeL_zero {Q : ℕ} (hQ : 0 < Q) (y : ℤ) :
    edgeKindOf Q (-1) ((y * (Q : ℤ) + (0 : ℕ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + (0 : ℕ) - 1) % (Q : ℤ)).toNat) = .adjCol := by
  rw [aligned_addr_eq hQ y hQ]
  have hprev : y * (Q : ℤ) + ((0 : ℕ) : ℤ) - 1 = (y - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
    have : (1 : ℤ) ≤ (Q : ℤ) := by omega
    zify [show 1 ≤ Q by omega]; ring
  rw [hprev, aligned_addr_eq hQ (y - 1) (by omega)]
  unfold edgeKindOf; simp; omega

lemma aligned_edgeR_interior {Q : ℕ} (hQ : 0 < Q) (y : ℤ) {i : ℕ} (h2 : i + 1 < Q) :
    edgeKindOf Q 1 ((y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + (i : ℤ) + 1) % (Q : ℤ)).toNat) = .sameCol := by
  rw [aligned_addr_eq hQ y (by omega)]
  have hnext : y * (Q : ℤ) + (i : ℤ) + 1 = y * (Q : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
  rw [hnext, aligned_addr_eq hQ y h2]
  unfold edgeKindOf; simp; omega

lemma aligned_edgeR_last {Q : ℕ} (hQ : 0 < Q) (y : ℤ) :
    edgeKindOf Q 1 ((y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1) % (Q : ℤ)).toNat) = .adjCol := by
  rw [aligned_addr_eq hQ y (by omega)]
  have hnext : y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (y + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
    zify [show 1 ≤ Q by omega]; ring
  rw [hnext, aligned_addr_eq hQ (y + 1) hQ]
  unfold edgeKindOf; simp; omega

/-- **Rightward inter-colony mail transport (`k = pos`):**
After `t` steps of `Move-mail` on an aligned `Q`-colony lattice:
- for `i < Q` and `t ≤ i`: `(pos, send)` at `y * Q + i` holds what started at `y * Q + (i - t)` on `(pos, send)`;
- for `i < Q` and `i < t ≤ i + Q`: `(pos, recv)` at `y * Q + i` holds what started at `(y - 1) * Q + (i + Q - t)` on `(pos, send)`. -/
theorem moveMail_pos_send {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), t ≤ i → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.pos, .send) =
        init (y * (Q : ℤ) + ((i - t : ℕ) : ℤ)) (.pos, .send) := by
  intro t
  induction t with
  | zero => intro y i _ _; simp
  | succ n ih =>
    intro y i hle hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    have heL := aligned_edgeL_interior hQ y (by omega : 1 ≤ i) hi
    dsimp only [moveMailStep]
    simp only [heL, peerRepaired, MailDir.sign, ↓reduceIte]
    have hprev : y * (Q : ℤ) + (i : ℤ) + -1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
    rw [hprev, ih y (i - 1) (by omega) (by omega)]
    congr 2; omega

theorem moveMail_pos_recv {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), i < t → t ≤ i + Q → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.pos, .recv) =
        init ((y - 1) * (Q : ℤ) + ((i + Q - t : ℕ) : ℤ)) (.pos, .send) := by
  intro t
  induction t with
  | zero => intro y i hlt _ _; omega
  | succ n ih =>
    intro y i hlt hle hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    dsimp only [moveMailStep]
    by_cases hi0 : i = 0
    · subst hi0
      have heL := aligned_edgeL_zero hQ y
      simp only [heL, peerRepaired, MailDir.sign, ↓reduceIte]
      have hprev : y * (Q : ℤ) + ((0 : ℕ) : ℤ) + -1 = (y - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ Q by omega]; ring
      rw [hprev]
      dsimp only [prev]
      rw [moveMail_pos_send hQ init n (y - 1) (Q - 1) (by omega) (by omega)]
      congr 2; omega
    · have heL := aligned_edgeL_interior hQ y (by omega : 1 ≤ i) hi
      simp only [heL, peerRepaired, MailDir.sign, ↓reduceIte]
      have hprev : y * (Q : ℤ) + (i : ℤ) + -1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
      rw [hprev, ih y (i - 1) (by omega) (by omega) (by omega)]
      congr 2; omega

/-- **Leftward inter-colony mail transport (`k = neg`):**
Symmetric exact transport from colony `y + 1` into colony `y` on track `(.neg, .send → .recv)`. -/
theorem moveMail_neg_send {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), i + t < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.neg, .send) =
        init (y * (Q : ℤ) + ((i + t : ℕ) : ℤ)) (.neg, .send) := by
  intro t
  induction t with
  | zero => intro y i _; simp
  | succ n ih =>
    intro y i hlt
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    have heR := aligned_edgeR_interior hQ y (by omega : i + 1 < Q)
    dsimp only [moveMailStep]
    simp only [heR, peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
    have hnext : y * (Q : ℤ) + (i : ℤ) + 1 = y * (Q : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
    rw [hnext, ih y (i + 1) (by omega)]
    congr 2; omega

theorem moveMail_neg_recv {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), Q ≤ i + t → i + t < 2 * Q → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.neg, .recv) =
        init ((y + 1) * (Q : ℤ) + ((i + t - Q : ℕ) : ℤ)) (.neg, .send) := by
  intro t
  induction t with
  | zero => intro y i h1 _ h3; omega
  | succ n ih =>
    intro y i h1 h2 hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    dsimp only [moveMailStep]
    by_cases hiLast : i + 1 = Q
    · have hi_eq : i = Q - 1 := by omega
      subst hi_eq
      have heR := aligned_edgeR_last hQ y
      simp only [heR, peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      have hnext : y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (y + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
        zify [show 1 ≤ Q by omega]; ring
      rw [hnext]
      dsimp only [prev]
      rw [moveMail_neg_send hQ init n (y + 1) 0 (by omega)]
      congr 2; omega
    · have heR := aligned_edgeR_interior hQ y (by omega : i + 1 < Q)
      simp only [heR, peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      have hnext : y * (Q : ℤ) + (i : ℤ) + 1 = y * (Q : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
      rw [hnext, ih y (i + 1) (by omega) (by omega) (by omega)]
      congr 2; omega

/-- **Algorithm 9.6 (`Copy` delivery theorem):**
For any colony `y`, posting `F` from `[a, a + n)` onto `(.pos, .send)` delivers the exact
left-neighbor colony string `F((y - 1) * Q + a + r)` to `y * Q + (b + r)` at tick
`t = Q + b - a < 2 * Q`, and symmetrically `(.neg, .send)` delivers the exact right-neighbor
colony string `F((y + 1) * Q + a + r)` to `y * Q + (b + r)` at tick `t = Q + a - b < 2 * Q`! -/
theorem copy_neighbors_correct {Info : Type*} {Q a b n : ℕ} (hQ : 0 < Q)
    (ha : a + n ≤ Q) (hb : b + n ≤ Q) (F : ℤ → Info) :
    let init : ℤ → MailIdx → MailPacket Info := fun x idx =>
      let i := (x % (Q : ℤ)).toNat
      if a ≤ i ∧ i < a + n then
        match idx with
        | (.pos, .send) | (.neg, .send) => some (b + (i - a), F x)
        | _ => none
      else none
    (∀ (y : ℤ) (r : ℕ), r < n →
      let tL : ℕ := Q + b - a
      tL < 2 * Q ∧
      ((moveMailStep Q)^[tL] init) (y * (Q : ℤ) + ((b + r : ℕ) : ℤ)) (.pos, .recv) =
        some (b + r, F ((y - 1) * (Q : ℤ) + ((a + r : ℕ) : ℤ)))) ∧
    (∀ (y : ℤ) (r : ℕ), r < n →
      let tR : ℕ := Q + a - b
      tR < 2 * Q ∧
      ((moveMailStep Q)^[tR] init) (y * (Q : ℤ) + ((b + r : ℕ) : ℤ)) (.neg, .recv) =
        some (b + r, F ((y + 1) * (Q : ℤ) + ((a + r : ℕ) : ℤ)))) := by
  intro init
  constructor
  · intro y r hr
    refine ⟨by omega, ?_⟩
    rw [moveMail_pos_recv hQ init (Q + b - a) y (b + r) (by omega) (by omega) (by omega)]
    have hidx : b + r + Q - (Q + b - a) = a + r := by omega
    rw [hidx]
    simp only [init, aligned_addr_eq hQ (y - 1) (by omega : a + r < Q)]
    have hcond : a ≤ a + r ∧ a + r < a + n := ⟨by omega, by omega⟩
    simp [hcond]
  · intro y r hr
    refine ⟨by omega, ?_⟩
    rw [moveMail_neg_recv hQ init (Q + a - b) y (b + r) (by omega) (by omega) (by omega)]
    have hidx : b + r + (Q + a - b) - Q = a + r := by omega
    rw [hidx]
    simp only [init, aligned_addr_eq hQ (y + 1) (by omega : a + r < Q)]
    have hcond : a ≤ a + r ∧ a + r < a + n := ⟨by omega, by omega⟩
    simp [hcond]

end Gacs.Sec09
