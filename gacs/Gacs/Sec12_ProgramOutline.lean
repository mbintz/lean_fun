import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Gacs.Sec05_Hierarchy
import Gacs.Sec11_Parameters
import Mathlib.Tactic

/-!
# Section 12: Outline of the Program

Faithful Lean 4 formalization of Section 12 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024),
providing the foundation for the deterministic colony self-stabilization engine in §§13–20:

- **Section 12 / Definition 12.1:** `InfoTrack` (`Payload`, `Pl-redun`, `Util`) and the
  structured cell state (`CellState`) carrying `Kind`, `Addr`, `Age`, `Info`, `Hold`,
  `Mail`, `Work`, `Color`, `Doomed`, `Growing`, `Creating`, and `Wait`.
- **Section 12.1 / Definitions 12.2–12.4:** Directions `Dir` (`±1`), adjacency bits `AdjBits`,
  colonies, `colonyBase`, `originBase`, inner/outer addresses, space-consistency, and the exact
  8-level `LinearOrder` on `CellKind`:
  `Vac < Latent < Germ < Channel_{-1} < Channel_1 < Growth_{-1} < Growth_1 < Member` (eq. (12.1)).
- **Conditions 12.5, 12.6, 12.9:** Latent-cell creation restriction, decoding of full member
  vs. germ/outer colonies, and the dooming restriction.
- **Section 12.2 / Algorithm 12.1 / Eqs. (12.2)–(12.3) / Definitions 12.7–12.8:**
  Work-period stage boundaries (`computeStart`, `procPayloadStart`, `growStart`, `growEnd`, `U`),
  `WorkPhase` partition, retrieval/transition/expansion periods, and rule `Finish` (cuts).
- **Section 12.3 / Definition 12.10 / Eqs. (12.4)–(12.9):**
  Delay constants `p₀ < p₁ < p₂ < p₃`, step durations `τ_i = (p_i + 1) T^•`, `healSpan = 2Δ + 1`,
  and the countdown wait timer (noting the pseudocode typo on p. 119 of `0003117v2`).
-/

namespace Gacs.Sec12

/-! ### Directions and Adjacency (Definition 12.2) -/

/-- Horizontal direction `j ∈ {-1, 1}` used throughout §§12–21. -/
inductive Dir : Type
  | left  : Dir   -- -1
  | right : Dir   -- +1
  deriving DecidableEq, Repr

namespace Dir

/-- Signed integer value `j ∈ {-1, 1}`. -/
def sign : Dir → ℤ
  | .left  => -1
  | .right => 1

/-- Opposite direction `-j`. -/
def neg : Dir → Dir
  | .left  => .right
  | .right => .left

instance : Fintype Dir where
  elems := {.left, .right}
  complete := fun d => by cases d <;> simp

@[simp] theorem neg_neg (j : Dir) : j.neg.neg = j := by cases j <;> rfl
@[simp] theorem sign_neg (j : Dir) : j.neg.sign = -j.sign := by cases j <;> rfl
@[simp] theorem sign_sq (j : Dir) : j.sign * j.sign = 1 := by cases j <;> norm_num [sign]
theorem sign_ne_zero (j : Dir) : j.sign ≠ 0 := by cases j <;> norm_num [sign]

end Dir

/-- Adjacency bits `a = (a_{-1}, a_1)` (`adj-nb(j)`, Definition 12.2). -/
structure AdjBits where
  left  : Bool
  right : Bool
  deriving DecidableEq, Repr

namespace AdjBits

/-- `adj-nb(j)`: whether the neighbor in direction `j` is adjacent. -/
def get (a : AdjBits) : Dir → Bool
  | .left  => a.left
  | .right => a.right

/-- Both left and right neighbors are adjacent (`a = (1, 1)`, Definition 11.4). -/
def both : AdjBits := ⟨true, true⟩

@[simp] theorem get_both (j : Dir) : both.get j = true := by cases j <;> rfl

end AdjBits

/-! ### Cell Kinds and Strength Linear Order (Definition 12.4, Eq. (12.1)) -/

/-- The eight cell kinds ordered by strength (Definition 12.4, eq. (12.1)):
`Vac < Latent < Germ < Channel_{-1} < Channel_1 < Growth_{-1} < Growth_1 < Member`. -/
inductive CellKind : Type
  | vac      : CellKind   -- Vac (no cell)
  | latent   : CellKind   -- Latent (dead)
  | germ     : CellKind   -- Germ (top-level self-organizing cell)
  | channelL : CellKind   -- Channel_{-1}
  | channelR : CellKind   -- Channel_1
  | growthL  : CellKind   -- Growth_{-1}
  | growthR  : CellKind   -- Growth_1
  | member   : CellKind   -- Member (inner colony cell, strongest)
  deriving DecidableEq, Repr

namespace CellKind

/-- Channel kind `Channel_j` in direction `j`. -/
def channel : Dir → CellKind
  | .left  => .channelL
  | .right => .channelR

/-- Growth kind `Growth_j` in direction `j`. -/
def growth : Dir → CellKind
  | .left  => .growthL
  | .right => .growthR

/-- Strength rank in `Fin 8`, defining the total order (12.1). -/
def rank : CellKind → Fin 8
  | .vac      => 0
  | .latent   => 1
  | .germ     => 2
  | .channelL => 3
  | .channelR => 4
  | .growthL  => 5
  | .growthR  => 6
  | .member   => 7

theorem rank_injective : Function.Injective rank := by
  intro a b h; cases a <;> cases b <;> simp [rank] at h ⊢

instance : Fintype CellKind where
  elems := {.vac, .latent, .germ, .channelL, .channelR, .growthL, .growthR, .member}
  complete := fun k => by cases k <;> simp

instance : LinearOrder CellKind :=
  LinearOrder.lift' rank rank_injective

instance : BoundedOrder CellKind where
  bot := .vac
  top := .member
  bot_le k := by cases k <;> decide
  le_top k := by cases k <;> decide

/-- Exact strength ordering chain of eq. (12.1). -/
theorem strength_chain :
    CellKind.vac < CellKind.latent ∧
    CellKind.latent < CellKind.germ ∧
    CellKind.germ < CellKind.channelL ∧
    CellKind.channelL < CellKind.channelR ∧
    CellKind.channelR < CellKind.growthL ∧
    CellKind.growthL < CellKind.growthR ∧
    CellKind.growthR < CellKind.member := by
  decide

/-- A cell is *dead* iff it is vacant or latent (Definition 12.4, p. 115). -/
def isDead : CellKind → Prop
  | .vac | .latent => True
  | _ => False

/-- A cell is *live* iff it is neither vacant nor latent (Definition 12.4, p. 115). -/
def isLive (k : CellKind) : Prop := ¬ k.isDead

/-- Predicate for communication channel cells `Channel_j`. -/
def isChannel : CellKind → Prop
  | .channelL | .channelR => True
  | _ => False

/-- Predicate for colony growth cells `Growth_j`. -/
def isGrowth : CellKind → Prop
  | .growthL | .growthR => True
  | _ => False

/-- Extension (outer) cells `Ext_j = Channel_j ∪ Growth_j` (Definition 12.4). -/
def isExt (k : CellKind) : Prop := k.isChannel ∨ k.isGrowth

/-- Extension cell in a specific direction `j` (`Ext_j`). -/
def isExtDir (j : Dir) (k : CellKind) : Prop :=
  k = channel j ∨ k = growth j

/-- Non-germ live cells (`Ext_j` or `Member`), whose kind is determined by `Age` and `Addr`. -/
def isNonGermLive (k : CellKind) : Prop := k.isExt ∨ k = .member

/-- Direction of an extension cell (`none` for non-extension cells). -/
def extDir? : CellKind → Option Dir
  | .channelL | .growthL => some .left
  | .channelR | .growthR => some .right
  | _ => none

instance : DecidablePred isDead := fun k => by cases k <;> unfold isDead <;> infer_instance
instance : DecidablePred isLive := fun k => by unfold isLive; infer_instance
instance : DecidablePred isChannel := fun k => by cases k <;> unfold isChannel <;> infer_instance
instance : DecidablePred isGrowth := fun k => by cases k <;> unfold isGrowth <;> infer_instance
instance : DecidablePred isExt := fun k => by unfold isExt; infer_instance
instance (j : Dir) : DecidablePred (isExtDir j) := fun k => by unfold isExtDir; infer_instance
instance : DecidablePred isNonGermLive := fun k => by unfold isNonGermLive; infer_instance

theorem isDead_iff_le_latent (k : CellKind) : k.isDead ↔ k ≤ .latent := by
  cases k <;> decide

theorem isLive_iff_germ_le (k : CellKind) : k.isLive ↔ .germ ≤ k := by
  cases k <;> decide

theorem isExt_iff_range (k : CellKind) : k.isExt ↔ .channelL ≤ k ∧ k ≤ .growthR := by
  cases k <;> decide

theorem isNonGermLive_iff_channelL_le (k : CellKind) : k.isNonGermLive ↔ .channelL ≤ k := by
  cases k <;> decide

theorem isExt_iff_exists_dir (k : CellKind) : k.isExt ↔ ∃ j : Dir, k.isExtDir j := by
  cases k with
  | channelL => exact ⟨fun _ => ⟨.left, Or.inl rfl⟩, fun _ => Or.inl trivial⟩
  | channelR => exact ⟨fun _ => ⟨.right, Or.inl rfl⟩, fun _ => Or.inl trivial⟩
  | growthL  => exact ⟨fun _ => ⟨.left, Or.inr rfl⟩, fun _ => Or.inr trivial⟩
  | growthR  => exact ⟨fun _ => ⟨.right, Or.inr rfl⟩, fun _ => Or.inr trivial⟩
  | vac | latent | germ | member =>
    constructor
    · intro h; simp [isExt, isChannel, isGrowth] at h
    · rintro ⟨j, hj⟩; cases j <;> simp [isExtDir, channel, growth] at hj

theorem channel_lt_growth (j₁ j₂ : Dir) : channel j₁ < growth j₂ := by
  cases j₁ <;> cases j₂ <;> decide

theorem channelL_lt_channelR : channel .left < channel .right := by decide
theorem growthL_lt_growthR : growth .left < growth .right := by decide

theorem ext_lt_member {k : CellKind} (hk : k.isExt) : k < .member := by
  cases k <;> simp [isExt, isChannel, isGrowth] at hk <;> decide

theorem germ_lt_ext {k : CellKind} (hk : k.isExt) : CellKind.germ < k := by
  cases k <;> simp [isExt, isChannel, isGrowth] at hk <;> decide

theorem germ_lt_member : CellKind.germ < CellKind.member := by decide

theorem not_member_lt (k : CellKind) : ¬ CellKind.member < k := by
  cases k <;> decide

theorem isLive_of_isExt {k : CellKind} (hk : k.isExt) : k.isLive :=
  (isLive_iff_germ_le k).mpr (le_of_lt (germ_lt_ext hk))

theorem isLive_member : CellKind.member.isLive := by decide
theorem isLive_germ : CellKind.germ.isLive := by decide

end CellKind

/-! ### Info Track and Cell State (Definition 12.1, §§12.1–12.3) -/

/-- **Definition 12.1 (Info track):** `Info` consists of `Payload` (the intended computation
information), `Pl-redun` (error-check bits for `Payload`), and `Util` (other simulated-colony
information with its own error checks). -/
structure InfoTrack (PayloadVal PlRedunVal UtilVal : Type*) where
  payload : PayloadVal
  plRedun : PlRedunVal
  util    : UtilVal
  deriving DecidableEq, Repr

/-- The four delay tiers of Definition 12.10 (`p₀ < p₁ < p₂ < p₃`). -/
inductive DelayTier : Type
  | healing     : DelayTier   -- p₀: Default and healing
  | computation : DelayTier   -- p₁: Computation
  | decay       : DelayTier   -- p₂: Decay
  | growth      : DelayTier   -- p₃: Growth
  deriving DecidableEq, Repr

instance : Fintype DelayTier where
  elems := {.healing, .computation, .decay, .growth}
  complete := fun t => by cases t <;> simp

/-- Structured cell state carrying the Section 12 fields/tracks:
`Kind`, `Addr`, `Age`, `Info` (Def. 12.1), `Hold` (§12.2), `Mail` (directed communication),
`Work` (scratch/payload track), `Color` (Def. 3.5 / §12.1), `Doomed` (Cond. 12.9),
`Growing_j`, `Creating_j`, and `Wait_r` (§12.3). -/
structure CellState (PayloadVal PlRedunVal UtilVal MailVal WorkVal Color : Type*) where
  kind     : CellKind
  addr     : ℤ
  age      : ℕ
  info     : InfoTrack PayloadVal PlRedunVal UtilVal
  hold     : InfoTrack PayloadVal PlRedunVal UtilVal
  mail     : Dir → MailVal
  work     : WorkVal
  color    : Color
  doomed   : Bool
  growing  : Dir → Bool
  creating : Dir → Bool
  wait     : DelayTier → ℕ

namespace CellState

variable {P R U M W C : Type*}

/-- Killing a cell turns it `Latent` while preserving its `Color` (Def. 12.4, §13.2). -/
def kill (s : CellState P R U M W C) : CellState P R U M W C :=
  { s with kind := .latent, doomed := false, growing := fun _ => false, creating := fun _ => false }

/-- Erasing a cell turns it `Vac` (Def. 12.4, p. 115). -/
def erase (s : CellState P R U M W C) : CellState P R U M W C :=
  { s with kind := .vac, doomed := false, growing := fun _ => false, creating := fun _ => false }

/-- Birth: a latent cell turns into a `Germ` with `Addr = 0` and `Age = 0` (§12.2, p. 118). -/
def birth (s : CellState P R U M W C) : CellState P R U M W C :=
  { s with kind := .germ, addr := 0, age := 0, doomed := false }

@[simp] theorem kill_kind (s : CellState P R U M W C) : s.kill.kind = .latent := rfl
@[simp] theorem kill_color (s : CellState P R U M W C) : s.kill.color = s.color := rfl
@[simp] theorem erase_kind (s : CellState P R U M W C) : s.erase.kind = .vac := rfl
@[simp] theorem birth_kind (s : CellState P R U M W C) : s.birth.kind = .germ := rfl
@[simp] theorem birth_addr (s : CellState P R U M W C) : s.birth.addr = 0 := rfl
@[simp] theorem birth_age (s : CellState P R U M W C) : s.birth.age = 0 := rfl

end CellState

/-! ### Colonies, Addresses, and Space-Consistency (Definition 12.3) -/

/-- The colony `C(y) = { y + i * B : 0 ≤ i < Q }` with base (starting cell) `y` (Def. 12.3). -/
def colonySites (B Q : ℕ) (y : ℤ) : Set ℤ :=
  { x | ∃ i : ℕ, i < Q ∧ x = y + (i : ℤ) * (B : ℤ) }

/-- Finite set of sites in colony `C(y)`. -/
def colonyFinset (B Q : ℕ) (y : ℤ) : Finset ℤ :=
  (Finset.range Q).image fun (i : ℕ) => y + (i : ℤ) * (B : ℤ)

/-- Starting cell `z = x - (Addr(x) mod Q) * B` of the colony to which `(x, addr)` belongs
(Definition 12.3). Uses Lean's Euclidean remainder `Int.emod`, which lies in `[0, Q)`. -/
def colonyBase (B Q : ℕ) (x addr : ℤ) : ℤ :=
  x - (addr % (Q : ℤ)) * (B : ℤ)

/-- Starting cell `x - Addr(x) * B` of the *originating* colony of `(x, addr)` (Def. 12.3). -/
def originBase (B : ℕ) (x addr : ℤ) : ℤ :=
  x - addr * (B : ℤ)

/-- Inner address range `[0, Q)` (Definition 12.3). -/
def IsInnerAddr (Q : ℕ) (addr : ℤ) : Prop :=
  0 ≤ addr ∧ addr < (Q : ℤ)

/-- Outer non-germ address range `[-Q, 0) ∪ [Q, 2Q)` (Definitions 12.3–12.4). -/
def IsOuterAddr (Q : ℕ) (addr : ℤ) : Prop :=
  (-(Q : ℤ) ≤ addr ∧ addr < 0) ∨ ((Q : ℤ) ≤ addr ∧ addr < 2 * (Q : ℤ))

/-- Valid non-germ live address range `[-Q, 2Q)` (Definition 12.3). -/
def IsNonGermAddr (Q : ℕ) (addr : ℤ) : Prop :=
  -(Q : ℤ) ≤ addr ∧ addr < 2 * (Q : ℤ)

/-- Valid channel address range in direction `j`:
`[-Q + 1, 0)` for `j = left`, `[Q, 2Q - 2]` for `j = right` (Definition 12.4, p. 115). -/
def IsChannelAddr (Q : ℕ) : Dir → ℤ → Prop
  | .left,  addr => -(Q : ℤ) + 1 ≤ addr ∧ addr < 0
  | .right, addr => (Q : ℤ) ≤ addr ∧ addr ≤ 2 * (Q : ℤ) - 2

/-- Valid growth-arm address range in direction `j`:
`[-Q, 0)` for `j = left`, `[Q, 2Q)` for `j = right` (Definition 12.4, §12.2). -/
def IsGrowthAddr (Q : ℕ) : Dir → ℤ → Prop
  | .left,  addr => -(Q : ℤ) ≤ addr ∧ addr < 0
  | .right, addr => (Q : ℤ) ≤ addr ∧ addr < 2 * (Q : ℤ)

/-- Valid germ address range `[-2Q, 3Q)` (Definition 12.4, p. 115). -/
def IsGermAddr (Q : ℕ) (addr : ℤ) : Prop :=
  -2 * (Q : ℤ) ≤ addr ∧ addr < 3 * (Q : ℤ)

/-- Two cells `(x₁, a₁)` and `(x₂, a₂)` are *space-consistent* iff they originate at the
same colony (Definition 12.3). -/
def SpaceConsistent (B : ℕ) (x₁ a₁ x₂ a₂ : ℤ) : Prop :=
  originBase B x₁ a₁ = originBase B x₂ a₂

instance (Q : ℕ) : DecidablePred (IsInnerAddr Q) := fun _ => by unfold IsInnerAddr; infer_instance
instance (Q : ℕ) : DecidablePred (IsOuterAddr Q) := fun _ => by unfold IsOuterAddr; infer_instance
instance (Q : ℕ) : DecidablePred (IsNonGermAddr Q) := fun _ => by unfold IsNonGermAddr; infer_instance
instance (Q : ℕ) (j : Dir) : DecidablePred (IsChannelAddr Q j) :=
  fun _ => by cases j <;> unfold IsChannelAddr <;> infer_instance
instance (Q : ℕ) (j : Dir) : DecidablePred (IsGrowthAddr Q j) :=
  fun _ => by cases j <;> unfold IsGrowthAddr <;> infer_instance
instance (Q : ℕ) : DecidablePred (IsGermAddr Q) := fun _ => by unfold IsGermAddr; infer_instance

theorem mem_colonyFinset_iff (B Q : ℕ) (y x : ℤ) :
    x ∈ colonyFinset B Q y ↔ x ∈ colonySites B Q y := by
  simp [colonyFinset, colonySites, eq_comm]

theorem colonyFinset_card {B Q : ℕ} (hB : 0 < B) (y : ℤ) :
    (colonyFinset B Q y).card = Q := by
  unfold colonyFinset
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have hB' : (B : ℤ) ≠ 0 := by positivity
  have : ((i : ℤ) - (j : ℤ)) * (B : ℤ) = 0 := by linarith
  have : (i : ℤ) = (j : ℤ) := by
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hB'
  exact_mod_cast this

/-- Every site `x` belongs to the colony determined by `colonyBase B Q x addr`. -/
theorem mem_colony_of_colonyBase {B Q : ℕ} (hQ : 0 < Q) (x addr : ℤ) :
    x ∈ colonySites B Q (colonyBase B Q x addr) := by
  have hQpos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hnn : 0 ≤ addr % (Q : ℤ) := Int.emod_nonneg addr hQpos.ne'
  have hlt : addr % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos addr hQpos
  refine ⟨(addr % (Q : ℤ)).toNat, ?_, ?_⟩
  · omega
  · unfold colonyBase
    have htoNat : ((addr % (Q : ℤ)).toNat : ℤ) = addr % (Q : ℤ) := Int.toNat_of_nonneg hnn
    rw [htoNat]; ring

/-- Relation between `originBase` and `colonyBase` via Euclidean division `addr / Q`. -/
theorem originBase_eq_colonyBase_sub (B Q : ℕ) (x addr : ℤ) :
    originBase B x addr = colonyBase B Q x addr - (addr / (Q : ℤ)) * ((Q : ℤ) * (B : ℤ)) := by
  unfold originBase colonyBase
  have hdiv := Int.emod_add_mul_ediv addr (Q : ℤ)
  nlinarith

/-- **Definition 12.3 characterization of inner cells:** A cell's colony equals its originating
colony iff `0 ≤ addr < Q`. -/
theorem colonyBase_eq_originBase_iff {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q) (x addr : ℤ) :
    colonyBase B Q x addr = originBase B x addr ↔ IsInnerAddr Q addr := by
  unfold colonyBase originBase IsInnerAddr
  have hB' : (B : ℤ) ≠ 0 := by positivity
  have hQpos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  constructor
  · intro h
    have heq : addr % (Q : ℤ) = addr := by
      have : (addr - addr % (Q : ℤ)) * (B : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hB'
    rw [← heq]
    exact ⟨Int.emod_nonneg addr hQpos.ne', Int.emod_lt_of_pos addr hQpos⟩
  · rintro ⟨h0, hlt⟩
    rw [Int.emod_eq_of_lt h0 hlt]

/-- Left outer cells (`-Q ≤ addr < 0`) originate at the right-adjacent colony `colonyBase + Q * B`. -/
theorem originBase_left_outer {B Q : ℕ} {x addr : ℤ}
    (hlo : -(Q : ℤ) ≤ addr) (hhi : addr < 0) :
    originBase B x addr = colonyBase B Q x addr + (Q : ℤ) * (B : ℤ) := by
  have hQpos : (0 : ℤ) < (Q : ℤ) := by linarith
  have hdiv : addr / (Q : ℤ) = -1 := by
    have hmod : addr % (Q : ℤ) = addr + (Q : ℤ) := by
      calc addr % (Q : ℤ)
          = ((addr + (Q : ℤ)) + (-1) * (Q : ℤ)) % (Q : ℤ) := by congr 1; ring
        _ = (addr + (Q : ℤ)) % (Q : ℤ) := Int.add_mul_emod_self_right _ _ _
        _ = addr + (Q : ℤ) := Int.emod_eq_of_lt (by linarith) (by linarith)
    have hed := Int.emod_add_mul_ediv addr (Q : ℤ)
    nlinarith
  rw [originBase_eq_colonyBase_sub B Q x addr, hdiv]; ring

/-- Right outer cells (`Q ≤ addr < 2Q`) originate at the left-adjacent colony `colonyBase - Q * B`. -/
theorem originBase_right_outer {B Q : ℕ} {x addr : ℤ}
    (hlo : (Q : ℤ) ≤ addr) (hhi : addr < 2 * (Q : ℤ)) :
    originBase B x addr = colonyBase B Q x addr - (Q : ℤ) * (B : ℤ) := by
  have hQpos : (0 : ℤ) < (Q : ℤ) := by linarith
  have hdiv : addr / (Q : ℤ) = 1 := by
    have hmod : addr % (Q : ℤ) = addr - (Q : ℤ) := by
      calc addr % (Q : ℤ)
          = ((addr - (Q : ℤ)) + 1 * (Q : ℤ)) % (Q : ℤ) := by congr 1; ring
        _ = (addr - (Q : ℤ)) % (Q : ℤ) := Int.add_mul_emod_self_right _ _ _
        _ = addr - (Q : ℤ) := Int.emod_eq_of_lt (by linarith) (by linarith)
    have hed := Int.emod_add_mul_ediv addr (Q : ℤ)
    nlinarith
  rw [originBase_eq_colonyBase_sub B Q x addr, hdiv]; ring

/-- Two adjacent cells `x` and `x + j * B` are space-consistent iff `a₂ = a₁ + j`. -/
theorem spaceConsistent_neighbor_iff {B : ℕ} (hB : 0 < B) (x a₁ a₂ : ℤ) (j : Dir) :
    SpaceConsistent B x a₁ (x + j.sign * (B : ℤ)) a₂ ↔ a₂ = a₁ + j.sign := by
  unfold SpaceConsistent originBase
  have hB' : (B : ℤ) ≠ 0 := by positivity
  constructor
  · intro h
    have : (a₂ - (a₁ + j.sign)) * (B : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hB'
  · intro h; rw [h]; ring

/-- Non-germ addresses partition cleanly into inner and outer addresses. -/
theorem isNonGermAddr_iff_inner_or_outer (Q : ℕ) (addr : ℤ) :
    IsNonGermAddr Q addr ↔ IsInnerAddr Q addr ∨ IsOuterAddr Q addr := by
  unfold IsNonGermAddr IsInnerAddr IsOuterAddr; omega

/-- Inner and outer addresses are disjoint. -/
theorem not_inner_and_outer (Q : ℕ) (addr : ℤ) :
    ¬ (IsInnerAddr Q addr ∧ IsOuterAddr Q addr) := by
  unfold IsInnerAddr IsOuterAddr; omega

/-- Every channel address is a growth address in the same direction. -/
theorem isGrowthAddr_of_isChannelAddr {Q : ℕ} {j : Dir} {addr : ℤ}
    (h : IsChannelAddr Q j addr) : IsGrowthAddr Q j addr := by
  cases j <;> unfold IsChannelAddr at h <;> unfold IsGrowthAddr <;> omega

/-- Every growth address is a valid outer non-germ address. -/
theorem isOuterAddr_of_isGrowthAddr {Q : ℕ} {j : Dir} {addr : ℤ}
    (h : IsGrowthAddr Q j addr) : IsOuterAddr Q addr := by
  cases j <;> unfold IsGrowthAddr at h <;> unfold IsOuterAddr
  · exact Or.inl h
  · exact Or.inr h

/-- **Definition 12.4 (channel length bound, p. 115):** Neither a left nor a right channel
can cover a full colony of size `Q`: the set of valid channel addresses in direction `j`
has cardinality at most `Q - 1` (exact equality for `Q ≥ 1`). -/
theorem channel_cannot_cover_colony {Q : ℕ} (hQ : 1 ≤ Q) (j : Dir) :
    (Finset.Ico (if j = .left then -(Q : ℤ) + 1 else (Q : ℤ))
                (if j = .left then 0 else 2 * (Q : ℤ) - 1)).card = Q - 1 := by
  cases j <;> simp <;> omega

/-- Distinct colonies aligned on the `Q * B` lattice are disjoint. -/
theorem colonySites_disjoint_of_lattice_shift {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (y : ℤ) {k : ℤ} (hk : k ≠ 0) :
    Disjoint (colonySites B Q y) (colonySites B Q (y + k * ((Q : ℤ) * (B : ℤ)))) := by
  rw [Set.disjoint_left]
  rintro x ⟨i₁, hi₁, hx₁⟩ ⟨i₂, hi₂, hx₂⟩
  have hB' : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hQ' : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have h1 : ((i₁ : ℤ) - (i₂ : ℤ) - k * (Q : ℤ)) * (B : ℤ) = 0 := by linarith
  have h2 : (i₁ : ℤ) - (i₂ : ℤ) = k * (Q : ℤ) := by
    rcases mul_eq_zero.mp h1 with h0 | h0
    · linarith
    · linarith
  have hlt1 : (i₁ : ℤ) < (Q : ℤ) := by exact_mod_cast hi₁
  have hlt2 : (i₂ : ℤ) < (Q : ℤ) := by exact_mod_cast hi₂
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have : k ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ k := by omega
    nlinarith

/-! ### Work-Period Schedule, Phases, and Delays (Algorithm 12.1, Eqs. (12.2)–(12.9)) -/

/-- Level-`k` program configuration bundling the parameters of Section 12:
body size `B`, colony size `Q`, amplifier constant `R`, inverse bandwidth `P* = 1 / w*`,
retrieval-period multiplier `K`, healing/stability radius `Δ`, and dwell-period ratio
`λ ∈ [1, 2)` from Section 11 (eq. (11.2)). -/
structure ProgramConfig where
  B      : ℕ
  Q      : ℕ
  R      : ℕ
  P_star : ℕ
  K      : ℕ
  Delta  : ℕ
  lam    : ℝ
  hB     : 0 < B
  hQ     : 2 ≤ Q
  hR     : 1 ≤ R
  hP     : 1 ≤ P_star
  hK     : 1 ≤ K
  hDelta : 1 ≤ Delta
  hlam_ge : 1 ≤ lam
  hlam_lt : lam < 2

namespace ProgramConfig

/-- Bridge from Section 11 (`Sec11.Params.lambda_lt_two`): under `R ≥ 20` and
`0 < T_•^1 ≤ T^{•,1} ≤ 1.5 * T_•^1`, the dwell-period ratio `λ` satisfies `1 ≤ λ < 2`. -/
theorem sec11_lambda_bounds (p : Gacs.Sec11.Params) (hR : 20 ≤ p.R)
    {tLo₁ tHi₁ : ℝ} (htLo : 0 < tLo₁) (htLe : tLo₁ ≤ tHi₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) :
    1 ≤ p.lambda tLo₁ tHi₁ ∧ p.lambda tLo₁ tHi₁ < 2 := by
  refine ⟨?_, p.lambda_lt_two hR htLo htHi⟩
  have h1 : 1 ≤ p.T_hi tHi₁ 1 / p.T_lo tLo₁ 1 := by
    change 1 ≤ tHi₁ / tLo₁
    exact (one_le_div htLo).mpr htLe
  exact le_trans h1 (p.T_ratio_le_lambda hR htLo htHi (le_refl 1))

/-! #### Work-period stage boundaries (Eq. (12.3)) -/

/-- `compute-start = K * R * P* * Q` (eq. (12.3)). -/
def computeStart (c : ProgramConfig) : ℕ :=
  c.K * c.R * c.P_star * c.Q

/-- `proc-payload-start = compute-start + K * R * P* * Q` (eq. (12.3)). -/
def procPayloadStart (c : ProgramConfig) : ℕ :=
  c.computeStart + c.K * c.R * c.P_star * c.Q

/-- `grow-start = proc-payload-start + R * P* * Q` (eq. (12.3)). -/
def growStart (c : ProgramConfig) : ℕ :=
  c.procPayloadStart + c.R * c.P_star * c.Q

/-- Growth stage duration `⌈6 Q λ⌉` (eq. (12.3), omitting integer parts in the manuscript). -/
noncomputable def growLen (c : ProgramConfig) : ℕ :=
  Nat.ceil (6 * (c.Q : ℝ) * c.lam)

/-- `grow-end = grow-start + ⌈6 Q λ⌉` (eq. (12.3)). -/
noncomputable def growEnd (c : ProgramConfig) : ℕ :=
  c.growStart + c.growLen

/-- Total work period length `U = grow-end + 4 Q` (eq. (12.3)). -/
noncomputable def U (c : ProgramConfig) : ℕ :=
  c.growEnd + 4 * c.Q

theorem computeStart_pos (c : ProgramConfig) : 0 < c.computeStart := by
  unfold computeStart
  have := c.hK; have := c.hR; have := c.hP; have := c.hQ; positivity

theorem procPayloadStart_eq (c : ProgramConfig) :
    c.procPayloadStart = 2 * c.K * c.R * c.P_star * c.Q := by
  unfold procPayloadStart computeStart; ring

theorem growStart_eq (c : ProgramConfig) :
    c.growStart = (2 * c.K + 1) * c.R * c.P_star * c.Q := by
  unfold growStart procPayloadStart computeStart; ring

theorem growLen_bounds (c : ProgramConfig) :
    6 * c.Q ≤ c.growLen ∧ c.growLen ≤ 12 * c.Q := by
  unfold growLen
  have hQnn : (0 : ℝ) ≤ c.Q := Nat.cast_nonneg _
  constructor
  · have h1 : ((6 * c.Q : ℕ) : ℝ) ≤ 6 * (c.Q : ℝ) * c.lam := by
      push_cast; nlinarith [c.hlam_ge]
    exact_mod_cast le_trans h1 (Nat.le_ceil (6 * (c.Q : ℝ) * c.lam))
  · exact Nat.ceil_le.mpr (by push_cast; nlinarith [c.hlam_lt])

theorem growLen_pos (c : ProgramConfig) : 0 < c.growLen := by
  have := c.growLen_bounds.1; have := c.hQ; omega

/-- Strict monotonicity of all five work-period stage boundaries in eq. (12.3). -/
theorem phase_boundaries_strict_mono (c : ProgramConfig) :
    0 < c.computeStart ∧
    c.computeStart < c.procPayloadStart ∧
    c.procPayloadStart < c.growStart ∧
    c.growStart < c.growEnd ∧
    c.growEnd < c.U := by
  have hcs := c.computeStart_pos
  have hRPQ : 0 < c.R * c.P_star * c.Q := by
    have := c.hR; have := c.hP; have := c.hQ; positivity
  have hgl := c.growLen_pos
  have h4Q : 0 < 4 * c.Q := by have := c.hQ; omega
  refine ⟨hcs, ?_, ?_, ?_, ?_⟩
  · unfold procPayloadStart; unfold computeStart at hcs ⊢; omega
  · unfold growStart; omega
  · unfold growEnd; omega
  · unfold U; omega

theorem transition_len_le (c : ProgramConfig) :
    c.U - c.growStart ≤ 16 * c.Q := by
  unfold U growEnd; have := c.growLen_bounds.2; omega

/-- **Definition 12.7 remark:** When `K * R * P* > 16`, the retrieval period
`[0, computeStart)` is strictly longer than the transition period `(growStart, U]`. -/
theorem transition_lt_retrieval (c : ProgramConfig) (h : 16 < c.K * c.R * c.P_star) :
    c.U - c.growStart < c.computeStart := by
  have h1 := c.transition_len_le
  unfold computeStart
  have hQ : 0 < c.Q := by have := c.hQ; omega
  have h2 : 16 * c.Q < c.K * c.R * c.P_star * c.Q := Nat.mul_lt_mul_of_pos_right h hQ
  omega

/-! #### Work-period phases (Algorithm 12.1) -/

/-- The six sequential stages of a colony work period (Algorithm 12.1). -/
inductive WorkPhase : Type
  | retrieve    : WorkPhase   -- [0, computeStart): Extend ‖ Retrieve
  | compute     : WorkPhase   -- [computeStart, procPayloadStart): Compute
  | procPayload : WorkPhase   -- [procPayloadStart, growStart): Proc-payload
  | grow        : WorkPhase   -- [growStart, growEnd): Grow
  | shrink      : WorkPhase   -- [growEnd, U - 1): Shrink (Decay)
  | finish      : WorkPhase   -- U - 1: Finish (cut, Def. 12.8)
  deriving DecidableEq, Repr

/-- Stage of the work period corresponding to `age < c.U`. -/
noncomputable def phaseOf (c : ProgramConfig) (age : ℕ) : WorkPhase :=
  if age < c.computeStart then .retrieve
  else if age < c.procPayloadStart then .compute
  else if age < c.growStart then .procPayload
  else if age < c.growEnd then .grow
  else if age + 1 < c.U then .shrink
  else .finish

theorem phaseOf_eq_retrieve_iff (c : ProgramConfig) (age : ℕ) :
    c.phaseOf age = .retrieve ↔ age < c.computeStart := by
  unfold phaseOf; split_ifs <;> simp_all

theorem phaseOf_eq_compute_iff (c : ProgramConfig) (age : ℕ) :
    c.phaseOf age = .compute ↔ c.computeStart ≤ age ∧ age < c.procPayloadStart := by
  unfold phaseOf; split_ifs <;> simp_all

theorem phaseOf_eq_procPayload_iff (c : ProgramConfig) (age : ℕ) :
    c.phaseOf age = .procPayload ↔ c.procPayloadStart ≤ age ∧ age < c.growStart := by
  obtain ⟨_, h1, _, _, _⟩ := c.phase_boundaries_strict_mono
  unfold phaseOf; split_ifs <;> simp_all; omega

theorem phaseOf_eq_grow_iff (c : ProgramConfig) (age : ℕ) :
    c.phaseOf age = .grow ↔ c.growStart ≤ age ∧ age < c.growEnd := by
  have hb := c.phase_boundaries_strict_mono
  unfold phaseOf; split_ifs <;> simp_all <;> omega

theorem phaseOf_eq_shrink_iff (c : ProgramConfig) (age : ℕ) :
    c.phaseOf age = .shrink ↔ c.growEnd ≤ age ∧ age + 1 < c.U := by
  have hb := c.phase_boundaries_strict_mono
  unfold phaseOf; split_ifs <;> simp_all <;> omega

theorem phaseOf_eq_finish_iff (c : ProgramConfig) {age : ℕ} (hage : age < c.U) :
    c.phaseOf age = .finish ↔ age + 1 = c.U := by
  have hb := c.phase_boundaries_strict_mono
  unfold phaseOf; split_ifs <;> simp_all <;> omega

/-! #### Retrieval, Transition, and Expansion Periods (Definition 12.7) -/

/-- Retrieval period `[0, computeStart)` (Definition 12.7). -/
def inRetrievalPeriod (c : ProgramConfig) (age : ℕ) : Prop :=
  age < c.computeStart

/-- Transition period `(growStart, U]` at the end of the work period (Definition 12.7). -/
def inTransitionPeriod (c : ProgramConfig) (age : ℕ) : Prop :=
  c.growStart < age ∧ age ≤ c.U

/-- Expansion period for a cell of kind `k` (Definition 12.7):
`(0, computeStart] ∪ (growStart, growEnd]` for outer non-germ cells,
and `(0, growEnd]` for germ cells. -/
def inExpansionPeriod (c : ProgramConfig) (k : CellKind) (age : ℕ) : Prop :=
  if k = .germ then
    0 < age ∧ age ≤ c.growEnd
  else if k.isExt then
    (0 < age ∧ age ≤ c.computeStart) ∨ (c.growStart < age ∧ age ≤ c.growEnd)
  else
    False

/-- During the shrink and finish stages (`growEnd < age < U`), no cell is in its expansion period
(§12.2 Shrinking: growth and germ cells stop producing offshoots after `growEnd`). -/
theorem not_inExpansionPeriod_of_gt_growEnd (c : ProgramConfig) (k : CellKind) {age : ℕ}
    (h : c.growEnd < age) : ¬ c.inExpansionPeriod k age := by
  obtain ⟨_, h1, h2, h3, _⟩ := c.phase_boundaries_strict_mono
  unfold inExpansionPeriod
  split_ifs <;> first | omega | exact id

/-- Every non-germ outer expansion age lies in `(0, growEnd]`. -/
theorem inExpansionPeriod_bounds (c : ProgramConfig) {k : CellKind} {age : ℕ}
    (h : c.inExpansionPeriod k age) : 0 < age ∧ age ≤ c.growEnd := by
  obtain ⟨h0, h1, h2, h3, _⟩ := c.phase_boundaries_strict_mono
  unfold inExpansionPeriod at h
  split_ifs at h
  · exact h
  · rcases h with ⟨ha, hcs⟩ | ⟨hgs, hge⟩
    · exact ⟨ha, by omega⟩
    · exact ⟨by omega, hge⟩

/-- Determination of non-germ live kind from `Addr` and `Age` (Definition 12.4):
inner addresses `[0, Q)` yield `Member`; outer addresses `[-Q, 0)` and `[Q, 2Q)` yield
`Channel_j` through `growStart` and `Growth_j` afterwards. -/
def kindOfNonGerm (c : ProgramConfig) (addr : ℤ) (age : ℕ) : Option CellKind :=
  if 0 ≤ addr ∧ addr < (c.Q : ℤ) then
    some .member
  else if -(c.Q : ℤ) ≤ addr ∧ addr < 0 then
    some (if age ≤ c.growStart then .channelL else .growthL)
  else if (c.Q : ℤ) ≤ addr ∧ addr < 2 * (c.Q : ℤ) then
    some (if age ≤ c.growStart then .channelR else .growthR)
  else
    none

theorem kindOfNonGerm_inner (c : ProgramConfig) {addr : ℤ} (h : IsInnerAddr c.Q addr) (age : ℕ) :
    c.kindOfNonGerm addr age = some .member := by
  unfold kindOfNonGerm IsInnerAddr at *; simp [h.1, h.2]

theorem kindOfNonGerm_outer_isExt (c : ProgramConfig) {addr : ℤ} (h : IsOuterAddr c.Q addr)
    (age : ℕ) : ∃ k : CellKind, c.kindOfNonGerm addr age = some k ∧ k.isExt := by
  unfold kindOfNonGerm IsOuterAddr at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hnot : ¬ (0 ≤ addr ∧ addr < (c.Q : ℤ)) := by omega
    simp only [hnot, ↓reduceIte, h1, h2, and_self]
    split_ifs <;> exact ⟨_, rfl, by decide⟩
  · have hnot1 : ¬ (0 ≤ addr ∧ addr < (c.Q : ℤ)) := by omega
    have hnot2 : ¬ (-(c.Q : ℤ) ≤ addr ∧ addr < 0) := by omega
    simp only [hnot1, hnot2, ↓reduceIte, h1, h2, and_self]
    split_ifs <;> exact ⟨_, rfl, by decide⟩

/-! #### Delay Constants `p₀ < p₁ < p₂ < p₃` and `τ_i` (Definition 12.10, Eqs. (12.4)–(12.9)) -/

/-- Reach of the healing operation `heal-span = 2Δ + 1` (eq. (12.5)). -/
def healSpan (c : ProgramConfig) : ℕ :=
  2 * c.Delta + 1

/-- Default and healing delay `p₀ = 5λ` (eq. (12.6)). -/
def p0 (c : ProgramConfig) : ℝ := 5 * c.lam

/-- Computation delay `p₁ = 4λ p₀` (eq. (12.7)). -/
def p1 (c : ProgramConfig) : ℝ := 4 * c.lam * c.p0

/-- Decay delay `p₂ = 2 * heal-span * λ * p₀` (eq. (12.8)). -/
def p2 (c : ProgramConfig) : ℝ := 2 * (c.healSpan : ℝ) * c.lam * c.p0

/-- Growth delay `p₃ = (3λ + 1) * p₂` (eq. (12.9)). -/
def p3 (c : ProgramConfig) : ℝ := (3 * c.lam + 1) * c.p2

/-- Delay constant indexed by `DelayTier`. -/
def delayConst (c : ProgramConfig) : DelayTier → ℝ
  | .healing     => c.p0
  | .computation => c.p1
  | .decay       => c.p2
  | .growth      => c.p3

/-- Step duration `τ_i = (p_i + 1) * T^•` (eq. (12.4), Definition 12.10). -/
def tau (c : ProgramConfig) (tHi : ℝ) (tier : DelayTier) : ℝ :=
  (c.delayConst tier + 1) * tHi

/-- Estimated dwell-period count `U' = p₁ * U` (eq. (12.2)). -/
noncomputable def U_approx (c : ProgramConfig) : ℝ :=
  c.p1 * (c.U : ℝ)

theorem healSpan_ge_three (c : ProgramConfig) : 3 ≤ c.healSpan := by
  unfold healSpan; have := c.hDelta; omega

theorem p0_bounds (c : ProgramConfig) : 5 ≤ c.p0 ∧ c.p0 < 10 := by
  unfold p0; constructor <;> linarith [c.hlam_ge, c.hlam_lt]

theorem p1_eq (c : ProgramConfig) : c.p1 = 20 * c.lam ^ 2 := by
  unfold p1 p0; ring

theorem p1_bounds (c : ProgramConfig) : 20 ≤ c.p1 ∧ c.p1 < 80 := by
  rw [c.p1_eq]; constructor <;> nlinarith [c.hlam_ge, c.hlam_lt]

/-- **Definition 12.10 strict ordering:** `0 < p₀ < p₁ < p₂ < p₃`. -/
theorem delay_strict_mono (c : ProgramConfig) :
    0 < c.p0 ∧ c.p0 < c.p1 ∧ c.p1 < c.p2 ∧ c.p2 < c.p3 := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hhs : (3 : ℝ) ≤ (c.healSpan : ℝ) := by exact_mod_cast c.healSpan_ge_three
  have h01 : c.p0 < c.p1 := by unfold p1; nlinarith
  have h12 : c.p1 < c.p2 := by
    unfold p1 p2
    have hlp : 0 < c.lam * c.p0 := by nlinarith
    nlinarith
  have h23 : c.p2 < c.p3 := by
    unfold p3
    have hp2 : 0 < c.p2 := by linarith
    nlinarith
  exact ⟨by linarith, h01, h12, h23⟩

/-- Strict ordering of step durations `0 < τ₀ < τ₁ < τ₂ < τ₃` (eq. (12.4)). -/
theorem tau_strict_mono (c : ProgramConfig) {tHi : ℝ} (ht : 0 < tHi) :
    0 < c.tau tHi .healing ∧
    c.tau tHi .healing < c.tau tHi .computation ∧
    c.tau tHi .computation < c.tau tHi .decay ∧
    c.tau tHi .decay < c.tau tHi .growth := by
  obtain ⟨h0, h01, h12, h23⟩ := c.delay_strict_mono
  unfold tau delayConst
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end ProgramConfig

/-! ### Structural Conditions & Rule Finish (Conditions 12.5, 12.6, 12.9; Def. 12.8; §12.3) -/

/-- **Condition 12.5 (Latent Cells):** A vacant cell can only stay vacant or turn into a
latent cell in one transition step. -/
def SatisfiesCond12_5 (tr : CellKind → CellKind → Prop) : Prop :=
  ∀ k', tr .vac k' → k' = .vac ∨ k' = .latent

/-- Under Condition 12.5, a vacant cell cannot jump directly to any live kind. -/
theorem not_vac_to_live_of_cond12_5 {tr : CellKind → CellKind → Prop}
    (h12_5 : SatisfiesCond12_5 tr) {k' : CellKind} (hstep : tr .vac k') : ¬ k'.isLive := by
  rcases h12_5 k' hstep with rfl | rfl <;> decide

/-- **Condition 12.6:** On a full damage-free member colony in a single work period, decoding
`dec` depends only on the `Info` track; on a colony covered by germ or outer cells, decoding
produces a latent big-cell state. -/
structure SatisfiesCond12_6 {S S_big Info : Type*} {Q : ℕ}
    (kindOf : S → CellKind) (infoOf : S → Info)
    (dec : (Fin Q → S) → S_big) (isBigLatent : S_big → Prop) : Prop where
  member_depends_on_info :
    ∀ b₁ b₂ : Fin Q → S,
      (∀ i, kindOf (b₁ i) = .member) →
      (∀ i, kindOf (b₂ i) = .member) →
      (∀ i, infoOf (b₁ i) = infoOf (b₂ i)) →
      dec b₁ = dec b₂
  germ_or_outer_latent :
    ∀ b : Fin Q → S,
      (∀ i, kindOf (b i) = .germ ∨ (kindOf (b i)).isExt) →
      isBigLatent (dec b)

/-- **Definition 12.8 (Cut):** Rule `Finish` is applied at `Age = U - 1`. -/
def IsCutAge (c : ProgramConfig) (age : ℕ) : Prop :=
  age + 1 = c.U

/-- State update performed by rule `Finish` (a *cut*, §12.2 & Def. 12.8):
doomed cells are killed; non-doomed cells reset `Age` to `0`, copy `Hold` into `Info`,
reduce `Addr` modulo `Q`, and promote outer non-germ and inner germ cells to `Member`. -/
def finishStep {P R U M W C : Type*} (c : ProgramConfig)
    (s : CellState P R U M W C) : CellState P R U M W C :=
  if s.doomed then
    s.kill
  else
    let newKind : CellKind :=
      if s.kind.isExt ∨ (s.kind = .germ ∧ IsInnerAddr c.Q s.addr) then .member else s.kind
    { s with
      kind := newKind
      addr := s.addr % (c.Q : ℤ)
      age  := 0
      info := s.hold }

theorem finishStep_doomed_kind {P R U M W C : Type*} (c : ProgramConfig)
    {s : CellState P R U M W C} (hd : s.doomed = true) :
    (finishStep c s).kind = .latent := by
  simp [finishStep, hd]

theorem finishStep_not_doomed_info {P R U M W C : Type*} (c : ProgramConfig)
    {s : CellState P R U M W C} (hd : s.doomed = false) :
    (finishStep c s).info = s.hold := by
  simp [finishStep, hd]

theorem finishStep_not_doomed_age {P R U M W C : Type*} (c : ProgramConfig)
    {s : CellState P R U M W C} (hd : s.doomed = false) :
    (finishStep c s).age = 0 := by
  simp [finishStep, hd]

theorem finishStep_not_doomed_addr_inner {P R U M W C : Type*} (c : ProgramConfig)
    {s : CellState P R U M W C} (hd : s.doomed = false) :
    IsInnerAddr c.Q (finishStep c s).addr := by
  simp only [finishStep, hd, Bool.false_eq_true, ↓reduceIte, IsInnerAddr]
  have hQpos : (0 : ℤ) < (c.Q : ℤ) := by have := c.hQ; omega
  exact ⟨Int.emod_nonneg s.addr hQpos.ne', Int.emod_lt_of_pos s.addr hQpos⟩

theorem finishStep_ext_becomes_member {P R U M W C : Type*} (c : ProgramConfig)
    {s : CellState P R U M W C} (hd : s.doomed = false) (hext : s.kind.isExt) :
    (finishStep c s).kind = .member := by
  simp [finishStep, hd, hext]

theorem finishStep_inner_germ_becomes_member {P R U M W C : Type*} (c : ProgramConfig)
    {s : CellState P R U M W C} (hd : s.doomed = false)
    (hg : s.kind = .germ) (hin : IsInnerAddr c.Q s.addr) :
    (finishStep c s).kind = .member := by
  simp [finishStep, hd, hg, hin]

/-- **Condition 12.9 (Dooming):** Only `Adapt`/`Heal` or `Age = proc-payload-start`
may change `Doomed` without killing the cell. -/
def DoomingChangeAllowed (c : ProgramConfig) (age : ℕ) (fromAdaptOrHeal : Bool) : Prop :=
  fromAdaptOrHeal = true ∨ age = c.procPayloadStart

/-! #### Countdown Wait Timer (§12.3, Eq. (12.4)) -/

/-- Countdown timing step with delay parameter `p` (§12.3, repaired from the pseudocode
typo on p. 119 so that the timer counts down from `p` to `0`, matching line 7587 and
giving period `(p + 1)` dwell steps as required by `τ_i = (p_i + 1) T^•` in eq. (12.4)).
Returns `(nextWait, fireRule)`. -/
def stepWait (p w : ℕ) : ℕ × Bool :=
  if w = 0 then (p, true) else (w - 1, false)

/-- Next wait value after `n` steps of `stepWait p`. -/
def iterWait (p w : ℕ) : ℕ → ℕ
  | 0 => w
  | n + 1 => (stepWait p (iterWait p w n)).1

/-- Starting from `w = p`, the timer counts down `p, p-1, ..., 0` without firing for
`0 ≤ n < p`, and fires on step `n = p` (the `(p + 1)`-th tick), resetting to `p`. -/
theorem iterWait_countdown (p : ℕ) : ∀ n ≤ p, iterWait p p n = p - n := by
  intro n hn
  induction n with
  | zero => simp [iterWait]
  | succ m ih =>
    have hm : m ≤ p := by omega
    have hpos : p - m ≠ 0 := by omega
    simp only [iterWait, ih hm, stepWait, hpos, ↓reduceIte]
    omega

theorem stepWait_fires_at_p (p : ℕ) :
    stepWait p (iterWait p p p) = (p, true) := by
  rw [iterWait_countdown p p (le_refl p), Nat.sub_self]
  simp [stepWait]

theorem stepWait_not_fire_before_p (p : ℕ) {n : ℕ} (hn : n < p) :
    (stepWait p (iterWait p p n)).2 = false := by
  rw [iterWait_countdown p n (le_of_lt hn)]
  have hpos : p - n ≠ 0 := by omega
  simp [stepWait, hpos]

/-! ### Local Cell Well-Formedness Invariant (`ValidCell`) -/

/-- Local well-formedness of a cell state under Section 12 conventions:
every live cell has `age < U` and an `Addr` lying in the valid range for its `Kind`. -/
structure ValidCell {P R U M W C : Type*} (c : ProgramConfig)
    (s : CellState P R U M W C) : Prop where
  age_lt : s.kind.isLive → s.age < c.U
  addr_member : s.kind = .member → IsInnerAddr c.Q s.addr
  addr_channel : ∀ j, s.kind = .channel j → IsChannelAddr c.Q j s.addr
  addr_growth : ∀ j, s.kind = .growth j → IsGrowthAddr c.Q j s.addr
  addr_germ : s.kind = .germ → IsGermAddr c.Q s.addr

namespace ValidCell

variable {P R U M W C : Type*} {c : ProgramConfig} {s : CellState P R U M W C}

/-- Every valid live non-germ cell has `Addr ∈ [-Q, 2Q)`. -/
theorem addr_nonGerm (hv : ValidCell c s) (hng : s.kind.isNonGermLive) :
    IsNonGermAddr c.Q s.addr := by
  rw [isNonGermAddr_iff_inner_or_outer]
  rcases hng with hext | hmem
  · right
    rcases (CellKind.isExt_iff_exists_dir s.kind).mp hext with ⟨j, hch | hgr⟩
    · exact isOuterAddr_of_isGrowthAddr (isGrowthAddr_of_isChannelAddr (hv.addr_channel j hch))
    · exact isOuterAddr_of_isGrowthAddr (hv.addr_growth j hgr)
  · exact Or.inl (hv.addr_member hmem)

/-- For a valid live non-germ cell, inner address ↔ `Member` kind. -/
theorem isInner_iff_member (hv : ValidCell c s) (hng : s.kind.isNonGermLive) :
    IsInnerAddr c.Q s.addr ↔ s.kind = .member := by
  constructor
  · intro hin
    rcases hng with hext | hmem
    · exfalso
      have hout : IsOuterAddr c.Q s.addr := by
        rcases (CellKind.isExt_iff_exists_dir s.kind).mp hext with ⟨j, hch | hgr⟩
        · exact isOuterAddr_of_isGrowthAddr (isGrowthAddr_of_isChannelAddr (hv.addr_channel j hch))
        · exact isOuterAddr_of_isGrowthAddr (hv.addr_growth j hgr)
      exact not_inner_and_outer c.Q s.addr ⟨hin, hout⟩
    · exact hmem
  · exact hv.addr_member

/-- For a valid live non-germ cell, outer address ↔ extension (`Ext_j`) kind. -/
theorem isOuter_iff_ext (hv : ValidCell c s) (hng : s.kind.isNonGermLive) :
    IsOuterAddr c.Q s.addr ↔ s.kind.isExt := by
  constructor
  · intro hout
    rcases hng with hext | hmem
    · exact hext
    · exact absurd ⟨hv.addr_member hmem, hout⟩ (not_inner_and_outer c.Q s.addr)
  · intro hext
    rcases (CellKind.isExt_iff_exists_dir s.kind).mp hext with ⟨j, hch | hgr⟩
    · exact isOuterAddr_of_isGrowthAddr (isGrowthAddr_of_isChannelAddr (hv.addr_channel j hch))
    · exact isOuterAddr_of_isGrowthAddr (hv.addr_growth j hgr)

/-- Rule `Finish` always produces a `ValidCell` (non-doomed cells reset `Age = 0 < U` and
reduce `Addr` into `[0, Q)`, while doomed cells become `Latent`). -/
theorem finishStep_valid (c : ProgramConfig) (s : CellState P R U M W C) :
    ValidCell c (finishStep c s) := by
  have hUpos : 0 < c.U := by have := c.phase_boundaries_strict_mono; omega
  by_cases hd : s.doomed = true
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hl; simp [finishStep, hd] at hl; exact absurd hl (by decide)
    · simp [finishStep, hd]
    · intro j; cases j <;> simp [finishStep, hd, CellKind.channel]
    · intro j; cases j <;> simp [finishStep, hd, CellKind.growth]
    · simp [finishStep, hd]
  · have hdf : s.doomed = false := Bool.eq_false_iff.mpr hd
    have hin : IsInnerAddr c.Q (finishStep c s).addr := finishStep_not_doomed_addr_inner c hdf
    have hage : (finishStep c s).age = 0 := finishStep_not_doomed_age c hdf
    refine ⟨fun _ => by rw [hage]; exact hUpos, fun _ => hin, ?_, ?_, ?_⟩
    · intro j hj
      exfalso
      simp only [finishStep, hdf, Bool.false_eq_true, ↓reduceIte] at hj
      split_ifs at hj with h
      · cases j <;> simp [CellKind.channel] at hj
      · exact h (Or.inl (by rw [hj]; cases j <;> decide))
    · intro j hj
      exfalso
      simp only [finishStep, hdf, Bool.false_eq_true, ↓reduceIte] at hj
      split_ifs at hj with h
      · cases j <;> simp [CellKind.growth] at hj
      · exact h (Or.inl (by rw [hj]; cases j <;> decide))
    · intro hg
      have : IsInnerAddr c.Q (finishStep c s).addr := hin
      unfold IsInnerAddr at this; unfold IsGermAddr; omega

end ValidCell

end Gacs.Sec12
