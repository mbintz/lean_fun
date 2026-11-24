import Gacs.Sec09.BasicSim
import Gacs.Sec09.Univ.Theorem91

/-!
# Section 9.3 (Finite-Alphabet Basic Block Simulation & Discharging `hUniv_eval`)

Closes the two caveats documented in `Gacs/Sec09.lean` for Theorem 9.3 (`Gacs/Sec09/BasicSim.lean`):

1. **Genuine finite-alphabet `BasicSimCellFin` and non-vacuous self-simulation
   (`theorem_9_3_self_sim_nonvacuous`):**
   - Replaces unbounded `ℕ` in `MailPacket` with bounded `Fin Q` (`MailPacketFin Q Info`),
     giving `BasicSimCellFin UCell Q U` a genuine `Fintype` instance with exact cardinality
     `Q * U * 256 * (4 * Q + 1)^6 * Fintype.card UCell` (`card_basicSimCellFin`).
   - Derives `Fintype.card (BasicSimCellFin UCell Q U) ≤ 2 ^ Cap₁` directly from
     `Cond9_20 8 22 (Nat.clog 2 (Fintype.card UCell))` (`card_basicSimCellFin_le_two_pow`),
     proves parameter existence (`exists_selfSimFin_params`), and constructs an explicit
     binary (`{.zero, .one}`, hence `#`-free and `*`-free) encoding/decoding pair
     `encodeFin` / `decodeFin` into `Fin Cap₁ → StdSym` with `decodeFin (encodeFin c) = c`
     — **no assumed equivalence**.
   - Proves `theorem_9_3_self_sim_nonvacuous` for `liftTr` on `Fin Cap₁ → StdSym`.

2. **Discharging `hUniv_eval` via Theorem 9.1 (`theorem_9_3_sim_univ`):**
   - Extends `basicSimTrFin` with an explicit computing workspace `sCpt`
     (`progP.length + 3 * Cap₂ + 1 ≤ sCpt < Q`).
   - Constructs a concrete finite-alphabet `ComputingMedium` (`evalTrMedium`) computing any
     `*`-free `Tr₂ : DetTr (Fin Cap₂ → StdSym)` in space `3 * Cap₂ + 1` and time `6 * Cap₂ + 1`.
   - Connects `evalTrMedium` to `Univ.univMedium` (`Gacs.Sec09.Univ.Theorem91`), proving
     **`theorem_9_3_sim_univ`**: every finite-alphabet 1D CA `(A, [Fintype A], Tr₂ : DetTr A)`
     is block-simulated by `basicSimTrFin` running `Univ.univMedium` on its `Cpt` track,
     with **zero** `hUniv_eval` assumption.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ### Part 1: Constructive Binary Coding into `Fin Cap → StdSym` -/

/-- Encode a natural number `n` into a length-`Cap` binary `StdSym` vector (`{.zero, .one}`). -/
def natToBits (Cap n : ℕ) : Fin Cap → StdSym :=
  fun i => if n.testBit i.1 then .one else .zero

/-- Decode a length-`Cap` `StdSym` vector back into `ℕ` (reading `.one` as bit `1`, else `0`). -/
def bitsToNat {Cap : ℕ} (v : Fin Cap → StdSym) : ℕ :=
  ∑ i : Fin Cap, if v i = .one then 2 ^ i.1 else 0

theorem natToBits_isBit (Cap n : ℕ) (i : Fin Cap) :
    natToBits Cap n i = .zero ∨ natToBits Cap n i = .one := by
  unfold natToBits; split_ifs <;> simp

theorem natToBits_ne_hash (Cap n : ℕ) (i : Fin Cap) : natToBits Cap n i ≠ .hash := by
  rcases natToBits_isBit Cap n i with h | h <;> simp [h]

theorem natToBits_ne_star (Cap n : ℕ) (i : Fin Cap) : natToBits Cap n i ≠ .star := by
  rcases natToBits_isBit Cap n i with h | h <;> simp [h]

theorem bitsToNat_natToBits (Cap n : ℕ) (hn : n < 2 ^ Cap) :
    bitsToNat (natToBits Cap n) = n := by
  induction Cap generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this; simp [bitsToNat]
  | succ k ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    have h0 : (if natToBits (k + 1) n 0 = .one then 2 ^ (0 : Fin (k + 1)).1 else 0) = n % 2 := by
      simp only [natToBits, Fin.val_zero, Nat.pow_zero, Nat.testBit_zero]
      by_cases h : n % 2 = 1
      · simp [h]
      · have h0' : n % 2 = 0 := by omega
        simp [h0']
    have hrest : (∑ x : Fin k, if natToBits (k + 1) n x.succ = .one then 2 ^ x.succ.1 else 0) =
        2 * bitsToNat (natToBits k (n / 2)) := by
      unfold bitsToNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, Nat.pow_succ]
      split_ifs <;> ring
    rw [h0, hrest, ih (n / 2) (by rw [Nat.pow_succ] at hn; omega)]
    omega

/-- Constructive binary encoding of any finite type `α` into `Fin Cap → StdSym` (using only
`{.zero, .one}`, hence always `#`-free and `*`-free). -/
noncomputable def encodeFin {α : Type*} [Fintype α] {Cap : ℕ} (c : α) : Fin Cap → StdSym :=
  natToBits Cap (Fintype.equivFin α c).1

/-- Left-inverse decoder for `encodeFin` (valid whenever `0 < Fintype.card α ≤ 2 ^ Cap`). -/
noncomputable def decodeFin {α : Type*} [Fintype α] {Cap : ℕ}
    (hpos : 0 < Fintype.card α) (v : Fin Cap → StdSym) : α :=
  (Fintype.equivFin α).symm ⟨bitsToNat v % Fintype.card α, Nat.mod_lt _ hpos⟩

theorem encodeFin_isBit {α : Type*} [Fintype α] {Cap : ℕ} (c : α) (i : Fin Cap) :
    encodeFin (Cap := Cap) c i = .zero ∨ encodeFin (Cap := Cap) c i = .one :=
  natToBits_isBit Cap _ i

theorem encodeFin_ne_hash {α : Type*} [Fintype α] {Cap : ℕ} (c : α) (i : Fin Cap) :
    encodeFin (Cap := Cap) c i ≠ .hash :=
  natToBits_ne_hash Cap _ i

theorem encodeFin_ne_star {α : Type*} [Fintype α] {Cap : ℕ} (c : α) (i : Fin Cap) :
    encodeFin (Cap := Cap) c i ≠ .star :=
  natToBits_ne_star Cap _ i

theorem decodeFin_encodeFin {α : Type*} [Fintype α] {Cap : ℕ}
    (hpos : 0 < Fintype.card α) (hCap : Fintype.card α ≤ 2 ^ Cap) (c : α) :
    decodeFin hpos (encodeFin (Cap := Cap) c) = c := by
  unfold decodeFin encodeFin
  have hlt : (Fintype.equivFin α c).1 < Fintype.card α := (Fintype.equivFin α c).2
  have hbt : bitsToNat (natToBits Cap (Fintype.equivFin α c).1) = (Fintype.equivFin α c).1 :=
    bitsToNat_natToBits Cap _ (lt_of_lt_of_le hlt hCap)
  simp only [hbt, Nat.mod_eq_of_lt hlt, Fin.eta, Equiv.symm_apply_apply]

/-- Lift a deterministic CA transition function `Tr : DetTr α` to `DetTr (Fin Cap → StdSym)`
via `encodeFin` / `decodeFin`. Outputs are always binary (`{.zero, .one}`). -/
noncomputable def liftTr {α : Type*} [Fintype α] {Cap : ℕ}
    (hpos : 0 < Fintype.card α) (Tr : DetTr α) : DetTr (Fin Cap → StdSym) :=
  fun (a, b, c) => encodeFin (Tr (decodeFin hpos a, decodeFin hpos b, decodeFin hpos c))

theorem liftTr_ne_star {α : Type*} [Fintype α] {Cap : ℕ}
    (hpos : 0 < Fintype.card α) (Tr : DetTr α)
    (a b c : Fin Cap → StdSym) (i : Fin Cap) :
    liftTr hpos Tr (a, b, c) i ≠ .star :=
  encodeFin_ne_star _ i

theorem liftTr_ne_hash {α : Type*} [Fintype α] {Cap : ℕ}
    (hpos : 0 < Fintype.card α) (Tr : DetTr α)
    (a b c : Fin Cap → StdSym) (i : Fin Cap) :
    liftTr hpos Tr (a, b, c) i ≠ .hash :=
  encodeFin_ne_hash _ i

theorem evolveZ_liftTr {α : Type*} [Fintype α] {Cap : ℕ}
    (hpos : 0 < Fintype.card α) (hCap : Fintype.card α ≤ 2 ^ Cap)
    (Tr : DetTr α) (ζ : ℤ → α) (x : ℤ) (t : ℕ) :
    evolveZ (liftTr hpos Tr) (fun z => encodeFin (Cap := Cap) (ζ z)) x t =
      encodeFin (Cap := Cap) (evolveZ Tr ζ x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [evolveZ_succ, evolveZ_succ, ih (x - 1), ih x, ih (x + 1)]
    simp only [liftTr, decodeFin_encodeFin hpos hCap]

/-! ### Part 2: Finite-Alphabet `BasicSimCellFin` and Exact Cardinality -/

/-- Bounded mail packet `(Toaddr, Info)` with `Toaddr ∈ Fin Q`. -/
abbrev MailPacketFin (Q : ℕ) (Info : Type*) : Type _ := Option (Fin Q × Info)

/-- Finite-alphabet cell state of the basic block-simulating CA (Section 9.3, Def. 9.19):
identical to `BasicSimCell`, except `Toaddr` in `Mail` is bounded in `Fin Q`. -/
structure BasicSimCellFin (UCell : Type*) (Q U : ℕ) where
  addr : Fin Q
  age  : Fin U
  info : StdSym
  retL : StdSym
  retC : StdSym
  retR : StdSym
  mail : MailIdx → MailPacketFin Q StdSym
  cpt  : UCell

/-- Explicit equivalence exposing the finite product structure of `BasicSimCellFin`. -/
def basicSimCellFinEquiv (UCell : Type*) (Q U : ℕ) :
    BasicSimCellFin UCell Q U ≃
      Fin Q × Fin U × StdSym × StdSym × StdSym × StdSym ×
        (MailIdx → Option (Fin Q × StdSym)) × UCell where
  toFun c := (c.addr, c.age, c.info, c.retL, c.retC, c.retR, c.mail, c.cpt)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl

instance instFintypeBasicSimCellFin (UCell : Type*) [Fintype UCell] (Q U : ℕ) :
    Fintype (BasicSimCellFin UCell Q U) :=
  Fintype.ofEquiv _ (basicSimCellFinEquiv UCell Q U).symm

theorem card_stdSym : Fintype.card StdSym = 4 := by decide

theorem card_mailDir : Fintype.card MailDir = 3 := by decide

theorem card_mailSense : Fintype.card MailSense = 2 := by decide

/-- Exact cardinality of `BasicSimCellFin UCell Q U`. -/
theorem card_basicSimCellFin (UCell : Type*) [Fintype UCell] (Q U : ℕ) :
    Fintype.card (BasicSimCellFin UCell Q U) =
      Q * U * 256 * (4 * Q + 1) ^ 6 * Fintype.card UCell := by
  rw [Fintype.card_congr (basicSimCellFinEquiv UCell Q U)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    card_stdSym, card_mailDir, card_mailSense]
  ring

theorem card_basicSimCellFin_pos (UCell : Type*) [Fintype UCell] {Q U : ℕ}
    (hQ : 0 < Q) (hU : 0 < U) (hUC : 0 < Fintype.card UCell) :
    0 < Fintype.card (BasicSimCellFin UCell Q U) := by
  rw [card_basicSimCellFin]
  positivity

/-- Capacity bound from Condition 9.20 (`c₁ = 8`, `c₂ = 22`):
whenever `0 < Q ≤ U` and
`8 * Nat.clog 2 U + Nat.clog 2 (Fintype.card UCell) + 22 ≤ Cap₁`,
the finite cell alphabet `BasicSimCellFin UCell Q U` fits inside `2 ^ Cap₁`. -/
theorem card_basicSimCellFin_le_two_pow (UCell : Type*) [Fintype UCell] {Cap₁ Q U : ℕ}
    (hQ : 0 < Q) (hQU : Q ≤ U)
    (hCap : 8 * Nat.clog 2 U + Nat.clog 2 (Fintype.card UCell) + 22 ≤ Cap₁) :
    Fintype.card (BasicSimCellFin UCell Q U) ≤ 2 ^ Cap₁ := by
  rw [card_basicSimCellFin]
  have h4Q1 : 4 * Q + 1 ≤ 5 * U := by omega
  have hpow6 : (4 * Q + 1) ^ 6 ≤ (5 * U) ^ 6 := Nat.pow_le_pow_left h4Q1 6
  have hstep1 : Q * U * 256 * (4 * Q + 1) ^ 6 * Fintype.card UCell ≤
      4000000 * U ^ 8 * Fintype.card UCell := by
    have h1 : Q * U * 256 * (4 * Q + 1) ^ 6 ≤ U * U * 256 * (5 * U) ^ 6 := by
      have hQU2 : Q * U * 256 ≤ U * U * 256 := by nlinarith
      exact Nat.mul_le_mul hQU2 hpow6
    have h2 : U * U * 256 * (5 * U) ^ 6 = 4000000 * U ^ 8 := by ring
    rw [h2] at h1
    exact Nat.mul_le_mul_right _ h1
  have h4M : 4000000 ≤ 2 ^ 22 := by norm_num
  have hU_le : U ≤ 2 ^ Nat.clog 2 U := Nat.le_pow_clog (by norm_num) U
  have hU8 : U ^ 8 ≤ 2 ^ (8 * Nat.clog 2 U) := by
    calc U ^ 8 ≤ (2 ^ Nat.clog 2 U) ^ 8 := Nat.pow_le_pow_left hU_le 8
      _ = 2 ^ (Nat.clog 2 U * 8) := (Nat.pow_mul 2 _ 8).symm
      _ = 2 ^ (8 * Nat.clog 2 U) := by ring_nf
  have hUC_le : Fintype.card UCell ≤ 2 ^ Nat.clog 2 (Fintype.card UCell) :=
    Nat.le_pow_clog (by norm_num) _
  have hstep2 : 4000000 * U ^ 8 * Fintype.card UCell ≤
      2 ^ (8 * Nat.clog 2 U + Nat.clog 2 (Fintype.card UCell) + 22) := by
    calc 4000000 * U ^ 8 * Fintype.card UCell
        ≤ 2 ^ 22 * 2 ^ (8 * Nat.clog 2 U) * 2 ^ Nat.clog 2 (Fintype.card UCell) :=
          Nat.mul_le_mul (Nat.mul_le_mul h4M hU8) hUC_le
      _ = 2 ^ (22 + 8 * Nat.clog 2 U + Nat.clog 2 (Fintype.card UCell)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ (8 * Nat.clog 2 U + Nat.clog 2 (Fintype.card UCell) + 22) := by ring_nf
  exact le_trans hstep1 (le_trans hstep2 (Nat.pow_le_pow_right (by norm_num) hCap))

/-- **Non-vacuous self-simulation parameter existence:**
For any nonempty finite `UCell`, `interprCoe ≥ 1`, and `progLen`, there exist `Cap, Q, U`
satisfying Condition 9.20, the exact cardinality bound `Fintype.card (BasicSimCellFin UCell Q U) ≤ 2 ^ Cap`,
and the colony space bound `progLen + 3 * Cap + 1 < Q`. -/
theorem exists_selfSimFin_params (UCell : Type*) [Fintype UCell]
    (interprCoe progLen : ℕ) (_hI : 1 ≤ interprCoe) :
    ∃ Cap Q U : ℕ, 1 ≤ Cap ∧ 2 ≤ Q ∧ 1 ≤ U ∧
      Cond9_20 8 22 (Nat.clog 2 (Fintype.card UCell)) interprCoe progLen Cap Cap Q U ∧
      Fintype.card (BasicSimCellFin UCell Q U) ≤ 2 ^ Cap ∧
      progLen + 3 * Cap + 1 < Q ∧ 3 * Q ≤ U := by
  let I' := max interprCoe 4
  have hI' : 1 ≤ I' := by omega
  obtain ⟨Cap, Q, U, hCap1, hQ2, hU1, hCond⟩ :=
    exists_selfSim_params 8 22 (Nat.clog 2 (Fintype.card UCell)) I' progLen hI'
  have hQU : Q ≤ U := by have := hCond.per_lb; omega
  have h3QU : 3 * Q ≤ U := by have := hCond.per_lb; omega
  have hcard : Fintype.card (BasicSimCellFin UCell Q U) ≤ 2 ^ Cap :=
    card_basicSimCellFin_le_two_pow UCell (by omega) hQU hCond.cap_lb
  have hQ_col : interprCoe * (Cap + progLen + Nat.clog 2 U + 1) ≤ Q :=
    le_trans (Nat.mul_le_mul_right _ (le_max_left interprCoe 4)) hCond.col_lb
  have hU_per : 3 * Q + interprCoe * (progLen + 1) ^ 2 * Cap ≤ U := by
    have h1 : interprCoe * (progLen + 1) ^ 2 * Cap ≤ I' * (progLen + 1) ^ 2 * Cap :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left interprCoe 4))
    have := hCond.per_lb; omega
  have hSpace : progLen + 3 * Cap + 1 < Q := by
    have h4 : 4 * (Cap + progLen + Nat.clog 2 U + 1) ≤ Q :=
      le_trans (Nat.mul_le_mul_right _ (le_max_right interprCoe 4)) hCond.col_lb
    omega
  exact ⟨Cap, Q, U, hCap1, hQ2, hU1, ⟨hCond.cap_lb, hQ_col, hU_per⟩, hcard, hSpace, h3QU⟩

/-! ### Part 3: Finite-Alphabet Basic Block Simulation with Explicit Workspace `sCpt` -/

/-- Definition 9.19 (`ϕ_*`) for `BasicSimCellFin`. -/
def basicSimEncFin {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ} (hU : 0 < U)
    (v : Fin Cap₂ → StdSym) : Fin Q → BasicSimCellFin UCell Q U :=
  fun i =>
    { addr := i
      age  := ⟨0, hU⟩
      info := if h : i.1 < Cap₂ then v ⟨i.1, h⟩ else .star
      retL := .star
      retC := .star
      retR := .star
      mail := fun _ => none
      cpt  := defaultCpt }

/-- Definition 9.19 (`ϕ^*`) for `BasicSimCellFin`. -/
def basicSimDecFin {UCell : Type*} {Cap₂ Q U : ℕ} (hCQ : Cap₂ ≤ Q)
    (blk : Fin Q → BasicSimCellFin UCell Q U) : Fin Cap₂ → StdSym :=
  fun i => (blk ⟨i.1, lt_of_lt_of_le i.2 hCQ⟩).info

/-- `basicSimBlockCodeFin` is a valid `BlockCode` (from `Sec04_Codes`) with `dec_enc`. -/
def basicSimBlockCodeFin {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ}
    (hCQ : Cap₂ ≤ Q) (hU : 0 < U) :
    BlockCode (BasicSimCellFin UCell Q U) (Fin Cap₂ → StdSym) Q where
  enc := basicSimEncFin defaultCpt hU
  dec := basicSimDecFin hCQ
  vacant := {fun _ => .star}
  vac := fun _ => .star
  vac_mem := Set.mem_singleton _
  dec_enc := fun v => by funext i; simp [basicSimDecFin, basicSimEncFin, i.2]

/-- Aligned `Q`-colony encoding for `BasicSimCellFin`. -/
def encodeAlignedFin {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ} (hQ : 0 < Q) (hU : 0 < U)
    (ξ : ℤ → (Fin Cap₂ → StdSym)) : ℤ → BasicSimCellFin UCell Q U :=
  fun x =>
    let y : ℤ := x / (Q : ℤ)
    let i : ℕ := (x % (Q : ℤ)).toNat
    have hi : i < Q := by
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have h1 := Int.emod_nonneg x hQp.ne'
      have h2 := Int.emod_lt_of_pos x hQp
      omega
    basicSimEncFin defaultCpt hU (ξ y) ⟨i, hi⟩

theorem encodeAlignedFin_at {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ}
    (hQ : 0 < Q) (hU : 0 < U) (ξ : ℤ → (Fin Cap₂ → StdSym)) (y : ℤ) (i : Fin Q) :
    encodeAlignedFin defaultCpt hQ hU ξ (y * (Q : ℤ) + (i.1 : ℤ)) =
      basicSimEncFin defaultCpt hU (ξ y) i := by
  unfold encodeAlignedFin
  have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hmod : (y * (Q : ℤ) + (i.1 : ℤ)) % (Q : ℤ) = (i.1 : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)]
  have hdiv : (y * (Q : ℤ) + (i.1 : ℤ)) / (Q : ℤ) = y := by
    have hed := Int.emod_add_mul_ediv (y * (Q : ℤ) + (i.1 : ℤ)) (Q : ℤ)
    rw [hmod] at hed; nlinarith
  simp only [hdiv, hmod, Int.toNat_natCast, Fin.eta]

/-- **Finite-alphabet `BasicSim` transition function (`basicSimTrFin`):**
Identical to `basicSimTr`, except:
- mail destination addresses live in `Fin Q`, and
- the computing workspace size `sCpt` is an explicit parameter with
  `progP.length + 3 * Cap₂ + 1 ≤ sCpt < Q`, so `Univ.univMedium` (whose workspace `c * s`
  exceeds `|progP| + 3 * Cap₂ + 1`) runs directly on the `Cpt` track! -/
def basicSimTrFin {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U : ℕ} (sCpt : ℕ)
    (hSpace : progP.length + 3 * Cap₂ + 1 ≤ sCpt) (hSQ : sCpt < Q) (hU : 0 < U) :
    DetTr (BasicSimCellFin UCell Q U) :=
  let bL : ℕ := progP.length + 1
  let bC : ℕ := bL + Cap₂
  let bR : ℕ := bC + Cap₂
  let bEnd : ℕ := bR + Cap₂
  fun (rL, rC, rR) =>
    let ax := rC.addr.1
    let aL := rL.addr.1
    let aR := rR.addr.1
    let eL := edgeKindOf Q (-1) ax aL
    let eR := edgeKindOf Q 1 ax aR
    let nextAge : Fin U := ⟨(rC.age.1 + 1) % U, Nat.mod_lt _ hU⟩
    if rC.age.1 = 0 then
      let pktL : MailPacketFin Q StdSym :=
        if h : ax < Cap₂ then some (⟨bL + ax, by omega⟩, rC.info) else none
      let pktR : MailPacketFin Q StdSym :=
        if h : ax < Cap₂ then some (⟨bR + ax, by omega⟩, rC.info) else none
      let pktC : MailPacketFin Q StdSym :=
        if h : ax < Cap₂ then some (⟨bC + ax, by omega⟩, rC.info) else none
      let newMail : MailIdx → MailPacketFin Q StdSym := fun idx =>
        match idx with
        | (.pos, .send)  => pktL
        | (.neg, .send)  => pktR
        | (.zero, .send) => pktC
        | _ => none
      { rC with age := nextAge, mail := newMail, retL := .star, retC := .star, retR := .star }
    else if rC.age.1 < 2 * Q then
      let newMail : MailIdx → MailPacketFin Q StdSym := fun ⟨k, d⟩ =>
        match peerRepaired eL eR k d with
        | some (j, idx') => if j = -1 then rL.mail idx' else rR.mail idx'
        | none => none
      let newRetL :=
        match newMail (.pos, .recv) with
        | some (toA, v) => if toA.1 = ax then v else rC.retL
        | none => rC.retL
      let newRetR :=
        match newMail (.neg, .recv) with
        | some (toA, v) => if toA.1 = ax then v else rC.retR
        | none => rC.retR
      let newRetC :=
        match newMail (.zero, .send) with
        | some (toA, v) => if toA.1 = ax then v else rC.retC
        | none => rC.retC
      { rC with age := nextAge, mail := newMail, retL := newRetL, retC := newRetC, retR := newRetR }
    else if rC.age.1 = 2 * Q then
      let cptCell : UCell :=
        if ax = 0 ∨ ax = sCpt then Univ.hashCell
        else if 1 ≤ ax ∧ ax < bL then Univ.initCell (progP.getD (ax - 1) .star)
        else if bL ≤ ax ∧ ax < bC then Univ.initCell rC.retL
        else if bC ≤ ax ∧ ax < bR then Univ.initCell rC.retC
        else if bR ≤ ax ∧ ax < bEnd then Univ.initCell rC.retR
        else Univ.allStar
      { rC with age := nextAge, cpt := cptCell }
    else if rC.age.1 + 1 < U then
      { rC with age := nextAge, cpt := Univ.Tr (rL.cpt, rC.cpt, rR.cpt) }
    else
      let newInfo : StdSym := if ax < Cap₂ then Univ.output rR.cpt else .star
      { addr := rC.addr
        age  := ⟨0, hU⟩
        info := newInfo
        retL := .star
        retC := .star
        retR := .star
        mail := fun _ => none
        cpt  := defaultCpt }

/-- Project `BasicSimCellFin` to `BasicSimCell` (lifting `Fin Q` mail addresses to `ℕ`).
For ticks `t ≤ 2 * Q` (the entire `Retrieve` phase), `basicSimTrFin` and `basicSimTr`
commute strictly with `toInf`! -/
def BasicSimCellFin.toInf {UCell : Type*} {Q U : ℕ}
    (c : BasicSimCellFin UCell Q U) : BasicSimCell UCell Q U where
  addr := c.addr
  age  := c.age
  info := c.info
  retL := c.retL
  retC := c.retC
  retR := c.retR
  mail := fun idx => (c.mail idx).map fun p => (p.1.1, p.2)
  cpt  := c.cpt

/-! #### Concise Mail Emptiness Helpers (for `basicSimFin_one_period`) -/

private lemma moveMail_pos_send_none {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (p : ℕ) (w : ℤ) (u : ℕ), u < p → u < Q →
      ((moveMailStep Q)^[p] init) (w * (Q : ℤ) + (u : ℤ)) (.pos, .send) = none := by
  intro p; induction p with
  | zero => intro _ _ h _; omega
  | succ p' ihp =>
    intro w u hu huQ; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    by_cases hu0 : u = 0
    · subst hu0; rw [aligned_edgeL_zero hQ w]; simp [peerRepaired, MailDir.sign]
    · rw [aligned_edgeL_interior hQ w (by omega) huQ]
      simp only [peerRepaired, MailDir.sign, ↓reduceIte]
      rw [show w * (Q : ℤ) + (u : ℤ) + -1 = w * (Q : ℤ) + ((u - 1 : ℕ) : ℤ) by omega]
      exact ihp w (u - 1) (by omega) (by omega)

private lemma moveMail_pos_recv_none_early {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) (hinit : ∀ x, init x (.pos, .recv) = none) :
    ∀ (m : ℕ) (z : ℤ) (j : ℕ), m ≤ j → j < Q →
      ((moveMailStep Q)^[m] init) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
  intro m; induction m with
  | zero => intro z j _ _; simpa using hinit _
  | succ m' ihm =>
    intro z j hm hj; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    rw [aligned_edgeL_interior hQ z (by omega) hj]
    simp only [peerRepaired, MailDir.sign, ↓reduceIte]
    rw [show z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) by omega]
    exact ihm z (j - 1) (by omega) (by omega)

private lemma moveMail_pos_recv_none_late {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (m : ℕ) (z : ℤ) (j : ℕ), j + Q < m → j < Q →
      ((moveMailStep Q)^[m] init) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
  intro m; induction m with
  | zero => intro z j h1 _; omega
  | succ m' ihm =>
    intro z j h1 hj; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    by_cases hj0 : j = 0
    · subst hj0; rw [aligned_edgeL_zero hQ z]
      simp only [peerRepaired, MailDir.sign, ↓reduceIte]
      have hprev : z * (Q : ℤ) + ((0 : ℕ) : ℤ) + -1 = (z - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ Q by omega]; ring
      rw [hprev]; exact moveMail_pos_send_none hQ init m' (z - 1) (Q - 1) (by omega) (by omega)
    · rw [aligned_edgeL_interior hQ z (by omega) hj]
      simp only [peerRepaired, MailDir.sign, ↓reduceIte]
      rw [show z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) by omega]
      exact ihm z (j - 1) (by omega) (by omega)

private lemma moveMail_zero_send_none_late {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (p : ℕ) (w : ℤ) (u : ℕ), u < p → u < Q →
      ((moveMailStep Q)^[p] init) (w * (Q : ℤ) + (u : ℤ)) (.zero, .send) = none := by
  intro p; induction p with
  | zero => intro _ _ h _; omega
  | succ p' ihp =>
    intro w u hu huQ; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    by_cases hu0 : u = 0
    · subst hu0; rw [aligned_edgeL_zero hQ w]; simp [peerRepaired, MailSense.sign]
    · rw [aligned_edgeL_interior hQ w (by omega) huQ]
      simp only [peerRepaired, MailSense.sign, ↓reduceIte]
      rw [show w * (Q : ℤ) + (u : ℤ) + -1 = w * (Q : ℤ) + ((u - 1 : ℕ) : ℤ) by omega]
      exact ihp w (u - 1) (by omega) (by omega)

private lemma moveMail_neg_send_none_late {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (p : ℕ) (w : ℤ) (u : ℕ), Q ≤ u + p → u < Q →
      ((moveMailStep Q)^[p] init) (w * (Q : ℤ) + (u : ℤ)) (.neg, .send) = none := by
  intro p; induction p with
  | zero => intro _ _ h1 h2; omega
  | succ p' ihp =>
    intro w u h1 h2; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    by_cases huL : u + 1 = Q
    · have hue : u = Q - 1 := by omega
      subst hue; rw [aligned_edgeR_last hQ w]; simp [peerRepaired, MailDir.sign]
    · rw [aligned_edgeR_interior hQ w (by omega)]
      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      rw [show w * (Q : ℤ) + (u : ℤ) + 1 = w * (Q : ℤ) + ((u + 1 : ℕ) : ℤ) by omega]
      exact ihp w (u + 1) (by omega) (by omega)

private lemma moveMail_neg_recv_none_early {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) (hinit : ∀ x, init x (.neg, .recv) = none) :
    ∀ (m : ℕ) (z : ℤ) (j : ℕ), j + m < Q →
      ((moveMailStep Q)^[m] init) (z * (Q : ℤ) + (j : ℤ)) (.neg, .recv) = none := by
  intro m; induction m with
  | zero => intro z j _; simpa using hinit _
  | succ m' ihm =>
    intro z j h1; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    rw [aligned_edgeR_interior hQ z (by omega)]
    simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
    rw [show z * (Q : ℤ) + (j : ℤ) + 1 = z * (Q : ℤ) + ((j + 1 : ℕ) : ℤ) by omega]
    exact ihm z (j + 1) (by omega)

private lemma moveMail_neg_recv_none_late {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (m : ℕ) (z : ℤ) (j : ℕ), 2 * Q ≤ j + m → j < Q →
      ((moveMailStep Q)^[m] init) (z * (Q : ℤ) + (j : ℤ)) (.neg, .recv) = none := by
  intro m; induction m with
  | zero => intro z j h1 h2; omega
  | succ m' ihm =>
    intro z j h1 hj; rw [Function.iterate_succ_apply']
    dsimp only [moveMailStep]
    by_cases hjL : j + 1 = Q
    · have hje : j = Q - 1 := by omega
      subst hje; rw [aligned_edgeR_last hQ z]
      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      have hn : z * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (z + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
        zify [show 1 ≤ Q by omega]; ring
      rw [hn]; exact moveMail_neg_send_none_late hQ init m' (z + 1) 0 (by omega) hQ
    · rw [aligned_edgeR_interior hQ z (by omega)]
      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      rw [show z * (Q : ℤ) + (j : ℤ) + 1 = z * (Q : ℤ) + ((j + 1 : ℕ) : ℤ) by omega]
      exact ihm z (j + 1) (by omega) (by omega)

set_option maxHeartbeats 800000 in
/-- **One work-period (`U` ticks) exactness of `basicSimTrFin`:**
Works for any explicit computing workspace `sCpt` with `progP.length + 3 * Cap₂ + 1 ≤ sCpt < Q`
and `2 * Q + 1 + T_eval + 1 ≤ U`. -/
theorem basicSimFin_one_period {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U sCpt T_eval : ℕ}
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hSpace : progP.length + 3 * Cap₂ + 1 ≤ sCpt) (hSQ : sCpt < Q) (hU : 0 < U)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (ξ : ℤ → (Fin Cap₂ → StdSym))
    (hUniv_eval : ∀ y : ℤ,
      let inp := progP ++ stateToList (ξ (y - 1)) ++ stateToList (ξ y) ++ stateToList (ξ (y + 1))
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₂ = stateToList (Tr₂ (ξ (y - 1), ξ y, ξ (y + 1)))) :
    let hQ : 0 < Q := by omega
    let Tr₁ := basicSimTrFin Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) sCpt hSpace hSQ hU
    ∀ (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAlignedFin defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ)) U =
        basicSimEncFin defaultCpt hU (stepZ Tr₂ ξ y) i := by
  have hQ : 0 < Q := by omega
  intro _ Tr₁
  let bL : ℕ := progP.length + 1
  let bC : ℕ := bL + Cap₂
  let bR : ℕ := bC + Cap₂
  let bEnd : ℕ := bR + Cap₂
  let ξ₀ := encodeAlignedFin defaultCpt hQ hU ξ
  let η : ℤ → ℕ → BasicSimCellFin UCell Q U := evolveZ Tr₁ ξ₀
  have hη_succ : ∀ z t, η z (t + 1) = Tr₁ (η (z - 1) t, η z t, η (z + 1) t) :=
    fun z t => evolveZ_succ Tr₁ ξ₀ z t
  have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hdiv_eq : ∀ (z : ℤ) (j : ℕ), j < Q → (z * (Q : ℤ) + (j : ℤ)) / (Q : ℤ) = z := by
    intro z j hj
    have hmod : (z * (Q : ℤ) + (j : ℤ)) % (Q : ℤ) = (j : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hed := Int.emod_add_mul_ediv (z * (Q : ℤ) + (j : ℤ)) (Q : ℤ)
    rw [hmod] at hed; nlinarith
  have hz_split : ∀ z : ℤ,
      (z % (Q : ℤ)).toNat < Q ∧ z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
    intro z
    have h1 := Int.emod_nonneg z hQp.ne'
    have h2 := Int.emod_lt_of_pos z hQp
    have h3 := Int.emod_add_mul_ediv z (Q : ℤ)
    have h4 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
    exact ⟨by omega, by linarith⟩
  -- Step 0: `addr`, `age`, `info` invariant for `t < U`
  have haddr_age : ∀ t < U, ∀ (y : ℤ) (i : Fin Q),
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).addr = i ∧
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).age.1 = t ∧
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).info = (if h : i.1 < Cap₂ then ξ y ⟨i.1, h⟩ else .star) := by
    intro t ht; induction t with
    | zero =>
      intro y i; dsimp only [η, ξ₀]; rw [evolveZ_zero, encodeAlignedFin_at]; simp [basicSimEncFin]
    | succ n ih =>
      intro y i; have hC := ih (by omega) y i
      rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]; simp only [hC.2.1]
      have hmod : (n + 1) % U = n + 1 := Nat.mod_eq_of_lt ht
      by_cases h0 : n = 0
      · subst h0; simp [hC.1, hC.2.2, hmod]
      · by_cases h1 : n < 2 * Q
        · simp [h0, h1, hC.1, hC.2.2, hmod]
        · by_cases h2 : n = 2 * Q
          · subst h2; simp [show 2 * Q ≠ 0 by omega, hC.1, hC.2.2, hmod]
          · simp [h0, h1, h2, show n + 1 < U by omega, hC.1, hC.2.2, hmod]
  -- Step 1: Projected mail matches `moveMailStep` during `1 ≤ t ≤ 2 * Q`
  let mailInit : ℤ → MailIdx → MailPacket StdSym := fun x idx =>
    let j := (x % (Q : ℤ)).toNat
    let y := x / (Q : ℤ)
    if h : j < Cap₂ then
      match idx with
      | (.pos, .send)  => some (bL + j, ξ y ⟨j, h⟩)
      | (.neg, .send)  => some (bR + j, ξ y ⟨j, h⟩)
      | (.zero, .send) => some (bC + j, ξ y ⟨j, h⟩)
      | _ => none
    else none
  have hmail_at : ∀ k < 2 * Q, ∀ x : ℤ,
      (η x (1 + k)).toInf.mail = ((moveMailStep Q)^[k] mailInit) x := by
    intro k hk; induction k with
    | zero =>
      intro x
      obtain ⟨hi_lt, hx_d⟩ := hz_split x
      have h0_eq : η x 0 = basicSimEncFin defaultCpt hU (ξ (x / (Q : ℤ))) ⟨(x % (Q : ℤ)).toNat, hi_lt⟩ := by
        dsimp only [η, ξ₀]; rw [evolveZ_zero]
        conv_lhs => rw [hx_d]
        exact encodeAlignedFin_at defaultCpt hQ hU ξ (x / (Q : ℤ)) ⟨(x % (Q : ℤ)).toNat, hi_lt⟩
      rw [show 1 + 0 = 0 + 1 by omega, hη_succ]
      dsimp only [Tr₁, basicSimTrFin, BasicSimCellFin.toInf]
      rw [h0_eq]; simp only [basicSimEncFin, ↓reduceIte, Function.iterate_zero, id_eq]
      funext ⟨k', d'⟩; dsimp only [mailInit]
      cases k' <;> cases d' <;> by_cases hc : (x % (Q : ℤ)).toNat < Cap₂ <;> simp [hc, bL, bC, bR]
    | succ m ih =>
      intro x; have hih := ih (by omega)
      have haddr_any : ∀ z : ℤ, (η z (1 + m)).addr.1 = (z % (Q : ℤ)).toNat := by
        intro z; obtain ⟨hz_lt, hz_d⟩ := hz_split z
        have hza := (haddr_age (1 + m) (by omega) (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hz_lt⟩).1
        rw [← hz_d] at hza; exact congrArg Fin.val hza
      have hage_x : (η x (1 + m)).age.1 = 1 + m := by
        obtain ⟨hi_lt, hx_d⟩ := hz_split x
        have h1 := (haddr_age (1 + m) (by omega) (x / (Q : ℤ)) ⟨(x % (Q : ℤ)).toNat, hi_lt⟩).2.1
        rw [← hx_d] at h1; exact h1
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply', hη_succ]
      dsimp only [Tr₁, basicSimTrFin, BasicSimCellFin.toInf]
      simp only [hage_x, show ¬ (1 + m = 0) by omega, show 1 + m < 2 * Q by omega, ↓reduceIte]
      funext ⟨k', d'⟩; dsimp only [moveMailStep]
      rw [haddr_any x, haddr_any (x - 1), haddr_any (x + 1)]
      cases hpr : peerRepaired
          (edgeKindOf Q (-1) (x % (Q : ℤ)).toNat ((x - 1) % (Q : ℤ)).toNat)
          (edgeKindOf Q 1 (x % (Q : ℤ)).toNat ((x + 1) % (Q : ℤ)).toNat) k' d' with
      | none => rfl
      | some p =>
        rcases p with ⟨j, idx'⟩
        have hj_cases : j = -1 ∨ j = 1 := by
          cases he1 : edgeKindOf Q (-1) (x % (Q : ℤ)).toNat ((x - 1) % (Q : ℤ)).toNat <;>
          cases he2 : edgeKindOf Q 1 (x % (Q : ℤ)).toNat ((x + 1) % (Q : ℤ)).toNat <;>
          cases k' <;> cases d' <;>
          simp [peerRepaired, he1, he2, MailDir.sign, MailSense.sign] at hpr <;>
          rcases hpr with ⟨rfl, _⟩ <;> omega
        rcases hj_cases with rfl | rfl
        · simp only [↓reduceIte]; exact congrFun (hih (x - 1)) idx'
        · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]; exact congrFun (hih (x + 1)) idx'
  -- Helper linking `match newMail idx` on `Fin Q` with `match ((moveMailStep Q)^[n] mailInit) z idx`
  have hmatch_mail : ∀ (m : MailPacketFin Q StdSym) (ax : ℕ) (dflt : StdSym),
      (match m with | some (toA, v) => if toA.1 = ax then v else dflt | none => dflt) =
      (match m.map (fun p => (p.1.1, p.2)) with | some (toA, v) => if toA = ax then v else dflt | none => dflt) := by
    intro m ax dflt; cases m with | none => simp | some p => simp
  -- Step 2: `retL`, `retC`, `retR` at tick `2 * Q`
  have hretL_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (2 * Q)).retL = ξ (y - 1) r := by
    intro y r
    have hstep : ∀ t, 1 ≤ t → t ≤ 2 * Q →
        (t ≤ Q + bL → (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) t).retL = .star) ∧
        (Q + bL < t → (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) t).retL = ξ (y - 1) r) := by
      intro t ht1 ht2; induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0 : η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) 0 =
              basicSimEncFin defaultCpt hU (ξ y) ⟨bL + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]
            exact encodeAlignedFin_at defaultCpt hQ hU ξ y ⟨bL + r.1, by omega⟩
          rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]; rw [h0]; simp [basicSimEncFin]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bL + r.1, by omega⟩
          have hmn : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).toInf.mail (.pos, .recv) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ))) (.pos, .recv)
            simpa [Nat.add_comm] using this
          have hupd : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).retL =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | some (toA, v) => if toA = bL + r.1 then v else (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) n).retL
              | none => (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) n).retL := by
            rw [← hmn]; dsimp only [BasicSimCellFin.toInf]
            rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]
            simp only [hCn.1, hCn.2.1, hn0, show n < 2 * Q by omega, ↓reduceIte]
            exact hmatch_mail _ _ _
          rw [hupd]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) = some (toA, v) →
              toA = bL + r.1 → n = Q + bL ∧ v = ξ (y - 1) r := by
            intro toA v hm hto
            by_cases hlt : bL + r.1 < n
            · by_cases hle : n ≤ bL + r.1 + Q
              · rw [moveMail_pos_recv hQ mailInit n y (bL + r.1) hlt hle (by omega)] at hm
                dsimp only [mailInit] at hm
                rw [aligned_addr_eq hQ (y - 1) (by omega), hdiv_eq (y - 1) _ (by omega)] at hm
                by_cases hc : bL + r.1 + Q - n < Cap₂
                · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  refine ⟨by omega, ?_⟩; rw [← hm.2]; congr 1; apply Fin.ext; dsimp only; omega
                · simp only [hc, ↓reduceDIte] at hm; cases hm
              · rw [moveMail_pos_recv_none_late hQ mailInit n y (bL + r.1) (by omega) (by omega)] at hm; cases hm
            · rw [moveMail_pos_recv_none_early hQ mailInit (fun _ => by simp [mailInit]) n y (bL + r.1) (by omega) (by omega)] at hm
              cases hm
          by_cases hneq : n = Q + bL
          · subst hneq
            have harr : ((moveMailStep Q)^[Q + bL] mailInit)
                (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) = some (bL + r.1, ξ (y - 1) r) := by
              rw [moveMail_pos_recv hQ mailInit (Q + bL) y (bL + r.1) (by omega) (by omega) (by omega)]
              rw [show bL + r.1 + Q - (Q + bL) = r.1 by omega]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ (y - 1) (by omega), hdiv_eq (y - 1) r.1 (by omega)]
              simp [r.2]
            rw [harr]; exact ⟨fun h => by omega, fun _ => by simp⟩
          · cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
            | none => exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
            | some p =>
              rcases p with ⟨toA, v⟩
              by_cases hto : toA = bL + r.1
              · exact absurd (hval toA v hm hto).1 hneq
              · simp only [hto, ↓reduceIte]; exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
    exact (hstep (2 * Q) (by omega) (le_refl _)).2 (by omega)
  have hretC_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (2 * Q)).retC = ξ y r := by
    intro y r
    have hstep : ∀ t, 1 ≤ t → t ≤ 2 * Q →
        (t ≤ bC → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = .star) ∧
        (bC < t → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = ξ y r) := by
      intro t ht1 ht2; induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0 : η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) 0 =
              basicSimEncFin defaultCpt hU (ξ y) ⟨bC + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]
            exact encodeAlignedFin_at defaultCpt hQ hU ξ y ⟨bC + r.1, by omega⟩
          rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]; rw [h0]; simp [basicSimEncFin]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bC + r.1, by omega⟩
          have hmn : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (n + 1)).toInf.mail (.zero, .send) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ))) (.zero, .send)
            simpa [Nat.add_comm] using this
          have hupd : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (n + 1)).retC =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
              | some (toA, v) => if toA = bC + r.1 then v else (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC
              | none => (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC := by
            rw [← hmn]; dsimp only [BasicSimCellFin.toInf]
            rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]
            simp only [hCn.1, hCn.2.1, hn0, show n < 2 * Q by omega, ↓reduceIte]
            exact hmatch_mail _ _ _
          rw [hupd]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) = some (toA, v) →
              toA = bC + r.1 → n = bC ∧ v = ξ y r := by
            intro toA v hm hto
            by_cases hle : n ≤ bC + r.1
            · rw [moveMail_zero_send hQ mailInit n y (bC + r.1) hle (by omega)] at hm
              dsimp only [mailInit] at hm
              rw [aligned_addr_eq hQ y (by omega), hdiv_eq y _ (by omega)] at hm
              by_cases hc : bC + r.1 - n < Cap₂
              · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                refine ⟨by omega, ?_⟩; rw [← hm.2]; congr 1; apply Fin.ext; dsimp only; omega
              · simp only [hc, ↓reduceDIte] at hm; cases hm
            · rw [moveMail_zero_send_none_late hQ mailInit n y (bC + r.1) (by omega) (by omega)] at hm; cases hm
          by_cases hnbC : n = bC
          · subst hnbC
            have harr : ((moveMailStep Q)^[bC] mailInit)
                (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) = some (bC + r.1, ξ y r) := by
              rw [moveMail_zero_send hQ mailInit bC y (bC + r.1) (by omega) (by omega)]
              rw [show bC + r.1 - bC = r.1 by omega]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ y (by omega), hdiv_eq y r.1 (by omega)]; simp [r.2]
            rw [harr]; exact ⟨fun h => by omega, fun _ => by simp⟩
          · cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
            | none => exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
            | some p =>
              rcases p with ⟨toA, v⟩
              by_cases hto : toA = bC + r.1
              · exact absurd (hval toA v hm hto).1 hnbC
              · simp only [hto, ↓reduceIte]; exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
    exact (hstep (2 * Q) (by omega) (le_refl _)).2 (by omega)
  have hretR_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (2 * Q)).retR = ξ (y + 1) r := by
    intro y r
    have hstep : ∀ t, 1 ≤ t → t ≤ 2 * Q →
        (t ≤ Q - bR → (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) t).retR = .star) ∧
        (Q - bR < t → (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) t).retR = ξ (y + 1) r) := by
      intro t ht1 ht2; induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0 : η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) 0 =
              basicSimEncFin defaultCpt hU (ξ y) ⟨bR + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]
            exact encodeAlignedFin_at defaultCpt hQ hU ξ y ⟨bR + r.1, by omega⟩
          rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]; rw [h0]; simp [basicSimEncFin]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bR + r.1, by omega⟩
          have hmn : (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (n + 1)).toInf.mail (.neg, .recv) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ))) (.neg, .recv)
            simpa [Nat.add_comm] using this
          have hupd : (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (n + 1)).retR =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
              | some (toA, v) => if toA = bR + r.1 then v else (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR
              | none => (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR := by
            rw [← hmn]; dsimp only [BasicSimCellFin.toInf]
            rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]
            simp only [hCn.1, hCn.2.1, hn0, show n < 2 * Q by omega, ↓reduceIte]
            exact hmatch_mail _ _ _
          rw [hupd]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) = some (toA, v) →
              toA = bR + r.1 → n = Q - bR ∧ v = ξ (y + 1) r := by
            intro toA v hm hto
            by_cases h1 : Q ≤ bR + r.1 + n
            · by_cases h2 : bR + r.1 + n < 2 * Q
              · rw [moveMail_neg_recv hQ mailInit n y (bR + r.1) h1 h2 (by omega)] at hm
                dsimp only [mailInit] at hm
                rw [aligned_addr_eq hQ (y + 1) (by omega), hdiv_eq (y + 1) _ (by omega)] at hm
                by_cases hc : bR + r.1 + n - Q < Cap₂
                · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  refine ⟨by omega, ?_⟩; rw [← hm.2]; congr 1; apply Fin.ext; dsimp only; omega
                · simp only [hc, ↓reduceDIte] at hm; cases hm
              · rw [moveMail_neg_recv_none_late hQ mailInit n y (bR + r.1) (by omega) (by omega)] at hm; cases hm
            · rw [moveMail_neg_recv_none_early hQ mailInit (fun _ => by simp [mailInit]) n y (bR + r.1) (by omega)] at hm
              cases hm
          by_cases hnbR : n = Q - bR
          · subst hnbR
            have harr : ((moveMailStep Q)^[Q - bR] mailInit)
                (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) = some (bR + r.1, ξ (y + 1) r) := by
              rw [moveMail_neg_recv hQ mailInit (Q - bR) y (bR + r.1) (by omega) (by omega) (by omega)]
              rw [show bR + r.1 + (Q - bR) - Q = r.1 by omega]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ (y + 1) (by omega), hdiv_eq (y + 1) r.1 (by omega)]; simp [r.2]
            rw [harr]; exact ⟨fun h => by omega, fun _ => by simp⟩
          · cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
            | none => exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
            | some p =>
              rcases p with ⟨toA, v⟩
              by_cases hto : toA = bR + r.1
              · exact absurd (hval toA v hm hto).1 hnbR
              · simp only [hto, ↓reduceIte]; exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
    exact (hstep (2 * Q) (by omega) (le_refl _)).2 (by omega)
  -- Step 3: At tick `2 * Q + 1`, `Cpt` on `[y * Q, y * Q + sCpt]` equals `Univ.compInit (inpOf y) sCpt`!
  let inpOf (y : ℤ) : List StdSym :=
    progP ++ stateToList (ξ (y - 1)) ++ stateToList (ξ y) ++ stateToList (ξ (y + 1))
  have hcpt_init : ∀ (y : ℤ) (a : ℕ), a ≤ sCpt →
      (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1)).cpt = Univ.compInit (inpOf y) sCpt (a : ℤ) := by
    intro y a ha
    have hC := haddr_age (2 * Q) (by omega) y ⟨a, by omega⟩
    rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]
    simp only [hC.1, hC.2.1, show ¬ (2 * Q = 0) by omega, show ¬ (2 * Q < 2 * Q) by omega, ↓reduceIte]
    unfold ComputingMedium.compInit
    by_cases hwall : a = 0 ∨ a = sCpt
    · have hwallZ : (a : ℤ) = 0 ∨ (a : ℤ) = (sCpt : ℤ) := by omega
      simp only [hwall, hwallZ, ↓reduceIte]
    · have hwallZ : ¬ ((a : ℤ) = 0 ∨ (a : ℤ) = (sCpt : ℤ)) := by omega
      have h1 : 1 ≤ (a : ℤ) ∧ (a : ℤ) < (sCpt : ℤ) := by omega
      simp only [hwall, hwallZ, h1, and_self, ↓reduceIte, show ((a : ℤ) - 1).toNat = a - 1 by omega]
      by_cases hP : a < bL
      · have h1a : 1 ≤ a ∧ a < progP.length + 1 := ⟨by omega, hP⟩
        simp only [h1a, and_self, ↓reduceIte]; congr 1
        simp only [inpOf, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_left (by omega : a - 1 < progP.length)]
      · by_cases hL : a < bC
        · have hbLa : progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂ := ⟨by omega, hL⟩
          simp only [show ¬ (1 ≤ a ∧ a < progP.length + 1) by omega, hbLa, ↓reduceIte]
          have hret := hretL_2Q y ⟨a - bL, by omega⟩
          rw [show bL + (a - bL) = a by omega] at hret; rw [hret]
          simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
          rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
              List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
          simp [show a - 1 - progP.length < Cap₂ by omega]
          apply congrArg Univ.initCell; apply congrArg (ξ (y - 1)); apply Fin.ext; dsimp only [bL]; omega
        · by_cases hC' : a < bR
          · have hbCa : progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ := ⟨by omega, hC'⟩
            simp only [show ¬ (1 ≤ a ∧ a < progP.length + 1) by omega,
                       show ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) by omega, hbCa, ↓reduceIte]
            have hret := hretC_2Q y ⟨a - bC, by omega⟩
            rw [show bC + (a - bC) = a by omega] at hret; rw [hret]
            simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
            simp [show a - 1 - progP.length - Cap₂ < Cap₂ by omega]
            apply congrArg Univ.initCell; apply congrArg (ξ y); apply Fin.ext; dsimp only [bC, bL]; omega
          · by_cases hR : a < bEnd
            · have hbRa : progP.length + 1 + Cap₂ + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ + Cap₂ := ⟨by omega, hR⟩
              simp only [show ¬ (1 ≤ a ∧ a < progP.length + 1) by omega,
                         show ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) by omega,
                         show ¬ (progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂) by omega,
                         hbRa, ↓reduceIte]
              have hret := hretR_2Q y ⟨a - bR, by omega⟩
              rw [show bR + (a - bR) = a by omega] at hret; rw [hret]
              simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
              rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
                  List.getElem?_append_right (by simp; omega),
                  List.getElem?_append_right (by simp; omega), List.getElem?_ofFn]
              simp [show a - 1 - progP.length - Cap₂ - Cap₂ < Cap₂ by omega]
              apply congrArg Univ.initCell; apply congrArg (ξ (y + 1)); apply Fin.ext; dsimp only [bR, bC, bL]; omega
            · -- Trailing blank space `[bEnd, sCpt)`: `inpOf y` is out of bounds, so `getD` = `.star` and `initCell .star = allStar`!
              simp only [show ¬ (1 ≤ a ∧ a < progP.length + 1) by omega,
                         show ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) by omega,
                         show ¬ (progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂) by omega,
                         show ¬ (progP.length + 1 + Cap₂ + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ + Cap₂) by omega,
                         ↓reduceIte]
              have hlen : (inpOf y).length ≤ a - 1 := by
                simp only [inpOf, stateToList, List.length_append, List.length_ofFn]; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
              exact Univ.initCell_star.symm
  -- Step 4: During `Interpret` (`2 * Q + 1 + k < U`), `Cpt` evolves as `Univ.compTraj (inpOf y) sCpt`!
  have hcpt_evolve : ∀ k, 2 * Q + 1 + k < U → ∀ (y : ℤ) (a : ℕ), a ≤ sCpt →
      (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1 + k)).cpt = Univ.compTraj (inpOf y) sCpt (a : ℤ) k := by
    intro k hk; induction k with
    | zero => intro y a ha; simpa [ComputingMedium.compTraj] using hcpt_init y a ha
    | succ m ih =>
      intro y a ha; have hih := ih (by omega)
      have hCa := haddr_age (2 * Q + 1 + m) (by omega) y ⟨a, by omega⟩
      rw [show 2 * Q + 1 + (m + 1) = (2 * Q + 1 + m) + 1 by omega, hη_succ]
      dsimp only [Tr₁, basicSimTrFin]
      simp only [hCa.2.1, show ¬ (2 * Q + 1 + m = 0) by omega,
        show ¬ (2 * Q + 1 + m < 2 * Q) by omega, show ¬ (2 * Q + 1 + m = 2 * Q) by omega,
        show 2 * Q + 1 + m + 1 < U by omega, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0; rw [hih y 0 (by omega)]; simp only [Nat.cast_zero]
        rw [Univ.compTraj_wall_left, Univ.quiescent_hash _ (by simp)]
        exact (Univ.compTraj_wall_left (inpOf y) sCpt (m + 1)).symm
      · by_cases haS : a = sCpt
        · rw [haS, hih y sCpt (le_refl _)]
          rw [Univ.compTraj_wall_right, Univ.quiescent_hash _ (by simp)]
          exact (Univ.compTraj_wall_right (inpOf y) sCpt (m + 1)).symm
        · have hL : (η (y * (Q : ℤ) + (a : ℤ) - 1) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt ((a : ℤ) - 1) m := by
            rw [show y * (Q : ℤ) + (a : ℤ) - 1 = y * (Q : ℤ) + ((a - 1 : ℕ) : ℤ) by omega,
                show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega]; exact hih y (a - 1) (by omega)
          have hR : (η (y * (Q : ℤ) + (a : ℤ) + 1) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt ((a : ℤ) + 1) m := by
            rw [show y * (Q : ℤ) + (a : ℤ) + 1 = y * (Q : ℤ) + ((a + 1 : ℕ) : ℤ) by omega,
                show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by omega]; exact hih y (a + 1) (by omega)
          rw [hL, hih y a ha, hR]
          exact (evolveZ_succ Univ.Tr (Univ.compInit (inpOf y) sCpt) (a : ℤ) m).symm
  -- Step 5: At tick `U` (`Update` from `U - 1`), `Info[0..Cap₂)` becomes `Tr₂(ξ(y-1), ξ(y), ξ(y+1))`!
  intro y i
  have hC_last := haddr_age (U - 1) (by omega) y i
  change η (y * (Q : ℤ) + (i.1 : ℤ)) U = basicSimEncFin defaultCpt hU (stepZ Tr₂ ξ y) i
  conv_lhs => rw [show U = (U - 1) + 1 by omega]
  rw [hη_succ]; dsimp only [Tr₁, basicSimTrFin]
  simp only [hC_last.1, hC_last.2.1, show ¬ (U - 1 = 0) by omega,
    show ¬ (U - 1 < 2 * Q) by omega, show ¬ (U - 1 = 2 * Q) by omega,
    show ¬ (U - 1 + 1 < U) by omega, ↓reduceIte]
  unfold basicSimEncFin; congr 1
  by_cases hi : i.1 < Cap₂
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hR_cpt : (η (y * (Q : ℤ) + (i.1 : ℤ) + 1) (U - 1)).cpt =
        Univ.compTraj (inpOf y) sCpt (((i.1 + 1 : ℕ) : ℤ)) (U - 1 - (2 * Q + 1)) := by
      conv_lhs =>
        rw [show y * (Q : ℤ) + (i.1 : ℤ) + 1 = y * (Q : ℤ) + ((i.1 + 1 : ℕ) : ℤ) by omega,
            show U - 1 = 2 * Q + 1 + (U - 1 - (2 * Q + 1)) by omega]
      exact hcpt_evolve (U - 1 - (2 * Q + 1)) (by omega) y (i.1 + 1) (by omega)
    rw [hR_cpt]
    obtain ⟨w', hw'_res, hw'_take⟩ := hUniv_eval y
    have hst := Univ.compResult_stable hw'_res (show T_eval ≤ U - 1 - (2 * Q + 1) by omega)
    rw [ComputingMedium.compResult_eq_some_iff] at hst
    have h1 : (w'.take Cap₂)[i.1]? = w'[i.1]? := List.getElem?_take_of_lt hi
    rw [hw'_take, stateToList, List.getElem?_ofFn, hst.2, List.getElem?_ofFn] at h1
    have hi_s : i.1 < sCpt - 1 := by omega
    simp only [hi, hi_s, ↓reduceDIte, Option.some.injEq] at h1
    rw [show ((i.1 + 1 : ℕ) : ℤ) = ((i.1 : ℤ) + 1) by omega]
    exact h1.symm
  · simp [hi]

/-- Iterated `n`-step block simulation for `basicSimTrFin`. -/
theorem basicSimFin_sim {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U sCpt T_eval : ℕ}
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hSpace : progP.length + 3 * Cap₂ + 1 ≤ sCpt) (hSQ : sCpt < Q) (hU : 0 < U)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (hUniv_eval : ∀ (rL rC rR : Fin Cap₂ → StdSym),
      let inp := progP ++ stateToList rL ++ stateToList rC ++ stateToList rR
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₂ = stateToList (Tr₂ (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₂ → StdSym)) :
    let hQ : 0 < Q := by omega
    let Tr₁ := basicSimTrFin Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) sCpt hSpace hSQ hU
    ∀ (n : ℕ) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAlignedFin defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        basicSimEncFin defaultCpt hU (evolveZ Tr₂ ξ y n) i := by
  have hQ : 0 < Q := by omega
  intro _ Tr₁ n
  induction n with
  | zero => intro y i; simp [encodeAlignedFin_at]
  | succ m ih =>
    intro y i
    have hev_add : ∀ (η₀ : ℤ → BasicSimCellFin UCell Q U) (x : ℤ) (a b : ℕ),
        evolveZ Tr₁ η₀ x (a + b) = evolveZ Tr₁ (fun z => evolveZ Tr₁ η₀ z a) x b := by
      intro η₀ x a b; unfold evolveZ; rw [Nat.add_comm, Function.iterate_add_apply]
    rw [show (m + 1) * U = m * U + U by ring, hev_add]
    have hmid : (fun z => evolveZ Tr₁ (encodeAlignedFin defaultCpt hQ hU ξ) z (m * U)) =
        encodeAlignedFin defaultCpt hQ hU (fun w => evolveZ Tr₂ ξ w m) := by
      funext z
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have h1 := Int.emod_nonneg z hQp.ne'
      have h2 := Int.emod_lt_of_pos z hQp
      have hzi : (z % (Q : ℤ)).toNat < Q := by omega
      have hzd : z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have h3 := Int.emod_add_mul_ediv z (Q : ℤ)
        have h4 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      conv_lhs => rw [hzd]
      rw [ih (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hzi⟩]
      conv_rhs => rw [hzd]
      exact (encodeAlignedFin_at defaultCpt hQ hU (fun w => evolveZ Tr₂ ξ w m) (z / (Q : ℤ))
        ⟨(z % (Q : ℤ)).toNat, hzi⟩).symm
    rw [hmid]
    have hone := basicSimFin_one_period Univ defaultCpt progP Tr₂ hSpace hSQ hU hTime
      (fun w => evolveZ Tr₂ ξ w m) (fun z => hUniv_eval _ _ _) y i
    rw [show stepZ Tr₂ (fun w => evolveZ Tr₂ ξ w m) y = evolveZ Tr₂ ξ y (m + 1) from
      (evolveZ_succ Tr₂ ξ y m).symm] at hone
    exact hone

/-! ### Part 4: Genuinely Non-Vacuous Self-Simulation (`theorem_9_3_self_sim_nonvacuous`) -/

/-- **Theorem 9.3, Part 2 (Non-Vacuous Self-Simulation on `BasicSimCellFin`):**
With genuine finite-alphabet cells `BasicSimCellFin UCell Q U` and parameters satisfying
`Cond9_20 8 22 (Nat.clog 2 (Fintype.card UCell))` (guaranteed to exist by
`exists_selfSimFin_params`), the constructive binary codec `encodeFin` / `decodeFin`
embeds `BasicSimCellFin UCell Q U` into `Fin Cap₁ → StdSym` with **no assumed equivalence**.
Whenever `progP₀` computes the lifted transition function `Tr₁' = liftTr hpos Tr₁` on `Univ`
within workspace `sCpt < Q` and time `T_eval` (`2 * Q + T_eval + 2 ≤ U`), `CA(Tr₁')` is an
exact `(Q, U)`-block simulation of **itself**! -/
theorem theorem_9_3_self_sim_nonvacuous {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP₀ : List StdSym) {Cap₁ Q U sCpt T_eval : ℕ}
    (hSpace : progP₀.length + 3 * Cap₁ + 1 ≤ sCpt) (hSQ : sCpt < Q) (hU : 0 < U)
    (hQU : Q ≤ U) (hUC : 0 < Fintype.card UCell)
    (hCap : 8 * Nat.clog 2 U + Nat.clog 2 (Fintype.card UCell) + 22 ≤ Cap₁)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (hMyRules :
      let hpos : 0 < Fintype.card (BasicSimCellFin UCell Q U) :=
        card_basicSimCellFin_pos UCell (by omega) hU hUC
      let Tr₁ := basicSimTrFin Univ defaultCpt progP₀ (Cap₂ := Cap₁) (Q := Q) sCpt hSpace hSQ hU
      let Tr₁' : DetTr (Fin Cap₁ → StdSym) := liftTr hpos Tr₁
      ∀ (rL rC rR : Fin Cap₁ → StdSym),
        let inp := progP₀ ++ stateToList rL ++ stateToList rC ++ stateToList rR
        ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
              w'.take Cap₁ = stateToList (Tr₁' (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₁ → StdSym)) :
    let hQ : 0 < Q := by omega
    let hpos : 0 < Fintype.card (BasicSimCellFin UCell Q U) :=
      card_basicSimCellFin_pos UCell hQ hU hUC
    let Tr₁ := basicSimTrFin Univ defaultCpt progP₀ (Cap₂ := Cap₁) (Q := Q) sCpt hSpace hSQ hU
    let Tr₁' : DetTr (Fin Cap₁ → StdSym) := liftTr hpos Tr₁
    let encSelf (ζ : ℤ → (Fin Cap₁ → StdSym)) : ℤ → (Fin Cap₁ → StdSym) :=
      fun x => encodeFin (Cap := Cap₁) (encodeAlignedFin defaultCpt hQ hU ζ x)
    ∀ (n : ℕ) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁' (encSelf ξ) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        encodeFin (Cap := Cap₁) (basicSimEncFin defaultCpt hU (evolveZ Tr₁' ξ y n) i) := by
  have hQ : 0 < Q := by omega
  have hpos : 0 < Fintype.card (BasicSimCellFin UCell Q U) :=
    card_basicSimCellFin_pos UCell hQ hU hUC
  have hCard : Fintype.card (BasicSimCellFin UCell Q U) ≤ 2 ^ Cap₁ :=
    card_basicSimCellFin_le_two_pow UCell hQ hQU hCap
  intro _ _ Tr₁ Tr₁' encSelf n y i
  rw [evolveZ_liftTr hpos hCard Tr₁ (encodeAlignedFin defaultCpt hQ hU ξ)]
  congr 1
  exact basicSimFin_sim Univ defaultCpt progP₀ Tr₁' hSpace hSQ hU hTime hMyRules ξ n y i

/-! ### Part 5: Concrete `evalTrMedium` & Discharging `hUniv_eval` via Theorem 9.1 -/

/-- Cell state for the finite-alphabet 1D computing medium `evalTrMedium` that gathers a
length-`3 * Cap₂` input `rL ⊔ rC ⊔ rR` in a rightward sweep, evaluates `Tr₂ (rL, rC, rR)`,
broadcasts the result leftward, and writes `Tr₂ (rL, rC, rR)` on `[1, Cap₂]` (and `.zero`
on `[Cap₂ + 1, 3 * Cap₂]`). -/
structure EvalCell (Cap₂ : ℕ) where
  inp : StdSym
  out : StdSym
  pos : Option (Fin (3 * Cap₂))
  acc : Option (Fin (3 * Cap₂) → StdSym)
  res : Option (Fin Cap₂ → StdSym)
  deriving DecidableEq

def evalCellEquiv (Cap₂ : ℕ) :
    EvalCell Cap₂ ≃
      StdSym × StdSym × Option (Fin (3 * Cap₂)) ×
        Option (Fin (3 * Cap₂) → StdSym) × Option (Fin Cap₂ → StdSym) where
  toFun c := (c.inp, c.out, c.pos, c.acc, c.res)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

instance instFintypeEvalCell (Cap₂ : ℕ) : Fintype (EvalCell Cap₂) :=
  Fintype.ofEquiv _ (evalCellEquiv Cap₂).symm

/-- Split a length-`3 * Cap₂` symbol vector into its `(left, center, right)` length-`Cap₂` slices. -/
def splitTriple {Cap₂ : ℕ} (f : Fin (3 * Cap₂) → StdSym) :
    (Fin Cap₂ → StdSym) × (Fin Cap₂ → StdSym) × (Fin Cap₂ → StdSym) :=
  (fun i => f ⟨i.1, by omega⟩,
   fun i => f ⟨Cap₂ + i.1, by omega⟩,
   fun i => f ⟨2 * Cap₂ + i.1, by omega⟩)

/-- Local transition function of `evalTrMedium`. -/
def evalTrStep {Cap₂ : ℕ} (hCap₂ : 1 ≤ Cap₂) (Tr₂ : DetTr (Fin Cap₂ → StdSym)) :
    DetTr (EvalCell Cap₂) :=
  fun (rL, rC, rR) =>
    if rC.inp = .hash then rC
    else
      let (pos', acc') : Option (Fin (3 * Cap₂)) × Option (Fin (3 * Cap₂) → StdSym) :=
        if rC.pos.isSome then (rC.pos, rC.acc)
        else if rL.inp = .hash then
          (some ⟨0, by omega⟩, some (Function.update (fun _ => .star) ⟨0, by omega⟩ rC.inp))
        else
          match rL.pos, rL.acc with
          | some p, some a =>
            if h : p.1 + 1 < 3 * Cap₂ then
              (some ⟨p.1 + 1, h⟩, some (Function.update a ⟨p.1 + 1, h⟩ rC.inp))
            else (none, none)
          | _, _ => (none, none)
      let res' : Option (Fin Cap₂ → StdSym) :=
        if rC.res.isSome then rC.res
        else
          match rC.pos, rC.acc with
          | some p, some a =>
            if p.1 + 1 = 3 * Cap₂ then some (Tr₂ (splitTriple a))
            else rR.res
          | _, _ => rR.res
      let outW : Option StdSym :=
        match rC.pos, rC.res with
        | some p, some v =>
          if h : p.1 < Cap₂ then some (v ⟨p.1, h⟩) else some .zero
        | _, _ => none
      { inp := rC.inp
        out := TapeMachine.applyOut rC.out outW
        pos := pos'
        acc := acc'
        res := res' }

/-- Concrete finite-alphabet `ComputingMedium` computing `Tr₂ (rL, rC, rR)` from
`stateToList rL ++ stateToList rC ++ stateToList rR` in space `3 * Cap₂ + 1` and time `6 * Cap₂ + 1`. -/
def evalTrMedium {Cap₂ : ℕ} (hCap₂ : 1 ≤ Cap₂) (Tr₂ : DetTr (Fin Cap₂ → StdSym)) :
    ComputingMedium (EvalCell Cap₂) where
  Tr := evalTrStep hCap₂ Tr₂
  input := EvalCell.inp
  output := EvalCell.out
  allStar := ⟨.star, .star, none, none, none⟩
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨_, rC, _⟩ => by dsimp only [evalTrStep]; split_ifs <;> rfl
  output_mono := fun ⟨_, rC, _⟩ => by
    dsimp only [evalTrStep]
    by_cases h : rC.inp = .hash
    · simp [h, StdSym.specLe_refl]
    · simp [h, TapeMachine.applyOut_specLe]
  quiescent_hash := fun ⟨_, rC, _⟩ h => by dsimp at h ⊢; simp [evalTrStep, h]
  quiescent_star := by simp [evalTrStep, TapeMachine.applyOut]
  initCell := fun a => ⟨a, .star, none, none, none⟩
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

/-- Exactness of `evalTrMedium`: for any `*`-free `Tr₂` and any `(rL, rC, rR)`,
`evalTrMedium` halts in space `3 * Cap₂ + 1` and time `6 * Cap₂ + 1` with `Tr₂ (rL, rC, rR)`
on the first `Cap₂` output cells. -/
theorem evalTrMedium_correct {Cap₂ : ℕ} (hCap₂ : 1 ≤ Cap₂)
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hTr₂_ne : ∀ a b c i, Tr₂ (a, b, c) i ≠ .star)
    (rL rC rR : Fin Cap₂ → StdSym)
    (hL_nh : ∀ i, rL i ≠ .hash) (hC_nh : ∀ i, rC i ≠ .hash) (hR_nh : ∀ i, rR i ≠ .hash) :
    let X := stateToList rL ++ stateToList rC ++ stateToList rR
    let M := evalTrMedium hCap₂ Tr₂
    let w := List.ofFn fun i : Fin (3 * Cap₂) =>
      if h : i.1 < Cap₂ then Tr₂ (rL, rC, rR) ⟨i.1, h⟩ else .zero
    M.compResult X (3 * Cap₂ + 1) (6 * Cap₂ + 1) = some w ∧
    w.take Cap₂ = stateToList (Tr₂ (rL, rC, rR)) := by
  intro X M w
  let s := 3 * Cap₂ + 1
  let η := M.compTraj X s
  have hX_get : ∀ j : Fin (3 * Cap₂),
      X.getD j.1 .star =
        if h1 : j.1 < Cap₂ then rL ⟨j.1, h1⟩
        else if h2 : j.1 < 2 * Cap₂ then rC ⟨j.1 - Cap₂, by omega⟩
        else rR ⟨j.1 - 2 * Cap₂, by omega⟩ := by
    intro j
    simp only [X, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
    by_cases h1 : j.1 < Cap₂
    · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_ofFn]; simp [h1]
    · by_cases h2 : j.1 < 2 * Cap₂
      · rw [List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
        simp [h1, h2, show j.1 - Cap₂ < Cap₂ by omega]
      · rw [List.getElem?_append_right (by simp; omega),
            List.getElem?_append_right (by simp; omega), List.getElem?_ofFn]
        simp [h1, h2, show j.1 - Cap₂ - Cap₂ = j.1 - 2 * Cap₂ by omega,
              show j.1 - 2 * Cap₂ < Cap₂ by omega]
  have hX_nh : ∀ j : Fin (3 * Cap₂), X.getD j.1 .star ≠ .hash := by
    intro j; rw [hX_get j]; split_ifs with h1 h2
    · exact hL_nh _
    · exact hC_nh _
    · exact hR_nh _
  have hsplit_full : splitTriple (fun j : Fin (3 * Cap₂) => X.getD j.1 .star) = (rL, rC, rR) := by
    unfold splitTriple
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · dsimp only; rw [hX_get ⟨i.1, by omega⟩]; simp [i.2]
    · dsimp only; rw [hX_get ⟨Cap₂ + i.1, by omega⟩]
      simp [show ¬ (Cap₂ + i.1 < Cap₂) by omega, show Cap₂ + i.1 < 2 * Cap₂ by omega]
    · dsimp only; rw [hX_get ⟨2 * Cap₂ + i.1, by omega⟩]
      simp [show ¬ (2 * Cap₂ + i.1 < Cap₂) by omega, show ¬ (2 * Cap₂ + i.1 < 2 * Cap₂) by omega]
  have hinp_eq : ∀ t x, 1 ≤ x → x ≤ 3 * Cap₂ →
      (η (x : ℤ) t).inp = X.getD (x - 1) .star ∧ (η (x : ℤ) t).inp ≠ .hash := by
    intro t x hx1 hx2
    have heq : (η (x : ℤ) t).inp = M.input (M.compInit X s (x : ℤ)) :=
      M.evolve_input_preserved (M.compInit X s) (x : ℤ) t
    rw [heq, M.compInit_interior X (by omega : (1 : ℤ) ≤ (x : ℤ)) (by omega : (x : ℤ) < (s : ℤ)),
        M.initCell_input, show ((x : ℤ) - 1).toNat = x - 1 by omega]
    exact ⟨rfl, hX_nh ⟨x - 1, by omega⟩⟩
  have hwallL : ∀ t, (η 0 t).inp = .hash := fun t =>
    congrArg EvalCell.inp (M.compTraj_wall_left X s t)
  have hwallR : ∀ t, (η (s : ℤ) t).res = none := fun t => by
    have h := M.compTraj_wall_right X s t
    change (η (s : ℤ) t) = M.hashCell at h
    rw [h]; rfl
  -- Phase 1: exact `(pos, acc)` invariant for all `(t, x)` with `1 ≤ x ≤ 3 * Cap₂`
  let accPrefix (x : ℕ) : Fin (3 * Cap₂) → StdSym :=
    fun j => if j.1 < x then X.getD j.1 .star else .star
  have hphase1 : ∀ (t x : ℕ) (_ : 1 ≤ x) (hx2 : x ≤ 3 * Cap₂),
      (η (x : ℤ) t).pos = (if x ≤ t then some ⟨x - 1, by omega⟩ else none) ∧
      (η (x : ℤ) t).acc = (if x ≤ t then some (accPrefix x) else none) := by
    intro t; induction t with
    | zero =>
      intro x hx1 hx2
      have h0 : η (x : ℤ) 0 = M.initCell (X.getD (x - 1) .star) := by
        dsimp only [η, ComputingMedium.compTraj]
        rw [evolveZ_zero, M.compInit_interior X (by omega) (by dsimp [s]; omega), show ((x : ℤ) - 1).toNat = x - 1 by omega]
      rw [h0]; simp [M, evalTrMedium, show ¬ (x ≤ 0) by omega]
    | succ n ih =>
      intro x hx1 hx2
      have hstep : η (x : ℤ) (n + 1) = evalTrStep hCap₂ Tr₂ (η ((x : ℤ) - 1) n, η (x : ℤ) n, η ((x : ℤ) + 1) n) :=
        evolveZ_succ M.Tr (M.compInit X s) (x : ℤ) n
      rw [hstep]; dsimp only [evalTrStep]
      have hinpC := hinp_eq n x hx1 hx2
      simp only [hinpC.2, ↓reduceIte]
      have hC := ih x hx1 hx2
      rw [hC.1, hC.2]
      by_cases hxn : x ≤ n
      · simp only [hxn, show x ≤ n + 1 by omega, ↓reduceIte, Option.isSome_some, and_self]
      · simp only [hxn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
        by_cases hx1' : x = 1
        · subst hx1'
          rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega, hwallL n]
          simp only [↓reduceIte, show 1 ≤ n + 1 by omega, true_and, Option.some.injEq]
          funext j; simp only [Function.update, accPrefix, hinpC.1]
          by_cases hj : j.1 = 0
          · have hje : j = ⟨0, by omega⟩ := Fin.ext hj
            simp [hje]
          · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
            simp [hne, show ¬ (j.1 < 1) by omega]
        · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
          rw [hcast]
          have hinpL := hinp_eq n (x - 1) (by omega) (by omega)
          have hL := ih (x - 1) (by omega) (by omega)
          simp only [hinpL.2, ↓reduceIte, hL.1, hL.2]
          by_cases hxn1 : x - 1 ≤ n
          · simp only [hxn1, ↓reduceIte, show x - 1 - 1 + 1 < 3 * Cap₂ by omega,
                       ↓reduceDIte, show x ≤ n + 1 by omega]
            constructor
            · congr 1; apply Fin.ext; dsimp only; omega
            · congr 1; funext j; simp only [Function.update, accPrefix, hinpC.1]
              by_cases hj : j.1 = x - 1
              · have hje : j = ⟨x - 1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                simp [hje, show x - 1 - 1 + 1 = x - 1 by omega, show x - 1 < x by omega]
              · have hne : j ≠ ⟨x - 1 - 1 + 1, by omega⟩ := fun h => hj (by have := congrArg Fin.val h; dsimp only at this; omega)
                simp only [hne, ↓reduceDIte]
                by_cases hlt : j.1 < x - 1
                · simp [hlt, show j.1 < x by omega]
                · simp [hlt, show ¬ (j.1 < x) by omega]
          · simp [hxn1, show ¬ (x ≤ n + 1) by omega]
  -- Phase 2: exact `res` invariant for all `(t, x)` with `1 ≤ x ≤ 3 * Cap₂`
  let vRes := Tr₂ (rL, rC, rR)
  have hphase2 : ∀ t x, 1 ≤ x → x ≤ 3 * Cap₂ →
      (η (x : ℤ) t).res = if 6 * Cap₂ + 1 - x ≤ t then some vRes else none := by
    intro t; induction t with
    | zero =>
      intro x hx1 hx2
      have h0 : η (x : ℤ) 0 = M.initCell (X.getD (x - 1) .star) := by
        dsimp only [η, ComputingMedium.compTraj]
        rw [evolveZ_zero, M.compInit_interior X (by omega) (by dsimp [s]; omega), show ((x : ℤ) - 1).toNat = x - 1 by omega]
      rw [h0]; simp [M, evalTrMedium, show ¬ (6 * Cap₂ + 1 - x ≤ 0) by omega]
    | succ n ih =>
      intro x hx1 hx2
      have hstep : η (x : ℤ) (n + 1) = evalTrStep hCap₂ Tr₂ (η ((x : ℤ) - 1) n, η (x : ℤ) n, η ((x : ℤ) + 1) n) :=
        evolveZ_succ M.Tr (M.compInit X s) (x : ℤ) n
      rw [hstep]; dsimp only [evalTrStep]
      have hinpC := hinp_eq n x hx1 hx2
      simp only [hinpC.2, ↓reduceIte]
      have hC2 := ih x hx1 hx2
      by_cases hdone : 6 * Cap₂ + 1 - x ≤ n
      · simp only [hC2, hdone, show 6 * Cap₂ + 1 - x ≤ n + 1 by omega, ↓reduceIte, Option.isSome_some]
      · simp only [hC2, hdone, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
        have hC1 := hphase1 n x hx1 hx2
        rw [hC1.1, hC1.2]
        by_cases hxM : x = 3 * Cap₂
        · subst hxM
          have hR_w : (η (((3 * Cap₂ : ℕ) : ℤ) + 1) n).res = none := by
            rw [show ((3 * Cap₂ : ℕ) : ℤ) + 1 = (s : ℤ) by dsimp [s]]; exact hwallR n
          by_cases h3n : 3 * Cap₂ ≤ n
          · simp only [h3n, ↓reduceIte, show 3 * Cap₂ - 1 + 1 = 3 * Cap₂ by omega,
                       show 6 * Cap₂ + 1 - 3 * Cap₂ ≤ n + 1 by omega]
            have hfull : accPrefix (3 * Cap₂) = fun j : Fin (3 * Cap₂) => X.getD j.1 .star := by
              funext j; simp [accPrefix, j.2]
            rw [hfull, hsplit_full]
          · simp only [h3n, ↓reduceIte, show ¬ (6 * Cap₂ + 1 - 3 * Cap₂ ≤ n + 1) by omega]
            exact hR_w
        · have hR_eq : (η ((x : ℤ) + 1) n).res = if 6 * Cap₂ + 1 - (x + 1) ≤ n then some vRes else none := by
            rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by omega]; exact ih (x + 1) (by omega) (by omega)
          have hneM : x - 1 + 1 ≠ 3 * Cap₂ := by omega
          by_cases hxn : x ≤ n
          · simp only [hxn, ↓reduceIte, hneM, hR_eq]
            by_cases hR : 6 * Cap₂ + 1 - (x + 1) ≤ n
            · simp only [hR, show 6 * Cap₂ + 1 - x ≤ n + 1 by omega, ↓reduceIte]
            · simp only [hR, show ¬ (6 * Cap₂ + 1 - x ≤ n + 1) by omega, ↓reduceIte]
          · simp only [hxn, ↓reduceIte, hR_eq,
                       show ¬ (6 * Cap₂ + 1 - (x + 1) ≤ n) by omega,
                       show ¬ (6 * Cap₂ + 1 - x ≤ n + 1) by omega, ↓reduceIte]
  -- Phase 3: `out` is always `.star` or `target x`, and equals `target x` at `t = 6 * Cap₂ + 1`!
  let target (x : ℕ) : StdSym := if h : x - 1 < Cap₂ then vRes ⟨x - 1, h⟩ else .zero
  have htarget_ne : ∀ x, 1 ≤ x → x ≤ 3 * Cap₂ → target x ≠ .star := by
    intro x _ _; dsimp only [target]; split_ifs
    · exact hTr₂_ne rL rC rR _
    · decide
  have hout_inv : ∀ t x, 1 ≤ x → x ≤ 3 * Cap₂ →
      (η (x : ℤ) t).out = .star ∨ (η (x : ℤ) t).out = target x := by
    intro t; induction t with
    | zero =>
      intro x hx1 hx2
      have h0 : η (x : ℤ) 0 = M.initCell (X.getD (x - 1) .star) := by
        dsimp only [η, ComputingMedium.compTraj]
        rw [evolveZ_zero, M.compInit_interior X (by omega) (by dsimp [s]; omega), show ((x : ℤ) - 1).toNat = x - 1 by omega]
      left; rw [h0]; rfl
    | succ n ih =>
      intro x hx1 hx2
      have hstep : η (x : ℤ) (n + 1) = evalTrStep hCap₂ Tr₂ (η ((x : ℤ) - 1) n, η (x : ℤ) n, η ((x : ℤ) + 1) n) :=
        evolveZ_succ M.Tr (M.compInit X s) (x : ℤ) n
      rw [hstep]; dsimp only [evalTrStep]
      simp only [(hinp_eq n x hx1 hx2).2, ↓reduceIte]
      rcases ih x hx1 hx2 with hst | ht
      · rw [(hphase1 n x hx1 hx2).1, hphase2 n x hx1 hx2]
        simp only [TapeMachine.applyOut, hst, ↓reduceIte]
        split_ifs <;> first | (right; dsimp only [target]; split_ifs <;> rfl) | (left; rfl)
      · right; simp [TapeMachine.applyOut, ht, htarget_ne x hx1 hx2]
  have hout_done : ∀ x, 1 ≤ x → x ≤ 3 * Cap₂ → (η (x : ℤ) (6 * Cap₂ + 1)).out = target x := by
    intro x hx1 hx2
    have hstep : η (x : ℤ) (6 * Cap₂ + 1) =
        evalTrStep hCap₂ Tr₂ (η ((x : ℤ) - 1) (6 * Cap₂), η (x : ℤ) (6 * Cap₂), η ((x : ℤ) + 1) (6 * Cap₂)) :=
      evolveZ_succ M.Tr (M.compInit X s) (x : ℤ) (6 * Cap₂)
    rw [hstep]; dsimp only [evalTrStep]
    simp only [(hinp_eq (6 * Cap₂) x hx1 hx2).2, ↓reduceIte]
    rcases hout_inv (6 * Cap₂) x hx1 hx2 with hst | ht
    · rw [(hphase1 (6 * Cap₂) x hx1 hx2).1, hphase2 (6 * Cap₂) x hx1 hx2]
      simp only [TapeMachine.applyOut, hst, show x ≤ 6 * Cap₂ by omega,
        show 6 * Cap₂ + 1 - x ≤ 6 * Cap₂ by omega, ↓reduceIte]
      dsimp only [target]; split_ifs <;> rfl
    · simp [TapeMachine.applyOut, ht, htarget_ne x hx1 hx2]
  constructor
  · rw [ComputingMedium.compResult_eq_some_iff]
    refine ⟨fun i => ?_, ?_⟩
    · have h := hout_done (i.1 + 1) (by omega) (by omega)
      rw [show ((i.1 : ℤ) + 1) = ((i.1 + 1 : ℕ) : ℤ) by omega]
      change (η ((i.1 + 1 : ℕ) : ℤ) (6 * Cap₂ + 1)).out ≠ .star
      rw [h]; exact htarget_ne (i.1 + 1) (by omega) (by omega)
    · apply List.ext_getElem
      · simp [w]
      · intro i hi1 hi2
        have hi3 : i < 3 * Cap₂ := by simp [w] at hi1; exact hi1
        simp only [w, List.getElem_ofFn]
        have h := hout_done (i + 1) (by omega) (by omega)
        rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by omega]
        change target (i + 1) = (η ((i + 1 : ℕ) : ℤ) (6 * Cap₂ + 1)).out
        exact h.symm
  · apply List.ext_getElem
    · simp [w, stateToList]; omega
    · intro i hi1 hi2
      have hi : i < Cap₂ := by simp [stateToList] at hi2; exact hi2
      simp only [List.getElem_take, w, stateToList, List.getElem_ofFn, hi, ↓reduceDIte]

/-- Helper corollary of Theorem 9.1 (`Univ.univMedium`): exposes `prog.length = c` alongside the
`EfficientlyUniversal` guarantee so `basicSimTrFin` has `prog.length + s ≤ c * s` automatically. -/
theorem univMedium_universal_with_progLen {A : Type} [Fintype A] (M : ComputingMedium A) :
    ∃ (prog : List StdSym) (c d : ℕ), 153 ≤ c ∧ 1 ≤ d ∧ prog.length = c ∧
      ∀ (X : List StdSym) (s t : ℕ) (w : List StdSym),
        2 ≤ s → X.length ≤ s - 1 → (∀ a ∈ X, a ≠ .hash) →
        M.compResult X s t = some w →
        ∃ w', Univ.univMedium.compResult (prog ++ X) (c * s) (d * (s + t)) = some w' ∧
              w'.take (s - 1) = w := by
  let N := Fintype.card A
  have hN : 2 ≤ N := by
    have hne : M.initCell .zero ≠ M.initCell .one := fun h => by
      have := congrArg M.input h
      rw [M.initCell_input, M.initCell_input] at this
      cases this
    have hcard := Fintype.one_lt_card_iff.mpr ⟨M.initCell .zero, M.initCell .one, hne⟩
    omega
  let e : A ≃ Fin N := Fintype.equivFin A
  let L := Univ.progLen N
  have hLge : 153 ≤ L := by
    unfold L Univ.progLen
    have : 16 ≤ N ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    omega
  refine ⟨Univ.encodeProg M (by omega) e, L, 2 * L ^ 2 + 16 * L, hLge, by nlinarith,
    Univ.encodeProg_length M (by omega) e, ?_⟩
  intro X s t w hs _hXlen hX hres
  obtain ⟨T₁, hT₁_le, hT₁⟩ := Univ.univ_stage1_done M hN e hs hX
  obtain ⟨τ_done, htime, hpref, hpad⟩ := Univ.univ_s4_correct M hN e hs hX hres hT₁
  let prog := Univ.encodeProg M (by omega) e
  let W := L * s
  let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
  have hT_bound : T_sim0 + τ_done ≤ (2 * L ^ 2 + 16 * L) * (s + t) := by
    have h5L : 5 * L ≤ 4 * L * s := by nlinarith
    have h6Lt : 6 * L * t ≤ (2 * L ^ 2 + 16 * L) * t := by nlinarith
    have h1 : (2 * L ^ 2 + 6 * L) * s + 6 * L * s + 4 * L * s = (2 * L ^ 2 + 16 * L) * s := by ring
    have h2 : (2 * L ^ 2 + 16 * L) * (s + t) = (2 * L ^ 2 + 16 * L) * s + (2 * L ^ 2 + 16 * L) * t := by ring
    have hT₁_le' : T₁ ≤ (2 * L ^ 2 + 6 * L) * s := hT₁_le
    have htime' : T_sim0 + τ_done ≤ T₁ + 6 * L * s + 5 * L + 6 * L * t := htime
    omega
  have hsW : s ≤ W := by
    have : 1 * s ≤ L * s := Nat.mul_le_mul_right _ (by omega)
    change s ≤ L * s; omega
  have hres_eq := (ComputingMedium.compResult_eq_some_iff M X s t w).mp hres
  have hw_len : w.length = s - 1 := by rw [hres_eq.2, List.length_ofFn]
  have hw_ne : ∀ i : Fin (s - 1), w[i.1]'(by omega) ≠ .star := by
    intro i; simp only [hres_eq.2, List.getElem_ofFn]; exact hres_eq.1 i
  have hall_ne : ∀ i : Fin (W - 1),
      Univ.univMedium.output (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done)) ≠ .star := by
    intro i
    have hiW : i.1 + 1 < W := by have := i.2; omega
    by_cases hlt : i.1 < s - 1
    · have hp := hpref ⟨i.1, hlt⟩
      change (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done)).out ≠ .star
      rw [hp]; exact hw_ne ⟨i.1, hlt⟩
    · have hp := hpad (i.1 + 1) (by omega) hiW
      change (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done)).out ≠ .star
      rw [show ((i.1 : ℤ) + 1) = ((i.1 + 1 : ℕ) : ℤ) by omega, hp]; decide
  let w' := List.ofFn fun i : Fin (W - 1) =>
    Univ.univMedium.output (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done))
  have hres_at : Univ.univMedium.compResult (prog ++ X) W (T_sim0 + τ_done) = some w' :=
    (ComputingMedium.compResult_eq_some_iff _ _ _ _ _).mpr ⟨hall_ne, rfl⟩
  refine ⟨w', Univ.univMedium.compResult_stable hres_at hT_bound, ?_⟩
  apply List.ext_getElem
  · have hW_ge : s - 1 ≤ W - 1 := by omega
    simp [w', hw_len, hW_ge]
  · intro i hi1 hi2
    have hlt : i < s - 1 := by omega
    simp only [List.getElem_take, w', List.getElem_ofFn]
    exact hpref ⟨i, hlt⟩

/-- **Theorem 9.3, Part 1 (Unconditional Block Simulation on `Univ.univMedium`, `hUniv_eval` Discharged):**
For **every** nonempty finite-alphabet 1D deterministic CA `(A, [Fintype A], Tr₂ : DetTr A)`,
with **no** `hUniv_eval` assumption whatsoever:
there exist concrete `(Cap₂, Q, U, sCpt, progP)` (`1 ≤ Cap₂`, `0 < Q`, `0 < U`,
`progP.length + 3 * Cap₂ + 1 ≤ sCpt < Q`) such that the finite-alphabet basic block-simulating CA
`Tr₁ = basicSimTrFin Univ.univMedium Univ.univMedium.allStar progP sCpt ...`
(running the concrete universal computing medium `Univ.univMedium` of Theorem 9.1 on its `Cpt` track!)
is an exact `(Q, U)`-block simulation of `CA(Tr₂)`:
for every `ξ : ℤ → A`, `n : ℕ`, `y : ℤ`, `i : Fin Q`,
`evolveZ Tr₁ (encodeAlignedFin ... (encodeFin ∘ ξ)) (y * Q + i) (n * U) =`
`  basicSimEncFin ... (encodeFin (evolveZ Tr₂ ξ y n)) i`! -/
theorem theorem_9_3_sim_univ {A : Type} [Fintype A] (hA : 0 < Fintype.card A) (Tr₂ : DetTr A) :
    ∃ (Cap₂ Q U sCpt : ℕ) (progP : List StdSym)
      (hSpace : progP.length + 3 * Cap₂ + 1 ≤ sCpt) (hSQ : sCpt < Q) (hU : 0 < U),
      1 ≤ Cap₂ ∧ Fintype.card A ≤ 2 ^ Cap₂ ∧
      let hQ : 0 < Q := by omega
      let Tr₁ := basicSimTrFin Univ.univMedium Univ.univMedium.allStar progP (Cap₂ := Cap₂) (Q := Q) sCpt hSpace hSQ hU
      ∀ (ξ : ℤ → A) (n : ℕ) (y : ℤ) (i : Fin Q),
        evolveZ Tr₁ (encodeAlignedFin Univ.univMedium.allStar hQ hU (fun z => encodeFin (Cap := Cap₂) (ξ z)))
          (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
          basicSimEncFin Univ.univMedium.allStar hU (encodeFin (Cap := Cap₂) (evolveZ Tr₂ ξ y n)) i := by
  let Cap₂ : ℕ := max 1 (Nat.clog 2 (Fintype.card A))
  have hCap₂ : 1 ≤ Cap₂ := le_max_left _ _
  have hCard : Fintype.card A ≤ 2 ^ Cap₂ :=
    le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  -- Lift `Tr₂` to binary vectors in `Fin Cap₂ → StdSym` (whose outputs are always `{.zero, .one}`)
  let Tr₂' : DetTr (Fin Cap₂ → StdSym) := liftTr hA Tr₂
  -- Build the concrete finite-alphabet medium `M = evalTrMedium hCap₂ Tr₂'` and compile it onto `Univ.univMedium`!
  let M := evalTrMedium hCap₂ Tr₂'
  obtain ⟨progP, c, d, hc, hd, hplen, hUniv⟩ := univMedium_universal_with_progLen M
  let s : ℕ := 3 * Cap₂ + 1
  let sCpt : ℕ := c * s
  let T_eval : ℕ := d * (s + (6 * Cap₂ + 1))
  have hSpace : progP.length + 3 * Cap₂ + 1 ≤ sCpt := by
    have hs2 : 2 ≤ s := by dsimp [s]; omega
    have : c + s ≤ c * s := by nlinarith
    dsimp only [sCpt, s] at this ⊢; omega
  let Q : ℕ := sCpt + 1
  let U : ℕ := 2 * Q + 1 + T_eval + 1
  have hSQ : sCpt < Q := by omega
  have hU : 0 < U := by omega
  have hQ : 0 < Q := by omega
  have hTime : 2 * Q + 1 + T_eval + 1 ≤ U := le_refl _
  let Tr₁ := basicSimTrFin Univ.univMedium Univ.univMedium.allStar progP (Cap₂ := Cap₂) (Q := Q) sCpt hSpace hSQ hU
  refine ⟨Cap₂, Q, U, sCpt, progP, hSpace, hSQ, hU, hCap₂, hCard, ?_⟩
  dsimp only
  intro ξ n
  have hone_nh : ∀ (ζ : ℤ → A) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAlignedFin Univ.univMedium.allStar hQ hU (fun z => encodeFin (Cap := Cap₂) (ζ z)))
        (y * (Q : ℤ) + (i.1 : ℤ)) U =
        basicSimEncFin Univ.univMedium.allStar hU (encodeFin (Cap := Cap₂) (stepZ Tr₂ ζ y)) i := by
    intro ζ y i
    have hstep := basicSimFin_one_period Univ.univMedium Univ.univMedium.allStar progP Tr₂'
      hSpace hSQ hU hTime (fun z => encodeFin (Cap := Cap₂) (ζ z)) (fun z => by
        let X := stateToList (encodeFin (Cap := Cap₂) (ζ (z - 1))) ++
                 stateToList (encodeFin (Cap := Cap₂) (ζ z)) ++
                 stateToList (encodeFin (Cap := Cap₂) (ζ (z + 1)))
        have hXlen : X.length ≤ s - 1 := by
          simp only [X, stateToList, List.length_append, List.length_ofFn, s]; omega
        have hXnh : ∀ a ∈ X, a ≠ .hash := by
          intro a ha
          simp only [X, stateToList, List.mem_append, List.mem_ofFn] at ha
          rcases ha with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
          · exact encodeFin_ne_hash _ j
          · exact encodeFin_ne_hash _ j
          · exact encodeFin_ne_hash _ j
        obtain ⟨hMres, hMtake⟩ := evalTrMedium_correct hCap₂ Tr₂' (liftTr_ne_star hA Tr₂)
          (encodeFin (Cap := Cap₂) (ζ (z - 1))) (encodeFin (Cap := Cap₂) (ζ z)) (encodeFin (Cap := Cap₂) (ζ (z + 1)))
          (encodeFin_ne_hash _) (encodeFin_ne_hash _) (encodeFin_ne_hash _)
        obtain ⟨w', hw'_res, hw'_take⟩ := hUniv X s (6 * Cap₂ + 1) _ (by dsimp [s]; omega) hXlen hXnh hMres
        refine ⟨w', ?_, ?_⟩
        · simpa [X, List.append_assoc] using hw'_res
        · have htake : w'.take Cap₂ = (w'.take (s - 1)).take Cap₂ := by
            rw [List.take_take, Nat.min_eq_left (by dsimp [s]; omega)]
          rw [htake, hw'_take, hMtake]) y i
    have hstep_eq : stepZ Tr₂' (fun z => encodeFin (Cap := Cap₂) (ζ z)) y =
        encodeFin (Cap := Cap₂) (stepZ Tr₂ ζ y) := by
      simp only [stepZ, Tr₂', liftTr, decodeFin_encodeFin hA hCard]
    rw [hstep_eq] at hstep
    exact hstep
  induction n with
  | zero => intro y i; simp [encodeAlignedFin_at]
  | succ m ih =>
    intro y i
    have hev_add : ∀ (η₀ : ℤ → BasicSimCellFin Univ.UnivCell Q U) (x : ℤ) (a b : ℕ),
        evolveZ Tr₁ η₀ x (a + b) = evolveZ Tr₁ (fun z => evolveZ Tr₁ η₀ z a) x b := by
      intro η₀ x a b; unfold evolveZ; rw [Nat.add_comm, Function.iterate_add_apply]
    rw [show (m + 1) * U = m * U + U by ring, hev_add]
    have hmid : (fun z => evolveZ Tr₁
          (encodeAlignedFin Univ.univMedium.allStar hQ hU (fun w => encodeFin (Cap := Cap₂) (ξ w))) z (m * U)) =
        encodeAlignedFin Univ.univMedium.allStar hQ hU (fun w => encodeFin (Cap := Cap₂) (evolveZ Tr₂ ξ w m)) := by
      funext z
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have h1 := Int.emod_nonneg z hQp.ne'
      have h2 := Int.emod_lt_of_pos z hQp
      have hzi : (z % (Q : ℤ)).toNat < Q := by omega
      have hzd : z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have h3 := Int.emod_add_mul_ediv z (Q : ℤ)
        have h4 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      conv_lhs => rw [hzd]
      rw [ih (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hzi⟩]
      conv_rhs => rw [hzd]
      exact (encodeAlignedFin_at Univ.univMedium.allStar hQ hU
        (fun w => encodeFin (Cap := Cap₂) (evolveZ Tr₂ ξ w m)) (z / (Q : ℤ))
        ⟨(z % (Q : ℤ)).toNat, hzi⟩).symm
    rw [hmid]
    have hone := hone_nh (fun w => evolveZ Tr₂ ξ w m) y i
    rw [show stepZ Tr₂ (fun w => evolveZ Tr₂ ξ w m) y = evolveZ Tr₂ ξ y (m + 1) from
      (evolveZ_succ Tr₂ ξ y m).symm] at hone
    exact hone

end Gacs.Sec09
