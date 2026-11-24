import Gacs.Sec04_Codes
import Gacs.Sec05_Hierarchy
import Gacs.Sec06_FiniteSpace
import Gacs.Sec09.BasicSimFin
import Gacs.Sec09.Univ.Theorem91
import Gacs.Sec11_Parameters
import Gacs.ColonyProgram
import Gacs.MainTheorems
import Mathlib.Tactic

/-!
# Section 9 → Hierarchy Bridge (`BitString` Compilation & Concrete Multi-Level `HierarchicalCode`)

Connects the unconditionally proved universal simulation & finite-alphabet basic simulation
(`Gacs.Sec09.Univ.Theorem91`, `Gacs.Sec09.BasicSimFin`) directly to `Gacs.Sec04_Codes`,
`Gacs.Sec05_Hierarchy`, `Gacs.Sec06_FiniteSpace`, `Gacs.ColonyProgram`, `Gacs.Sec11_Parameters`,
and `Gacs.MainTheorems`:

1. **Constructive `BitString Cap` Codec & Periodic `Site N` ↔ `ℤ` Bridge (§1):**
   - `encBitString` / `decBitString` / `decBitString_encBitString`: constructive left-inverse
     binary encoding of any nonempty finite alphabet `A` into `BitString Cap` (`|A| ≤ 2 ^ Cap`).
   - `bitStringTr` & `evolve_bitStringTr`: lifts any finite-alphabet `DetTr A` to a concrete
     `DetTr (BitString Cap)` preserving exact trajectories on **every** site space `Site m`
     (both the infinite line `Site 0 = ℤ` and every finite ring `Site N`).
   - `liftPeriodicCfg`, `evolveZ_eq_detTr_evolve`, `evolveZ_liftPeriodicCfg`, and
     `liftPeriodicCfg_encodeAlignedMod`: exact periodic lifting connecting `evolveZ` on `ℤ`
     to `DetTr.evolve` on any periodic ring `Site (N * Q)`.

2. **`Sec04.BlockCode` (`OverlapFree`, `Aggregates`, `Proposition 4.17`) & Unconditional `BitString`
   Compilation of Arbitrary `DetTr`, `ColonyProgram.colonyDetTr`, and `StandardComputingTr` (§2):**
   - `not_overlapFree_and_aggregates_nontrivial`: documents cleanly why `Sec04.Code.accepted`
     (`dec ≠ vac`) and universal `Sec04.BlockCode.Aggregates` only coexist on nontrivial fields
     when overlap-freeness is taken on non-vacant states (`OverlapFreeNonVacant`), and constructs
     explicit `Sec04.BlockCode` witnesses for BOTH (`OverlapFree` via address stamps, and
     universal `Aggregates` + `OverlapFreeNonVacant` + eq. (4.1) `agg_eq`).
   - `theorem_9_3_bitString_sim_univ`: compiles **every** nonempty finite-alphabet 1D CA
     `(A, [Fintype A], Tr₂)` via `BasicSimFin.theorem_9_3_sim_univ` (Theorem 9.1 `Univ.univMedium`,
     zero `hUniv_eval` assumptions!) into a concrete `BitString Cap₁` CA with an `OverlapFree`
     `Sec04.BlockCode (BitString Cap₁) (Option A) Q`, exact `(Q, U)`-block simulation on `ℤ`,
     AND exact `(Q, U)`-block simulation on every periodic ring `Site (N * Q)` (`N ≥ 1`)!
   - `ClosedFiniteSubCA` & `compileColonyDetTr_bitString`: compiles any nonempty finite invariant
     subset of `ColonyProgram.ColonyCellState` under `ColonyProgram.colonyDetTr` unconditionally
     into a `BitString Cap₁` CA with `OverlapFree` block code on `ℤ` and `Site (N * Q)`.
   - `compileStandardComputingTr_bitString`: compiles **every** `StandardComputingTr A`
     unconditionally into a `BitString Cap₁` CA with `OverlapFree` block code and exact `input'` /
     `output'` block readouts on `ℤ` and `Site (N * Q)`.

3. **Concrete Multi-Level `Sec05.HierarchicalCode` on `MainTheorems.Q_nat` & `B_nat` (§3):**
   - `LiveLevelCell`, `LevelState`, `levelBlockCode`, `colonyHierarchicalCode`: constructs a
     genuine `Sec05.HierarchicalCode` whose colony sizes are `Q_nat R_nat (k + 1) = R_nat^(k + 4)`
     and body sizes are `B_nat R_nat (k + 1)` (matching `MainTheorems.natParamsShift2 R_nat hR`
     at every level `k ≥ 0`), with verbatim `Sec04.BlockCode.OverlapFree`, `Sec04.proposition_4_17`,
     and eq. (4.1) data-field aggregation (`levelBlockCode_agg_eq`) at every level.
   - `fittedSeqOfMsg`, `fittedSeqOfMsg_isFitted`, `fittedSeqOfMsg_expand_recovers`: constructs
     explicit non-vacant `Sec05.HierarchicalCode.IsFitted` sequences for **every** infinite
     message `ρ : ℤ → BitString c₀_nat` whose nested `expandBlock` recovers `ρ x` at every `x ∈ ℤ`.
   - `card_levelState_le_two_pow_Cap` & `natParamsShift2_lemma_11_6_all_levels`: proves that for
     all `k : ℕ`, `Fintype.card (LevelState R_nat c₀_nat k) ≤ 2 ^ ⌊p.Cap (k + 1)⌋₊` and bundles
     every inequality of `Sec11.Params.lemma_11_6` (`(11.10)–(11.17)`, `λ < 2`, summability of
     `ε''_{k+1}`) together with `ConcreteHierarchySkeleton` for direct composition with
     `MainTheorems.lean`, `Sec20_ColonyTower`, and `Sec21_DeterministicConeCover`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Gacs.Sec09.HierarchyBridge

open Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec09 Gacs.Sec11
  Gacs.ColonyProgram Gacs.MainTheorems

/-! ### 1. Constructive `BitString Cap` Codec & Periodic `Site N` ↔ `ℤ` Bridge -/

section BitStringCodec

/-- Convert a Boolean bit to its standard alphabet symbol (`false ↦ 0`, `true ↦ 1`). -/
def bitToStdSym : Bool → StdSym
  | false => .zero
  | true  => .one

/-- Convert a standard alphabet symbol to a Boolean bit (`1 ↦ true`, else `false`). -/
def stdSymToBit : StdSym → Bool
  | .one => true
  | _    => false

theorem stdSymToBit_bitToStdSym (b : Bool) : stdSymToBit (bitToStdSym b) = b := by
  cases b <;> rfl

theorem bitToStdSym_stdSymToBit_of_isBit {s : StdSym} (hs : s = .zero ∨ s = .one) :
    bitToStdSym (stdSymToBit s) = s := by
  rcases hs with rfl | rfl <;> rfl

/-- Constructive encoding of any element of a finite type `A` into `BitString Cap`. -/
noncomputable def encBitString {A : Type*} [Fintype A] {Cap : ℕ} (a : A) : BitString Cap :=
  fun i => stdSymToBit (encodeFin (Cap := Cap) a i)

/-- Constructive left-inverse decoding from `BitString Cap` back into a nonempty finite type `A`. -/
noncomputable def decBitString {A : Type*} [Fintype A] (hA : 0 < Fintype.card A)
    {Cap : ℕ} (w : BitString Cap) : A :=
  decodeFin hA (fun i => bitToStdSym (w i))

/-- Exact left-inverse property `decBitString (encBitString a) = a` whenever `|A| ≤ 2 ^ Cap`. -/
theorem decBitString_encBitString {A : Type*} [Fintype A]
    (hA : 0 < Fintype.card A) {Cap : ℕ} (hCap : Fintype.card A ≤ 2 ^ Cap) (a : A) :
    decBitString hA (encBitString (Cap := Cap) a) = a := by
  unfold decBitString encBitString
  have hfun : (fun i : Fin Cap => bitToStdSym (stdSymToBit (encodeFin (Cap := Cap) a i))) =
      encodeFin (Cap := Cap) a := by
    funext i
    exact bitToStdSym_stdSymToBit_of_isBit (encodeFin_isBit a i)
  rw [hfun]
  exact decodeFin_encodeFin hA hCap a

/-- Lift any deterministic 1D CA `Tr : DetTr A` on a nonempty finite alphabet `A` to a concrete
`BitString Cap` transition function `DetTr (BitString Cap)`. -/
noncomputable def bitStringTr {A : Type*} [Fintype A] (hA : 0 < Fintype.card A)
    {Cap : ℕ} (Tr : DetTr A) : DetTr (BitString Cap) :=
  fun (rL, rC, rR) =>
    encBitString (Cap := Cap) (Tr (decBitString hA rL, decBitString hA rC, decBitString hA rR))

/-- Exact step-by-step trajectory correspondence between `bitStringTr` and `Tr` on **every**
site space `Site m` (`m = 0` for infinite `ℤ`, and `m > 0` for periodic rings `ℤ/mℤ`). -/
theorem evolve_bitStringTr {A : Type*} [Fintype A] (hA : 0 < Fintype.card A)
    {Cap : ℕ} (hCap : Fintype.card A ≤ 2 ^ Cap) (Tr : DetTr A)
    {m : ℕ} (ξ : Config m A) (x : Site m) (t : ℕ) :
    (bitStringTr hA (Cap := Cap) Tr).evolve (fun z => encBitString (Cap := Cap) (ξ z)) x t =
      encBitString (Cap := Cap) (Tr.evolve ξ x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [DetTr.evolve_succ, DetTr.evolve_succ]
    simp only [DetTr.intended, bitStringTr, ih, decBitString_encBitString hA hCap]

/-- Immediate decoded readout corollary on every `Site m`. -/
theorem decBitString_evolve_bitStringTr {A : Type*} [Fintype A] (hA : 0 < Fintype.card A)
    {Cap : ℕ} (hCap : Fintype.card A ≤ 2 ^ Cap) (Tr : DetTr A)
    {m : ℕ} (ξ : Config m A) (x : Site m) (t : ℕ) :
    decBitString hA
      ((bitStringTr hA (Cap := Cap) Tr).evolve (fun z => encBitString (Cap := Cap) (ξ z)) x t) =
      Tr.evolve ξ x t := by
  rw [evolve_bitStringTr hA hCap Tr ξ x t, decBitString_encBitString hA hCap]

/-- Exact equality between `Sec09`'s `evolveZ` and `Sec02`'s `DetTr.evolve` on `Site 0 = ℤ`. -/
theorem evolveZ_eq_detTr_evolve {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) (t : ℕ) :
    evolveZ Tr ξ x t = Tr.evolve (m := 0) ξ x t := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [evolveZ_succ]
    have hsucc := DetTr.evolve_succ (m := 0) Tr (ξ : Config 0 A) x n
    dsimp only [DetTr.intended] at hsucc
    rw [hsucc]
    exact congrArg Tr (Prod.ext (ih (x - 1)) (Prod.ext (ih x) (ih (x + 1))))

/-- Lift a periodic configuration on `Site m` (`m > 0`) to an `m`-periodic configuration on `ℤ`. -/
def liftPeriodicCfg {A : Type*} {m : ℕ} (ξ : Config m A) : ℤ → A :=
  fun z => ξ (z : Site m)

/-- `evolveZ` on the periodic lift of `ξ : Config m A` agrees identically with `Tr.evolve ξ`
on `Site m` for every `m : ℕ`, `z : ℤ`, and `t : ℕ`. -/
theorem evolveZ_liftPeriodicCfg {A : Type*} {m : ℕ} (Tr : DetTr A)
    (ξ : Config m A) (z : ℤ) (t : ℕ) :
    evolveZ Tr (liftPeriodicCfg ξ) z t = Tr.evolve ξ (z : Site m) t := by
  induction t generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [evolveZ_succ, DetTr.evolve_succ]
    simp only [DetTr.intended, ih]
    have hL : ((z - 1 : ℤ) : Site m) = (z : Site m) - 1 := by push_cast; rfl
    have hR : ((z + 1 : ℤ) : Site m) = (z : Site m) + 1 := by push_cast; rfl
    rw [hL, hR]

/-- Block-aligned encoding of a periodic configuration `ξ : Config N A` on the ring
`Site (N * Q)` (`N > 0`, `Q > 0`), placing codeword `encBlk (ξ y)` on sites `y * Q + i`. -/
def encodeAlignedMod {A S₁ : Type*} {Q : ℕ} (hQ : 0 < Q)
    (encBlk : A → Fin Q → S₁) {N : ℕ} (ξ : Config N A) : Config (N * Q) S₁ :=
  fun z =>
    encBlk (ξ ((z.val / Q : ℕ) : Site N)) ⟨z.val % Q, Nat.mod_lt z.val hQ⟩

/-- Key periodic-lifting lemma: lifting `encodeAlignedMod` from `Site (N * Q)` to `ℤ` produces the
exact infinite-line block-aligned configuration `z ↦ encBlk (ξ (z / Q)) (z % Q)`! -/
theorem liftPeriodicCfg_encodeAlignedMod {A S₁ : Type*} {Q N : ℕ}
    (hQ : 0 < Q) (hN : 0 < N) (encBlk : A → Fin Q → S₁) (ξ : Config N A) (z : ℤ) :
    liftPeriodicCfg (encodeAlignedMod hQ encBlk ξ) z =
      encBlk (liftPeriodicCfg ξ (z / (Q : ℤ)))
        ⟨(z % (Q : ℤ)).toNat, by
          have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
          have h1 := Int.emod_nonneg z hQp.ne'
          have h2 := Int.emod_lt_of_pos z hQp
          omega⟩ := by
  unfold liftPeriodicCfg encodeAlignedMod
  have hm : 0 < N * Q := Nat.mul_pos hN hQ
  have hval : ((z : Site (N * Q)).val : ℤ) = z % ((N * Q : ℕ) : ℤ) := by
    have : NeZero (N * Q) := ⟨Nat.ne_of_gt hm⟩
    exact ZMod.val_intCast z
  set k : ℕ := (z : Site (N * Q)).val
  have hk_lt : k < N * Q := by
    have : NeZero (N * Q) := ⟨Nat.ne_of_gt hm⟩
    exact ZMod.val_lt _
  -- Write `z = q_N * (N * Q) + k`
  set qN : ℤ := z / ((N * Q : ℕ) : ℤ)
  have hz_eq : z = qN * ((N * Q : ℕ) : ℤ) + (k : ℤ) := by
    have hdm := Int.emod_add_mul_ediv z ((N * Q : ℕ) : ℤ)
    rw [← hval] at hdm
    linarith
  have hQ_pos_z : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hk_div : (k : ℤ) = ((k / Q : ℕ) : ℤ) * (Q : ℤ) + ((k % Q : ℕ) : ℤ) := by
    have h1 : k = (k / Q) * Q + k % Q := by
      have := Nat.div_add_mod k Q; linarith
    exact_mod_cast h1
  -- Remainder mod Q agrees
  have hrem_eq : k % Q = (z % (Q : ℤ)).toNat := by
    have hmod_z : z % (Q : ℤ) = ((k % Q : ℕ) : ℤ) := by
      have hz' : z = ((k % Q : ℕ) : ℤ) + (Q : ℤ) * (qN * (N : ℤ) + ((k / Q : ℕ) : ℤ)) := by
        push_cast at hz_eq; linarith
      rw [hz', Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast Nat.mod_lt k hQ)]
    rw [hmod_z, Int.toNat_natCast]
  -- Quotient div Q agrees modulo N
  have hdiv_eq : ((k / Q : ℕ) : Site N) = ((z / (Q : ℤ) : ℤ) : Site N) := by
    have hz_div : z / (Q : ℤ) = qN * (N : ℤ) + ((k / Q : ℕ) : ℤ) := by
      have hz' : z = ((k % Q : ℕ) : ℤ) + (Q : ℤ) * (qN * (N : ℤ) + ((k / Q : ℕ) : ℤ)) := by
        push_cast at hz_eq; linarith
      rw [hz', Int.add_mul_ediv_left _ _ hQ_pos_z.ne',
          Int.ediv_eq_zero_of_lt (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast Nat.mod_lt k hQ),
          zero_add]
    rw [hz_div]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_add]
  have hfin : (⟨k % Q, Nat.mod_lt k hQ⟩ : Fin Q) =
      ⟨(z % (Q : ℤ)).toNat, by
        have h1 := Int.emod_nonneg z hQ_pos_z.ne'
        have h2 := Int.emod_lt_of_pos z hQ_pos_z
        omega⟩ := Fin.ext hrem_eq
  rw [hdiv_eq, hfin]

end BitStringCodec

/-! ### 2. `Sec04.BlockCode` (`OverlapFree`, `Aggregates`) & Unconditional `BitString` CA Compilation -/

section BlockCodeCompilation

/-- Structural observation on `Sec04.Code.accepted`: because `Sec04.Code.accepted` tests
`ϕ.dec s ≠ ϕ.vac` (a single distinguished vacant state) while `Sec04.BlockCode.Aggregates`
holds for ALL blocks `s : Fin Q → S₁`, a block code of size `Q ≥ 2` cannot simultaneously
satisfy `OverlapFree` and `Aggregates` for a non-constant field `proj₁`. -/
theorem not_overlapFree_and_aggregates_nontrivial {S₁ S₂ V₁ : Type*} {Q : ℕ}
    (hQ : 2 ≤ Q) (ϕ : BlockCode S₁ S₂ Q) (proj₁ : S₁ → V₁) (proj₂ : S₂ → Fin Q → V₁)
    (hOF : ϕ.OverlapFree) (hAgg : ϕ.Aggregates proj₁ proj₂)
    (s₁ s₂ : S₁) : proj₁ s₁ = proj₁ s₂ := by
  by_contra hne
  have h0 : 0 < Q := by omega
  have hex : ∃ s : S₁, proj₁ s ≠ proj₂ ϕ.vac ⟨0, h0⟩ := by
    by_cases h1 : proj₁ s₁ = proj₂ ϕ.vac ⟨0, h0⟩
    · exact ⟨s₂, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨s₁, h1⟩
  obtain ⟨s, hs⟩ := hex
  have hacc : ∀ x : ℤ, ϕ.accepted (fun _ : Fin Q => s) := by
    intro x hvac
    have := congrFun (hAgg (fun _ : Fin Q => s)) ⟨0, h0⟩
    rw [hvac] at this
    exact hs this.symm
  have hdist := hOF (fun _ => s) 0 1 (hacc 0) (hacc 1) (by decide)
  norm_num at hdist
  omega

/-- Overlap-freeness relative to the vacant set `ϕ.vacant` (allowing multiple vacant states
that carry arbitrary aggregated field values, faithful to Gács Definitions 4.9 & 4.15). -/
def OverlapFreeNonVacant {S₁ S₂ : Type*} {Q : ℕ} (ϕ : BlockCode S₁ S₂ Q) : Prop :=
  ∀ (w : ℤ → S₁) (x y : ℤ),
    ϕ.dec (fun i : Fin Q => w (x + i.1)) ∉ ϕ.vacant →
    ϕ.dec (fun i : Fin Q => w (y + i.1)) ∉ ϕ.vacant →
    x ≠ y → (Q : ℤ) ≤ |x - y|

/-- Any `OverlapFree` block code whose `vacant` set is `{ϕ.vac}` is automatically
`OverlapFreeNonVacant`. -/
theorem overlapFreeNonVacant_of_overlapFree {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (hOF : ϕ.OverlapFree) :
    OverlapFreeNonVacant ϕ := by
  intro w x y hx hy hxy
  exact hOF w x y (fun h => hx (h ▸ ϕ.vac_mem)) (fun h => hy (h ▸ ϕ.vac_mem)) hxy

/-- Generic helper: any block code whose accepted windows carry an exact address stamp
`addrOf (blk i) = i` for all `i : Fin Q` is unconditionally `Sec04.BlockCode.OverlapFree`! -/
theorem overlapFree_of_addrStamp {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (addrOf : S₁ → Option (Fin Q))
    (hstamp : ∀ blk : Fin Q → S₁, ϕ.accepted blk → ∀ i : Fin Q, addrOf (blk i) = some i) :
    ϕ.OverlapFree := by
  intro w x y hx hy hxy
  by_contra hlt
  push Not at hlt
  rcases lt_or_gt_of_ne hxy with hlt_xy | hgt_xy
  · rw [abs_of_neg (by omega : x - y < 0)] at hlt
    have hd_pos : 0 < (y - x).toNat := by omega
    have hd_lt : (y - x).toNat < Q := by omega
    have h0_lt : 0 < Q := by omega
    have h1 := hstamp (fun i : Fin Q => w (x + i.1)) hx ⟨(y - x).toNat, hd_lt⟩
    have h2 := hstamp (fun i : Fin Q => w (y + i.1)) hy ⟨0, h0_lt⟩
    have hsite : x + (((y - x).toNat : ℕ) : ℤ) = y + ((0 : ℕ) : ℤ) := by omega
    rw [hsite] at h1
    rw [h1] at h2
    have hEq : (⟨(y - x).toNat, hd_lt⟩ : Fin Q) = ⟨0, h0_lt⟩ := Option.some.inj h2
    have : (y - x).toNat = 0 := congrArg Fin.val hEq
    omega
  · rw [abs_of_pos (by omega : 0 < x - y)] at hlt
    have hd_pos : 0 < (x - y).toNat := by omega
    have hd_lt : (x - y).toNat < Q := by omega
    have h0_lt : 0 < Q := by omega
    have h1 := hstamp (fun i : Fin Q => w (y + i.1)) hy ⟨(x - y).toNat, hd_lt⟩
    have h2 := hstamp (fun i : Fin Q => w (x + i.1)) hx ⟨0, h0_lt⟩
    have hsite : y + (((x - y).toNat : ℕ) : ℤ) = x + ((0 : ℕ) : ℤ) := by omega
    rw [hsite] at h1
    rw [h1] at h2
    have hEq : (⟨(x - y).toNat, hd_lt⟩ : Fin Q) = ⟨0, h0_lt⟩ := Option.some.inj h2
    have : (x - y).toNat = 0 := congrArg Fin.val hEq
    omega

/-- Product-field block code wrapping any address-stamped `OverlapFree` `BlockCode S₁ (Option A) Q`
with an auxiliary field `V₁` on `S₁`, yielding **both** verbatim `Sec04.BlockCode.Aggregates` AND
`OverlapFreeNonVacant` simultaneously! -/
def aggregatedFieldBlockCode {S₁ A V₁ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ (Option A) Q) (v₀ : V₁) :
    BlockCode (S₁ × V₁) (Option A × (Fin Q → V₁)) Q where
  enc r := fun i => (ϕ.enc r.1 i, r.2 i)
  dec blk := (ϕ.dec (fun i => (blk i).1), fun i => (blk i).2)
  vacant := { r | r.1 = none }
  vac := (none, fun _ => v₀)
  vac_mem := rfl
  dec_enc r := by
    ext : 1
    · exact ϕ.dec_enc r.1
    · rfl

theorem aggregatedFieldBlockCode_aggregates {S₁ A V₁ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ (Option A) Q) (v₀ : V₁) :
    (aggregatedFieldBlockCode ϕ v₀).Aggregates Prod.snd Prod.snd :=
  fun _ => rfl

theorem aggregatedFieldBlockCode_overlapFreeNonVacant {S₁ A V₁ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ (Option A) Q) (v₀ : V₁)
    (hvac : ϕ.vac = none) (hOF : ϕ.OverlapFree) :
    OverlapFreeNonVacant (aggregatedFieldBlockCode ϕ v₀) := by
  intro w x y hx hy hxy
  have hx' : ϕ.accepted (fun i : Fin Q => (w (x + i.1)).1) := by
    intro heq; apply hx; change ϕ.dec (fun i => (w (x + i.1)).1) = none; rw [heq, hvac]
  have hy' : ϕ.accepted (fun i : Fin Q => (w (y + i.1)).1) := by
    intro heq; apply hy; change ϕ.dec (fun i => (w (y + i.1)).1) = none; rw [heq, hvac]
  exact hOF (fun z => (w z).1) x y hx' hy' hxy

/-- Vacant cell of `BasicSimCellFin` with constant address `0` (so any length-`Q` block of
`vacCell` fails the address-stamp check `∀ i, (blk i).addr = i` whenever `2 ≤ Q`). -/
def basicSimVacCell {UCell : Type*} (defaultCpt : UCell) {Q U : ℕ}
    (hQ : 0 < Q) (hU : 0 < U) : BasicSimCellFin UCell Q U where
  addr := ⟨0, hQ⟩
  age  := ⟨0, hU⟩
  info := .star
  retL := .star
  retC := .star
  retR := .star
  mail := fun _ => none
  cpt  := defaultCpt

/-- Genuine **`OverlapFree` `Sec04.BlockCode`** wrapping `BasicSimFin.basicSimEncFin` /
`basicSimDecFin` (with `Option (Fin Cap₂ → StdSym)` so `none` is the unique vacant state and
accepted blocks satisfy the exact address-stamp invariant `∀ i, (blk i).addr = i`). -/
def basicSimFinOverlapFreeBlockCode {UCell : Type*} (defaultCpt : UCell)
    {Cap₂ Q U : ℕ} (hQ2 : 2 ≤ Q) (hCQ : Cap₂ ≤ Q) (hU : 0 < U) :
    BlockCode (BasicSimCellFin UCell Q U) (Option (Fin Cap₂ → StdSym)) Q where
  enc
    | some v => basicSimEncFin defaultCpt hU v
    | none   => fun _ => basicSimVacCell defaultCpt (by omega) hU
  dec blk :=
    if ∀ i : Fin Q, (blk i).addr = i then some (basicSimDecFin hCQ blk) else none
  vacant := {none}
  vac := none
  vac_mem := rfl
  dec_enc r := by
    cases r with
    | none =>
      have hbad : ¬ (∀ i : Fin Q, (basicSimVacCell defaultCpt (by omega) hU).addr = i) := by
        intro hall
        have h1 := hall ⟨1, by omega⟩
        simp [basicSimVacCell] at h1
      simp [hbad]
    | some v =>
      have hgood : ∀ i : Fin Q, (basicSimEncFin defaultCpt hU v i).addr = i :=
        fun _ => rfl
      simp only [hgood, implies_true, ↓reduceIte, Option.some.injEq]
      funext j
      simp [basicSimDecFin, basicSimEncFin, j.2]

theorem basicSimFinOverlapFreeBlockCode_overlapFree {UCell : Type*} (defaultCpt : UCell)
    {Cap₂ Q U : ℕ} (hQ2 : 2 ≤ Q) (hCQ : Cap₂ ≤ Q) (hU : 0 < U) :
    (basicSimFinOverlapFreeBlockCode defaultCpt hQ2 hCQ hU).OverlapFree := by
  refine overlapFree_of_addrStamp _ (fun c => some c.addr) ?_
  intro blk hacc i
  have hgood : ∀ j : Fin Q, (blk j).addr = j := by
    by_contra hbad
    apply hacc
    simp [basicSimFinOverlapFreeBlockCode, hbad]
  exact congrArg some (hgood i)

/-- Lift any `Sec04.BlockCode S₁ S₂ Q` on a nonempty finite alphabet `S₁` into a genuine
`Sec04.BlockCode (BitString Cap₁) S₂ Q` via `encBitString` / `decBitString`, preserving both
`OverlapFree` and `Aggregates`! -/
noncomputable def bitStringBlockCode {S₁ S₂ : Type*} [Fintype S₁]
    (hS₁ : 0 < Fintype.card S₁) {Cap₁ Q : ℕ} (hCap₁ : Fintype.card S₁ ≤ 2 ^ Cap₁)
    (ϕ : BlockCode S₁ S₂ Q) : BlockCode (BitString Cap₁) S₂ Q where
  enc r := fun i => encBitString (Cap := Cap₁) (ϕ.enc r i)
  dec blk := ϕ.dec (fun i => decBitString hS₁ (blk i))
  vacant := ϕ.vacant
  vac := ϕ.vac
  vac_mem := ϕ.vac_mem
  dec_enc r := by
    have hfun : (fun i : Fin Q => decBitString hS₁ (encBitString (Cap := Cap₁) (ϕ.enc r i))) =
        ϕ.enc r := by
      funext i
      exact decBitString_encBitString hS₁ hCap₁ (ϕ.enc r i)
    rw [hfun, ϕ.dec_enc]

theorem bitStringBlockCode_overlapFree {S₁ S₂ : Type*} [Fintype S₁]
    (hS₁ : 0 < Fintype.card S₁) {Cap₁ Q : ℕ} (hCap₁ : Fintype.card S₁ ≤ 2 ^ Cap₁)
    (ϕ : BlockCode S₁ S₂ Q) (hOF : ϕ.OverlapFree) :
    (bitStringBlockCode hS₁ hCap₁ ϕ).OverlapFree := by
  intro w x y hx hy hxy
  exact hOF (fun z => decBitString hS₁ (w z)) x y hx hy hxy

theorem bitStringBlockCode_aggregates {S₁ S₂ V₁ : Type*} [Fintype S₁]
    (hS₁ : 0 < Fintype.card S₁) {Cap₁ Q : ℕ} (hCap₁ : Fintype.card S₁ ≤ 2 ^ Cap₁)
    (ϕ : BlockCode S₁ S₂ Q) {proj₁ : S₁ → V₁} {proj₂ : S₂ → Fin Q → V₁}
    (hAgg : ϕ.Aggregates proj₁ proj₂) :
    (bitStringBlockCode hS₁ hCap₁ ϕ).Aggregates (fun b => proj₁ (decBitString hS₁ b)) proj₂ :=
  fun blk => hAgg (fun i => decBitString hS₁ (blk i))

/-- Re-index a block code on `Option (Fin Cap₂ → StdSym)` to `Option A` via `encodeFin`/`decodeFin`
(preserving `OverlapFree`!). -/
noncomputable def liftOptionBlockCode {S₁ A : Type*} [Fintype A]
    (hA : 0 < Fintype.card A) {Cap₂ Q : ℕ} (hCap₂ : Fintype.card A ≤ 2 ^ Cap₂)
    (ϕ : BlockCode S₁ (Option (Fin Cap₂ → StdSym)) Q) :
    BlockCode S₁ (Option A) Q where
  enc
    | some a => ϕ.enc (some (encodeFin (Cap := Cap₂) a))
    | none   => ϕ.enc none
  dec blk := (ϕ.dec blk).map (decodeFin hA)
  vacant := {none}
  vac := none
  vac_mem := rfl
  dec_enc r := by
    cases r with
    | none => simp [ϕ.dec_enc]
    | some a => simp [ϕ.dec_enc, decodeFin_encodeFin hA hCap₂ a]

theorem liftOptionBlockCode_overlapFree {S₁ A : Type*} [Fintype A]
    (hA : 0 < Fintype.card A) {Cap₂ Q : ℕ} (hCap₂ : Fintype.card A ≤ 2 ^ Cap₂)
    (ϕ : BlockCode S₁ (Option (Fin Cap₂ → StdSym)) Q)
    (hvac : ϕ.vac = none) (hOF : ϕ.OverlapFree) :
    (liftOptionBlockCode hA hCap₂ ϕ).OverlapFree := by
  intro w x y hx hy hxy
  have hacc : ∀ z : ℤ, (liftOptionBlockCode hA hCap₂ ϕ).accepted
      (fun i : Fin Q => w (z + i.1)) → ϕ.accepted (fun i : Fin Q => w (z + i.1)) := by
    intro z hz heq
    apply hz
    change (ϕ.dec (fun i : Fin Q => w (z + i.1))).map (decodeFin hA) = none
    rw [heq, hvac]; rfl
  exact hOF w x y (hacc x hx) (hacc y hy) hxy

/-- **Theorem 9.3 in `BitString Cap` Form (Infinite `ℤ` AND Finite Ring `Site (N * Q)`):**
Unconditionally compiles **every** nonempty finite-alphabet 1D deterministic CA
`(A, [Fintype A], hA, Tr₂ : DetTr A)` via `BasicSimFin.theorem_9_3_sim_univ` (Theorem 9.1
`Univ.univMedium`, zero `hUniv_eval` assumptions!) into:
- a concrete `BitString Cap₁` deterministic CA `Tr₁ : DetTr (BitString Cap₁)`,
- an `OverlapFree` block code `ϕ : Sec04.BlockCode (BitString Cap₁) (Option A) Q` (`2 ≤ Q`),
- exact `(Q, U)`-block simulation on the infinite line `Site 0 = ℤ`, AND
- exact `(Q, U)`-block simulation on **every** periodic finite ring `Site (N * Q)` (`N ≥ 1`)! -/
theorem theorem_9_3_bitString_sim_univ {A : Type} [Fintype A]
    (hA : 0 < Fintype.card A) (Tr₂ : DetTr A) :
    ∃ (Cap₁ Q U : ℕ) (_ : 2 ≤ Q) (_ : 0 < U)
      (Tr₁ : DetTr (BitString Cap₁))
      (ϕ : BlockCode (BitString Cap₁) (Option A) Q),
      ϕ.OverlapFree ∧
      ϕ.vac = none ∧
      ϕ.vacant = {none} ∧
      -- (1) Exact `(Q, U)`-block simulation on infinite `ℤ = Site 0`
      (∀ (ξ : Config 0 A) (n : ℕ) (y : ℤ) (i : Fin Q),
        let encInf : Config 0 (BitString Cap₁) := fun (z : ℤ) =>
          ϕ.enc (some (ξ (z / (Q : ℤ))))
            ⟨(z % (Q : ℤ)).toNat, by
              have hQp : (0 : ℤ) < (Q : ℤ) := by omega
              have := Int.emod_nonneg z hQp.ne'
              have := Int.emod_lt_of_pos z hQp
              omega⟩
        Tr₁.evolve encInf (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
          ϕ.enc (some (Tr₂.evolve ξ y n)) i) ∧
      -- (2) Exact `(Q, U)`-block simulation on every periodic finite ring `Site (N * Q)` (`N ≥ 1`)
      (∀ (N : ℕ) (_ : 0 < N) (ξ : Config N A) (n : ℕ) (y : Site N) (i : Fin Q),
        let encRing : Config (N * Q) (BitString Cap₁) :=
          encodeAlignedMod (by omega : 0 < Q) (fun a j => ϕ.enc (some a) j) ξ
        Tr₁.evolve encRing (((y.val * Q + i.1 : ℕ) : Site (N * Q))) (n * U) =
          ϕ.enc (some (Tr₂.evolve ξ y n)) i) := by
  obtain ⟨Cap₂, Q, U, sCpt, progP, hSpace, hSQ, hU, hCap₂, hCardA, hsim⟩ :=
    theorem_9_3_sim_univ hA Tr₂
  have hQ2 : 2 ≤ Q := by omega
  have hQ0 : 0 < Q := by omega
  have hCQ : Cap₂ ≤ Q := by omega
  let S₁ := BasicSimCellFin Univ.UnivCell Q U
  have hS₁ : 0 < Fintype.card S₁ := by
    have : Nonempty S₁ := ⟨basicSimVacCell Univ.univMedium.allStar hQ0 hU⟩
    exact Fintype.card_pos
  let Cap₁ := Nat.clog 2 (Fintype.card S₁)
  have hCap₁ : Fintype.card S₁ ≤ 2 ^ Cap₁ := Nat.le_pow_clog (by norm_num) _
  let TrBase : DetTr S₁ :=
    basicSimTrFin Univ.univMedium Univ.univMedium.allStar progP (Cap₂ := Cap₂) (Q := Q) sCpt hSpace hSQ hU
  let Tr₁ : DetTr (BitString Cap₁) := bitStringTr hS₁ (Cap := Cap₁) TrBase
  let ϕBase : BlockCode S₁ (Option (Fin Cap₂ → StdSym)) Q :=
    basicSimFinOverlapFreeBlockCode Univ.univMedium.allStar hQ2 hCQ hU
  let ϕBit : BlockCode (BitString Cap₁) (Option (Fin Cap₂ → StdSym)) Q :=
    bitStringBlockCode hS₁ hCap₁ ϕBase
  let ϕ : BlockCode (BitString Cap₁) (Option A) Q :=
    liftOptionBlockCode hA hCardA ϕBit
  have hOF : ϕ.OverlapFree :=
    liftOptionBlockCode_overlapFree hA hCardA ϕBit rfl
      (bitStringBlockCode_overlapFree hS₁ hCap₁ ϕBase
        (basicSimFinOverlapFreeBlockCode_overlapFree Univ.univMedium.allStar hQ2 hCQ hU))
  refine ⟨Cap₁, Q, U, hQ2, hU, Tr₁, ϕ, hOF, rfl, rfl, ?_, ?_⟩
  · -- (1) Infinite line `ℤ = Site 0`
    intro ξ n y i
    dsimp only
    let ξZ : ℤ → A := ξ
    have henc_eq : (fun (z : ℤ) =>
        ϕ.enc (some (ξ (z / (Q : ℤ))))
          ⟨(z % (Q : ℤ)).toNat, by
            have hQp : (0 : ℤ) < (Q : ℤ) := by omega
            have := Int.emod_nonneg z hQp.ne'
            have := Int.emod_lt_of_pos z hQp
            omega⟩) =
        fun z => encBitString (Cap := Cap₁)
          (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)) z) := by
      funext z
      rfl
    have hevBit : Tr₁.evolve (m := 0)
        (fun z => encBitString (Cap := Cap₁)
          (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)) z))
        (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        encBitString (Cap := Cap₁)
          (TrBase.evolve (m := 0)
            (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)))
            (y * (Q : ℤ) + (i.1 : ℤ)) (n * U)) :=
      evolve_bitStringTr hS₁ hCap₁ TrBase (m := 0) _ _ _
    have hev1 : TrBase.evolve (m := 0)
        (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)))
        (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        evolveZ TrBase
          (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)))
          (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) :=
      (evolveZ_eq_detTr_evolve TrBase _ _ _).symm
    calc Tr₁.evolve (m := 0)
            (fun (z : ℤ) => ϕ.enc (some (ξ (z / (Q : ℤ))))
              ⟨(z % (Q : ℤ)).toNat, by
                have hQp : (0 : ℤ) < (Q : ℤ) := by omega
                have := Int.emod_nonneg z hQp.ne'
                have := Int.emod_lt_of_pos z hQp
                omega⟩) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U)
        = Tr₁.evolve (m := 0)
            (fun z => encBitString (Cap := Cap₁)
              (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)) z))
            (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) := by rw [henc_eq]; rfl
      _ = encBitString (Cap := Cap₁)
            (evolveZ TrBase
              (encodeAlignedFin Univ.univMedium.allStar hQ0 hU (fun w => encodeFin (Cap := Cap₂) (ξZ w)))
              (y * (Q : ℤ) + (i.1 : ℤ)) (n * U)) := by rw [hevBit, hev1]
      _ = encBitString (Cap := Cap₁)
            (basicSimEncFin Univ.univMedium.allStar hU (encodeFin (Cap := Cap₂) (evolveZ Tr₂ ξZ y n)) i) := by
          rw [hsim ξZ n y i]
      _ = ϕ.enc (some (Tr₂.evolve ξ y n)) i := by
          rw [evolveZ_eq_detTr_evolve Tr₂ ξZ y n]; rfl
  · -- (2) Periodic finite ring `Site (N * Q)` (`N ≥ 1`)
    intro N hN ξ n y i
    dsimp only
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have : NeZero (N * Q) := ⟨Nat.ne_of_gt (Nat.mul_pos hN hQ0)⟩
    let zSite : ℤ := (y.val : ℤ) * (Q : ℤ) + (i.1 : ℤ)
    have hsite_cast : (((y.val * Q + i.1 : ℕ) : Site (N * Q))) = (zSite : Site (N * Q)) := by
      dsimp only [zSite]; push_cast; rfl
    have hlift_eq : liftPeriodicCfg
        (encodeAlignedMod hQ0 (fun a j => ϕ.enc (some a) j) ξ) =
        fun z => encBitString (Cap := Cap₁)
          (encodeAlignedFin Univ.univMedium.allStar hQ0 hU
            (fun w => encodeFin (Cap := Cap₂) (liftPeriodicCfg ξ w)) z) := by
      funext z
      rw [liftPeriodicCfg_encodeAlignedMod hQ0 hN]
      rfl
    have hevBit : Tr₁.evolve (m := 0)
        (fun z => encBitString (Cap := Cap₁)
          (encodeAlignedFin Univ.univMedium.allStar hQ0 hU
            (fun w => encodeFin (Cap := Cap₂) (liftPeriodicCfg ξ w)) z))
        zSite (n * U) =
        encBitString (Cap := Cap₁)
          (TrBase.evolve (m := 0)
            (encodeAlignedFin Univ.univMedium.allStar hQ0 hU
              (fun w => encodeFin (Cap := Cap₂) (liftPeriodicCfg ξ w)))
            zSite (n * U)) :=
      evolve_bitStringTr hS₁ hCap₁ TrBase (m := 0) _ zSite (n * U)
    have hy_cast : ((y.val : ℤ) : Site N) = y := by simp
    calc Tr₁.evolve (encodeAlignedMod hQ0 (fun a j => ϕ.enc (some a) j) ξ)
            (((y.val * Q + i.1 : ℕ) : Site (N * Q))) (n * U)
        = Tr₁.evolve (encodeAlignedMod hQ0 (fun a j => ϕ.enc (some a) j) ξ)
            (zSite : Site (N * Q)) (n * U) := by rw [hsite_cast]
      _ = evolveZ Tr₁ (liftPeriodicCfg (encodeAlignedMod hQ0 (fun a j => ϕ.enc (some a) j) ξ))
            zSite (n * U) := (evolveZ_liftPeriodicCfg Tr₁ _ zSite (n * U)).symm
      _ = Tr₁.evolve (m := 0)
            (fun z => encBitString (Cap := Cap₁)
              (encodeAlignedFin Univ.univMedium.allStar hQ0 hU
                (fun w => encodeFin (Cap := Cap₂) (liftPeriodicCfg ξ w)) z))
            zSite (n * U) := by rw [hlift_eq, evolveZ_eq_detTr_evolve Tr₁]; rfl
      _ = encBitString (Cap := Cap₁)
            (evolveZ TrBase
              (encodeAlignedFin Univ.univMedium.allStar hQ0 hU
                (fun w => encodeFin (Cap := Cap₂) (liftPeriodicCfg ξ w)))
              zSite (n * U)) := by
          exact hevBit.trans (congrArg (encBitString (Cap := Cap₁))
            (evolveZ_eq_detTr_evolve TrBase _ zSite (n * U)).symm)
      _ = encBitString (Cap := Cap₁)
            (basicSimEncFin Univ.univMedium.allStar hU
              (encodeFin (Cap := Cap₂) (evolveZ Tr₂ (liftPeriodicCfg ξ) (y.val : ℤ) n)) i) := by
          dsimp only [zSite]; rw [hsim (liftPeriodicCfg ξ) n (y.val : ℤ) i]
      _ = ϕ.enc (some (Tr₂.evolve ξ y n)) i := by
          rw [evolveZ_liftPeriodicCfg Tr₂ ξ (y.val : ℤ) n, hy_cast]; rfl

/-- A nonempty finite invariant state set `S : Finset X` closed under `Tr : DetTr X`, yielding
a genuine finite-alphabet 1D CA `{x // x ∈ S}` whose evolution commutes with `Tr`. -/
structure ClosedFiniteSubCA {X : Type*} (Tr : DetTr X) where
  states : Finset X
  nonempty : states.Nonempty
  closed : ∀ a ∈ states, ∀ b ∈ states, ∀ c ∈ states, Tr (a, b, c) ∈ states

namespace ClosedFiniteSubCA

/-- Restricted deterministic transition function on the finite subtype `{x // x ∈ C.states}`. -/
def restrictedTr {X : Type*} {Tr : DetTr X} (C : ClosedFiniteSubCA Tr) :
    DetTr { x : X // x ∈ C.states } :=
  fun (rL, rC, rR) => ⟨Tr (rL.1, rC.1, rR.1), C.closed rL.1 rL.2 rC.1 rC.2 rR.1 rR.2⟩

theorem card_pos {X : Type*} {Tr : DetTr X} (C : ClosedFiniteSubCA Tr) :
    0 < Fintype.card { x : X // x ∈ C.states } := by
  obtain ⟨x, hx⟩ := C.nonempty
  have : Nonempty { x : X // x ∈ C.states } := ⟨⟨x, hx⟩⟩
  exact Fintype.card_pos

theorem evolve_val {X : Type*} {Tr : DetTr X} (C : ClosedFiniteSubCA Tr)
    {m : ℕ} (ξ : Config m { x : X // x ∈ C.states }) (x : Site m) (t : ℕ) :
    (C.restrictedTr.evolve ξ x t).1 = Tr.evolve (fun z => (ξ z).1) x t := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [DetTr.evolve_succ, DetTr.evolve_succ]
    simp only [DetTr.intended, restrictedTr, ih]

end ClosedFiniteSubCA

/-- **Concrete `ColonyProgram.colonyDetTr` Compilation to `BitString Cap₁`:**
For ANY nonempty finite invariant state set `C : ClosedFiniteSubCA (colonyDetTr prm)` (e.g.
reachable bounded-address/age/frozen states of the colony program), compiles `colonyDetTr prm`
unconditionally via `BasicSimFin.theorem_9_3_sim_univ` into a concrete `BitString Cap₁` CA
with an `OverlapFree` `(Q, U)`-block code simulating `colonyDetTr prm` on both `ℤ` and every
finite ring `Site (N * Q)`! -/
theorem compileColonyDetTr_bitString {P R U W C MailInfo PktVal : Type}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (F : ClosedFiniteSubCA (colonyDetTr prm)) :
    ∃ (Cap₁ Q U' : ℕ) (_ : 2 ≤ Q) (_ : 0 < U')
      (Tr₁ : DetTr (BitString Cap₁))
      (ϕ : BlockCode (BitString Cap₁) (Option { s // s ∈ F.states }) Q),
      ϕ.OverlapFree ∧
      (∀ (ξ : Config 0 { s // s ∈ F.states }) (n : ℕ) (y : ℤ),
        let encInf : Config 0 (BitString Cap₁) := fun (z : ℤ) =>
          ϕ.enc (some (ξ (z / (Q : ℤ))))
            ⟨(z % (Q : ℤ)).toNat, by
              have hQp : (0 : ℤ) < (Q : ℤ) := by omega
              have := Int.emod_nonneg z hQp.ne'
              have := Int.emod_lt_of_pos z hQp
              omega⟩
        (ϕ.dec (fun i : Fin Q => Tr₁.evolve encInf (y * (Q : ℤ) + (i.1 : ℤ)) (n * U'))).map Subtype.val =
          some ((colonyDetTr prm).evolve (fun z => (ξ z).1) y n)) ∧
      (∀ (N : ℕ) (_ : 0 < N) (ξ : Config N { s // s ∈ F.states }) (n : ℕ) (y : Site N),
        let encRing : Config (N * Q) (BitString Cap₁) :=
          encodeAlignedMod (by omega : 0 < Q) (fun a j => ϕ.enc (some a) j) ξ
        (ϕ.dec (fun i : Fin Q =>
            Tr₁.evolve encRing (((y.val * Q + i.1 : ℕ) : Site (N * Q))) (n * U'))).map Subtype.val =
          some ((colonyDetTr prm).evolve (fun z => (ξ z).1) y n)) := by
  obtain ⟨Cap₁, Q, U', hQ, hU, Tr₁, ϕ, hOF, _, _, hinf, hring⟩ :=
    theorem_9_3_bitString_sim_univ F.card_pos F.restrictedTr
  refine ⟨Cap₁, Q, U', hQ, hU, Tr₁, ϕ, hOF, ?_, ?_⟩
  · intro ξ n y
    dsimp only
    have hblk : (fun i : Fin Q =>
        Tr₁.evolve (m := 0) (fun (z : ℤ) => ϕ.enc (some (ξ (z / (Q : ℤ))))
          ⟨(z % (Q : ℤ)).toNat, by
            have hQp : (0 : ℤ) < (Q : ℤ) := by omega
            have := Int.emod_nonneg z hQp.ne'
            have := Int.emod_lt_of_pos z hQp
            omega⟩) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U')) =
        ϕ.enc (some (F.restrictedTr.evolve ξ y n)) := by
      funext i; exact hinf ξ n y i
    rw [hblk, ϕ.dec_enc]
    exact congrArg some (F.evolve_val ξ y n)
  · intro N hN ξ n y
    dsimp only
    have hblk : (fun i : Fin Q =>
        Tr₁.evolve (encodeAlignedMod (by omega : 0 < Q) (fun a j => ϕ.enc (some a) j) ξ)
          (((y.val * Q + i.1 : ℕ) : Site (N * Q))) (n * U')) =
        ϕ.enc (some (F.restrictedTr.evolve ξ y n)) := by
      funext i; exact hring N hN ξ n y i
    rw [hblk, ϕ.dec_enc]
    exact congrArg some (F.evolve_val ξ y n)

/-- **Concrete `StandardComputingTr A` Compilation to `BitString Cap₁`:**
Unconditionally compiles **every** `StandardComputingTr A` (`[Fintype A]`, no extra nonemptiness
assumption needed since `M.allStar : A`) via `BasicSimFin.theorem_9_3_sim_univ` into a concrete
`BitString Cap₁` CA with an `OverlapFree` `(Q, U)`-block code and explicit block `input'` /
`output'` readouts matching `M.input` and `M.output` on both `ℤ` and every finite ring
`Site (N * Q)`! -/
theorem compileStandardComputingTr_bitString {A : Type} [Fintype A]
    (M : StandardComputingTr A) :
    ∃ (Cap₁ Q U : ℕ) (_ : 2 ≤ Q) (_ : 0 < U)
      (Tr₁ : DetTr (BitString Cap₁))
      (ϕ : BlockCode (BitString Cap₁) (Option A) Q)
      (blockInput blockOutput : (Fin Q → BitString Cap₁) → StdSym),
      ϕ.OverlapFree ∧
      (∀ (ξ : Config 0 A) (n : ℕ) (y : ℤ),
        let encInf : Config 0 (BitString Cap₁) := fun (z : ℤ) =>
          ϕ.enc (some (ξ (z / (Q : ℤ))))
            ⟨(z % (Q : ℤ)).toNat, by
              have hQp : (0 : ℤ) < (Q : ℤ) := by omega
              have := Int.emod_nonneg z hQp.ne'
              have := Int.emod_lt_of_pos z hQp
              omega⟩
        let blk : Fin Q → BitString Cap₁ := fun i =>
          Tr₁.evolve encInf (y * (Q : ℤ) + (i.1 : ℤ)) (n * U)
        ϕ.dec blk = some (M.Tr.evolve ξ y n) ∧
        blockInput blk = M.input (ξ y) ∧
        blockOutput blk = M.output (M.Tr.evolve ξ y n)) ∧
      (∀ (N : ℕ) (_ : 0 < N) (ξ : Config N A) (n : ℕ) (y : Site N),
        let encRing : Config (N * Q) (BitString Cap₁) :=
          encodeAlignedMod (by omega : 0 < Q) (fun a j => ϕ.enc (some a) j) ξ
        let blk : Fin Q → BitString Cap₁ := fun i =>
          Tr₁.evolve encRing (((y.val * Q + i.1 : ℕ) : Site (N * Q))) (n * U)
        ϕ.dec blk = some (M.Tr.evolve ξ y n) ∧
        blockInput blk = M.input (ξ y) ∧
        blockOutput blk = M.output (M.Tr.evolve ξ y n)) := by
  have hA : 0 < Fintype.card A := by
    have : Nonempty A := ⟨M.allStar⟩
    exact Fintype.card_pos
  obtain ⟨Cap₁, Q, U, hQ, hU, Tr₁, ϕ, hOF, _, _, hinf, hring⟩ :=
    theorem_9_3_bitString_sim_univ hA M.Tr
  have hinp_pres : ∀ {m : ℕ} (ξ : Config m A) (y : Site m) (n : ℕ),
      M.input (M.Tr.evolve ξ y n) = M.input (ξ y) := by
    intro m ξ y n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [DetTr.evolve_succ]
      simp only [DetTr.intended, M.input_preserved, ih]
  let blockInput : (Fin Q → BitString Cap₁) → StdSym :=
    fun blk => match ϕ.dec blk with | some a => M.input a | none => .star
  let blockOutput : (Fin Q → BitString Cap₁) → StdSym :=
    fun blk => match ϕ.dec blk with | some a => M.output a | none => .star
  refine ⟨Cap₁, Q, U, hQ, hU, Tr₁, ϕ, blockInput, blockOutput, hOF, ?_, ?_⟩
  · intro ξ n y
    dsimp only [blockInput, blockOutput]
    have hblk : (fun i : Fin Q =>
        Tr₁.evolve (m := 0) (fun (z : ℤ) => ϕ.enc (some (ξ (z / (Q : ℤ))))
          ⟨(z % (Q : ℤ)).toNat, by
            have hQp : (0 : ℤ) < (Q : ℤ) := by omega
            have := Int.emod_nonneg z hQp.ne'
            have := Int.emod_lt_of_pos z hQp
            omega⟩) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U)) =
        ϕ.enc (some (M.Tr.evolve ξ y n)) := by
      funext i; exact hinf ξ n y i
    rw [hblk, ϕ.dec_enc]
    exact ⟨rfl, hinp_pres ξ y n, rfl⟩
  · intro N hN ξ n y
    dsimp only [blockInput, blockOutput]
    have hblk : (fun i : Fin Q =>
        Tr₁.evolve (encodeAlignedMod (by omega : 0 < Q) (fun a j => ϕ.enc (some a) j) ξ)
          (((y.val * Q + i.1 : ℕ) : Site (N * Q))) (n * U)) =
        ϕ.enc (some (M.Tr.evolve ξ y n)) := by
      funext i; exact hring N hN ξ n y i
    rw [hblk, ϕ.dec_enc]
    exact ⟨rfl, hinp_pres ξ y n, rfl⟩

end BlockCodeCompilation

/-! ### 3. Concrete Multi-Level `Sec05.HierarchicalCode` on `MainTheorems.Q_nat` & `B_nat` -/

section ConcreteHierarchicalCode

/-- Helper: `2 + Nat.clog 2 (Q_nat R_nat (k + 2)) ≤ Q_nat R_nat (k + 1)` for `R_nat ≥ 960`.
This guarantees that the parent address (`Fin (Q_nat R_nat (k + 2))`) fits strictly inside the
1-bit-per-cell header track of a colony of `Q_nat R_nat (k + 1)` cells (leaving addresses `0, 1`
free for `hdrBit` and `IsFitted` compatibility!). -/
theorem two_add_clog_Q_succ_le_Q {R_nat : ℕ} (hR : 960 ≤ R_nat) (k : ℕ) :
    2 + Nat.clog 2 (Q_nat R_nat (k + 2)) ≤ Q_nat R_nat (k + 1) := by
  unfold Q_nat
  -- Step 1: `R_nat < 2 ^ R_nat`, so `R_nat ^ (k + 5) ≤ 2 ^ (R_nat * (k + 5))`
  have hlt2 : ∀ n : ℕ, n < 2 ^ n := fun _ => Nat.lt_two_pow_self
  have hpow_le : R_nat ^ (k + 5) ≤ 2 ^ (R_nat * (k + 5)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt (hlt2 R_nat)) (k + 5)
  have hclog : Nat.clog 2 (R_nat ^ (k + 5)) ≤ R_nat * (k + 5) :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hpow_le
  -- Step 2: `2 + R_nat * (k + 5) ≤ R_nat ^ (k + 4)` by induction on `k`
  have hdom : ∀ m : ℕ, 2 + R_nat * (m + 5) ≤ R_nat ^ (m + 4) := by
    intro m
    induction m with
    | zero =>
      have hsq : 960 * R_nat ≤ R_nat * R_nat := Nat.mul_le_mul_right R_nat hR
      have h4 : R_nat * R_nat ≤ R_nat ^ 4 := by
        calc R_nat * R_nat = R_nat ^ 2 := by ring
          _ ≤ R_nat ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [zero_add]
      omega
    | succ j ih =>
      have h1 : R_nat ^ (j + 1 + 4) = R_nat ^ (j + 4) * R_nat := by
        rw [show j + 1 + 4 = (j + 4) + 1 by omega, pow_succ]
      rw [h1]
      have h2 : 1 ≤ R_nat ^ (j + 4) := Nat.one_le_pow _ _ (by omega)
      nlinarith
  have hdomk := hdom k
  have hk2 : k + 2 + 3 = k + 5 := by omega
  have hk1 : k + 1 + 3 = k + 4 := by omega
  rw [hk2, hk1]
  omega

/-- Concrete non-vacant level-`k` cell state (aligned with Gács level `k + 1` of
`MainTheorems.natParamsShift2 R_nat hR`):
- `addr`: colony address in `Fin (Q_nat R_nat (k + 1))` (giving verbatim `OverlapFree`),
- `hdrBit`: 1-bit header track carrying the parent colony's `hdrBit` (at addresses `0, 1`) and
  binary-encoded parent address (at addresses `2, ..., 2 + clog 2 Q_{k+2} - 1`),
- `data`: `c₀_nat * B_nat R_nat (k + 1)` payload bits (aggregating cleanly across `Q_nat R_nat (k + 1)`
  cells into `c₀_nat * B_nat R_nat (k + 2)` bits at level `k + 1`!). -/
structure LiveLevelCell (R_nat c₀_nat k : ℕ) where
  addr   : Fin (Q_nat R_nat (k + 1))
  hdrBit : Bool
  data   : BitString (c₀_nat * B_nat R_nat (k + 1))
  deriving DecidableEq

/-- Full level-`k` state space with unique vacant state `none`. -/
abbrev LevelState (R_nat c₀_nat k : ℕ) : Type := Option (LiveLevelCell R_nat c₀_nat k)

/-- Equivalence between `LiveLevelCell R_nat c₀_nat k` and a concrete finite product. -/
def liveLevelCellEquiv (R_nat c₀_nat k : ℕ) :
    LiveLevelCell R_nat c₀_nat k ≃
      Fin (Q_nat R_nat (k + 1)) × Bool × BitString (c₀_nat * B_nat R_nat (k + 1)) where
  toFun c := (c.addr, c.hdrBit, c.data)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLiveLevelCell (R_nat c₀_nat k : ℕ) :
    Fintype (LiveLevelCell R_nat c₀_nat k) :=
  Fintype.ofEquiv _ (liveLevelCellEquiv R_nat c₀_nat k).symm

/-- Exact cardinality of `LevelState R_nat c₀_nat k`:
`|LevelState k| = 1 + 2 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1))`. -/
theorem card_levelState (R_nat c₀_nat k : ℕ) :
    Fintype.card (LevelState R_nat c₀_nat k) =
      1 + 2 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1)) := by
  rw [Fintype.card_option, Fintype.card_congr (liveLevelCellEquiv R_nat c₀_nat k)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
  ring

/-- Exact natural-number body-size step identity `B_nat R_nat (k + 2) = Q_nat R_nat (k + 1) * B_nat R_nat (k + 1)`. -/
theorem B_nat_succ_eq (R_nat k : ℕ) :
    B_nat R_nat (k + 2) = Q_nat R_nat (k + 1) * B_nat R_nat (k + 1) := by
  change B_nat R_nat (k + 1) * Q_nat R_nat (k + 1) = Q_nat R_nat (k + 1) * B_nat R_nat (k + 1)
  exact mul_comm _ _

/-- Bit-slice helper: index `i * stride + j < Q * stride` mapped to `c₀_nat * B_nat (k + 2)`. -/
private theorem slice_idx_lt {R_nat c₀_nat k : ℕ}
    (i : Fin (Q_nat R_nat (k + 1))) (j : Fin (c₀_nat * B_nat R_nat (k + 1))) :
    i.1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1 < c₀_nat * B_nat R_nat (k + 2) := by
  rw [B_nat_succ_eq]
  have h1 : (i.1 + 1) * (c₀_nat * B_nat R_nat (k + 1)) ≤
      Q_nat R_nat (k + 1) * (c₀_nat * B_nat R_nat (k + 1)) :=
    Nat.mul_le_mul_right _ i.2
  have h2 : c₀_nat * (Q_nat R_nat (k + 1) * B_nat R_nat (k + 1)) =
      Q_nat R_nat (k + 1) * (c₀_nat * B_nat R_nat (k + 1)) := by ring
  rw [h2]
  have hj := j.2
  have h3 : (i.1 + 1) * (c₀_nat * B_nat R_nat (k + 1)) =
      i.1 * (c₀_nat * B_nat R_nat (k + 1)) + c₀_nat * B_nat R_nat (k + 1) := by ring
  omega

/-- Concrete level-`k` block code encoding `LevelState R_nat c₀_nat (k + 1)` into length-`Q_{k+1}`
blocks of `LevelState R_nat c₀_nat k`, with:
- address stamp `addr = i` (giving verbatim `Sec04.BlockCode.OverlapFree`),
- header bit `hdrBit` preserving address `0` and `1` identically (`IsFitted`-friendly!) and
  storing `u.addr` in binary at addresses `2, ..., 2 + clog 2 Q_{k+2} - 1`,
- exact payload slicing `data` across the `Q_{k+1}` cells. -/
def levelBlockCode (R_nat : ℕ) (hR : 960 ≤ R_nat) (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ) :
    BlockCode (LevelState R_nat c₀_nat k) (LevelState R_nat c₀_nat (k + 1)) (Q_nat R_nat (k + 1)) where
  enc
    | none => fun _ => none
    | some u => fun i =>
        let wAddr := Nat.clog 2 (Q_nat R_nat (k + 2))
        let hbit : Bool :=
          if i.1 < 2 then u.hdrBit
          else if i.1 < 2 + wAddr then u.addr.1.testBit (i.1 - 2)
          else false
        some
          { addr := i
            hdrBit := hbit
            data := fun j => u.data ⟨i.1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1, slice_idx_lt i j⟩ }
  dec blk :=
    if hAll : ∀ i : Fin (Q_nat R_nat (k + 1)),
        ∃ c : LiveLevelCell R_nat c₀_nat k, blk i = some c ∧ c.addr = i then
      let getCell (i : Fin (Q_nat R_nat (k + 1))) : LiveLevelCell R_nat c₀_nat k :=
        match blk i with
        | some c => c
        | none   => ⟨i, false, fun _ => false⟩
      let wAddr := Nat.clog 2 (Q_nat R_nat (k + 2))
      have hFit : 2 + wAddr ≤ Q_nat R_nat (k + 1) := two_add_clog_Q_succ_le_Q hR k
      let aVal : ℕ :=
        bitsToNat (Cap := wAddr) (fun j => bitToStdSym (getCell ⟨2 + j.1, by omega⟩).hdrBit)
      if ha : aVal < Q_nat R_nat (k + 2) then
        let stride := c₀_nat * B_nat R_nat (k + 1)
        have hstride_pos : 0 < stride := Nat.mul_pos hc₀ (B_nat_pos hR (k + 1))
        let hQ0 : 0 < Q_nat R_nat (k + 1) := Q_nat_pos hR (k + 1)
        some
          { addr := ⟨aVal, ha⟩
            hdrBit := (getCell ⟨0, hQ0⟩).hdrBit
            data := fun idx =>
              have hq_lt : idx.1 / stride < Q_nat R_nat (k + 1) := by
                have hlt : idx.1 < stride * Q_nat R_nat (k + 1) :=
                  lt_of_lt_of_le idx.2 (le_of_eq (by rw [B_nat_succ_eq]; dsimp [stride]; ring))
                exact Nat.div_lt_of_lt_mul hlt
              (getCell ⟨idx.1 / stride, hq_lt⟩).data ⟨idx.1 % stride, Nat.mod_lt _ hstride_pos⟩ }
      else none
    else none
  vacant := {none}
  vac := none
  vac_mem := rfl
  dec_enc r := by
    cases r with
    | none =>
      have hQ0 : 0 < Q_nat R_nat (k + 1) := Q_nat_pos hR (k + 1)
      have hnot : ¬ (∀ i : Fin (Q_nat R_nat (k + 1)),
          ∃ c : LiveLevelCell R_nat c₀_nat k, (none : LevelState R_nat c₀_nat k) = some c ∧ c.addr = i) := by
        intro h
        obtain ⟨c, hc, _⟩ := h ⟨0, hQ0⟩
        cases hc
      dsimp only
      simp only [hnot, ↓reduceDIte]
    | some u =>
      have hAll : ∀ i : Fin (Q_nat R_nat (k + 1)),
          ∃ c : LiveLevelCell R_nat c₀_nat k,
            (some
              { addr := i
                hdrBit :=
                  if i.1 < 2 then u.hdrBit
                  else if i.1 < 2 + Nat.clog 2 (Q_nat R_nat (k + 2)) then u.addr.1.testBit (i.1 - 2)
                  else false
                data := fun j => u.data ⟨i.1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1, slice_idx_lt i j⟩ } :
                LevelState R_nat c₀_nat k) = some c ∧ c.addr = i :=
        fun i => ⟨_, rfl, rfl⟩
      dsimp only
      set wAddr := Nat.clog 2 (Q_nat R_nat (k + 2))
      have ha_rec :
          bitsToNat (Cap := wAddr) (fun j => bitToStdSym
            (if 2 + j.1 < 2 then u.hdrBit
             else if 2 + j.1 < 2 + wAddr then u.addr.1.testBit (2 + j.1 - 2)
             else false)) = u.addr.1 := by
        have hfun : (fun j : Fin wAddr => bitToStdSym
            (if 2 + j.1 < 2 then u.hdrBit
             else if 2 + j.1 < 2 + wAddr then u.addr.1.testBit (2 + j.1 - 2)
             else false)) = natToBits wAddr u.addr.1 := by
          funext j
          have hj : j.1 < wAddr := j.2
          simp only [show ¬ (2 + j.1 < 2) by omega, show 2 + j.1 < 2 + wAddr by omega,
                     ↓reduceIte, show 2 + j.1 - 2 = j.1 by omega, natToBits]
          cases u.addr.1.testBit j.1 <;> rfl
        rw [hfun]
        have hlt2 : u.addr.1 < 2 ^ wAddr :=
          lt_of_lt_of_le u.addr.2 (Nat.le_pow_clog (by norm_num) _)
        exact bitsToNat_natToBits wAddr u.addr.1 hlt2
      have ha_lt : bitsToNat (Cap := wAddr) (fun j => bitToStdSym
            (if 2 + j.1 < 2 then u.hdrBit
             else if 2 + j.1 < 2 + wAddr then u.addr.1.testBit (2 + j.1 - 2)
             else false)) < Q_nat R_nat (k + 2) := by
        rw [ha_rec]; exact u.addr.2
      rw [dite_eq_left_of_eq_true (eq_true hAll), dite_eq_left_of_eq_true (eq_true ha_lt)]
      congr 1
      cases u with
      | mk addr hdrBit data =>
        simp only [LiveLevelCell.mk.injEq]
        refine ⟨Fin.ext ha_rec, ?_, ?_⟩
        · simp
        · funext idx
          apply congrArg data
          apply Fin.ext
          dsimp only
          have hdm := Nat.div_add_mod idx.1 (c₀_nat * B_nat R_nat (k + 1))
          rw [mul_comm] at hdm
          exact hdm

/-- **Verbatim `Sec04.BlockCode.OverlapFree` at EVERY level `k`!** -/
theorem levelBlockCode_overlapFree (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ) :
    (levelBlockCode R_nat hR c₀_nat hc₀ k).OverlapFree := by
  refine overlapFree_of_addrStamp _ (fun c => c.map LiveLevelCell.addr) ?_
  intro blk hacc i
  have hAll : ∀ j : Fin (Q_nat R_nat (k + 1)),
      ∃ c : LiveLevelCell R_nat c₀_nat k, blk j = some c ∧ c.addr = j := by
    by_contra hnot
    apply hacc
    change (levelBlockCode R_nat hR c₀_nat hc₀ k).dec blk = none
    unfold levelBlockCode
    simp [hnot]
  obtain ⟨c, hc, haddr⟩ := hAll i
  simp [hc, haddr]

/-- **Equation (4.1) Data-Field Aggregation (`Sec05.AmplifierSystem.agg_eq`):**
Equal `data` (and liveness) on `u, v : LevelState (k + 1)` forces equal `data` at every address
`a : Fin (Q_nat R_nat (k + 1))` of their codewords! -/
theorem levelBlockCode_agg_eq (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ)
    (u v : LevelState R_nat c₀_nat (k + 1))
    (huv : u.map LiveLevelCell.data = v.map LiveLevelCell.data)
    (a : Fin (Q_nat R_nat (k + 1))) :
    ((levelBlockCode R_nat hR c₀_nat hc₀ k).enc u a).map LiveLevelCell.data =
      ((levelBlockCode R_nat hR c₀_nat hc₀ k).enc v a).map LiveLevelCell.data := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some _ => simp at huv
  | some cu =>
    cases v with
    | none => simp at huv
    | some cv =>
      have hdata : cu.data = cv.data := Option.some.inj huv
      simp [levelBlockCode, hdata]

/-- **Concrete Multi-Level `Sec05.HierarchicalCode` on `MainTheorems.Q_nat` & `B_nat`:** -/
def colonyHierarchicalCode (R_nat : ℕ) (hR : 960 ≤ R_nat) (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) :
    HierarchicalCode where
  S k := LevelState R_nat c₀_nat k
  Q k := Q_nat R_nat (k + 1)
  hQ k := by
    have h1 : R_nat ≤ Q_nat R_nat (k + 1) := by
      unfold Q_nat
      calc R_nat = R_nat ^ 1 := (pow_one R_nat).symm
        _ ≤ R_nat ^ (k + 1 + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  ϕ k := levelBlockCode R_nat hR c₀_nat hc₀ k

theorem colonyHierarchicalCode_Q (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ) :
    (colonyHierarchicalCode R_nat hR c₀_nat hc₀).Q k = Q_nat R_nat (k + 1) := rfl

/-- Exact body-size match: `(colonyHierarchicalCode ...).B k = B_nat R_nat (k + 1)`
and casts to `(MainTheorems.natParamsShift2 R_nat hR).B (k + 1)` for EVERY `k : ℕ`! -/
theorem colonyHierarchicalCode_B (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ) :
    (colonyHierarchicalCode R_nat hR c₀_nat hc₀).B k = B_nat R_nat (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change Q_nat R_nat (m + 1) * (colonyHierarchicalCode R_nat hR c₀_nat hc₀).B m =
      B_nat R_nat (m + 2)
    rw [ih, B_nat_succ_eq]

theorem colonyHierarchicalCode_B_cast (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ) :
    (((colonyHierarchicalCode R_nat hR c₀_nat hc₀).B k : ℕ) : ℝ) =
      (natParamsShift2 R_nat hR).B (k + 1) := by
  rw [colonyHierarchicalCode_B, B_nat_cast]

/-- **Constructive `IsFitted` Sequence for ANY Infinite Binary-Block Message `ρ : ℤ → BitString c₀_nat`:**
Places the origin-containing cell at address `1` with `hdrBit = false` and stores the slice of `ρ`
over `[originBase k, originBase k + B_k)` inside `data`. -/
def fittedSeqOfMsg (R_nat : ℕ) (hR : 960 ≤ R_nat) (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat)
    (ρ : ℤ → BitString c₀_nat) (k : ℕ) :
    (colonyHierarchicalCode R_nat hR c₀_nat hc₀).S k :=
  let H := colonyHierarchicalCode R_nat hR c₀_nat hc₀
  have hQ3 : 3 ≤ Q_nat R_nat (k + 1) := H.hQ k
  some
    { addr := ⟨1, by omega⟩
      hdrBit := false
      data := fun idx =>
        ρ (H.originBase k + ((idx.1 / c₀_nat : ℕ) : ℤ))
          ⟨idx.1 % c₀_nat, Nat.mod_lt idx.1 hc₀⟩ }

/-- Every `fittedSeqOfMsg ρ` is non-vacant at every level `k`. -/
theorem fittedSeqOfMsg_nonvac (R_nat : ℕ) (hR : 960 ≤ R_nat) (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat)
    (ρ : ℤ → BitString c₀_nat) (k : ℕ) :
    fittedSeqOfMsg R_nat hR c₀_nat hc₀ ρ k ≠ none :=
  Option.some_ne_none _

/-- **Exact `Sec05.HierarchicalCode.IsFitted` Proof:**
For every infinite message `ρ : ℤ → BitString c₀_nat`, `fittedSeqOfMsg ρ` is fitted to
`colonyHierarchicalCode R_nat hR c₀_nat hc₀`! -/
theorem fittedSeqOfMsg_isFitted (R_nat : ℕ) (hR : 960 ≤ R_nat) (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat)
    (ρ : ℤ → BitString c₀_nat) :
    (colonyHierarchicalCode R_nat hR c₀_nat hc₀).IsFitted
      (fittedSeqOfMsg R_nat hR c₀_nat hc₀ ρ) := by
  intro k
  let H := colonyHierarchicalCode R_nat hR c₀_nat hc₀
  have hQ3 : 3 ≤ Q_nat R_nat (k + 1) := H.hQ k
  change (levelBlockCode R_nat hR c₀_nat hc₀ k).enc
      (fittedSeqOfMsg R_nat hR c₀_nat hc₀ ρ (k + 1)) ⟨1, by omega⟩ =
    fittedSeqOfMsg R_nat hR c₀_nat hc₀ ρ k
  unfold levelBlockCode fittedSeqOfMsg
  dsimp only
  congr 1
  simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, LiveLevelCell.mk.injEq, true_and]
  funext j
  have hdiv : (1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1) / c₀_nat =
      B_nat R_nat (k + 1) + j.1 / c₀_nat := by
    rw [one_mul, Nat.mul_add_div hc₀]
  have hmod : (1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1) % c₀_nat = j.1 % c₀_nat := by
    rw [one_mul, Nat.mul_add_mod]
  have hbase : H.originBase (k + 1) + ((B_nat R_nat (k + 1) : ℕ) : ℤ) = H.originBase k := by
    have hstep := H.originBase_step k
    rw [colonyHierarchicalCode_B] at hstep
    exact hstep.symm
  have hsite : H.originBase (k + 1) +
      (((1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1) / c₀_nat : ℕ) : ℤ) =
      H.originBase k + ((j.1 / c₀_nat : ℕ) : ℤ) := by
    rw [hdiv]
    push_cast
    linarith
  have hfin : (⟨(1 * (c₀_nat * B_nat R_nat (k + 1)) + j.1) % c₀_nat, Nat.mod_lt _ hc₀⟩ : Fin c₀_nat) =
      ⟨j.1 % c₀_nat, Nat.mod_lt _ hc₀⟩ := Fin.ext hmod
  rw [hsite, hfin]

/-- Expanding `fittedSeqOfMsg ρ k` down to level `0` at offset `j < B_k` recovers the exact
level-0 cell whose `data` equals `ρ (originBase k + j)`! -/
theorem fittedSeqOfMsg_expand_recovers (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (ρ : ℤ → BitString c₀_nat) :
    ∀ (k j : ℕ) (hj : j < (colonyHierarchicalCode R_nat hR c₀_nat hc₀).B k /
        (colonyHierarchicalCode R_nat hR c₀_nat hc₀).B 0),
      ((colonyHierarchicalCode R_nat hR c₀_nat hc₀).expandBlock (Nat.zero_le k)
        (fittedSeqOfMsg R_nat hR c₀_nat hc₀ ρ k) j hj).map LiveLevelCell.data =
        some (fun b : Fin (c₀_nat * B_nat R_nat 1) =>
          ρ ((colonyHierarchicalCode R_nat hR c₀_nat hc₀).originBase k + (j : ℤ))
            ⟨b.1, by simpa [B_nat] using b.2⟩) := by
  let H := colonyHierarchicalCode R_nat hR c₀_nat hc₀
  -- Prove a stronger invariant for all `(k, u)` where `u.data` holds `ρ` starting at any base `x₀`!
  have hgen : ∀ (k : ℕ) (x₀ : ℤ) (a : Fin (Q_nat R_nat (k + 1))) (hb : Bool)
      (j : ℕ) (hj : j < H.B k / H.B 0),
      let u : H.S k :=
        some ⟨a, hb, fun idx => ρ (x₀ + ((idx.1 / c₀_nat : ℕ) : ℤ))
          ⟨idx.1 % c₀_nat, Nat.mod_lt _ hc₀⟩⟩
      (H.expandBlock (Nat.zero_le k) u j hj).map LiveLevelCell.data =
        some (fun b : Fin (c₀_nat * B_nat R_nat 1) =>
          ρ (x₀ + (j : ℤ)) ⟨b.1, by simpa [B_nat] using b.2⟩) := by
    intro k
    induction k with
    | zero =>
      intro x₀ a hb j hj
      have hj0 : j = 0 := by
        change j < 1 / 1 at hj; omega
      subst hj0
      simp only [HierarchicalCode.expandBlock, Option.map_some, Option.some.injEq]
      funext b
      have hb_lt : b.1 < c₀_nat := by simpa [B_nat] using b.2
      simp [Nat.div_eq_of_lt hb_lt, Nat.mod_eq_of_lt hb_lt]
    | succ m ih =>
      intro x₀ a hb j hj u
      rw [HierarchicalCode.expandBlock]
      simp only [show (0 : ℕ) ≠ m + 1 by omega, dite_false]
      have hB0 : H.B 0 = 1 := rfl
      set stride := H.B m / H.B 0
      have hstride_eq : stride = B_nat R_nat (m + 1) := by
        dsimp only [stride]; rw [hB0, Nat.div_one, colonyHierarchicalCode_B]
      have hstride_pos : 0 < stride := by
        rw [hstride_eq]; exact B_nat_pos hR (m + 1)
      have hq_lt : j / stride < H.Q m := by
        have hdiv := H.B_div_succ (Nat.zero_le m)
        rw [hdiv] at hj
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : j % stride < stride := Nat.mod_lt j hstride_pos
      -- Rewrite the encoded child cell in the exact form of `ih` with base `x₀ + (j / stride) * B_m`!
      have henc_data : (fun idx : Fin (c₀_nat * B_nat R_nat (m + 1)) =>
          ρ (x₀ + (((j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) / c₀_nat : ℕ) : ℤ))
            ⟨(j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) % c₀_nat, Nat.mod_lt _ hc₀⟩) =
          (fun idx : Fin (c₀_nat * B_nat R_nat (m + 1)) =>
            ρ ((x₀ + ((j / stride : ℕ) : ℤ) * ((B_nat R_nat (m + 1) : ℕ) : ℤ)) +
                ((idx.1 / c₀_nat : ℕ) : ℤ))
              ⟨idx.1 % c₀_nat, Nat.mod_lt _ hc₀⟩) := by
        funext idx
        have hmul : j / stride * (c₀_nat * B_nat R_nat (m + 1)) =
            c₀_nat * (j / stride * B_nat R_nat (m + 1)) := by ring
        have hdiv_i : (j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) / c₀_nat =
            j / stride * B_nat R_nat (m + 1) + idx.1 / c₀_nat := by
          rw [hmul, Nat.mul_add_div hc₀]
        have hmod_i : (j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) % c₀_nat =
            idx.1 % c₀_nat := by
          rw [hmul, Nat.mul_add_mod]
        have hsite : x₀ + (((j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) / c₀_nat : ℕ) : ℤ) =
            (x₀ + ((j / stride : ℕ) : ℤ) * ((B_nat R_nat (m + 1) : ℕ) : ℤ)) +
              ((idx.1 / c₀_nat : ℕ) : ℤ) := by
          rw [hdiv_i]; push_cast; ring
        have hfin : (⟨(j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) % c₀_nat,
              Nat.mod_lt _ hc₀⟩ : Fin c₀_nat) =
            ⟨idx.1 % c₀_nat, Nat.mod_lt _ hc₀⟩ := Fin.ext hmod_i
        rw [hsite, hfin]
      change (H.expandBlock (Nat.zero_le m)
        (some ⟨⟨j / stride, hq_lt⟩, _, fun idx =>
          ρ (x₀ + (((j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) / c₀_nat : ℕ) : ℤ))
            ⟨(j / stride * (c₀_nat * B_nat R_nat (m + 1)) + idx.1) % c₀_nat, Nat.mod_lt _ hc₀⟩⟩)
        (j % stride) hr_lt).map LiveLevelCell.data = _
      rw [henc_data]
      rw [ih (x₀ + ((j / stride : ℕ) : ℤ) * ((B_nat R_nat (m + 1) : ℕ) : ℤ)) ⟨j / stride, hq_lt⟩ _ (j % stride) hr_lt]
      have hdm : ((j / stride : ℕ) : ℤ) * ((B_nat R_nat (m + 1) : ℕ) : ℤ) + ((j % stride : ℕ) : ℤ) =
          (j : ℤ) := by
        rw [← hstride_eq]
        have hnat : (j / stride) * stride + j % stride = j := by
          have := Nat.div_add_mod j stride; linarith
        exact_mod_cast hnat
      have harg : x₀ + ((j / stride : ℕ) : ℤ) * ((B_nat R_nat (m + 1) : ℕ) : ℤ) + ((j % stride : ℕ) : ℤ) =
          x₀ + (j : ℤ) := by linarith
      simp only [harg]
  intro k j hj
  have hQ3 : 3 ≤ Q_nat R_nat (k + 1) := H.hQ k
  exact hgen k (H.originBase k) ⟨1, by omega⟩ false j hj

/-! ### 4. `Sec11.Params.lemma_11_6` Capacity Bounds & Export Bundle for `MainTheorems` -/

/-- Natural-number capacity `⌊(natParamsShift2 R_nat hR).Cap (k + 1)⌋₊` at level `k + 1`. -/
noncomputable def levelCapNat (R_nat : ℕ) (hR : 960 ≤ R_nat) (k : ℕ) : ℕ :=
  Nat.floor ((natParamsShift2 R_nat hR).Cap (k + 1))

/-- **Exact Level-`k` Capacity Bound:**
For every `R_nat ≥ 960`, every `1 ≤ c₀_nat ≤ R_nat ^ 2`, and **every** level `k : ℕ`,
the finite state space `LevelState R_nat c₀_nat k` fits strictly inside the `Sec11.Params.Cap (k + 1)`
bit budget of `MainTheorems.natParamsShift2 R_nat hR`:
1. `Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k)) ≤ p.Cap (k + 1) - 1`, and
2. `Fintype.card (LevelState R_nat c₀_nat k) ≤ 2 ^ levelCapNat R_nat hR k`! -/
theorem card_levelState_le_two_pow_Cap {R_nat : ℕ} (hR : 960 ≤ R_nat)
    {c₀_nat : ℕ} (hc₀_le : c₀_nat ≤ R_nat ^ 2) (k : ℕ) :
    Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤
      (natParamsShift2 R_nat hR).Cap (k + 1) - 1 ∧
    Fintype.card (LevelState R_nat c₀_nat k) ≤ 2 ^ levelCapNat R_nat hR k := by
  let p := natParamsShift2 R_nat hR
  have hR_real : (960 : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R_nat : ℝ) := by linarith
  have hlogR_ge1 : (1 : ℝ) ≤ Real.logb 2 (R_nat : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hR_pos]
    norm_num; linarith
  have hB_pos_nat : 1 ≤ B_nat R_nat (k + 1) := B_nat_pos hR (k + 1)
  have hB_ge1 : (1 : ℝ) ≤ (B_nat R_nat (k + 1) : ℝ) := by exact_mod_cast hB_pos_nat
  -- Step 1: `k + 6 ≤ R_nat * B_nat R_nat (k + 1)` by induction on `k`
  have hk6_le : ∀ m : ℕ, m + 6 ≤ R_nat * B_nat R_nat (m + 1) := by
    intro m
    induction m with
    | zero => simp [B_nat]; omega
    | succ j ih =>
      rw [B_nat_succ_eq]
      have hQ_ge : 2 ≤ Q_nat R_nat (j + 1) := by
        have h1 : R_nat ≤ Q_nat R_nat (j + 1) := by
          unfold Q_nat
          calc R_nat = R_nat ^ 1 := (pow_one R_nat).symm
            _ ≤ R_nat ^ (j + 1 + 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hmul : 2 * (R_nat * B_nat R_nat (j + 1)) ≤
          R_nat * (Q_nat R_nat (j + 1) * B_nat R_nat (j + 1)) := by
        have : R_nat * (Q_nat R_nat (j + 1) * B_nat R_nat (j + 1)) =
            Q_nat R_nat (j + 1) * (R_nat * B_nat R_nat (j + 1)) := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ hQ_ge
      omega
  have hk6_real : ((k : ℝ) + 6) ≤ (R_nat : ℝ) * (B_nat R_nat (k + 1) : ℝ) := by
    exact_mod_cast hk6_le k
  -- Step 2: Upper-bound `card (LevelState ... k) ≤ 4 * R_nat ^ (k + 4) * 2 ^ (c₀_nat * B_{k+1})`
  have hcard_le_nat : Fintype.card (LevelState R_nat c₀_nat k) ≤
      4 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1)) := by
    rw [card_levelState]
    have h1 : 1 ≤ 2 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1)) := by
      have := Q_nat_pos hR (k + 1)
      have := Nat.one_le_pow (c₀_nat * B_nat R_nat (k + 1)) 2 (by norm_num)
      nlinarith
    have h2 : 4 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1)) =
        2 * (2 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1))) := by ring
    omega
  have hcard_pos_real : (0 : ℝ) < (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) := by
    rw [card_levelState]; positivity
  have hcard_le_real : (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤
      (2 : ℝ) ^ (2 : ℕ) * (R_nat : ℝ) ^ (k + 4) * (2 : ℝ) ^ (c₀_nat * B_nat R_nat (k + 1)) := by
    have h1 : (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤
        ((4 * Q_nat R_nat (k + 1) * 2 ^ (c₀_nat * B_nat R_nat (k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le_nat
    unfold Q_nat at h1
    push_cast at h1
    simpa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, show k + 1 + 3 = k + 4 by omega] using h1
  -- Step 3: Take `Real.logb 2`
  have hlog_le : Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤
      2 + ((k + 4 : ℕ) : ℝ) * Real.logb 2 (R_nat : ℝ) +
        ((c₀_nat * B_nat R_nat (k + 1) : ℕ) : ℝ) := by
    have hrhs_pos : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ) * (R_nat : ℝ) ^ (k + 4) *
        (2 : ℝ) ^ (c₀_nat * B_nat R_nat (k + 1)) := by positivity
    calc Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ) * (R_nat : ℝ) ^ (k + 4) *
            (2 : ℝ) ^ (c₀_nat * B_nat R_nat (k + 1))) :=
          Real.logb_le_logb_of_le (by norm_num) hcard_pos_real hcard_le_real
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ) * (R_nat : ℝ) ^ (k + 4)) +
            Real.logb 2 ((2 : ℝ) ^ (c₀_nat * B_nat R_nat (k + 1))) := by
          rw [Real.logb_mul (by positivity) (by positivity)]
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) + Real.logb 2 ((R_nat : ℝ) ^ (k + 4)) +
            Real.logb 2 ((2 : ℝ) ^ (c₀_nat * B_nat R_nat (k + 1))) := by
          rw [Real.logb_mul (by positivity) (by positivity)]
      _ = 2 + ((k + 4 : ℕ) : ℝ) * Real.logb 2 (R_nat : ℝ) +
            ((c₀_nat * B_nat R_nat (k + 1) : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
  -- Step 4: Compare against `p.Cap (k + 1) - 1`
  have hp_c0 : p.c₀ = 6 * (R_nat : ℝ) ^ 2 * Real.logb 2 (R_nat : ℝ) + 1 := by
    dsimp only [p, natParamsShift2]
    rw [Real.logb_pow]
    push_cast
    ring
  have hp_Cap_ge : p.c₀ * (B_nat R_nat (k + 1) : ℝ) ≤ p.Cap (k + 1) := by
    unfold Sec11.Params.Cap
    rw [← B_nat_cast R_nat hR (k + 1)]
    have hδ : 0 < p.delta (k + 1) := p.delta_pos (by omega)
    have hprod : 0 < p.c₀ * (B_nat R_nat (k + 1) : ℝ) := mul_pos p.hc₀ (by linarith)
    nlinarith
  have hc0_le_real : (c₀_nat : ℝ) ≤ (R_nat : ℝ) ^ 2 := by exact_mod_cast hc₀_le
  have hlog_bound : Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤ p.Cap (k + 1) - 1 := by
    have h1 : 2 + ((k + 4 : ℕ) : ℝ) * Real.logb 2 (R_nat : ℝ) ≤
        ((k : ℝ) + 6) * Real.logb 2 (R_nat : ℝ) := by
      push_cast; nlinarith
    have h2 : ((k : ℝ) + 6) * Real.logb 2 (R_nat : ℝ) ≤
        (R_nat : ℝ) * (B_nat R_nat (k + 1) : ℝ) * Real.logb 2 (R_nat : ℝ) := by
      nlinarith
    have h3 : ((c₀_nat * B_nat R_nat (k + 1) : ℕ) : ℝ) ≤
        (R_nat : ℝ) ^ 2 * (B_nat R_nat (k + 1) : ℝ) * Real.logb 2 (R_nat : ℝ) := by
      push_cast
      have h3a : (c₀_nat : ℝ) * (B_nat R_nat (k + 1) : ℝ) ≤
          (R_nat : ℝ) ^ 2 * (B_nat R_nat (k + 1) : ℝ) := by nlinarith
      have h3b : 0 ≤ (R_nat : ℝ) ^ 2 * (B_nat R_nat (k + 1) : ℝ) := by positivity
      nlinarith
    have h4 : (R_nat : ℝ) * (B_nat R_nat (k + 1) : ℝ) * Real.logb 2 (R_nat : ℝ) ≤
        (R_nat : ℝ) ^ 2 * (B_nat R_nat (k + 1) : ℝ) * Real.logb 2 (R_nat : ℝ) := by
      have : (R_nat : ℝ) ≤ (R_nat : ℝ) ^ 2 := by nlinarith
      have hpos : 0 ≤ (B_nat R_nat (k + 1) : ℝ) * Real.logb 2 (R_nat : ℝ) := by nlinarith
      nlinarith
    have h5 : p.c₀ * (B_nat R_nat (k + 1) : ℝ) - 1 =
        6 * (R_nat : ℝ) ^ 2 * Real.logb 2 (R_nat : ℝ) * (B_nat R_nat (k + 1) : ℝ) +
          ((B_nat R_nat (k + 1) : ℝ) - 1) := by
      rw [hp_c0]; ring
    linarith
  refine ⟨hlog_bound, ?_⟩
  -- Step 5: Exponentiate `logb 2 card ≤ ⌊p.Cap (k + 1)⌋₊` to `card ≤ 2 ^ ⌊p.Cap (k + 1)⌋₊`
  have hCap_nonneg : 0 ≤ p.Cap (k + 1) := by
    have : 0 ≤ p.c₀ := p.hc₀.le
    nlinarith
  have hfloor_ge : p.Cap (k + 1) - 1 < (levelCapNat R_nat hR k : ℝ) := by
    unfold levelCapNat
    linarith [Nat.lt_floor_add_one (p.Cap (k + 1))]
  have hlog_le_floor : Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤
      (levelCapNat R_nat hR k : ℝ) := le_trans hlog_bound hfloor_ge.le
  have hrpow : (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤
      (2 : ℝ) ^ (levelCapNat R_nat hR k : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hcard_pos_real).mp hlog_le_floor
  rw [Real.rpow_natCast] at hrpow
  exact_mod_cast hrpow

/-- **Complete `Sec11.Params.lemma_11_6` + Concrete Hierarchy Capacity Bundle:**
Simultaneously delivers:
1. All parameter inequalities `(11.10)–(11.17)`, `λ < 2`, and `∑' ε''_{k+1} < 1 / R^2 < 1 / 6`
   of **Lemma 11.6** for `p = MainTheorems.natParamsShift2 R_nat hR`, AND
2. Exact concrete finite-alphabet hierarchy capacity (`|LevelState k| ≤ 2 ^ ⌊p.Cap (k + 1)⌋₊`),
   body-size (`H.B k = B_nat R_nat (k + 1)`), colony-size (`H.Q k = Q_nat R_nat (k + 1)`),
   `OverlapFree`, and `IsFitted` compatibility at **every** level `k : ℕ`! -/
theorem natParamsShift2_lemma_11_6_all_levels {R_nat : ℕ} (hR : 960 ≤ R_nat)
    {c₀_nat : ℕ} (hc₀_ge : 1 ≤ c₀_nat) (hc₀_le : c₀_nat ≤ R_nat ^ 2)
    {tLo₁ tHi₁ : ℝ} (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) :
    let p := natParamsShift2 R_nat hR
    let H := colonyHierarchicalCode R_nat hR c₀_nat hc₀_ge
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      p.lambda tLo₁ tHi₁ < 2 ∧
      -- Concrete hierarchy alignment & capacity at every level `k : ℕ` (Gács level `k + 1`)
      (∀ k : ℕ,
        H.Q k = Q_nat R_nat (k + 1) ∧
        H.B k = B_nat R_nat (k + 1) ∧
        ((H.B k : ℕ) : ℝ) = p.B (k + 1) ∧
        (H.ϕ k).OverlapFree ∧
        Fintype.card (LevelState R_nat c₀_nat k) ≤ 2 ^ levelCapNat R_nat hR k ∧
        Real.logb 2 (Fintype.card (LevelState R_nat c₀_nat k) : ℝ) ≤ p.Cap (k + 1) - 1) ∧
      -- Full Lemma 11.6 inequalities `(11.10)–(11.17)` for all `0 < ε ≤ ε₀` and all `k ≥ 1`
      (∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        Summable (fun k : ℕ => p.eps'' ε (k + 1)) ∧
        (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / p.R ^ 2 ∧
        (∑' k : ℕ, p.eps'' ε (k + 1)) < 1 / 6 ∧
        ∀ k : ℕ, 1 ≤ k →
          p.eps ε k ≤ ε ^ Params.decayExp k ∧
          p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
          p.Q k * p.Cap k ≥ p.Cap (k + 1) * (1 + p.delta (k + 1)) ∧
          p.w k * p.Cap k ≥ p.R * Real.logb 2 (p.U' k) ∧
          p.w k * p.Q k * p.Cap k > p.w (k + 1) * p.Cap (k + 1) ∧
          p.w (k + 1) * p.Q k ≥ p.R * (1 / p.w k + 1 / p.w (k + 1)) ∧
          p.U' k ≥ p.R * p.Q k / p.w k ∧
          (p.eps ε k) ^ (0.2 : ℝ) ≤ 1 / (p.R * p.Q k * p.U' k)) := by
  dsimp only
  obtain ⟨hshift, hR960, _, hc₀_ready⟩ := natParamsShift2_ready R_nat hR
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hlam, h116⟩ :=
    (natParamsShift2 R_nat hR).lemma_11_6 hshift (by linarith) hc₀_ready htLo htHi
  refine ⟨ε₀, hε₀_pos, hε₀_lt, hlam, ?_, h116⟩
  intro k
  obtain ⟨hlog, hpow⟩ := card_levelState_le_two_pow_Cap hR hc₀_le k
  exact ⟨rfl,
    colonyHierarchicalCode_B R_nat hR c₀_nat hc₀_ge k,
    colonyHierarchicalCode_B_cast R_nat hR c₀_nat hc₀_ge k,
    levelBlockCode_overlapFree R_nat hR c₀_nat hc₀_ge k,
    hpow, hlog⟩

/-- **Proposition 4.17 for `levelBlockCode`:**
On any `Q_{k+1} * B`-spaced configuration `ξ : ℤ → LevelState R_nat c₀_nat (k + 1)` with no
spurious raw decodings at vacant sites, `decodeConfig (encodeConfig ...) = ξ`! -/
theorem levelBlockCode_prop_4_17 (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀ : 1 ≤ c₀_nat) (k : ℕ) {B : ℕ} (hB : 0 < B)
    {ξ : ℤ → LevelState R_nat c₀_nat (k + 1)}
    (hξ : IsBodyConfig (levelBlockCode R_nat hR c₀_nat hc₀ k).vacant (Q_nat R_nat (k + 1) * B) ξ)
    (hno_spurious : ∀ x : ℤ, ξ x ∈ (levelBlockCode R_nat hR c₀_nat hc₀ k).vacant →
      (levelBlockCode R_nat hR c₀_nat hc₀ k).rawDecodeConfig B
        ((levelBlockCode R_nat hR c₀_nat hc₀ k).encodeConfig none B ξ) x ∈
        (levelBlockCode R_nat hR c₀_nat hc₀ k).vacant) :
    (levelBlockCode R_nat hR c₀_nat hc₀ k).decodeConfig B
      ((levelBlockCode R_nat hR c₀_nat hc₀ k).encodeConfig none B ξ) = ξ :=
  proposition_4_17 (levelBlockCode R_nat hR c₀_nat hc₀ k) none hB hξ
    (fun _ hr => hr) hno_spurious

/-- **Exported `ConcreteHierarchySkeleton` for `MainTheorems`, `Sec20_ColonyTower`, &
`Sec21_DeterministicConeCover`:**
Packages the concrete `natParamsShift2` parameters, the concrete `colonyHierarchicalCode`,
the per-level `BitString (capNat k)` `OverlapFree` block codes (`bitStringBlockCode` of
`levelBlockCode`), exact `Q_nat` / `B_nat` alignment, eq. (4.1) data-field aggregation (`agg_eq`),
and constructive `IsFitted` message encoding for every `ρ : ℤ → BitString c₀_nat`! -/
structure ConcreteHierarchySkeleton (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀_ge : 1 ≤ c₀_nat) (hc₀_le : c₀_nat ≤ R_nat ^ 2) where
  params : Sec11.Params
  hcode  : HierarchicalCode
  capNat : ℕ → ℕ
  bitCode : ∀ k, BlockCode (BitString (capNat k)) (LevelState R_nat c₀_nat (k + 1)) (Q_nat R_nat (k + 1))
  hparams : params = natParamsShift2 R_nat hR
  hhcode : hcode = colonyHierarchicalCode R_nat hR c₀_nat hc₀_ge
  hQ_eq : ∀ k, hcode.Q k = Q_nat R_nat (k + 1)
  hB_eq : ∀ k, hcode.B k = B_nat R_nat (k + 1)
  hB_cast : ∀ k, ((hcode.B k : ℕ) : ℝ) = params.B (k + 1)
  hOF : ∀ k, (hcode.ϕ k).OverlapFree
  hBitOF : ∀ k, (bitCode k).OverlapFree
  hCap_card : ∀ k, Fintype.card (LevelState R_nat c₀_nat k) ≤ 2 ^ capNat k
  hAgg_eq : ∀ k (u v : LevelState R_nat c₀_nat (k + 1)),
    u.map LiveLevelCell.data = v.map LiveLevelCell.data →
    ∀ a : Fin (Q_nat R_nat (k + 1)),
      ((levelBlockCode R_nat hR c₀_nat hc₀_ge k).enc u a).map LiveLevelCell.data =
        ((levelBlockCode R_nat hR c₀_nat hc₀_ge k).enc v a).map LiveLevelCell.data
  hFitted : ∀ ρ : ℤ → BitString c₀_nat,
    (colonyHierarchicalCode R_nat hR c₀_nat hc₀_ge).IsFitted (fittedSeqOfMsg R_nat hR c₀_nat hc₀_ge ρ)

/-- Constructive inhabitant of `ConcreteHierarchySkeleton` for every `R_nat ≥ 960` and
`1 ≤ c₀_nat ≤ R_nat ^ 2`. -/
noncomputable def mkConcreteHierarchySkeleton (R_nat : ℕ) (hR : 960 ≤ R_nat)
    (c₀_nat : ℕ) (hc₀_ge : 1 ≤ c₀_nat) (hc₀_le : c₀_nat ≤ R_nat ^ 2) :
    ConcreteHierarchySkeleton R_nat hR c₀_nat hc₀_ge hc₀_le where
  params := natParamsShift2 R_nat hR
  hcode := colonyHierarchicalCode R_nat hR c₀_nat hc₀_ge
  capNat := levelCapNat R_nat hR
  bitCode k :=
    let hS_k : 0 < Fintype.card (LevelState R_nat c₀_nat k) := by
      have : Nonempty (LevelState R_nat c₀_nat k) := ⟨none⟩; exact Fintype.card_pos
    bitStringBlockCode hS_k (card_levelState_le_two_pow_Cap hR hc₀_le k).2
      (levelBlockCode R_nat hR c₀_nat hc₀_ge k)
  hparams := rfl
  hhcode := rfl
  hQ_eq _ := rfl
  hB_eq k := colonyHierarchicalCode_B R_nat hR c₀_nat hc₀_ge k
  hB_cast k := colonyHierarchicalCode_B_cast R_nat hR c₀_nat hc₀_ge k
  hOF k := levelBlockCode_overlapFree R_nat hR c₀_nat hc₀_ge k
  hBitOF k :=
    bitStringBlockCode_overlapFree
      (by have : Nonempty (LevelState R_nat c₀_nat k) := ⟨none⟩; exact Fintype.card_pos)
      (card_levelState_le_two_pow_Cap hR hc₀_le k).2
      (levelBlockCode R_nat hR c₀_nat hc₀_ge k)
      (levelBlockCode_overlapFree R_nat hR c₀_nat hc₀_ge k)
  hCap_card k := (card_levelState_le_two_pow_Cap hR hc₀_le k).2
  hAgg_eq k := levelBlockCode_agg_eq R_nat hR c₀_nat hc₀_ge k
  hFitted ρ := fittedSeqOfMsg_isFitted R_nat hR c₀_nat hc₀_ge ρ

end ConcreteHierarchicalCode

end Gacs.Sec09.HierarchyBridge
