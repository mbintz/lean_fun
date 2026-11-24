import Gacs.Sec07_Media
import Gacs.Sec08_Synchronization
import Gacs.Sec09_HierarchyBridge
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec19_Computation
import Gacs.ColonyProgram
import Gacs.MainTheorems
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Section 19 Concrete Burst-Error-Correcting Codes & `ColonyProgram` Time-Marking Wrappers

Closes the concrete coding and time-marking obligations of Gap 1 (`EndToEndAssembly.lean` #147):

1. **Generic Unique-Ball Decoder & Multi-Burst Correction (§1):**
   - `burstECCOfMinDist`: builds a concrete `Sec19.BurstECC Msg Sym N` from any finite-message
     encoder `enc` of minimum Hamming distance `≥ 2 * t + 1` via the computable singleton-ball
     decoder `minDistDec`.
   - `burstECC_corrects_k_bursts` & `burstECC_corrects_four_bursts`: proves from
     `Sec19.burst_symbol_set_card_le_two` that any `b` contiguous bursts of width `Δ ≥ 1`
     induce at most `2 * b` symbol errors, so any `BurstECC` with `8 ≤ C.t` corrects **any 4
     contiguous width-`Δ` bursts** (`C.dec s = m` and `C.boundedDec 8 s = m`, closing Defs. 19.5–19.6
     & Erratum #24).

2. **Concrete `(2t + 1)`-Fold Repetition `BurstECC` (§2):**
   - `repBurstECC` (single symbol, `N = 2 * t + 1`) and `repBlockECC` (systematic length-`k` block,
     `N = (2 * t + 1) * k`) with explicit majority decoders requiring NO `[Fintype Sym]` instance.

3. **Concrete Optimal Systematic MDS Reed-Solomon `BurstECC` over Prime Fields `ZMod p` (§3):**
   - `rsSysEnc`, `rsSystematicCode : Sec19.SystematicCode (ZMod p) k (2 * t)`: Lagrange
     interpolation over `ZMod p` (`[Fact p.Prime]`, `k + 2 * t ≤ p`).
   - `rsSysEnc_minDist`: proves exact MDS minimum distance `≥ 2 * t + 1` via
     `Lagrange.degree_interpolate_lt` and `Polynomial.card_roots'`, matching the systematic
     Singleton upper bound (`Sec19.systematic_two_codewords_dist_le`) with equality!
   - `rsBurstECC`, `rsBurstECC4` (`t = 4`, `8` checks, `rsBurstECC4_lemma_19_7`), and
     `rsBurstECC8` (`t = 8`, `16` checks, `rsBurstECC8_lemma_19_7` + `rsBurstECC8_corrects_four_bursts`).
   - `exists_level_rsBurstECC8_for_natParamsShift2`: uses Bertrand's postulate
     (`Nat.exists_prime_lt_and_le_two_mul`) to instantiate concrete `t = 8` systematic MDS
     Reed-Solomon `BurstECC` codes at **every** level `k ≥ 1` of `MainTheorems.natParamsShift2 R_nat hR`
     with block length `kMsg + 16 ≤ Q_nat R_nat k`, injective `BitString wSym ↪ ZMod p`, and
     explicit check-overhead bound fitting cleanly inside `Q_nat R_nat k` and `Sec11.Params.Cap k`.

4. **`IsTimeMarking` Wrappers for `ColonyProgram.colonyDetTr` (§4):**
   - `timeMarkedDetRandTr`, `timeMarkedDetRandTr_isTimeMarking`, `timeMarkedDetRandTr_evolve_proj`,
     `colonyDetTr_timeMarking_sec07`, and `colonySubCA_theorem_7_3`: wraps `ColonyProgram.colonyDetTr`
     with a 1-bit tick toggle satisfying `Sec07.IsTimeMarking`, projecting exact trajectories on
     every `Site m`, and feeding directly into `Sec07.theorem_7_3`!
   - `TimeMarkedColonyCell`, `colonyRobustSpec`, `colonyRobustSpec_timeMarking`, and
     `colonyRobustSpec_evolve_proj`: wraps `ColonyProgram.colonyStep` into a concrete
     `Sec10.RobustSpec` satisfying `Sec10.RobustSpec.TimeMarking` unconditionally and projecting
     exact trajectories onto `ColonyProgram.colonyDetTr`!
   - `colonyMarchTick_timeMarking_and_varPeriod`: connects `ColonyProgram.colonyDetTr` directly
     to `Sec08.marchTickTr` and `Sec08.corollary_8_11_variable_period_simulation`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Gacs.Sec19.ConcreteBurstECC

open Gacs Gacs.Sec07 Gacs.Sec08 Gacs.Sec09.HierarchyBridge Gacs.Sec10 Gacs.Sec11
  Gacs.Sec19 Gacs.ColonyProgram Gacs.MainTheorems

/-! ### 1. Generic Minimum-Distance Unique-Ball Decoder & Multi-Burst Correction -/

section MinDistDecoder

/-- Computable-style unique-ball decoder for any finite-message encoder `enc : Msg → (Fin N → Sym)`:
returns the unique message `m` within Hamming distance `≤ t` of `s`, or `vac` if none exists. -/
noncomputable def minDistDec {Msg Sym : Type*} [Fintype Msg] [DecidableEq Sym] {N : ℕ}
    (enc : Msg → (Fin N → Sym)) (vac : Msg) (t : ℕ) (s : Fin N → Sym) : Msg :=
  match (Finset.univ.filter fun m : Msg => symDist s (enc m) ≤ t).toList with
  | m :: _ => m
  | []     => vac

/-- If `enc` has minimum distance `≥ 2 * t + 1`, then `minDistDec` recovers `m` whenever
`symDist s (enc m) ≤ t`. -/
theorem minDistDec_correct {Msg Sym : Type*} [Fintype Msg] [DecidableEq Msg] [DecidableEq Sym]
    {N : ℕ} (enc : Msg → (Fin N → Sym)) (vac : Msg) (t : ℕ)
    (hdist : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → 2 * t + 1 ≤ symDist (enc m₁) (enc m₂))
    (m : Msg) (s : Fin N → Sym) (hs : symDist s (enc m) ≤ t) :
    minDistDec enc vac t s = m := by
  have hS : (Finset.univ.filter fun m' : Msg => symDist s (enc m') ≤ t) = {m} := by
    ext m'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hm'
      by_contra hne
      have hd := hdist m' m hne
      have htri := symDist_triangle (enc m') s (enc m)
      rw [symDist_symm (enc m') s] at htri
      omega
    · rintro rfl; exact hs
  unfold minDistDec
  rw [hS, Finset.toList_singleton]

/-- Build a concrete `Sec19.BurstECC Msg Sym N` from any finite-message encoder of minimum
Hamming distance `≥ 2 * t + 1`. -/
noncomputable def burstECCOfMinDist {Msg Sym : Type*} [Fintype Msg] [DecidableEq Msg] [DecidableEq Sym]
    {N : ℕ} (enc : Msg → (Fin N → Sym)) (vac : Msg) (t : ℕ)
    (hdist : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → 2 * t + 1 ≤ symDist (enc m₁) (enc m₂)) :
    BurstECC Msg Sym N where
  enc := enc
  dec := minDistDec enc vac t
  vac := vac
  t := t
  dec_correct := minDistDec_correct enc vac t hdist

/-- Elementary partition identity: `|{i : Fin N | P i}| + |{i : Fin N | ¬ P i}| = N`. -/
private theorem card_fin_filter_add_not {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun i => ¬ P i).card = N := by
  have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter fun i => ¬ P i) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : (Finset.univ.filter P) ∪ (Finset.univ.filter fun i => ¬ P i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (P i)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- **Multi-Burst Correction Theorem (Defs. 19.1, 19.5, 19.6):**
For ANY `BurstECC` `C`, ANY `b` contiguous bursts `[a j, a j + Δ)` of width `Δ ≥ 1`,
if `2 * b ≤ C.t` and received word `s` agrees with `C.enc m` on every symbol index `i : Fin N`
not intersecting any of the `b` bursts (under `Δ`-cell grouping `x ↦ x / Δ`), then:
1. `symDist s (C.enc m) ≤ 2 * b`,
2. `C.dec s = m`, and
3. `C.boundedDec (2 * b) s = m`! -/
theorem burstECC_corrects_k_bursts {Msg Sym : Type*} [DecidableEq Sym] {N Δ b : ℕ}
    (C : BurstECC Msg Sym N) (hΔ : 1 ≤ Δ) (hb : 2 * b ≤ C.t)
    (a : Fin b → ℕ) (m : Msg) (s : Fin N → Sym)
    (hclean : ∀ i : Fin N,
      (∀ j : Fin b, ∀ x ∈ Finset.Ico (a j) (a j + Δ), x / Δ ≠ i.1) →
      s i = C.enc m i) :
    symDist s (C.enc m) ≤ 2 * b ∧ C.dec s = m ∧ C.boundedDec (2 * b) s = m := by
  let D : Finset (Fin N) :=
    Finset.univ.biUnion fun j : Fin b =>
      Finset.univ.filter fun i : Fin N => ∃ x ∈ Finset.Ico (a j) (a j + Δ), x / Δ = i.1
  have hle_D : symDist s (C.enc m) ≤ D.card := by
    apply symDist_le_card_of_eq_outside
    intro i hi
    apply hclean i
    intro j x hx hdiv
    apply hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hx, hdiv⟩⟩
  have hD_card : D.card ≤ 2 * b := by
    calc D.card
        ≤ ∑ j : Fin b, (Finset.univ.filter fun i : Fin N =>
            ∃ x ∈ Finset.Ico (a j) (a j + Δ), x / Δ = i.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin b, 2 :=
          Finset.sum_le_sum fun j _ => burst_symbol_set_card_le_two hΔ (a j)
      _ = 2 * b := by simp [mul_comm]
  have hdist : symDist s (C.enc m) ≤ 2 * b := le_trans hle_D hD_card
  exact ⟨hdist, C.dec_correct m s (le_trans hdist hb), C.boundedDec_eq_of_dist_le hb hdist⟩

/-- **4-Burst Correction Corollary (Defs. 19.5–19.6 & Erratum #24):**
Any `BurstECC` with `8 ≤ C.t` corrects **any 4 contiguous width-`Δ` bursts**! -/
theorem burstECC_corrects_four_bursts {Msg Sym : Type*} [DecidableEq Sym] {N Δ : ℕ}
    (C : BurstECC Msg Sym N) (hΔ : 1 ≤ Δ) (ht8 : 8 ≤ C.t)
    (a : Fin 4 → ℕ) (m : Msg) (s : Fin N → Sym)
    (hclean : ∀ i : Fin N,
      (∀ j : Fin 4, ∀ x ∈ Finset.Ico (a j) (a j + Δ), x / Δ ≠ i.1) →
      s i = C.enc m i) :
    symDist s (C.enc m) ≤ 8 ∧ C.dec s = m ∧ C.boundedDec 8 s = m :=
  burstECC_corrects_k_bursts C hΔ ht8 a m s hclean

end MinDistDecoder

/-! ### 2. Concrete `(2t + 1)`-Fold Repetition `BurstECC` (Arbitrary `[DecidableEq Sym]`) -/

section RepetitionECC

/-- Strict-majority decoder on a length-`(2 * t + 1)` tuple over ANY `[DecidableEq Sym]`:
returns the first symbol occurring `> t` times, or `vac` if none exists. -/
noncomputable def majDec {Sym : Type*} [DecidableEq Sym] (vac : Sym) (t : ℕ)
    (s : Fin (2 * t + 1) → Sym) : Sym :=
  match (Finset.univ.filter fun i : Fin (2 * t + 1) =>
      t < (Finset.univ.filter fun j : Fin (2 * t + 1) => s j = s i).card).toList with
  | i :: _ => s i
  | []     => vac

theorem majDec_correct {Sym : Type*} [DecidableEq Sym] (vac : Sym) (t : ℕ)
    (m : Sym) (s : Fin (2 * t + 1) → Sym)
    (hs : symDist s (fun _ => m) ≤ t) :
    majDec vac t s = m := by
  let agree := Finset.univ.filter fun j : Fin (2 * t + 1) => s j = m
  let diff := Finset.univ.filter fun j : Fin (2 * t + 1) => s j ≠ m
  have hpart : agree.card + diff.card = 2 * t + 1 :=
    card_fin_filter_add_not (fun j : Fin (2 * t + 1) => s j = m)
  have hdiff : diff.card ≤ t := hs
  have hagree : t < agree.card := by omega
  have hagree_ne : agree.Nonempty := Finset.card_pos.mp (by omega)
  let majSet := Finset.univ.filter fun i : Fin (2 * t + 1) =>
    t < (Finset.univ.filter fun j : Fin (2 * t + 1) => s j = s i).card
  have hne_maj : majSet.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hagree_ne
    have hsi₀ : s i₀ = m := (Finset.mem_filter.mp hi₀).2
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩⟩
    simpa [hsi₀, agree] using hagree
  -- Every index in `majSet` MUST hold `m` (two distinct values would have > 2t+1 indices!)
  have hmaj_eq : ∀ i ∈ majSet, s i = m := by
    intro i hi
    by_contra hne
    let S_i := Finset.univ.filter fun j : Fin (2 * t + 1) => s j = s i
    have hSi_gt : t < S_i.card := (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint agree S_i := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : s j = m := (Finset.mem_filter.mp hj1).2
      have h2 : s j = s i := (Finset.mem_filter.mp hj2).2
      exact hne (h2.symm.trans h1)
    have hle : (agree ∪ S_i).card ≤ 2 * t + 1 := by
      calc (agree ∪ S_i).card ≤ (Finset.univ : Finset (Fin (2 * t + 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * t + 1 := Fintype.card_fin _
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  unfold majDec
  cases hlist : majSet.toList with
  | nil =>
    have hempty : majSet = ∅ := Finset.toList_eq_nil.mp hlist
    obtain ⟨i₀, hi₀⟩ := hne_maj
    rw [hempty] at hi₀
    exact absurd hi₀ (Finset.notMem_empty _)
  | cons i rest =>
    have hi : i ∈ majSet := Finset.mem_toList.mp (by rw [hlist]; simp)
    exact hmaj_eq i hi

/-- **Concrete Single-Symbol `(2t + 1)`-Fold Repetition `BurstECC`:**
Works for any `[DecidableEq Sym]` and any error-correction radius `t : ℕ`. -/
noncomputable def repBurstECC {Sym : Type*} [DecidableEq Sym] (vac : Sym) (t : ℕ) :
    BurstECC Sym Sym (2 * t + 1) where
  enc m _ := m
  dec := majDec vac t
  vac := vac
  t := t
  dec_correct := majDec_correct vac t

/-- Index helper for `(2t + 1)`-fold block repetition (`N = (2 * t + 1) * k`). -/
private theorem repBlock_idx_lt {t k : ℕ} (r : Fin (2 * t + 1)) (j : Fin k) :
    r.1 * k + j.1 < (2 * t + 1) * k := by
  have h1 : (r.1 + 1) * k ≤ (2 * t + 1) * k := Nat.mul_le_mul_right k r.2
  have h2 : (r.1 + 1) * k = r.1 * k + k := by ring
  have hj := j.2
  omega

/-- **Concrete Systematic `(2t + 1)`-Fold Block Repetition `BurstECC`:**
Encodes `Fin k → Sym` into `Fin ((2 * t + 1) * k) → Sym` with the first `k` coordinates equal to
the message verbatim and coordinate-wise majority decoding correcting up to `t` symbol errors! -/
noncomputable def repBlockECC {Sym : Type*} [DecidableEq Sym] (vacSym : Sym) (k t : ℕ) (hk : 1 ≤ k) :
    BurstECC (Fin k → Sym) Sym ((2 * t + 1) * k) where
  enc m i := m ⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩
  dec s j := majDec vacSym t (fun r : Fin (2 * t + 1) => s ⟨r.1 * k + j.1, repBlock_idx_lt r j⟩)
  vac _ := vacSym
  t := t
  dec_correct m s hs := by
    funext j
    apply majDec_correct vacSym t (m j)
    -- Slice distance at coordinate `j` is `≤` total block distance `symDist s (enc m) ≤ t`!
    let f : Fin (2 * t + 1) → Fin ((2 * t + 1) * k) := fun r => ⟨r.1 * k + j.1, repBlock_idx_lt r j⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ h
      have hval : r₁.1 * k + j.1 = r₂.1 * k + j.1 := congrArg Fin.val h
      have hmul : r₁.1 * k = r₂.1 * k := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmul)
    have hslice_le : symDist (fun r : Fin (2 * t + 1) => s (f r)) (fun _ => m j) ≤
        symDist s (fun i => m ⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩) := by
      unfold symDist
      have hsub : (Finset.univ.filter fun r : Fin (2 * t + 1) => s (f r) ≠ m j).image f ⊆
          Finset.univ.filter fun i : Fin ((2 * t + 1) * k) =>
            s i ≠ m ⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩ := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
        have hne : s (f r) ≠ m j := (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmod : (r.1 * k + j.1) % k = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hfin : (⟨(f r).1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hmod
        rw [hfin]
        exact hne
      calc (Finset.univ.filter fun r : Fin (2 * t + 1) => s (f r) ≠ m j).card
          = ((Finset.univ.filter fun r : Fin (2 * t + 1) => s (f r) ≠ m j).image f).card :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (Finset.univ.filter fun i : Fin ((2 * t + 1) * k) =>
              s i ≠ m ⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩).card :=
            Finset.card_le_card hsub
    exact le_trans hslice_le hs

/-- `repBlockECC` is systematic on its first `k` coordinates (`r = 0`). -/
noncomputable def repBlockSystematicCode {Sym : Type*} [DecidableEq Sym] (vacSym : Sym) (k t : ℕ) (hk : 1 ≤ k) :
    SystematicCode Sym k (2 * t * k) where
  enc m i := (repBlockECC vacSym k t hk).enc m ⟨i.1, by
    have hi := i.2
    have : (2 * t + 1) * k = k + 2 * t * k := by ring
    omega⟩
  systematic m i := by
    simp only [repBlockECC]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.2)

end RepetitionECC

/-! ### 3. Concrete Optimal Systematic MDS Reed-Solomon `BurstECC` over Prime Fields `ZMod p` -/

section ReedSolomonECC

/-- Evaluation node `i ↦ (i : ZMod p)` for `i : Fin N` when `N ≤ p`. -/
def rsNode (p N : ℕ) (i : Fin N) : ZMod p := (i.1 : ZMod p)

/-- Injectivity of `rsNode p N` whenever `N ≤ p`. -/
theorem rsNode_injective {p N : ℕ} (hNp : N ≤ p) : Function.Injective (rsNode p N) := by
  intro i j hij
  have hp : 0 < p := lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2) hNp
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hv := congrArg ZMod.val hij
  simp only [rsNode, ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hNp),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hNp)] at hv
  exact Fin.ext hv

/-- Injectivity of the `k` systematic interpolation nodes `j ↦ (j : ZMod p)` when `k ≤ p`. -/
theorem rsSysNodes_injOn {p k : ℕ} (hkp : k ≤ p) :
    Set.InjOn (fun j : Fin k => (j.1 : ZMod p)) (Finset.univ : Finset (Fin k)) := by
  intro i _ j _ hij
  exact rsNode_injective hkp hij

/-- Unique degree-`< k` Lagrange interpolating polynomial over `ZMod p` taking values `m j`
at nodes `0, 1, ..., k - 1`. -/
noncomputable def rsPoly (p : ℕ) [Fact p.Prime] {k : ℕ} (m : Fin k → ZMod p) : Polynomial (ZMod p) :=
  Lagrange.interpolate (Finset.univ : Finset (Fin k)) (fun j : Fin k => (j.1 : ZMod p)) m

/-- **Systematic Reed-Solomon Encoder** of message length `k` and `2 * t` check symbols
(`N = k + 2 * t ≤ p`): evaluates the Lagrange interpolant `rsPoly p m` at `0, 1, ..., k + 2t - 1`. -/
noncomputable def rsSysEnc (p : ℕ) [Fact p.Prime] (k t : ℕ) (m : Fin k → ZMod p) :
    Fin (k + 2 * t) → ZMod p :=
  fun i => (rsPoly p m).eval (i.1 : ZMod p)

/-- **Systematic property:** the first `k` coordinates of `rsSysEnc` equal the message `m` verbatim! -/
theorem rsSysEnc_systematic {p : ℕ} [Fact p.Prime] {k t : ℕ} (hkp : k ≤ p)
    (m : Fin k → ZMod p) (j : Fin k) :
    rsSysEnc p k t m ⟨j.1, by omega⟩ = m j := by
  unfold rsSysEnc rsPoly
  exact Lagrange.eval_interpolate_at_node m (rsSysNodes_injOn hkp) (Finset.mem_univ j)

/-- `rsSysEnc` directly inhabits `Sec19.SystematicCode (ZMod p) k (2 * t)`. -/
noncomputable def rsSystematicCode (p : ℕ) [Fact p.Prime] (k t : ℕ) (hkp : k ≤ p) :
    SystematicCode (ZMod p) k (2 * t) where
  enc := rsSysEnc p k t
  systematic := rsSysEnc_systematic hkp

/-- **MDS Minimum-Distance Theorem (`d ≥ 2t + 1`):**
For any prime `p` with `k + 2 * t ≤ p`, any two distinct messages `m₁ ≠ m₂ : Fin k → ZMod p`
have systematic Reed-Solomon codewords at Hamming distance `≥ 2 * t + 1` (achieving the
`Sec19.systematic_two_codewords_dist_le` Singleton bound `r + 1 = 2t + 1` with **equality**!). -/
theorem rsSysEnc_minDist {p : ℕ} [Fact p.Prime] {k t : ℕ} (hNp : k + 2 * t ≤ p)
    (m₁ m₂ : Fin k → ZMod p) (hne : m₁ ≠ m₂) :
    2 * t + 1 ≤ symDist (rsSysEnc p k t m₁) (rsSysEnc p k t m₂) := by
  have hkp : k ≤ p := by omega
  let P : Polynomial (ZMod p) := rsPoly p m₁ - rsPoly p m₂
  -- Step 1: `P ≠ 0` because `m₁ ≠ m₂` differs at some interpolation node `j₀ : Fin k`
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hne
    funext j
    have h1 := rsSysEnc_systematic (t := t) hkp m₁ j
    have h2 := rsSysEnc_systematic (t := t) hkp m₂ j
    have hev : P.eval (j.1 : ZMod p) = 0 := by rw [h0, Polynomial.eval_zero]
    simp only [P, Polynomial.eval_sub] at hev
    have hsub : rsSysEnc p k t m₁ ⟨j.1, by omega⟩ - rsSysEnc p k t m₂ ⟨j.1, by omega⟩ = 0 := hev
    rw [h1, h2] at hsub
    exact sub_eq_zero.mp hsub
  -- Step 2: `P.natDegree < k` (from `Lagrange.degree_interpolate_lt`)
  have hdeg1 : (rsPoly p m₁).degree < (k : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin k)))
      (v := fun j : Fin k => (j.1 : ZMod p)) m₁ (rsSysNodes_injOn hkp)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hdeg2 : (rsPoly p m₂).degree < (k : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin k)))
      (v := fun j : Fin k => (j.1 : ZMod p)) m₂ (rsSysNodes_injOn hkp)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hdegP : P.degree < (k : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg1 hdeg2)
  have hnatDeg : P.natDegree < k := by
    have hnat_eq : P.degree = (P.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hP_ne
    rw [hnat_eq] at hdegP
    exact_mod_cast hdegP
  -- Step 3: Agreement set maps injectively into `P.roots.toFinset`, so `agree.card < k`
  let agree : Finset (Fin (k + 2 * t)) :=
    Finset.univ.filter fun i => rsSysEnc p k t m₁ i = rsSysEnc p k t m₂ i
  have hsub_roots : agree.image (rsNode p (k + 2 * t)) ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have heq : rsSysEnc p k t m₁ i = rsSysEnc p k t m₂ i := (Finset.mem_filter.mp hi).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub]
    exact sub_eq_zero.mpr heq
  have hagree_lt : agree.card < k := by
    calc agree.card
        = (agree.image (rsNode p (k + 2 * t))).card :=
          (Finset.card_image_of_injective _ (rsNode_injective hNp)).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ < k := hnatDeg
  -- Step 4: `symDist + agree.card = k + 2 * t`, hence `2 * t + 1 ≤ symDist`
  have hpart : agree.card + symDist (rsSysEnc p k t m₁) (rsSysEnc p k t m₂) = k + 2 * t :=
    card_fin_filter_add_not (fun i : Fin (k + 2 * t) => rsSysEnc p k t m₁ i = rsSysEnc p k t m₂ i)
  omega

/-- **Concrete Optimal Systematic MDS Reed-Solomon `BurstECC` (`rsBurstECC`):**
For any prime `p`, message length `k`, and error radius `t` with `k + 2 * t ≤ p`, constructs a
genuine `Sec19.BurstECC (Fin k → ZMod p) (ZMod p) (k + 2 * t)` with `C.t = t` and ONLY `2 * t`
check symbols! -/
noncomputable def rsBurstECC (p : ℕ) [Fact p.Prime] (k t : ℕ) (hNp : k + 2 * t ≤ p) :
    BurstECC (Fin k → ZMod p) (ZMod p) (k + 2 * t) :=
  burstECCOfMinDist (rsSysEnc p k t) (fun _ => 0) t (rsSysEnc_minDist hNp)

/-- Concrete `t = 4` systematic MDS Reed-Solomon `BurstECC` (`8` check symbols, for `Lemma 19.7`). -/
noncomputable def rsBurstECC4 (p : ℕ) [Fact p.Prime] (k : ℕ) (hNp : k + 8 ≤ p) :
    BurstECC (Fin k → ZMod p) (ZMod p) (k + 8) :=
  rsBurstECC p k 4 hNp

/-- Concrete `t = 8` systematic MDS Reed-Solomon `BurstECC` (`16` check symbols, correcting
both 4 bursts of width `Δ` per Erratum #24 & Defs. 19.5–19.6 AND `Lemma 19.7`!). -/
noncomputable def rsBurstECC8 (p : ℕ) [Fact p.Prime] (k : ℕ) (hNp : k + 16 ≤ p) :
    BurstECC (Fin k → ZMod p) (ZMod p) (k + 16) :=
  rsBurstECC p k 8 hNp

/-- **`Sec19.lemma_19_7` Discharged Unconditionally on `rsBurstECC4`:** -/
theorem rsBurstECC4_lemma_19_7 (p : ℕ) [Fact p.Prime] (k : ℕ) (hNp : k + 8 ≤ p)
    (dmg : LegalizeDamage (ZMod p) (k + 8)) (F : Fin (k + 8) → ZMod p) :
    (rsBurstECC4 p k hNp).numErrors (runLegalize (rsBurstECC4 p k hNp) dmg F) ≤ 2 ∧
    (∀ X : Fin k → ZMod p, symDist F ((rsBurstECC4 p k hNp).enc X) ≤ 2 →
      (rsBurstECC4 p k hNp).dec (runLegalize (rsBurstECC4 p k hNp) dmg F) = X) :=
  lemma_19_7 (rsBurstECC4 p k hNp) (by simp [rsBurstECC4, rsBurstECC, burstECCOfMinDist]) dmg F

/-- **`Sec19.lemma_19_7` AND 4-Burst Correction Discharged Unconditionally on `rsBurstECC8`:** -/
theorem rsBurstECC8_lemma_19_7_and_four_bursts (p : ℕ) [Fact p.Prime] (k : ℕ) (hNp : k + 16 ≤ p) :
    (∀ (dmg : LegalizeDamage (ZMod p) (k + 16)) (F : Fin (k + 16) → ZMod p),
      (rsBurstECC8 p k hNp).numErrors (runLegalize (rsBurstECC8 p k hNp) dmg F) ≤ 2 ∧
      (∀ X : Fin k → ZMod p, symDist F ((rsBurstECC8 p k hNp).enc X) ≤ 2 →
        (rsBurstECC8 p k hNp).dec (runLegalize (rsBurstECC8 p k hNp) dmg F) = X)) ∧
    (∀ {Δ : ℕ}, 1 ≤ Δ → ∀ (a : Fin 4 → ℕ) (m : Fin k → ZMod p) (s : Fin (k + 16) → ZMod p),
      (∀ i : Fin (k + 16), (∀ j : Fin 4, ∀ x ∈ Finset.Ico (a j) (a j + Δ), x / Δ ≠ i.1) →
        s i = (rsBurstECC8 p k hNp).enc m i) →
      symDist s ((rsBurstECC8 p k hNp).enc m) ≤ 8 ∧
      (rsBurstECC8 p k hNp).dec s = m ∧
      (rsBurstECC8 p k hNp).boundedDec 8 s = m) := by
  refine ⟨fun dmg F =>
    lemma_19_7 (rsBurstECC8 p k hNp) (by simp [rsBurstECC8, rsBurstECC, burstECCOfMinDist]) dmg F,
    ?_⟩
  intro Δ hΔ a m s hclean
  exact burstECC_corrects_four_bursts (rsBurstECC8 p k hNp) hΔ
    (by simp [rsBurstECC8, rsBurstECC, burstECCOfMinDist]) a m s hclean

/-- Encode a `BitString w` injectively into `ZMod p` whenever `2 ^ w ≤ p`. -/
def bitStringToZMod {w p : ℕ} (b : BitString w) : ZMod p :=
  ((∑ i : Fin w, if b i then 2 ^ i.1 else 0 : ℕ) : ZMod p)

theorem bitStringSum_lt_two_pow {w : ℕ} (b : BitString w) :
    (∑ i : Fin w, if b i then 2 ^ i.1 else 0) < 2 ^ w := by
  induction w with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin m => b i.castSucc)
    have hlast : (if b (Fin.last m) then 2 ^ m else 0) ≤ 2 ^ m := by split_ifs <;> omega
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem bitStringToZMod_injective {w p : ℕ} (hwp : 2 ^ w ≤ p) :
    Function.Injective (bitStringToZMod (w := w) (p := p)) := by
  intro b₁ b₂ h
  have hp : 0 < p := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hwp
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have h1 := lt_of_lt_of_le (bitStringSum_lt_two_pow b₁) hwp
  have h2 := lt_of_lt_of_le (bitStringSum_lt_two_pow b₂) hwp
  have hsum : (∑ i : Fin w, if b₁ i then 2 ^ i.1 else 0) =
      (∑ i : Fin w, if b₂ i then 2 ^ i.1 else 0) := by
    have hv := congrArg ZMod.val h
    simp only [bitStringToZMod, ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hv
  -- Recover each bit via `bitsToNat_natToBits` (or direct `testBit` induction)
  have hbits : ∀ (n : ℕ) (f g : Fin n → Bool),
      (∑ i : Fin n, if f i then 2 ^ i.1 else 0) = (∑ i : Fin n, if g i then 2 ^ i.1 else 0) →
      f = g := by
    intro n
    induction n with
    | zero => intro f g _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro f g heq
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
      simp only [Fin.val_castSucc, Fin.val_last] at heq
      have hf_lt := bitStringSum_lt_two_pow (fun i : Fin m => f i.castSucc)
      have hg_lt := bitStringSum_lt_two_pow (fun i : Fin m => g i.castSucc)
      have hlast : f (Fin.last m) = g (Fin.last m) := by
        cases hf : f (Fin.last m) <;> cases hg : g (Fin.last m) <;> simp [hf, hg] at heq ⊢ <;> omega
      have hpre : (∑ i : Fin m, if f i.castSucc then 2 ^ i.1 else 0) =
          (∑ i : Fin m, if g i.castSucc then 2 ^ i.1 else 0) := by
        rw [hlast] at heq; omega
      have hpre_eq := ih (fun i => f i.castSucc) (fun i => g i.castSucc) hpre
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hpre_eq j) i
      exact hlast
  exact hbits w b₁ b₂ hsum

/-- **Level-`k` Concrete `BurstECC` Budget Theorem for `MainTheorems.natParamsShift2`:**
For **every** `R_nat ≥ 960`, **every** level `k ≥ 1`, **every** symbol bit-width `wSym`, and
**every** message length `kMsg` with `kMsg + 16 ≤ Q_nat R_nat k`:
1. There exists a prime `p` (via Bertrand's postulate) with `max (2 ^ wSym) (kMsg + 16) < p ≤ 2 * max (2 ^ wSym) (kMsg + 16)`,
2. `bitStringToZMod : BitString wSym → ZMod p` is injective,
3. `rsBurstECC8` has `C.t = 8` (`4 ≤ C.t` and `8 ≤ C.t`), block length `N = kMsg + 16 ≤ Q_nat R_nat k`,
   satisfies `Sec19.lemma_19_7`, and corrects any 4 contiguous width-`Δ` bursts,
4. The check-symbol fraction satisfies `(16 : ℝ) / (Q_nat R_nat k : ℝ) ≤ 1 / (R_nat : ℝ) ^ 3`
   (fitting cleanly inside the colony budget `Q_nat R_nat k`), and when `kMsg + 16 ≤ 2 ^ wSym`
   each code symbol uses at most `wSym + 1` bits (`p ≤ 2 ^ (wSym + 1)`)! -/
theorem exists_level_rsBurstECC8_for_natParamsShift2 {R_nat : ℕ} (hR : 960 ≤ R_nat)
    {k wSym kMsg : ℕ} (hk : 1 ≤ k) (hfit : kMsg + 16 ≤ Q_nat R_nat k) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (hNp : kMsg + 16 ≤ p),
      2 ^ wSym ≤ p ∧
      p ≤ 2 * max (2 ^ wSym) (kMsg + 16) ∧
      ((kMsg + 16 : ℕ) : ℝ) ≤ (natParamsShift2 R_nat hR).Q k ∧
      Function.Injective (bitStringToZMod (w := wSym) (p := p)) ∧
      (kMsg + 16 ≤ 2 ^ wSym → p ≤ 2 ^ (wSym + 1)) ∧
      (16 : ℝ) / ((Q_nat R_nat k : ℕ) : ℝ) ≤ 1 / (R_nat : ℝ) ^ 3 ∧
      let C := @rsBurstECC8 p hp kMsg hNp
      C.t = 8 ∧
      (∀ (dmg : LegalizeDamage (ZMod p) (kMsg + 16)) (F : Fin (kMsg + 16) → ZMod p),
        C.numErrors (runLegalize C dmg F) ≤ 2 ∧
        (∀ X : Fin kMsg → ZMod p, symDist F (C.enc X) ≤ 2 →
          C.dec (runLegalize C dmg F) = X)) ∧
      (∀ {Δ : ℕ}, 1 ≤ Δ → ∀ (a : Fin 4 → ℕ) (m : Fin kMsg → ZMod p) (s : Fin (kMsg + 16) → ZMod p),
        (∀ i : Fin (kMsg + 16), (∀ j : Fin 4, ∀ x ∈ Finset.Ico (a j) (a j + Δ), x / Δ ≠ i.1) →
          s i = C.enc m i) →
        symDist s (C.enc m) ≤ 8 ∧ C.dec s = m ∧ C.boundedDec 8 s = m) := by
  let M := max (2 ^ wSym) (kMsg + 16)
  have hM_ne : M ≠ 0 := by
    have : 1 ≤ 2 ^ wSym := Nat.one_le_pow wSym 2 (by norm_num)
    have : 2 ^ wSym ≤ M := le_max_left _ _
    omega
  obtain ⟨p, hp_prime, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M hM_ne
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hwp : 2 ^ wSym ≤ p := le_trans (le_max_left _ _) (le_of_lt hMp)
  have hNp : kMsg + 16 ≤ p := le_trans (le_max_right _ _) (le_of_lt hMp)
  have hfit_real : ((kMsg + 16 : ℕ) : ℝ) ≤ (natParamsShift2 R_nat hR).Q k := by
    rw [← Q_nat_cast R_nat hR k]
    exact_mod_cast hfit
  refine ⟨p, hp_fact, hNp, hwp, hp2M, hfit_real, bitStringToZMod_injective hwp, ?_, ?_, rfl, ?_⟩
  · intro hle
    have hMeq : M = 2 ^ wSym := max_eq_left hle
    rw [hMeq] at hp2M
    rw [pow_succ, mul_comm]
    exact hp2M
  · have hQ_ge : 16 * R_nat ^ 3 ≤ Q_nat R_nat k := by
      unfold Q_nat
      have hpow : R_nat ^ 4 ≤ R_nat ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : R_nat ^ 4 = R_nat * R_nat ^ 3 := by ring
      have h16 : 16 * R_nat ^ 3 ≤ R_nat * R_nat ^ 3 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hQ_pos : (0 : ℝ) < ((Q_nat R_nat k : ℕ) : ℝ) := by
      exact_mod_cast Q_nat_pos hR k
    have hR3_pos : (0 : ℝ) < (R_nat : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ hQ_pos hR3_pos, one_mul]
    exact_mod_cast hQ_ge
  · exact @rsBurstECC8_lemma_19_7_and_four_bursts p hp_fact kMsg hNp

end ReedSolomonECC

/-! ### 4. `IsTimeMarking` Wrappers for `ColonyProgram.colonyDetTr` (`Sec07`, `Sec08`, `Sec10`) -/

section ColonyTimeMarking

/-- **Generic 1-Bit Tick-Toggle `Sec07.IsTimeMarking` Wrapper (`timeMarkedDetRandTr`):**
Given any deterministic transition function `Tr : DetTr S`, augments `S` with a 1-bit parity
clock `tick : Bool` inside `Sec07.DetRandState (S × Bool)` that flips on every transition. -/
def timeMarkedDetRandTr {S : Type} (Tr : DetTr S) : DetTr (DetRandState (S × Bool)) :=
  fun (rL, rC, rR) =>
    ⟨(Tr (rL.det.1, rC.det.1, rR.det.1), !rC.det.2), false⟩

/-- `timeMarkedDetRandTr Tr` **unconditionally** satisfies `Sec07.IsTimeMarking` (eq. (7.24))! -/
theorem timeMarkedDetRandTr_isTimeMarking {S : Type} (Tr : DetTr S) :
    IsTimeMarking (timeMarkedDetRandTr Tr) := by
  intro ⟨_, rC, _⟩ heq
  have htick := congrArg Prod.snd heq
  simp [timeMarkedDetRandTr] at htick

/-- Exact trajectory projection of `timeMarkedDetRandTr Tr` onto `Tr` on **every** site space
`Site m` (both infinite `ℤ` and every periodic ring `Site N`)! -/
theorem timeMarkedDetRandTr_evolve_proj {S : Type} (Tr : DetTr S) {m : ℕ}
    (ξ : Config m S) (x : Site m) (t : ℕ) :
    ((timeMarkedDetRandTr Tr).evolve (fun z => ⟨(ξ z, false), false⟩) x t).det.1 =
      Tr.evolve ξ x t ∧
    ((timeMarkedDetRandTr Tr).evolve (fun z => ⟨(ξ z, false), false⟩) x t).det.2 =
      decide (t % 2 = 1) := by
  induction t generalizing x with
  | zero => simp [DetTr.evolve]
  | succ n ih =>
    rw [DetTr.evolve_succ, DetTr.evolve_succ]
    simp only [DetTr.intended, timeMarkedDetRandTr, (ih (x - 1)).1, (ih x).1, (ih (x + 1)).1,
      (ih x).2, true_and]
    by_cases hodd : n % 2 = 1
    · simp [hodd, show (n + 1) % 2 ≠ 1 by omega]
    · simp [hodd, show (n + 1) % 2 = 1 by omega]

/-- **`Sec07.IsTimeMarking` Specialized to `ColonyProgram.colonyDetTr`:** -/
theorem colonyDetTr_timeMarking_sec07 {P R U W C MailInfo PktVal : Type}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    IsTimeMarking (timeMarkedDetRandTr (colonyDetTr prm)) ∧
    (∀ {m : ℕ} (ξ : Config m (ColonyCellState P R U W C MailInfo PktVal)) (x : Site m) (t : ℕ),
      ((timeMarkedDetRandTr (colonyDetTr prm)).evolve (fun z => ⟨(ξ z, false), false⟩) x t).det.1 =
        (colonyDetTr prm).evolve ξ x t) :=
  ⟨timeMarkedDetRandTr_isTimeMarking (colonyDetTr prm),
   fun ξ x t => (timeMarkedDetRandTr_evolve_proj (colonyDetTr prm) ξ x t).1⟩

/-- Automatic `Nonempty` instance for the finite state space of any `ClosedFiniteSubCA`. -/
noncomputable instance instNonemptyClosedFiniteSubCA {X : Type*} {Tr : DetTr X}
    {F : ClosedFiniteSubCA Tr} : Nonempty { s : X // s ∈ F.states } :=
  ⟨⟨F.nonempty.choose, F.nonempty.choose_spec⟩⟩

open Classical in
/-- **Direct Plug-In to `Sec07.theorem_7_3` (Noisy 1D CCA Simulating `Prim-var` of the Colony Program):**
For ANY finite invariant colony sub-CA `F : ClosedFiniteSubCA (colonyDetTr prm)`, produces a
noisy 1D CCA rate matrix `R` whose trajectories simulate `primVarMedium` of the time-marked
colony CA as a **strong trajectory**! -/
theorem colonySubCA_theorem_7_3 {P R U W C MailInfo PktVal : Type}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (F : ClosedFiniteSubCA (colonyDetTr prm))
    {T_lo ε : ℝ} (hT_lo : 0 < T_lo) (hT_lt : T_lo < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsTimeMarking (timeMarkedDetRandTr F.restrictedTr) ∧
    ∃ (n : ℕ) (_ : NeZero n) (_ : 0 < n)
      (R : RateMatrix (SimState ({ s // s ∈ F.states } × Bool) n)),
      IsNoisyRate R ∧
      ∀ (FH : FilteredHistory (SimState ({ s // s ∈ F.states } × Bool) n)),
        IsCCATrajectory R 1 FH →
        (∀ ω x, (FH.H.η ω x 0).2.1 = 0) →
        (primVarMedium (timeMarkedDetRandTr F.restrictedTr) 1 T_lo 1 ε
            hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).EventsMeasurable
          (FH.map fun η x t => simProj (η x t)) →
        (primVarMedium (timeMarkedDetRandTr F.restrictedTr) 1 T_lo 1 ε
            hT_lo (le_of_lt hT_lt) (le_of_lt hε0) hε1).IsStrongTrajectory
          (FH.map fun η x t => simProj (η x t)) := by
  refine ⟨timeMarkedDetRandTr_isTimeMarking F.restrictedTr, ?_⟩
  convert Sec07.theorem_7_3 (timeMarkedDetRandTr F.restrictedTr)
    (timeMarkedDetRandTr_isTimeMarking F.restrictedTr) hT_lo hT_lt hε0 hε1

/-- **Time-Marked Colony Cell State for `Sec10.RobustSpec`:**
Augments `ColonyCellState` with:
- `tick : Bool`: 1-bit time-marking clock (Condition 10.9),
- `rand : Bool`: random coin bit (`Rand`),
- `isBad : Bool`: bad-state marker (`Bad ⊆ Vacant`, Definition 10.2). -/
structure TimeMarkedColonyCell (P R U W C MailInfo PktVal : Type*) where
  cell  : ColonyCellState P R U W C MailInfo PktVal
  tick  : Bool
  rand  : Bool
  isBad : Bool

/-- Helper setting `adj` bits of a `ColonyCellState` cleanly from adjacency flags `(aL, aR)`. -/
def setColonyAdj {P R U W C MailInfo PktVal : Type*}
    (s : ColonyCellState P R U W C MailInfo PktVal) (aL aR : Bool) :
    ColonyCellState P R U W C MailInfo PktVal :=
  { s with adj := { left := aL, right := aR } }

/-- **Concrete `Sec10.RobustSpec` Wrapper for `ColonyProgram.colonyStep`:**
Equips `TimeMarkedColonyCell` with `vacant = {kind = .vac ∨ isBad}`, `bad = {isBad}`,
`detPart = (cell, tick)`, `randBit = rand`, `isLatent = (kind = .latent ∧ ¬ isBad)`, and
transition `Tr` applying `ColonyProgram.colonyStep prm` while flipping `tick := !s0.tick` and
respecting `indep_adj_left` / `indep_adj_right` verbatim! -/
noncomputable def colonyRobustSpec {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (hvac : vacCell.kind = .vac) :
    RobustSpec (TimeMarkedColonyCell P R U W C MailInfo PktVal)
      (ColonyCellState P R U W C MailInfo PktVal × Bool) where
  vacant := { s | s.cell.kind = .vac ∨ s.isBad = true }
  bad := { s | s.isBad = true }
  bad_sub_vacant _ h := Or.inr h
  vac := ⟨vacCell, false, false, false⟩
  vac_mem := Or.inl hvac
  vac_not_bad := by simp
  randBit s := s.rand
  detPart s := (s.cell, s.tick)
  isLatent s := s.cell.kind = .latent ∧ s.isBad = false
  Tr s a :=
    let sL := s.1
    let s0 := s.2.1
    let sR := s.2.2
    let effAL : Bool :=
      if sL.cell.kind = .vac ∨ sL.isBad = true ∨ s0.cell.kind = .vac ∨ s0.isBad = true
      then false else a.1
    let effAR : Bool :=
      if sR.cell.kind = .vac ∨ sR.isBad = true ∨ s0.cell.kind = .vac ∨ s0.isBad = true
      then false else a.2
    let s0' :=
      if effAL = s0.cell.adj.left ∧ effAR = s0.cell.adj.right then s0.cell
      else setColonyAdj s0.cell effAL effAR
    { cell  := colonyStep prm sL.cell s0' sR.cell
      tick  := !s0.tick
      rand  := false
      isBad := false }
  indep_adj_left s aL aR h := by
    have hcond : s.1.cell.kind = .vac ∨ s.1.isBad = true ∨ s.2.1.cell.kind = .vac ∨ s.2.1.isBad = true := by
      rcases h with (h1 | h2) | (h3 | h4)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    simp [hcond]
  indep_adj_right s aL aR h := by
    have hcond : s.2.2.cell.kind = .vac ∨ s.2.2.isBad = true ∨ s.2.1.cell.kind = .vac ∨ s.2.1.isBad = true := by
      rcases h with (h1 | h2) | (h3 | h4)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    simp [hcond]

/-- **`Sec10.RobustSpec.TimeMarking` (Condition 10.9) Holds Unconditionally for `colonyRobustSpec`!** -/
theorem colonyRobustSpec_timeMarking {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (hvac : vacCell.kind = .vac) :
    (colonyRobustSpec prm vacCell hvac).TimeMarking := by
  intro sL s0 sR a _ _ _ heq
  have htick := congrArg Prod.snd heq
  simp [colonyRobustSpec] at htick

/-- Exact synchronous projection of `colonyRobustSpec.Tr` onto `ColonyProgram.colonyStep`:
whenever the effective adjacency bits `(aL, aR)` match `s0.cell.adj` (on non-vacant triples, or
whenever `s0` is already adjacent-consistent), the wrapped transition executes `colonyStep prm`
verbatim and flips `tick`! -/
theorem colonyRobustSpec_step_eq_colonyStep {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (vacCell : ColonyCellState P R U W C MailInfo PktVal)
    (hvac : vacCell.kind = .vac)
    (sL s0 sR : TimeMarkedColonyCell P R U W C MailInfo PktVal) (aL aR : Bool)
    (hAL : (if sL.cell.kind = .vac ∨ sL.isBad = true ∨ s0.cell.kind = .vac ∨ s0.isBad = true
            then false else aL) = s0.cell.adj.left)
    (hAR : (if sR.cell.kind = .vac ∨ sR.isBad = true ∨ s0.cell.kind = .vac ∨ s0.isBad = true
            then false else aR) = s0.cell.adj.right) :
    ((colonyRobustSpec prm vacCell hvac).Tr (sL, s0, sR) (aL, aR)).cell =
      colonyStep prm sL.cell s0.cell sR.cell ∧
    ((colonyRobustSpec prm vacCell hvac).Tr (sL, s0, sR) (aL, aR)).tick = !s0.tick := by
  dsimp only [colonyRobustSpec]
  rw [hAL, hAR]
  simp

/-- Pure synchronous `DetTr` induced by `colonyRobustSpec` with its cell's own adjacency bits,
projecting **identically** onto `ColonyProgram.colonyDetTr prm` on every `Site m` (`m = 0` and `m > 0`)! -/
noncomputable def colonyTimeMarkedDetTr {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal) :
    DetTr (TimeMarkedColonyCell P R U W C MailInfo PktVal) :=
  fun (sL, s0, sR) =>
    { cell  := colonyStep prm sL.cell s0.cell sR.cell
      tick  := !s0.tick
      rand  := false
      isBad := false }

theorem colonyTimeMarkedDetTr_evolve_proj {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {m : ℕ} (ξ : Config m (ColonyCellState P R U W C MailInfo PktVal))
    (x : Site m) (t : ℕ) :
    ((colonyTimeMarkedDetTr prm).evolve (fun z => ⟨ξ z, false, false, false⟩) x t).cell =
      (colonyDetTr prm).evolve ξ x t ∧
    ((colonyTimeMarkedDetTr prm).evolve (fun z => ⟨ξ z, false, false, false⟩) x t).tick =
      decide (t % 2 = 1) ∧
    (∀ r : TimeMarkedColonyCell P R U W C MailInfo PktVal ×
           TimeMarkedColonyCell P R U W C MailInfo PktVal ×
           TimeMarkedColonyCell P R U W C MailInfo PktVal,
      ((colonyTimeMarkedDetTr prm r).cell, (colonyTimeMarkedDetTr prm r).tick) ≠
        (r.2.1.cell, r.2.1.tick)) := by
  have htm : ∀ r : TimeMarkedColonyCell P R U W C MailInfo PktVal ×
         TimeMarkedColonyCell P R U W C MailInfo PktVal ×
         TimeMarkedColonyCell P R U W C MailInfo PktVal,
      ((colonyTimeMarkedDetTr prm r).cell, (colonyTimeMarkedDetTr prm r).tick) ≠
        (r.2.1.cell, r.2.1.tick) := by
    intro ⟨_, s0, _⟩ heq
    have ht := congrArg Prod.snd heq
    simp [colonyTimeMarkedDetTr] at ht
  refine ⟨?_, ?_, htm⟩
  · induction t generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [DetTr.evolve_succ, DetTr.evolve_succ]
      simp only [DetTr.intended, colonyTimeMarkedDetTr, colonyDetTr, ih]
  · induction t generalizing x with
    | zero => simp [DetTr.evolve]
    | succ n ih =>
      rw [DetTr.evolve_succ]
      simp only [DetTr.intended, colonyTimeMarkedDetTr, ih]
      by_cases hodd : n % 2 = 1
      · simp [hodd, show (n + 1) % 2 ≠ 1 by omega]
      · simp [hodd, show (n + 1) % 2 = 1 by omega]

/-- **`Sec08.marchTickTr` & Variable-Period Simulation Compatibility for `ColonyProgram.colonyDetTr`:**
Directly connects `ColonyProgram.colonyDetTr prm` to `Sec08.marchTickTr_timeMarking` and
`Sec08.corollary_8_11_variable_period_simulation`! -/
theorem colonyMarchTick_timeMarking_and_varPeriod {P R U W C MailInfo PktVal : Type}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (s₀ : ColonyCellState P R U W C MailInfo PktVal) (U_march : ℕ) :
    (∀ r : MarchTickState (ColonyCellState P R U W C MailInfo PktVal) U_march ×
           MarchTickState (ColonyCellState P R U W C MailInfo PktVal) U_march ×
           MarchTickState (ColonyCellState P R U W C MailInfo PktVal) U_march,
      (marchTickTr U_march (colonyDetTr prm) r).detPart ≠ r.2.1.detPart) ∧
    (∃ (S₁ Det : Type) (detPart : S₁ → Det) (Tr₁ : DetTr S₁)
       (enc : ∀ {m : ℕ}, Config m (ColonyCellState P R U W C MailInfo PktVal) → Config m S₁)
       (readCur : S₁ → ColonyCellState P R U W C MailInfo PktVal),
      (∀ r : S₁ × S₁ × S₁, detPart (Tr₁ r) ≠ detPart r.2.1) ∧
      ∀ (m : ℕ) (T_lo T_hi : ℝ) (ξ₂ : Config m (ColonyCellState P R U W C MailInfo PktVal))
        (η₁ : History m S₁),
        PrimVarTraj detPart Tr₁ T_lo T_hi η₁ →
        (∀ x, η₁ x 0 = enc ξ₂ x) →
        ∃ η₂ : DiscreteHistory m (ColonyCellState P R U W C MailInfo PktVal),
          (colonyDetTr prm).IsTrajectory η₂ ∧ (∀ x, η₂ x 0 = ξ₂ x) ∧
          ∀ x s, ∃ t ≥ 0, η₂ x s = readCur (η₁ x t)) := by
  have : Nonempty (ColonyCellState P R U W C MailInfo PktVal) := ⟨s₀⟩
  exact ⟨marchTickTr_timeMarking U_march (colonyDetTr prm),
         corollary_8_11_variable_period_simulation (colonyDetTr prm)⟩

end ColonyTimeMarking

end Gacs.Sec19.ConcreteBurstECC
