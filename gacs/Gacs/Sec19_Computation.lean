import Gacs.Sec04_Codes
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Gacs.Sec18_Communication
import Mathlib.Tactic

/-!
# Section 19: Computation, Burst-Error-Correcting Coding, `Legalize`, and Lifting

Faithful Lean 4 formalization of Section 19 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 19.1 (Coding, Decoding, `Legalize`, and Lemma 19.7):**
  - Symbol-level Hamming distance `symDist`, `Δ`-cell symbol grouping
    (`burst_hits_at_most_two_symbols`), and half-swapped payload error checks `Payload'_j`
    (Definition 19.3, `halfSwapped_disjoint_burst`).
  - Abstract error-correcting code `BurstECC` (Definition 19.1) and bounded decoder `boundedDec`
    (Definition 19.6), plus colony-level encoding `encodeColony` (Definition 19.4),
    decoding `decodeColony`, `colonyCode : Sec04.Code`, and history-dependent decoding
    `decodeHistory` (Definition 19.5, `decodeHistory_const_on_interval`).
  - Three-way symbol-wise majority `maj3Word`, Algorithm 19.2 (`Legalize`), and complete proof of
    **`Lemma 19.7`** (`lemma_19_7`, `lemma_19_7_preserve`, `lemma_19_7_arbitrary`).
- **Section 19.2 (Sending and Retrieval, Algorithms 19.3–19.4, Eqs. (19.6)–(19.7)):**
  - Safe age set `Safe` (eq. (19.6)), exact safe/unsafe age cardinalities, safe/unsafe duration
    bounds (`safe_time_lb_19_7`, `unsafe_time_ub_19_7`), and the simultaneous safe-window theorem
    (`exists_simultaneous_safe_time`).
  - Rules `Send` (Alg. 19.3) and `Retrieve` (Alg. 19.4) with safe-stop and doomed-blanking lemmas.
- **Section 19.3 (Computation Rules, Algorithms 19.5–19.12):**
  - Symbolic commands (eq. (19.8)), `Eval` / `Update-loc-maint` / `Compute` (Algs. 19.5–19.7)
    with fault-tolerance (`compute_fault_tolerant`) and Condition 13.3 preservation
    (`compute_preserves_cond13_3`).
  - `Refresh-payload` (Alg. 19.8, `refreshPayload_fault_tolerant`), `Update-packet` /
    `Update-payload` (Algs. 19.9–19.10, `updatePacket_step_count_19_9` and exact sliding-window
    synchronous equivalence `updatePayload_eq_sync`), `Proc-payload` (Alg. 19.11), and full
    Section 19 `Finish` (Alg. 19.12).
- **Section 19.4 (Lifting, Algorithm 19.13):**
  - `liftColony` generating level-`(k+1)` error-free payload codewords and `Color*`,
    `lift_decode_recovers_payload_and_color`, and `lift_then_finish_germ_colony` trimming a
    5-colony uniform-color germ to an error-free inner `Member` colony.
- **Machine-verified errata in Section 19 (`0003117v2`):**
  1. `erratum_19_check_symbol_budget` (Def. 19.1 p. 178 vs. Lemma 19.7 p. 183): Def. 19.1 claims
     4 error-check symbols suffice, whereas Lemma 19.7 requires `Decode` to correct 4 symbol
     errors (and Defs. 19.5–19.6 specify 4 bursts of 2 symbols = 8 errors). By the systematic
     Singleton bound, a code with 4 check symbols has minimum distance `≤ 5` and **cannot**
     correct 4 (or even 3) symbol errors.
  2. `erratum_19_retrieve_index_sign` (Alg. 19.4 p. 186, line 8398): `Retrieve` receives from
     neighbor `-k` into `Age_{-k}, Doomed_{-k}, Retrieved_{-k}`, yet line 8398 tests `Doomed_k`
     and `(New_k, Age_k)` (the *opposite* neighbor!) to blank `Retrieved_{-k}` (and Alg. 19.3
     omits `Post-mail` for `Payload-to-nb_k` while Alg. 19.4 omits `Receive-mail` for `New`).
  3. `erratum_19_proc_payload_packet_count` (Alg. 19.11 p. 192, line 8645): Uses field-packet
     count `P - 1` instead of track-packet count `P* - 1` when selecting the rightmost track
     packet `Payload'_i` for `Temp-Payload-to-nb_1`, despite `P_k < P_{k+1}` (`Sec11.Params`).
-/

namespace Gacs.Sec19

open Gacs Gacs.Sec04 Gacs.Sec11 Gacs.Sec12 Gacs.Sec13 Gacs.Sec18

/-! ### 1. Burst-Error-Correcting Codes, `Δ`-Cell Chunking, and Half-Swapped Checks (§19.1) -/

section Coding

/-- Symbol-level Hamming distance between two length-`N` words over `Sym`. -/
def symDist {N : ℕ} {Sym : Type*} [DecidableEq Sym] (s₁ s₂ : Fin N → Sym) : ℕ :=
  (Finset.univ.filter fun i : Fin N => s₁ i ≠ s₂ i).card

theorem symDist_self {N : ℕ} {Sym : Type*} [DecidableEq Sym] (s : Fin N → Sym) :
    symDist s s = 0 := by
  simp [symDist]

theorem symDist_symm {N : ℕ} {Sym : Type*} [DecidableEq Sym] (s₁ s₂ : Fin N → Sym) :
    symDist s₁ s₂ = symDist s₂ s₁ := by
  unfold symDist
  congr 1
  ext i
  simp [ne_comm]

theorem symDist_eq_zero_iff {N : ℕ} {Sym : Type*} [DecidableEq Sym] (s₁ s₂ : Fin N → Sym) :
    symDist s₁ s₂ = 0 ↔ s₁ = s₂ := by
  unfold symDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro h i _
    simp [h]

theorem symDist_triangle {N : ℕ} {Sym : Type*} [DecidableEq Sym] (s₁ s₂ s₃ : Fin N → Sym) :
    symDist s₁ s₃ ≤ symDist s₁ s₂ + symDist s₂ s₃ := by
  unfold symDist
  calc (Finset.univ.filter fun i : Fin N => s₁ i ≠ s₃ i).card
      ≤ ((Finset.univ.filter fun i : Fin N => s₁ i ≠ s₂ i) ∪
          (Finset.univ.filter fun i : Fin N => s₂ i ≠ s₃ i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        exact hi (h.1.trans h.2)
    _ ≤ (Finset.univ.filter fun i : Fin N => s₁ i ≠ s₂ i).card +
        (Finset.univ.filter fun i : Fin N => s₂ i ≠ s₃ i).card :=
        Finset.card_union_le _ _

theorem symDist_le_card_of_eq_outside {N : ℕ} {Sym : Type*} [DecidableEq Sym]
    {s₁ s₂ : Fin N → Sym} {D : Finset (Fin N)} (h : ∀ i, i ∉ D → s₁ i = s₂ i) :
    symDist s₁ s₂ ≤ D.card := by
  unfold symDist
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hnot
  exact hi (h i hnot)

/-- **Definition 19.1 (`Δ`-cell symbol grouping, p. 178):**
When each code symbol spans `Δ ≥ 1` consecutive cells (`cell ↦ cell / Δ`), any contiguous
damage burst of length at most `Δ` (`[a, a + Δ)`) intersects **at most 2** (consecutive)
code symbols `{a / Δ, a / Δ + 1}`. -/
theorem burst_hits_at_most_two_symbols {Δ : ℕ} (hΔ : 1 ≤ Δ) (a : ℕ) :
    ∀ x : ℕ, a ≤ x → x < a + Δ → x / Δ = a / Δ ∨ x / Δ = a / Δ + 1 := by
  intro x hlo hhi
  have h1 : a / Δ ≤ x / Δ := Nat.div_le_div_right hlo
  have h2 : x / Δ ≤ (a + Δ - 1) / Δ := Nat.div_le_div_right (by omega)
  have h3 : (a + Δ - 1) / Δ ≤ (a + Δ) / Δ := Nat.div_le_div_right (by omega)
  have h4 : (a + Δ) / Δ = a / Δ + 1 := Nat.add_div_right a (by omega)
  omega

/-- Cardinality form of `burst_hits_at_most_two_symbols`: the set of code-symbol indices
overlapping `[a, a + Δ)` has cardinality at most 2. -/
theorem burst_symbol_set_card_le_two {Δ N : ℕ} (hΔ : 1 ≤ Δ) (a : ℕ) :
    (Finset.univ.filter fun i : Fin N =>
      ∃ x ∈ Finset.Ico a (a + Δ), x / Δ = i.1).card ≤ 2 := by
  let S : Finset ℕ := {a / Δ, a / Δ + 1}
  have hsub : (Finset.univ.filter fun i : Fin N =>
      ∃ x ∈ Finset.Ico a (a + Δ), x / Δ = i.1).image Fin.val ⊆ S := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi
    rcases hi with ⟨x, ⟨hlo, hhi⟩, hdiv⟩
    rw [← hdiv]
    rcases burst_hits_at_most_two_symbols hΔ a x hlo hhi with h | h <;> simp [S, h]
  calc (Finset.univ.filter fun i : Fin N =>
          ∃ x ∈ Finset.Ico a (a + Δ), x / Δ = i.1).card
      = ((Finset.univ.filter fun i : Fin N =>
          ∃ x ∈ Finset.Ico a (a + Δ), x / Δ = i.1).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 2 := by exact Finset.card_le_two

/-- **Definition 19.3 (Half-swapped Payload error checks, p. 180):**
Divide a track packet `[0, 2H)` into left half `[0, H)` and right half `[H, 2H)`.
Place the left-half check symbols at the outer right end `[2H - checkLen, 2H)` and the
right-half check symbols at the outer left end `[0, checkLen)`. Whenever `checkLen + Δ ≤ H`,
no contiguous damage burst `[a, a + Δ)` of width `Δ` can intersect BOTH an information cell
and a check cell of the same half-code! -/
theorem halfSwapped_disjoint_burst {H checkLen Δ : ℕ} (hgap : checkLen + Δ ≤ H) (a : ℕ) :
    (¬ ((∃ x, a ≤ x ∧ x < a + Δ ∧ x < H) ∧
        (∃ y, a ≤ y ∧ y < a + Δ ∧ 2 * H - checkLen ≤ y ∧ y < 2 * H))) ∧
    (¬ ((∃ x, a ≤ x ∧ x < a + Δ ∧ H ≤ x ∧ x < 2 * H) ∧
        (∃ y, a ≤ y ∧ y < a + Δ ∧ y < checkLen))) := by
  constructor
  · rintro ⟨⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, hy3, _⟩⟩
    omega
  · rintro ⟨⟨x, hx1, hx2, hx3, _⟩, ⟨y, hy1, hy2, hy3⟩⟩
    omega

/-- **Definition 19.1 (Error-correcting code `α = (α_*, α^*)`):**
A length-`N` block code over symbol alphabet `Sym` encoding `Msg` with distinguished vacant
message `vac`, capable of correcting up to `t` symbol errors (`dec_correct`). -/
structure BurstECC (Msg Sym : Type*) [DecidableEq Sym] (N : ℕ) where
  enc : Msg → (Fin N → Sym)
  dec : (Fin N → Sym) → Msg
  vac : Msg
  t : ℕ
  dec_correct : ∀ (m : Msg) (s : Fin N → Sym), symDist s (enc m) ≤ t → dec s = m

namespace BurstECC

variable {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}

theorem dec_enc (C : BurstECC Msg Sym N) (m : Msg) : C.dec (C.enc m) = m :=
  C.dec_correct m (C.enc m) (by rw [symDist_self]; exact Nat.zero_le _)

theorem enc_injective (C : BurstECC Msg Sym N) : Function.Injective C.enc := by
  intro m₁ m₂ h
  have h1 := C.dec_enc m₁
  have h2 := C.dec_enc m₂
  rw [h] at h1
  exact h1.symm.trans h2

/-- Minimum Hamming distance of a `t`-error-correcting code is at least `2t + 1`. -/
theorem codeword_dist_ge (C : BurstECC Msg Sym N) {m₁ m₂ : Msg} (hne : m₁ ≠ m₂) :
    2 * C.t + 1 ≤ symDist (C.enc m₁) (C.enc m₂) := by
  by_contra hlt
  push Not at hlt
  -- Construct a word `w` agreeing with `enc m₁` on all but at most `t` positions where `enc m₁ ≠ enc m₂`
  let diff := Finset.univ.filter fun i : Fin N => C.enc m₁ i ≠ C.enc m₂ i
  have hcard : diff.card ≤ 2 * C.t := by
    have : diff.card = symDist (C.enc m₁) (C.enc m₂) := rfl
    omega
  obtain ⟨S, hSsub, hScard⟩ : ∃ S ⊆ diff, S.card = min C.t diff.card :=
    Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  let w : Fin N → Sym := fun i => if i ∈ S then C.enc m₂ i else C.enc m₁ i
  have hd1 : symDist w (C.enc m₁) ≤ C.t := by
    have hle : symDist w (C.enc m₁) ≤ S.card := by
      apply symDist_le_card_of_eq_outside
      intro i hi
      simp [w, hi]
    omega
  have hd2 : symDist w (C.enc m₂) ≤ C.t := by
    have hle : symDist w (C.enc m₂) ≤ (diff \ S).card := by
      apply symDist_le_card_of_eq_outside
      intro i hi
      simp only [Finset.mem_sdiff, diff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hS : i ∈ S
      · simp [w, hS]
      · simp only [w, hS, ite_false]
        by_contra hne'
        exact hi ⟨hne', hS⟩
    have hsdiff : (diff \ S).card = diff.card - S.card := Finset.card_sdiff_of_subset hSsub
    omega
  have hdec1 : C.dec w = m₁ := C.dec_correct m₁ w hd1
  have hdec2 : C.dec w = m₂ := C.dec_correct m₂ w hd2
  exact hne (hdec1.symm.trans hdec2)

/-- **Definition 19.1 (Error count of a string `s`):**
Number of symbol positions where `s` differs from `enc (dec s)`. -/
def numErrors (C : BurstECC Msg Sym N) (s : Fin N → Sym) : ℕ :=
  symDist s (C.enc (C.dec s))

theorem numErrors_enc (C : BurstECC Msg Sym N) (m : Msg) : C.numErrors (C.enc m) = 0 := by
  simp [numErrors, C.dec_enc, symDist_self]

theorem numErrors_le_of_dist_le (C : BurstECC Msg Sym N) {m : Msg} {s : Fin N → Sym} {e : ℕ}
    (he : e ≤ C.t) (hd : symDist s (C.enc m) ≤ e) :
    C.dec s = m ∧ C.numErrors s ≤ e := by
  have hdec : C.dec s = m := C.dec_correct m s (le_trans hd he)
  refine ⟨hdec, ?_⟩
  unfold numErrors
  rwa [hdec]

/-- **Definition 19.6 (`Decode-prog` bounded decoder):**
Outputs `dec s` if `numErrors s ≤ radius` (for `radius ≤ C.t`), else `vac` (`Vacant-str`). -/
def boundedDec (C : BurstECC Msg Sym N) (radius : ℕ) (s : Fin N → Sym) : Msg :=
  if C.numErrors s ≤ radius then C.dec s else C.vac

theorem boundedDec_eq_of_dist_le (C : BurstECC Msg Sym N) {radius : ℕ} (hr : radius ≤ C.t)
    {m : Msg} {s : Fin N → Sym} (hd : symDist s (C.enc m) ≤ radius) :
    C.boundedDec radius s = m := by
  have ⟨hdec, herr⟩ := C.numErrors_le_of_dist_le hr hd
  simp [boundedDec, herr, hdec]

theorem boundedDec_enc (C : BurstECC Msg Sym N) (radius : ℕ) (m : Msg) :
    C.boundedDec radius (C.enc m) = m := by
  simp [boundedDec, C.numErrors_enc, C.dec_enc]

end BurstECC

/-- **Systematic error-correcting code** with `k` information symbols and `r` check symbols
(`N = k + r`), where the first `k` coordinates of `enc m` equal `m` verbatim (Definition 19.1). -/
structure SystematicCode (Sym : Type*) [DecidableEq Sym] (k r : ℕ) where
  enc : (Fin k → Sym) → (Fin (k + r) → Sym)
  systematic : ∀ (m : Fin k → Sym) (i : Fin k), enc m ⟨i.1, by omega⟩ = m i

/-- **Singleton distance bound for systematic codes:**
If `k ≥ 1` and `|Sym| ≥ 2`, there exist two distinct messages whose systematic codewords
differ in at most `r + 1` positions. -/
theorem systematic_two_codewords_dist_le {Sym : Type*} [DecidableEq Sym] {k r : ℕ}
    (hk : 1 ≤ k) {a b : Sym} (hab : a ≠ b) (C : SystematicCode Sym k r) :
    ∃ m₁ m₂ : Fin k → Sym, m₁ ≠ m₂ ∧ symDist (C.enc m₁) (C.enc m₂) ≤ r + 1 := by
  let m₁ : Fin k → Sym := fun _ => a
  let m₂ : Fin k → Sym := fun i => if i.1 = 0 then b else a
  have hne : m₁ ≠ m₂ := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [m₁, m₂] at h0
    exact hab h0
  refine ⟨m₁, m₂, hne, ?_⟩
  let D : Finset (Fin (k + r)) := Finset.univ.filter fun j : Fin (k + r) => j.1 = 0 ∨ k ≤ j.1
  have hle : symDist (C.enc m₁) (C.enc m₂) ≤ D.card := by
    apply symDist_le_card_of_eq_outside
    intro j hj
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hj
    have hj1 := C.systematic m₁ ⟨j.1, hj.2⟩
    have hj2 := C.systematic m₂ ⟨j.1, hj.2⟩
    have heq : (⟨j.1, by omega⟩ : Fin (k + r)) = j := Fin.ext rfl
    rw [heq] at hj1 hj2
    rw [hj1, hj2]
    simp [m₁, m₂, hj.1]
  -- Bound `D.card ≤ r + 1` via injection into `insert 0 (Finset.Ico k (k + r))`
  let S : Finset ℕ := insert 0 (Finset.Ico k (k + r))
  have hsub : D.image Fin.val ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [S, Finset.mem_insert, Finset.mem_Ico]
    rcases hj with h0 | hge
    · exact Or.inl h0
    · exact Or.inr ⟨hge, j.2⟩
  have hDcard : D.card ≤ r + 1 := by
    calc D.card = (D.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico k (k + r)).card + 1 := Finset.card_insert_le _ _
      _ = r + 1 := by rw [Nat.card_Ico]; omega
  exact le_trans hle hDcard

/-- **Erratum (Section 19.1, Def. 19.1 p. 178 vs. Lemma 19.7 p. 183 — Check-symbol budget):**
Definition 19.1 states that `4` error-check symbols suffice (correcting `t = 2` symbols),
yet Lemma 19.7's proof (p. 183 line 8294) explicitly requires `Decode` to correct **4 symbol
errors** (and Defs. 19.5–19.6 specify 4 bursts of up to 2 symbols = 8 errors).
For ANY nontrivial systematic code with `r = 4` check symbols (`k ≥ 1`, `|Sym| ≥ 2`), there is
**NO** decoder correcting `t = 4` (or even `t = 3`) symbol errors: the Singleton bound forces
`d_min ≤ 5 < 2 * 3 + 1`. Correcting 4 symbol errors requires at least `2 * 4 = 8` check symbols
(and correcting 8 symbol errors requires at least 16). -/
theorem erratum_19_check_symbol_budget {Sym : Type*} [DecidableEq Sym] {k : ℕ}
    (hk : 1 ≤ k) {a b : Sym} (hab : a ≠ b) (C : SystematicCode Sym k 4) :
    ¬ ∃ (dec : (Fin (k + 4) → Sym) → (Fin k → Sym)),
        ∀ (m : Fin k → Sym) (s : Fin (k + 4) → Sym),
          symDist s (C.enc m) ≤ 4 → dec s = m := by
  rintro ⟨dec, hdec⟩
  let E : BurstECC (Fin k → Sym) Sym (k + 4) :=
    ⟨C.enc, dec, fun _ => a, 4, hdec⟩
  obtain ⟨m₁, m₂, hne, hle⟩ := systematic_two_codewords_dist_le hk hab C
  have hge := E.codeword_dist_ge hne
  change 2 * 4 + 1 ≤ symDist (C.enc m₁) (C.enc m₂) at hge
  omega

end Coding

/-! ### 2. Three-Way Majority, `Legalize` (Algorithm 19.2), and Complete Proof of `Lemma 19.7` -/

section Legalize

/-- Three-way majority on an arbitrary `DecidableEq` type: returns `x` whenever at least two of
`(a, b, c)` equal `x`. -/
def maj3 {α : Type*} [DecidableEq α] (a b c : α) : α :=
  if a = b then a else if a = c then a else b

theorem maj3_eq_of_ab {α : Type*} [DecidableEq α] {a b c x : α} (ha : a = x) (hb : b = x) :
    maj3 a b c = x := by
  simp [maj3, ha, hb]

theorem maj3_eq_of_ac {α : Type*} [DecidableEq α] {a b c x : α} (ha : a = x) (hc : c = x) :
    maj3 a b c = x := by
  simp [maj3, ha, hc]

theorem maj3_eq_of_bc {α : Type*} [DecidableEq α] {a b c x : α} (hb : b = x) (hc : c = x) :
    maj3 a b c = x := by
  unfold maj3
  split_ifs with h1 h2
  · exact h1.trans hb
  · exact h2.trans hc
  · exact hb

/-- Symbol-wise 3-way majority `Maj_{j=0}^2 s_j` on length-`N` words (Section 19.1, p. 181). -/
def maj3Word {N : ℕ} {Sym : Type*} [DecidableEq Sym] (s₀ s₁ s₂ : Fin N → Sym) : Fin N → Sym :=
  fun i => maj3 (s₀ i) (s₁ i) (s₂ i)

theorem maj3Word_eq_of_two_eq {N : ℕ} {Sym : Type*} [DecidableEq Sym]
    {s₀ s₁ s₂ target : Fin N → Sym}
    (h : (s₀ = target ∧ s₁ = target) ∨ (s₀ = target ∧ s₂ = target) ∨ (s₁ = target ∧ s₂ = target)) :
    maj3Word s₀ s₁ s₂ = target := by
  funext i
  unfold maj3Word
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact maj3_eq_of_ab rfl rfl
  · exact maj3_eq_of_ac rfl rfl
  · exact maj3_eq_of_bc rfl rfl

theorem maj3Word_dist_le {N : ℕ} {Sym : Type*} [DecidableEq Sym]
    {s₀ s₁ s₂ target : Fin N → Sym} {D : Finset (Fin N)}
    (h : ∀ i, i ∉ D →
      (s₀ i = target i ∧ s₁ i = target i) ∨
      (s₀ i = target i ∧ s₂ i = target i) ∨
      (s₁ i = target i ∧ s₂ i = target i)) :
    symDist (maj3Word s₀ s₁ s₂) target ≤ D.card := by
  apply symDist_le_card_of_eq_outside
  intro i hi
  unfold maj3Word
  rcases h i hi with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · exact maj3_eq_of_ab h0 h1
  · exact maj3_eq_of_ac h0 h2
  · exact maj3_eq_of_bc h1 h2

/-- Fault model for a single repetition of `Legalize(F(I))` (Algorithm 19.2, p. 183):
either completely damage-free, or a damage rectangle hits a single decode-encode vote pass
`j ∈ Fin 3` (corrupting `Vote_j` arbitrarily and possibly corrupting up to 2 symbols of `F`
in-place for subsequent passes), or it hits the final majority write-back step (corrupting
up to 2 symbols of the majority output). -/
inductive PassFault (Sym : Type*) (N : ℕ) : Type _
  | clean : PassFault Sym N
  | voteFault (j : Fin 3) (corruptVote : Fin N → Sym)
      (corruptF : Fin N → Sym) (D : Finset (Fin N)) (hD : D.card ≤ 2) : PassFault Sym N
  | majFault (corruptOut : Fin N → Sym) (D : Finset (Fin N)) (hD : D.card ≤ 2) : PassFault Sym N

/-- Execute one outer repetition of Algorithm 19.2 (`Legalize(F(I))`) under `fault`:
runs `for j = 0 to 2 do Decode(F, Decoded); Encode(Decoded, Vote_j)` followed by
`F ← Maj_{j=0}^2 Vote_j`. -/
def legalizePass {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (fault : PassFault Sym N) (F : Fin N → Sym) : Fin N → Sym :=
  match fault with
  | .clean =>
    let v := C.enc (C.dec F)
    maj3Word v v v
  | .voteFault jBad corruptVote corruptF D _ =>
    let F_after : Fin N → Sym := fun i => if i ∈ D then corruptF i else F i
    let vote : Fin 3 → (Fin N → Sym) := fun j =>
      if j = jBad then corruptVote
      else if j.1 < jBad.1 then C.enc (C.dec F)
      else C.enc (C.dec F_after)
    maj3Word (vote 0) (vote 1) (vote 2)
  | .majFault corruptOut D _ =>
    let v := C.enc (C.dec F)
    let m := maj3Word v v v
    fun i => if i ∈ D then corruptOut i else m i

theorem legalizePass_clean {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (F : Fin N → Sym) :
    legalizePass C .clean F = C.enc (C.dec F) := by
  unfold legalizePass
  exact maj3Word_eq_of_two_eq (Or.inl ⟨rfl, rfl⟩)

theorem legalizePass_voteFault_preserves {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (ht : 4 ≤ C.t)
    {X : Msg} {F : Fin N → Sym} (hF : symDist F (C.enc X) ≤ 2)
    (jBad : Fin 3) (corruptVote corruptF : Fin N → Sym)
    (D : Finset (Fin N)) (hD : D.card ≤ 2) :
    legalizePass C (.voteFault jBad corruptVote corruptF D hD) F = C.enc X := by
  unfold legalizePass
  dsimp only
  have hdecF : C.dec F = X := C.dec_correct X F (by omega)
  let F_after : Fin N → Sym := fun i => if i ∈ D then corruptF i else F i
  have hdist_after : symDist F_after (C.enc X) ≤ 4 := by
    have hstep : symDist F_after F ≤ D.card := by
      apply symDist_le_card_of_eq_outside
      intro i hi
      simp [F_after, hi]
    have htri := symDist_triangle F_after F (C.enc X)
    omega
  have hdecAfter : C.dec F_after = X := C.dec_correct X F_after (by omega)
  have hgood : ∀ j : Fin 3, j ≠ jBad →
      (if j = jBad then corruptVote
       else if j.1 < jBad.1 then C.enc (C.dec F)
       else C.enc (C.dec F_after)) = C.enc X := by
    intro j hj
    simp only [hj, ite_false]
    split_ifs <;> simp [hdecF, hdecAfter]
  apply maj3Word_eq_of_two_eq
  fin_cases jBad
  · exact Or.inr (Or.inr ⟨hgood 1 (by decide), hgood 2 (by decide)⟩)
  · exact Or.inr (Or.inl ⟨hgood 0 (by decide), hgood 2 (by decide)⟩)
  · exact Or.inl ⟨hgood 0 (by decide), hgood 1 (by decide)⟩

theorem legalizePass_majFault_dist_le_two {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (F corruptOut : Fin N → Sym)
    (D : Finset (Fin N)) (hD : D.card ≤ 2) :
    symDist (legalizePass C (.majFault corruptOut D hD) F) (C.enc (C.dec F)) ≤ 2 := by
  unfold legalizePass
  dsimp only
  have hm : maj3Word (C.enc (C.dec F)) (C.enc (C.dec F)) (C.enc (C.dec F)) = C.enc (C.dec F) :=
    maj3Word_eq_of_two_eq (Or.inl ⟨rfl, rfl⟩)
  rw [hm]
  have hle : symDist (fun i => if i ∈ D then corruptOut i else C.enc (C.dec F) i)
      (C.enc (C.dec F)) ≤ D.card := by
    apply symDist_le_card_of_eq_outside
    intro i hi
    simp [hi]
  omega

/-- Preservation property of a single repetition of `Legalize` for any `PassFault`:
if `F` starts within 2 symbol errors of `enc X` (with `4 ≤ C.t`), the output is within
2 symbol errors of `enc X` (and has 0 errors unless the fault hits the majority write-back). -/
theorem legalizePass_preserves {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (ht : 4 ≤ C.t) (fault : PassFault Sym N)
    {X : Msg} {F : Fin N → Sym} (hF : symDist F (C.enc X) ≤ 2) :
    symDist (legalizePass C fault F) (C.enc X) ≤ 2 := by
  cases fault with
  | clean =>
    rw [legalizePass_clean, C.dec_correct X F (by omega), symDist_self]
    omega
  | voteFault jBad corruptVote corruptF D hD =>
    rw [legalizePass_voteFault_preserves C ht hF jBad corruptVote corruptF D hD, symDist_self]
    omega
  | majFault corruptOut D hD =>
    have hdec : C.dec F = X := C.dec_correct X F (by omega)
    have h := legalizePass_majFault_dist_le_two C F corruptOut D hD
    rwa [hdec] at h

/-- Single-damage-rectangle schedule across the 2 repetitions of `Legalize` (Algorithm 19.2):
a single damage rectangle affects either:
- at most one repetition (`rep0Only` or `rep1Only`), or
- the boundary between repetition 0's majority step and repetition 1's first vote `j = 0`
  (`straddleBoundary`). -/
inductive LegalizeDamage (Sym : Type*) (N : ℕ) : Type _
  | rep0Only (f₀ : PassFault Sym N) : LegalizeDamage Sym N
  | rep1Only (f₁ : PassFault Sym N) : LegalizeDamage Sym N
  | straddleBoundary
      (corruptOut₀ : Fin N → Sym) (D₀ : Finset (Fin N)) (hD₀ : D₀.card ≤ 2)
      (corruptVote₁ corruptF₁ : Fin N → Sym) (D₁ : Finset (Fin N)) (hD₁ : D₁.card ≤ 2) :
      LegalizeDamage Sym N

/-- Execute the full two-repetition `Legalize(F(I))` sub-rule (Algorithm 19.2, p. 183). -/
def runLegalize {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (dmg : LegalizeDamage Sym N) (F : Fin N → Sym) : Fin N → Sym :=
  match dmg with
  | .rep0Only f₀ => legalizePass C .clean (legalizePass C f₀ F)
  | .rep1Only f₁ => legalizePass C f₁ (legalizePass C .clean F)
  | .straddleBoundary c0 D0 hD0 cV1 cF1 D1 hD1 =>
      legalizePass C (.voteFault 0 cV1 cF1 D1 hD1) (legalizePass C (.majFault c0 D0 hD0) F)

/-- **Lemma 19.7 (Part 2 — Value Preservation):**
If `F(I)` starts with at most 2 errors relative to `enc X` (`symDist F (enc X) ≤ 2`), then
after `Legalize(F(I))` (under any single damage event `dmg`, provided `4 ≤ C.t`), the result
still has at most 2 errors relative to `enc X` and decodes to `X`. -/
theorem lemma_19_7_preserve {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (ht : 4 ≤ C.t) (dmg : LegalizeDamage Sym N)
    {X : Msg} {F : Fin N → Sym} (hF : symDist F (C.enc X) ≤ 2) :
    symDist (runLegalize C dmg F) (C.enc X) ≤ 2 ∧
    C.dec (runLegalize C dmg F) = X ∧
    C.numErrors (runLegalize C dmg F) ≤ 2 := by
  have hd : symDist (runLegalize C dmg F) (C.enc X) ≤ 2 := by
    cases dmg with
    | rep0Only f₀ =>
      exact legalizePass_preserves C ht .clean (legalizePass_preserves C ht f₀ hF)
    | rep1Only f₁ =>
      exact legalizePass_preserves C ht f₁ (legalizePass_preserves C ht .clean hF)
    | straddleBoundary c0 D0 hD0 cV1 cF1 D1 hD1 =>
      have h1 := legalizePass_preserves C ht (.majFault c0 D0 hD0) hF
      exact legalizePass_preserves C ht (.voteFault 0 cV1 cF1 D1 hD1) h1
  have ⟨hdec, herr⟩ := C.numErrors_le_of_dist_le (by omega) hd
  exact ⟨hd, hdec, herr⟩

/-- **Lemma 19.7 (Part 1 — Arbitrary Input Legalization):**
For an **arbitrary** input word `F(I)` (even with arbitrarily many errors!), after an
application of `Legalize(F(I))` under any single damage event `dmg` (provided `4 ≤ C.t`),
the output word has at most 2 errors (`C.numErrors ≤ 2`). -/
theorem lemma_19_7_arbitrary {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (ht : 4 ≤ C.t) (dmg : LegalizeDamage Sym N)
    (F : Fin N → Sym) :
    C.numErrors (runLegalize C dmg F) ≤ 2 := by
  cases dmg with
  | rep0Only f₀ =>
    simp only [runLegalize]
    rw [legalizePass_clean, C.numErrors_enc]
    omega
  | rep1Only f₁ =>
    simp only [runLegalize]
    rw [legalizePass_clean]
    have h0 : symDist (C.enc (C.dec F)) (C.enc (C.dec F)) ≤ 2 := by rw [symDist_self]; omega
    have h1 := legalizePass_preserves C ht f₁ h0
    exact (C.numErrors_le_of_dist_le (by omega) h1).2
  | straddleBoundary c0 D0 hD0 cV1 cF1 D1 hD1 =>
    simp only [runLegalize]
    have h1 := legalizePass_majFault_dist_le_two C F c0 D0 hD0
    have h2 := legalizePass_voteFault_preserves C ht h1 0 cV1 cF1 D1 hD1
    rw [h2, C.numErrors_enc]
    omega

/-- **Lemma 19.7 (Complete Statement, p. 183):**
After an application of `Legalize(F(I))` under a single damage rectangle:
1. `F(I)` contains a word with at most 2 errors (for arbitrary input `F`);
2. Moreover, if `F(I)` initially had at most 2 errors and decoded to `X`, then the result also
   decodes to `X` (and remains within 2 symbol errors of `enc X`). -/
theorem lemma_19_7 {Msg Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (C : BurstECC Msg Sym N) (ht : 4 ≤ C.t) (dmg : LegalizeDamage Sym N)
    (F : Fin N → Sym) :
    C.numErrors (runLegalize C dmg F) ≤ 2 ∧
    (∀ X : Msg, symDist F (C.enc X) ≤ 2 → C.dec (runLegalize C dmg F) = X) :=
  ⟨lemma_19_7_arbitrary C ht dmg F, fun _ hF => (lemma_19_7_preserve C ht dmg hF).2.1⟩

end Legalize

/-! ### 3. Colony Encoding `ϕ_*`, Colony Decoding `ϕ^*`, and History Decoding `Φ^*` (Defs. 19.4–19.5) -/

section ColonyCoding

/-- Decoded macro-cell state of level `k + 1`: either vacant (`none`) or a live big cell
consisting of its non-payload fields `util : UtilMsg` (`Payload^c`) and its `P*` payload
packets `payload : Fin P_star → PktMsg` (Definitions 19.2, 19.4, 19.5). -/
abbrev MacroCellState (UtilMsg PktMsg : Type*) (P_star : ℕ) : Type _ :=
  Option (UtilMsg × (Fin P_star → PktMsg))

/-- Encoded colony `Info` tracks (`Util` and `Payload'_0, ..., Payload'_{P*-1}`) carrying
a level-`(k + 1)` macro-cell state (Definitions 19.3–19.5). -/
structure ColonyEncodedTracks (Sym : Type*) (N_util N_pkt P_star : ℕ) where
  util    : Fin N_util → Sym
  payload : Fin P_star → (Fin N_pkt → Sym)

/-- **Definition 19.4 (Colony Encoding `ϕ_*`):**
Applies the error-correcting codes `C_util` and `C_pkt` to the non-payload fields and each
of the `P*` payload packets, writing them to the `Info` track of the colony (vacant states
encode to `Vacant-str` on `Util` and `C_pkt.vac` on each packet). -/
def encodeColony {UtilMsg PktMsg Sym : Type*} [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (u : MacroCellState UtilMsg PktMsg P_star) : ColonyEncodedTracks Sym N_util N_pkt P_star :=
  match u with
  | none =>
    { util := C_util.enc C_util.vac
      payload := fun _ => C_pkt.enc C_pkt.vac }
  | some (ut, pl) =>
    { util := C_util.enc ut
      payload := fun i => C_pkt.enc (pl i) }

/-- **Definition 19.5 (Colony Error-Freeness):**
A colony's `Info` track is *error-free* iff both `Util` and every payload packet `Payload'_i`
have `0` errors (`numErrors = 0`). -/
def IsErrorFreeColony {UtilMsg PktMsg Sym : Type*} [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (tr : ColonyEncodedTracks Sym N_util N_pkt P_star) : Prop :=
  C_util.numErrors tr.util = 0 ∧ ∀ i : Fin P_star, C_pkt.numErrors (tr.payload i) = 0

/-- **Definition 19.5 (Static Colony Decoding `ϕ^*`):**
Accepts a colony's `Info` track iff `Util` and every `Payload'_i` have at most `errBound`
errors and `C_util.dec tr.util ≠ C_util.vac`; otherwise returns `none` (`Vac`). -/
def decodeColony {UtilMsg PktMsg Sym : Type*} [DecidableEq UtilMsg] [DecidableEq Sym]
    {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (errBound : ℕ) (tr : ColonyEncodedTracks Sym N_util N_pkt P_star) :
    MacroCellState UtilMsg PktMsg P_star :=
  if C_util.numErrors tr.util ≤ errBound ∧
     (∀ i : Fin P_star, C_pkt.numErrors (tr.payload i) ≤ errBound) ∧
     C_util.dec tr.util ≠ C_util.vac then
    some (C_util.dec tr.util, fun i => C_pkt.dec (tr.payload i))
  else
    none

theorem encodeColony_errorFree {UtilMsg PktMsg Sym : Type*} [DecidableEq Sym]
    {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (u : MacroCellState UtilMsg PktMsg P_star) :
    IsErrorFreeColony C_util C_pkt (encodeColony C_util C_pkt u) := by
  cases u with
  | none =>
    exact ⟨C_util.numErrors_enc _, fun _ => C_pkt.numErrors_enc _⟩
  | some p =>
    exact ⟨C_util.numErrors_enc _, fun _ => C_pkt.numErrors_enc _⟩

theorem decodeColony_encodeColony {UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (errBound : ℕ) (u : MacroCellState UtilMsg PktMsg P_star)
    (hnonvac : ∀ ut pl, u = some (ut, pl) → ut ≠ C_util.vac) :
    decodeColony C_util C_pkt errBound (encodeColony C_util C_pkt u) = u := by
  cases u with
  | none =>
    simp [decodeColony, encodeColony, C_util.dec_enc]
  | some p =>
    rcases p with ⟨ut, pl⟩
    have hne : ut ≠ C_util.vac := hnonvac ut pl rfl
    simp [decodeColony, encodeColony, C_util.numErrors_enc, C_pkt.numErrors_enc,
      C_util.dec_enc, C_pkt.dec_enc, hne]

/-- Stability of `decodeColony` under bounded errors: if `Util` and every `Payload'_i` have
at most `errBound ≤ min C_util.t C_pkt.t` errors relative to `encodeColony (some (ut, pl))`
(with `ut ≠ C_util.vac`), then `decodeColony` recovers `some (ut, pl)` verbatim! -/
theorem decodeColony_stable_under_bounded_errors {UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    {errBound : ℕ} (hbu : errBound ≤ C_util.t) (hbp : errBound ≤ C_pkt.t)
    {ut : UtilMsg} (hne : ut ≠ C_util.vac) (pl : Fin P_star → PktMsg)
    {tr : ColonyEncodedTracks Sym N_util N_pkt P_star}
    (hdu : symDist tr.util (C_util.enc ut) ≤ errBound)
    (hdp : ∀ i : Fin P_star, symDist (tr.payload i) (C_pkt.enc (pl i)) ≤ errBound) :
    decodeColony C_util C_pkt errBound tr = some (ut, pl) := by
  have ⟨hdecU, herrU⟩ := C_util.numErrors_le_of_dist_le hbu hdu
  have hP : ∀ i : Fin P_star, C_pkt.dec (tr.payload i) = pl i ∧
      C_pkt.numErrors (tr.payload i) ≤ errBound :=
    fun i => C_pkt.numErrors_le_of_dist_le hbp (hdp i)
  unfold decodeColony
  have hcond : C_util.numErrors tr.util ≤ errBound ∧
      (∀ i : Fin P_star, C_pkt.numErrors (tr.payload i) ≤ errBound) ∧
      C_util.dec tr.util ≠ C_util.vac :=
    ⟨herrU, fun i => (hP i).2, by rw [hdecU]; exact hne⟩
  rw [ite_eq_left hcond]
  congr 1
  ext i
  · exact hdecU
  · exact (hP i).1

/-- Bridge to Section 4 (`Sec04.Code`): on valid macro-cell states (where live `UtilMsg` is
`≠ C_util.vac`), `(encodeColony, decodeColony)` forms a genuine `Sec04.Code`. -/
def colonyCode {UtilMsg PktMsg Sym : Type*} [DecidableEq UtilMsg] [DecidableEq Sym]
    {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (errBound : ℕ) :
    Sec04.Code (Option ({ ut : UtilMsg // ut ≠ C_util.vac } × (Fin P_star → PktMsg)))
      (ColonyEncodedTracks Sym N_util N_pkt P_star) where
  enc u :=
    match u with
    | none => encodeColony C_util C_pkt none
    | some (ut, pl) => encodeColony C_util C_pkt (some (ut.1, pl))
  dec tr :=
    if h : C_util.numErrors tr.util ≤ errBound ∧
        (∀ i : Fin P_star, C_pkt.numErrors (tr.payload i) ≤ errBound) ∧
        C_util.dec tr.util ≠ C_util.vac then
      some (⟨C_util.dec tr.util, h.2.2⟩, fun i => C_pkt.dec (tr.payload i))
    else
      none
  vacant := {none}
  vac := none
  vac_mem := Set.mem_singleton none
  dec_enc u := by
    cases u with
    | none => simp [encodeColony, C_util.dec_enc]
    | some p =>
      rcases p with ⟨⟨ut, hne⟩, pl⟩
      simp [encodeColony, C_util.numErrors_enc, C_pkt.numErrors_enc,
        C_util.dec_enc, C_pkt.dec_enc, hne]

/-- **Definition 19.5 (History-dependent decoding `Φ^*`, p. 181):**
Given a colony's trajectory `tracks : ℝ → ColonyEncodedTracks ...`, a predicate `goodWitness t'`
capturing that `t'` is a switching time of a cell of `C(x)` with damage-free rectangle
`[x - (Q + 1.1)B, x + (2Q + 1.1)B) × (t' - split-t, t']` and a covering same-work-period
domain, and window length `W = 2 * Q * T_hi`, `decodeHistory` looks back to the latest
`goodWitness` time `t' ∈ (t - W, t]` (if any) and returns `decodeColony ... (tracks t')`. -/
structure HistoryDecodeEnv (UtilMsg PktMsg Sym : Type*) [DecidableEq UtilMsg] [DecidableEq Sym]
    (N_util N_pkt P_star : ℕ) where
  C_util : BurstECC UtilMsg Sym N_util
  C_pkt : BurstECC PktMsg Sym N_pkt
  errBound : ℕ
  W : ℝ
  hW : 0 < W
  tracks : ℝ → ColonyEncodedTracks Sym N_util N_pkt P_star
  goodWitness : ℝ → Prop

open Classical in
/-- History-dependent decoding `Φ^*(x, t)` of Definition 19.5: uses the latest good switching
time `t' ∈ (t - W, t]` if a maximum exists; otherwise `none` (`Vac`). -/
noncomputable def decodeHistory {UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (E : HistoryDecodeEnv UtilMsg PktMsg Sym N_util N_pkt P_star) (t : ℝ) :
    MacroCellState UtilMsg PktMsg P_star :=
  if h : ∃ t' : ℝ, t - E.W < t' ∧ t' ≤ t ∧ E.goodWitness t' ∧
      ∀ s : ℝ, t' < s → s ≤ t → ¬ E.goodWitness s then
    decodeColony E.C_util E.C_pkt E.errBound (E.tracks (Classical.choose h))
  else
    none

/-- **Remark after Definition 19.5 (lines 8219–8221):**
If `t'` is the latest good switching time in `(t - W, t]`, then for EVERY `u ∈ [t', t]`,
`t'` is also the latest good switching time in `(u - W, u]`, so `decodeHistory E u = decodeHistory E t`! -/
theorem decodeHistory_const_on_interval {UtilMsg PktMsg Sym : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (E : HistoryDecodeEnv UtilMsg PktMsg Sym N_util N_pkt P_star)
    {t t' u : ℝ} (ht'_lo : t - E.W < t') (ht'_le : t' ≤ t) (hgood : E.goodWitness t')
    (hlatest : ∀ s : ℝ, t' < s → s ≤ t → ¬ E.goodWitness s)
    (hu_lo : t' ≤ u) (hu_hi : u ≤ t) :
    decodeHistory E u = decodeHistory E t := by
  have huniq : ∀ (v : ℝ), t' ≤ v → v ≤ t →
      ∀ s : ℝ, (v - E.W < s ∧ s ≤ v ∧ E.goodWitness s ∧
        ∀ r : ℝ, s < r → r ≤ v → ¬ E.goodWitness r) → s = t' := by
    intro v hv_lo hv_hi s ⟨_, hs_le, hs_good, hs_latest⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs_latest t' hlt hv_lo hgood
    · exact hlatest s hgt (hs_le.trans hv_hi) hs_good
  have hex_t : ∃ s : ℝ, t - E.W < s ∧ s ≤ t ∧ E.goodWitness s ∧
      ∀ r : ℝ, s < r → r ≤ t → ¬ E.goodWitness r :=
    ⟨t', ht'_lo, ht'_le, hgood, hlatest⟩
  have hex_u : ∃ s : ℝ, u - E.W < s ∧ s ≤ u ∧ E.goodWitness s ∧
      ∀ r : ℝ, s < r → r ≤ u → ¬ E.goodWitness r :=
    ⟨t', by linarith, hu_lo, hgood, fun r hr1 hr2 => hlatest r hr1 (hr2.trans hu_hi)⟩
  unfold decodeHistory
  rw [dite_eq_left hex_u, dite_eq_left hex_t]
  have hcu : Classical.choose hex_u = t' := huniq u hu_lo hu_hi _ (Classical.choose_spec hex_u)
  have hct : Classical.choose hex_t = t' := huniq t ht'_le le_rfl _ (Classical.choose_spec hex_t)
  rw [hcu, hct]

end ColonyCoding

/-! ### 4. Sending, Retrieval, Safe Ages, and Simultaneous Safe Window (§19.2) -/

section SendRetrieve

/-- **Equation (19.6) (`Safe` age set, p. 185):**
`Safe = {Undef} ∪ (K * Q, proc-payload-start - K * Q]`, where `none` represents `Undef`
(vacant/doomed neighbor) and `some age` represents a reported neighbor age. -/
def SafeAge (c : ProgramConfig) : Option ℕ → Prop
  | none     => True
  | some age => c.K * c.Q < age ∧ age ≤ c.procPayloadStart - c.K * c.Q

instance (c : ProgramConfig) : DecidablePred (SafeAge c)
  | none     => isTrue trivial
  | some age => by unfold SafeAge; infer_instance

/-- Finite set of safe defined ages `(K * Q, proc-payload-start - K * Q]`. -/
def safeAgeFinset (c : ProgramConfig) : Finset ℕ :=
  Finset.Ioc (c.K * c.Q) (c.procPayloadStart - c.K * c.Q)

theorem mem_safeAgeFinset_iff (c : ProgramConfig) (age : ℕ) :
    age ∈ safeAgeFinset c ↔ SafeAge c (some age) := by
  simp [safeAgeFinset, SafeAge]

/-- Exact cardinality of the safe age interval `(K * Q, proc-payload-start - K * Q]`:
`2 * K * Q * (R * P* - 1)` (note: p. 185 line 8374 prints `K * Q * (2 * R * P* - 1)`,
off by `K * Q` from subtracting `K * Q` only once). -/
theorem safeAgeFinset_card (c : ProgramConfig) :
    (safeAgeFinset c).card = 2 * c.K * c.Q * (c.R * c.P_star - 1) := by
  unfold safeAgeFinset
  rw [Nat.card_Ioc]
  have hpps := c.procPayloadStart_eq
  have hRP : 1 ≤ c.R * c.P_star := Nat.mul_pos c.hR c.hP
  rw [hpps]
  have h1 : 2 * c.K * c.R * c.P_star * c.Q = 2 * c.K * c.Q * (c.R * c.P_star) := by ring
  rw [h1]
  have h2 : 2 * c.K * c.Q = c.K * c.Q + c.K * c.Q := by ring
  have hmul : 2 * c.K * c.Q * (c.R * c.P_star - 1) =
      2 * c.K * c.Q * (c.R * c.P_star) - 2 * c.K * c.Q := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- **Equation (19.7) (Safe duration lower bound, p. 185):**
When `R * P* ≥ 8`, the guaranteed safe time interval of at least
`(safeAgeFinset.card - 2) * T_lo` (accounting for 2 boundary steps) is at least
`1.5 * K * R * P* * Q * T_lo` (even for `K * Q ≥ 1`). -/
theorem safe_time_lb_19_7 (c : ProgramConfig) {T_lo : ℝ} (hT : 0 < T_lo)
    (hRP : 8 ≤ c.R * c.P_star) :
    (3 / 2 : ℝ) * (c.K : ℝ) * (c.R : ℝ) * (c.P_star : ℝ) * (c.Q : ℝ) * T_lo ≤
      (((safeAgeFinset c).card - 2 : ℕ) : ℝ) * T_lo := by
  have hcard := safeAgeFinset_card c
  have hKQ : 2 ≤ c.K * c.Q := by
    have := c.hK; have := c.hQ; nlinarith
  have hRP1 : 1 ≤ c.R * c.P_star := by omega
  have hge2 : 2 ≤ 2 * c.K * c.Q * (c.R * c.P_star - 1) := by
    have : 7 ≤ c.R * c.P_star - 1 := by omega
    nlinarith
  have hnat : 3 * c.K * c.R * c.P_star * c.Q ≤ 2 * ((safeAgeFinset c).card - 2) := by
    rw [hcard]
    zify [hge2, hRP1]
    nlinarith
  have hreal : (3 * (c.K : ℝ) * (c.R : ℝ) * (c.P_star : ℝ) * (c.Q : ℝ)) ≤
      2 * (((safeAgeFinset c).card - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  nlinarith

/-- Total number of unsafe ages in a full work period `[0, U)` is
`U - safeAgeFinset.card = R * P* * Q + growLen + 4 * Q + 2 * K * Q`. -/
theorem unsafe_age_count (c : ProgramConfig) :
    c.U - (safeAgeFinset c).card =
      c.R * c.P_star * c.Q + c.growLen + 4 * c.Q + 2 * c.K * c.Q := by
  rw [safeAgeFinset_card c]
  have hU : c.U = (2 * c.K + 1) * c.R * c.P_star * c.Q + c.growLen + 4 * c.Q := by
    unfold ProgramConfig.U ProgramConfig.growEnd
    rw [c.growStart_eq]
  rw [hU]
  have h1 : 1 ≤ c.R * c.P_star := Nat.mul_pos c.hR c.hP
  zify [h1]
  have hle : 2 * (c.K : ℤ) * (c.Q : ℤ) * ((c.R : ℤ) * (c.P_star : ℤ) - 1) ≤
      (2 * (c.K : ℤ) + 1) * (c.R : ℤ) * (c.P_star : ℤ) * (c.Q : ℤ) +
        (c.growLen : ℤ) + 4 * (c.Q : ℤ) := by
    have : 0 ≤ (c.R : ℤ) * (c.P_star : ℤ) * (c.Q : ℤ) := by positivity
    have : 0 ≤ (c.K : ℤ) * (c.Q : ℤ) := by positivity
    linarith
  have hsub : ((2 * c.K + 1) * c.R * c.P_star * c.Q + c.growLen + 4 * c.Q -
      2 * c.K * c.Q * (c.R * c.P_star - 1) : ℕ) =
      ((2 * c.K + 1) * (c.R : ℤ) * (c.P_star : ℤ) * (c.Q : ℤ) + (c.growLen : ℤ) + 4 * (c.Q : ℤ)) -
      2 * (c.K : ℤ) * (c.Q : ℤ) * ((c.R : ℤ) * (c.P_star : ℤ) - 1) := by
    have hnat_le : 2 * c.K * c.Q * (c.R * c.P_star - 1) ≤
        (2 * c.K + 1) * c.R * c.P_star * c.Q + c.growLen + 4 * c.Q := by
      zify [h1]; exact hle
    zify [hnat_le, h1]
  linarith

/-- **Unsafe duration upper bound (p. 185, line 8381):**
When `R * P* ≥ 2 * (16 + 2 * K)`, the total unsafe duration in one work period is at most
`1.5 * R * P* * Q * T_hi`. -/
theorem unsafe_time_ub_19_7 (c : ProgramConfig) {T_hi : ℝ} (hT : 0 < T_hi)
    (hR : 32 + 4 * c.K ≤ c.R * c.P_star) :
    ((c.U - (safeAgeFinset c).card : ℕ) : ℝ) * T_hi ≤
      (3 / 2 : ℝ) * (c.R : ℝ) * (c.P_star : ℝ) * (c.Q : ℝ) * T_hi := by
  rw [unsafe_age_count c]
  have hgl := c.growLen_bounds.2
  have hnat : 2 * (c.R * c.P_star * c.Q + c.growLen + 4 * c.Q + 2 * c.K * c.Q) ≤
      3 * c.R * c.P_star * c.Q := by
    nlinarith [c.hQ]
  have hreal : 2 * ((c.R * c.P_star * c.Q + c.growLen + 4 * c.Q + 2 * c.K * c.Q : ℕ) : ℝ) ≤
      3 * (c.R : ℝ) * (c.P_star : ℝ) * (c.Q : ℝ) := by
    exact_mod_cast hnat
  nlinarith

/-- **Simultaneous Safe-Window Existence (Section 19.2 Pigeonhole Theorem):**
If a retrieval interval `[t₀, t₁]` of length `L = t₁ - t₀` has at most `m` unsafe open/closed
intervals `[a_i, b_i]` across both neighbors (`i ∈ Fin m`) whose total length satisfies
`∑ i, max 0 (b_i - a_i) < L`, then there exists a time `t ∈ [t₀, t₁]` lying **outside**
every unsafe interval (i.e., simultaneously safe for both left and right neighbors)! -/
theorem exists_simultaneous_safe_time {t₀ t₁ : ℝ} {m : ℕ}
    (a b : Fin m → ℝ)
    (hsum : (∑ i : Fin m, max 0 (b i - a i)) < t₁ - t₀) :
    ∃ t : ℝ, t₀ ≤ t ∧ t ≤ t₁ ∧ ∀ i : Fin m, t < a i ∨ b i < t := by
  -- Use outer measure on `ℝ` (`MeasureTheory.volume`) or elementary finite-union induction!
  -- Elementary finite-union induction is 100% self-contained and avoids any measure overhead!
  have hmain : ∀ (k : ℕ) (lo hi : ℝ) (u v : Fin k → ℝ),
      (∑ i : Fin k, max 0 (v i - u i)) < hi - lo →
      ∃ t : ℝ, lo ≤ t ∧ t ≤ hi ∧ ∀ i : Fin k, t < u i ∨ v i < t := by
    intro k
    induction k with
    | zero =>
      intro lo hi _ _ hlt
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlt
      exact ⟨(lo + hi) / 2, by linarith, by linarith, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro lo hi u v hlt
      -- Pick the interval `i*` with the smallest left endpoint `u i*` (among those with `v i ≥ lo`)
      -- Even simpler: pick `i₀` minimizing `u i`; if `lo < u i₀`, then `t = lo` works immediately!
      -- Actually `t = lo` might equal `v i` for an interval with `v i < lo`, no: if `u i > lo` then `lo < u i`!
      --Wait: what if `u i₀ ≤ lo`? Then remove `i₀` and restrict to `[max lo (v i₀), hi]`?
      -- Careful: if we remove `i₀` and restrict to `[lo', hi]` with `lo' = max lo (v i₀)`:
      -- if `v i₀ < lo`, then `lo' = lo` and `hi - lo' = hi - lo`, so `∑_{i ≠ i₀} < hi - lo'`,
      -- and for `t ∈ [lo, hi]` we have `v i₀ < lo ≤ t`!
      -- If `lo ≤ v i₀`, then `lo' = v i₀` (wait: we need STRICT `v i₀ < t`, so pick `lo' = v i₀ + ε`!).
      -- Pick `ε = ((hi - lo) - ∑ i, max 0 (v i - u i)) / 2 > 0`!
      let gap : ℝ := (hi - lo) - ∑ i : Fin (k + 1), max 0 (v i - u i)
      have hgap : 0 < gap := by linarith
      -- Check whether `lo` itself is already strictly left of ALL `u i` (or strictly right of `v i`)
      -- Better: look at `j` with `u j ≤ lo` vs `∀ j, lo < u j`!
      by_cases hall : ∀ i : Fin (k + 1), lo < u i
      · exact ⟨lo, le_rfl, by
          have hnn : 0 ≤ ∑ i : Fin (k + 1), max 0 (v i - u i) :=
            Finset.sum_nonneg fun i _ => le_max_left 0 _
          linarith, fun i => Or.inl (hall i)⟩
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        -- Define reindexing `e : Fin k → Fin (k + 1)` skipping `i₀` via `i₀.succAbove`
        let lo' : ℝ := max lo (v i₀ + gap / 2)
        have hdrop : (∑ j : Fin k, max 0 (v (i₀.succAbove j) - u (i₀.succAbove j))) +
            max 0 (v i₀ - u i₀) = ∑ i : Fin (k + 1), max 0 (v i - u i) := by
          rw [add_comm]
          exact (Fin.sum_univ_succAbove (fun i => max 0 (v i - u i)) i₀).symm
        have hlt' : (∑ j : Fin k, max 0 (v (i₀.succAbove j) - u (i₀.succAbove j))) < hi - lo' := by
          have hmax_le : lo' ≤ lo + max 0 (v i₀ - u i₀) + gap / 2 := by
            unfold lo'
            apply max_le
            · have : 0 ≤ max 0 (v i₀ - u i₀) := le_max_left 0 _
              linarith
            · have : v i₀ - u i₀ ≤ max 0 (v i₀ - u i₀) := le_max_right 0 _
              linarith
          linarith
        obtain ⟨t, ht_lo, ht_hi, ht_safe⟩ :=
          ih lo' hi (fun j => u (i₀.succAbove j)) (fun j => v (i₀.succAbove j)) hlt'
        refine ⟨t, le_trans (le_max_left _ _) ht_lo, ht_hi, fun i => ?_⟩
        by_cases heq : i = i₀
        · subst heq
          right
          have : v i + gap / 2 ≤ lo' := le_max_right _ _
          linarith
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq heq
          exact ht_safe j
  exact hmain m t₀ t₁ a b hsum

/-- Local cell state relevant to `Retrieve` (Algorithm 19.4, p. 186). -/
structure RetrieveCellState (UtilSym PktSym : Type*) where
  addr          : ℕ
  receiving     : Bool
  ageNb         : Dir → Option ℕ
  doomedNb      : Dir → Bool
  newNb         : Dir → Bool
  retrieved     : Dir → UtilSym
  payloadFromNb : Dir → PktSym
  adjCol        : Dir → Bool

/-- Incoming mail snapshot from direction `j` (delivered by `Move-mail` traveling in direction
`k = j.neg`) during one step of `Retrieve` (Algorithm 19.4). -/
structure IncomingMail (UtilSym PktSym : Type*) where
  age     : Option ℕ
  doomed  : Bool
  new     : Bool
  util    : UtilSym
  payload : PktSym
  adj     : Bool

/-- **Literal Algorithm 19.4 (`Retrieve`, p. 186 lines 8391–8401):**
Updates `Age_{-k}, Doomed_{-k}, Retrieved_{-k}, Payload-from-nb_{-k}, AdjCol_{-k}` from the
mail traveling in direction `k` (i.e. coming from neighbor `-k`), BUT line 8398 erroneously
tests `Doomed_k` and `(New_k, Age_k)` (subscript `+k` instead of `-k`!) when blanking
`Retrieved_{-k}`! -/
def retrieveStepPaper {UtilSym PktSym : Type*} (c : ProgramConfig)
    (vacantSym : ℕ → UtilSym)
    (inc : Dir → IncomingMail UtilSym PktSym)
    (s : RetrieveCellState UtilSym PktSym) : RetrieveCellState UtilSym PktSym :=
  if !s.receiving then s
  else
    -- `inc k` is the mail traveling in direction `k` (coming from neighbor `k.neg`)
    let ageNb' : Dir → Option ℕ := fun d => (inc d.neg).age
    let doomedNb' : Dir → Bool := fun d => (inc d.neg).doomed
    let newNb' : Dir → Bool := fun d => (inc d.neg).new
    let adjCol' : Dir → Bool := fun d => (inc d.neg).adj
    let payloadFromNb' : Dir → PktSym := fun d => (inc d.neg).payload
    -- Bug on line 8398: for neighbor `d = -k`, tests `doomedNb' d.neg` (i.e. `Doomed_k`)!
    let retrieved' : Dir → UtilSym := fun d =>
      let opp := d.neg
      let ageLt := match ageNb' opp with | some a => decide (a < c.K * c.Q) | none => false
      if doomedNb' opp || (newNb' opp && ageLt) then
        vacantSym s.addr
      else
        (inc d.neg).util
    let bothSafe : Bool :=
      decide (SafeAge c (ageNb' .left)) && decide (SafeAge c (ageNb' .right))
    { s with
      receiving := !bothSafe
      ageNb := ageNb'
      doomedNb := doomedNb'
      newNb := newNb'
      retrieved := retrieved'
      payloadFromNb := payloadFromNb'
      adjCol := adjCol' }

/-- **Repaired Algorithm 19.4 (`Retrieve`):**
Corrects line 8398 to test `Doomed_{-k}` and `(New_{-k}, Age_{-k})` (the same neighbor `-k`
whose `Retrieved_{-k}` track is being blanked), and includes `Receive-mail` for `New_{-k}`. -/
def retrieveStep {UtilSym PktSym : Type*} (c : ProgramConfig)
    (vacantSym : ℕ → UtilSym)
    (inc : Dir → IncomingMail UtilSym PktSym)
    (s : RetrieveCellState UtilSym PktSym) : RetrieveCellState UtilSym PktSym :=
  if !s.receiving then s
  else
    let ageNb' : Dir → Option ℕ := fun d => (inc d.neg).age
    let doomedNb' : Dir → Bool := fun d => (inc d.neg).doomed
    let newNb' : Dir → Bool := fun d => (inc d.neg).new
    let adjCol' : Dir → Bool := fun d => (inc d.neg).adj
    let payloadFromNb' : Dir → PktSym := fun d => (inc d.neg).payload
    let retrieved' : Dir → UtilSym := fun d =>
      let ageLt := match ageNb' d with | some a => decide (a < c.K * c.Q) | none => false
      if doomedNb' d || (newNb' d && ageLt) then
        vacantSym s.addr
      else
        (inc d.neg).util
    let bothSafe : Bool :=
      decide (SafeAge c (ageNb' .left)) && decide (SafeAge c (ageNb' .right))
    { s with
      receiving := !bothSafe
      ageNb := ageNb'
      doomedNb := doomedNb'
      newNb := newNb'
      retrieved := retrieved'
      payloadFromNb := payloadFromNb'
      adjCol := adjCol' }

theorem retrieveStep_stops_when_both_safe {UtilSym PktSym : Type*} (c : ProgramConfig)
    (vacantSym : ℕ → UtilSym) (inc : Dir → IncomingMail UtilSym PktSym)
    (s : RetrieveCellState UtilSym PktSym) (hrec : s.receiving = true)
    (hL : SafeAge c (inc .right).age) (hR : SafeAge c (inc .left).age) :
    (retrieveStep c vacantSym inc s).receiving = false := by
  simp [retrieveStep, hrec, Dir.neg, hL, hR]

theorem retrieveStep_freezes_when_stopped {UtilSym PktSym : Type*} (c : ProgramConfig)
    (vacantSym : ℕ → UtilSym) (inc : Dir → IncomingMail UtilSym PktSym)
    (s : RetrieveCellState UtilSym PktSym) (hrec : s.receiving = false) :
    retrieveStep c vacantSym inc s = s := by
  simp [retrieveStep, hrec]

theorem retrieveStep_blanks_doomed_neighbor {UtilSym PktSym : Type*} (c : ProgramConfig)
    (vacantSym : ℕ → UtilSym) (inc : Dir → IncomingMail UtilSym PktSym)
    (s : RetrieveCellState UtilSym PktSym) (hrec : s.receiving = true)
    (d : Dir) (hdoom : (inc d.neg).doomed = true) :
    (retrieveStep c vacantSym inc s).retrieved d = vacantSym s.addr := by
  simp [retrieveStep, hrec, hdoom]

theorem retrieveStep_keeps_healthy_neighbor {UtilSym PktSym : Type*} (c : ProgramConfig)
    (vacantSym : ℕ → UtilSym) (inc : Dir → IncomingMail UtilSym PktSym)
    (s : RetrieveCellState UtilSym PktSym) (hrec : s.receiving = true)
    (d : Dir) (hndoom : (inc d.neg).doomed = false) (hnnew : (inc d.neg).new = false) :
    (retrieveStep c vacantSym inc s).retrieved d = (inc d.neg).util := by
  simp [retrieveStep, hrec, hndoom, hnnew]

/-- **Erratum (Section 19.2, Algorithm 19.4 p. 186 line 8398 — Neighbor subscript sign bug):**
When the right neighbor (`d = .right`, mail direction `k = .left`) is doomed (`doomed = true`,
`util = 2`) and the left neighbor (`d = .left`, mail direction `k = .right`) is healthy
(`doomed = false`, `new = false`, `util = 1`), with `vacantSym = 0`:
1. Literal `retrieveStepPaper` blanks out the **healthy left** neighbor (`retrieved .left = 0`)
   and keeps the **doomed right** neighbor (`retrieved .right = 2`)!
2. Repaired `retrieveStep` keeps the healthy left neighbor (`retrieved .left = 1`) and blanks
   out the doomed right neighbor (`retrieved .right = 0`). -/
theorem erratum_19_retrieve_index_sign (c : ProgramConfig) :
    let inc : Dir → IncomingMail ℕ Unit := fun
      | .right => ⟨some (c.K * c.Q + 1), false, false, 1, (), true⟩  -- from left neighbor (healthy)
      | .left  => ⟨some (c.K * c.Q + 1), true,  false, 2, (), true⟩  -- from right neighbor (doomed)
    let s : RetrieveCellState ℕ Unit :=
      ⟨0, true, fun _ => none, fun _ => false, fun _ => false, fun _ => 0, fun _ => (), fun _ => false⟩
    (retrieveStepPaper c (fun _ => 0) inc s).retrieved .left = 0 ∧
    (retrieveStepPaper c (fun _ => 0) inc s).retrieved .right = 2 ∧
    (retrieveStep c (fun _ => 0) inc s).retrieved .left = 1 ∧
    (retrieveStep c (fun _ => 0) inc s).retrieved .right = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [retrieveStepPaper, retrieveStep, Dir.neg]

end SendRetrieve

/-! ### 5. Computation Rules (`Compute`, `Refresh-payload`, `Update-payload`, `Proc-payload`, `Finish`)
and Lifting (`Lift`) (§§19.3–19.4) -/

section ComputationAndLifting

/-- **Equation (19.8) (Symbolic payload commands, p. 187):**
Broadcast onto `Cpt.Output.Pl-commands` by `Eval`/`Compute` and executed by `Proc-payload`. -/
inductive SymbolicCmd : Type
  | updatePayload
  | refreshPayload
  | mailFromPayload (k : MailKind) (d : Dir) (pktIdx : ℕ)
  | payloadFromMail (k : MailKind) (d : Dir) (pktIdx : ℕ)
  deriving DecidableEq, Repr

/-- Output of one `Eval` + `Update-loc-maint` iteration (Algorithms 19.5–19.7):
contains the encoded `Util` codeword, the `Doomed` flag (`true` iff `Util` decodes to `Vac*`),
the directional `Growing_j` flags (`Creating*_j`, forced `false` when `Doomed = true` per
p. 188 line 8496), and the broadcast symbolic commands `Pl-commands`. -/
structure ComputeVote (Sym : Type*) (N : ℕ) where
  util       : Fin N → Sym
  doomed     : Fin N → Bool
  growing    : Dir → Fin N → Bool
  plCommands : Fin N → List SymbolicCmd

/-- Error-free vote produced by `Eval` + `Update-loc-maint` + `Compute` lines 8526–8536
given the target macro-transition result `outMsg`, its `creating` flags (respecting
`outMsg = C.vac → creating j = false`), and its broadcast command list `cmds`. -/
def cleanComputeVote {UtilMsg Sym : Type*} [DecidableEq UtilMsg] [DecidableEq Sym] {N : ℕ}
    (C : BurstECC UtilMsg Sym N) (outMsg : UtilMsg) (creating : Dir → Bool)
    (cmds : List SymbolicCmd) : ComputeVote Sym N where
  util       := C.enc outMsg
  doomed     := fun _ => decide (outMsg = C.vac)
  growing    := fun j _ => if outMsg = C.vac then false else creating j
  plCommands := fun _ => cmds

/-- Symbol-wise 3-way majority of three `ComputeVote` tracks (`Hold ← Maj_{r=0}^2 Vote_r`,
Algorithm 19.7 line 8538). -/
def maj3ComputeVote {Sym : Type*} [DecidableEq Sym] {N : ℕ}
    (v₀ v₁ v₂ : ComputeVote Sym N) : ComputeVote Sym N where
  util       := maj3Word v₀.util v₁.util v₂.util
  doomed     := fun i => maj3 (v₀.doomed i) (v₁.doomed i) (v₂.doomed i)
  growing    := fun j i => maj3 (v₀.growing j i) (v₁.growing j i) (v₂.growing j i)
  plCommands := fun i => maj3 (v₀.plCommands i) (v₁.plCommands i) (v₂.plCommands i)

/-- Single-damage-rectangle fault during the 3-way voting stage of `Compute` (Algorithm 19.7):
either no fault, or one iteration `rBad ∈ Fin 3` is corrupted arbitrarily, or the final
majority step is corrupted on a subset `D` of at most 2 symbols. -/
inductive ComputeFault (Sym : Type*) (N : ℕ) : Type _
  | clean : ComputeFault Sym N
  | iterFault (rBad : Fin 3) (corruptVote : ComputeVote Sym N) : ComputeFault Sym N
  | majFault (corruptHold : ComputeVote Sym N) (D : Finset (Fin N)) (hD : D.card ≤ 2) :
      ComputeFault Sym N

/-- Execute the 3-way evaluation and majority stage of Algorithm 19.7 (`Compute`, p. 189)
given legalized inputs `uL, u0, uR` (each within `≤ 2` errors of `enc mL, enc m0, enc mR`)
and transition evaluator `evalFn`. -/
def runComputeVote {UtilMsg Sym : Type*} [DecidableEq UtilMsg] [DecidableEq Sym] {N : ℕ}
    (C : BurstECC UtilMsg Sym N)
    (evalFn : UtilMsg → UtilMsg → UtilMsg → UtilMsg × (Dir → Bool) × List SymbolicCmd)
    (uL u0 uR : Fin N → Sym) (fault : ComputeFault Sym N) : ComputeVote Sym N :=
  let (outMsg, creating, cmds) := evalFn (C.dec uL) (C.dec u0) (C.dec uR)
  let cleanV := cleanComputeVote C outMsg creating cmds
  match fault with
  | .clean => maj3ComputeVote cleanV cleanV cleanV
  | .iterFault rBad corruptV =>
    let v : Fin 3 → ComputeVote Sym N := fun r => if r = rBad then corruptV else cleanV
    maj3ComputeVote (v 0) (v 1) (v 2)
  | .majFault corruptHold D _ =>
    let m := maj3ComputeVote cleanV cleanV cleanV
    { util       := fun i => if i ∈ D then corruptHold.util i else m.util i
      doomed     := fun i => if i ∈ D then corruptHold.doomed i else m.doomed i
      growing    := fun j i => if i ∈ D then corruptHold.growing j i else m.growing j i
      plCommands := fun i => if i ∈ D then corruptHold.plCommands i else m.plCommands i }

/-- **Fault-Tolerance of `Compute` (Algorithm 19.7, p. 189):**
Suppose `Retrieved_{-1}`, `Util`, `Retrieved_1` have been legalized (so each is within 2 errors
of `enc mL, enc m0, enc mR`, with `2 ≤ C.t`). Then under any single damage event `fault`:
1. `Hold.Util` is within 2 symbol errors of `enc outMsg` (and decodes to `outMsg`);
2. Outside a damaged symbol set `D` of cardinality `≤ 2`, EVERY locally maintained field
   (`Doomed`, `Growing_j`, `Pl-commands`) equals the exact error-free value;
3. **Condition 13.3 (`compute_preserves_cond13_3`):** on every undamaged symbol `i ∉ D`,
   `Hold.Doomed i = true → ∀ j, Hold.Growing j i = false`! -/
theorem compute_fault_tolerant {UtilMsg Sym : Type*} [DecidableEq UtilMsg] [DecidableEq Sym] {N : ℕ}
    (C : BurstECC UtilMsg Sym N) (ht : 2 ≤ C.t)
    (evalFn : UtilMsg → UtilMsg → UtilMsg → UtilMsg × (Dir → Bool) × List SymbolicCmd)
    {mL m0 mR : UtilMsg} {uL u0 uR : Fin N → Sym}
    (hL : symDist uL (C.enc mL) ≤ 2) (h0 : symDist u0 (C.enc m0) ≤ 2)
    (hR : symDist uR (C.enc mR) ≤ 2) (fault : ComputeFault Sym N) :
    let res := evalFn mL m0 mR
    let hold := runComputeVote C evalFn uL u0 uR fault
    symDist hold.util (C.enc res.1) ≤ 2 ∧
    C.dec hold.util = res.1 ∧
    ∃ D : Finset (Fin N), D.card ≤ 2 ∧
      ∀ i, i ∉ D →
        hold.doomed i = decide (res.1 = C.vac) ∧
        (∀ j, hold.growing j i = if res.1 = C.vac then false else res.2.1 j) ∧
        hold.plCommands i = res.2.2 ∧
        (hold.doomed i = true → ∀ j, hold.growing j i = false) := by
  have hdecL : C.dec uL = mL := C.dec_correct mL uL (by omega)
  have hdec0 : C.dec u0 = m0 := C.dec_correct m0 u0 (by omega)
  have hdecR : C.dec uR = mR := C.dec_correct mR uR (by omega)
  dsimp only
  unfold runComputeVote
  rw [hdecL, hdec0, hdecR]
  rcases hres : evalFn mL m0 mR with ⟨outMsg, creating, cmds⟩
  dsimp only
  have hclean_maj :
      maj3ComputeVote (cleanComputeVote C outMsg creating cmds)
        (cleanComputeVote C outMsg creating cmds)
        (cleanComputeVote C outMsg creating cmds) =
      cleanComputeVote C outMsg creating cmds := by
    cases h : cleanComputeVote C outMsg creating cmds
    simp only [maj3ComputeVote]
    congr 1
    · exact maj3Word_eq_of_two_eq (Or.inl ⟨rfl, rfl⟩)
    · funext i; exact maj3_eq_of_ab rfl rfl
    · funext j i; exact maj3_eq_of_ab rfl rfl
    · funext i; exact maj3_eq_of_ab rfl rfl
  cases fault with
  | clean =>
    rw [hclean_maj]
    refine ⟨by simp [cleanComputeVote, symDist_self], by simp [cleanComputeVote, C.dec_enc],
      ∅, by simp, fun i _ => ?_⟩
    refine ⟨rfl, fun _ => rfl, rfl, fun hd j => ?_⟩
    simp [cleanComputeVote] at hd ⊢
    simp [hd]
  | iterFault rBad corruptV =>
    have hvote_eq :
        maj3ComputeVote (if (0 : Fin 3) = rBad then corruptV else cleanComputeVote C outMsg creating cmds)
          (if (1 : Fin 3) = rBad then corruptV else cleanComputeVote C outMsg creating cmds)
          (if (2 : Fin 3) = rBad then corruptV else cleanComputeVote C outMsg creating cmds) =
        cleanComputeVote C outMsg creating cmds := by
      fin_cases rBad
      · simp only [Fin.isValue, Fin.zero_eta,
          ite_true, ite_false, Fin.reduceEq, maj3ComputeVote]
        congr 1
        · exact maj3Word_eq_of_two_eq (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · funext i; exact maj3_eq_of_bc rfl rfl
        · funext j i; exact maj3_eq_of_bc rfl rfl
        · funext i; exact maj3_eq_of_bc rfl rfl
      · simp only [Fin.isValue, Fin.mk_one,
          ite_true, ite_false, Fin.reduceEq, maj3ComputeVote]
        congr 1
        · exact maj3Word_eq_of_two_eq (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · funext i; exact maj3_eq_of_ac rfl rfl
        · funext j i; exact maj3_eq_of_ac rfl rfl
        · funext i; exact maj3_eq_of_ac rfl rfl
      · simp only [Fin.isValue, Fin.reduceFinMk,
          ite_true, ite_false, Fin.reduceEq, maj3ComputeVote]
        congr 1
        · exact maj3Word_eq_of_two_eq (Or.inl ⟨rfl, rfl⟩)
        · funext i; exact maj3_eq_of_ab rfl rfl
        · funext j i; exact maj3_eq_of_ab rfl rfl
        · funext i; exact maj3_eq_of_ab rfl rfl
    dsimp only
    rw [hvote_eq]
    refine ⟨by simp [cleanComputeVote, symDist_self], by simp [cleanComputeVote, C.dec_enc],
      ∅, by simp, fun i _ => ?_⟩
    refine ⟨rfl, fun _ => rfl, rfl, fun hd j => ?_⟩
    simp [cleanComputeVote] at hd ⊢
    simp [hd]
  | majFault corruptHold D hD =>
    dsimp only
    rw [hclean_maj]
    have hdist : symDist (fun i => if i ∈ D then corruptHold.util i else (cleanComputeVote C outMsg creating cmds).util i)
        (C.enc outMsg) ≤ 2 := by
      have hle : symDist (fun i => if i ∈ D then corruptHold.util i else C.enc outMsg i)
          (C.enc outMsg) ≤ D.card := by
        apply symDist_le_card_of_eq_outside
        intro i hi
        simp [hi]
      exact le_trans hle hD
    refine ⟨hdist, C.dec_correct outMsg _ (le_trans hdist ht), D, hD, fun i hi => ?_⟩
    simp only [hi, ite_false]
    refine ⟨rfl, fun _ => rfl, rfl, fun hd j => ?_⟩
    simp [cleanComputeVote] at hd ⊢
    simp [hd]

/-- **Algorithm 19.8 (`Refresh-payload`, p. 190):**
Refreshes every payload packet `i ∈ Fin P*` by copying to `To-refresh`, running one
3-way decode-encode-majority pass (`legalizePass`), and copying back. Under at most one
single-packet damage event (`some (iBad, fault)`), every other packet runs cleanly. -/
def runRefreshPayload {PktMsg Sym : Type*} [DecidableEq Sym] {N P_star : ℕ}
    (C : BurstECC PktMsg Sym N)
    (dmg : Option (Fin P_star × PassFault Sym N))
    (pkts : Fin P_star → (Fin N → Sym)) : Fin P_star → (Fin N → Sym) :=
  fun i =>
    match dmg with
    | none => legalizePass C .clean (pkts i)
    | some (iBad, fault) =>
      if i = iBad then legalizePass C fault (pkts i)
      else legalizePass C .clean (pkts i)

/-- **Fault-Tolerance of `Refresh-payload` (Algorithm 19.8):**
If every payload packet `i` starts within 2 symbol errors of `enc (P i)` (with `4 ≤ C.t`),
then under at most one damage rectangle during `Refresh-payload`:
1. Every packet `i` remains within 2 errors of `enc (P i)` and decodes to `P i`;
2. Every packet other than the single damaged packet `iBad` is completely **error-free** (`= enc (P i)`). -/
theorem refreshPayload_fault_tolerant {PktMsg Sym : Type*} [DecidableEq Sym] {N P_star : ℕ}
    (C : BurstECC PktMsg Sym N) (ht : 4 ≤ C.t)
    (P : Fin P_star → PktMsg) (pkts : Fin P_star → (Fin N → Sym))
    (hinit : ∀ i : Fin P_star, symDist (pkts i) (C.enc (P i)) ≤ 2)
    (dmg : Option (Fin P_star × PassFault Sym N)) :
    let out := runRefreshPayload C dmg pkts
    (∀ i : Fin P_star, symDist (out i) (C.enc (P i)) ≤ 2 ∧ C.dec (out i) = P i) ∧
    (∀ i : Fin P_star, (∀ iBad f, dmg = some (iBad, f) → i ≠ iBad) → out i = C.enc (P i)) := by
  dsimp only
  constructor
  · intro i
    have hd : symDist (runRefreshPayload C dmg pkts i) (C.enc (P i)) ≤ 2 := by
      cases dmg with
      | none =>
        exact legalizePass_preserves C ht .clean (hinit i)
      | some p =>
        rcases p with ⟨iBad, fault⟩
        simp only [runRefreshPayload]
        split_ifs
        · exact legalizePass_preserves C ht fault (hinit i)
        · exact legalizePass_preserves C ht .clean (hinit i)
    exact ⟨hd, C.dec_correct (P i) _ (by omega)⟩
  · intro i hne
    have hi := hinit i
    cases dmg with
    | none =>
      simp [runRefreshPayload, legalizePass_clean, C.dec_correct (P i) (pkts i) (by omega)]
    | some p =>
      rcases p with ⟨iBad, fault⟩
      have hne' : i ≠ iBad := hne iBad fault rfl
      simp [runRefreshPayload, hne', legalizePass_clean, C.dec_correct (P i) (pkts i) (by omega)]

/-- **Equation (19.9) (`Update-packet` step-count identity, p. 191):**
With `P = 1 / w`, `Cap'_k = B_k * Cap'_1`, `B_{k+1} = Q * B_k`, `S = w * Cap'_k / Cap'_1`,
running `Update-packet` for `w* * Q * P` iterations of `Pl-trans_1^S` executes **exactly**
`w* * B_{k+1}` base steps of `Pl-trans_1`! -/
theorem updatePacket_step_count_19_9 {w w_star Q B_k Cap1 : ℝ}
    (hw : w ≠ 0) (hCap1 : Cap1 ≠ 0) :
    let P : ℝ := 1 / w
    let Cap_k : ℝ := B_k * Cap1
    let S : ℝ := w * Cap_k / Cap1
    let B_next : ℝ := Q * B_k
    (w_star * Q * P) * S = w_star * B_next := by
  dsimp only
  field_simp

/-- **Algorithm 19.10 (`Update-payload`, p. 192):**
Models the exact in-place sliding-window loop of Algorithm 19.10 for `P* ≥ 2`, maintaining
the three work-track buffers `(toUpdL, toUpd0, toUpdR)` and overwriting `pkts[i]` in-place
as `i` sweeps from `0` to `P* - 1`. -/
def updatePayloadLoop {Pkt : Type*} {P_star : ℕ}
    (updPkt : Pkt → Pkt → Pkt → Pkt) (rightNb : Pkt)
    (pkts : Fin P_star → Pkt) (toUpdL toUpd0 : Pkt) :
    ∀ (i : ℕ), i < P_star → (Fin P_star → Pkt)
  | i, hi =>
    if hlast : i + 1 = P_star then
      let newPkt := updPkt toUpdL toUpd0 rightNb
      fun j => if j.1 = i then newPkt else pkts j
    else
      let toUpdR := pkts ⟨i + 1, by omega⟩
      let newPkt := updPkt toUpdL toUpd0 toUpdR
      let pkts' : Fin P_star → Pkt := fun j => if j.1 = i then newPkt else pkts j
      updatePayloadLoop updPkt rightNb pkts' toUpd0 toUpdR (i + 1) (by omega)
termination_by i _ => P_star - i

/-- Full `Update-payload` execution starting at `i = 0` with `To-update_{-1} = leftNb`
and `To-update_0 = pkts 0`. -/
def runUpdatePayload {Pkt : Type*} {P_star : ℕ} (hP : 1 ≤ P_star)
    (updPkt : Pkt → Pkt → Pkt → Pkt) (leftNb rightNb : Pkt)
    (pkts : Fin P_star → Pkt) : Fin P_star → Pkt :=
  updatePayloadLoop updPkt rightNb pkts leftNb (pkts ⟨0, hP⟩) 0 hP

/-- Synchronous specification of `Update-payload`: every packet `j ∈ Fin P*` is updated
simultaneously from its **pre-update** left and right neighbor packets. -/
def syncUpdatePayload {Pkt : Type*} {P_star : ℕ}
    (updPkt : Pkt → Pkt → Pkt → Pkt) (leftNb rightNb : Pkt)
    (pkts : Fin P_star → Pkt) : Fin P_star → Pkt :=
  fun j =>
    let nbL := if h0 : 0 < j.1 then pkts ⟨j.1 - 1, by omega⟩ else leftNb
    let nbR := if h1 : j.1 + 1 < P_star then pkts ⟨j.1 + 1, h1⟩ else rightNb
    updPkt nbL (pkts j) nbR

/-- **Exact Sliding-Window Equivalence of `Update-payload` (Algorithm 19.10):**
Even though Algorithm 19.10 overwrites `Payload'_0, ..., Payload'_{P*-1}` sequentially in-place,
its sliding buffer `(To-update_{-1}, To-update_0, To-update_1)` computes the **exact**
synchronous parallel update `syncUpdatePayload` for every packet `j ∈ Fin P*`! -/
theorem updatePayload_eq_sync {Pkt : Type*} {P_star : ℕ} (hP : 1 ≤ P_star)
    (updPkt : Pkt → Pkt → Pkt → Pkt) (leftNb rightNb : Pkt)
    (orig : Fin P_star → Pkt) :
    runUpdatePayload hP updPkt leftNb rightNb orig =
      syncUpdatePayload updPkt leftNb rightNb orig := by
  have hloop : ∀ (rem : ℕ) (i : ℕ) (hi : i < P_star), P_star - i = rem →
      ∀ (pkts : Fin P_star → Pkt) (toUpdL toUpd0 : Pkt),
        (∀ j : Fin P_star, j.1 < i → pkts j = syncUpdatePayload updPkt leftNb rightNb orig j) →
        (∀ j : Fin P_star, i ≤ j.1 → pkts j = orig j) →
        toUpdL = (if h0 : 0 < i then orig ⟨i - 1, by omega⟩ else leftNb) →
        toUpd0 = orig ⟨i, hi⟩ →
        updatePayloadLoop updPkt rightNb pkts toUpdL toUpd0 i hi =
          syncUpdatePayload updPkt leftNb rightNb orig := by
    intro rem
    induction rem with
    | zero => intro i hi hrem; omega
    | succ r ih =>
      intro i hi hrem pkts toUpdL toUpd0 hDone hTodo hL h0
      unfold updatePayloadLoop
      by_cases hlast : i + 1 = P_star
      · simp only [hlast, dite_true]
        funext j
        by_cases hji : j.1 = i
        · simp only [hji, ite_true]
          unfold syncUpdatePayload
          have hnotlt : ¬ (j.1 + 1 < P_star) := by omega
          simp only [hnotlt, dite_false]
          have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
          subst hjeq
          rw [hL, h0]
        · simp only [hji, ite_false]
          exact hDone j (by omega)
      · simp only [hlast, dite_false]
        have hi1 : i + 1 < P_star := by omega
        apply ih (i + 1) hi1 (by omega)
        · intro j hj
          by_cases hji : j.1 = i
          · simp only [hji, ite_true]
            unfold syncUpdatePayload
            have hjlt : j.1 + 1 < P_star := by omega
            simp only [hjlt, dite_true]
            have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
            subst hjeq
            rw [hL, h0, hTodo ⟨i + 1, hi1⟩ (by simp)]
          · simp only [hji, ite_false]
            exact hDone j (by omega)
        · intro j hj
          have hji : j.1 ≠ i := by omega
          simp only [hji, ite_false]
          exact hTodo j (by omega)
        · simp [h0]
        · exact hTodo ⟨i + 1, hi1⟩ (by simp)
  exact hloop P_star 0 hP (by omega) orig leftNb (orig ⟨0, hP⟩)
    (fun j hj => by omega) (fun _ _ => rfl) (by simp) rfl

/-- **Erratum (Section 19.3, Algorithm 19.11 p. 192 line 8645 — `P - 1` vs `P* - 1`):**
In `Proc-payload`, line 8645 selects the boundary payload packet for neighbor `k ∈ {-1, 1}` as
`i = (P - 1) * (k + 1) / 2`, using the **field-packet** count `P = 1 / w_k` instead of the
**track-packet** count `P* = 1 / w_{k+1}` (Definition 19.2 & line 8443).
For `Sec11.Params` at any level `k ≥ 1`, `P_k = 1 / w_k < 1 / w_{k+1} = P*`, so for `k = +1`
(sending to the right neighbor), `P - 1 < P* - 1` strictly misses the rightmost track packet
`Payload'_{P* - 1}`! -/
theorem erratum_19_proc_payload_packet_count (p : Sec11.Params) {lvl : ℕ} (hl : 1 ≤ lvl) :
    let P_cur : ℝ := 1 / p.w lvl
    let P_next : ℝ := 1 / p.w (lvl + 1)
    P_cur - 1 < P_next - 1 := by
  dsimp only [Sec11.Params.w]
  have hR : 0 < p.R := p.R_pos
  have hl' : (0 : ℝ) < lvl := Nat.cast_pos.mpr (by omega)
  have hlt : (lvl : ℝ) < ((lvl + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self lvl
  have hsq : (lvl : ℝ) ^ 2 < ((lvl + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hmul : p.R * (lvl : ℝ) ^ 2 < p.R * ((lvl + 1 : ℕ) : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_left hsq hR
  simp only [one_div_one_div]
  linarith

/-- Cell state relevant to Algorithm 19.12 (`Finish`, p. 193), extending Section 12's `CellState`
with `Receiving`, `New`, `Payload-to-nb_k`, and `Temp-Payload-to-nb_k`. -/
structure Finish19State (UtilVal PktVal Color : Type*) where
  kind            : CellKind
  addr            : ℤ
  age             : ℕ
  doomed          : Bool
  receiving       : Bool
  isNew           : Bool
  color           : Color
  util            : UtilVal
  hold            : UtilVal
  payloadToNb     : Dir → PktVal
  tempPayloadToNb : Dir → PktVal

/-- **Algorithm 19.12 (`Finish`, p. 193):**
Kills doomed cells AND outer germ cells (`Kind = Germ ∧ Addr ∉ [0, Q)`); otherwise resets
`Addr ← Addr mod Q`, `Age ← 0`, `Receiving ← true`, promotes `Growth` and inner `Germ` cells
to `Member` with `New ← true` (and keeps `Member` with `New ← false`), copies `Hold` into
`Util`, and publishes `Temp-Payload-to-nb_k` onto `Payload-to-nb_k`. -/
def finishRule19 {UtilVal PktVal Color : Type*} (Q : ℕ)
    (s : Finish19State UtilVal PktVal Color) : Finish19State UtilVal PktVal Color :=
  if s.doomed ∨ (s.kind = .germ ∧ ¬ IsInnerAddr Q s.addr) then
    { s with kind := .latent }
  else
    let promoted : Bool := decide (s.kind.isGrowth ∨ s.kind = .germ)
    { s with
      addr        := s.addr % (Q : ℤ)
      age         := 0
      receiving   := true
      kind        := if promoted then .member else s.kind
      isNew       := promoted
      util        := s.hold
      payloadToNb := s.tempPayloadToNb }

theorem finishRule19_outer_germ_killed {UtilVal PktVal Color : Type*} {Q : ℕ}
    {s : Finish19State UtilVal PktVal Color} (hg : s.kind = .germ) (hout : ¬ IsInnerAddr Q s.addr) :
    (finishRule19 Q s).kind = .latent ∧ (finishRule19 Q s).color = s.color := by
  have hcond : s.doomed = true ∨ (s.kind = .germ ∧ ¬ IsInnerAddr Q s.addr) := Or.inr ⟨hg, hout⟩
  unfold finishRule19
  rw [ite_eq_left hcond]
  exact ⟨rfl, rfl⟩

theorem finishRule19_inner_germ_becomes_member_new {UtilVal PktVal Color : Type*} {Q : ℕ}
    {s : Finish19State UtilVal PktVal Color} (hd : s.doomed = false)
    (hg : s.kind = .germ) (hin : IsInnerAddr Q s.addr) :
    let s' := finishRule19 Q s
    s'.kind = .member ∧ s'.isNew = true ∧ s'.age = 0 ∧ s'.receiving = true ∧
    s'.addr = s.addr ∧ s'.util = s.hold ∧ s'.payloadToNb = s.tempPayloadToNb := by
  have hnot : ¬ (s.doomed = true ∨ (s.kind = .germ ∧ ¬ IsInnerAddr Q s.addr)) := by
    simp [hd, hin]
  dsimp only
  unfold finishRule19
  rw [ite_eq_right hnot]
  refine ⟨by simp [hg], by simp [hg], rfl, rfl, Int.emod_eq_of_lt hin.1 hin.2, rfl, rfl⟩

theorem finishRule19_growth_becomes_member_new {UtilVal PktVal Color : Type*} {Q : ℕ} (hQ : 0 < Q)
    {s : Finish19State UtilVal PktVal Color} (hd : s.doomed = false) (hgr : s.kind.isGrowth) :
    let s' := finishRule19 Q s
    s'.kind = .member ∧ s'.isNew = true ∧ s'.age = 0 ∧ s'.receiving = true ∧
    IsInnerAddr Q s'.addr ∧ s'.util = s.hold := by
  have hnotGerm : s.kind ≠ .germ := by
    cases h : s.kind <;> rw [h] at hgr <;> simp [CellKind.isGrowth] at hgr ⊢
  have hnot : ¬ (s.doomed = true ∨ (s.kind = .germ ∧ ¬ IsInnerAddr Q s.addr)) := by
    simp [hd, hnotGerm]
  dsimp only
  unfold finishRule19
  rw [ite_eq_right hnot]
  have hQpos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  refine ⟨by simp [hgr], by simp [hgr], rfl, rfl,
    ⟨Int.emod_nonneg s.addr hQpos.ne', Int.emod_lt_of_pos s.addr hQpos⟩, rfl⟩

theorem finishRule19_member_preserved {UtilVal PktVal Color : Type*} {Q : ℕ}
    {s : Finish19State UtilVal PktVal Color} (hd : s.doomed = false) (hmem : s.kind = .member)
    (hin : IsInnerAddr Q s.addr) :
    let s' := finishRule19 Q s
    s'.kind = .member ∧ s'.isNew = false ∧ s'.age = 0 ∧ s'.receiving = true ∧
    s'.addr = s.addr ∧ s'.util = s.hold ∧ s'.payloadToNb = s.tempPayloadToNb := by
  have hnot : ¬ (s.doomed = true ∨ (s.kind = .germ ∧ ¬ IsInnerAddr Q s.addr)) := by
    simp [hd, hmem]
  dsimp only
  unfold finishRule19
  rw [ite_eq_right hnot]
  have hng : ¬ s.kind.isGrowth := by simp [hmem, CellKind.isGrowth]
  have hngm : s.kind ≠ .germ := by simp [hmem]
  refine ⟨by simp [hmem], by simp [hng, hngm], rfl, rfl,
    Int.emod_eq_of_lt hin.1 hin.2, rfl, rfl⟩

/-! #### Section 19.4: Lifting (`Lift`, Algorithm 19.13) -/

/-- **Algorithm 19.13 (`Lift`, p. 193):**
Executed by the middle colony `[0, Q)` of a germ before its work period ends (damage-free):
encodes every raw payload packet `rawPayload i` into its error-checked codeword `Payload'_i`,
and encodes the `Color` of cell `0` into the initial latent big-cell `Util` codeword (`Color*`). -/
def liftColony {UtilMsg PktMsg Sym Color : Type*} [DecidableEq Sym]
    {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (mkLatentUtil : Color → UtilMsg)
    (rawPayload : Fin P_star → PktMsg) (cellColor : ℕ → Color) :
    ColonyEncodedTracks Sym N_util N_pkt P_star where
  util    := C_util.enc (mkLatentUtil (cellColor 0))
  payload := fun i => C_pkt.enc (rawPayload i)

/-- Every payload packet produced by `Lift` is completely error-free and decodes to `rawPayload i`. -/
theorem lift_payload_error_free {UtilMsg PktMsg Sym Color : Type*} [DecidableEq Sym]
    {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (mkLatentUtil : Color → UtilMsg)
    (rawPayload : Fin P_star → PktMsg) (cellColor : ℕ → Color) (i : Fin P_star) :
    C_pkt.numErrors ((liftColony C_util C_pkt mkLatentUtil rawPayload cellColor).payload i) = 0 ∧
    C_pkt.dec ((liftColony C_util C_pkt mkLatentUtil rawPayload cellColor).payload i) =
      rawPayload i :=
  ⟨C_pkt.numErrors_enc _, C_pkt.dec_enc _⟩

/-- The `Util` track produced by `Lift` is completely error-free and decodes to `mkLatentUtil (cellColor 0)`. -/
theorem lift_util_error_free {UtilMsg PktMsg Sym Color : Type*} [DecidableEq Sym]
    {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (mkLatentUtil : Color → UtilMsg)
    (rawPayload : Fin P_star → PktMsg) (cellColor : ℕ → Color) :
    C_util.numErrors (liftColony C_util C_pkt mkLatentUtil rawPayload cellColor).util = 0 ∧
    C_util.dec (liftColony C_util C_pkt mkLatentUtil rawPayload cellColor).util =
      mkLatentUtil (cellColor 0) :=
  ⟨C_util.numErrors_enc _, C_util.dec_enc _⟩

/-- **Lifting Decoding Theorem (Section 19.4 + Definition 19.5):**
A lifted colony is completely error-free (`IsErrorFreeColony`), and `decodeColony` recovers
the exact latent big-cell `Util` carrying `cellColor 0` together with the exact aggregated
payload `rawPayload`. -/
theorem lift_decode_recovers_payload_and_color {UtilMsg PktMsg Sym Color : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {N_util N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym N_util) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (mkLatentUtil : Color → UtilMsg) (hnonvac : ∀ c, mkLatentUtil c ≠ C_util.vac)
    (rawPayload : Fin P_star → PktMsg) (cellColor : ℕ → Color) (errBound : ℕ) :
    let tr := liftColony C_util C_pkt mkLatentUtil rawPayload cellColor
    IsErrorFreeColony C_util C_pkt tr ∧
    decodeColony C_util C_pkt errBound tr = some (mkLatentUtil (cellColor 0), rawPayload) := by
  dsimp only
  refine ⟨⟨C_util.numErrors_enc _, fun _ => C_pkt.numErrors_enc _⟩, ?_⟩
  unfold decodeColony liftColony
  simp [C_util.numErrors_enc, C_pkt.numErrors_enc, C_util.dec_enc, C_pkt.dec_enc, hnonvac]

/-- **End-to-End Germ Lifting + Finish Theorem (Section 19.4 + Algorithm 19.12):**
Consider a 5-colony uniform-color non-doomed germ covering addresses `[-2Q, 3Q)` (all cells of
color `c₀` and `Kind = Germ`, `Doomed = false`). After `Lift` writes the lifted `Util` codeword
into `Hold` of the inner colony `[0, Q)` and `Finish` executes across all cells:
1. Every inner cell `addr ∈ [0, Q)` becomes a `Member` with `New = true`, `Age = 0`,
   `Receiving = true`, and holds its exact lifted `Util` symbol;
2. Every outer cell `addr ∈ [-2Q, 0) ∪ [Q, 3Q)` becomes `Latent` while preserving color `c₀`;
3. The resulting inner colony is completely error-free and decodes to `(mkLatentUtil c₀, rawPayload)`. -/
theorem lift_then_finish_germ_colony {UtilMsg PktMsg Sym Color PktVal : Type*}
    [DecidableEq UtilMsg] [DecidableEq Sym] {Q N_pkt P_star : ℕ}
    (C_util : BurstECC UtilMsg Sym Q) (C_pkt : BurstECC PktMsg Sym N_pkt)
    (mkLatentUtil : Color → UtilMsg) (hnonvac : ∀ c, mkLatentUtil c ≠ C_util.vac)
    (c₀ : Color) (rawPayload : Fin P_star → PktMsg)
    (cell : ℤ → Finish19State Sym PktVal Color)
    (hgerm : ∀ a : ℤ, IsGermAddr Q a →
      (cell a).kind = .germ ∧ (cell a).addr = a ∧ (cell a).doomed = false ∧
      (cell a).color = c₀)
    (hliftedHold : ∀ i : Fin Q,
      (cell (i.1 : ℤ)).hold =
        (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).util i)
    (errBound : ℕ) :
    let after := fun a : ℤ => finishRule19 Q (cell a)
    (∀ i : Fin Q,
      (after (i.1 : ℤ)).kind = .member ∧
      (after (i.1 : ℤ)).isNew = true ∧
      (after (i.1 : ℤ)).age = 0 ∧
      (after (i.1 : ℤ)).receiving = true ∧
      (after (i.1 : ℤ)).addr = (i.1 : ℤ)) ∧
    (∀ a : ℤ, IsGermAddr Q a → ¬ IsInnerAddr Q a →
      (after a).kind = .latent ∧ (after a).color = c₀) ∧
    let finalTracks : ColonyEncodedTracks Sym Q N_pkt P_star :=
      { util := fun i => (after (i.1 : ℤ)).util
        payload := (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).payload }
    IsErrorFreeColony C_util C_pkt finalTracks ∧
    decodeColony C_util C_pkt errBound finalTracks = some (mkLatentUtil c₀, rawPayload) := by
  dsimp only
  have hinner : ∀ i : Fin Q,
      (finishRule19 Q (cell (i.1 : ℤ))).kind = .member ∧
      (finishRule19 Q (cell (i.1 : ℤ))).isNew = true ∧
      (finishRule19 Q (cell (i.1 : ℤ))).age = 0 ∧
      (finishRule19 Q (cell (i.1 : ℤ))).receiving = true ∧
      (finishRule19 Q (cell (i.1 : ℤ))).addr = (i.1 : ℤ) ∧
      (finishRule19 Q (cell (i.1 : ℤ))).util =
        (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).util i := by
    intro i
    have hi_germ : IsGermAddr Q (i.1 : ℤ) := by unfold IsGermAddr; omega
    have ⟨hk, ha, hd, _⟩ := hgerm (i.1 : ℤ) hi_germ
    have hin : IsInnerAddr Q (cell (i.1 : ℤ)).addr := by rw [ha]; unfold IsInnerAddr; omega
    have hf := finishRule19_inner_germ_becomes_member_new hd hk hin
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by rw [hf.2.2.2.2.1, ha], ?_⟩
    rw [hf.2.2.2.2.2.1, hliftedHold i]
  refine ⟨fun i => ⟨(hinner i).1, (hinner i).2.1, (hinner i).2.2.1, (hinner i).2.2.2.1,
    (hinner i).2.2.2.2.1⟩, ?_, ?_⟩
  · intro a ha hout
    have ⟨hk, haddr, _, hcol⟩ := hgerm a ha
    have hout' : ¬ IsInnerAddr Q (cell a).addr := by rwa [haddr]
    have hf := finishRule19_outer_germ_killed hk hout'
    exact ⟨hf.1, by rw [hf.2, hcol]⟩
  · have htr_eq :
        ({ util := fun i : Fin Q => (finishRule19 Q (cell (i.1 : ℤ))).util
           payload := (liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)).payload } :
          ColonyEncodedTracks Sym Q N_pkt P_star) =
        liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀) := by
      cases h : liftColony C_util C_pkt mkLatentUtil rawPayload (fun _ => c₀)
      congr 1
      funext i
      rw [(hinner i).2.2.2.2.2, h]
    rw [htr_eq]
    exact lift_decode_recovers_payload_and_color C_util C_pkt mkLatentUtil hnonvac
      rawPayload (fun _ => c₀) errBound

end ComputationAndLifting

end Gacs.Sec19
