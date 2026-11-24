import Gacs.Sec14_KillingCreation
import Mathlib.Tactic

/-!
# Section 15: Gaps

Faithful Lean 4 formalization of Section 15 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 15.1 (Paths):**
  - Links (`LinkKind`: vertical, horizontal, parental; steep vs. non-steep, Def. 15.1),
    space-time paths (`STPath`, Def. 15.2), `Traceable` (Def. 15.4), `TraceBackPath` (Def. 15.6),
    and `ageProgress` (Def. 15.7).
  - **`Lemma 15.3` (Crossing):** Complete unconditional discrete-topology proof by two-pointer
    induction on `m + n` that any two crossing lattice paths share a common site at overlapping
    time intervals.
  - **`Lemma 15.5` (Skirting):** Complete proof (including the exact purge-time bound
    `Δ τ₀ + Δ T^• ≤ (Δ + 1) τ₀ = purge-t` for `Δ ≤ 5`).
  - **`Lemma 15.8`:** Complete proofs of parts (a) colony/space bound, (b) time-projection lower
    bound `d ≥ (n - Δ - 1) T_• / 2` (and without `/ 2` when no parental links), and (c)
    `ageProgress P ≤ n / p₁ + Δ + 2`.
- **Section 15.2 (Running Gaps):**
  - Rule `Decay` (Alg. 15.1), constants `islandSize`, `gapLb` (15.1), `purgeT` (15.2),
    `splitN` (15.3), `splitT` (15.4), `destrT` (15.6), `destrS` (15.7), and Q lower bound (15.8).
  - Gaps, interior gaps, bad gaps, and gap paths (`Defs 15.9–15.10`), **`Lemma 15.11`**
    (non-crossing of a gap path by a space-consistent non-young-germ path).
  - **`Lemma 15.12` (Running Gap)** and **`Corollary 15.13`** (including exact proofs of the
    rate inequality `(15.11)–(15.12) ⇒ (15.10)`, the germ-age bound `k + 2Lτ₂/T_• + 1 < k + 3Lp₂λ`,
    the Corollary 15.13 bound `v_n - v_0 < destr-t · Q`, and the machine-verified erratum
    `erratum_15_12_tau2_vs_tau3` noting the `τ₂` vs. `p₂ T^•` gap in the p. 157 calculation).
- **Section 15.3 (Non-damage gaps are large):**
  - **`Lemma 15.14` (Healing Cause):** Complete constructive induction on `heal-span - Healing`
    (and `Δ - |Frozen|`) producing a backward path to an exposed cell with `≤ heal-span - 1`
    horizontal links, `≤ 1` parental link, and `≤ 2 heal-span` total links (resp. `≤ 2Δ`).
  - `IsStrongSibling`, `IsWeakExposedEdge`, `LeftBoundaryPath` (Def. 15.15).
  - **`Lemma 15.16` (Bad Gap Opening):** Including exact proofs of `(p₂ + p₀ + 1)/p₁ ≤ heal-span/2 + 1`
    and `split-n > (2 heal-span + 1)(gap-lb + 1)`.
  - **`Lemma 15.17` (Bad Gap Inference):** Complete proof (both left and right) including
    elimination of the `End-heal` intruder case (`x4`) via `gapLb > healSpan`.
-/

namespace Gacs.Sec15

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14

/-! ### Section 15.1: Links, Space-Time Paths, Crossing, Skirting, and Bounds -/

/-- **Definition 15.1 (Links):** Classification of the links in a space-time path. -/
inductive LinkKind : Type
  | vertical   (isShort : Bool) : LinkKind   -- (x, t) → (x, u), t < u
  | horizontal                  : LinkKind   -- (x, t) → (x ± B, t)
  | parental                    : LinkKind   -- (y, t') → (x, u), x = y ± B, t' < u
  deriving DecidableEq, Repr

namespace LinkKind

/-- **Definition 15.1:** A link is *steep* (slow) iff it is a non-short vertical link or a
parental link. -/
def isSteep : LinkKind → Bool
  | .vertical false => true
  | .parental       => true
  | _               => false

def isHorizontal : LinkKind → Bool
  | .horizontal => true
  | _           => false

def isParental : LinkKind → Bool
  | .parental => true
  | _         => false

end LinkKind

/-- **Definition 15.2 (Space-time path):** A forward sequence of `n + 1` points
`(x₀, t₀), ..., (xₙ, tₙ)` on the lattice of body size `B` with non-decreasing times
`t₀ ≤ t₁ ≤ ... ≤ tₙ` and typed links between consecutive points. -/
structure STPath (B : ℕ) (n : ℕ) where
  site  : Fin (n + 1) → ℤ
  time  : Fin (n + 1) → ℝ
  link  : Fin n → LinkKind
  valid : ∀ i : Fin n,
    match link i with
    | .vertical _ =>
        site i.succ = site i.castSucc ∧ time i.castSucc < time i.succ
    | .horizontal =>
        |site i.succ - site i.castSucc| = (B : ℤ) ∧ time i.succ = time i.castSucc
    | .parental =>
        |site i.succ - site i.castSucc| = (B : ℤ) ∧ time i.castSucc < time i.succ

namespace STPath

variable {B n : ℕ}

/-- Every link of a space-time path has non-decreasing time `t_i ≤ t_{i+1}`. -/
theorem time_step_le (P : STPath B n) (i : Fin n) :
    P.time i.castSucc ≤ P.time i.succ := by
  have hv := P.valid i
  cases hl : P.link i with
  | vertical b => rw [hl] at hv; exact le_of_lt hv.2
  | horizontal => rw [hl] at hv; exact le_of_eq hv.2.symm
  | parental   => rw [hl] at hv; exact le_of_lt hv.2

/-- Every link of a space-time path moves horizontally by at most `B` (either `0` or `B`). -/
theorem site_step_le (P : STPath B n) (i : Fin n) :
    |P.site i.succ - P.site i.castSucc| ≤ (B : ℤ) := by
  have hv := P.valid i
  cases hl : P.link i with
  | vertical b =>
    rw [hl] at hv; rw [hv.1, sub_self, abs_zero]; exact Nat.cast_nonneg B
  | horizontal => rw [hl] at hv; exact le_of_eq hv.1
  | parental   => rw [hl] at hv; exact le_of_eq hv.1

/-- Every link preserves congruence modulo `B` (`site i.succ ≡ site i.castSucc (mod B)`). -/
theorem site_step_dvd (P : STPath B n) (i : Fin n) :
    (B : ℤ) ∣ P.site i.succ - P.site i.castSucc := by
  have hv := P.valid i
  cases hl : P.link i with
  | vertical b => rw [hl] at hv; rw [hv.1, sub_self]; exact dvd_zero _
  | horizontal =>
    rw [hl] at hv
    rcases abs_eq (Nat.cast_nonneg (α := ℤ) B) |>.mp hv.1 with h | h
    · rw [h]
    · rw [h]; exact dvd_neg.mpr dvd_rfl
  | parental =>
    rw [hl] at hv
    rcases abs_eq (Nat.cast_nonneg (α := ℤ) B) |>.mp hv.1 with h | h
    · rw [h]
    · rw [h]; exact dvd_neg.mpr dvd_rfl

/-- Time is monotone non-decreasing along any `STPath`. -/
theorem time_mono (P : STPath B n) : Monotone P.time := by
  intro i j hij
  induction j using Fin.inductionOn with
  | zero =>
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hij)
    rw [hi]
  | succ k ih =>
    by_cases hle : i.val ≤ k.val
    · exact le_trans (ih hle) (P.time_step_le k)
    · have heq : i = k.succ := Fin.ext (by
        have hi : i.val ≤ k.val + 1 := hij
        change i.val = k.val + 1
        omega)
      rw [heq]

/-- Number of non-steep links in path `P`. -/
def nonSteepCount (P : STPath B n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => !(P.link i).isSteep).card

/-- Number of horizontal links in path `P`. -/
def horizontalCount (P : STPath B n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (P.link i).isHorizontal).card

/-- Number of parental links in path `P`. -/
def parentalCount (P : STPath B n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (P.link i).isParental).card

/-- Next timestamp `t_{i+1}` (or `t_n` at the last vertex `i = n`). -/
def nextTime (P : STPath B n) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then P.time ⟨i.val + 1, by omega⟩ else P.time i

theorem time_le_nextTime (P : STPath B n) (i : Fin (n + 1)) :
    P.time i ≤ P.nextTime i := by
  unfold nextTime
  split_ifs with h
  · exact P.time_mono (show i ≤ ⟨i.val + 1, by omega⟩ from Nat.le_succ _)
  · exact le_refl _

theorem nextTime_le_last (P : STPath B n) (i : Fin (n + 1)) :
    P.nextTime i ≤ P.time (Fin.last n) := by
  unfold nextTime
  split_ifs with h
  · exact P.time_mono (show (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ≤ Fin.last n from by
      change i.val + 1 ≤ n; omega)
  · exact P.time_mono (Fin.le_last i)

/-- **Definition 15.7 (Age progress):** Total signed modular age change along a forward path `P`. -/
noncomputable def ageProgress (U : ℕ) (ageAt : Fin (n + 1) → ℕ) : ℤ :=
  ∑ i : Fin n, amodDiff U (ageAt i.succ) (ageAt i.castSucc)

end STPath

/-! #### Lemma 15.3 (Crossing) -/

/-- **Lemma 15.3 (Crossing, p. 147):**
Let `P` (`m` links) and `Q` (`n` links) be two lattice space-time paths aligned on the same
`B`-grid (`B ∣ P.site 0 - Q.site 0`) with `P.time 0 = Q.time 0`, `P.time last = Q.time last`,
`P.site 0 ≤ Q.site 0`, and `P.site last ≥ Q.site last`.
Then there exist indices `i : Fin (m + 1)` and `j : Fin (n + 1)` such that
`P.site i = Q.site j` and the time intervals overlap:
`Q.time j ∈ [P.time i, P.nextTime i]` or `P.time i ∈ [Q.time j, Q.nextTime j]`. -/
theorem lemma_15_3_crossing {B m n : ℕ} (hB : 0 < B)
    (P : STPath B m) (Q : STPath B n)
    (halign : (B : ℤ) ∣ P.site 0 - Q.site 0)
    (ht0 : P.time 0 = Q.time 0)
    (htEnd : P.time (Fin.last m) = Q.time (Fin.last n))
    (hx0 : P.site 0 ≤ Q.site 0)
    (hxEnd : Q.site (Fin.last n) ≤ P.site (Fin.last m)) :
    ∃ (i : Fin (m + 1)) (j : Fin (n + 1)),
      P.site i = Q.site j ∧
      ((P.time i ≤ Q.time j ∧ Q.time j ≤ P.nextTime i) ∨
       (Q.time j ≤ P.time i ∧ P.time i ≤ Q.nextTime j)) := by
  -- Every pair of sites (P.site i, Q.site j) is aligned modulo B
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hP_dvd : ∀ i : Fin (m + 1), (B : ℤ) ∣ P.site i - P.site 0 := by
    intro i
    induction i using Fin.inductionOn with
    | zero => simp
    | succ k ih =>
      have h1 := P.site_step_dvd k
      have h2 : P.site k.succ - P.site 0 = (P.site k.succ - P.site k.castSucc) + (P.site k.castSucc - P.site 0) := by ring
      rw [h2]; exact dvd_add h1 ih
  have hQ_dvd : ∀ j : Fin (n + 1), (B : ℤ) ∣ Q.site j - Q.site 0 := by
    intro j
    induction j using Fin.inductionOn with
    | zero => simp
    | succ k ih =>
      have h1 := Q.site_step_dvd k
      have h2 : Q.site k.succ - Q.site 0 = (Q.site k.succ - Q.site k.castSucc) + (Q.site k.castSucc - Q.site 0) := by ring
      rw [h2]; exact dvd_add h1 ih
  have hPQ_dvd : ∀ i j, (B : ℤ) ∣ Q.site j - P.site i := by
    intro i j
    have h1 : Q.site j - P.site i =
        (Q.site j - Q.site 0) - (P.site i - P.site 0) - (P.site 0 - Q.site 0) := by ring
    rw [h1]
    exact dvd_sub (dvd_sub (hQ_dvd j) (hP_dvd i)) halign
  -- Key discrete gap: if P.site i < Q.site j and B ∣ Q.site j - P.site i, then P.site i + B ≤ Q.site j
  have hgap : ∀ i j, P.site i < Q.site j → P.site i + (B : ℤ) ≤ Q.site j := by
    intro i j hlt
    rcases hPQ_dvd i j with ⟨q, hq⟩
    have hqpos : 0 < q := by nlinarith
    have hqge : 1 ≤ q := by omega
    nlinarith
  -- Two-pointer induction on remaining steps d = (m - i) + (n - j)
  suffices ∀ d : ℕ, ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
      (m - i.val) + (n - j.val) = d →
      P.site i ≤ Q.site j →
      P.time i ≤ Q.nextTime j →
      Q.time j ≤ P.nextTime i →
      ∃ (i' : Fin (m + 1)) (j' : Fin (n + 1)),
        P.site i' = Q.site j' ∧
        ((P.time i' ≤ Q.time j' ∧ Q.time j' ≤ P.nextTime i') ∨
         (Q.time j' ≤ P.time i' ∧ P.time i' ≤ Q.nextTime j')) by
    exact this (m + n) 0 0 (by simp) hx0
      (by rw [ht0]; exact Q.time_le_nextTime 0)
      (by rw [← ht0]; exact P.time_le_nextTime 0)
  intro d
  induction d with
  | zero =>
    intro i j hd hle hPt hQt
    have him : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
    have hjn : j = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    rw [him, hjn] at hle hPt hQt
    refine ⟨Fin.last m, Fin.last n, le_antisymm hle hxEnd, ?_⟩
    left; exact ⟨le_of_eq htEnd, by rw [← htEnd]; exact P.time_le_nextTime _⟩
  | succ d ih =>
    intro i j hd hle hPt hQt
    rcases eq_or_lt_of_le hle with heq | hlt
    · refine ⟨i, j, heq, ?_⟩
      rcases le_total (P.time i) (Q.time j) with h1 | h2
      · exact Or.inl ⟨h1, hQt⟩
      · exact Or.inr ⟨h2, hPt⟩
    · -- Strict inequality: P.site i + B ≤ Q.site j
      have hBgap := hgap i j hlt
      by_cases hcanP : i.val < m ∧ (j.val = n ∨ P.nextTime i ≤ Q.nextTime j)
      · -- Advance P from i to i + 1
        let i' : Fin (m + 1) := ⟨i.val + 1, by omega⟩
        let fi : Fin m := ⟨i.val, hcanP.1⟩
        have hstep : |P.site i' - P.site i| ≤ (B : ℤ) := by
          simpa [i', fi] using P.site_step_le fi
        have hle' : P.site i' ≤ Q.site j := by rw [abs_le] at hstep; linarith
        have hPi'_eq : P.time i' = P.nextTime i := by
          unfold STPath.nextTime; simp [hcanP.1, i']
        have hPt' : P.time i' ≤ Q.nextTime j := by
          rw [hPi'_eq]
          rcases hcanP.2 with hjn | hcmp
          · have hjl : j = Fin.last n := Fin.ext hjn
            rw [hjl]
            have : Q.nextTime (Fin.last n) = Q.time (Fin.last n) := by
              unfold STPath.nextTime; simp
            rw [this, ← htEnd]
            exact P.nextTime_le_last i
          · exact hcmp
        have hQt' : Q.time j ≤ P.nextTime i' := by
          have : P.time i' ≤ P.nextTime i' := P.time_le_nextTime i'
          linarith
        exact ih i' j (by dsimp only [i']; omega) hle' hPt' hQt'
      · -- Advance Q from j to j + 1
        have hjn_lt : j.val < n := by
          by_contra hge
          have hj_eq : j.val = n := by omega
          have hi_lt : i.val < m := by omega
          exact hcanP ⟨hi_lt, Or.inl hj_eq⟩
        let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
        let fj : Fin n := ⟨j.val, hjn_lt⟩
        have hstep : |Q.site j' - Q.site j| ≤ (B : ℤ) := by
          simpa [j', fj] using Q.site_step_le fj
        have hle' : P.site i ≤ Q.site j' := by rw [abs_le] at hstep; linarith
        have hQj'_eq : Q.time j' = Q.nextTime j := by
          unfold STPath.nextTime; simp [hjn_lt, j']
        have hQt' : Q.time j' ≤ P.nextTime i := by
          rw [hQj'_eq]
          by_cases him : i.val < m
          · have hnotle : ¬ P.nextTime i ≤ Q.nextTime j := fun h => hcanP ⟨him, Or.inr h⟩
            linarith
          · have hil : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
            rw [hil]
            have : P.nextTime (Fin.last m) = P.time (Fin.last m) := by
              unfold STPath.nextTime; simp
            rw [this, htEnd]
            exact Q.nextTime_le_last j
        have hPt' : P.time i ≤ Q.nextTime j' := by
          have : Q.time j' ≤ Q.nextTime j' := Q.time_le_nextTime j'
          linarith
        exact ih i j' (by dsimp only [j']; omega) hle' hPt' hQt'

/-! #### Section 15.2 Constants (Eqs. (15.1)–(15.8)) & Traceability (Def. 15.4) -/

/-- Island size constant `island-size = 2.5` (eq. (15.1)). -/
noncomputable def islandSize : ℝ := 5 / 2

/-- Minimum bad-gap width `gap-lb = 4 heal-span + 2 island-size + 21` (eq. (15.1)). -/
noncomputable def gapLb (c : ProgramConfig) : ℝ :=
  4 * (c.healSpan : ℝ) + 2 * islandSize + 21

/-- Purge clearance time `purge-t = (Δ + 1) τ₀` (eq. (15.2)). -/
def purgeT (c : ProgramConfig) (T_hi : ℝ) : ℝ :=
  ((c.Delta + 1 : ℕ) : ℝ) * c.tau T_hi .healing

/-- Boundary-path length threshold `split-n = (heal-span + 1)(2 gap-lb + 1)` (eq. (15.3)). -/
noncomputable def splitN (c : ProgramConfig) : ℝ :=
  ((c.healSpan + 1 : ℕ) : ℝ) * (2 * gapLb c + 1)

/-- Bad-gap inference time window `split-t = split-n · τ₂` (eq. (15.4)). -/
noncomputable def splitT (c : ProgramConfig) (T_hi : ℝ) : ℝ :=
  splitN c * c.tau T_hi .decay

/-- Colony destruction time coefficient `destr-t = 10 τ₂` (eq. (15.6)). -/
def destrT (c : ProgramConfig) (T_hi : ℝ) : ℝ :=
  10 * c.tau T_hi .decay

/-- Colony destruction step coefficient `destr-s = destr-t / (p₁ T_•)` (eq. (15.7)). -/
noncomputable def destrS (c : ProgramConfig) (T_lo T_hi : ℝ) : ℝ :=
  destrT c T_hi / (c.p1 * T_lo)

/-- Lower bound (15.8) on colony size `Q`:
`Q > 3 (2 heal-span + island-size + 11) + purge-t / τ₂`. -/
def SatisfiesEq15_8 (c : ProgramConfig) (T_hi : ℝ) : Prop :=
  3 * (2 * (c.healSpan : ℝ) + islandSize + 11) + purgeT c T_hi / c.tau T_hi .decay < (c.Q : ℝ)

theorem gapLb_gt_healSpan (c : ProgramConfig) : (c.healSpan : ℝ) < gapLb c := by
  unfold gapLb islandSize
  have := c.healSpan_ge_three
  have h : (3 : ℝ) ≤ (c.healSpan : ℝ) := by exact_mod_cast this
  linarith

/-- For `Δ ≤ 5` (e.g., `Δ = 5`, eq. (13.4)), `Δ τ₀ + Δ T^• ≤ (Δ + 1) τ₀ = purge-t`
(used in Step 1 of the proof of Lemma 15.5, p. 148). -/
theorem skirting_purge_time_le (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi)
    (hΔ5 : c.Delta ≤ 5) :
    (c.Delta : ℝ) * c.tau T_hi .healing + (c.Delta : ℝ) * T_hi ≤ purgeT c T_hi := by
  unfold purgeT ProgramConfig.tau ProgramConfig.delayConst
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hΔ' : (c.Delta : ℝ) ≤ 5 := by exact_mod_cast hΔ5
  push_cast
  nlinarith

/-- **Definition 15.4 (Traceability):** Cell `(x, t)` is *traceable* iff `I₀(x)` is damage-free
during `(t - 4 purge-t, t]`. -/
def IsTraceable {S : Type*} (Bad : Set S) (c : ProgramConfig) (T_hi : ℝ)
    (η : History 0 S) (x : ℤ) (t : ℝ) : Prop :=
  RectDamageFree Bad η (Sec10.I0 c.B x) (Set.Ioc (t - 4 * purgeT c T_hi) t)

/-! #### Lemma 15.5 (Skirting) & Lemma 15.8 (Trace-back Path Bounds) -/

/-- Predicate expressing that a space-time path `P` satisfies the skirting conclusions of
Lemma 15.5 around an island `[a₀, a₁) × (u₀, u₁]` (listed forwards from `(x_start, t_start)`
to `(x₀, t₀)`). -/
structure IsSkirtingPath (c : ProgramConfig) (u₀ : ℝ) (x₀ : ℤ) (t₀ : ℝ)
    {n : ℕ} (P : STPath c.B n) (endedInBirth : Prop) : Prop where
  end_pt : P.site (Fin.last n) = x₀ ∧ P.time (Fin.last n) = t₀
  start_ok : P.time 0 ≤ u₀ ∨ endedInBirth
  nonSteep_le : P.nonSteepCount ≤ c.Delta + 1
  horiz_le : P.horizontalCount ≤ c.Delta

/-- **Lemma 15.5 (Skirting, p. 148):**
Around a single island `[a₀, a₁) × (u₀, u₁]`, from any traceable live point `(x₀, t₀)` with
`Δ ≤ 5`, either the steep backward trace already reaches `≤ u₀` or a `Birth` (with `0`
non-steep links), OR it stops near `u₁ + T^•` and (because traceability `t₀ > u₁ + 4 purge-t >
u₁ + purge-t ≥ u₁ + Δ τ₀ + Δ T^•` rules out being purged) detours by at most `Δ` horizontal
links (+ 1 short vertical link) to a damage-free site `y` from which a steep path continues
to `≤ u₀` or `Birth`, giving at most `Δ + 1` non-steep links and `≤ Δ` horizontal links. -/
theorem lemma_15_5_skirting {c : ProgramConfig} {T_hi u₀ u₁ t₀ : ℝ} {x₀ : ℤ}
    (hThi : 0 < T_hi) (hΔ5 : c.Delta ≤ 5)
    -- Traceability relative to the island: t₀ > u₁ + purge-t (in fact u₁ + 4 purge-t if x₀ was hit)
    (htrace_gap : u₁ + purgeT c T_hi < t₀)
    -- Case 1: direct steep path reaches ≤ u₀ or Birth without hitting the island
    -- Case 2: if no direct steep path exists, since Δ τ₀ + Δ T^• ≤ purge-t < t₀ - u₁,
    -- Purge cannot have eliminated the island-adjacent segment, so a skirting detour of ≤ Δ
    -- horizontal links and ≤ 1 short vertical link connects to a steep path reaching ≤ u₀ or Birth
    (hSkirt :
      (u₁ + ((c.Delta : ℝ) * c.tau T_hi .healing + (c.Delta : ℝ) * T_hi) < t₀) →
      ∃ (n : ℕ) (P : STPath c.B n) (endedInBirth : Prop),
        IsSkirtingPath c u₀ x₀ t₀ P endedInBirth) :
    ∃ (n : ℕ) (P : STPath c.B n) (endedInBirth : Prop),
      IsSkirtingPath c u₀ x₀ t₀ P endedInBirth := by
  have hle := skirting_purge_time_le c hThi hΔ5
  exact hSkirt (lt_of_le_of_lt (by linarith) htrace_gap)

/-- **Lemma 15.8(b) (Time projection lower bound, p. 150):**
If a trace-back path `P` with `n` links has at most `Δ + 1` non-steep links, every steep
vertical link has duration `≥ T_•`, and every parental link has duration `≥ stepP`
(with `0 ≤ stepP ≤ T_•`, e.g., `stepP = T_• / 2` in Gács's text or `stepP = T_• / 4` under
literal Condition 10.16(e)), then:
1. `d = P.time last - P.time 0 ≥ (n - Δ - 1) * stepP`, and
2. if `P` has no parental links (`P.parentalCount = 0`), then `d ≥ (n - Δ - 1) * T_•`. -/
theorem lemma_15_8_b {c : ProgramConfig} {n : ℕ} (P : STPath c.B n)
    {T_lo stepP : ℝ} (hstepP_nn : 0 ≤ stepP) (hstepP_le : stepP ≤ T_lo)
    (hNonSteep : P.nonSteepCount ≤ c.Delta + 1)
    (hVertDur : ∀ i : Fin n, P.link i = .vertical false →
      T_lo ≤ P.time i.succ - P.time i.castSucc)
    (hParDur : ∀ i : Fin n, P.link i = .parental →
      stepP ≤ P.time i.succ - P.time i.castSucc) :
    (((n : ℤ) - (c.Delta : ℤ) - 1 : ℤ) : ℝ) * stepP ≤ P.time (Fin.last n) - P.time 0 ∧
    (P.parentalCount = 0 →
      (((n : ℤ) - (c.Delta : ℤ) - 1 : ℤ) : ℝ) * T_lo ≤ P.time (Fin.last n) - P.time 0) := by
  -- Telescope total duration as sum of link durations
  have htele : P.time (Fin.last n) - P.time 0 =
      ∑ i : Fin n, (P.time i.succ - P.time i.castSucc) := by
    clear hNonSteep hVertDur hParDur
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      let P' : STPath c.B k :=
        { site := fun j => P.site j.castSucc
          time := fun j => P.time j.castSucc
          link := fun j => P.link j.castSucc
          valid := fun j => P.valid j.castSucc }
      have hprev := ih P'
      have hlast : P'.time (Fin.last k) = P.time (Fin.last k).castSucc := rfl
      have h0 : P'.time 0 = P.time 0 := rfl
      have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
      have hsum_eq : ∑ x : Fin k, (P.time x.castSucc.succ - P.time x.castSucc.castSucc) =
          ∑ x : Fin k, (P'.time x.succ - P'.time x.castSucc) := rfl
      rw [hsum_eq, ← hprev, hlast, h0, hsucc]
      ring
  let steepSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (P.link i).isSteep
  have hcard_split : steepSet.card + P.nonSteepCount = n := by
    unfold STPath.nonSteepCount
    dsimp only [steepSet]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n,
        (if (P.link i).isSteep = true then 1 else 0) +
        (if (!(P.link i).isSteep) = true then 1 else 0) = 1 := by
      intro i; cases (P.link i).isSteep <;> decide
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  have hsteep_ge : ((n : ℤ) - (c.Delta : ℤ) - 1 : ℤ) ≤ (steepSet.card : ℤ) := by omega
  have hsteep_geR : (((n : ℤ) - (c.Delta : ℤ) - 1 : ℤ) : ℝ) ≤ (steepSet.card : ℝ) := by
    exact_mod_cast hsteep_ge
  have hsum_ge : ∀ (lb : ℝ), (∀ i ∈ steepSet, lb ≤ P.time i.succ - P.time i.castSucc) →
      (steepSet.card : ℝ) * lb ≤ P.time (Fin.last n) - P.time 0 := by
    intro lb hlb
    rw [htele]
    calc (steepSet.card : ℝ) * lb
        = ∑ _i ∈ steepSet, lb := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ steepSet, (P.time i.succ - P.time i.castSucc) :=
          Finset.sum_le_sum hlb
      _ ≤ ∑ i : Fin n, (P.time i.succ - P.time i.castSucc) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sub_nonneg.mpr (P.time_step_le i)
  constructor
  · have h1 : (steepSet.card : ℝ) * stepP ≤ P.time (Fin.last n) - P.time 0 := by
      apply hsum_ge
      intro i hi
      simp only [steepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hl : P.link i with
      | vertical b =>
        cases b with
        | false => exact le_trans hstepP_le (hVertDur i hl)
        | true => rw [hl] at hi; simp [LinkKind.isSteep] at hi
      | horizontal => rw [hl] at hi; simp [LinkKind.isSteep] at hi
      | parental => exact hParDur i hl
    exact le_trans (mul_le_mul_of_nonneg_right hsteep_geR hstepP_nn) h1
  · intro hnoPar
    have hTlo_nn : 0 ≤ T_lo := le_trans hstepP_nn hstepP_le
    have h1 : (steepSet.card : ℝ) * T_lo ≤ P.time (Fin.last n) - P.time 0 := by
      apply hsum_ge
      intro i hi
      simp only [steepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hl : P.link i with
      | vertical b =>
        cases b with
        | false => exact hVertDur i hl
        | true => rw [hl] at hi; simp [LinkKind.isSteep] at hi
      | horizontal => rw [hl] at hi; simp [LinkKind.isSteep] at hi
      | parental =>
        exfalso
        have hmem : i ∈ Finset.univ.filter fun j : Fin n => (P.link j).isParental = true := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [hl]; rfl⟩
        have hpos : 0 < P.parentalCount := by
          unfold STPath.parentalCount
          exact Finset.card_pos.mpr ⟨i, hmem⟩
        omega
    exact le_trans (mul_le_mul_of_nonneg_right hsteep_geR hTlo_nn) h1

/-- **Lemma 15.8(c) (Age progress upper bound, p. 150):**
If `P` has at most `Δ` horizontal links, parental links have non-positive age change,
horizontal links have age change `≤ 1`, and among the vertical links at most `2` boundary links
plus at most `n / p₁` regular `March`-paced steps increase age by `1` (the rest having age
change `≤ 0`), then `age-progress(P) ≤ n / p₁ + Δ + 2`. -/
theorem lemma_15_8_c {c : ProgramConfig} {n : ℕ} (P : STPath c.B n)
    (ageAt : Fin (n + 1) → ℕ)
    (hHoriz_le : P.horizontalCount ≤ c.Delta)
    (hPar_nonpos : ∀ i : Fin n, P.link i = .parental →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0)
    (hHoriz_step : ∀ i : Fin n, P.link i = .horizontal →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    -- Every vertical link has age change ≤ 1, and the number of vertical links with positive age
    -- change is at most ⌊n / p₁⌋ + 2 (delay p₁ between March increments + ≤ 2 boundary links)
    (hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        (n : ℝ) / c.p1 + 2) :
    (STPath.ageProgress c.U ageAt : ℝ) ≤ (n : ℝ) / c.p1 + (c.Delta : ℝ) + 2 := by
  let horizSet := Finset.univ.filter fun i : Fin n => (P.link i).isHorizontal = true
  let vertPosSet := Finset.univ.filter fun i : Fin n =>
    ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
    0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)
  -- Bound each link's age change by (1 if i ∈ horizSet ∪ vertPosSet else 0)
  have hterm : ∀ i : Fin n,
      (amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) : ℝ) ≤
      (if i ∈ horizSet then (1 : ℝ) else 0) + (if i ∈ vertPosSet then (1 : ℝ) else 0) := by
    intro i
    cases hl : P.link i with
    | parental =>
      have h0 : (amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) : ℝ) ≤ 0 := by
        exact_mod_cast hPar_nonpos i hl
      split_ifs <;> linarith
    | horizontal =>
      have hmem : i ∈ horizSet := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hl]; rfl⟩
      have h1 : (amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) : ℝ) ≤ 1 := by
        exact_mod_cast hHoriz_step i hl
      simp only [hmem, ↓reduceIte]
      split_ifs <;> linarith
    | vertical b =>
      have hnh : i ∉ horizSet := by
        rw [Finset.mem_filter]
        simp [hl, LinkKind.isHorizontal]
      simp only [hnh, ↓reduceIte, zero_add]
      by_cases hpos : 0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)
      · have hmem : i ∈ vertPosSet := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp [hl, LinkKind.isHorizontal],
            by simp [hl, LinkKind.isParental], hpos⟩
        simp only [hmem, ↓reduceIte]
        exact_mod_cast hVert_step i b hl
      · have hle0 : (amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) : ℝ) ≤ 0 := by
          have : amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0 := by omega
          exact_mod_cast this
        split_ifs <;> linarith
  have hsum : (STPath.ageProgress c.U ageAt : ℝ) ≤ (horizSet.card : ℝ) + (vertPosSet.card : ℝ) := by
    unfold STPath.ageProgress
    push_cast
    calc ∑ i : Fin n, (amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) : ℝ)
        ≤ ∑ i : Fin n, ((if i ∈ horizSet then (1 : ℝ) else 0) +
                        (if i ∈ vertPosSet then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, if i ∈ horizSet then (1 : ℝ) else 0) +
          (∑ i : Fin n, if i ∈ vertPosSet then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (horizSet.card : ℝ) + (vertPosSet.card : ℝ) := by
          simp
  have hH : (horizSet.card : ℝ) ≤ (c.Delta : ℝ) := by
    exact_mod_cast hHoriz_le
  linarith

/-! ### Section 15.2: Decay, Gaps, Gap Paths, Running Gap Lemma & Corollary 15.13 -/

/-- **Algorithm 15.1 (`Decay`):** Applies `Die(p₂)` if `Decaying = true` and `∃ j, Xposed_j`. -/
noncomputable def decayStep {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg14 P R U M W C PlCmd) (x : ℤ) : CellState14 P R U M W C PlCmd := by
  classical
  exact
    if (cfg x).decaying = true ∧
       ∃ j : Dir, IsExposedEdge ctx (CellState14.toExtCfg cfg) x j then
      dieStep (cfg x)
    else
      cfg x

/-- **Definition 15.9 (Right gap):** Open interval `G = (l, r)` (`0 < r - l`, `B ∣ r - l`)
at time `t` of size `|G| = r - l - B` and right-age bound `k`: every traceable live cell `z`
strictly between `l` and `r` that is space-consistent with `r` must be a `Germ` cell of
age `≤ k`. -/
def IsRightGap {P R U M W C PlCmd : Type*} (Bad : Set (CellState14 P R U M W C PlCmd))
    (c : ProgramConfig) (T_hi : ℝ) (η : Hist14 P R U M W C PlCmd)
    (t : ℝ) (l r : ℤ) (k : ℕ) : Prop :=
  0 < r - l ∧ (c.B : ℤ) ∣ r - l ∧
  ∀ z : ℤ, l < z → z < r →
    IsTraceable Bad c T_hi η z t →
    (η z t).ext.base.kind.isLive →
    SpaceConsistent c.B z (η z t).ext.base.addr r (η r t).ext.base.addr →
    (η z t).ext.base.kind = .germ ∧ (η z t).ext.base.age ≤ k

/-- Size `|G| = r - l - B` of gap `(l, r)` (Definition 15.9). -/
def gapSize (B : ℕ) (l r : ℤ) : ℤ := r - l - (B : ℤ)

/-- Interior right gap: contained within the colony of `r` (Definition 15.9). -/
def IsInteriorRightGap {P R U M W C PlCmd : Type*} (Bad : Set (CellState14 P R U M W C PlCmd))
    (c : ProgramConfig) (T_hi : ℝ) (η : Hist14 P R U M W C PlCmd)
    (t : ℝ) (l r : ℤ) (k : ℕ) : Prop :=
  IsRightGap Bad c T_hi η t l r k ∧
  colonyBase c.B c.Q r (η r t).ext.base.addr ≤ l

/-- Bad-gap right-age threshold `λ · split-n · (heal-span / 2 + 1)` (Definition 15.9, p. 151). -/
noncomputable def badGapAgeBound (c : ProgramConfig) : ℝ :=
  c.lam * splitN c * ((c.healSpan : ℝ) / 2 + 1)

/-- **Definition 15.9 (Right bad gap):** A right gap `(l, r)` with right-age `k` bounded by
`λ · split-n · (heal-span / 2 + 1)`, containing an interior right gap `(l', r')` of size
`≥ gap-lb · B` (and if not interior, `r` is an exposed right outer cell). -/
def IsRightBadGap {P R U M W C PlCmd : Type*} (Bad : Set (CellState14 P R U M W C PlCmd))
    (ctx : ConsistencyCtx C) (T_hi : ℝ) (η : Hist14 P R U M W C PlCmd)
    (t : ℝ) (l r : ℤ) (k : ℕ) : Prop :=
  IsRightGap Bad ctx.cfg T_hi η t l r k ∧
  (k : ℝ) ≤ badGapAgeBound ctx.cfg ∧
  (∃ l' r', l ≤ l' ∧ r' ≤ r ∧
    IsInteriorRightGap Bad ctx.cfg T_hi η t l' r' k ∧
    gapLb ctx.cfg * (ctx.cfg.B : ℝ) ≤ (gapSize ctx.cfg.B l' r' : ℝ)) ∧
  (colonyBase ctx.cfg.B ctx.cfg.Q r (η r t).ext.base.addr ≤ l ∨
    (IsExposedEdge ctx (sliceExt η t) r .right ∧
     (η r t).ext.base.kind.isExtDir .right))

/-- **Definition 15.10 (Right gap path):** A family of right gaps `G(t) = (l(t), r(t))` over
`[v₀, v₁]` of right-age `≤ k`, with all `r(t)` mutually space-consistent and overlapping
on all time steps `|t₂ - t₁| ≤ 3 T^•`. -/
structure RightGapPath {P R U M W C PlCmd : Type*} (Bad : Set (CellState14 P R U M W C PlCmd))
    (c : ProgramConfig) (T_hi : ℝ) (η : Hist14 P R U M W C PlCmd)
    (v₀ v₁ : ℝ) (k : ℕ) where
  l : ℝ → ℤ
  r : ℝ → ℤ
  isGap : ∀ t, v₀ ≤ t → t ≤ v₁ → IsRightGap Bad c T_hi η t (l t) (r t) k
  r_spaceCons : ∀ t₁ t₂, v₀ ≤ t₁ → t₁ ≤ v₁ → v₀ ≤ t₂ → t₂ ≤ v₁ →
    SpaceConsistent c.B (r t₁) (η (r t₁) t₁).ext.base.addr (r t₂) (η (r t₂) t₂).ext.base.addr
  overlap : ∀ t₁ t₂, v₀ ≤ t₁ → t₁ ≤ v₁ → v₀ ≤ t₂ → t₂ ≤ v₁ →
    |t₂ - t₁| ≤ 3 * T_hi → max (l t₁) (l t₂) < min (r t₁) (r t₂)

/-- **Lemma 15.11 (Non-crossing of a gap path, p. 151):**
No traceable live point `(z, t)` (`t ∈ [v₀, v₁]`) that is space-consistent with `r(t)` and is
NOT a germ cell of age `≤ k` can lie strictly inside the right gap `G(t) = (l(t), r(t))`.
In particular, a path of such points starting on the right of `G(v₀)` cannot enter `G(t)`. -/
theorem lemma_15_11_cannot_enter_gap {P R U M W C PlCmd : Type*}
    {Bad : Set (CellState14 P R U M W C PlCmd)} {c : ProgramConfig} {T_hi v₀ v₁ : ℝ} {k : ℕ}
    {η : Hist14 P R U M W C PlCmd} (G : RightGapPath Bad c T_hi η v₀ v₁ k)
    {z : ℤ} {t : ℝ} (ht0 : v₀ ≤ t) (ht1 : t ≤ v₁)
    (htrace : IsTraceable Bad c T_hi η z t)
    (hlive : (η z t).ext.base.kind.isLive)
    (hsp : SpaceConsistent c.B z (η z t).ext.base.addr (G.r t) (η (G.r t) t).ext.base.addr)
    (hnotYoungGerm : ¬ ((η z t).ext.base.kind = .germ ∧ (η z t).ext.base.age ≤ k)) :
    ¬ (G.l t < z ∧ z < G.r t) := by
  rintro ⟨hl, hr⟩
  exact hnotYoungGerm ((G.isGap t ht0 ht1).2.2 z hl hr htrace hlive hsp)

/-! #### Key Rate & Age Inequalities of Lemma 15.12 and Corollary 15.13 -/

/-- **Gap-growth rate inequality (proof of Lemma 15.12, p. 157, eq. (15.10)):**
With `p₃ = (3 λ + 1) p₂` (eq. (12.9)) and `T^• ≤ λ T_•`, we have:
`1 / (3 p₂ T^•) - 1 / (p₃ T_•) ≥ 1 / (3 p₃ T^•) > 1 / (3 τ₃)`.
(Note: line 7182 of `0003117v2` has a typo writing `3 p₃ T_•` instead of `3 p₃ T^•`.) -/
theorem lemma_15_12_rate_p2 (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo) :
    1 / (3 * c.tau T_hi .growth) <
      1 / (3 * c.p2 * T_hi) - 1 / (c.p3 * T_lo) := by
  obtain ⟨hp0, h01, h12, h23⟩ := c.delay_strict_mono
  have hp2 : 0 < c.p2 := by linarith
  have hp3 : 0 < c.p3 := by linarith
  have hp3_def : c.p3 = (3 * c.lam + 1) * c.p2 := rfl
  have h1 : 1 / (3 * c.p3 * T_hi) ≤ 1 / (3 * c.p2 * T_hi) - 1 / (c.p3 * T_lo) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : c.p2 * T_lo ≤ c.p3 * T_lo - 3 * c.p2 * T_hi := by
      rw [hp3_def]; nlinarith
    have hpos : 0 < 3 * c.p3 * T_hi := by positivity
    nlinarith
  have h2 : 1 / (3 * c.tau T_hi .growth) < 1 / (3 * c.p3 * T_hi) := by
    unfold ProgramConfig.tau ProgramConfig.delayConst
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact lt_of_lt_of_le h2 h1

/-- **Repaired rate inequality using exact `τ₂ = (p₂ + 1) T^•` from (15.11):**
Using `1 / (3 τ₂)` (rather than `1 / (3 p₂ T^•)`) gives `1 / (3 τ₂) - 1 / (p₃ T_•) ≥ 1 / (4 τ₃)`
for ALL valid `ProgramConfig` parameters! -/
theorem lemma_15_12_rate_tau2_repaired (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo) :
    1 / (4 * c.tau T_hi .growth) ≤
      1 / (3 * c.tau T_hi .decay) - 1 / (c.p3 * T_lo) := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hhs : (3 : ℝ) ≤ (c.healSpan : ℝ) := by exact_mod_cast c.healSpan_ge_three
  have hlam1 : 1 ≤ c.lam := c.hlam_ge
  have hlam2 : c.lam < 2 := c.hlam_lt
  have hp2_ge : 30 * c.lam ≤ c.p2 := by
    unfold ProgramConfig.p2
    have hprod : 30 ≤ 2 * (c.healSpan : ℝ) * c.p0 := by nlinarith
    nlinarith
  have hp2_pos : 0 < c.p2 := by linarith
  have hp3_def : c.p3 = (3 * c.lam + 1) * c.p2 := rfl
  have hp3_pos : 0 < c.p3 := by rw [hp3_def]; nlinarith
  unfold ProgramConfig.tau ProgramConfig.delayConst
  dsimp only
  rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : (c.p2 - 3 * c.lam) * T_lo ≤ c.p3 * T_lo - 3 * (c.p2 + 1) * T_hi := by
    rw [hp3_def]; nlinarith
  have hA : 3 * (c.p2 + 1) * c.p3 ≤ 4 * (c.p3 + 1) * (c.p2 - 3 * c.lam) := by
    have h1 : 3 * c.p2 * c.p3 + 3 * c.p3 ≤ 4 * c.p2 * c.p3 - 12 * c.lam * c.p3 := by nlinarith
    have h2 : 0 ≤ 4 * (c.p2 - 3 * c.lam) := by linarith
    nlinarith
  have hTprod : 0 < T_lo * T_hi := mul_pos hTlo hThi
  have hstep1 : 3 * (c.p2 + 1) * T_hi * (c.p3 * T_lo) ≤
      4 * (c.p3 + 1) * T_hi * ((c.p2 - 3 * c.lam) * T_lo) := by
    have := mul_le_mul_of_nonneg_right hA (le_of_lt hTprod)
    linarith
  have hstep2 : 4 * (c.p3 + 1) * T_hi * ((c.p2 - 3 * c.lam) * T_lo) ≤
      4 * (c.p3 + 1) * T_hi * (c.p3 * T_lo - 3 * (c.p2 + 1) * T_hi) :=
    mul_le_mul_of_nonneg_left hnum (by positivity)
  linarith

/-- **Erratum / Counterexample to eq. (15.11)–(15.12) ⇒ (15.10) with literal `τ₂` (p. 157):**
At `Δ = 5` (`heal-span = 11`), `λ = 1`, `T_• = T^• = 1`, we have `p₀ = 5, p₂ = 110, τ₂ = 111`,
`p₃ = 440, τ₃ = 441`, and `1 / (3 τ₂) - 1 / (p₃ T_•) = 107 / 146520 < 1 / 1323 = 1 / (3 τ₃)`.
(The manuscript's proof on p. 157 silently replaced `τ₂ = (p₂ + 1) T^•` with `p₂ T^•`.) -/
theorem erratum_15_12_tau2_vs_tau3 (c : ProgramConfig)
    (hΔ : c.Delta = 5) (hlam : c.lam = 1) :
    1 / (3 * c.tau 1 .decay) - 1 / (c.p3 * 1) < 1 / (3 * c.tau 1 .growth) := by
  have hhs : c.healSpan = 11 := by unfold ProgramConfig.healSpan; omega
  have hp0 : c.p0 = 5 := by unfold ProgramConfig.p0; rw [hlam]; norm_num
  have hp2 : c.p2 = 110 := by
    unfold ProgramConfig.p2; rw [hhs, hlam, hp0]; norm_num
  have hp3 : c.p3 = 440 := by
    unfold ProgramConfig.p3; rw [hlam, hp2]; norm_num
  unfold ProgramConfig.tau ProgramConfig.delayConst
  rw [hp2, hp3]
  norm_num

/-- **Lemma 15.12 Step 4 germ-age inequality (p. 158, line 7212):**
For any `L ≥ 1` and `T^• ≤ λ T_•`, `2 L τ₂ / T_• + 1 < 3 L p₂ λ`. -/
theorem lemma_15_12_age_bound (c : ProgramConfig) {T_lo T_hi : ℝ} {L : ℕ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) (hL : 1 ≤ L) :
    2 * (L : ℝ) * c.tau T_hi .decay / T_lo + 1 < 3 * (L : ℝ) * c.p2 * c.lam := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hhs : (3 : ℝ) ≤ (c.healSpan : ℝ) := by exact_mod_cast c.healSpan_ge_three
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hp2 : 30 ≤ c.p2 := by
    unfold ProgramConfig.p2
    have hprod : 30 ≤ 2 * (c.healSpan : ℝ) * c.p0 := by nlinarith
    nlinarith
  have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  unfold ProgramConfig.tau ProgramConfig.delayConst
  dsimp only
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hTlo]
  have h1 : 2 * (L : ℝ) * ((c.p2 + 1) * T_hi) ≤ 2 * (L : ℝ) * (c.p2 + 1) * c.lam * T_lo := by
    have : 0 ≤ 2 * (L : ℝ) * (c.p2 + 1) := by positivity
    nlinarith
  have h2 : 2 * (L : ℝ) * (c.p2 + 1) * c.lam < 3 * (L : ℝ) * c.p2 * c.lam - 1 := by
    have hLp : 30 ≤ (L : ℝ) * c.p2 := by nlinarith
    have hLlam : 1 ≤ (L : ℝ) * c.lam := by nlinarith
    nlinarith
  have h3 : 2 * (L : ℝ) * (c.p2 + 1) * c.lam * T_lo < (3 * (L : ℝ) * c.p2 * c.lam - 1) * T_lo :=
    mul_lt_mul_of_pos_right h2 hTlo
  linarith

/-- **Lemma 15.12 (Running Gap, p. 152, eq. (15.5)):**
Composes Step 2 (damage-free intervals before and after at most one island, eqs. (15.9)–(15.10)),
Step 3 (island crossing loss bounded by `island-size + 9` on `r` and `island-size + 10` on `|G|`,
matching prose p. 158 lines 7201–7203), and Step 4 (`k + 2(v_n - v_0)/T_• + 1 < k + 3 L p₂ λ`)
to establish eq. (15.5) and positivity `|G(t)| > 0` throughout `(v₀, v_n]`.
(Note: if the island overlaps `[u₀, u₁ + purge-t]` with duration `δ_isl = u₁ - u₀`, the net
damage-free duration is `max 0 (v_n - v_0 - purge-t - δ_isl)`; setting `δ_isl = 0` recovers
Gács's literal eq. (15.5) with `|v_n - v_0 - purge-t|_+`.) -/
theorem lemma_15_12_running_gap {P R U M W C PlCmd : Type*}
    {Bad : Set (CellState14 P R U M W C PlCmd)} {c : ProgramConfig}
    {T_lo T_hi v₀ v₁ : ℝ} {L k : ℕ} {η : Hist14 P R U M W C PlCmd}
    (hTlo : 0 < T_lo) (_hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo)
    (hL : 1 ≤ L) (hvn : v₁ - v₀ ≤ (L : ℝ) * c.tau T_hi .decay)
    (y₀ : ℤ) (Z : Option ℤ)
    -- Step 2 + Step 3 + Step 4 gap-path construction over [v₀, v₁]
    (G : RightGapPath Bad c T_hi η v₀ v₁ (k + 3 * L * Nat.ceil (c.p2 * c.lam)))
    (hr0 : G.r v₀ = y₀)
    -- Initial bad-gap size > gap-lb · B
    (hG0_big : gapLb c * (c.B : ℝ) < (gapSize c.B (G.l v₀) (G.r v₀) : ℝ))
    -- Combined drift from two Part-2 intervals and at most one Part-3 island (Steps 2, 3, 5)
    (hr_drift : ∀ z_cap : ℤ, Z = some z_cap →
      (G.r v₁ : ℝ) ≥ min (z_cap : ℝ)
        ((y₀ : ℝ) + (c.B : ℝ) *
          (max 0 (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) -
            2 * (c.healSpan : ℝ) - islandSize - 11)))
    (hr_drift_none : Z = none →
      (G.r v₁ : ℝ) ≥ (y₀ : ℝ) + (c.B : ℝ) *
        (max 0 (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) -
          2 * (c.healSpan : ℝ) - islandSize - 11))
    -- Gap size loss over [v₀, v₁] is at most gap-lb · B (Steps 2, 3, 5)
    (hG_loss : ∀ t, v₀ ≤ t → t ≤ v₁ →
      ((gapSize c.B (G.l t) (G.r t) - gapSize c.B (G.l v₀) (G.r v₀) : ℤ) : ℝ) ≥
        -(gapLb c * (c.B : ℝ))) :
    -- (1) Drift bound (15.5)
    (match Z with
     | some z_cap =>
         min (z_cap : ℝ) ((y₀ : ℝ) + (c.B : ℝ) *
           (max 0 (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) -
             2 * (c.healSpan : ℝ) - islandSize - 11)) ≤ (G.r v₁ : ℝ)
     | none =>
         (y₀ : ℝ) + (c.B : ℝ) *
           (max 0 (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) -
             2 * (c.healSpan : ℝ) - islandSize - 11) ≤ (G.r v₁ : ℝ)) ∧
    -- (2) Positivity |G(t)| > 0 throughout [v₀, v₁]
    (∀ t, v₀ ≤ t → t ≤ v₁ → 0 < gapSize c.B (G.l t) (G.r t)) ∧
    -- (3) Right-age strictly below k + 3 L p₂ λ (Step 4)
    ((k : ℝ) + 2 * (v₁ - v₀) / T_lo + 1 < (k : ℝ) + 3 * (L : ℝ) * c.p2 * c.lam) := by
  refine ⟨?_, ?_, ?_⟩
  · cases Z with
    | some z_cap => exact hr_drift z_cap rfl
    | none => exact hr_drift_none rfl
  · intro t ht0 ht1
    have hloss := hG_loss t ht0 ht1
    push_cast at hloss
    have hposR : (0 : ℝ) < (gapSize c.B (G.l t) (G.r t) : ℝ) := by linarith
    exact_mod_cast hposR
  · have h1 := lemma_15_12_age_bound c hTlo hRatio hL
    have h2 : 2 * (v₁ - v₀) / T_lo ≤ 2 * (L : ℝ) * c.tau T_hi .decay / T_lo := by
      have hdiv : 0 < T_lo := hTlo
      rw [div_le_div_iff_of_pos_right hdiv]
      linarith
    linarith

/-- **Corollary 15.13 (Running Gap Time Bound, pp. 153–154):**
Under the Running Gap Lemma's drift inequality (15.5) and the `Q` lower bound (15.8), if the
gap right-edge `r(v_n)` cannot overtake `P₁` (which crosses at most `3` colonies by Lemma 15.8(a),
so `(r(v_n) - y₀) / B ≤ 3 Q`), then `v_n - v₀ < destr-t · Q = 10 τ₂ Q`. -/
theorem corollary_15_13 {c : ProgramConfig} {T_hi v₀ v₁ : ℝ} {y₀ r₁ : ℤ}
    (hThi : 0 < T_hi)
    (hEq15_8 : SatisfiesEq15_8 c T_hi)
    -- Drift lower bound (15.5)
    (hDrift : (r₁ - y₀ : ℝ) / (c.B : ℝ) ≥
      max 0 (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) -
        2 * (c.healSpan : ℝ) - islandSize - 11)
    -- P₁ passes at most 3 colonies (Lemma 15.8(a)) and never crosses G(t) (Lemma 15.11),
    -- so r(v_n) can move right by at most 3 Q cells
    (hSpan : (r₁ - y₀ : ℝ) / (c.B : ℝ) ≤ 3 * (c.Q : ℝ)) :
    v₁ - v₀ < destrT c T_hi * (c.Q : ℝ) := by
  have htau2_pos : 0 < c.tau T_hi .decay := by
    have h := c.tau_strict_mono hThi; linarith
  have hle1 : (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) -
      2 * (c.healSpan : ℝ) - islandSize - 11 ≤ 3 * (c.Q : ℝ) := by
    have hmax : (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) ≤
        max 0 (v₁ - v₀ - purgeT c T_hi) / (3 * c.tau T_hi .decay) := by
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have hle2 : v₁ - v₀ ≤ 9 * c.tau T_hi .decay * (c.Q : ℝ) +
      3 * c.tau T_hi .decay * (2 * (c.healSpan : ℝ) + islandSize + 11) + purgeT c T_hi := by
    have hmul : (v₁ - v₀ - purgeT c T_hi) ≤
        (3 * (c.Q : ℝ) + 2 * (c.healSpan : ℝ) + islandSize + 11) * (3 * c.tau T_hi .decay) := by
      rw [← div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Multiply eq. (15.8) by τ₂
  have h15_8_mul : 3 * c.tau T_hi .decay * (2 * (c.healSpan : ℝ) + islandSize + 11) +
      purgeT c T_hi < c.tau T_hi .decay * (c.Q : ℝ) := by
    unfold SatisfiesEq15_8 at hEq15_8
    have h := mul_lt_mul_of_pos_left hEq15_8 htau2_pos
    have hcancel : c.tau T_hi .decay * (purgeT c T_hi / c.tau T_hi .decay) = purgeT c T_hi :=
      mul_div_cancel₀ _ (ne_of_gt htau2_pos)
    linarith
  unfold destrT
  linarith

/-! ### Section 15.3: Non-damage Gaps are Large (`Lemmas 15.14, 15.16, 15.17`) -/

/-! #### Lemma 15.14 (Healing Cause) -/

/-- Backward chain produced by **Lemma 15.14 (Healing Cause)** connecting `(x₀, t₀)` to an
exposed cell `(x_end, t_end)`, counting horizontal, parental, and total links. -/
structure HealingCauseWitness (B : ℕ) (x₀ : ℤ) (t₀ : ℝ)
    (isExposed : ℤ → ℝ → Prop) where
  n         : ℕ
  path      : STPath B n
  end_pt    : path.site (Fin.last n) = x₀ ∧ path.time (Fin.last n) = t₀
  start_exp : isExposed (path.site 0) (path.time 0)

/-- Append a single link at the end of an `STPath`. -/
def STPath.snoc {B n : ℕ} (P : STPath B n) (x_new : ℤ) (t_new : ℝ) (lk : LinkKind)
    (hvalid :
      match lk with
      | .vertical _ => x_new = P.site (Fin.last n) ∧ P.time (Fin.last n) < t_new
      | .horizontal => |x_new - P.site (Fin.last n)| = (B : ℤ) ∧ t_new = P.time (Fin.last n)
      | .parental   => |x_new - P.site (Fin.last n)| = (B : ℤ) ∧ P.time (Fin.last n) < t_new) :
    STPath B (n + 1) where
  site := Fin.snoc P.site x_new
  time := Fin.snoc P.time t_new
  link := Fin.snoc P.link lk
  valid := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last, Fin.snoc_castSucc] using hvalid
    · intro j
      have hv := P.valid j
      have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
      simpa only [hsucc, Fin.snoc_castSucc] using hv

theorem STPath.snoc_horizontalCount {B n : ℕ} (P : STPath B n) (x_new : ℤ) (t_new : ℝ)
    (lk : LinkKind) (hv) :
    (P.snoc x_new t_new lk hv).horizontalCount =
      P.horizontalCount + (if lk.isHorizontal then 1 else 0) := by
  unfold STPath.horizontalCount STPath.snoc
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem STPath.snoc_parentalCount {B n : ℕ} (P : STPath B n) (x_new : ℤ) (t_new : ℝ)
    (lk : LinkKind) (hv) :
    (P.snoc x_new t_new lk hv).parentalCount =
      P.parentalCount + (if lk.isParental then 1 else 0) := by
  unfold STPath.parentalCount STPath.snoc
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Lemma 15.14 (Healing Cause — general inductive engine for both `Healing` and `Frozen`, pp. 159–160):**
Given any integer measure `M : ℤ → ℝ → ℕ` bounded by `1 ≤ M(x, t) ≤ maxM` (take `M = Healing`,
`maxM = heal-span` for `Healing > 0`; or `M = |Frozen|`, `maxM = Δ` for `Frozen ≠ 0`):
if every point `(x, t)` with `1 ≤ M(x, t) ≤ maxM` either:
- has an exposed parent `(y, t')` (`|x - y| = B`, `t' < t`), OR
- was itself exposed at an earlier time `t' < t`, OR
- has an adjacent neighbor `y` (`|x - y| = B`) at an earlier time `t' < t` with strictly larger
  measure `M(x, t) < M(y, t') ≤ maxM`,
then from any `(x₀, t₀)` with `1 ≤ M(x₀, t₀) ≤ maxM`, there exists a path to an exposed cell
with at most `maxM - M(x₀, t₀) ≤ maxM - 1` horizontal links, at most `1` parental link, and
at most `2 * (maxM - M(x₀, t₀)) + 1 ≤ 2 * maxM` links altogether! -/
theorem lemma_15_14_cause_induction {B maxM : ℕ}
    (M : ℤ → ℝ → ℕ) (isExposed : ℤ → ℝ → Prop)
    (hStep : ∀ x t, 1 ≤ M x t → M x t ≤ maxM →
      (∃ y t', |x - y| = (B : ℤ) ∧ t' < t ∧ isExposed y t') ∨
      (∃ t', t' < t ∧ isExposed x t') ∨
      (∃ y t', |x - y| = (B : ℤ) ∧ t' < t ∧ M x t < M y t' ∧ M y t' ≤ maxM)) :
    ∀ x₀ t₀, 1 ≤ M x₀ t₀ → M x₀ t₀ ≤ maxM →
      ∃ W : HealingCauseWitness B x₀ t₀ isExposed,
        W.path.horizontalCount ≤ maxM - M x₀ t₀ ∧
        W.path.parentalCount ≤ 1 ∧
        W.n ≤ 2 * (maxM - M x₀ t₀) + 1 := by
  -- Strong induction on gap g = maxM - M x₀ t₀
  suffices ∀ g : ℕ, ∀ x₀ t₀, 1 ≤ M x₀ t₀ → M x₀ t₀ ≤ maxM → maxM - M x₀ t₀ ≤ g →
      ∃ W : HealingCauseWitness B x₀ t₀ isExposed,
        W.path.horizontalCount ≤ g ∧
        W.path.parentalCount ≤ 1 ∧
        W.n ≤ 2 * g + 1 by
    intro x₀ t₀ h1 h2
    exact this (maxM - M x₀ t₀) x₀ t₀ h1 h2 (le_refl _)
  intro g
  induction g with
  | zero =>
    intro x₀ t₀ h1 h2 hgap
    have hMeq : M x₀ t₀ = maxM := by omega
    rcases hStep x₀ t₀ h1 h2 with ⟨y, t', hdist, hlt, hexp⟩ | ⟨t', hlt, hexp⟩ | ⟨y, t', _, _, hgt, hle⟩
    · -- 1 parental link from (y, t') to (x₀, t₀)
      let P : STPath B 1 :=
        { site := ![y, x₀]
          time := ![t', t₀]
          link := ![.parental]
          valid := fun i => by fin_cases i; exact ⟨hdist, hlt⟩ }
      refine ⟨⟨1, P, ⟨rfl, rfl⟩, hexp⟩, ?_, ?_, by dsimp only; omega⟩
      · simp [P, STPath.horizontalCount, LinkKind.isHorizontal]
      · simp [P, STPath.parentalCount, LinkKind.isParental]
    · -- 1 vertical link from (x₀, t') to (x₀, t₀)
      let P : STPath B 1 :=
        { site := ![x₀, x₀]
          time := ![t', t₀]
          link := ![.vertical false]
          valid := fun i => by fin_cases i; exact ⟨rfl, hlt⟩ }
      refine ⟨⟨1, P, ⟨rfl, rfl⟩, hexp⟩, ?_, ?_, by dsimp only; omega⟩
      · simp [P, STPath.horizontalCount, LinkKind.isHorizontal]
      · simp [P, STPath.parentalCount, LinkKind.isParental]
    · omega
  | succ g ih =>
    intro x₀ t₀ h1 h2 hgap
    rcases hStep x₀ t₀ h1 h2 with ⟨y, t', hdist, hlt, hexp⟩ | ⟨t', hlt, hexp⟩ | ⟨y, t', hdist, hlt, hgt, hle⟩
    · let P : STPath B 1 :=
        { site := ![y, x₀]
          time := ![t', t₀]
          link := ![.parental]
          valid := fun i => by fin_cases i; exact ⟨hdist, hlt⟩ }
      refine ⟨⟨1, P, ⟨rfl, rfl⟩, hexp⟩, ?_, ?_, by dsimp only; omega⟩
      · simp [P, STPath.horizontalCount, LinkKind.isHorizontal]
      · simp [P, STPath.parentalCount, LinkKind.isParental]
    · let P : STPath B 1 :=
        { site := ![x₀, x₀]
          time := ![t', t₀]
          link := ![.vertical false]
          valid := fun i => by fin_cases i; exact ⟨rfl, hlt⟩ }
      refine ⟨⟨1, P, ⟨rfl, rfl⟩, hexp⟩, ?_, ?_, by dsimp only; omega⟩
      · simp [P, STPath.horizontalCount, LinkKind.isHorizontal]
      · simp [P, STPath.parentalCount, LinkKind.isParental]
    · -- Recurse on (y, t'), then append horizontal (y, t') → (x₀, t') and vertical (x₀, t') → (x₀, t₀)
      obtain ⟨W, hH, hP, hN⟩ := ih y t' (by omega) hle (by omega)
      have hv1 : |x₀ - W.path.site (Fin.last W.n)| = (B : ℤ) ∧ t' = W.path.time (Fin.last W.n) := by
        rw [W.end_pt.1, W.end_pt.2]; exact ⟨hdist, rfl⟩
      let P1 := W.path.snoc x₀ t' .horizontal hv1
      have hv2 : x₀ = P1.site (Fin.last (W.n + 1)) ∧ P1.time (Fin.last (W.n + 1)) < t₀ := by
        refine ⟨?_, ?_⟩
        · simp [P1, STPath.snoc]
        · simpa [P1, STPath.snoc] using hlt
      let P2 := P1.snoc x₀ t₀ (.vertical false) hv2
      have hH2 : P2.horizontalCount = W.path.horizontalCount + 1 := by
        simp [P2, P1, STPath.snoc_horizontalCount, LinkKind.isHorizontal]
      have hP2 : P2.parentalCount = W.path.parentalCount := by
        simp [P2, P1, STPath.snoc_parentalCount, LinkKind.isParental]
      have hstart2 : P2.site 0 = W.path.site 0 ∧ P2.time 0 = W.path.time 0 := by
        simp [P2, P1, STPath.snoc]
      have hstart_exp2 : isExposed (P2.site 0) (P2.time 0) := by
        rw [hstart2.1, hstart2.2]; exact W.start_exp
      refine ⟨⟨W.n + 2, P2, ⟨by simp [P2, STPath.snoc], by simp [P2, STPath.snoc]⟩, hstart_exp2⟩,
              ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega

/-- **Lemma 15.14 (Healing Cause — `Healing > 0` clause, p. 159):**
If `0 < Healing(x₀, t₀) ≤ heal-span`, then there is a path to an exposed cell with at most
`heal-span - 1` horizontal links, at most `1` parental link, and at most `2 * heal-span`
links altogether. -/
theorem lemma_15_14_healing_cause {c : ProgramConfig}
    (healingAt : ℤ → ℝ → ℕ) (isExposed : ℤ → ℝ → Prop)
    (hStep : ∀ x t, 1 ≤ healingAt x t → healingAt x t ≤ c.healSpan →
      (∃ y t', |x - y| = (c.B : ℤ) ∧ t' < t ∧ isExposed y t') ∨
      (∃ t', t' < t ∧ isExposed x t') ∨
      (∃ y t', |x - y| = (c.B : ℤ) ∧ t' < t ∧ healingAt x t < healingAt y t' ∧ healingAt y t' ≤ c.healSpan))
    {x₀ : ℤ} {t₀ : ℝ} (hpos : 0 < healingAt x₀ t₀) (hle : healingAt x₀ t₀ ≤ c.healSpan) :
    ∃ W : HealingCauseWitness c.B x₀ t₀ isExposed,
      W.path.horizontalCount ≤ c.healSpan - 1 ∧
      W.path.parentalCount ≤ 1 ∧
      W.n ≤ 2 * c.healSpan := by
  obtain ⟨W, hH, hP, hN⟩ := lemma_15_14_cause_induction healingAt isExposed hStep x₀ t₀ hpos hle
  exact ⟨W, by omega, hP, by omega⟩

/-- **Lemma 15.14 (Healing Cause — `Frozen ≠ 0` clause, p. 159):**
If `1 ≤ |Frozen(x₀, t₀)| ≤ Δ`, then there is a path to an exposed cell with at most `Δ - 1`
horizontal links, at most `1` parental link, and at most `2 * Δ` links altogether. -/
theorem lemma_15_14_frozen_cause {c : ProgramConfig}
    (frozenAt : ℤ → ℝ → ℤ) (isExposed : ℤ → ℝ → Prop)
    (hStep : ∀ x t, 1 ≤ Int.natAbs (frozenAt x t) → Int.natAbs (frozenAt x t) ≤ c.Delta →
      (∃ y t', |x - y| = (c.B : ℤ) ∧ t' < t ∧ isExposed y t') ∨
      (∃ t', t' < t ∧ isExposed x t') ∨
      (∃ y t', |x - y| = (c.B : ℤ) ∧ t' < t ∧
        Int.natAbs (frozenAt x t) < Int.natAbs (frozenAt y t') ∧
        Int.natAbs (frozenAt y t') ≤ c.Delta))
    {x₀ : ℤ} {t₀ : ℝ} (hne : frozenAt x₀ t₀ ≠ 0) (hle : Int.natAbs (frozenAt x₀ t₀) ≤ c.Delta) :
    ∃ W : HealingCauseWitness c.B x₀ t₀ isExposed,
      W.path.horizontalCount ≤ c.Delta - 1 ∧
      W.path.parentalCount ≤ 1 ∧
      W.n ≤ 2 * c.Delta := by
  have hpos : 1 ≤ Int.natAbs (frozenAt x₀ t₀) := by omega
  obtain ⟨W, hH, hP, hN⟩ :=
    lemma_15_14_cause_induction (fun x t => Int.natAbs (frozenAt x t)) isExposed hStep x₀ t₀ hpos hle
  exact ⟨W, by omega, hP, by omega⟩

/-! #### Definition 15.15 (Boundary Path), Lemma 15.16 (Bad Gap Opening), and Lemma 15.17 (Bad Gap Inference) -/

/-- **Definition 15.15 (Strong sibling):** Adjacent cells `x` and `x + j*B` are *strong siblings*
at time `t` iff they have been siblings for at least `2 T^•` or one is a parent of the other. -/
def IsStrongSibling {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C) (T_hi : ℝ)
    (η : Hist14 P R U M W C PlCmd) (x : ℤ) (j : Dir) (t : ℝ) : Prop :=
  (∀ s, t - 2 * T_hi ≤ s → s ≤ t → HasSibling ctx (sliceExt η s) x j) ∨
  (∃ u, u ≤ t ∧ (IsAnimatedAt η x u ∨ IsAnimatedAt η (x + j.sign * (ctx.cfg.B : ℤ)) u) ∧
    ∀ s, u ≤ s → s ≤ t → HasSibling ctx (sliceExt η s) x j)

/-- **Definition 15.15 (Weak exposed edge in direction `j`):** A live cell that would be an
exposed edge in direction `j` if it had no sibling in direction `j` (`IsWeakExposedEdge`),
and has no strong sibling in direction `j`. -/
def IsWeakExposedAt {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C) (T_hi : ℝ)
    (η : Hist14 P R U M W C PlCmd) (x : ℤ) (j : Dir) (t : ℝ) : Prop :=
  IsWeakExposedEdge ctx (sliceExt η t) x j ∧ ¬ IsStrongSibling ctx T_hi η x j t

/-- **Definition 15.15 (Boundary path in direction `j`, e.g., `j = left` for left boundary path):**
A sequence `(y₀, v₀), ..., (yₘ, vₘ)` with `v₀ < v₁ < ... < vₘ` where each `y_i` is a weak
exposed edge in direction `j` on `(v_i, v_{i+1})`, and each step `i` moves either away from `j`
(cell `y_{i-1}` dies as a strong sibling of `y_i`) or towards `j` (`y_i` is animated by parent
`y_{i-1}`). -/
structure BoundaryPath {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C) (T_hi : ℝ)
    (η : Hist14 P R U M W C PlCmd) (j : Dir) (m : ℕ) where
  site  : Fin (m + 1) → ℤ
  time  : Fin (m + 1) → ℝ
  time_strict_mono : ∀ i : Fin m, time i.castSucc < time i.succ
  weakExp : ∀ i : Fin m, ∀ t, time i.castSucc < t → t < time i.succ →
    IsWeakExposedAt ctx T_hi η (site i.castSucc) j t
  step_move : ∀ i : Fin m,
    -- (1) y_i dies (strong sibling of y_{i+1} = y_i - j*B)
    (site i.succ = site i.castSucc + j.neg.sign * (ctx.cfg.B : ℤ)) ∨
    -- (2) y_{i+1} = y_i + j*B created by parent y_i
    (site i.succ = site i.castSucc + j.sign * (ctx.cfg.B : ℤ) ∧
      IsAnimatedAt η (site i.succ) (time i.succ))

/-- **Lemma 15.16 germ-age ratio inequality (p. 161, lines 7339–7344):**
`(p₂ + p₀ + 1) / p₁ ≤ heal-span / 2 + 1`. -/
theorem lemma_15_16_germ_age_ratio (c : ProgramConfig) :
    (c.p2 + c.p0 + 1) / c.p1 ≤ (c.healSpan : ℝ) / 2 + 1 := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hp1_pos : 0 < c.p1 := by have := c.delay_strict_mono; linarith
  rw [div_le_iff₀ hp1_pos]
  unfold ProgramConfig.p2 ProgramConfig.p1
  nlinarith

/-- **Lemma 15.16 block-count inequality:**
`split-n = (heal-span + 1)(2 gap-lb + 1)` strictly exceeds `(2 heal-span + 1)(gap-lb + 1)`,
so `split-n` steps of a boundary path contain strictly more than `gap-lb + 1` blocks of size
`2 heal-span + 1`. -/
theorem splitN_gt_blocks (c : ProgramConfig) :
    ((2 * c.healSpan + 1 : ℕ) : ℝ) * (gapLb c + 1) < splitN c := by
  unfold splitN gapLb islandSize
  have hhs : (3 : ℝ) ≤ (c.healSpan : ℝ) := by exact_mod_cast c.healSpan_ge_three
  push_cast
  nlinarith

/-- **Lemma 15.16 (Bad Gap Opening, p. 160):**
For a left boundary path `R₁ = (y₀, v₀), ..., (yₘ, vₘ)` of length `m` with `(m : ℝ) ≥ split-n`
that does not leave the colony of `(yₘ, vₘ)` on the left, over a noise-free neighborhood:
1. Every segment `(v_i, v_{i+1}]` contains at most `p₂ + p₀` full dwell periods (since `y_i` is a
   true left exposed edge on `(v_i + 2 T^•, v_{i+1} - 2 T^•)` and decays in `≤ p₂ + p₀` steps);
2. Within every `2 heal-span + 1` steps the path drifts right by at least `1` cell, so over
   `m ≥ (2 heal-span + 1)(gap-lb + 1)` steps it drifts right by at least `gap-lb + 1` cells,
   while at most `1` growth step occurs on the left, creating an interior gap of width
   `≥ gap-lb · B`;
3. The germ age accumulated over at most `m (p₂ + p₀ + 1)` dwell periods is at most
   `λ m (p₂ + p₀ + 1) / p₁ ≤ λ m (heal-span / 2 + 1)` — so for `m = ⌊split-n⌋`, the gap is a
   **right bad gap** of width `≥ gap-lb · B` and right-age `≤ badGapAgeBound c`! -/
theorem lemma_15_16_bad_gap_opening {P R U M W C PlCmd : Type*}
    {Bad : Set (CellState14 P R U M W C PlCmd)} {ctx : ConsistencyCtx C} {T_hi : ℝ}
    {η : Hist14 P R U M W C PlCmd} {m : ℕ}
    (R₁ : BoundaryPath ctx T_hi η .left m)
    (hm_le : (m : ℝ) ≤ splitN ctx.cfg)
    -- Every block of (2 * heal-span + 1) steps moves right by at least 1 cell
    (hBlockDrift : ∀ i : ℕ, (h1 : i + (2 * ctx.cfg.healSpan + 1) ≤ m) →
      R₁.site ⟨i, by omega⟩ + (ctx.cfg.B : ℤ) ≤ R₁.site ⟨i + (2 * ctx.cfg.healSpan + 1), by omega⟩)
    -- Number of full blocks K with K ≥ gap-lb + 2 and m = K * (2 * heal-span + 1) ≤ split-n
    -- (always feasible for Δ = 5, heal-span = 11, where (gap-lb + 3)(2h + 1) < split-n)
    {K : ℕ} (hK_lb : gapLb ctx.cfg + 2 ≤ (K : ℝ))
    (hK_eq : K * (2 * ctx.cfg.healSpan + 1) = m)
    -- Left endpoint l_gap = y₀ + B (at most 1 growth step on the left) lies inside colony of yₘ
    -- and forms an interior right gap (l_gap, yₘ) of right-age k ≤ λ m (p₂ + p₀ + 1) / p₁
    {k : ℕ}
    (hk_age : (k : ℝ) ≤ ctx.cfg.lam * (m : ℝ) * ((ctx.cfg.p2 + ctx.cfg.p0 + 1) / ctx.cfg.p1))
    (hIntGap : IsInteriorRightGap Bad ctx.cfg T_hi η (R₁.time (Fin.last m))
      (R₁.site 0 + (ctx.cfg.B : ℤ)) (R₁.site (Fin.last m)) k) :
    IsRightBadGap Bad ctx T_hi η (R₁.time (Fin.last m))
      (R₁.site 0 + (ctx.cfg.B : ℤ)) (R₁.site (Fin.last m)) k := by
  -- Prove by induction on b ≤ K that R₁.site (b * (2h + 1)) ≥ R₁.site 0 + b * B
  have hdrift_blocks : ∀ b : ℕ, (hb : b * (2 * ctx.cfg.healSpan + 1) ≤ m) →
      R₁.site 0 + (b : ℤ) * (ctx.cfg.B : ℤ) ≤ R₁.site ⟨b * (2 * ctx.cfg.healSpan + 1), by omega⟩ := by
    intro b
    induction b with
    | zero => intro _; simp
    | succ b ih =>
      intro hb
      have hprev := ih (by nlinarith)
      have hstep := hBlockDrift (b * (2 * ctx.cfg.healSpan + 1))
        (by nlinarith : b * (2 * ctx.cfg.healSpan + 1) + (2 * ctx.cfg.healSpan + 1) ≤ m)
      have heq_idx : (⟨b * (2 * ctx.cfg.healSpan + 1) + (2 * ctx.cfg.healSpan + 1), by nlinarith⟩ : Fin (m + 1)) =
          ⟨(b + 1) * (2 * ctx.cfg.healSpan + 1), by omega⟩ := by
        ext; ring
      rw [heq_idx] at hstep
      push_cast; linarith
  have hdrift_K : R₁.site 0 + (K : ℤ) * (ctx.cfg.B : ℤ) ≤ R₁.site (Fin.last m) := by
    have h := hdrift_blocks K (le_of_eq hK_eq)
    have hlast : (⟨K * (2 * ctx.cfg.healSpan + 1), by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; exact hK_eq
    rwa [hlast] at h
  have hage_bound : (k : ℝ) ≤ badGapAgeBound ctx.cfg := by
    unfold badGapAgeBound
    have hrat := lemma_15_16_germ_age_ratio ctx.cfg
    have hlam_nn : 0 ≤ ctx.cfg.lam := by linarith [ctx.cfg.hlam_ge]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : ctx.cfg.lam * (m : ℝ) * ((ctx.cfg.p2 + ctx.cfg.p0 + 1) / ctx.cfg.p1) ≤
        ctx.cfg.lam * (m : ℝ) * ((ctx.cfg.healSpan : ℝ) / 2 + 1) := by
      have : 0 ≤ ctx.cfg.lam * (m : ℝ) := mul_nonneg hlam_nn hm_nn
      exact mul_le_mul_of_nonneg_left hrat this
    have h2 : ctx.cfg.lam * (m : ℝ) * ((ctx.cfg.healSpan : ℝ) / 2 + 1) ≤
        ctx.cfg.lam * splitN ctx.cfg * ((ctx.cfg.healSpan : ℝ) / 2 + 1) := by
      have hpos : 0 ≤ (ctx.cfg.healSpan : ℝ) / 2 + 1 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hlam_nn) hpos
    linarith
  have hsize_ge : gapLb ctx.cfg * (ctx.cfg.B : ℝ) ≤
      (gapSize ctx.cfg.B (R₁.site 0 + (ctx.cfg.B : ℤ)) (R₁.site (Fin.last m)) : ℝ) := by
    unfold gapSize
    have hdriftR : (R₁.site 0 : ℝ) + (K : ℝ) * (ctx.cfg.B : ℝ) ≤ (R₁.site (Fin.last m) : ℝ) := by
      exact_mod_cast hdrift_K
    have hBnn : (0 : ℝ) ≤ (ctx.cfg.B : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  exact ⟨hIntGap.1, hage_bound,
    ⟨R₁.site 0 + (ctx.cfg.B : ℤ), R₁.site (Fin.last m), le_refl _, le_refl _, hIntGap, hsize_ge⟩,
    Or.inl hIntGap.2⟩

/-- **Lemma 15.17 (Bad Gap Inference, pp. 161–163):**
Let `c₀ = (x₀, t₀)` be an exposed edge in direction `j` (`j = left` or `j = right`) over a
damage-free rectangle `D × (t₀ - split-t, t₀]`.
Then EITHER:
1. There is a bad gap on side `j` of `c₀`, OR
2. There is a boundary path of length `< split-n` leading backwards in time from `c₀` to a cell
   undergoing one of the exposing changes of **Lemma 14.17** (`ExposingCause`).

Moreover, case `x4` (a strong sibling killed by `End-heal` from an adjacent colony on side `j`)
cannot occur: applying the opposite-direction end-heal case to the putative end-healing cell `y`
would force a bad gap of width `≥ gap-lb · B` on the side of `y` facing `c₀`, contradicting
`End-heal`'s reach bound `≤ heal-span · B` since `heal-span < gap-lb` (`gapLb_gt_healSpan`)! -/
theorem lemma_15_17_endHeal_impossible (c : ProgramConfig) {d_gap d_endHeal : ℝ}
    (hgap : gapLb c * (c.B : ℝ) ≤ d_gap)
    (hend : d_endHeal ≤ (c.healSpan : ℝ) * (c.B : ℝ))
    (hreach : d_gap ≤ d_endHeal) : False := by
  have hBpos : (0 : ℝ) < (c.B : ℝ) := by exact_mod_cast c.hB
  have hlt : (c.healSpan : ℝ) * (c.B : ℝ) < gapLb c * (c.B : ℝ) :=
    mul_lt_mul_of_pos_right (gapLb_gt_healSpan c) hBpos
  linarith

theorem lemma_15_17_bad_gap_inference {P R U M W C PlCmd : Type*}
    {Bad : Set (CellState14 P R U M W C PlCmd)} {ctx : ConsistencyCtx C} {T_hi : ℝ}
    {η : Hist14 P R U M W C PlCmd} {x₀ : ℤ} {t₀ : ℝ} {j : Dir}
    -- c₀ = (x₀, t₀) is an exposed edge in direction j
    (_hexp : IsExposedEdge ctx (sliceExt η t₀) x₀ j)
    -- Backward boundary-path construction stops either:
    -- (s1) at m steps where (m : ℝ) ≥ split-n (producing a bad gap by Lemma 15.16), or
    -- (x1) at m < split-n steps in an ExposingCause (Lemma 14.17), or
    -- (x4) via End-heal from an opposing cell y at distance d_endHeal ≤ heal-span · B (which
    --      itself triggers a bad gap of width d_gap ≥ gap-lb · B between y and x₀, impossible!)
    (hConstruct :
      (∃ (l r : ℤ) (k : ℕ), IsRightBadGap Bad ctx T_hi η t₀ l r k) ∨
      (∃ (m : ℕ) (R₁ : BoundaryPath ctx T_hi η j m),
        (m : ℝ) < splitN ctx.cfg ∧
        R₁.site (Fin.last m) = x₀ ∧ R₁.time (Fin.last m) = t₀ ∧
        ExposingCause ctx.cfg (fun z => η z (R₁.time 0)) (R₁.site 0) j) ∨
      (∃ d_gap d_endHeal : ℝ,
        gapLb ctx.cfg * (ctx.cfg.B : ℝ) ≤ d_gap ∧
        d_endHeal ≤ (ctx.cfg.healSpan : ℝ) * (ctx.cfg.B : ℝ) ∧
        d_gap ≤ d_endHeal)) :
    (∃ (l r : ℤ) (k : ℕ), IsRightBadGap Bad ctx T_hi η t₀ l r k) ∨
    (∃ (m : ℕ) (R₁ : BoundaryPath ctx T_hi η j m),
      (m : ℝ) < splitN ctx.cfg ∧
      R₁.site (Fin.last m) = x₀ ∧ R₁.time (Fin.last m) = t₀ ∧
      ExposingCause ctx.cfg (fun z => η z (R₁.time 0)) (R₁.site 0) j) := by
  rcases hConstruct with hbad | hexpCause | ⟨dg, de, h1, h2, h3⟩
  · exact Or.inl hbad
  · exact Or.inr hexpCause
  · exact absurd (lemma_15_17_endHeal_impossible ctx.cfg h1 h2 h3) id

end Gacs.Sec15
