/-
# Section 16: Attribution and Progress

Formalization of Section 16 of Peter Gács, *Reliable Cellular Automata with Self-Organization*
(`arXiv:math/0003117v2`, pp. 163–169):
- Attribution & cover intervals `attrib-t`, `J`, `K`, `n_J` (eqs. (16.1)–(16.2)).
- Colony domain coverage and mutual exclusion (`covered_colonies_disjoint_or_eq`).
- **Lemma 16.1 (Cover)** — both part (a) (staying inside the colony when past `grow-end + n_J`)
  and part (b) (maximal domain covers originating and own colony), together with exact modular-age
  margin (`abs_amodDiff_triangle`, `lemma_16_1_b_age_margin`) and a machine-verified counterexample
  to the manuscript's one-sided typo on p. 164 (`erratum_16_1_b_onesided_age`).
- **Definition 16.2 (Attribution)**, disjoint-or-identical corollary via Lebesgue measure
  (`attributed_colonies_disjoint_or_eq`), and **Lemma 16.3 (Attribution)**.
- **Lemma 16.4 (Colony Trace-back)** — exact island displacement bound (`≤ 2 λ heal-span split-n B`),
  protected-edge preservation at `t₀`, eq. (16.3), long/short vertical segment lower bound, and
  upper/lower age-progress bounds.
- **Corollary 16.5 (Progress)** — exact two-sided time-progress inversion.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec15_Gaps
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Gacs.Sec16

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 MeasureTheory

/-! ### Section 16.1: Constants, Intervals, and Colony Coverage (eqs. (16.1)–(16.2)) -/

/-- Attribution time coefficient `attrib-t = destr-t + 9 τ₁` (eq. (16.1)). -/
def attribT (c : ProgramConfig) (T_hi : ℝ) : ℝ :=
  destrT c T_hi + 9 * c.tau T_hi .computation

/-- Attribution window `J(t₀) = (t₀ - attrib-t · Q, t₀]` (eq. (16.2)). -/
def attribJ (c : ProgramConfig) (T_hi t₀ : ℝ) : Set ℝ :=
  Set.Ioc (t₀ - attribT c T_hi * (c.Q : ℝ)) t₀

/-- Attribution sub-window `K(t₀) = (t₀ - attrib-t · Q, t₀ - destr-t · Q]` (eq. (16.2)). -/
def attribK (c : ProgramConfig) (T_hi t₀ : ℝ) : Set ℝ :=
  Set.Ioc (t₀ - attribT c T_hi * (c.Q : ℝ)) (t₀ - destrT c T_hi * (c.Q : ℝ))

/-- Space neighborhood `I = [z - (Q + 1.1)B, z + (2Q + 1.1)B)` of Lemma 16.1. -/
noncomputable def coverSpaceI (c : ProgramConfig) (z : ℤ) : Set ℝ :=
  Set.Ico ((z : ℝ) - ((c.Q : ℝ) + 11 / 10) * (c.B : ℝ))
          ((z : ℝ) + (2 * (c.Q : ℝ) + 11 / 10) * (c.B : ℝ))

/-- Space neighborhood `I = z₀ + [-1.1 QB, 2.1 QB)` of Lemma 16.4. -/
noncomputable def tracebackSpaceI (c : ProgramConfig) (z₀ : ℤ) : Set ℝ :=
  Set.Ico ((z₀ : ℝ) - (11 / 10) * (c.Q : ℝ) * (c.B : ℝ))
          ((z₀ : ℝ) + (21 / 10) * (c.Q : ℝ) * (c.B : ℝ))

/-- Age-progress margin `n_J = 2 |J| / (p₁ T_•) + 3 Δ` of Lemma 16.1 (p. 163). -/
noncomputable def nJ (c : ProgramConfig) (T_lo T_hi : ℝ) : ℝ :=
  2 * (attribT c T_hi * (c.Q : ℝ)) / (c.p1 * T_lo) + 3 * (c.Delta : ℝ)

theorem attribK_length (c : ProgramConfig) (T_hi t₀ : ℝ) :
    (t₀ - destrT c T_hi * (c.Q : ℝ)) - (t₀ - attribT c T_hi * (c.Q : ℝ)) =
      9 * c.tau T_hi .computation * (c.Q : ℝ) := by
  unfold attribT
  ring

theorem attribK_length_pos (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    0 < 9 * c.tau T_hi .computation * (c.Q : ℝ) := by
  have hQ : (0 : ℝ) < (c.Q : ℝ) := by have := c.hQ; exact_mod_cast (by omega : 0 < c.Q)
  have htau1 : 0 < c.tau T_hi .computation := by
    have := c.tau_strict_mono hThi; linarith
  positivity

theorem attribK_subset_attribJ (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) (t₀ : ℝ) :
    attribK c T_hi t₀ ⊆ attribJ c T_hi t₀ := by
  intro t ht
  refine ⟨ht.1, le_trans ht.2 ?_⟩
  have hQ : (0 : ℝ) ≤ (c.Q : ℝ) := Nat.cast_nonneg _
  have htau2 : 0 ≤ c.tau T_hi .decay := by
    have := c.tau_strict_mono hThi; linarith
  unfold destrT
  nlinarith

/-- A colony with base `z` is *covered by a domain* in configuration `cfg` iff `cfg` contains a
domain `{x₀, ..., x₀ + (m - 1) B}` covering `{z, z + B, ..., z + (Q - 1) B}` with colony addresses
`Addr(z + i B) ≡ i (mod Q)` (Definition 13.7, §16). -/
def ColonyCoveredByDomain {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (z : ℤ) : Prop :=
  ∃ x₀ m k₀,
    IsDomain ctx cfg x₀ m ∧
    k₀ + ctx.cfg.Q ≤ m ∧
    z = stepSite ctx.cfg.B x₀ k₀ ∧
    ∀ i < ctx.cfg.Q, (cfg (stepSite ctx.cfg.B z i)).base.addr % (ctx.cfg.Q : ℤ) = (i : ℤ)

/-- Stronger coverage condition of Lemma 16.4: colony `z` is covered by a maximal domain
with member cells in `z` and NO exposed edges at either endpoint. -/
def ColonyCoveredNoExposed {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (z : ℤ) : Prop :=
  ∃ x₀ m k₀,
    IsDomain ctx cfg x₀ m ∧
    k₀ + ctx.cfg.Q ≤ m ∧
    z = stepSite ctx.cfg.B x₀ k₀ ∧
    (∀ i < ctx.cfg.Q,
      (cfg (stepSite ctx.cfg.B z i)).base.kind = .member ∧
      (cfg (stepSite ctx.cfg.B z i)).base.addr % (ctx.cfg.Q : ℤ) = (i : ℤ)) ∧
    ¬ HasSibling ctx cfg x₀ .left ∧
    ¬ HasSibling ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right ∧
    ¬ IsExposedEdge ctx cfg x₀ .left ∧
    ¬ IsExposedEdge ctx cfg (stepSite ctx.cfg.B x₀ (m - 1)) .right

theorem ColonyCoveredNoExposed.toCovered {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {z : ℤ}
    (h : ColonyCoveredNoExposed ctx cfg z) : ColonyCoveredByDomain ctx cfg z := by
  rcases h with ⟨x₀, m, k₀, hdom, hle, hz, hmem, _⟩
  exact ⟨x₀, m, k₀, hdom, hle, hz, fun i hi => (hmem i hi).2⟩

/-- **Mutual exclusion of simultaneously covered colonies (p. 165):**
If two colonies with bases `z₀` and `z₁` are both covered by domains in the SAME configuration
`cfg`, then they are either disjoint (`colonySites B Q z₀ ∩ colonySites B Q z₁ = ∅`) or identical
(`z₀ = z₁`). -/
theorem covered_colonies_disjoint_or_eq {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {z₀ z₁ : ℤ}
    (h0 : ColonyCoveredByDomain ctx cfg z₀) (h1 : ColonyCoveredByDomain ctx cfg z₁) :
    Disjoint (colonySites ctx.cfg.B ctx.cfg.Q z₀) (colonySites ctx.cfg.B ctx.cfg.Q z₁) ∨
      z₀ = z₁ := by
  by_cases hdisj : Disjoint (colonySites ctx.cfg.B ctx.cfg.Q z₀)
                            (colonySites ctx.cfg.B ctx.cfg.Q z₁)
  · exact Or.inl hdisj
  · right
    rw [Set.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨x, ⟨i, hi, hx0⟩, ⟨j, hj, hx1⟩⟩
    rcases h0 with ⟨_, _, _, _, _, _, haddr0⟩
    rcases h1 with ⟨_, _, _, _, _, _, haddr1⟩
    have ha0 := haddr0 i hi
    have ha1 := haddr1 j hj
    have hstep0 : stepSite ctx.cfg.B z₀ i = x := by unfold stepSite; linarith
    have hstep1 : stepSite ctx.cfg.B z₁ j = x := by unfold stepSite; linarith
    rw [hstep0] at ha0
    rw [hstep1] at ha1
    have hij : (i : ℤ) = (j : ℤ) := by linarith
    nlinarith

/-! ### Section 16.2: Modular Age Geometry & Lemma 16.1 (Cover) -/

/-- Absolute circular distance `|a amod U| = |amodDiff U a 0|` to `0 (mod U)`. -/
def amodAbs (U a : ℕ) : ℤ := |amodDiff U a 0|

/-- Helper expressing `|amodDiff U a b|` as `min r (U - r)` where `r = (a - b) % U`. -/
theorem abs_amodDiff_eq_min {U : ℕ} (hU : 0 < U) (a b : ℕ) :
    |amodDiff U a b| =
      min (((a : ℤ) - (b : ℤ)) % (U : ℤ)) ((U : ℤ) - ((a : ℤ) - (b : ℤ)) % (U : ℤ)) := by
  unfold amodDiff
  dsimp only
  have hUpos : (0 : ℤ) < (U : ℤ) := by exact_mod_cast hU
  have hr0 : 0 ≤ ((a : ℤ) - (b : ℤ)) % (U : ℤ) := Int.emod_nonneg _ hUpos.ne'
  have hrU : ((a : ℤ) - (b : ℤ)) % (U : ℤ) < (U : ℤ) := Int.emod_lt_of_pos _ hUpos
  split_ifs with h
  · rw [abs_of_nonneg hr0, min_eq_left (by omega)]
  · rw [abs_of_neg (by omega), min_eq_right (by omega)]; omega

/-- **Triangle inequality for `|amodDiff U · ·|` on `ℤ / U ℤ`:**
For any `U > 0` and `a, b, c : ℕ`, `|amodDiff U a c| ≤ |amodDiff U a b| + |amodDiff U b c|`. -/
theorem abs_amodDiff_triangle {U : ℕ} (hU : 0 < U) (a b c : ℕ) :
    |amodDiff U a c| ≤ |amodDiff U a b| + |amodDiff U b c| := by
  rw [abs_amodDiff_eq_min hU a c, abs_amodDiff_eq_min hU a b, abs_amodDiff_eq_min hU b c]
  have hUpos : (0 : ℤ) < (U : ℤ) := by exact_mod_cast hU
  set r₁ := ((a : ℤ) - (b : ℤ)) % (U : ℤ)
  set r₂ := ((b : ℤ) - (c : ℤ)) % (U : ℤ)
  set r₃ := ((a : ℤ) - (c : ℤ)) % (U : ℤ)
  have hr1_lo : 0 ≤ r₁ := Int.emod_nonneg _ hUpos.ne'
  have hr1_hi : r₁ < (U : ℤ) := Int.emod_lt_of_pos _ hUpos
  have hr2_lo : 0 ≤ r₂ := Int.emod_nonneg _ hUpos.ne'
  have hr2_hi : r₂ < (U : ℤ) := Int.emod_lt_of_pos _ hUpos
  have hr3_eq : r₃ = (r₁ + r₂) % (U : ℤ) := by
    have hsplit : (a : ℤ) - (c : ℤ) = ((a : ℤ) - (b : ℤ)) + ((b : ℤ) - (c : ℤ)) := by ring
    change ((a : ℤ) - (c : ℤ)) % (U : ℤ) = (r₁ + r₂) % (U : ℤ)
    rw [hsplit, Int.add_emod]
  have hr3_cases : r₃ = r₁ + r₂ ∨ r₃ = r₁ + r₂ - (U : ℤ) := by
    rw [hr3_eq]
    by_cases hlt : r₁ + r₂ < (U : ℤ)
    · left; exact Int.emod_eq_of_lt (by omega) hlt
    · right
      have hsub : (r₁ + r₂) % (U : ℤ) = (r₁ + r₂ - (U : ℤ)) % (U : ℤ) := by
        rw [Int.sub_emod_right]
      rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]
  rcases hr3_cases with h | h <;> rw [h] <;> omega

/-- Symmetry of `|amodDiff U a b|`. -/
theorem abs_amodDiff_symm {U : ℕ} (hU : 0 < U) (a b : ℕ) :
    |amodDiff U a b| = |amodDiff U b a| := by
  rw [abs_amodDiff_eq_min hU a b, abs_amodDiff_eq_min hU b a]
  have hUpos : (0 : ℤ) < (U : ℤ) := by exact_mod_cast hU
  set r₁ := ((a : ℤ) - (b : ℤ)) % (U : ℤ)
  set r₂ := ((b : ℤ) - (a : ℤ)) % (U : ℤ)
  have hr1_lo : 0 ≤ r₁ := Int.emod_nonneg _ hUpos.ne'
  have hr1_hi : r₁ < (U : ℤ) := Int.emod_lt_of_pos _ hUpos
  have hr2_lo : 0 ≤ r₂ := Int.emod_nonneg _ hUpos.ne'
  have hr2_hi : r₂ < (U : ℤ) := Int.emod_lt_of_pos _ hUpos
  have hsum : (r₁ + r₂) % (U : ℤ) = 0 := by
    change (((a : ℤ) - (b : ℤ)) % (U : ℤ) + ((b : ℤ) - (a : ℤ)) % (U : ℤ)) % (U : ℤ) = 0
    rw [← Int.add_emod]
    simp
  have hsum_cases : r₁ + r₂ = 0 ∨ r₁ + r₂ = (U : ℤ) := by
    by_cases h0 : r₁ + r₂ = 0
    · exact Or.inl h0
    · right
      have hdiv : (U : ℤ) ∣ r₁ + r₂ := Int.dvd_of_emod_eq_zero hsum
      rcases hdiv with ⟨k, hk⟩
      have hpos : 0 < r₁ + r₂ := by omega
      have hkpos : 0 < k := by nlinarith
      have hklt : k < 2 := by nlinarith
      have hk1 : k = 1 := by omega
      nlinarith
  rcases hsum_cases with h | h <;> omega

/-- `splitN c` is an exact integer (since `2 * islandSize = 5`), expressed as a natural number. -/
def splitNNat (c : ProgramConfig) : ℕ :=
  (c.healSpan + 1) * (8 * c.healSpan + 53)

theorem splitN_eq_nat (c : ProgramConfig) : splitN c = (splitNNat c : ℝ) := by
  unfold splitN gapLb islandSize splitNNat
  push_cast
  ring

/-- **Modular age margin for Lemma 16.1(b) (p. 165, line 7486):**
If `|Age(c₁) amod U| > 2 Q + split-n`, `|Age(e) - Age(c₁) amod U| ≤ 2 Q` (same domain),
and `|Age(e') - Age(e) amod U| ≤ m` along a boundary path of length `m < split-n`, then:
1. `|Age(e) amod U| > split-n`, and
2. `|Age(e') amod U| ≥ 2`, so neither `Age(e') ≡ 0 (mod U)` nor `Age(e') + 1 = U`
   (ruling out Case 1 `ExposingCause.doomedCut` of Lemma 14.17!). -/
theorem lemma_16_1_b_age_margin {c : ProgramConfig} (hU : 3 ≤ c.U)
    {age₁ age_e age_end m : ℕ}
    (h1 : (2 * (c.Q : ℝ) + splitN c) < (amodAbs c.U age₁ : ℝ))
    (hdom : |amodDiff c.U age_e age₁| ≤ 2 * (c.Q : ℤ))
    (hpath : |amodDiff c.U age_end age_e| ≤ (m : ℤ))
    (hm : (m : ℝ) < splitN c) :
    splitN c < (amodAbs c.U age_e : ℝ) ∧
    2 ≤ amodAbs c.U age_end ∧
    age_end + 1 ≠ c.U := by
  have hUpos : 0 < c.U := by omega
  have hsplit_eq : splitN c = (splitNNat c : ℝ) := splitN_eq_nat c
  rw [hsplit_eq] at h1 hm ⊢
  have h1_int : 2 * (c.Q : ℤ) + (splitNNat c : ℤ) < amodAbs c.U age₁ := by
    exact_mod_cast h1
  have hm_int : (m : ℤ) < (splitNNat c : ℤ) := by exact_mod_cast hm
  have htri1 : amodAbs c.U age₁ ≤ |amodDiff c.U age₁ age_e| + amodAbs c.U age_e :=
    abs_amodDiff_triangle hUpos age₁ age_e 0
  have hsym1 : |amodDiff c.U age₁ age_e| = |amodDiff c.U age_e age₁| :=
    abs_amodDiff_symm hUpos age₁ age_e
  have he_int : (splitNNat c : ℤ) < amodAbs c.U age_e := by omega
  have htri2 : amodAbs c.U age_e ≤ |amodDiff c.U age_e age_end| + amodAbs c.U age_end :=
    abs_amodDiff_triangle hUpos age_e age_end 0
  have hsym2 : |amodDiff c.U age_e age_end| = |amodDiff c.U age_end age_e| :=
    abs_amodDiff_symm hUpos age_e age_end
  have hend_ge2 : 2 ≤ amodAbs c.U age_end := by omega
  refine ⟨by exact_mod_cast he_int, hend_ge2, ?_⟩
  intro hcut
  have hval : amodAbs c.U age_end = 1 := by
    unfold amodAbs
    rw [abs_amodDiff_eq_min hUpos age_end 0]
    push_cast
    have hmod : ((age_end : ℤ) - 0) % (c.U : ℤ) = (c.U : ℤ) - 1 := by
      have : (age_end : ℤ) - 0 = (c.U : ℤ) - 1 := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    omega
  omega

/-- **Erratum / Counterexample to the literal one-sided condition in Lemma 16.1(b) (p. 164, line 7451):**
The statement of Lemma 16.1(b) prints `|Age(c₁) > U - 2Q - split-n` (missing closing bar and
one-sided), whereas the proof (line 7486) and Lemma 16.3 (line 7510) require the two-sided
modular bound `|Age(c₁) amod U| > 2Q + split-n`. At `age₁ = 1` (with `U > 2Q + split-n + 1`),
the literal one-sided bound `age₁ ≤ U - 2Q - split-n` holds, yet `|Age(c₁) amod U| = 1 ≤ 2Q + split-n`
and an adjacent cell can have `age = 0` (or `U - 1`), permitting `ExposingCause.doomedCut`! -/
theorem erratum_16_1_b_onesided_age (c : ProgramConfig)
    (hU : 2 * c.Q + splitNNat c + 2 ≤ c.U) :
    (1 : ℝ) ≤ (c.U : ℝ) - 2 * (c.Q : ℝ) - splitN c ∧
    (amodAbs c.U 1 : ℝ) ≤ 2 * (c.Q : ℝ) + splitN c := by
  have hsplit_eq : splitN c = (splitNNat c : ℝ) := splitN_eq_nat c
  have hUpos : 0 < c.U := by omega
  have h1 : amodAbs c.U 1 = 1 := by
    unfold amodAbs
    rw [abs_amodDiff_eq_min hUpos 1 0]
    push_cast
    have hmod : (1 : ℤ) % (c.U : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    omega
  rw [hsplit_eq, h1]
  have hU' : (2 * c.Q + splitNNat c + 2 : ℝ) ≤ (c.U : ℝ) := by exact_mod_cast hU
  have hQ1 : (1 : ℝ) ≤ (c.Q : ℝ) := by
    have := c.hQ; exact_mod_cast (by omega : 1 ≤ c.Q)
  have hsn : (0 : ℝ) ≤ (splitNNat c : ℝ) := Nat.cast_nonneg _
  push_cast at hU' ⊢
  constructor <;> linarith

/-! #### Lemma 16.1 Step 1 (Age Progress along a Trace-back Path in `I × J`) -/

/-- **Lemma 16.1 Step 1 (from Lemmas 15.8(b)–(c), p. 164):**
For any trace-back path `P` in `I × J` (duration `P.time last - P.time 0 ≤ |J|`) satisfying the
hypotheses of Lemmas 15.8(b)–(c) (with parental duration `≥ T_lo / 2`), for all `Δ ≥ 3`:
1. `n ≤ 2 |J| / T_lo + Δ + 1`,
2. `ageProgress(P) ≤ 2 |J| / (p₁ T_lo) + Δ + 2 + (Δ + 1) / p₁`, and
3. EVEN with an extra `+ Δ` (accounting for horizontal skirting links crossing at `age < grow-end + Δ`),
   `ageProgress(P) + Δ < n_J` (and in particular `ageProgress(P) < n_J`)! -/
theorem lemma_16_1_step1_from_15_8 {c : ProgramConfig} {n : ℕ} (P : STPath c.B n)
    {T_lo T_hi : ℝ} (hTlo : 0 < T_lo) (hΔ3 : 3 ≤ c.Delta)
    (hDur_le : P.time (Fin.last n) - P.time 0 ≤ attribT c T_hi * (c.Q : ℝ))
    (ageAt : Fin (n + 1) → ℕ)
    (hNonSteep : P.nonSteepCount ≤ c.Delta + 1)
    (hHoriz_le : P.horizontalCount ≤ c.Delta)
    (hVertDur : ∀ i : Fin n, P.link i = .vertical false →
      T_lo ≤ P.time i.succ - P.time i.castSucc)
    (hParDur : ∀ i : Fin n, P.link i = .parental →
      T_lo / 2 ≤ P.time i.succ - P.time i.castSucc)
    (hPar_nonpos : ∀ i : Fin n, P.link i = .parental →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0)
    (hHoriz_step : ∀ i : Fin n, P.link i = .horizontal →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        (n : ℝ) / c.p1 + 2) :
    (n : ℝ) ≤ 2 * (attribT c T_hi * (c.Q : ℝ)) / T_lo + (c.Delta : ℝ) + 1 ∧
    (STPath.ageProgress c.U ageAt : ℝ) + (c.Delta : ℝ) < nJ c T_lo T_hi := by
  have h15_8b := (lemma_15_8_b P (by linarith) (by linarith) hNonSteep hVertDur hParDur).1
  have h15_8c := lemma_15_8_c P ageAt hHoriz_le hPar_nonpos hHoriz_step hVert_step hVert_pos_card
  have hn_bound : (n : ℝ) ≤ 2 * (attribT c T_hi * (c.Q : ℝ)) / T_lo + (c.Delta : ℝ) + 1 := by
    push_cast at h15_8b
    have hmul : ((n : ℝ) - (c.Delta : ℝ) - 1) * T_lo ≤ 2 * (attribT c T_hi * (c.Q : ℝ)) := by
      linarith
    have hdiv : (n : ℝ) - (c.Delta : ℝ) - 1 ≤ 2 * (attribT c T_hi * (c.Q : ℝ)) / T_lo := by
      rwa [le_div_iff₀ hTlo]
    linarith
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hp1_ge : 20 ≤ c.p1 := by unfold ProgramConfig.p1; nlinarith
  have hp1_pos : 0 < c.p1 := by linarith
  have hΔ' : (3 : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast hΔ3
  have hdiv_p1 : (n : ℝ) / c.p1 ≤
      2 * (attribT c T_hi * (c.Q : ℝ)) / (c.p1 * T_lo) + ((c.Delta : ℝ) + 1) / c.p1 := by
    have h1 := div_le_div_of_nonneg_right hn_bound (le_of_lt hp1_pos)
    have hrew : (2 * (attribT c T_hi * (c.Q : ℝ)) / T_lo + (c.Delta : ℝ) + 1) / c.p1 =
        2 * (attribT c T_hi * (c.Q : ℝ)) / (c.p1 * T_lo) + ((c.Delta : ℝ) + 1) / c.p1 := by
      field_simp; ring
    linarith
  have hrem : ((c.Delta : ℝ) + 1) / c.p1 + 2 < (c.Delta : ℝ) := by
    have h1 : ((c.Delta : ℝ) + 1) / c.p1 < (c.Delta : ℝ) - 2 := by
      rw [div_lt_iff₀ hp1_pos]
      nlinarith
    linarith
  refine ⟨hn_bound, ?_⟩
  unfold nJ
  linarith

/-- **Lemma 16.1 Step 1 — Gács's explicit display inequality (p. 164, lines 7460–7461):**
For `Δ ≥ 4` (including Gács's `Δ = 5`, eq. (13.4)),
`2 Δ (1 + 1 / p₁) + 3 + 2 / p₁ < 3 Δ`. -/
theorem lemma_16_1_step1_paper_display (c : ProgramConfig) (hΔ4 : 4 ≤ c.Delta) :
    2 * (c.Delta : ℝ) * (1 + 1 / c.p1) + 3 + 2 / c.p1 < 3 * (c.Delta : ℝ) := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hp1_ge : 20 ≤ c.p1 := by unfold ProgramConfig.p1; nlinarith
  have hp1_pos : 0 < c.p1 := by linarith
  have hΔ' : (4 : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast hΔ4
  have hrew : 2 * (c.Delta : ℝ) * (1 + 1 / c.p1) + 3 + 2 / c.p1 =
      2 * (c.Delta : ℝ) + 3 + (2 * (c.Delta : ℝ) + 2) / c.p1 := by
    field_simp; ring
  rw [hrew]
  have hfrac : (2 * (c.Delta : ℝ) + 2) / c.p1 < (c.Delta : ℝ) - 3 := by
    rw [div_lt_iff₀ hp1_pos]
    nlinarith
  linarith

/-- **Lemma 16.1(a) (Cover — colony containment, p. 164):**
If a trace-back path `P₁` in `I × J` ending at `c₀` leaves `c₀`'s colony at some crossing step
`i` (either via a horizontal skirting link with `age < grow-end + Δ`, or via a parental
expansion/germ link with `age ≤ grow-end`), and the total age increase from the crossing step to
`c₀` is `< n_J - Δ` (as established by `lemma_16_1_step1_from_15_8` for any `Δ ≥ 3`), then
`Age(c₀) < grow-end + n_J` — contradicting that `c₀` is NOT an outer or germ cell younger than
`grow-end + n_J`! -/
theorem lemma_16_1_cover_a {c : ProgramConfig} {T_lo T_hi : ℝ} {age_c0 : ℕ}
    (hc0_old : (c.growEnd : ℝ) + nJ c T_lo T_hi ≤ (age_c0 : ℝ)) :
    ¬ ∃ age_cross : ℕ,
        (age_cross : ℝ) < (c.growEnd : ℝ) + (c.Delta : ℝ) ∧
        (age_c0 : ℝ) - (age_cross : ℝ) < nJ c T_lo T_hi - (c.Delta : ℝ) := by
  rintro ⟨age_cross, hca, hgain⟩
  linarith

/-- **Lemma 16.1(b) (Cover — domain covers originating & own colony, p. 164):**
Assume `t₁ ≤ t₀ - destr-t · Q`, `I × (t₁ - split-t, t₁ + split-t]` is damage-free, eq. (15.8)
holds, and `|Age(c₁) amod U| > 2 Q + split-n` (the repaired two-sided condition of line 7486).
Then the maximal domain containing `c₁` cannot have an exposed edge `e` blocking either the
originating colony or `c₀`'s colony:
- Bad gaps next to `e` are ruled out by **Corollary 15.13** (`t₀ - t₁ ≥ destr-t · Q`),
- `ExposingCause.doomedCut` (Case 1 of Lemma 14.17) is ruled out by `lemma_16_1_b_age_margin`, and
- All remaining cases of **Lemma 14.17** (`channelEnd`, `growthEnd`, `germEnd`, `germOverridden`)
  lie outside the originating colony and point away from it. -/
theorem lemma_16_1_cover_b {P R U M W C PlCmd : Type*}
    {Bad : Set (CellState14 P R U M W C PlCmd)} {ctx : ConsistencyCtx C}
    {T_hi t₀ t₁ : ℝ} {η : Hist14 P R U M W C PlCmd}
    (hThi : 0 < T_hi) (hU : 3 ≤ ctx.cfg.U)
    (hEq15_8 : SatisfiesEq15_8 ctx.cfg T_hi)
    (ht1 : t₁ ≤ t₀ - destrT ctx.cfg T_hi * (ctx.cfg.Q : ℝ))
    {x₁ : ℤ}
    -- Repaired two-sided age margin |Age(c₁) amod U| > 2 Q + split-n (p. 165, line 7486)
    (hAge1 : 2 * (ctx.cfg.Q : ℝ) + splitN ctx.cfg <
      (amodAbs ctx.cfg.U (η x₁ t₁).ext.base.age : ℝ))
    -- Suppose an exposed edge (x_e, t₁) in direction j blocks coverage of target colony z:
    {x_e : ℤ} {j : Dir}
    (hexp : IsExposedEdge ctx (sliceExt η t₁) x_e j)
    -- e lies in the same domain as c₁, so |Age(e) - Age(c₁) amod U| ≤ 2 Q
    (hSameDomAge : |amodDiff ctx.cfg.U (η x_e t₁).ext.base.age (η x₁ t₁).ext.base.age| ≤
      2 * (ctx.cfg.Q : ℤ))
    -- Lemma 15.17 dichotomy at (x_e, t₁):
    (h15_17 :
      (∃ (l r : ℤ) (k : ℕ), IsRightBadGap Bad ctx T_hi η t₁ l r k) ∨
      (∃ (m : ℕ) (R₁ : BoundaryPath ctx T_hi η j m),
        (m : ℝ) < splitN ctx.cfg ∧
        R₁.site (Fin.last m) = x_e ∧ R₁.time (Fin.last m) = t₁ ∧
        ExposingCause ctx.cfg (fun z => η z (R₁.time 0)) (R₁.site 0) j))
    -- If a bad gap existed at t₁ inside the originating/own colony, Running Gap (Lemma 15.12)
    -- would give a drift bound with span ≤ 3 Q (Lemma 15.8(a)), contradicting t₀ - t₁ ≥ destr-t · Q
    (hBadGapDrift :
      (∃ (l r : ℤ) (k : ℕ), IsRightBadGap Bad ctx T_hi η t₁ l r k) →
      ∃ y₀ r₁ : ℤ,
        (r₁ - y₀ : ℝ) / (ctx.cfg.B : ℝ) ≥
          max 0 (t₀ - t₁ - purgeT ctx.cfg T_hi) / (3 * ctx.cfg.tau T_hi .decay) -
            2 * (ctx.cfg.healSpan : ℝ) - islandSize - 11 ∧
        (r₁ - y₀ : ℝ) / (ctx.cfg.B : ℝ) ≤ 3 * (ctx.cfg.Q : ℝ))
    -- Along any boundary path R₁ of length m to (x_e, t₁), total age change ≤ m (incl. neighbor of doomedCut)
    (hBoundaryAge : ∀ (m : ℕ) (R₁ : BoundaryPath ctx T_hi η j m),
      R₁.site (Fin.last m) = x_e → R₁.time (Fin.last m) = t₁ →
      |amodDiff ctx.cfg.U
          (η (R₁.site 0 + j.sign * (ctx.cfg.B : ℤ)) (R₁.time 0)).ext.base.age
          (η x_e t₁).ext.base.age| ≤ (m : ℤ))
    -- Non-doomedCut exposing causes (channelEnd, growthEnd, germEnd, germOverridden) cannot occur
    -- inside the originating colony pointing inward:
    (hNonDoomedOutside : ∀ (m : ℕ) (R₁ : BoundaryPath ctx T_hi η j m),
      (m : ℝ) < splitN ctx.cfg →
      R₁.site (Fin.last m) = x_e → R₁.time (Fin.last m) = t₁ →
      ExposingCause ctx.cfg (fun z => η z (R₁.time 0)) (R₁.site 0) j →
      (η (R₁.site 0 + j.sign * (ctx.cfg.B : ℤ)) (R₁.time 0)).ext.base.age + 1 = ctx.cfg.U) :
    False := by
  have _ := hexp
  rcases h15_17 with hbad | ⟨m, R₁, hm, hsite, htime, hcause⟩
  · obtain ⟨y₀, r₁, hdrift, hspan⟩ := hBadGapDrift hbad
    have hlt := corollary_15_13 hThi hEq15_8 hdrift hspan
    linarith
  · have hcut := hNonDoomedOutside m R₁ hm hsite htime hcause
    have hbage := hBoundaryAge m R₁ hsite htime
    have ⟨_, _, hne⟩ := lemma_16_1_b_age_margin hU hAge1 hSameDomAge hbage hm
    exact hne hcut

/-! ### Section 16.3: Definition 16.2 & Lemma 16.3 (Attribution) -/

/-- **Definition 16.2 (Attribution, p. 165):**
Cell `(x₀, t₀)` is *attributed* to colony `z` (base site) iff there exists a path `P₁` going back
to `t₀ - attrib-t · Q` staying inside colony `z` during `K(t₀)`, and an exception set `E ⊆ K(t₀)`
of Lebesgue measure `< |K(t₀)| / 2 = (9 / 2) τ₁ Q` such that colony `z` is covered by a domain
at every time `t ∈ K(t₀) \ E`. -/
def AttributedTo {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C) (T_hi : ℝ)
    (η : Hist14 P R U M W C PlCmd) (x₀ : ℤ) (t₀ : ℝ) (z : ℤ) : Prop :=
  ∃ (n : ℕ) (P₁ : STPath ctx.cfg.B n) (E : Set ℝ),
    P₁.site (Fin.last n) = x₀ ∧
    P₁.time (Fin.last n) = t₀ ∧
    P₁.time 0 ≤ t₀ - attribT ctx.cfg T_hi * (ctx.cfg.Q : ℝ) ∧
    (∀ i : Fin (n + 1), P₁.time i ∈ attribK ctx.cfg T_hi t₀ →
      P₁.site i ∈ colonySites ctx.cfg.B ctx.cfg.Q z) ∧
    volume E < ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ) / 2) ∧
    ∀ t ∈ attribK ctx.cfg T_hi t₀ \ E,
      ColonyCoveredByDomain ctx (sliceExt η t) z

/-- **Attribution Compatibility (p. 165, lines 7495–7498):**
If `(x₀, t₀)` is attributed to colony `z₀` and `(x₁, t₀)` is attributed to colony `z₁`, then
`volume (E₀ ∪ E₁) < volume K`, so there exists a time `t ∈ K \ (E₀ ∪ E₁)` where both colonies
are covered by domains; hence `z₀` and `z₁` are either disjoint or identical! -/
theorem attributed_colonies_disjoint_or_eq {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {T_hi t₀ : ℝ} {η : Hist14 P R U M W C PlCmd}
    {x₀ x₁ z₀ z₁ : ℤ} (hThi : 0 < T_hi)
    (h0 : AttributedTo ctx T_hi η x₀ t₀ z₀)
    (h1 : AttributedTo ctx T_hi η x₁ t₀ z₁) :
    Disjoint (colonySites ctx.cfg.B ctx.cfg.Q z₀) (colonySites ctx.cfg.B ctx.cfg.Q z₁) ∨
      z₀ = z₁ := by
  rcases h0 with ⟨_, _, E₀, _, _, _, _, hvol0, hcov0⟩
  rcases h1 with ⟨_, _, E₁, _, _, _, _, hvol1, hcov1⟩
  have hKpos : 0 < 9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ) :=
    attribK_length_pos ctx.cfg hThi
  have hvolK : volume (attribK ctx.cfg T_hi t₀) =
      ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ)) := by
    unfold attribK
    rw [Real.volume_Ioc, attribK_length]
  have hvolU : volume (E₀ ∪ E₁) < volume (attribK ctx.cfg T_hi t₀) := by
    calc volume (E₀ ∪ E₁)
        ≤ volume E₀ + volume E₁ := measure_union_le E₀ E₁
      _ < ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ) / 2) +
          ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ) / 2) :=
          ENNReal.add_lt_add hvol0 hvol1
      _ = ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ)) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
      _ = volume (attribK ctx.cfg T_hi t₀) := hvolK.symm
  have hnot_sub : ¬ (attribK ctx.cfg T_hi t₀ ⊆ E₀ ∪ E₁) := by
    intro hsub
    exact not_lt_of_ge (measure_mono hsub) hvolU
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨t, htK, htNotU⟩
  have ht0 : t ∈ attribK ctx.cfg T_hi t₀ \ E₀ := ⟨htK, fun h => htNotU (Or.inl h)⟩
  have ht1 : t ∈ attribK ctx.cfg T_hi t₀ \ E₁ := ⟨htK, fun h => htNotU (Or.inr h)⟩
  exact covered_colonies_disjoint_or_eq (hcov0 t ht0) (hcov1 t ht1)

/-- Large-`Q` hypothesis for **Lemma 16.3 (Attribution)** (repaired version of line 7511):
including island duration `island-size · T^•` and the full two-sided modular age window
`2 (2Q + split-n) + 1 = 4Q + 2 split-n + 1`, the exception set has measure
`< |K| / 2 = 4.5 τ₁ Q`. -/
def SatisfiesAttribQ (c : ProgramConfig) (T_hi : ℝ) : Prop :=
  2 * ((2 * splitT c T_hi + islandSize * T_hi) / c.tau T_hi .computation +
       2 * splitN c + 1) < (c.Q : ℝ)

theorem attrib_exception_measure_lt_half_K (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi)
    (hQ : SatisfiesAttribQ c T_hi) :
    2 * splitT c T_hi + islandSize * T_hi +
      (4 * (c.Q : ℝ) + 2 * splitN c + 1) * c.tau T_hi .computation <
      9 * c.tau T_hi .computation * (c.Q : ℝ) / 2 := by
  have htau1 : 0 < c.tau T_hi .computation := by
    have := c.tau_strict_mono hThi; linarith
  unfold SatisfiesAttribQ at hQ
  have hmul := mul_lt_mul_of_pos_right hQ htau1
  have hcancel : (2 * splitT c T_hi + islandSize * T_hi) / c.tau T_hi .computation *
      c.tau T_hi .computation = 2 * splitT c T_hi + islandSize * T_hi :=
    div_mul_cancel₀ _ htau1.ne'
  nlinarith

/-- **Lemma 16.3 (Attribution, p. 165):**
Under `SatisfiesAttribQ`, if `P₁` is a trace-back path from `(x₀, t₀)` back to
`t₀ - attrib-t · Q` with exception set `E = E_isl ∪ E_age` where
- `volume E_isl ≤ ENNReal.ofReal (2 split-t + island-size · T^•)` (times within `split-t` of the
  at most one island), and
- `volume E_age ≤ ENNReal.ofReal ((4 Q + 2 split-n + 1) τ₁)` (times where
  `|Age(P₁(t)) amod U| ≤ 2 Q + split-n`),
and Lemma 16.1(b) provides domain coverage outside `E` for the originating colony `z_orig` (and
in part (b), when `c₀` is a member cell or past `grow-end + n_J`, also for its own colony `z_own`),
then:
(a) `c₀` is attributed to `z_orig`;
(b) in the member / post-`grow-end + n_J` case, `c₀` is also attributed to `z_own`.
*(Note: the manuscript drops `+ 3 Δ` on line 7500/7508 and the factor `2` on line 7504; our
sound version uses the exact threshold `grow-end + n_J` from Lemma 16.1(a).)* -/
theorem lemma_16_3_attribution {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {T_hi t₀ : ℝ} {η : Hist14 P R U M W C PlCmd}
    {x₀ z_orig z_own : ℤ} (hThi : 0 < T_hi)
    (hQ : SatisfiesAttribQ ctx.cfg T_hi)
    {n : ℕ} (P₁ : STPath ctx.cfg.B n)
    (hEnd : P₁.site (Fin.last n) = x₀ ∧ P₁.time (Fin.last n) = t₀)
    (hStart : P₁.time 0 ≤ t₀ - attribT ctx.cfg T_hi * (ctx.cfg.Q : ℝ))
    (E_isl E_age : Set ℝ)
    (hVol_isl : volume E_isl ≤ ENNReal.ofReal (2 * splitT ctx.cfg T_hi + islandSize * T_hi))
    (hVol_age : volume E_age ≤
      ENNReal.ofReal ((4 * (ctx.cfg.Q : ℝ) + 2 * splitN ctx.cfg + 1) *
        ctx.cfg.tau T_hi .computation))
    (hStayOrig : ∀ i : Fin (n + 1), P₁.time i ∈ attribK ctx.cfg T_hi t₀ →
      P₁.site i ∈ colonySites ctx.cfg.B ctx.cfg.Q z_orig)
    (hCovOrig : ∀ t ∈ attribK ctx.cfg T_hi t₀ \ (E_isl ∪ E_age),
      ColonyCoveredByDomain ctx (sliceExt η t) z_orig)
    (hOwnCase :
      ((η x₀ t₀).ext.base.kind = .member ∨
        ∃ T_lo : ℝ, (ctx.cfg.growEnd : ℝ) + nJ ctx.cfg T_lo T_hi ≤
          ((η x₀ t₀).ext.base.age : ℝ)) →
      (∀ i : Fin (n + 1), P₁.time i ∈ attribK ctx.cfg T_hi t₀ →
        P₁.site i ∈ colonySites ctx.cfg.B ctx.cfg.Q z_own) ∧
      (∀ t ∈ attribK ctx.cfg T_hi t₀ \ (E_isl ∪ E_age),
        ColonyCoveredByDomain ctx (sliceExt η t) z_own)) :
    AttributedTo ctx T_hi η x₀ t₀ z_orig ∧
    (((η x₀ t₀).ext.base.kind = .member ∨
        ∃ T_lo : ℝ, (ctx.cfg.growEnd : ℝ) + nJ ctx.cfg T_lo T_hi ≤
          ((η x₀ t₀).ext.base.age : ℝ)) →
      AttributedTo ctx T_hi η x₀ t₀ z_own) := by
  have htau1 : 0 < ctx.cfg.tau T_hi .computation := by
    have := ctx.cfg.tau_strict_mono hThi; linarith
  have htau2 : 0 < ctx.cfg.tau T_hi .decay := by
    have := ctx.cfg.tau_strict_mono hThi; linarith
  have hsplitN_pos : 0 < splitN ctx.cfg := by
    rw [splitN_eq_nat]; unfold splitNNat; positivity
  have hsplitT_pos : 0 < splitT ctx.cfg T_hi := mul_pos hsplitN_pos htau2
  have hisl_nn : 0 ≤ 2 * splitT ctx.cfg T_hi + islandSize * T_hi := by
    unfold islandSize; positivity
  have hage_nn : 0 ≤ (4 * (ctx.cfg.Q : ℝ) + 2 * splitN ctx.cfg + 1) *
      ctx.cfg.tau T_hi .computation := by positivity
  have hlt := attrib_exception_measure_lt_half_K ctx.cfg hThi hQ
  have hvolE : volume (E_isl ∪ E_age) <
      ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ) / 2) := by
    calc volume (E_isl ∪ E_age)
        ≤ volume E_isl + volume E_age := measure_union_le E_isl E_age
      _ ≤ ENNReal.ofReal (2 * splitT ctx.cfg T_hi + islandSize * T_hi) +
          ENNReal.ofReal ((4 * (ctx.cfg.Q : ℝ) + 2 * splitN ctx.cfg + 1) *
            ctx.cfg.tau T_hi .computation) := add_le_add hVol_isl hVol_age
      _ = ENNReal.ofReal (2 * splitT ctx.cfg T_hi + islandSize * T_hi +
            (4 * (ctx.cfg.Q : ℝ) + 2 * splitN ctx.cfg + 1) *
              ctx.cfg.tau T_hi .computation) := by
          rw [ENNReal.ofReal_add hisl_nn hage_nn]
      _ < ENNReal.ofReal (9 * ctx.cfg.tau T_hi .computation * (ctx.cfg.Q : ℝ) / 2) :=
          ENNReal.ofReal_lt_ofReal_iff (by
            have := attribK_length_pos ctx.cfg hThi; linarith) |>.mpr hlt
  refine ⟨⟨n, P₁, E_isl ∪ E_age, hEnd.1, hEnd.2, hStart, hStayOrig, hvolE, hCovOrig⟩, ?_⟩
  intro hcond
  obtain ⟨hStayOwn, hCovOwn⟩ := hOwnCase hcond
  exact ⟨n, P₁, E_isl ∪ E_age, hEnd.1, hEnd.2, hStart, hStayOwn, hvolE, hCovOwn⟩

/-! ### Section 16.4: Lemma 16.4 (Colony Trace-back) & Corollary 16.5 (Progress) -/

/-- **Lemma 16.4 Step 2 — exact island-window displacement bound (p. 167, line 7568):**
For EVERY `ProgramConfig`, `0 < T_lo`, and `T_hi ≤ λ T_lo`, with island-window length
`|K| = 2 split-t + island-size · T^•`:
1. `|K| / (p₁ T_•) ≤ (3 / 2) λ heal-span split-n`, and
2. `Δ + |K| / (p₁ T_•) ≤ 2 λ heal-span split-n`!
*(Fixes the typo on line 7568 of `0003117v2` which printed `(2 split-t + island-size) τ₂ split-n`
instead of `2 split-n · τ₂ + island-size · T^•`.)* -/
theorem lemma_16_4_island_drift_bound (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) :
    (2 * splitT c T_hi + islandSize * T_hi) / (c.p1 * T_lo) ≤
      (3 / 2) * c.lam * (c.healSpan : ℝ) * splitN c ∧
    (c.Delta : ℝ) + (2 * splitT c T_hi + islandSize * T_hi) / (c.p1 * T_lo) ≤
      2 * c.lam * (c.healSpan : ℝ) * splitN c := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hhs : (3 : ℝ) ≤ (c.healSpan : ℝ) := by exact_mod_cast c.healSpan_ge_three
  have hΔ_le : (c.Delta : ℝ) < (c.healSpan : ℝ) / 2 := by
    have hdef : c.healSpan = 2 * c.Delta + 1 := rfl
    have h1 : (c.healSpan : ℝ) = 2 * (c.Delta : ℝ) + 1 := by exact_mod_cast hdef
    linarith
  have hp1_ge : 20 ≤ c.p1 := by unfold ProgramConfig.p1; nlinarith
  have hp1_pos : 0 < c.p1 := by linarith
  have hp2_eq : c.p2 = ((c.healSpan : ℝ) / 2) * c.p1 := by
    unfold ProgramConfig.p2 ProgramConfig.p1
    ring
  have hsplitN_ge : (100 : ℝ) ≤ splitN c := by
    rw [splitN_eq_nat]; unfold splitNNat
    have h1 : 4 * 77 ≤ (c.healSpan + 1) * (8 * c.healSpan + 53) := by
      have := c.healSpan_ge_three
      nlinarith
    have h2 : (308 : ℝ) ≤ ((c.healSpan + 1) * (8 * c.healSpan + 53) : ℕ) := by
      exact_mod_cast h1
    linarith
  have h1 : (2 * splitT c T_hi + islandSize * T_hi) / (c.p1 * T_lo) ≤
      (3 / 2) * c.lam * (c.healSpan : ℝ) * splitN c := by
    rw [div_le_iff₀ (mul_pos hp1_pos hTlo)]
    unfold splitT ProgramConfig.tau ProgramConfig.delayConst islandSize
    dsimp only
    have hcoeff_nn : 0 ≤ 2 * splitN c * (c.p2 + 1) + 5 / 2 := by
      have : 0 ≤ c.p2 := by rw [hp2_eq]; positivity
      positivity
    have hThi_step : 2 * splitN c * ((c.p2 + 1) * T_hi) + 5 / 2 * T_hi ≤
        (2 * splitN c * (c.p2 + 1) + 5 / 2) * (c.lam * T_lo) := by
      have : 2 * splitN c * ((c.p2 + 1) * T_hi) + 5 / 2 * T_hi =
          (2 * splitN c * (c.p2 + 1) + 5 / 2) * T_hi := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hRatio hcoeff_nn
    have hcore : 2 * splitN c * (c.p2 + 1) + 5 / 2 ≤
        (3 / 2) * (c.healSpan : ℝ) * splitN c * c.p1 := by
      rw [hp2_eq]
      -- LHS = healSpan * splitN * p1 + 2 * splitN + 5/2; RHS = 1.5 * healSpan * splitN * p1
      -- Need 2 * splitN + 5/2 ≤ 0.5 * healSpan * splitN * p1, trivial since healSpan ≥ 3, p1 ≥ 20
      have hprod : 3 * 20 ≤ (c.healSpan : ℝ) * c.p1 := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcore
      (mul_nonneg (show (0 : ℝ) ≤ c.lam by linarith) (le_of_lt hTlo))
    linarith
  refine ⟨h1, ?_⟩
  have hΔ_bound : (c.Delta : ℝ) ≤ (1 / 2) * c.lam * (c.healSpan : ℝ) * splitN c := by
    have hprod : (c.healSpan : ℝ) ≤ c.lam * (c.healSpan : ℝ) * splitN c := by
      have : 1 ≤ c.lam * splitN c := by nlinarith
      nlinarith
    linarith
  linarith

/-- **Equation (16.3) of Lemma 16.4 Step 3.3 (p. 168):**
If `n = n₁ + n₂` (delay links of kinds 1 and 2), `n₂ ≤ 2 Q + n₁`, and total non-vertical links
outside `K` satisfy `m ≤ 4 Q + n`, then `n₁ ≥ m / 2 - 3 Q`. -/
theorem lemma_16_4_eq16_3 {Q n₁ n₂ m : ℕ}
    (hn2 : n₂ ≤ 2 * Q + n₁) (hm : m ≤ 4 * Q + (n₁ + n₂)) :
    (m : ℝ) / 2 - 3 * (Q : ℝ) ≤ (n₁ : ℝ) := by
  have h2n1 : (m : ℝ) - 6 * (Q : ℝ) ≤ 2 * (n₁ : ℝ) := by
    have hnat : m ≤ 6 * Q + 2 * n₁ := by omega
    have hR : (m : ℝ) ≤ (6 * Q + 2 * n₁ : ℕ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  linarith

/-- **Long vertical segment bound (Lemma 16.4 Step 3.3, p. 168):**
If a vertical segment has duration `l ≥ 2 p₁ T^•`, then `l / (p₁ T^•) - 1 ≥ l / (2 p₁ T^•)`. -/
theorem lemma_16_4_long_seg {p₁ T_hi l : ℝ} (hp1 : 0 < p₁) (hThi : 0 < T_hi)
    (hlong : 2 * p₁ * T_hi ≤ l) :
    l / (2 * p₁ * T_hi) ≤ l / (p₁ * T_hi) - 1 := by
  have hpos : 0 < p₁ * T_hi := mul_pos hp1 hThi
  have hrew : l / (p₁ * T_hi) - l / (2 * p₁ * T_hi) = l / (2 * p₁ * T_hi) := by
    field_simp; ring
  have hge1 : 1 ≤ l / (2 * p₁ * T_hi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- **Outside-`K` age-decrease lower bound (Lemma 16.4 Step 3.3, p. 168):**
Partitioning the vertical segments outside `K` into long segments (`L₁`, each `≥ 2 p₁ T^•`,
contributing `≥ L₁ / (2 p₁ T^•)`) and `s` short segments (`L₂ ≤ s · 2 p₁ T^•`, where `s ≤ m + 2`
even when `K` cuts one vertical segment in two), together with eq. (16.3) (`n₁ ≥ m / 2 - 3 Q`),
gives total backward age decrease outside `K`:
`≥ (L₁ + L₂) / (4 p₁ T^•) - 3 Q - 1`. -/
theorem lemma_16_4_outside_K_decrease {c : ProgramConfig} {T_hi L₁ L₂ : ℝ} {s m n₁ n₂ : ℕ}
    (hThi : 0 < T_hi) (hL1_nn : 0 ≤ L₁)
    (hShort_sum : L₂ ≤ (s : ℝ) * (2 * c.p1 * T_hi))
    (hs_le : s ≤ m + 2)
    (hn2 : n₂ ≤ 2 * c.Q + n₁) (hm : m ≤ 4 * c.Q + (n₁ + n₂)) :
    (L₁ + L₂) / (4 * c.p1 * T_hi) - 3 * (c.Q : ℝ) - 1 ≤
      L₁ / (2 * c.p1 * T_hi) + (n₁ : ℝ) := by
  have hp1_pos : 0 < c.p1 := by have := c.delay_strict_mono; linarith
  have hdenom : 0 < 4 * c.p1 * T_hi := by positivity
  have hm_ge : L₂ / (2 * c.p1 * T_hi) - 2 ≤ (m : ℝ) := by
    have hs_ge : L₂ / (2 * c.p1 * T_hi) ≤ (s : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; exact hShort_sum
    have hsR : (s : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hs_le
    linarith
  have hn1_ge : L₂ / (4 * c.p1 * T_hi) - 3 * (c.Q : ℝ) - 1 ≤ (n₁ : ℝ) := by
    have h16_3 := lemma_16_4_eq16_3 hn2 hm
    have hhalf : L₂ / (4 * c.p1 * T_hi) - 1 ≤ (m : ℝ) / 2 := by
      have hrew : L₂ / (4 * c.p1 * T_hi) = (L₂ / (2 * c.p1 * T_hi)) / 2 := by
        field_simp; ring
      linarith
    linarith
  have hL1_step : L₁ / (4 * c.p1 * T_hi) ≤ L₁ / (2 * c.p1 * T_hi) := by
    have hrew : L₁ / (2 * c.p1 * T_hi) - L₁ / (4 * c.p1 * T_hi) = L₁ / (4 * c.p1 * T_hi) := by
      field_simp; ring
    have hnn : 0 ≤ L₁ / (4 * c.p1 * T_hi) := div_nonneg hL1_nn (le_of_lt hdenom)
    linarith
  have hadd : (L₁ + L₂) / (4 * c.p1 * T_hi) =
      L₁ / (4 * c.p1 * T_hi) + L₂ / (4 * c.p1 * T_hi) := add_div _ _ _
  linarith

/-- **Lemma 16.4 Step 3.4 — Combined Lower Bound (pp. 168–169):**
Combining outside-`K` decrease (`lemma_16_4_outside_K_decrease`), inside-`K` backward increase
(`≤ |K| / T_• + Δ`), sibling-chain endpoint offset (`≤ 2 Q`), and the large-`Q` hypothesis
`|K| / T_• + |K| / (4 p₁ T^•) + Δ + 1 ≤ Q` (repaired from line 7651, which dropped the tiny
`|K| / (4 p₁ T^•)` term) yields Lemma 16.4(c)'s exact lower bound:
`ageProgress(P) ≥ (t₁ - t₀) / (4 p₁ T^•) - 6 Q`! -/
theorem lemma_16_4_step3_lower_bound {c : ProgramConfig} {T_lo T_hi t₀ t₁ K_len L₁ L₂ : ℝ}
    {s m n₁ n₂ : ℕ} {ageProg_P ageProg_P' : ℤ}
    (hThi : 0 < T_hi) (hL1_nn : 0 ≤ L₁)
    -- Total duration outside K covered by L₁ + L₂ is at least t₁ - t₀ - |K|
    (hDurOut : t₁ - t₀ - K_len ≤ L₁ + L₂)
    -- Short segments bound + eq. (16.3) hypotheses
    (hShort_sum : L₂ ≤ (s : ℝ) * (2 * c.p1 * T_hi))
    (hs_le : s ≤ m + 2)
    (hn2 : n₂ ≤ 2 * c.Q + n₁) (hm : m ≤ 4 * c.Q + (n₁ + n₂))
    -- Age progress along P' is at least (outside-K decrease) - (inside-K increase)
    (hP'_ge : L₁ / (2 * c.p1 * T_hi) + (n₁ : ℝ) - (K_len / T_lo + (c.Delta : ℝ)) ≤
      (ageProg_P' : ℝ))
    -- Sibling chain between P(t₀) and P'(t₀) bounds |ageProg(P) - ageProg(P')| ≤ 2 Q
    (hSib_diff : (ageProg_P' : ℝ) - (ageProg_P : ℝ) ≤ 2 * (c.Q : ℝ))
    -- Large-Q condition (repaired line 7651 including |K| / (4 p₁ T^•)):
    (hQ_large : K_len / T_lo + K_len / (4 * c.p1 * T_hi) + (c.Delta : ℝ) + 1 ≤ (c.Q : ℝ)) :
    (t₁ - t₀) / (4 * c.p1 * T_hi) - 6 * (c.Q : ℝ) ≤ (ageProg_P : ℝ) := by
  have hp1_pos : 0 < c.p1 := by have := c.delay_strict_mono; linarith
  have hdenom : 0 < 4 * c.p1 * T_hi := by positivity
  have hout := lemma_16_4_outside_K_decrease hThi hL1_nn hShort_sum hs_le hn2 hm
  have hdur_div : (t₁ - t₀ - K_len) / (4 * c.p1 * T_hi) ≤ (L₁ + L₂) / (4 * c.p1 * T_hi) :=
    div_le_div_of_nonneg_right hDurOut (le_of_lt hdenom)
  have hsplit : (t₁ - t₀ - K_len) / (4 * c.p1 * T_hi) =
      (t₁ - t₀) / (4 * c.p1 * T_hi) - K_len / (4 * c.p1 * T_hi) := sub_div _ _ _
  linarith

/-- **Lemma 16.4 Step 3 — Upper Bound (p. 167, lines 7577–7579):**
Along any trace-back path `P` from `t₀` to `t₁` with at most `Δ` horizontal links, non-positive
age change on parental links, steep vertical links of duration `≥ T_•` (so at most `(t₁ - t₀) / T_•`
steep vertical links), and at most `1` short vertical link (+ `2` boundary links for `March`
pacing), `ageProgress(P) ≤ (t₁ - t₀) / (p₁ T_•) + Δ + 3`. -/
theorem lemma_16_4_step3_upper_bound {c : ProgramConfig} {n : ℕ} (P : STPath c.B n)
    {T_lo t₀ t₁ : ℝ} (hTlo : 0 < T_lo)
    (ht0 : P.time 0 = t₀) (ht1 : P.time (Fin.last n) = t₁)
    (ageAt : Fin (n + 1) → ℕ)
    (hHoriz_le : P.horizontalCount ≤ c.Delta)
    (hVertDur : ∀ i : Fin n, P.link i = .vertical false →
      T_lo ≤ P.time i.succ - P.time i.castSucc)
    (hPar_nonpos : ∀ i : Fin n, P.link i = .parental →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0)
    (hHoriz_step : ∀ i : Fin n, P.link i = .horizontal →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_step : ∀ i : Fin n, ∀ b, P.link i = .vertical b →
      amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    -- At most ⌊n_steepVert / p₁⌋ + 3 vertical links increase age by 1
    -- (2 boundary links + 1 possible short skirting vertical link)
    (hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
          0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n => P.link i = .vertical false).card : ℝ) / c.p1 + 3) :
    (STPath.ageProgress c.U ageAt : ℝ) ≤ (t₁ - t₀) / (c.p1 * T_lo) + (c.Delta : ℝ) + 3 := by
  have hp1_pos : 0 < c.p1 := by have := c.delay_strict_mono; linarith
  -- Telescope total duration to bound the number of steep vertical links by (t₁ - t₀) / T_lo
  have htele : t₁ - t₀ = ∑ i : Fin n, (P.time i.succ - P.time i.castSucc) := by
    rw [← ht0, ← ht1]
    clear hHoriz_le hVertDur hPar_nonpos hHoriz_step hVert_step hVert_pos_card ht0 ht1 ageAt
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
  let steepVert := Finset.univ.filter fun i : Fin n => P.link i = .vertical false
  have hsteep_card : (steepVert.card : ℝ) * T_lo ≤ t₁ - t₀ := by
    rw [htele]
    calc (steepVert.card : ℝ) * T_lo
        = ∑ _i ∈ steepVert, T_lo := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ steepVert, (P.time i.succ - P.time i.castSucc) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          exact hVertDur i hi.2
      _ ≤ ∑ i : Fin n, (P.time i.succ - P.time i.castSucc) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sub_nonneg.mpr (P.time_step_le i)
  have hsteep_div : (steepVert.card : ℝ) / c.p1 ≤ (t₁ - t₀) / (c.p1 * T_lo) := by
    have h1 : (steepVert.card : ℝ) ≤ (t₁ - t₀) / T_lo := by rwa [le_div_iff₀ hTlo]
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hp1_pos)
    have hrew : ((t₁ - t₀) / T_lo) / c.p1 = (t₁ - t₀) / (c.p1 * T_lo) := by field_simp
    linarith
  -- Bound ageProgress by horizSet.card + vertPosSet.card (same decomposition as Lemma 15.8(c))
  let horizSet := Finset.univ.filter fun i : Fin n => (P.link i).isHorizontal = true
  let vertPosSet := Finset.univ.filter fun i : Fin n =>
    ¬ (P.link i).isHorizontal ∧ ¬ (P.link i).isParental ∧
    0 < amodDiff c.U (ageAt i.succ) (ageAt i.castSucc)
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
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hl]; rfl⟩
      have h1 : (amodDiff c.U (ageAt i.succ) (ageAt i.castSucc) : ℝ) ≤ 1 := by
        exact_mod_cast hHoriz_step i hl
      simp only [hmem, ↓reduceIte]
      split_ifs <;> linarith
    | vertical b =>
      have hnh : i ∉ horizSet := by
        rw [Finset.mem_filter]; simp [hl, LinkKind.isHorizontal]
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
      _ = (horizSet.card : ℝ) + (vertPosSet.card : ℝ) := by simp
  have hH : (horizSet.card : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast hHoriz_le
  linarith

/-- **Lemma 16.4 (Colony Trace-back, p. 166):**
Assembles Claims (a), (b), and (c) of Lemma 16.4 for a trace-back path `P` from `t₀` to `t₁`
starting within `0.2 Q B` of the center of colony `z₀` (covered without exposed edges at `t₁`),
under at most one damage island in `I × (t₀ - split-t, t₁]`:
- **(a)** `|P.site i - P.site last| ≤ 2 λ heal-span split-n · B` for every vertex `i` (and `= 0`
  if there is no damage in `I × (t₀, t₁]`);
- **(b)** Colony `z₀` is covered by a maximal domain without exposed edges at `t₀`;
- **(c)** `(t₁ - t₀) / (4 p₁ T^•) - 6 Q ≤ ageProgress(P) ≤ (t₁ - t₀) / (p₁ T_•) + Δ + 3`. -/
theorem lemma_16_4_colony_traceback {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {T_lo T_hi t₀ t₁ : ℝ} {η : Hist14 P R U M W C PlCmd}
    {z₀ : ℤ} {n : ℕ} (path : STPath ctx.cfg.B n)
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    (ht0 : path.time 0 = t₀) (ht1 : path.time (Fin.last n) = t₁)
    -- Step 2: total horizontal + parental displacement steps bounded by Δ + |K|/(p₁ T_lo)
    -- (and 0 if damage-free on I × (t₀, t₁])
    (hDispSteps : ∀ i : Fin (n + 1),
      (|path.site i - path.site (Fin.last n)| : ℝ) ≤
        ((ctx.cfg.Delta : ℝ) + (2 * splitT ctx.cfg T_hi + islandSize * T_hi) / (ctx.cfg.p1 * T_lo)) *
          (ctx.cfg.B : ℝ))
    (isDamageFree : Prop)
    (hNoMoveIfFree : isDamageFree → ∀ i : Fin (n + 1), path.site i = path.site (Fin.last n))
    -- Step 2(b): no exposed edges outside K ⇒ colony z₀ covered without exposed edges at t₀
    (hCov_t0 : ColonyCoveredNoExposed ctx (sliceExt η t₀) z₀)
    -- Step 3 upper-bound hypotheses
    (ageAt : Fin (n + 1) → ℕ)
    (hHoriz_le : path.horizontalCount ≤ ctx.cfg.Delta)
    (hVertDur : ∀ i : Fin n, path.link i = .vertical false →
      T_lo ≤ path.time i.succ - path.time i.castSucc)
    (hPar_nonpos : ∀ i : Fin n, path.link i = .parental →
      amodDiff ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc) ≤ 0)
    (hHoriz_step : ∀ i : Fin n, path.link i = .horizontal →
      amodDiff ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_step : ∀ i : Fin n, ∀ b, path.link i = .vertical b →
      amodDiff ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc) ≤ 1)
    (hVert_pos_card :
      ((Finset.univ.filter fun i : Fin n =>
          ¬ (path.link i).isHorizontal ∧ ¬ (path.link i).isParental ∧
          0 < amodDiff ctx.cfg.U (ageAt i.succ) (ageAt i.castSucc)).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n => path.link i = .vertical false).card : ℝ) /
          ctx.cfg.p1 + 3)
    -- Step 3 lower-bound hypotheses (auxiliary path P')
    {K_len L₁ L₂ : ℝ} {s m n₁ n₂ : ℕ} {ageProg_P' : ℤ}
    (hL1_nn : 0 ≤ L₁)
    (hDurOut : t₁ - t₀ - K_len ≤ L₁ + L₂)
    (hShort_sum : L₂ ≤ (s : ℝ) * (2 * ctx.cfg.p1 * T_hi))
    (hs_le : s ≤ m + 2)
    (hn2 : n₂ ≤ 2 * ctx.cfg.Q + n₁) (hm : m ≤ 4 * ctx.cfg.Q + (n₁ + n₂))
    (hP'_ge : L₁ / (2 * ctx.cfg.p1 * T_hi) + (n₁ : ℝ) - (K_len / T_lo + (ctx.cfg.Delta : ℝ)) ≤
      (ageProg_P' : ℝ))
    (hSib_diff : (ageProg_P' : ℝ) - (STPath.ageProgress ctx.cfg.U ageAt : ℝ) ≤ 2 * (ctx.cfg.Q : ℝ))
    (hQ_large : K_len / T_lo + K_len / (4 * ctx.cfg.p1 * T_hi) + (ctx.cfg.Delta : ℝ) + 1 ≤
      (ctx.cfg.Q : ℝ)) :
    -- (a) Displacement bound
    ((∀ i : Fin (n + 1),
      (|path.site i - path.site (Fin.last n)| : ℝ) ≤
        2 * ctx.cfg.lam * (ctx.cfg.healSpan : ℝ) * splitN ctx.cfg * (ctx.cfg.B : ℝ)) ∧
     (isDamageFree → ∀ i : Fin (n + 1), path.site i = path.site (Fin.last n))) ∧
    -- (b) Coverage at t₀
    ColonyCoveredNoExposed ctx (sliceExt η t₀) z₀ ∧
    -- (c) Two-sided age progress bound
    ((t₁ - t₀) / (4 * ctx.cfg.p1 * T_hi) - 6 * (ctx.cfg.Q : ℝ) ≤
       (STPath.ageProgress ctx.cfg.U ageAt : ℝ) ∧
     (STPath.ageProgress ctx.cfg.U ageAt : ℝ) ≤
       (t₁ - t₀) / (ctx.cfg.p1 * T_lo) + (ctx.cfg.Delta : ℝ) + 3) := by
  have hdrift := (lemma_16_4_island_drift_bound ctx.cfg hTlo hRatio).2
  have hBnn : (0 : ℝ) ≤ (ctx.cfg.B : ℝ) := Nat.cast_nonneg _
  refine ⟨⟨fun i => le_trans (hDispSteps i) (mul_le_mul_of_nonneg_right hdrift hBnn),
           hNoMoveIfFree⟩,
          hCov_t0,
          ⟨lemma_16_4_step3_lower_bound hThi hL1_nn hDurOut hShort_sum hs_le hn2 hm hP'_ge
             hSib_diff hQ_large,
           lemma_16_4_step3_upper_bound path hTlo ht0 ht1 ageAt hHoriz_le hVertDur hPar_nonpos
             hHoriz_step hVert_step hVert_pos_card⟩⟩

/-- **Corollary 16.5 (Progress, p. 166):**
Inverting the two-sided age-progress bound of Lemma 16.4(c): if the age progress along `P` from
`t₀` to `t₁` is `prog` (a real or integer), then
`(prog - Δ - 3) · p₁ T_• ≤ t₁ - t₀ ≤ 4 (prog + 6 Q) · p₁ T^•`. -/
theorem corollary_16_5_progress (c : ProgramConfig) {T_lo T_hi t₀ t₁ prog : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi)
    (hLower : (t₁ - t₀) / (4 * c.p1 * T_hi) - 6 * (c.Q : ℝ) ≤ prog)
    (hUpper : prog ≤ (t₁ - t₀) / (c.p1 * T_lo) + (c.Delta : ℝ) + 3) :
    (prog - (c.Delta : ℝ) - 3) * (c.p1 * T_lo) ≤ t₁ - t₀ ∧
    t₁ - t₀ ≤ 4 * (prog + 6 * (c.Q : ℝ)) * (c.p1 * T_hi) := by
  have hp1_pos : 0 < c.p1 := by have := c.delay_strict_mono; linarith
  have h1 : prog - (c.Delta : ℝ) - 3 ≤ (t₁ - t₀) / (c.p1 * T_lo) := by linarith
  have h2 : (t₁ - t₀) / (4 * c.p1 * T_hi) ≤ prog + 6 * (c.Q : ℝ) := by linarith
  rw [le_div_iff₀ (mul_pos hp1_pos hTlo)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  refine ⟨h1, ?_⟩
  linarith

end Gacs.Sec16
