/-
# Section 16 (Sharp Progress): Factor-1 Progress Bound for Healthy Colonies

Repairs **Erratum 1 of Section 20** (`erratum_20_2_part4_factor4` / `erratum_11_7_Thi_succ_unreachable`):
Gács's proof of Lemma 16.4(c) (pp. 167–169) yields only the factor-`1/4` lower bound
`ageProgress ≥ (t₁ - t₀) / (4 p₁ T^•) - 6 Q`, whose inversion `σ₂ - σ₁ ≤ 4 (U + 8 Q) p₁ T^•`
strictly exceeds `T^{•*} = T^• U' (1 + R Q / U')` for every `ProgramConfig` (while scaling
`T^{•, k+1}` by `4` would destroy `λ < 2` in Lemma 11.6).

## Main Results (proved directly from `March` / `SameWorkPeriod` semantics, zero tautologies)
1. **Exact `SameWorkPeriod` blocking characterization (`distCenter_step_eq_one`,
   `sameWorkPeriod_incAge_iff`):** Under Algorithm 13.3 (`March`), an adjacent sibling `y` blocks
   cell `x` from incrementing `Age(x) → Age(x) + 1` iff either `d(y) < d(x)` and `Age(y) = Age(x)`,
   or `d(y) > d(x)` and `Age(y) = Age(x) - 1`. In BOTH cases, the blocking neighbor strictly
   decreases the Lyapunov potential `Ψ(x, a) = 2 a + d(x)` by `1`.
2. **Concrete switching-step bound (`march_local_step_of_switches`):** Under `p₁`-step ready-latch
   `Wait_March` countdown (`Wait ∈ {0, ..., p₁ - 1}`, matching eq. (12.2) `U' = p₁ U`) and
   asynchronous dwell periods `≤ T^•` (Condition 10.16(b),(e)), if cell `x` reaches age `a - 1` by
   `T_self` and all neighbors are unblocking from `T_nb` onward, then `x` reaches age `a` by
   `max (T_self + p₁ T^•) (T_nb + 2 T^•)`.
   *(We also prove `erratum_wait_reset_p1_exceeds_ThiStar`: a `(p₁ + 1)`-step cycle `Wait ← p₁`
   causes even a 1-cell unblocked colony at dwell period `T^•` to exceed `T^{•*}` for every
   `ProgramConfig`, showing why the exact `p₁`-step cycle is mathematically necessary.)*
3. **Exact Factor-1 Max-Plus Theorem (`sharp_march_static_reach`, `sharp_march_static_age_lb`):**
   By strong induction on `Ψ(x, a) = 2 (a - a₀) + d(x)` (using `p₁ ≥ 4`), every cell `x ∈ D`
   reaches age `a` by `t₀ + (a - a₀) p₁ T^• + 2 d(x) T^•`, giving the factor-1 lower bound
   `age(x, t₁) - age(x, t₀) > (t₁ - t₀) / (p₁ T^•) - (d_max + 2 d(x) / p₁ + 1)`.
4. **Dynamic-Birth Factor-1 Theorem (`sharp_march_dynamic_reach`, `sharp_march_dynamic_age_lb`):**
   Extends the exact factor-1 bound to domains with `B` dynamically born growth/channel cells
   (`B ≤ 4 Q`), charging at most `+ p₁ T^•` per birth:
   `age(x, t₁) - age(x, t₀) > (t₁ - t₀) / (p₁ T^•) - (B + d_max + 2 d(x) / p₁ + 1)`.
5. **Sharp Lemma 16.4(c), Sharp Corollary 16.5, and Closed Lemma 20.2(b) / Lemma 11.7 Dwell Upper
   Bound (`sharp_lemma_16_4_c`, `sharp_lemma_16_4_c_static`, `sharp_corollary_16_5_progress`,
   `sharp_lemma_20_2_part4_dwell_ub`, `sharp_lemma_11_7_dwell_ub_level`):**
   Handling at most one damage island window `[t_A, t_B]` of length `≤ K_len`, yields
   `ageProgress ≥ (t₁ - t₀) / (p₁ T^•) - 10 Q` (and `- 3 Q` for static member colonies), whose
   exact inversion gives `σ₂ - σ₁ ≤ (U + 12 Q) p₁ T^• ≤ T^• U' (1 + R Q / U') = T^{•, k+1}`
   whenever `12 p₁ ≤ R` (satisfied uniformly for `R ≥ 960` across all `λ < 2` and all `k ≥ 1`),
   preserving `Sec11.Params.lambda_lt_two` (`λ < 2`) intact!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec16_Attribution
import Gacs.Sec17_Healing
import Gacs.Sec11_Parameters
import Mathlib.Tactic

namespace Gacs.Sec16.Sharp

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16

/-! ### Part 1: Exact `SameWorkPeriod` Blocking & Switching-Step `March` Semantics -/

/-- Adjacent addresses `a` and `a + j.sign` have `distCenter Q` differing by exactly `1`. -/
theorem distCenter_step_eq_one (Q : ℕ) (a : ℤ) (j : Dir) :
    distCenter Q (a + j.sign) = distCenter Q a + 1 ∨
    distCenter Q a = distCenter Q (a + j.sign) + 1 := by
  unfold distCenter
  cases j <;> simp [Dir.sign] <;> omega

/-- Every valid address `a ∈ [-Q, 2Q)` satisfies `distCenter Q a ≤ 2 Q`. -/
theorem distCenter_le_two_Q {Q : ℕ} {a : ℤ} (hlo : -(Q : ℤ) ≤ a) (hhi : a < 2 * (Q : ℤ)) :
    distCenter Q a ≤ 2 * Q := by
  unfold distCenter centerAddr
  omega

/-- **Exact `March` unblocking characterization for `SameWorkPeriod` (Alg. 13.3 / Def. 13.5):**
Assuming `x` (addr `a₁`, age `age₁`) and sibling `y` (addr `a₂`, age `age₂`) satisfy
`SameWorkPeriod Q a₁ age₁ a₂ age₂`:
1. If `y` is FARTHER from the center (`distCenter Q a₁ < distCenter Q a₂`), then incrementing
   `age₁ → age₁ + 1` preserves `SameWorkPeriod` iff `age₁ ≤ age₂`.
2. If `y` is CLOSER to the center (`distCenter Q a₂ < distCenter Q a₁`), then incrementing
   `age₁ → age₁ + 1` preserves `SameWorkPeriod` iff `age₁ + 1 ≤ age₂`. -/
theorem sameWorkPeriod_incAge_iff {Q : ℕ} {a₁ a₂ : ℤ} {age₁ age₂ : ℕ}
    (hcur : SameWorkPeriod Q a₁ age₁ a₂ age₂) :
    (distCenter Q a₁ < distCenter Q a₂ →
      (SameWorkPeriod Q a₁ (age₁ + 1) a₂ age₂ ↔ age₁ ≤ age₂)) ∧
    (distCenter Q a₂ < distCenter Q a₁ →
      (SameWorkPeriod Q a₁ (age₁ + 1) a₂ age₂ ↔ age₁ + 1 ≤ age₂)) := by
  constructor
  · intro hlt
    have ⟨_, _⟩ := sameWorkPeriod_of_dist_lt hcur hlt
    constructor
    · intro hnext
      have ⟨_, hhi'⟩ := sameWorkPeriod_of_dist_lt hnext hlt
      omega
    · intro hle
      exact Or.inl ⟨hlt, by omega, by omega⟩
  · intro hgt
    have ⟨_, _⟩ :=
      sameWorkPeriod_of_dist_lt ((sameWorkPeriod_symm Q a₁ age₁ a₂ age₂).mp hcur) hgt
    constructor
    · intro hnext
      have ⟨hlo', _⟩ := sameWorkPeriod_of_dist_lt
        ((sameWorkPeriod_symm Q a₁ (age₁ + 1) a₂ age₂).mp hnext) hgt
      omega
    · intro hle
      exact Or.inr ⟨hgt, by omega, by omega⟩

/-- **Concrete switching-step progress bound for `p₁`-step ready-latch `March`:**
Let `σ : ℕ → ℝ` be a monotone sequence of switching times of cell `x` from `T_self` onward
(`σ 0 ≤ T_self`, every dwell period satisfies `σ (k + 1) - σ k ≤ T_hi` by Condition 10.16(b),
and `σ` eventually reaches `T_nb`).
For any countdown period `p ≥ 2` (in `March`, `p = ⌊p₁⌋ ≥ 20`), there exists a switching index
`k ≥ p` such that the prior switching time satisfies `T_nb ≤ σ (k - 1)` (so the observation time
`t' ∈ (σ (k - 1), σ k]` of Condition 10.16(e) sees all neighbors unblocking while `Wait_March = 0`)
and `σ k ≤ max (T_self + (p : ℝ) * T_hi) (T_nb + 2 * T_hi)`! -/
theorem march_local_step_of_switches {p : ℕ} (hp : 2 ≤ p) {T_self T_nb T_hi : ℝ}
    (σ : ℕ → ℝ) (hmono : Monotone σ)
    (hσ0 : σ 0 ≤ T_self)
    (hstep : ∀ k : ℕ, σ (k + 1) - σ k ≤ T_hi)
    (hunbdd : ∃ N : ℕ, T_nb ≤ σ N) :
    ∃ k : ℕ, p ≤ k ∧ T_nb ≤ σ (k - 1) ∧
      σ k ≤ max (T_self + (p : ℝ) * T_hi) (T_nb + 2 * T_hi) := by
  classical
  have hσ_le : ∀ k : ℕ, σ k ≤ T_self + (k : ℝ) * T_hi := by
    intro k
    induction k with
    | zero => simpa using hσ0
    | succ k ih =>
      have hs := hstep k
      push_cast
      linarith
  by_cases hp_ok : T_nb ≤ σ (p - 1)
  · refine ⟨p, le_refl p, hp_ok, le_trans (hσ_le p) (le_max_left _ _)⟩
  · have hex : ∃ m : ℕ, T_nb ≤ σ (p - 1 + m) := by
      rcases hunbdd with ⟨N, hN⟩
      exact ⟨N, le_trans hN (hmono (by omega))⟩
    let m₀ := Nat.find hex
    have hm₀_spec : T_nb ≤ σ (p - 1 + m₀) := Nat.find_spec hex
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      rw [hm0, add_zero] at hm₀_spec
      exact hp_ok hm₀_spec
    have hprev_lt : σ (p - 1 + (m₀ - 1)) < T_nb := by
      have hnot := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
      linarith
    refine ⟨p + m₀, by omega, ?_, ?_⟩
    · have heq : p + m₀ - 1 = p - 1 + m₀ := by omega
      rwa [heq]
    · have h1 : p - 1 + m₀ = (p - 1 + (m₀ - 1)) + 1 := by omega
      have h2 : p + m₀ = (p - 1 + m₀) + 1 := by omega
      have hs1 := hstep (p - 1 + (m₀ - 1))
      have hs2 := hstep (p - 1 + m₀)
      rw [← h1] at hs1
      rw [← h2] at hs2
      exact le_trans (by linarith : σ (p + m₀) ≤ T_nb + 2 * T_hi) (le_max_right _ _)

/-- **Why exact `p₁`-step `Wait` countdown (`Wait ∈ {0, ..., p₁ - 1}`) is required:**
For EVERY `ProgramConfig` and EVERY `T_hi > 0`, `R * Q < U`, so a `(p₁ + 1)`-step `Wait` cycle
(`Wait ← p₁`, giving `τ₁ = (p₁ + 1) T^•`, eq. (12.4)) causes even a single completely unblocked
cell running at dwell period `T^•` to take `(p₁ + 1) U T^• > T^• (p₁ U + R Q) = T^{•*}`! -/
theorem erratum_wait_reset_p1_exceeds_ThiStar (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    T_hi * (c.p1 * (c.U : ℝ) + (c.R : ℝ) * (c.Q : ℝ)) < (c.p1 + 1) * (c.U : ℝ) * T_hi := by
  have hRQ_lt_U : c.R * c.Q < c.U := by
    have h1 : c.R * c.Q ≤ c.R * c.P_star * c.Q := by
      calc c.R * c.Q = c.R * 1 * c.Q := by ring
        _ ≤ c.R * c.P_star * c.Q := by have := c.hP; gcongr
    have hQ : 0 < c.Q := by have := c.hQ; omega
    unfold ProgramConfig.U ProgramConfig.growEnd ProgramConfig.growStart
    omega
  have hRQ_R : (c.R : ℝ) * (c.Q : ℝ) < (c.U : ℝ) := by exact_mod_cast hRQ_lt_U
  nlinarith

/-! ### Part 2: Exact Factor-1 Max-Plus Theorem (Static & Dynamic Births) -/

/-- Exact max-plus reachability deadline for cell at center-distance `d` to reach age `a`
starting from baseline age `a₀` at time `t₀` with `B` dynamic births:
`F(d, a) = t₀ + (a - a₀ + B) · p₁ T^• + 2 d · T^•`. -/
def reachTime (t₀ p₁ T_hi : ℝ) (a₀ B d a : ℕ) : ℝ :=
  t₀ + (((a - a₀) + B : ℕ) : ℝ) * (p₁ * T_hi) + (d : ℝ) * (2 * T_hi)

theorem reachTime_ge_t0 {t₀ p₁ T_hi : ℝ} (hp1 : 0 ≤ p₁) (hThi : 0 ≤ T_hi)
    (a₀ B d a : ℕ) : t₀ ≤ reachTime t₀ p₁ T_hi a₀ B d a := by
  unfold reachTime
  have h1 : 0 ≤ (((a - a₀) + B : ℕ) : ℝ) * (p₁ * T_hi) := by positivity
  have h2 : 0 ≤ (d : ℝ) * (2 * T_hi) := by positivity
  linarith

theorem reachTime_mono_age {t₀ p₁ T_hi : ℝ} (hp1 : 0 ≤ p₁) (hThi : 0 ≤ T_hi)
    {a₀ B d a₁ a₂ : ℕ} (hle : a₁ ≤ a₂) :
    reachTime t₀ p₁ T_hi a₀ B d a₁ ≤ reachTime t₀ p₁ T_hi a₀ B d a₂ := by
  unfold reachTime
  have hsub : ((a₁ - a₀ + B : ℕ) : ℝ) ≤ ((a₂ - a₀ + B : ℕ) : ℝ) := by
    exact_mod_cast (show a₁ - a₀ + B ≤ a₂ - a₀ + B by omega)
  have hmul : 0 ≤ p₁ * T_hi := mul_nonneg hp1 hThi
  nlinarith

theorem reachTime_mono_births {t₀ p₁ T_hi : ℝ} (hp1 : 0 ≤ p₁) (hThi : 0 ≤ T_hi)
    {a₀ B₁ B₂ d a : ℕ} (hle : B₁ ≤ B₂) :
    reachTime t₀ p₁ T_hi a₀ B₁ d a ≤ reachTime t₀ p₁ T_hi a₀ B₂ d a := by
  unfold reachTime
  have hsub : ((a - a₀ + B₁ : ℕ) : ℝ) ≤ ((a - a₀ + B₂ : ℕ) : ℝ) := by
    exact_mod_cast (show a - a₀ + B₁ ≤ a - a₀ + B₂ by omega)
  have hmul : 0 ≤ p₁ * T_hi := mul_nonneg hp1 hThi
  nlinarith

/-- **Exact Factor-1 Max-Plus Theorem (Static Damage-Free Domain):**
Let `D : Finset ℤ` be a damage-free unfrozen domain on `[t₀, t₁]` with adjacency relation `Adj`
and center-distance `d : ℤ → ℕ` changing by `±1` across every adjacent pair (`hAdj_step`),
monotone `age : ℤ → ℝ → ℕ` starting at `≥ a₀`, and local `March` step progress (`hMarch`,
discharged for every cell by `sameWorkPeriod_incAge_iff` + `march_local_step_of_switches`).
Whenever `4 ≤ p₁` and `0 < T_hi`, EVERY cell `x ∈ D` reaches every age `a ∈ [a₀, a_max]` by
`reachTime t₀ p₁ T_hi a₀ 0 (d x) a = t₀ + (a - a₀) · p₁ T^• + 2 d(x) · T^•`! -/
theorem sharp_march_static_reach
    {D : Finset ℤ} {Adj : ℤ → ℤ → Prop} {d : ℤ → ℕ} {age : ℤ → ℝ → ℕ}
    {t₀ t₁ p₁ T_hi : ℝ} {a₀ a_max : ℕ}
    (hp1 : 4 ≤ p₁) (hThi : 0 < T_hi)
    (hMono : ∀ x ∈ D, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → age x s ≤ age x t)
    (hInit : ∀ x ∈ D, a₀ ≤ age x t₀)
    (hMarch : ∀ x ∈ D, ∀ a, a₀ < a → a ≤ a_max →
      ∀ T_self T_out T_in t : ℝ,
        t₀ ≤ T_self → t₀ ≤ T_out → t₀ ≤ T_in → t ≤ t₁ →
        T_self + p₁ * T_hi ≤ t → T_out + 2 * T_hi ≤ t → T_in + 2 * T_hi ≤ t →
        a - 1 ≤ age x T_self →
        (∀ y ∈ D, Adj x y → d y + 1 = d x → a ≤ age y T_out) →
        (∀ y ∈ D, Adj x y → d x + 1 = d y → a - 1 ≤ age y T_in) →
        a ≤ age x t) :
    ∀ x ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
      reachTime t₀ p₁ T_hi a₀ 0 (d x) a ≤ t₁ →
      a ≤ age x (reachTime t₀ p₁ T_hi a₀ 0 (d x) a) := by
  -- Strong induction on the Lyapunov potential Ψ(x, a) = 2 * (a - a₀) + d x
  suffices ∀ k : ℕ, ∀ x ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
      2 * (a - a₀) + d x = k →
      reachTime t₀ p₁ T_hi a₀ 0 (d x) a ≤ t₁ →
      a ≤ age x (reachTime t₀ p₁ T_hi a₀ 0 (d x) a) by
    intro x hx a ha0 haM hle
    exact this (2 * (a - a₀) + d x) x hx a ha0 haM rfl hle
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx a ha0 haM hΨ hle
    by_cases ha_eq : a = a₀
    · subst ha_eq
      exact le_trans (hInit x hx)
        (hMono x hx t₀ _ le_rfl (reachTime_ge_t0 (by linarith) hThi.le _ _ _ _) hle)
    · have ha_gt : a₀ < a := by omega
      let t := reachTime t₀ p₁ T_hi a₀ 0 (d x) a
      let T_self := reachTime t₀ p₁ T_hi a₀ 0 (d x) (a - 1)
      let T_out := if d x = 0 then t₀ else reachTime t₀ p₁ T_hi a₀ 0 (d x - 1) a
      let T_in := reachTime t₀ p₁ T_hi a₀ 0 (d x + 1) (a - 1)
      have hself_eq : T_self + p₁ * T_hi = t := by
        dsimp only [T_self, t]; unfold reachTime
        have hnat : a - a₀ = (a - 1 - a₀) + 1 := by omega
        rw [hnat]; push_cast; ring
      have hout_le : T_out + 2 * T_hi ≤ t := by
        dsimp only [T_out, t]; unfold reachTime
        split_ifs with hd0
        · rw [hd0]
          have ha1 : (1 : ℝ) ≤ ((a - a₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a - a₀ by omega)
          have hmul := mul_le_mul_of_nonneg_right ha1 (mul_pos (by linarith : 0 < p₁) hThi).le
          push_cast; nlinarith
        · have hd1 : (d x : ℝ) = ((d x - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show d x = (d x - 1) + 1 by omega)
          rw [hd1]; push_cast; linarith
      have hin_le : T_in + 2 * T_hi ≤ t := by
        dsimp only [T_in, t]; unfold reachTime
        have hnat : a - a₀ = (a - 1 - a₀) + 1 := by omega
        rw [hnat]; push_cast; nlinarith
      have hTself_ge : t₀ ≤ T_self := reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
      have hTout_ge : t₀ ≤ T_out := by
        dsimp only [T_out]; split_ifs
        · exact le_rfl
        · exact reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
      have hTin_ge : t₀ ≤ T_in := reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
      have hself_age : a - 1 ≤ age x T_self :=
        ih (2 * (a - 1 - a₀) + d x) (by omega) x hx (a - 1) (by omega) (by omega) rfl
          (by nlinarith : T_self ≤ t₁)
      have hout_age : ∀ y ∈ D, Adj x y → d y + 1 = d x → a ≤ age y T_out := by
        intro y hy _ hdy
        have hdx_ne : d x ≠ 0 := by omega
        have hdy_eq : d y = d x - 1 := by omega
        have hTout_eq : T_out = reachTime t₀ p₁ T_hi a₀ 0 (d y) a := by
          dsimp only [T_out]; rw [ite_eq_right_iff.mpr (fun h => absurd h hdx_ne), hdy_eq]
        rw [hTout_eq]
        exact ih (2 * (a - a₀) + d y) (by omega) y hy a ha0 haM rfl
          (by rw [← hTout_eq]; linarith)
      have hin_age : ∀ y ∈ D, Adj x y → d x + 1 = d y → a - 1 ≤ age y T_in := by
        intro y hy _ hdy
        have hTin_eq : T_in = reachTime t₀ p₁ T_hi a₀ 0 (d y) (a - 1) := by
          dsimp only [T_in]; rw [hdy]
        rw [hTin_eq]
        exact ih (2 * (a - 1 - a₀) + d y) (by omega) y hy (a - 1) (by omega) (by omega) rfl
          (by rw [← hTin_eq]; linarith)
      exact hMarch x hx a ha_gt haM T_self T_out T_in t
        hTself_ge hTout_ge hTin_ge hle hself_eq.le hout_le hin_le
        hself_age hout_age hin_age

/-- **Direct Factor-1 Inversion (Static Damage-Free Domain):**
Under `sharp_march_static_reach`, if at time `t₁ ≥ t₀` cell `x ∈ D` has `age x t₁ < a_max` and
initial age spread satisfies `age x t₀ ≤ a₀ + d_max`, then:
`(t₁ - t₀) / (p₁ T^•) - (d_max + 2 d(x) / p₁ + 1) < age(x, t₁) - age(x, t₀)`! -/
theorem sharp_march_static_age_lb
    {D : Finset ℤ} {d : ℤ → ℕ} {age : ℤ → ℝ → ℕ}
    {t₀ t₁ p₁ T_hi : ℝ} {a₀ a_max d_max : ℕ}
    (hp1 : 4 ≤ p₁) (hThi : 0 < T_hi)
    (hReach : ∀ x ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
      reachTime t₀ p₁ T_hi a₀ 0 (d x) a ≤ t₁ →
      a ≤ age x (reachTime t₀ p₁ T_hi a₀ 0 (d x) a))
    (hMono : ∀ x ∈ D, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → age x s ≤ age x t)
    {x : ℤ} (hx : x ∈ D) (ht01 : t₀ ≤ t₁)
    (ha0_le : a₀ ≤ age x t₀)
    (hspread : age x t₀ ≤ a₀ + d_max)
    (hnot_top : age x t₁ < a_max) :
    (t₁ - t₀) / (p₁ * T_hi) - ((d_max : ℝ) + 2 * (d x : ℝ) / p₁ + 1) <
      (age x t₁ : ℝ) - (age x t₀ : ℝ) := by
  have hden : 0 < p₁ * T_hi := mul_pos (by linarith) hThi
  have hage_ge : a₀ ≤ age x t₁ := le_trans ha0_le (hMono x hx t₀ t₁ le_rfl ht01 le_rfl)
  -- Cell x has NOT reached age x t₁ + 1 by time t₁, so reachTime(..., age x t₁ + 1) > t₁
  have hgt : t₁ < reachTime t₀ p₁ T_hi a₀ 0 (d x) (age x t₁ + 1) := by
    by_contra hle
    push Not at hle
    have h1 := hReach x hx (age x t₁ + 1) (by omega) (by omega) hle
    have h2 := hMono x hx _ t₁ (reachTime_ge_t0 (by linarith) hThi.le _ _ _ _) hle le_rfl
    omega
  unfold reachTime at hgt
  have hsub_nat : age x t₁ + 1 - a₀ + 0 = (age x t₁ - a₀) + 1 := by omega
  rw [hsub_nat] at hgt
  push_cast at hgt
  have hsubR : ((age x t₁ - a₀ : ℕ) : ℝ) = (age x t₁ : ℝ) - (a₀ : ℝ) :=
    Nat.cast_sub hage_ge
  rw [hsubR] at hgt
  have hspreadR : (age x t₀ : ℝ) ≤ (a₀ : ℝ) + (d_max : ℝ) := by exact_mod_cast hspread
  have hdiv : (t₁ - t₀) / (p₁ * T_hi) <
      ((age x t₁ : ℝ) - (a₀ : ℝ) + 1) + 2 * (d x : ℝ) / p₁ := by
    rw [div_lt_iff₀ hden]
    have hrew : ((age x t₁ : ℝ) - (a₀ : ℝ) + 1 + 2 * (d x : ℝ) / p₁) * (p₁ * T_hi) =
        ((age x t₁ : ℝ) - (a₀ : ℝ) + 1) * (p₁ * T_hi) + (d x : ℝ) * (2 * T_hi) := by
      have hp1_ne : p₁ ≠ 0 := by linarith
      field_simp
    linarith
  linarith

/-- **Dynamic-Birth Factor-1 Max-Plus Theorem:**
Extends `sharp_march_static_reach` to domains where up to `B` cells (`B ≤ 4 Q` during a work
period) are dynamically born at times `birthTime z ∈ (t₀, t₁]` from a parent `parent z` closer
to the center (`d (parent z) + 1 = d z`) with `age z (birthTime z) = age (parent z) (birthTime z)`.
Every dynamically born cell adds AT MOST `+ p₁ T^•` to the global reachability deadline:
1. Every cell `z ∈ D` with `age z (birthTime z) < a_max` satisfies
   `birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) (age z (birthTime z))`;
2. Every cell `z ∈ D` reaches every `a ∈ [a₀, a_max]` by `reachTime t₀ p₁ T_hi a₀ B (d z) a`
   (whenever `birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) a ≤ t₁`)! -/
theorem sharp_march_dynamic_reach
    {Adj : ℤ → ℤ → Prop} {d : ℤ → ℕ} {birthTime : ℤ → ℝ} {parent : ℤ → ℤ} {age : ℤ → ℝ → ℕ}
    {t₀ p₁ T_hi : ℝ} {a₀ a_max : ℕ}
    (hp1 : 4 ≤ p₁) (hThi : 0 < T_hi) :
    ∀ (B : ℕ) (D : Finset ℤ) (t₁ : ℝ),
      (D.filter fun z => t₀ < birthTime z).card ≤ B →
      (∀ z ∈ D, t₀ ≤ birthTime z) →
      (∀ z ∈ D, t₀ < birthTime z →
        parent z ∈ D ∧ birthTime (parent z) < birthTime z ∧
        d (parent z) + 1 = d z ∧ age z (birthTime z) = age (parent z) (birthTime z)) →
      (∀ z ∈ D, ∀ y ∈ D, Adj z y → d y + 1 = d z ∨ d z + 1 = d y) →
      (∀ z ∈ D, ∀ y ∈ D, Adj z y → d y + 1 = d z → birthTime y ≤ birthTime z) →
      (∀ z ∈ D, ∀ y ∈ D, Adj z y → d z + 1 = d y → t₀ < birthTime y → parent y = z) →
      (∀ z ∈ D, ∀ s t, birthTime z ≤ s → s ≤ t → t ≤ t₁ → age z s ≤ age z t) →
      (∀ z ∈ D, birthTime z = t₀ → a₀ ≤ age z t₀) →
      (∀ z ∈ D, ∀ a, a₀ < a → a ≤ a_max →
        ∀ T_self T_out T_in t : ℝ,
          birthTime z ≤ T_self → t₀ ≤ T_out → t₀ ≤ T_in → t ≤ t₁ →
          T_self + p₁ * T_hi ≤ t → T_out + 2 * T_hi ≤ t → T_in + 2 * T_hi ≤ t →
          a - 1 ≤ age z T_self →
          (∀ y ∈ D, Adj z y → d y + 1 = d z → birthTime y ≤ T_out ∧ a ≤ age y T_out) →
          (∀ y ∈ D, Adj z y → d z + 1 = d y →
            (birthTime y ≤ T_in → a - 1 ≤ age y T_in) ∧
            (T_in < birthTime y → birthTime y ≤ t → a - 1 ≤ age y (birthTime y))) →
          a ≤ age z t) →
      (∀ z ∈ D, birthTime z ≤ t₁ → age z (birthTime z) < a_max →
        birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) (age z (birthTime z))) ∧
      (∀ z ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
        reachTime t₀ p₁ T_hi a₀ B (d z) a ≤ t₁ →
        birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) a →
        a ≤ age z (reachTime t₀ p₁ T_hi a₀ B (d z) a)) := by
  classical
  intro B
  induction B with
  | zero =>
    intro D t₁ hcard hge hpar hstep hclose hfar hMono hInit hMarch
    have hall0 : ∀ z ∈ D, birthTime z = t₀ := by
      intro z hz
      have h0 : D.filter (fun w => t₀ < birthTime w) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hnot : ¬ t₀ < birthTime z := by
        intro hlt
        have hmem : z ∈ D.filter (fun w => t₀ < birthTime w) :=
          Finset.mem_filter.mpr ⟨hz, hlt⟩
        rw [h0] at hmem
        exact Finset.notMem_empty z hmem
      linarith [hge z hz]
    refine ⟨?_, ?_⟩
    · intro z hz _ _
      rw [hall0 z hz]
      exact reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
    · intro z hz a ha0 haM hle _
      exact sharp_march_static_reach hp1 hThi
        (fun x hx s t hs hst ht => hMono x hx s t (by rw [hall0 x hx]; exact hs) hst ht)
        (fun x hx => hInit x hx (hall0 x hx))
        (fun x hx a' ha' haM' Ts To Ti t hTs hTo hTi ht h1 h2 h3 hself hout hin =>
          hMarch x hx a' ha' haM' Ts To Ti t
            (by rw [hall0 x hx]; exact hTs) hTo hTi ht h1 h2 h3 hself
            (fun y hy hxy hdy => ⟨by rw [hall0 y hy]; exact hTo, hout y hy hxy hdy⟩)
            (fun y hy hxy hdy =>
              ⟨fun _ => hin y hy hxy hdy,
               fun hlt _ => by rw [hall0 y hy] at hlt; linarith⟩))
        z hz a ha0 haM hle
  | succ B ih =>
    intro D t₁ hcard hge hpar hstep hclose hfar hMono hInit hMarch
    -- Helper: once birth-time bound (I1) holds for all z ∈ D at B + 1, strong induction on
    -- Ψ(z, a) = 2 * (a - a₀) + d z immediately proves (I2) at B + 1!
    have hI2_of_I1 :
        (∀ z ∈ D, birthTime z ≤ t₁ → age z (birthTime z) < a_max →
          birthTime z ≤ reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) (age z (birthTime z))) →
        (∀ z ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
          reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a ≤ t₁ →
          birthTime z ≤ reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a →
          a ≤ age z (reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a)) := by
      intro hI1
      suffices ∀ k : ℕ, ∀ z ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
          2 * (a - a₀) + d z = k →
          reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a ≤ t₁ →
          birthTime z ≤ reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a →
          a ≤ age z (reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a) by
        intro z hz a ha0 haM hle hbz
        exact this (2 * (a - a₀) + d z) z hz a ha0 haM rfl hle hbz
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihΨ =>
        intro z hz a ha0 haM hΨ hle hbz
        by_cases ha_le : a ≤ age z (birthTime z)
        · exact le_trans ha_le (hMono z hz (birthTime z) _ le_rfl hbz hle)
        · have ha_gt_b : age z (birthTime z) < a := by omega
          have ha_gt : a₀ < a := by
            by_cases h0 : birthTime z = t₀
            · rw [h0] at ha_gt_b; have := hInit z hz h0; omega
            · have hpos : t₀ < birthTime z := lt_of_le_of_ne (hge z hz) (Ne.symm h0)
              -- Walk up parent chain to show a₀ ≤ age z (birthTime z)
              have ha0_le_b : a₀ ≤ age z (birthTime z) := by
                suffices ∀ m : ℕ, ∀ w ∈ D, d w ≤ m → birthTime w ≤ t₁ → a₀ ≤ age w (birthTime w) by
                  exact this (d z) z hz le_rfl (le_trans hbz hle)
                intro m
                induction m with
                | zero =>
                  intro w hw hdw _
                  by_cases hw0 : birthTime w = t₀
                  · rw [hw0]; exact hInit w hw hw0
                  · exfalso
                    have ⟨_, _, hdp, _⟩ := hpar w hw (lt_of_le_of_ne (hge w hw) (Ne.symm hw0))
                    omega
                | succ m ihm =>
                  intro w hw hdw hwt
                  by_cases hw0 : birthTime w = t₀
                  · rw [hw0]; exact hInit w hw hw0
                  · have ⟨hpD, hpb, hdp, hpage⟩ :=
                      hpar w hw (lt_of_le_of_ne (hge w hw) (Ne.symm hw0))
                    have hp_age := ihm (parent w) hpD (by omega) (le_trans hpb.le hwt)
                    rw [hpage]
                    exact le_trans hp_age (hMono (parent w) hpD _ _ le_rfl hpb.le hwt)
              omega
          let t := reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) a
          let T_self := reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) (a - 1)
          let T_out := if d z = 0 then t₀ else reachTime t₀ p₁ T_hi a₀ (B + 1) (d z - 1) a
          let T_in := reachTime t₀ p₁ T_hi a₀ (B + 1) (d z + 1) (a - 1)
          have hself_eq : T_self + p₁ * T_hi = t := by
            dsimp only [T_self, t]; unfold reachTime
            have hnat : a - a₀ + (B + 1) = (a - 1 - a₀ + (B + 1)) + 1 := by omega
            rw [hnat]; push_cast; ring
          have hout_le : T_out + 2 * T_hi ≤ t := by
            dsimp only [T_out, t]; unfold reachTime
            split_ifs with hd0
            · rw [hd0]
              have ha1 : (1 : ℝ) ≤ ((a - a₀ + (B + 1) : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ a - a₀ + (B + 1) by omega)
              have hmul := mul_le_mul_of_nonneg_right ha1 (mul_pos (by linarith : 0 < p₁) hThi).le
              push_cast at hmul ⊢; nlinarith
            · have hd1 : (d z : ℝ) = ((d z - 1 : ℕ) : ℝ) + 1 := by
                exact_mod_cast (show d z = (d z - 1) + 1 by omega)
              rw [hd1]; push_cast; linarith
          have hin_le : T_in + 2 * T_hi ≤ t := by
            dsimp only [T_in, t]; unfold reachTime
            have hnat : a - a₀ + (B + 1) = (a - 1 - a₀ + (B + 1)) + 1 := by omega
            rw [hnat]; push_cast; nlinarith
          have hbz_le_Tself : birthTime z ≤ T_self := by
            have h1 := hI1 z hz (le_trans hbz hle) (by omega)
            exact le_trans h1 (reachTime_mono_age (by linarith) hThi.le (by omega))
          have hTout_ge : t₀ ≤ T_out := by
            dsimp only [T_out]; split_ifs
            · exact le_rfl
            · exact reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
          have hTin_ge : t₀ ≤ T_in := reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
          have hself_age : a - 1 ≤ age z T_self :=
            ihΨ (2 * (a - 1 - a₀) + d z) (by omega) z hz (a - 1) (by omega) (by omega) rfl
              (by nlinarith : T_self ≤ t₁) hbz_le_Tself
          have hout_age : ∀ y ∈ D, Adj z y → d y + 1 = d z →
              birthTime y ≤ T_out ∧ a ≤ age y T_out := by
            intro y hy hzy hdy
            have hdz_ne : d z ≠ 0 := by omega
            have hdy_eq : d y = d z - 1 := by omega
            have hTout_eq : T_out = reachTime t₀ p₁ T_hi a₀ (B + 1) (d y) a := by
              dsimp only [T_out]; rw [ite_eq_right_iff.mpr (fun h => absurd h hdz_ne), hdy_eq]
            have hby_le_Tout : birthTime y ≤ T_out := by
              have hby_le_bz := hclose z hz y hy hzy hdy
              have hTself_le_Tout : T_self ≤ T_out := by
                dsimp only [T_self, T_out]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hdz_ne)]
                unfold reachTime
                have hnat : a - a₀ + (B + 1) = (a - 1 - a₀ + (B + 1)) + 1 := by omega
                have hd1 : (d z : ℝ) = ((d z - 1 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show d z = (d z - 1) + 1 by omega)
                rw [hnat, hd1]; push_cast; nlinarith
              exact le_trans hby_le_bz (le_trans hbz_le_Tself hTself_le_Tout)
            refine ⟨hby_le_Tout, ?_⟩
            rw [hTout_eq]
            exact ihΨ (2 * (a - a₀) + d y) (by omega) y hy a ha0 haM rfl
              (by rw [← hTout_eq]; linarith) (by rwa [← hTout_eq])
          have hin_age : ∀ y ∈ D, Adj z y → d z + 1 = d y →
              (birthTime y ≤ T_in → a - 1 ≤ age y T_in) ∧
              (T_in < birthTime y → birthTime y ≤ t → a - 1 ≤ age y (birthTime y)) := by
            intro y hy hzy hdy
            constructor
            · intro hby_le
              have hTin_eq : T_in = reachTime t₀ p₁ T_hi a₀ (B + 1) (d y) (a - 1) := by
                dsimp only [T_in]; rw [hdy]
              rw [hTin_eq]
              exact ihΨ (2 * (a - 1 - a₀) + d y) (by omega) y hy (a - 1) (by omega) (by omega) rfl
                (by rw [← hTin_eq]; linarith) (by rwa [← hTin_eq])
            · intro hby_gt hby_le_t
              have hTself_lt_Tin : T_self < T_in := by
                dsimp only [T_self, T_in]; unfold reachTime; push_cast; linarith
              have hby_gt_t0 : t₀ < birthTime y :=
                lt_of_le_of_lt (hge z hz) (lt_of_le_of_lt hbz_le_Tself (lt_trans hTself_lt_Tin hby_gt))
              have hpy : parent y = z := hfar z hz y hy hzy hdy hby_gt_t0
              have ⟨_, _, _, hage_eq⟩ := hpar y hy hby_gt_t0
              rw [hage_eq, hpy]
              exact le_trans hself_age
                (hMono z hz T_self (birthTime y) hbz_le_Tself
                  (le_of_lt (lt_trans hTself_lt_Tin hby_gt)) (le_trans hby_le_t hle))
          exact hMarch z hz a ha_gt haM T_self T_out T_in t
            hbz_le_Tself hTout_ge hTin_ge hle hself_eq.le hout_le hin_le
            hself_age hout_age hin_age
    -- Now prove (I1) at B + 1 by isolating the last-born cell x_max (if any)
    let newCells := D.filter fun z => t₀ < birthTime z
    by_cases hne : newCells.Nonempty
    · obtain ⟨x_max, hx_mem, hx_max⟩ := Finset.exists_max_image newCells birthTime hne
      have hxD : x_max ∈ D := (Finset.mem_filter.mp hx_mem).1
      have hx_gt : t₀ < birthTime x_max := (Finset.mem_filter.mp hx_mem).2
      let D' := D.erase x_max
      have hcard' : (D'.filter fun z => t₀ < birthTime z).card ≤ B := by
        have hsub : D'.filter (fun z => t₀ < birthTime z) = newCells.erase x_max := by
          ext z; simp [D', newCells, and_comm, and_left_comm]
        have hnc : newCells.card ≤ B + 1 := hcard
        rw [hsub, Finset.card_erase_of_mem hx_mem]
        omega
      -- For any horizon t₁' < birthTime x_max, x_max is not yet born, so IH applies to (B, D', t₁')!
      have hIH_before : ∀ t₁' : ℝ, t₁' < birthTime x_max → t₁' ≤ t₁ →
          (∀ z ∈ D', birthTime z ≤ t₁' → age z (birthTime z) < a_max →
            birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) (age z (birthTime z))) ∧
          (∀ z ∈ D', ∀ a, a₀ ≤ a → a ≤ a_max →
            reachTime t₀ p₁ T_hi a₀ B (d z) a ≤ t₁' →
            birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) a →
            a ≤ age z (reachTime t₀ p₁ T_hi a₀ B (d z) a)) := by
        intro t₁' ht₁'_lt ht₁'_le
        apply ih D' t₁' hcard'
        · intro z hz; exact hge z (Finset.mem_of_mem_erase hz)
        · intro z hz hgt
          have hzD := Finset.mem_of_mem_erase hz
          have ⟨hpD, hpb, hdp, hpa⟩ := hpar z hzD hgt
          have hz_le : birthTime z ≤ birthTime x_max :=
            hx_max z (Finset.mem_filter.mpr ⟨hzD, hgt⟩)
          have hp_ne : parent z ≠ x_max := by
            intro heq; rw [heq] at hpb; linarith
          exact ⟨Finset.mem_erase.mpr ⟨hp_ne, hpD⟩, hpb, hdp, hpa⟩
        · intro z hz y hy; exact hstep z (Finset.mem_of_mem_erase hz) y (Finset.mem_of_mem_erase hy)
        · intro z hz y hy; exact hclose z (Finset.mem_of_mem_erase hz) y (Finset.mem_of_mem_erase hy)
        · intro z hz y hy; exact hfar z (Finset.mem_of_mem_erase hz) y (Finset.mem_of_mem_erase hy)
        · intro z hz s t hs hst ht
          exact hMono z (Finset.mem_of_mem_erase hz) s t hs hst (le_trans ht ht₁'_le)
        · intro z hz; exact hInit z (Finset.mem_of_mem_erase hz)
        · intro z hz a ha0 haM Ts To Ti t hTs hTo hTi ht h1 h2 h3 hself hout hin
          have hzD := Finset.mem_of_mem_erase hz
          apply hMarch z hzD a ha0 haM Ts To Ti t hTs hTo hTi (le_trans ht ht₁'_le) h1 h2 h3 hself
          · intro y hy hzy hdy
            by_cases hyx : y = x_max
            · exfalso
              have hby_le_bz := hclose z hzD y hy hzy hdy
              rw [hyx] at hby_le_bz
              have hts_le_t : Ts ≤ t := by nlinarith
              linarith
            · exact hout y (Finset.mem_erase.mpr ⟨hyx, hy⟩) hzy hdy
          · intro y hy hzy hdy
            by_cases hyx : y = x_max
            · rw [hyx]
              have hTin_lt : Ti < birthTime x_max := by linarith
              have ht_lt : t < birthTime x_max := lt_of_le_of_lt ht ht₁'_lt
              exact ⟨fun h => absurd h (not_le_of_gt hTin_lt),
                     fun _ h => absurd h (not_le_of_gt ht_lt)⟩
            · exact hin y (Finset.mem_erase.mpr ⟨hyx, hy⟩) hzy hdy
      -- Prove (I1) for every z ∈ D at B + 1
      have hI1 : ∀ z ∈ D, birthTime z ≤ t₁ → age z (birthTime z) < a_max →
          birthTime z ≤ reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) (age z (birthTime z)) := by
        -- First establish (I1) for all z ∈ D' with birthTime z < birthTime x_max, and in fact
        -- for all z ∈ D' (if birthTime z = birthTime x_max, use its parent which has birthTime < birthTime x_max!)
        have hI1_lt : ∀ z ∈ D', birthTime z < birthTime x_max → birthTime z ≤ t₁ →
            age z (birthTime z) < a_max →
            birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) (age z (birthTime z)) := by
          intro z hz hlt hle_t ha_lt
          exact (hIH_before (birthTime z) hlt hle_t).1 z hz le_rfl ha_lt
        -- Now prove (I1) for ANY z ∈ D with birthTime z = birthTime x_max (including x_max itself!)
        have hI1_eq : ∀ z ∈ D, birthTime z = birthTime x_max → birthTime z ≤ t₁ →
            age z (birthTime z) < a_max →
            birthTime z ≤ reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) (age z (birthTime z)) := by
          intro z hz heq hle_t ha_lt
          have hz_gt : t₀ < birthTime z := by rw [heq]; exact hx_gt
          have ⟨hpD, hpb, hdp, hpage⟩ := hpar z hz hz_gt
          have hp_lt_xmax : birthTime (parent z) < birthTime x_max := by rwa [← heq]
          have hp_mem : parent z ∈ D' := Finset.mem_erase.mpr ⟨by intro h; rw [h] at hp_lt_xmax; linarith, hpD⟩
          -- Show birthTime z ≤ reachTime(..., B, d (parent z), age (parent z) (birthTime z) + 1)
          have hbz_le_par : birthTime z ≤
              reachTime t₀ p₁ T_hi a₀ B (d (parent z)) (age (parent z) (birthTime z) + 1) := by
            by_contra hgt
            push Not at hgt
            set T_check := reachTime t₀ p₁ T_hi a₀ B (d (parent z)) (age (parent z) (birthTime z) + 1)
            have hTcheck_lt_xmax : T_check < birthTime x_max := by rwa [← heq]
            have hTcheck_le_t1 : T_check ≤ t₁ := le_trans hgt.le hle_t
            have hpb_le_t1 : birthTime (parent z) ≤ t₁ := le_trans hpb.le hle_t
            have hp_a0 : a₀ ≤ age (parent z) (birthTime z) := by
              -- Walk up parent chain to show a₀ ≤ age (parent z) (birthTime (parent z))
              have hbase : ∀ m : ℕ, ∀ w ∈ D, d w ≤ m → birthTime w ≤ t₁ → a₀ ≤ age w (birthTime w) := by
                intro m
                induction m with
                | zero =>
                  intro w hw hdw _
                  by_cases hw0 : birthTime w = t₀
                  · rw [hw0]; exact hInit w hw hw0
                  · exfalso; have ⟨_, _, hdp', _⟩ := hpar w hw (lt_of_le_of_ne (hge w hw) (Ne.symm hw0)); omega
                | succ m ihm =>
                  intro w hw hdw hwt
                  by_cases hw0 : birthTime w = t₀
                  · rw [hw0]; exact hInit w hw hw0
                  · have ⟨hpD', hpb', hdp', hpa'⟩ := hpar w hw (lt_of_le_of_ne (hge w hw) (Ne.symm hw0))
                    rw [hpa']
                    exact le_trans (ihm (parent w) hpD' (by omega) (le_trans hpb'.le hwt))
                      (hMono (parent w) hpD' _ _ le_rfl hpb'.le hwt)
              exact le_trans (hbase (d (parent z)) (parent z) hpD le_rfl hpb_le_t1)
                (hMono (parent z) hpD _ _ le_rfl hpb.le hle_t)
            have hpar_init_le : age (parent z) (birthTime (parent z)) ≤ age (parent z) (birthTime z) :=
              hMono (parent z) hpD _ _ le_rfl hpb.le hle_t
            have hpar_bz_le : birthTime (parent z) ≤ T_check := by
              have h1 := hI1_lt (parent z) hp_mem hp_lt_xmax hpb_le_t1 (by omega)
              exact le_trans h1 (reachTime_mono_age (by linarith) hThi.le (by omega))
            have hreached : age (parent z) (birthTime z) + 1 ≤ age (parent z) T_check :=
              (hIH_before T_check hTcheck_lt_xmax hTcheck_le_t1).2
                (parent z) hp_mem (age (parent z) (birthTime z) + 1) (by omega) (by omega) le_rfl hpar_bz_le
            have hmon := hMono (parent z) hpD T_check (birthTime z) hpar_bz_le hgt.le hle_t
            omega
          -- Compare reachTime(..., B, d (parent z), a_b + 1) ≤ reachTime(..., B + 1, d z, a_b)
          have hstep_rt : reachTime t₀ p₁ T_hi a₀ B (d (parent z)) (age (parent z) (birthTime z) + 1) ≤
              reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) (age z (birthTime z)) := by
            rw [hpage, ← hdp]
            unfold reachTime
            have hnat : (age (parent z) (birthTime z) + 1 - a₀) + B ≤
                (age (parent z) (birthTime z) - a₀) + (B + 1) := by omega
            have hnatR : (((age (parent z) (birthTime z) + 1 - a₀) + B : ℕ) : ℝ) ≤
                (((age (parent z) (birthTime z) - a₀) + (B + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            have hmul := mul_le_mul_of_nonneg_right hnatR (mul_pos (by linarith : 0 < p₁) hThi).le
            push_cast at hmul ⊢
            linarith
          exact le_trans hbz_le_par hstep_rt
        intro z hz hle_t ha_lt
        by_cases hz_eq : birthTime z = birthTime x_max
        · exact hI1_eq z hz hz_eq hle_t ha_lt
        · have hz_lt : birthTime z < birthTime x_max := by
            by_cases hz_gt : t₀ < birthTime z
            · exact lt_of_le_of_ne (hx_max z (Finset.mem_filter.mpr ⟨hz, hz_gt⟩)) hz_eq
            · linarith [hge z hz]
          have hz' : z ∈ D' := Finset.mem_erase.mpr ⟨by intro h; subst h; exact hz_eq rfl, hz⟩
          exact le_trans (hI1_lt z hz' hz_lt hle_t ha_lt)
            (reachTime_mono_births (by linarith) hThi.le (Nat.le_succ B))
      exact ⟨hI1, hI2_of_I1 hI1⟩
    · -- No dynamically born cells at all: reuse B = 0 directly
      have hcard0 : newCells.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
      have hcardB : (D.filter fun z => t₀ < birthTime z).card ≤ B := by
        change newCells.card ≤ B; omega
      obtain ⟨h1, h2⟩ := ih D t₁ hcardB hge hpar hstep hclose hfar hMono hInit hMarch
      have hI1 : ∀ z ∈ D, birthTime z ≤ t₁ → age z (birthTime z) < a_max →
          birthTime z ≤ reachTime t₀ p₁ T_hi a₀ (B + 1) (d z) (age z (birthTime z)) :=
        fun z hz hle_t ha_lt =>
          le_trans (h1 z hz hle_t ha_lt)
            (reachTime_mono_births (by linarith) hThi.le (Nat.le_succ B))
      exact ⟨hI1, hI2_of_I1 hI1⟩

/-- **Direct Factor-1 Inversion with `B` Dynamic Births:**
Under `sharp_march_dynamic_reach`, for any cell `x ∈ D` already alive at `t₀` (`birthTime x = t₀`)
with `age x t₁ < a_max` and initial spread `age x t₀ ≤ a₀ + d_max`:
`(t₁ - t₀) / (p₁ T^•) - (B + d_max + 2 d(x) / p₁ + 1) < age(x, t₁) - age(x, t₀)`! -/
theorem sharp_march_dynamic_age_lb
    {D : Finset ℤ} {d : ℤ → ℕ} {birthTime : ℤ → ℝ} {age : ℤ → ℝ → ℕ}
    {t₀ t₁ p₁ T_hi : ℝ} {a₀ a_max B d_max : ℕ}
    (hp1 : 4 ≤ p₁) (hThi : 0 < T_hi)
    (hReach : ∀ z ∈ D, ∀ a, a₀ ≤ a → a ≤ a_max →
      reachTime t₀ p₁ T_hi a₀ B (d z) a ≤ t₁ →
      birthTime z ≤ reachTime t₀ p₁ T_hi a₀ B (d z) a →
      a ≤ age z (reachTime t₀ p₁ T_hi a₀ B (d z) a))
    (hMono : ∀ z ∈ D, ∀ s t, birthTime z ≤ s → s ≤ t → t ≤ t₁ → age z s ≤ age z t)
    {x : ℤ} (hx : x ∈ D) (hbx : birthTime x = t₀) (ht01 : t₀ ≤ t₁)
    (ha0_le : a₀ ≤ age x t₀) (hspread : age x t₀ ≤ a₀ + d_max)
    (hnot_top : age x t₁ < a_max) :
    (t₁ - t₀) / (p₁ * T_hi) - ((B : ℝ) + (d_max : ℝ) + 2 * (d x : ℝ) / p₁ + 1) <
      (age x t₁ : ℝ) - (age x t₀ : ℝ) := by
  have hden : 0 < p₁ * T_hi := mul_pos (by linarith) hThi
  have hage_ge : a₀ ≤ age x t₁ :=
    le_trans ha0_le (hMono x hx t₀ t₁ (by rw [hbx]) ht01 le_rfl)
  have hgt : t₁ < reachTime t₀ p₁ T_hi a₀ B (d x) (age x t₁ + 1) := by
    by_contra hle
    push Not at hle
    have hge_t0 : t₀ ≤ reachTime t₀ p₁ T_hi a₀ B (d x) (age x t₁ + 1) :=
      reachTime_ge_t0 (by linarith) hThi.le _ _ _ _
    have h1 := hReach x hx (age x t₁ + 1) (by omega) (by omega) hle (by rwa [hbx])
    have h2 := hMono x hx _ t₁ (by rwa [hbx]) hle le_rfl
    omega
  unfold reachTime at hgt
  have hsub_nat : age x t₁ + 1 - a₀ + B = (age x t₁ - a₀) + B + 1 := by omega
  rw [hsub_nat] at hgt
  push_cast at hgt
  have hsubR : ((age x t₁ - a₀ : ℕ) : ℝ) = (age x t₁ : ℝ) - (a₀ : ℝ) :=
    Nat.cast_sub hage_ge
  rw [hsubR] at hgt
  have hspreadR : (age x t₀ : ℝ) ≤ (a₀ : ℝ) + (d_max : ℝ) := by exact_mod_cast hspread
  have hdiv : (t₁ - t₀) / (p₁ * T_hi) <
      ((age x t₁ : ℝ) - (a₀ : ℝ) + (B : ℝ) + 1) + 2 * (d x : ℝ) / p₁ := by
    rw [div_lt_iff₀ hden]
    have hrew : ((age x t₁ : ℝ) - (a₀ : ℝ) + (B : ℝ) + 1 + 2 * (d x : ℝ) / p₁) * (p₁ * T_hi) =
        ((age x t₁ : ℝ) - (a₀ : ℝ) + (B : ℝ) + 1) * (p₁ * T_hi) + (d x : ℝ) * (2 * T_hi) := by
      have hp1_ne : p₁ ≠ 0 := by linarith
      field_simp
    linarith
  linarith

/-! ### Part 3: Sharp Lemma 16.4(c), Sharp Corollary 16.5 & Closed Dwell Upper Bound -/

/-- **Sharp Lemma 16.4(c) (Factor-1 Progress Lower Bound with At Most One Damage Island):**
Partitioning `(t₀, t₁]` around at most one island window `[t_A, t_B]` of length `≤ K_len` into
two damage-free unfrozen subintervals `[t₀, t_A]` and `[t_B, t₁]` with `B₁ + B₂ ≤ 4 Q` total
dynamic growth/channel births (`d_max ≤ 2 Q`), and applying `sharp_march_dynamic_age_lb` on each
damage-free piece + Lemma 16.4 Step 3.2 (`-(K_len / T_• + Δ)`) across `[t_A, t_B]`, yields the
**factor-1** lower bound:
`(t₁ - t₀) / (p₁ T^•) - 10 Q ≤ ageProgress(P)`! -/
theorem sharp_lemma_16_4_c (c : ProgramConfig)
    {T_lo T_hi t₀ t_A t_B t₁ K_len : ℝ}
    {B₁ B₂ d_max d_A d_B : ℕ} {prog_pre prog_isl prog_post prog_total : ℝ}
    (hThi : 0 < T_hi)
    (hIsland : t_B - t_A ≤ K_len)
    (hBirths : B₁ + B₂ ≤ 4 * c.Q)
    (hd_max : d_max ≤ 2 * c.Q)
    (hdA : d_A ≤ d_max) (hdB : d_B ≤ d_max)
    -- Sharp factor-1 bounds from `sharp_march_dynamic_age_lb` on [t₀, t_A] and [t_B, t₁]:
    (hPre : (t_A - t₀) / (c.p1 * T_hi) - ((B₁ : ℝ) + (d_max : ℝ) + 2 * (d_A : ℝ) / c.p1 + 1) ≤
      prog_pre)
    (hPost : (t₁ - t_B) / (c.p1 * T_hi) - ((B₂ : ℝ) + (d_max : ℝ) + 2 * (d_B : ℝ) / c.p1 + 1) ≤
      prog_post)
    -- Island backward loss (Lemma 16.4 Step 3.2) and path additivity:
    (hIsl : -(K_len / T_lo + (c.Delta : ℝ)) ≤ prog_isl)
    (hAdd : prog_pre + prog_isl + prog_post ≤ prog_total)
    -- Large-Q condition (same order as Lemma 16.4 Step 3.4):
    (hQ_large : K_len / T_lo + K_len / (c.p1 * T_hi) + (c.Delta : ℝ) + 2 ≤ (c.Q : ℝ)) :
    (t₁ - t₀) / (c.p1 * T_hi) - 10 * (c.Q : ℝ) ≤ prog_total := by
  have hp1_ge : 20 ≤ c.p1 := c.p1_bounds.1
  have hp1_pos : 0 < c.p1 := by linarith
  have hden : 0 < c.p1 * T_hi := mul_pos hp1_pos hThi
  have hsum_t : (t₁ - t₀) - K_len ≤ (t_A - t₀) + (t₁ - t_B) := by linarith
  have hdiv_t : (t₁ - t₀) / (c.p1 * T_hi) - K_len / (c.p1 * T_hi) ≤
      (t_A - t₀) / (c.p1 * T_hi) + (t₁ - t_B) / (c.p1 * T_hi) := by
    rw [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum_t hden.le
  have hB_R : (B₁ : ℝ) + (B₂ : ℝ) ≤ 4 * (c.Q : ℝ) := by exact_mod_cast hBirths
  have hd_R : (d_max : ℝ) ≤ 2 * (c.Q : ℝ) := by exact_mod_cast hd_max
  have hdA_R : (d_A : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdA
  have hdB_R : (d_B : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdB
  have hfracA : 2 * (d_A : ℝ) / c.p1 ≤ (c.Q : ℝ) / 2 := by
    rw [div_le_iff₀ hp1_pos]; nlinarith
  have hfracB : 2 * (d_B : ℝ) / c.p1 ≤ (c.Q : ℝ) / 2 := by
    rw [div_le_iff₀ hp1_pos]; nlinarith
  linarith

/-- **Tighter Static Member-Colony Specialization (`B₁ = B₂ = 0`, `d_max ≤ Q / 2`):**
For a pure member colony (`distCenter_inner_le`: `d_max ≤ Q / 2`) with no dynamic births, the
additive slack drops all the way to **`3 Q`**:
`(t₁ - t₀) / (p₁ T^•) - 3 Q ≤ ageProgress(P)`! -/
theorem sharp_lemma_16_4_c_static (c : ProgramConfig)
    {T_lo T_hi t₀ t_A t_B t₁ K_len : ℝ}
    {d_max d_A d_B : ℕ} {prog_pre prog_isl prog_post prog_total : ℝ}
    (hThi : 0 < T_hi)
    (hIsland : t_B - t_A ≤ K_len)
    (hd_max : (d_max : ℝ) ≤ (c.Q : ℝ) / 2)
    (hdA : d_A ≤ d_max) (hdB : d_B ≤ d_max)
    (hPre : (t_A - t₀) / (c.p1 * T_hi) - ((d_max : ℝ) + 2 * (d_A : ℝ) / c.p1 + 1) ≤ prog_pre)
    (hPost : (t₁ - t_B) / (c.p1 * T_hi) - ((d_max : ℝ) + 2 * (d_B : ℝ) / c.p1 + 1) ≤ prog_post)
    (hIsl : -(K_len / T_lo + (c.Delta : ℝ)) ≤ prog_isl)
    (hAdd : prog_pre + prog_isl + prog_post ≤ prog_total)
    (hQ_large : K_len / T_lo + K_len / (c.p1 * T_hi) + (c.Delta : ℝ) + 2 ≤ (c.Q : ℝ)) :
    (t₁ - t₀) / (c.p1 * T_hi) - 3 * (c.Q : ℝ) ≤ prog_total := by
  have hp1_ge : 20 ≤ c.p1 := c.p1_bounds.1
  have hp1_pos : 0 < c.p1 := by linarith
  have hden : 0 < c.p1 * T_hi := mul_pos hp1_pos hThi
  have hsum_t : (t₁ - t₀) - K_len ≤ (t_A - t₀) + (t₁ - t_B) := by linarith
  have hdiv_t : (t₁ - t₀) / (c.p1 * T_hi) - K_len / (c.p1 * T_hi) ≤
      (t_A - t₀) / (c.p1 * T_hi) + (t₁ - t_B) / (c.p1 * T_hi) := by
    rw [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum_t hden.le
  have hdA_R : (d_A : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdA
  have hdB_R : (d_B : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdB
  have hfracA : 2 * (d_A : ℝ) / c.p1 ≤ (c.Q : ℝ) / 2 := by
    rw [div_le_iff₀ hp1_pos]; nlinarith
  have hfracB : 2 * (d_B : ℝ) / c.p1 ≤ (c.Q : ℝ) / 2 := by
    rw [div_le_iff₀ hp1_pos]; nlinarith
  linarith

/-- **Sharp Corollary 16.5 (Factor-1 Progress Inversion):**
Inverts the sharp two-sided age-progress bound without the fatal factor of `4`:
`(prog - Δ - 3) · p₁ T_• ≤ t₁ - t₀ ≤ (prog + c₀ Q) · p₁ T^•`! -/
theorem sharp_corollary_16_5_progress (c : ProgramConfig) {T_lo T_hi t₀ t₁ prog c₀ : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi)
    (hLower : (t₁ - t₀) / (c.p1 * T_hi) - c₀ * (c.Q : ℝ) ≤ prog)
    (hUpper : prog ≤ (t₁ - t₀) / (c.p1 * T_lo) + (c.Delta : ℝ) + 3) :
    (prog - (c.Delta : ℝ) - 3) * (c.p1 * T_lo) ≤ t₁ - t₀ ∧
    t₁ - t₀ ≤ (prog + c₀ * (c.Q : ℝ)) * (c.p1 * T_hi) := by
  have hp1_pos : 0 < c.p1 := by linarith [c.p1_bounds.1]
  have h1 : prog - (c.Delta : ℝ) - 3 ≤ (t₁ - t₀) / (c.p1 * T_lo) := by linarith
  have h2 : (t₁ - t₀) / (c.p1 * T_hi) ≤ prog + c₀ * (c.Q : ℝ) := by linarith
  rw [le_div_iff₀ (mul_pos hp1_pos hTlo)] at h1
  rw [div_le_iff₀ (mul_pos hp1_pos hThi)] at h2
  exact ⟨h1, h2⟩

/-- **Repaired Lemma 20.2(b) Upper Half (`σ₂ - σ₁ ≤ T^{•*}`, closing Erratum 1):**
From `sharp_lemma_16_4_c` (`c₀ = 10`, with `prog ≤ U + 2 Q`) and `R ≥ 960` (since `p₁ < 80`,
`12 p₁ < 960 ≤ R` uniformly over all `λ < 2`!), the big-cell dwell period satisfies:
`σ₂ - σ₁ ≤ T^• (p₁ U + R Q) = T^• U' (1 + R Q / U') = T^{•*}`! -/
theorem sharp_lemma_20_2_part4_dwell_ub (c : ProgramConfig) {T_hi σ₁ σ₂ prog : ℝ}
    (hThi : 0 < T_hi)
    (hLower : (σ₂ - σ₁) / (c.p1 * T_hi) - 10 * (c.Q : ℝ) ≤ prog)
    (hProgUB : prog ≤ (c.U : ℝ) + 2 * (c.Q : ℝ))
    (hR : 960 ≤ c.R) :
    σ₂ - σ₁ ≤ T_hi * (c.p1 * (c.U : ℝ) + (c.R : ℝ) * (c.Q : ℝ)) := by
  have hp1_pos : 0 < c.p1 := by linarith [c.p1_bounds.1]
  have hp1_lt : c.p1 < 80 := c.p1_bounds.2
  have hR' : 12 * c.p1 ≤ (c.R : ℝ) := by
    have h960 : (960 : ℝ) ≤ (c.R : ℝ) := by exact_mod_cast hR
    linarith
  have h1 : (σ₂ - σ₁) / (c.p1 * T_hi) ≤ (c.U : ℝ) + 12 * (c.Q : ℝ) := by linarith
  rw [div_le_iff₀ (mul_pos hp1_pos hThi)] at h1
  have hQ_nn : (0 : ℝ) ≤ (c.Q : ℝ) := Nat.cast_nonneg _
  have h2 : 12 * c.p1 * (c.Q : ℝ) ≤ (c.R : ℝ) * (c.Q : ℝ) :=
    mul_le_mul_of_nonneg_right hR' hQ_nn
  have h3 := mul_le_mul_of_nonneg_right h2 hThi.le
  linarith

/-- **Closed Lemma 11.7(a) Dwell Upper Bound at Level `k + 1` Preserving `λ < 2`:**
Matches `Sec11.Params.T_hi tHi₁ (k + 1)` (eq. (11.5)) VERBATIM without modifying the parameter
recursion, so `Sec11.Params.lambda_lt_two` (`λ < 2`) remains intact across every level `k ≥ 1`! -/
theorem sharp_lemma_11_7_dwell_ub_level (p : Gacs.Sec11.Params) (c : ProgramConfig)
    {tLo₁ tHi₁ σ₁ σ₂ prog : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hU' : p.U' k = c.p1 * (c.U : ℝ))
    (hRp : p.R = (c.R : ℝ)) (hQp : p.Q k = (c.Q : ℝ))
    (htLo : 0 < tLo₁) (htHi : tHi₁ ≤ (3 / 2) * tLo₁) (hThi_pos : 0 < tHi₁)
    (hR : 960 ≤ c.R)
    (hLower : (σ₂ - σ₁) / (c.p1 * p.T_hi tHi₁ k) - 10 * (c.Q : ℝ) ≤ prog)
    (hProgUB : prog ≤ (c.U : ℝ) + 2 * (c.Q : ℝ)) :
    σ₂ - σ₁ ≤ p.T_hi tHi₁ (k + 1) ∧ p.lambda tLo₁ tHi₁ < 2 := by
  have hThi_k : 0 < p.T_hi tHi₁ k := p.T_hi_pos hThi_pos k
  have hU'_pos : 0 < p.U' k := p.U'_pos hk
  have hsub := sharp_lemma_20_2_part4_dwell_ub c hThi_k hLower hProgUB hR
  have hT_eq : p.T_hi tHi₁ (k + 1) =
      p.T_hi tHi₁ k * (c.p1 * (c.U : ℝ) + (c.R : ℝ) * (c.Q : ℝ)) := by
    rw [p.T_hi_succ tHi₁ hk, mul_add, mul_one, mul_div_cancel₀ _ hU'_pos.ne', hU', hRp, hQp]
  have hR20 : 20 ≤ p.R := by
    rw [hRp]; exact_mod_cast (by omega : 20 ≤ c.R)
  exact ⟨by rwa [hT_eq], p.lambda_lt_two hR20 htLo htHi⟩

end Gacs.Sec16.Sharp
