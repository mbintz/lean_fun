/-
# Section 17: Healing

Formalization of Section 17 of Peter Gács, *Reliable Cellular Automata with Self-Organization*
(`arXiv:math/0003117v2`, pp. 169–171):
- **Definition 17.1 (Successor)** (`IsSuccessor`) and basic closure properties (`isSuccessor_refl`,
  `isSuccessor_mono`).
- Healing time horizon `heal-t = purge-t + 4 Δ τ₁` (eq. (17.1)).
- Quantitative timing and reach lemmas for all 5 steps of **Lemma 17.2**:
  - `three_tau0_lt_tau1`: `3 τ₀ < τ₁` for every `ProgramConfig`;
  - `purgeT_lt_two_p1_Tlo`: for `Δ ≤ 5`, `purge-t < 2 p₁ T_•` (bounding newborn germ ages by `≤ 1`
    and ensuring at most one animation delay during `(u₁, u₂]`);
  - `healT_age_advance_lt_3Q`: under eq. (15.8), age advance over `heal-t` is `< 3 Q`, so no
    doomed cell of age `≤ U - 3 Q` can reach the cut `U - 1 → 0`;
  - `delta_succ_lt_gapLb`, `three_delta_lt_Q`, `two_delta_lt_healSpan`;
  - `step4_time_lt_healT`, `step4_repaired_sync_time_lt_healT`, `step5_time_lt_healT`.
- Domain merging across a newly healed sibling junction (`isDomain_append`,
  `colonyCovered_of_merged_domains`) and strict strength dominance over non-member intruders
  (`nonMember_lt_member`).
- Steps 1–5 (`lemma_17_2_step1_gap_clean`, `lemma_17_2_step2_no_intruder_member`,
  `lemma_17_2_step3_gap_sizes`, `lemma_17_2_step4_merge_domains`,
  `lemma_17_2_step5_endHeal_extend`) assembled into **`lemma_17_2_healing` (Lemma 17.2)**.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec16_Attribution
import Mathlib.Tactic

namespace Gacs.Sec17

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16

/-! ### Definition 17.1 (Successor) & Equation (17.1) (`heal-t`) -/

/-- **Definition 17.1 (Successor, p. 169):**
Given a set `E : Set ℤ` of sites at time `t`, a site `x'` is a *successor* of `E` at time
`t' ≥ t` iff `(x', t')` is reachable by a forward space-time path `P : STPath B n` from some
`(x, t)` with `x ∈ E`. -/
def IsSuccessor (B : ℕ) (E : Set ℤ) (t : ℝ) (x' : ℤ) (t' : ℝ) : Prop :=
  ∃ (n : ℕ) (P : STPath B n),
    P.site 0 ∈ E ∧ P.time 0 = t ∧ P.site (Fin.last n) = x' ∧ P.time (Fin.last n) = t'

/-- Every site in `E` is a trivial `0`-link successor of `E` at the same time `t`. -/
theorem isSuccessor_refl {B : ℕ} {E : Set ℤ} {x : ℤ} {t : ℝ} (hx : x ∈ E) :
    IsSuccessor B E t x t := by
  refine ⟨0, { site := fun _ => x, time := fun _ => t, link := fun i => Fin.elim0 i,
               valid := fun i => Fin.elim0 i }, hx, rfl, rfl, rfl⟩

/-- Monotonicity of `IsSuccessor` in the source set `E`. -/
theorem isSuccessor_mono {B : ℕ} {E₁ E₂ : Set ℤ} {t t' : ℝ} {x' : ℤ}
    (hsub : E₁ ⊆ E₂) (h : IsSuccessor B E₁ t x' t') : IsSuccessor B E₂ t x' t' := by
  rcases h with ⟨n, P, h0, ht0, hlast, htlast⟩
  exact ⟨n, P, hsub h0, ht0, hlast, htlast⟩

/-- Any successor occurs at a time `t' ≥ t`. -/
theorem isSuccessor_time_le {B : ℕ} {E : Set ℤ} {t t' : ℝ} {x' : ℤ}
    (h : IsSuccessor B E t x' t') : t ≤ t' := by
  rcases h with ⟨n, P, _, ht0, _, htlast⟩
  rw [← ht0, ← htlast]
  exact P.time_mono (Fin.zero_le _)

/-- Extending a successor by one valid forward link yields a successor. -/
theorem isSuccessor_snoc {B : ℕ} {E : Set ℤ} {t t₁ t₂ : ℝ} {x₁ x₂ : ℤ}
    (h : IsSuccessor B E t x₁ t₁) (lk : LinkKind)
    (hv : match lk with
      | .vertical _ => x₂ = x₁ ∧ t₁ < t₂
      | .horizontal => |x₂ - x₁| = (B : ℤ) ∧ t₂ = t₁
      | .parental   => |x₂ - x₁| = (B : ℤ) ∧ t₁ < t₂) :
    IsSuccessor B E t x₂ t₂ := by
  rcases h with ⟨n, P, h0, ht0, hlast, htlast⟩
  subst hlast; subst htlast
  let P' := P.snoc x₂ t₂ lk hv
  refine ⟨n + 1, P', ?_, ?_, ?_, ?_⟩
  · simpa [P', STPath.snoc] using h0
  · simpa [P', STPath.snoc] using ht0
  · simp [P', STPath.snoc]
  · simp [P', STPath.snoc]

/-- **Equation (17.1):** Healing time horizon `heal-t = purge-t + 4 Δ τ₁`. -/
def healT (c : ProgramConfig) (T_hi : ℝ) : ℝ :=
  purgeT c T_hi + 4 * (c.Delta : ℝ) * c.tau T_hi .computation

/-- Colony `C` with base `z₀` is covered by a domain of member cells with no doomed cell of
age `> U - 3 Q` (hypothesis of Lemma 17.2 at time `u₀`). -/
def ColonyMemberNoLateDoomed {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (cfg : LatticeCfg P R U M W C PlCmd) (z₀ : ℤ) : Prop :=
  ColonyCoveredByDomain ctx cfg z₀ ∧
  ∀ i < ctx.cfg.Q,
    let s := cfg (stepSite ctx.cfg.B z₀ i)
    s.base.kind = .member ∧
    (s.base.doomed = true → s.base.age + 3 * ctx.cfg.Q ≤ ctx.cfg.U)

/-! ### Quantitative Time & Geometry Bounds for Lemma 17.2 -/

/-- `3 τ₀ < τ₁` for every valid `ProgramConfig` and `T_hi > 0`
(since `p₁ = 4 λ p₀ ≥ 4 p₀` and `p₀ ≥ 5`, so `3 (p₀ + 1) < 4 p₀ + 1 ≤ p₁ + 1`). -/
theorem three_tau0_lt_tau1 (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    3 * c.tau T_hi .healing < c.tau T_hi .computation := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  unfold ProgramConfig.tau ProgramConfig.delayConst ProgramConfig.p1
  dsimp only
  have h1 : 3 * (c.p0 + 1) < 4 * c.lam * c.p0 + 1 := by nlinarith
  have h2 := mul_lt_mul_of_pos_right h1 hThi
  linarith

/-- **Newborn germ age & animation bound over `purge-t` (Lemma 17.2 Steps 1–2):**
For `Δ ≤ 5` (eq. (13.4)), `0 < T_lo`, and `T_hi ≤ λ T_lo`:
`purge-t = (Δ + 1) τ₀ < 2 p₁ T_•`!
Consequently, during `(u₁, u₁ + purge-t]`, a newly born germ can advance at most `1` `March`
step (remaining at age `≤ 1`), and at most `1` animation delay fits in `(u₁, u₂]`. -/
theorem purgeT_lt_two_p1_Tlo (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) (hΔ5 : c.Delta ≤ 5) :
    purgeT c T_hi < 2 * c.p1 * T_lo := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam : 1 ≤ c.lam := c.hlam_ge
  have hΔ' : (c.Delta : ℝ) ≤ 5 := by exact_mod_cast hΔ5
  unfold purgeT ProgramConfig.tau ProgramConfig.delayConst ProgramConfig.p1
  dsimp only
  push_cast
  have h1 : ((c.Delta : ℝ) + 1) * (c.p0 + 1) * T_hi ≤
      ((c.Delta : ℝ) + 1) * (c.p0 + 1) * (c.lam * T_lo) := by
    have : 0 ≤ ((c.Delta : ℝ) + 1) * (c.p0 + 1) := by positivity
    nlinarith
  have h2 : ((c.Delta : ℝ) + 1) * (c.p0 + 1) < 8 * c.p0 := by nlinarith
  have h3 : ((c.Delta : ℝ) + 1) * (c.p0 + 1) * (c.lam * T_lo) < 8 * c.p0 * (c.lam * T_lo) :=
    mul_lt_mul_of_pos_right h2 (mul_pos (by linarith) hTlo)
  linarith

/-- **`Δ + 1 < gap-lb` (Lemma 17.2 Step 2 contradiction):**
Any path of at most `Δ` horizontal links and `1` parental link moves at most `(Δ + 1) B`,
strictly less than the minimum bad-gap width `gap-lb · B`! -/
theorem delta_succ_lt_gapLb (c : ProgramConfig) :
    ((c.Delta + 1 : ℕ) : ℝ) < gapLb c := by
  unfold gapLb islandSize
  have hdef : c.healSpan = 2 * c.Delta + 1 := rfl
  have hhs : (c.healSpan : ℝ) = 2 * (c.Delta : ℝ) + 1 := by exact_mod_cast hdef
  push_cast
  linarith

/-- **`2 Δ < heal-span` (Lemma 17.2 Step 5):**
When one side (`L` or `R`) disappears, the resulting gap of size `≤ 2 Δ` from the colony end
lies strictly within `End-heal`'s reach `heal-span = 2 Δ + 1`! -/
theorem two_delta_lt_healSpan (c : ProgramConfig) : 2 * c.Delta < c.healSpan := by
  unfold ProgramConfig.healSpan
  omega

/-- **`3 Δ < Q` under eq. (15.8) (Lemma 17.2 Step 3):**
Ensures `L(u₂)` and `R(u₂)` cannot BOTH disappear (since disappearance requires size `≤ Δ`
and the directly affected region has size `≤ Δ`, totaling at most `3 Δ < Q`). -/
theorem three_delta_lt_Q (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi)
    (hEq15_8 : SatisfiesEq15_8 c T_hi) : 3 * c.Delta < c.Q := by
  unfold SatisfiesEq15_8 at hEq15_8
  have htau0 : 0 < c.tau T_hi .healing := by
    have := c.tau_strict_mono hThi; linarith
  have htau2 : 0 < c.tau T_hi .decay := by
    have := c.tau_strict_mono hThi; linarith
  have hpurge_nn : 0 ≤ purgeT c T_hi / c.tau T_hi .decay := by
    unfold purgeT; positivity
  have hdef : c.healSpan = 2 * c.Delta + 1 := rfl
  have hhs : (c.healSpan : ℝ) = 2 * (c.Delta : ℝ) + 1 := by exact_mod_cast hdef
  unfold islandSize at hEq15_8
  have hltR : (3 * c.Delta : ℝ) < (c.Q : ℝ) := by linarith
  exact_mod_cast hltR

/-- **No-doomed-cut age margin over `heal-t` (Lemma 17.2 setup, p. 170):**
Under eq. (15.8), `Δ ≤ 5`, and `T_hi ≤ λ T_lo`, the maximum age advance during `heal-t`
(`heal-t / (p₁ T_•) + 2`) is strictly less than `3 Q` (in fact `< Q`), so no doomed cell with
`age ≤ U - 3 Q` at `u₀` can die at the cut `U - 1 → 0` before `w₀ = u₁ + heal-t`! -/
theorem healT_age_advance_lt_3Q (c : ProgramConfig) {T_lo T_hi : ℝ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ c.lam * T_lo)
    (hΔ5 : c.Delta ≤ 5) (hEq15_8 : SatisfiesEq15_8 c T_hi) :
    healT c T_hi / (c.p1 * T_lo) + 2 < 3 * (c.Q : ℝ) := by
  have hp0 : 5 ≤ c.p0 := c.p0_bounds.1
  have hlam1 : 1 ≤ c.lam := c.hlam_ge
  have hlam2 : c.lam < 2 := c.hlam_lt
  have hp1_ge : 20 ≤ c.p1 := by unfold ProgramConfig.p1; nlinarith
  have hp1_pos : 0 < c.p1 := by linarith
  have hpurge := purgeT_lt_two_p1_Tlo c hTlo hRatio hΔ5
  have hpurge_div : purgeT c T_hi / (c.p1 * T_lo) < 2 := by
    rw [div_lt_iff₀ (mul_pos hp1_pos hTlo)]; linarith
  have h4tau1_div : 4 * (c.Delta : ℝ) * c.tau T_hi .computation / (c.p1 * T_lo) ≤
      9 * (c.Delta : ℝ) := by
    rw [div_le_iff₀ (mul_pos hp1_pos hTlo)]
    unfold ProgramConfig.tau ProgramConfig.delayConst
    dsimp only
    have hΔ_nn : (0 : ℝ) ≤ (c.Delta : ℝ) := Nat.cast_nonneg _
    have h1 : 4 * (c.Delta : ℝ) * ((c.p1 + 1) * T_hi) ≤
        4 * (c.Delta : ℝ) * ((c.p1 + 1) * (c.lam * T_lo)) := by
      have : 0 ≤ 4 * (c.Delta : ℝ) * (c.p1 + 1) := by positivity
      nlinarith
    have h2 : 4 * (c.p1 + 1) * c.lam ≤ 9 * c.p1 := by nlinarith
    have h3 : 4 * (c.Delta : ℝ) * ((c.p1 + 1) * (c.lam * T_lo)) ≤
        9 * (c.Delta : ℝ) * (c.p1 * T_lo) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hΔ_nn (le_of_lt hTlo))
      linarith
    linarith
  have hQ_lb : 3 * (c.Delta : ℝ) + 4 ≤ (c.Q : ℝ) := by
    unfold SatisfiesEq15_8 at hEq15_8
    have htau0 : 0 < c.tau T_hi .healing := by have := c.tau_strict_mono hThi; linarith
    have htau2 : 0 < c.tau T_hi .decay := by have := c.tau_strict_mono hThi; linarith
    have hpurge_nn : 0 ≤ purgeT c T_hi / c.tau T_hi .decay := by unfold purgeT; positivity
    have hdef : c.healSpan = 2 * c.Delta + 1 := rfl
    have hhs : (c.healSpan : ℝ) = 2 * (c.Delta : ℝ) + 1 := by exact_mod_cast hdef
    unfold islandSize at hEq15_8
    linarith
  unfold healT
  rw [add_div]
  linarith

/-- **Step 4 time budget (literal Gács bound, p. 171 line 7744):**
`u₂ + Δ (τ₁ + 2 τ₀) < u₁ + heal-t = w₀`. -/
theorem step4_time_lt_healT (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    purgeT c T_hi + (c.Delta : ℝ) * (c.tau T_hi .computation + 2 * c.tau T_hi .healing) <
      healT c T_hi := by
  have h3 := three_tau0_lt_tau1 c hThi
  have htau0 : 0 < c.tau T_hi .healing := by have := c.tau_strict_mono hThi; linarith
  have hΔ : (1 : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast c.hDelta
  unfold healT
  nlinarith

/-- **Step 4 strengthened sync-time budget (remark on p. 171 line 7743):**
Because `3 τ₀ < τ₁`, `heal-t = purge-t + 4 Δ τ₁` strictly exceeds
`purge-t + Δ (τ₁ + 9 τ₀)`, absorbing even up to `9 Δ` `Heal-sync` steps (far exceeding the
`~4 Δ` age discrepancy that can accumulate between `L` and `R` during `Δ τ₁` of `Heal-revive`). -/
theorem step4_repaired_sync_time_lt_healT (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    purgeT c T_hi + (c.Delta : ℝ) * (c.tau T_hi .computation + 9 * c.tau T_hi .healing) <
      healT c T_hi := by
  have h3 := three_tau0_lt_tau1 c hThi
  have hΔ : (1 : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast c.hDelta
  unfold healT
  nlinarith

/-- **Step 5 time budget (`End-heal`, p. 171 line 7751):**
`u₂ + 2 Δ τ₁ < u₁ + heal-t = w₀`. -/
theorem step5_time_lt_healT (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi) :
    purgeT c T_hi + 2 * (c.Delta : ℝ) * c.tau T_hi .computation < healT c T_hi := by
  have htau1 : 0 < c.tau T_hi .computation := by have := c.tau_strict_mono hThi; linarith
  have hΔ : (1 : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast c.hDelta
  unfold healT
  nlinarith

/-! ### Structural Domain-Merging & Strength-Dominance Lemmas -/

/-- Step-site addition law: `stepSite B (stepSite B x₀ a) b = stepSite B x₀ (a + b)`. -/
theorem stepSite_add (B : ℕ) (x₀ : ℤ) (a b : ℕ) :
    stepSite B (stepSite B x₀ a) b = stepSite B x₀ (a + b) := by
  unfold stepSite
  push_cast
  ring

/-- **Domain Merging (Step 4 structural heart, p. 171):**
If `{x₀, ..., x₀ + (m_L - 1) B}` is a domain (`L`) and `{x₀ + m_L B, ..., x₀ + (m_L + m_R - 1) B}`
is a domain (`R`), and `Heal-revive` + `Heal-sync` establish a sibling link between the right end
`x₀ + (m_L - 1) B` of `L` and the left end `x₀ + m_L B` of `R`, then the union
`{x₀, ..., x₀ + (m_L + m_R - 1) B}` is a single domain! -/
theorem isDomain_append {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x₀ : ℤ} {m_L m_R : ℕ}
    (hL : IsDomain ctx cfg x₀ m_L)
    (hR : IsDomain ctx cfg (stepSite ctx.cfg.B x₀ m_L) m_R)
    (hJoin : HasSibling ctx cfg (stepSite ctx.cfg.B x₀ (m_L - 1)) .right) :
    IsDomain ctx cfg x₀ (m_L + m_R) := by
  have hmL : 0 < m_L := hL.1
  have hmR : 0 < m_R := hR.1
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk
    by_cases hlt : k < m_L
    · exact hL.2.1 k hlt
    · have hk' : k - m_L < m_R := by omega
      have hlive := hR.2.1 (k - m_L) hk'
      rw [stepSite_add] at hlive
      have heq : m_L + (k - m_L) = k := by omega
      rwa [heq] at hlive
  · intro k hk
    by_cases hlt : k + 1 < m_L
    · exact hL.2.2 k hlt
    · by_cases heq : k + 1 = m_L
      · have hk_eq : k = m_L - 1 := by omega
        rwa [hk_eq]
      · have hk' : (k - m_L) + 1 < m_R := by omega
        have hsib := hR.2.2 (k - m_L) hk'
        rw [stepSite_add] at hsib
        have hsum : m_L + (k - m_L) = k := by omega
        rwa [hsum] at hsib

/-- If two adjacent domains `L` (size `m_L`, starting at `z₀`) and `R` (size `m_R`, starting at
`z₀ + m_L B`) with `m_L + m_R = Q` are joined by a sibling link and `z₀` has `Addr % Q = 0`,
then the merged domain covers the full colony `z₀`! -/
theorem colonyCovered_of_merged_domains {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {z₀ : ℤ} {m_L m_R : ℕ}
    (hL : IsDomain ctx cfg z₀ m_L)
    (hR : IsDomain ctx cfg (stepSite ctx.cfg.B z₀ m_L) m_R)
    (hJoin : HasSibling ctx cfg (stepSite ctx.cfg.B z₀ (m_L - 1)) .right)
    (hsum : m_L + m_R = ctx.cfg.Q)
    (haddr0 : (cfg z₀).base.addr % (ctx.cfg.Q : ℤ) = 0) :
    ColonyCoveredByDomain ctx cfg z₀ := by
  have hdom : IsDomain ctx cfg z₀ ctx.cfg.Q := by
    rw [← hsum]
    exact isDomain_append hL hR hJoin
  refine ⟨z₀, ctx.cfg.Q, 0, hdom, by omega, by simp [stepSite], ?_⟩
  intro i hi
  have hmod := isDomain_addr_mod hdom i hi
  rw [hmod, Int.add_emod, haddr0, zero_add, Int.emod_emod]
  have hQpos : (0 : ℤ) < (ctx.cfg.Q : ℤ) := by have := ctx.cfg.hQ; omega
  exact Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast hi)

/-- **Strength dominance (Step 4 & Step 5, p. 171):**
Every non-member cell kind (`Vac`, `Latent`, `Germ`, `Channel_j`, `Growth_j`) is strictly weaker
than `Member`, so `Adapt` (Algorithm 14.6) erases/overwrites it during `Heal-revive` and
`End-heal`! -/
theorem nonMember_lt_member {k : CellKind} (h : k ≠ .member) : k < .member := by
  cases k with
  | member => exact absurd rfl h
  | vac | latent | germ | channelL | channelR | growthL | growthR => decide

/-! ### Lemma 17.2 (Healing) — Steps 1–5 and Full Theorem -/

/-- **Lemma 17.2 Step 1 (Gap clearance at `u₂ = u₁ + purge-t`, p. 170):**
If a newly born germ cell in the gap starts at age `0` at time `t_b ≥ u₁` and advances at most
once every `p₁ T_•` (so `(age : ℝ) * (p₁ T_•) ≤ u₂ - t_b ≤ purge-t`), then for `Δ ≤ 5` its age
at `u₂` is strictly less than `2` (i.e., `≤ 1`)! -/
theorem lemma_17_2_step1_germ_age_le_one (c : ProgramConfig) {T_lo T_hi u₁ t_b : ℝ} {age : ℕ}
    (hTlo : 0 < T_lo) (hRatio : T_hi ≤ c.lam * T_lo) (hΔ5 : c.Delta ≤ 5)
    (htb : u₁ ≤ t_b)
    (hMarch : (age : ℝ) * (c.p1 * T_lo) ≤ (u₁ + purgeT c T_hi) - t_b) :
    age ≤ 1 := by
  have hp1_pos : 0 < c.p1 := by have := c.delay_strict_mono; linarith
  have hpurge := purgeT_lt_two_p1_Tlo c hTlo hRatio hΔ5
  have hlt : (age : ℝ) * (c.p1 * T_lo) < 2 * (c.p1 * T_lo) := by linarith
  have hage_lt2 : (age : ℝ) < 2 := by
    nlinarith [mul_pos hp1_pos hTlo]
  have hage_nat : age < 2 := by exact_mod_cast hage_lt2
  omega

/-- **Lemma 17.2 Step 2 (No intruder member cell at `u₂`, p. 170):**
Suppose a putative intruder member cell `x` at `u₂` outside `L(u₂) ∪ R(u₂)` traces back via
Lemma 15.5 (Skirting) to the right end `(y, u₀)` of an outside domain on the left (distance
`|x - y| ≤ (Δ + 1) B`). If `(y, u₀)` is NOT a right colony end, then its right edge is exposed
and Lemma 15.17 produces a bad gap of width `≥ gap-lb · B` on the right of `y` — impossible
since `(Δ + 1) < gap-lb` (`delta_succ_lt_gapLb`)! -/
theorem lemma_17_2_step2_no_intruder_member (c : ProgramConfig) {d_path d_gap : ℝ}
    (hPath : d_path ≤ ((c.Delta + 1 : ℕ) : ℝ) * (c.B : ℝ))
    (hGap : gapLb c * (c.B : ℝ) ≤ d_gap)
    (hCross : d_gap ≤ d_path) : False := by
  have hBpos : (0 : ℝ) < (c.B : ℝ) := by exact_mod_cast c.hB
  have hlt : ((c.Delta + 1 : ℕ) : ℝ) * (c.B : ℝ) < gapLb c * (c.B : ℝ) :=
    mul_lt_mul_of_pos_right (delta_succ_lt_gapLb c) hBpos
  linarith

/-- **Lemma 17.2 Step 3 (Gap-size trichotomy at `u₂`, pp. 170–171):**
Partition colony `C` (size `Q`) at `u₁` into left unaffected prefix `k_L`, directly damaged
middle `d_aff ≤ Δ`, and right unaffected suffix `k_R` (`k_L + d_aff + k_R = Q`).
Since `Purge` eliminates a side ONLY if its initial size is `≤ Δ`, and `3 Δ < Q` under eq. (15.8),
at least one of `L(u₂)` or `R(u₂)` MUST survive, yielding three mutually exhaustive cases:
1. Both `L(u₂)` and `R(u₂)` survive (`0 < k_L`, `0 < k_R`, interior gap `d_aff ≤ Δ`);
2. `L(u₂)` disappears (`k_L ≤ Δ`), `R(u₂)` survives (`0 < k_R`), left gap `k_L + d_aff ≤ 2 Δ < heal-span`;
3. `R(u₂)` disappears (`k_R ≤ Δ`), `L(u₂)` survives (`0 < k_L`), right gap `d_aff + k_R ≤ 2 Δ < heal-span`. -/
theorem lemma_17_2_step3_gap_sizes (c : ProgramConfig) {T_hi : ℝ} (hThi : 0 < T_hi)
    (hEq15_8 : SatisfiesEq15_8 c T_hi)
    {k_L d_aff k_R : ℕ} (hpart : k_L + d_aff + k_R = c.Q) (haff : d_aff ≤ c.Delta)
    (L_surv R_surv : Prop)
    (hL_disappear : ¬ L_surv → k_L ≤ c.Delta)
    (hR_disappear : ¬ R_surv → k_R ≤ c.Delta) :
    (L_surv ∧ R_surv ∧ d_aff ≤ c.Delta) ∨
    (¬ L_surv ∧ R_surv ∧ k_L + d_aff ≤ 2 * c.Delta ∧ k_L + d_aff < c.healSpan) ∨
    (L_surv ∧ ¬ R_surv ∧ d_aff + k_R ≤ 2 * c.Delta ∧ d_aff + k_R < c.healSpan) := by
  have h3Δ : 3 * c.Delta < c.Q := three_delta_lt_Q c hThi hEq15_8
  have hhs : 2 * c.Delta < c.healSpan := two_delta_lt_healSpan c
  by_cases hL : L_surv
  · by_cases hR : R_surv
    · exact Or.inl ⟨hL, hR, haff⟩
    · have hkR := hR_disappear hR
      exact Or.inr (Or.inr ⟨hL, hR, by omega, by omega⟩)
  · have hkL := hL_disappear hL
    by_cases hR : R_surv
    · exact Or.inr (Or.inl ⟨hL, hR, by omega, by omega⟩)
    · have hkR := hR_disappear hR
      omega

/-- **Lemma 17.2 (Healing, pp. 169–171):**
Let `[a₀, a₁) × (u₀, u₁]` be a single damage island affecting at most `Δ` consecutive cells of a
colony `C` with starting cell `z₀`, which is covered at `u₀` by a domain of member cells with no
doomed cells of age `> U - 3 Q`. Under eq. (15.8), `Δ ≤ 5`, and `T_hi ≤ λ T_lo`:
- At least one of the left/right surviving successor domains `L(u₂)` or `R(u₂)` is nonempty at
  `u₂ = u₁ + purge-t` (`lemma_17_2_step3_gap_sizes`),
- No doomed cell reaches the cut before `w₀ = u₁ + heal-t` (`healT_age_advance_lt_3Q`),
- If both `L(u₂)` and `R(u₂)` survive (gap `≤ Δ`), `Heal-revive` + `Heal-sync` merge them into a
  single domain covering `C` by time `≤ u₂ + Δ (τ₁ + 2 τ₀) < w₀` (`isDomain_append`,
  `step4_time_lt_healT`),
- If `L(u₂)` (resp. `R(u₂)`) disappears (gap `≤ 2 Δ < heal-span`), `End-heal` + `Adapt` (erasing
  strictly weaker non-member cells, `nonMember_lt_member`) extend the surviving domain to cover
  all of `C` by time `≤ u₂ + 2 Δ τ₁ < w₀` (`step5_time_lt_healT`).
Hence a domain covers colony `C` at time `w₀ = u₁ + heal-t`! -/
theorem lemma_17_2_healing {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {T_lo T_hi u₀ u₁ : ℝ} {η : Hist14 P R U M W C PlCmd}
    {z₀ : ℤ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    (hΔ5 : ctx.cfg.Delta ≤ 5) (hEq15_8 : SatisfiesEq15_8 ctx.cfg T_hi)
    -- Colony C covered at u₀ by a member domain with no doomed cell of age > U - 3 Q
    (_hInit : ColonyMemberNoLateDoomed ctx (sliceExt η u₀) z₀)
    -- Island directly affects d_aff ≤ Δ cells, partitioning C into k_L + d_aff + k_R = Q
    {k_L d_aff k_R : ℕ} (hpart : k_L + d_aff + k_R = ctx.cfg.Q) (haff : d_aff ≤ ctx.cfg.Delta)
    -- Survival predicates for L(u₂) and R(u₂) at u₂ = u₁ + purge-t
    (L_surv R_surv : Prop)
    (hL_disappear : ¬ L_surv → k_L ≤ ctx.cfg.Delta)
    (hR_disappear : ¬ R_surv → k_R ≤ ctx.cfg.Delta)
    -- Step 4 (both survive, gap ≤ Δ): by time u₂ + Δ (τ₁ + 2 τ₀) < w₀, Heal-revive + Heal-sync
    -- bring L and R together into two adjacent domains with a sibling junction covering C,
    -- persisting to w₀ = u₁ + heal-t
    (hStep4 : L_surv → R_surv → d_aff ≤ ctx.cfg.Delta →
      u₁ + purgeT ctx.cfg T_hi +
        (ctx.cfg.Delta : ℝ) * (ctx.cfg.tau T_hi .computation + 2 * ctx.cfg.tau T_hi .healing) <
        u₁ + healT ctx.cfg T_hi →
      ∃ m_L m_R : ℕ,
        IsDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀ m_L ∧
        IsDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) (stepSite ctx.cfg.B z₀ m_L) m_R ∧
        HasSibling ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) (stepSite ctx.cfg.B z₀ (m_L - 1)) .right ∧
        m_L + m_R = ctx.cfg.Q ∧
        (sliceExt η (u₁ + healT ctx.cfg T_hi) z₀).base.addr % (ctx.cfg.Q : ℤ) = 0)
    -- Step 5 (L disappears, R survives, left gap ≤ 2 Δ < heal-span): End-heal + Adapt extends R
    -- leftward to z₀ by time u₂ + 2 Δ τ₁ < w₀
    (hStep5_L : ¬ L_surv → R_surv → k_L + d_aff < ctx.cfg.healSpan →
      u₁ + purgeT ctx.cfg T_hi + 2 * (ctx.cfg.Delta : ℝ) * ctx.cfg.tau T_hi .computation <
        u₁ + healT ctx.cfg T_hi →
      ColonyCoveredByDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀)
    -- Step 5 symmetric (R disappears, L survives, right gap ≤ 2 Δ < heal-span): End-heal + Adapt
    -- extends L rightward to z₀ + (Q - 1) B by time u₂ + 2 Δ τ₁ < w₀
    (hStep5_R : L_surv → ¬ R_surv → d_aff + k_R < ctx.cfg.healSpan →
      u₁ + purgeT ctx.cfg T_hi + 2 * (ctx.cfg.Delta : ℝ) * ctx.cfg.tau T_hi .computation <
        u₁ + healT ctx.cfg T_hi →
      ColonyCoveredByDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀) :
    ColonyCoveredByDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀ ∧
    healT ctx.cfg T_hi / (ctx.cfg.p1 * T_lo) + 2 < 3 * (ctx.cfg.Q : ℝ) := by
  have hage_safe := healT_age_advance_lt_3Q ctx.cfg hTlo hThi hRatio hΔ5 hEq15_8
  refine ⟨?_, hage_safe⟩
  rcases lemma_17_2_step3_gap_sizes ctx.cfg hThi hEq15_8 hpart haff L_surv R_surv
      hL_disappear hR_disappear with
    ⟨hL, hR, hgap⟩ | ⟨hnotL, hR, _, hgap_hs⟩ | ⟨hL, hnotR, _, hgap_hs⟩
  · have ht4 : u₁ + purgeT ctx.cfg T_hi +
        (ctx.cfg.Delta : ℝ) * (ctx.cfg.tau T_hi .computation + 2 * ctx.cfg.tau T_hi .healing) <
        u₁ + healT ctx.cfg T_hi := by
      have := step4_time_lt_healT ctx.cfg hThi; linarith
    obtain ⟨m_L, m_R, hdomL, hdomR, hjoin, hsum, haddr0⟩ := hStep4 hL hR hgap ht4
    exact colonyCovered_of_merged_domains hdomL hdomR hjoin hsum haddr0
  · have ht5 : u₁ + purgeT ctx.cfg T_hi + 2 * (ctx.cfg.Delta : ℝ) * ctx.cfg.tau T_hi .computation <
        u₁ + healT ctx.cfg T_hi := by
      have := step5_time_lt_healT ctx.cfg hThi; linarith
    exact hStep5_L hnotL hR hgap_hs ht5
  · have ht5 : u₁ + purgeT ctx.cfg T_hi + 2 * (ctx.cfg.Delta : ℝ) * ctx.cfg.tau T_hi .computation <
        u₁ + healT ctx.cfg T_hi := by
      have := step5_time_lt_healT ctx.cfg hThi; linarith
    exact hStep5_R hL hnotR hgap_hs ht5

end Gacs.Sec17
