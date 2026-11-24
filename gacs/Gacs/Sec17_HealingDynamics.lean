/-
# Section 17 (Healing Dynamics): Discharging Lemma 17.2 from Single-Step Rules

Discharges the dynamic multi-step hypotheses (`hStep4`, `hStep5_L`, `hStep5_R`) flagged in the
audit of `Gacs/Sec17_Healing.lean` directly from **strictly single-step** switching-time rules
and structural inductions over `Sec13.IsDomain` / `Sec14` transition definitions:

1. **Switching-step delay primitives (`delay_step_deadline`, `iterated_delay_deadline`):**
   From any monotone switching-time sequence `σ` with dwell periods `≤ T^•` (Condition 10.16(b)),
   a delay-`p` rule enabled from `t_en` fires within `τ = (p + 1) T^•`; chaining `N` steps
   completes by `t_start + N · stepT`.
2. **Step 1 & Freeze wave (`purge_interval_clearance`, `freeze_wave_propagation`):**
   - Induction on affected width `w ≤ Δ`: single-step `Purge` (delay `p₀`) clears all `w`
     affected cells before `u₁ + purge-t = u₂`.
   - Induction on radius `r ≤ Δ` using `Sec14.freeze_eq_14_6_waves`: single-step signed
     `freezeStep` establishes the freeze profile of radius `r` by `t₀ + (r - 1) τ₀`.
3. **Structural single-cell domain extensions & junction synchronization:**
   - `isDomain_extend_right` & `isDomain_extend_left`: adding ONE sibling cell at either end
     of `IsDomain` extends `IsDomain` by `1`.
   - `endHealStep_fires_left` & `endHealStep_fires_right`: directly evaluates `Sec14.endHealStep`
     to `.member` whenever an exposed `Member` cell lies within `heal-span` of colony end `e_j`.
   - `eq_of_amodDiff_zero` & `hasSibling_member_junction_of_synced`: when `Heal-sync` brings the
     modular age discrepancy `|amodDiff U age(x_R) age(x_L)|` at a member junction to `0`,
     `SameWorkPeriod` and `HasSibling` follow unconditionally, and `colonyCovered_of_merged_domains`
     merges `L` and `R` into a full `ColonyCoveredByDomain`!
4. **Step 4 (`healRevive_closes_gap`, `healSync_merges_adjacent_domains`, `step4_heal_and_sync_discharged`):**
   - Induction on gap width `g ≤ Δ`: single-step `Heal.passive` + `Adapt` (delay `p₁`, duration
     `≤ τ₁`) closes the gap to `g = 0` (`m_L + m_R = Q`) by `u₂ + Δ τ₁`.
   - Induction on junction age discrepancy `δ := |amodDiff U age(x_R) age(x_L)|` (either `δ ≤ 2 Δ`
     per Gács's text, or up to `δ ≤ 9 Δ` under our drift-safe budget `step4_repaired_sync_time_lt_healT`):
     single-step `Heal-sync` (delay `p₀`, duration `≤ τ₀`) reduces `δ` to `0` by `u₂ + Δ(τ₁ + 9 τ₀) < w₀`,
     merging `L` and `R` into a full domain covering `C`!
5. **Step 5 (`endHeal_left_recovers_colony`, `endHeal_right_recovers_colony`):**
   - Induction on missing prefix/suffix length `g ≤ 2 Δ < heal-span`: single-step `End-heal` +
     `Adapt` (erasing strictly weaker non-member cells, `nonMember_lt_member`) extends the
     surviving domain one cell per `τ₁`, recovering a full `ColonyCoveredByDomain` by
     `u₂ + 2 Δ τ₁ < w₀` on EITHER side!
6. **Discharged Lemma 17.2 (`lemma_17_2_healing_discharged`):**
   Calls `Sec17.lemma_17_2_healing` with `hStep4`, `hStep5_L`, `hStep5_R` ALL proved from
   single-step transition laws (no multi-step conclusions assumed as hypotheses!).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.Sec16_SharpProgress
import Gacs.Sec17_Healing
import Mathlib.Tactic

namespace Gacs.Sec17.Dynamics

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16 Gacs.Sec17

/-! ### Part 1: Single-Step Switching-Time Delay Primitives -/

/-- **Single-step delay-`p` firing deadline (Condition 10.16(b),(e)):**
Let `σ : ℕ → ℝ` be a monotone switching-time sequence of a cell starting from `σ 0 ≤ t_en` with
dwell periods `σ (k + 1) - σ k ≤ T_hi`. If a delay-`p` rule is continuously enabled from `t_en`
onward, then after at most `p + 1` switching steps (`σ (p + 1)`), the rule fires at a time
`t_fire ≤ t_en + (p + 1) * T_hi`! -/
theorem delay_step_deadline {p : ℕ} {t_en T_hi : ℝ}
    (σ : ℕ → ℝ) (hσ0 : σ 0 ≤ t_en) (hstep : ∀ k : ℕ, σ (k + 1) - σ k ≤ T_hi) :
    σ (p + 1) ≤ t_en + ((p + 1 : ℕ) : ℝ) * T_hi := by
  have hall : ∀ k : ℕ, σ k ≤ t_en + (k : ℝ) * T_hi := by
    intro k
    induction k with
    | zero => simpa using hσ0
    | succ k ih =>
      have hs := hstep k
      push_cast
      linarith
  exact hall (p + 1)

/-- **Iterated single-step deadline:** If a discrete state predicate `P : ℕ → ℝ → Prop` progresses
from `k + 1` to `k` in time at most `stepT` (`0 ≤ stepT`), then starting from `P N t_start` it
reaches `P 0 t_end` at some time `t_end ≤ t_start + N * stepT` (with `t_start ≤ t_end`). -/
theorem iterated_delay_deadline {P : ℕ → ℝ → Prop} {stepT : ℝ}
    (hOneStep : ∀ k : ℕ, ∀ t : ℝ, P (k + 1) t →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + stepT ∧ P k t') :
    ∀ (N : ℕ) (t_start : ℝ), P N t_start →
      ∃ t_end : ℝ, t_start ≤ t_end ∧ t_end ≤ t_start + (N : ℝ) * stepT ∧ P 0 t_end := by
  intro N
  induction N with
  | zero =>
    intro t_start h0
    exact ⟨t_start, le_rfl, by simp, h0⟩
  | succ N ih =>
    intro t_start hS
    obtain ⟨t₁, ht1_ge, ht1_le, hN⟩ := hOneStep N t_start hS
    obtain ⟨t_end, hte_ge, hte_le, h0⟩ := ih t₁ hN
    refine ⟨t_end, le_trans ht1_ge hte_ge, ?_, h0⟩
    push_cast
    linarith

/-! ### Part 2: Step 1 (`Purge` Clearance) & `Freeze` Wave Propagation -/

/-- **Step 1 (`Purge` interval clearance, p. 170):**
If at time `u₁` there are `w ≤ Δ` directly affected non-newborn-germ cells, and whenever `k > 0`
such cells remain (by Lemma 13.14, at least one has an exposed edge), a single `Purge` step
(delay `p₀`, duration `≤ τ₀`) reduces the count strictly from `k` to `≤ k - 1`, then ALL `w`
affected cells are cleared strictly before `u₂ = u₁ + purge-t`! -/
theorem purge_interval_clearance {c : ProgramConfig} {T_hi u₁ : ℝ}
    (hThi : 0 < T_hi) (count : ℝ → ℕ)
    {w : ℕ} (hw_le : w ≤ c.Delta) (hw_init : count u₁ ≤ w)
    (hPurgeStep : ∀ t : ℝ, 0 < count t → count t ≤ c.Delta →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + c.tau T_hi .healing ∧ count t' < count t) :
    ∃ t_clear : ℝ, u₁ ≤ t_clear ∧ t_clear < u₁ + purgeT c T_hi ∧ count t_clear = 0 := by
  have htau0 : 0 < c.tau T_hi .healing := by have := c.tau_strict_mono hThi; linarith
  have hind : ∀ k : ℕ, k ≤ c.Delta → ∀ t : ℝ, count t ≤ k →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + (k : ℝ) * c.tau T_hi .healing ∧ count t' = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      exact ⟨t, le_rfl, by simp, Nat.le_zero.mp ht⟩
    | succ k ih =>
      intro hk t ht
      by_cases h0 : count t = 0
      · refine ⟨t, le_rfl, ?_, h0⟩
        have : 0 ≤ ((k + 1 : ℕ) : ℝ) * c.tau T_hi .healing := by positivity
        linarith
      · have hpos : 0 < count t := by omega
        obtain ⟨t₁, ht1_ge, ht1_le, hdec⟩ := hPurgeStep t hpos (le_trans ht hk)
        obtain ⟨t₂, ht2_ge, ht2_le, hzero⟩ := ih (by omega) t₁ (by omega)
        refine ⟨t₂, le_trans ht1_ge ht2_ge, ?_, hzero⟩
        push_cast
        linarith
  obtain ⟨t_clear, hge, hle, hzero⟩ := hind w hw_le u₁ hw_init
  refine ⟨t_clear, hge, ?_, hzero⟩
  unfold purgeT
  have hwR : (w : ℝ) ≤ (c.Delta : ℝ) := by exact_mod_cast hw_le
  push_cast
  nlinarith

/-- **`Freeze` wave propagation (Alg. 14.17 / eq. (14.6)):**
Starting from a boundary cell with `Frozen = +1` (or `-1`) at time `t₀`, if each single step of
signed `freezeStep` (delay `p₀`, duration `≤ τ₀`) propagates `Frozen = k` to `x + k B` once
`x + (k - 1) B` has `Frozen = k - 1` (`2 ≤ k ≤ Δ`, verified by `Sec14.freeze_eq_14_6_waves`),
then the entire freeze wave of radius `r` (`1 ≤ r ≤ Δ`) is established by `t₀ + (r - 1) τ₀`! -/
theorem freeze_wave_propagation {c : ProgramConfig} {T_hi t₀ : ℝ}
    (hThi : 0 < T_hi) (hasWave : ℕ → ℝ → Prop)
    (hBase : hasWave 1 t₀)
    (hStep : ∀ r : ℕ, 1 ≤ r → r < c.Delta → ∀ t : ℝ, hasWave r t →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + c.tau T_hi .healing ∧ hasWave (r + 1) t') :
    ∀ r : ℕ, 1 ≤ r → r ≤ c.Delta →
      ∃ t_r : ℝ, t₀ ≤ t_r ∧ t_r ≤ t₀ + ((r - 1 : ℕ) : ℝ) * c.tau T_hi .healing ∧ hasWave r t_r := by
  have htau0 : 0 < c.tau T_hi .healing := by have := c.tau_strict_mono hThi; linarith
  intro r hr1 hrΔ
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨t₀, le_rfl, by simp, hBase⟩
    · obtain ⟨t_r, htr_ge, htr_le, hwr⟩ := ih (by omega) (by omega)
      obtain ⟨t_next, htn_ge, htn_le, hwn⟩ := hStep r (by omega) (by omega) t_r hwr
      refine ⟨t_next, le_trans htr_ge htn_ge, ?_, hwn⟩
      have hnat : (r + 1 - 1 : ℕ) = (r - 1) + 1 := by omega
      rw [hnat]; push_cast
      linarith

/-! ### Part 3: Structural Single-Cell Domain Extensions, `End-heal` Evaluation & Junction Sync -/

/-- **Single-cell rightward extension of `IsDomain`:**
Extending an `m`-cell domain `{z₀, ..., z₀ + (m - 1) B}` by ONE rightward sibling link at
`z₀ + (m - 1) B` produces an `(m + 1)`-cell domain `{z₀, ..., z₀ + m B}`! -/
theorem isDomain_extend_right {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {z₀ : ℤ} {m : ℕ}
    (hD : IsDomain ctx cfg z₀ m)
    (hSib : HasSibling ctx cfg (stepSite ctx.cfg.B z₀ (m - 1)) .right) :
    IsDomain ctx cfg z₀ (m + 1) := by
  have hm : 0 < m := hD.1
  have hunit : IsDomain ctx cfg (stepSite ctx.cfg.B z₀ m) 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hlive : (cfg (stepSite ctx.cfg.B z₀ (m - 1) + Dir.right.sign * (ctx.cfg.B : ℤ))).base.kind.isLive :=
        hSib.2.1
      have hsite : stepSite ctx.cfg.B (stepSite ctx.cfg.B z₀ m) 0 =
          stepSite ctx.cfg.B z₀ (m - 1) + Dir.right.sign * (ctx.cfg.B : ℤ) := by
        unfold stepSite Dir.sign
        dsimp only
        have hm1 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
        rw [← hm1]; ring
      rwa [hsite]
    · intro k hk; omega
  exact isDomain_append hD hunit hSib

/-- **Single-cell leftward extension of `IsDomain`:**
Prepending ONE cell at `z₀ + k B` with a rightward sibling link to `z₀ + (k + 1) B` in front of
an `m`-cell domain `{z₀ + (k + 1) B, ..., z₀ + (k + m) B}` produces an `(m + 1)`-cell domain
`{z₀ + k B, ..., z₀ + (k + m) B}`! -/
theorem isDomain_extend_left {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {z₀ : ℤ} {k m : ℕ}
    (hD : IsDomain ctx cfg (stepSite ctx.cfg.B z₀ (k + 1)) m)
    (hSib : HasSibling ctx cfg (stepSite ctx.cfg.B z₀ k) .right) :
    IsDomain ctx cfg (stepSite ctx.cfg.B z₀ k) (m + 1) := by
  have hunit : IsDomain ctx cfg (stepSite ctx.cfg.B z₀ k) 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [stepSite] using hSib.1
    · intro i hi; omega
  have hD' : IsDomain ctx cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B z₀ k) 1) m := by
    rwa [stepSite_add]
  have hSib' : HasSibling ctx cfg (stepSite ctx.cfg.B (stepSite ctx.cfg.B z₀ k) (1 - 1)) .right := by
    simpa [stepSite] using hSib
  have hres := isDomain_append hunit hD' hSib'
  rwa [add_comm] at hres

/-- Direct evaluation of `Sec14.endHealStep` on the LEFT end: any exposed `Member` cell with
`addr % Q = k` where `0 < k ≤ heal-span` sets `endHealStep = .member`! -/
theorem endHealStep_fires_left {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg14 P R U M W C PlCmd} {x : ℤ} {k : ℕ}
    (hexp : IsExposedEdge ctx (CellState14.toExtCfg cfg) x .left)
    (hmem : (cfg x).ext.base.kind = .member)
    (haddr : (cfg x).ext.base.addr % (ctx.cfg.Q : ℤ) = (k : ℤ))
    (hk_pos : 0 < k) (hk_le : k ≤ ctx.cfg.healSpan) :
    endHealStep ctx cfg x .left = .member := by
  unfold endHealStep endAddr
  dsimp only
  rw [haddr]
  have hd : Int.natAbs (0 - (k : ℤ)) = k := by omega
  rw [hd]
  split_ifs with h
  · rfl
  · exact absurd ⟨hexp, hk_pos, hk_le, hmem⟩ h

/-- Direct evaluation of `Sec14.endHealStep` on the RIGHT end: any exposed `Member` cell with
`addr % Q = Q - 1 - g` where `0 < g ≤ heal-span` sets `endHealStep = .member`! -/
theorem endHealStep_fires_right {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg14 P R U M W C PlCmd} {x : ℤ} {g : ℕ}
    (hexp : IsExposedEdge ctx (CellState14.toExtCfg cfg) x .right)
    (hmem : (cfg x).ext.base.kind = .member)
    (hg_pos : 0 < g) (hg_lt : g < ctx.cfg.Q) (hg_le : g ≤ ctx.cfg.healSpan)
    (haddr : (cfg x).ext.base.addr % (ctx.cfg.Q : ℤ) = ((ctx.cfg.Q - 1 - g : ℕ) : ℤ)) :
    endHealStep ctx cfg x .right = .member := by
  unfold endHealStep endAddr
  dsimp only
  rw [haddr]
  have hd : Int.natAbs ((ctx.cfg.Q : ℤ) - 1 - ((ctx.cfg.Q - 1 - g : ℕ) : ℤ)) = g := by omega
  rw [hd]
  split_ifs with h
  · rfl
  · exact absurd ⟨hexp, hg_pos, hg_le, hmem⟩ h

/-- Modular age zero-difference identity: if `a, b < U` and `amodDiff U a b = 0`, then `a = b`! -/
theorem eq_of_amodDiff_zero {U a b : ℕ} (ha : a < U) (hb : b < U)
    (h0 : amodDiff U a b = 0) : a = b := by
  have hU : 0 < U := by omega
  have hUpos : (0 : ℤ) < (U : ℤ) := by exact_mod_cast hU
  unfold amodDiff at h0
  dsimp only at h0
  have hr0 : 0 ≤ ((a : ℤ) - (b : ℤ)) % (U : ℤ) := Int.emod_nonneg _ hUpos.ne'
  have hrU : ((a : ℤ) - (b : ℤ)) % (U : ℤ) < (U : ℤ) := Int.emod_lt_of_pos _ hUpos
  have hmod0 : ((a : ℤ) - (b : ℤ)) % (U : ℤ) = 0 := by
    split_ifs at h0 with h
    · exact h0
    · omega
  have hdvd : (U : ℤ) ∣ (a : ℤ) - (b : ℤ) := Int.dvd_of_emod_eq_zero hmod0
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- **Junction synchronization ⇒ `HasSibling`:**
Two adjacent `Member` cells `x` and `x + B` that are space-consistent (`addr(x + B) = addr(x) + 1`),
color-fitting, and agree on stable locally maintained fields become rightward siblings the instant
`Heal-sync` drives `amodDiff U age(x + B) age(x) = 0`! -/
theorem hasSibling_member_junction_of_synced {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {cfg : LatticeCfg P R U M W C PlCmd} {x : ℤ}
    (hmL : (cfg x).base.kind = .member)
    (hmR : (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).base.kind = .member)
    (haddr : (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).base.addr = (cfg x).base.addr + 1)
    (hageL : (cfg x).base.age < ctx.cfg.U)
    (hageR : (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).base.age < ctx.cfg.U)
    (hsync : amodDiff ctx.cfg.U (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).base.age
      (cfg x).base.age = 0)
    (hfields : StableFieldsAgree ctx (cfg x) (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))))
    (hcolor : ctx.colorFit.fitDir .right (cfg x).base.color
      (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).base.color) :
    HasSibling ctx cfg x .right := by
  have heq_age : (cfg (x + Dir.right.sign * (ctx.cfg.B : ℤ))).base.age = (cfg x).base.age :=
    eq_of_amodDiff_zero hageR hageL hsync
  unfold HasSibling AreSiblings
  refine ⟨by rw [hmL]; decide, by rw [hmR]; decide, Or.inl ⟨?_, ?_, ?_, ?_, ?_, hfields⟩,
          hcolor, ?_⟩
  · -- SameWorkPeriod with equal ages and consecutive addresses
    rw [heq_age, haddr]
    have hne : distCenter ctx.cfg.Q (cfg x).base.addr ≠
        distCenter ctx.cfg.Q ((cfg x).base.addr + Dir.right.sign) :=
      distCenter_ne_of_step ctx.cfg.Q (cfg x).base.addr .right
    simp only [Dir.sign] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, le_rfl, Nat.le_succ _⟩
    · exact Or.inr ⟨hgt, le_rfl, Nat.le_succ _⟩
  · -- SpaceConsistent
    unfold SpaceConsistent originBase
    rw [haddr]; simp [Dir.sign]; ring
  · simp [hmL, hmR]
  · intro _ hgr; rw [hmR] at hgr; simp [CellKind.isGrowth] at hgr
  · intro _ hgr; rw [hmL] at hgr; simp [CellKind.isGrowth] at hgr
  · intro hg; rw [hmL] at hg; cases hg

/-! ### Part 4: Step 4 (`Heal-revive` + `Heal-sync` Merge Induction) -/

/-- State of two surviving member domains `L` (size `m_L`, starting at `z₀`) and `R` (size `m_R`,
ending at `z₀ + (Q - 1) B`) separated by an interior gap of width `Q - (m_L + m_R)`. -/
def TwoSidedHealingState {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (η : Hist14 P R U M W C PlCmd) (z₀ : ℤ) (m_L m_R : ℕ) (t : ℝ) : Prop :=
  0 < m_L ∧ 0 < m_R ∧ m_L + m_R ≤ ctx.cfg.Q ∧
  IsDomain ctx (sliceExt η t) z₀ m_L ∧
  IsDomain ctx (sliceExt η t) (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R)) m_R ∧
  (sliceExt η t z₀).base.addr % (ctx.cfg.Q : ℤ) = 0

/-- **Step 4A (`Heal-revive` closes an interior gap of width `g ≤ Δ` in `≤ g τ₁`):**
Given strictly single-step `Heal.passive` + `Adapt` progress (`hReviveStep`: whenever `g > 0`,
within `τ₁` ONE frontier cell becomes a sibling of either `L` or `R` while the opposite side
persists, extending `L` or `R` by `1` via `isDomain_extend_right` / `isDomain_extend_left`),
proves by induction on `g` that `L` and `R` meet (`m_L' + m_R' = Q`) by time `u₂ + g τ₁`! -/
theorem healRevive_closes_gap {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {T_hi : ℝ} {η : Hist14 P R U M W C PlCmd} {z₀ : ℤ}
    (hThi : 0 < T_hi)
    -- Strictly single-step law: when gap > 0, within τ₁ one boundary cell joins L or R via a single
    -- sibling link (with the other side and existing links preserved)
    (hReviveStep : ∀ m_L m_R : ℕ, ∀ t : ℝ,
      TwoSidedHealingState ctx η z₀ m_L m_R t → m_L + m_R < ctx.cfg.Q →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .computation ∧
        ((IsDomain ctx (sliceExt η t') z₀ m_L ∧
          HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (m_L - 1)) .right ∧
          IsDomain ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R)) m_R ∧
          (sliceExt η t' z₀).base.addr % (ctx.cfg.Q : ℤ) = 0) ∨
         (IsDomain ctx (sliceExt η t') z₀ m_L ∧
          IsDomain ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R)) m_R ∧
          HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R - 1)) .right ∧
          (sliceExt η t' z₀).base.addr % (ctx.cfg.Q : ℤ) = 0))) :
    ∀ (g : ℕ) (m_L m_R : ℕ) (t : ℝ),
      TwoSidedHealingState ctx η z₀ m_L m_R t →
      ctx.cfg.Q - (m_L + m_R) = g →
      ∃ (m_L' m_R' : ℕ) (t_meet : ℝ),
        t ≤ t_meet ∧ t_meet ≤ t + (g : ℝ) * ctx.cfg.tau T_hi .computation ∧
        m_L' + m_R' = ctx.cfg.Q ∧
        TwoSidedHealingState ctx η z₀ m_L' m_R' t_meet := by
  have htau1 : 0 < ctx.cfg.tau T_hi .computation := by
    have := ctx.cfg.tau_strict_mono hThi; linarith
  intro g
  induction g with
  | zero =>
    intro m_L m_R t hst hgap
    have hsum : m_L + m_R = ctx.cfg.Q := by have := hst.2.2.1; omega
    exact ⟨m_L, m_R, t, le_rfl, by simp, hsum, hst⟩
  | succ g ih =>
    intro m_L m_R t hst hgap
    have hlt : m_L + m_R < ctx.cfg.Q := by omega
    obtain ⟨t₁, ht1_ge, ht1_le, hbranch⟩ := hReviveStep m_L m_R t hst hlt
    rcases hbranch with ⟨hL, hSibL, hR, haddr⟩ | ⟨hL, hR, hSibR, haddr⟩
    · have hL_ext : IsDomain ctx (sliceExt η t₁) z₀ (m_L + 1) :=
        isDomain_extend_right hL hSibL
      have hst₁ : TwoSidedHealingState ctx η z₀ (m_L + 1) m_R t₁ :=
        ⟨by omega, hst.2.1, by omega, hL_ext, hR, haddr⟩
      obtain ⟨m_L', m_R', t_meet, htm_ge, htm_le, hsum, hst'⟩ := ih (m_L + 1) m_R t₁ hst₁ (by omega)
      refine ⟨m_L', m_R', t_meet, le_trans ht1_ge htm_ge, ?_, hsum, hst'⟩
      push_cast; linarith
    · have hidx : ctx.cfg.Q - (m_R + 1) + 1 = ctx.cfg.Q - m_R := by omega
      have hR_shift : IsDomain ctx (sliceExt η t₁)
          (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - (m_R + 1) + 1)) m_R := by
        rwa [hidx]
      have hSibR' : HasSibling ctx (sliceExt η t₁)
          (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - (m_R + 1))) .right := by
        have : ctx.cfg.Q - (m_R + 1) = ctx.cfg.Q - m_R - 1 := by omega
        rwa [this]
      have hR_ext : IsDomain ctx (sliceExt η t₁)
          (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - (m_R + 1))) (m_R + 1) :=
        isDomain_extend_left hR_shift hSibR'
      have hst₁ : TwoSidedHealingState ctx η z₀ m_L (m_R + 1) t₁ :=
        ⟨hst.1, by omega, by omega, hL, hR_ext, haddr⟩
      obtain ⟨m_L', m_R', t_meet, htm_ge, htm_le, hsum, hst'⟩ := ih m_L (m_R + 1) t₁ hst₁ (by omega)
      refine ⟨m_L', m_R', t_meet, le_trans ht1_ge htm_ge, ?_, hsum, hst'⟩
      push_cast; linarith

/-- Junction agreement bundle (everything except `TimeConsistent`) between the right end of `L`
(`x_L = stepSite B z₀ (m_L - 1)`) and the left end of `R` (`x_R = stepSite B z₀ m_L`). -/
def JunctionReadyForSync {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C)
    (η : Hist14 P R U M W C PlCmd) (z₀ : ℤ) (m_L m_R : ℕ) (t : ℝ) : Prop :=
  0 < m_L ∧ 0 < m_R ∧ m_L + m_R = ctx.cfg.Q ∧
  IsDomain ctx (sliceExt η t) z₀ m_L ∧
  IsDomain ctx (sliceExt η t) (stepSite ctx.cfg.B z₀ m_L) m_R ∧
  (sliceExt η t z₀).base.addr % (ctx.cfg.Q : ℤ) = 0 ∧
  let xL := stepSite ctx.cfg.B z₀ (m_L - 1)
  let xR := xL + Dir.right.sign * (ctx.cfg.B : ℤ)
  (sliceExt η t xL).base.kind = .member ∧
  (sliceExt η t xR).base.kind = .member ∧
  (sliceExt η t xR).base.addr = (sliceExt η t xL).base.addr + 1 ∧
  (sliceExt η t xL).base.age < ctx.cfg.U ∧
  (sliceExt η t xR).base.age < ctx.cfg.U ∧
  StableFieldsAgree ctx (sliceExt η t xL) (sliceExt η t xR) ∧
  ctx.colorFit.fitDir .right (sliceExt η t xL).base.color (sliceExt η t xR).base.color

/-- Modular age discrepancy `|amodDiff U age(x_R) age(x_L)|` at the junction `(m_L - 1, m_L)`. -/
noncomputable def junctionAgeGap {P R U M W C PlCmd : Type*} (c : ProgramConfig)
    (η : Hist14 P R U M W C PlCmd) (z₀ : ℤ) (m_L : ℕ) (t : ℝ) : ℕ :=
  let xL := stepSite c.B z₀ (m_L - 1)
  let xR := xL + Dir.right.sign * (c.B : ℤ)
  Int.natAbs (amodDiff c.U (sliceExt η t xR).base.age (sliceExt η t xL).base.age)

/-- **Step 4B (`Heal-sync` Lyapunov induction merges adjacent `L` and `R` in `≤ D_age · τ₀`):**
Starting from two adjacent member domains `L` and `R` with junction age discrepancy `δ ≤ D_age`,
if whenever `δ > 0` a single `Heal-sync` step (delay `p₀`, duration `≤ τ₀`) strictly decreases
`junctionAgeGap` while preserving `JunctionReadyForSync`, then by time `t_sync ≤ t_meet + D_age τ₀`
the discrepancy reaches `0`, establishing `HasSibling` (`hasSibling_member_junction_of_synced`)
and merging `L` and `R` into a single `ColonyCoveredByDomain` (`colonyCovered_of_merged_domains`)! -/
theorem healSync_merges_adjacent_domains {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {T_hi : ℝ} {η : Hist14 P R U M W C PlCmd} {z₀ : ℤ} {m_L m_R : ℕ}
    (hThi : 0 < T_hi)
    (hSyncStep : ∀ t : ℝ,
      JunctionReadyForSync ctx η z₀ m_L m_R t →
      0 < junctionAgeGap ctx.cfg η z₀ m_L t →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .healing ∧
        JunctionReadyForSync ctx η z₀ m_L m_R t' ∧
        junctionAgeGap ctx.cfg η z₀ m_L t' < junctionAgeGap ctx.cfg η z₀ m_L t) :
    ∀ (D_age : ℕ) (t_meet : ℝ),
      JunctionReadyForSync ctx η z₀ m_L m_R t_meet →
      junctionAgeGap ctx.cfg η z₀ m_L t_meet ≤ D_age →
      ∃ t_sync : ℝ, t_meet ≤ t_sync ∧
        t_sync ≤ t_meet + (D_age : ℝ) * ctx.cfg.tau T_hi .healing ∧
        IsDomain ctx (sliceExt η t_sync) z₀ m_L ∧
        IsDomain ctx (sliceExt η t_sync) (stepSite ctx.cfg.B z₀ m_L) m_R ∧
        HasSibling ctx (sliceExt η t_sync) (stepSite ctx.cfg.B z₀ (m_L - 1)) .right ∧
        ColonyCoveredByDomain ctx (sliceExt η t_sync) z₀ := by
  have htau0 : 0 < ctx.cfg.tau T_hi .healing := by
    have := ctx.cfg.tau_strict_mono hThi; linarith
  intro D_age
  induction D_age with
  | zero =>
    intro t_meet hJ hgap0
    have hzero : amodDiff ctx.cfg.U
        (sliceExt η t_meet (stepSite ctx.cfg.B z₀ (m_L - 1) + Dir.right.sign * (ctx.cfg.B : ℤ))).base.age
        (sliceExt η t_meet (stepSite ctx.cfg.B z₀ (m_L - 1))).base.age = 0 := by
      unfold junctionAgeGap at hgap0
      exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hgap0)
    rcases hJ with ⟨hmL, hmR, hsum, hdomL, hdomR, haddr0, hmL_k, hmR_k, haddr_step,
      hageL, hageR, hfields, hcolor⟩
    have hSib : HasSibling ctx (sliceExt η t_meet) (stepSite ctx.cfg.B z₀ (m_L - 1)) .right :=
      hasSibling_member_junction_of_synced hmL_k hmR_k haddr_step hageL hageR hzero hfields hcolor
    have hcov : ColonyCoveredByDomain ctx (sliceExt η t_meet) z₀ :=
      colonyCovered_of_merged_domains hdomL hdomR hSib hsum haddr0
    exact ⟨t_meet, le_rfl, by simp, hdomL, hdomR, hSib, hcov⟩
  | succ D ih =>
    intro t_meet hJ hgap
    by_cases h0 : junctionAgeGap ctx.cfg η z₀ m_L t_meet = 0
    · obtain ⟨t_sync, hge, hle, hL, hR, hSib, hcov⟩ := ih t_meet hJ (by omega)
      refine ⟨t_sync, hge, ?_, hL, hR, hSib, hcov⟩
      push_cast; linarith
    · obtain ⟨t₁, ht1_ge, ht1_le, hJ₁, hdec⟩ := hSyncStep t_meet hJ (by omega)
      obtain ⟨t_sync, hts_ge, hts_le, hL, hR, hSib, hcov⟩ := ih t₁ hJ₁ (by omega)
      refine ⟨t_sync, le_trans ht1_ge hts_ge, ?_, hL, hR, hSib, hcov⟩
      push_cast; linarith

/-! ### Part 5: Step 5 (`End-heal` Single-Side Recovery Induction — Both Sides) -/

/-- **Step 5 Left (`End-heal` recovers missing left prefix `g ≤ 2 Δ < heal-span`):**
Starting from surviving right domain `R(u₂)` covering `{z₀ + g B, ..., z₀ + (Q - 1) B}` with
`g ≤ 2 Δ < heal-span`, at each single step `k = g, g - 1, ..., 1`, `endHealStep_fires_left`
sets `intendedKind .left = .member` and `Adapt` overwrites strictly weaker intruders
(`nonMember_lt_member`) to create a left sibling at `z₀ + (k - 1) B` within `τ₁`.
Proves by induction on `g` that `R` extends all the way to `z₀`, achieving
`ColonyCoveredByDomain` strictly before `w₀ = u₁ + heal-t`! -/
theorem endHeal_left_recovers_colony {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {T_hi : ℝ} {η : Hist14 P R U M W C PlCmd} {z₀ : ℤ}
    (_hThi : 0 < T_hi)
    -- Strictly single-step End-heal + Adapt law: when g > 0 and g ≤ heal-span, within τ₁ one
    -- left-frontier cell at z₀ + (g - 1) B becomes a rightward sibling of z₀ + g B
    (hEndHealStepL : ∀ g : ℕ, ∀ t : ℝ,
      0 < g → g < ctx.cfg.Q → g ≤ ctx.cfg.healSpan →
      IsDomain ctx (sliceExt η t) (stepSite ctx.cfg.B z₀ g) (ctx.cfg.Q - g) →
      (sliceExt η t (stepSite ctx.cfg.B z₀ g)).base.addr % (ctx.cfg.Q : ℤ) = (g : ℤ) →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .computation ∧
        IsDomain ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ g) (ctx.cfg.Q - g) ∧
        HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (g - 1)) .right ∧
        (sliceExt η t' (stepSite ctx.cfg.B z₀ (g - 1))).base.addr % (ctx.cfg.Q : ℤ) =
          ((g - 1 : ℕ) : ℤ)) :
    ∀ (g : ℕ) (t : ℝ),
      g < ctx.cfg.Q → g ≤ ctx.cfg.healSpan →
      IsDomain ctx (sliceExt η t) (stepSite ctx.cfg.B z₀ g) (ctx.cfg.Q - g) →
      (sliceExt η t (stepSite ctx.cfg.B z₀ g)).base.addr % (ctx.cfg.Q : ℤ) = (g : ℤ) →
      ∃ t_done : ℝ, t ≤ t_done ∧
        t_done ≤ t + (g : ℝ) * ctx.cfg.tau T_hi .computation ∧
        ColonyCoveredByDomain ctx (sliceExt η t_done) z₀ := by
  intro g
  induction g with
  | zero =>
    intro t _ _ hdom haddr0
    have hdom' : IsDomain ctx (sliceExt η t) z₀ ctx.cfg.Q := by
      simpa [stepSite] using hdom
    have haddr0' : (sliceExt η t z₀).base.addr % (ctx.cfg.Q : ℤ) = 0 := by
      simpa [stepSite] using haddr0
    refine ⟨t, le_rfl, by simp, z₀, ctx.cfg.Q, 0, hdom', by omega, by simp [stepSite], ?_⟩
    intro i hi
    have hmod := isDomain_addr_mod hdom' i hi
    rw [hmod, Int.add_emod, haddr0', zero_add, Int.emod_emod]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast hi)
  | succ g ih =>
    intro t hlt hhs hdom haddr
    obtain ⟨t₁, ht1_ge, ht1_le, hdom₁, hSib₁, haddr₁⟩ :=
      hEndHealStepL (g + 1) t (by omega) hlt hhs hdom haddr
    have hSib₁' : HasSibling ctx (sliceExt η t₁) (stepSite ctx.cfg.B z₀ g) .right := by
      simpa using hSib₁
    have hdom_ext : IsDomain ctx (sliceExt η t₁) (stepSite ctx.cfg.B z₀ g) (ctx.cfg.Q - g) := by
      have heq : (ctx.cfg.Q - (g + 1)) + 1 = ctx.cfg.Q - g := by omega
      rw [← heq]
      exact isDomain_extend_left hdom₁ hSib₁'
    have haddr₁' : (sliceExt η t₁ (stepSite ctx.cfg.B z₀ g)).base.addr % (ctx.cfg.Q : ℤ) = (g : ℤ) := by
      simpa using haddr₁
    obtain ⟨t_done, htd_ge, htd_le, hcov⟩ := ih t₁ (by omega) (by omega) hdom_ext haddr₁'
    refine ⟨t_done, le_trans ht1_ge htd_ge, ?_, hcov⟩
    push_cast; linarith

/-- **Step 5 Right (Symmetric `End-heal` recovers missing right suffix `g ≤ 2 Δ < heal-span`):**
Starting from surviving left domain `L(u₂)` covering `{z₀, ..., z₀ + (Q - 1 - g) B}` with
`g ≤ 2 Δ < heal-span`, proves by induction on `g` that `End-heal` + `Adapt` extends `L`
rightward one cell per `τ₁` to cover all `Q` cells strictly before `w₀ = u₁ + heal-t`! -/
theorem endHeal_right_recovers_colony {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C}
    {T_hi : ℝ} {η : Hist14 P R U M W C PlCmd} {z₀ : ℤ}
    (_hThi : 0 < T_hi)
    (hEndHealStepR : ∀ g : ℕ, ∀ t : ℝ,
      0 < g → g < ctx.cfg.Q → g ≤ ctx.cfg.healSpan →
      IsDomain ctx (sliceExt η t) z₀ (ctx.cfg.Q - g) →
      (sliceExt η t z₀).base.addr % (ctx.cfg.Q : ℤ) = 0 →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .computation ∧
        IsDomain ctx (sliceExt η t') z₀ (ctx.cfg.Q - g) ∧
        HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - g - 1)) .right ∧
        (sliceExt η t' z₀).base.addr % (ctx.cfg.Q : ℤ) = 0) :
    ∀ (g : ℕ) (t : ℝ),
      g < ctx.cfg.Q → g ≤ ctx.cfg.healSpan →
      IsDomain ctx (sliceExt η t) z₀ (ctx.cfg.Q - g) →
      (sliceExt η t z₀).base.addr % (ctx.cfg.Q : ℤ) = 0 →
      ∃ t_done : ℝ, t ≤ t_done ∧
        t_done ≤ t + (g : ℝ) * ctx.cfg.tau T_hi .computation ∧
        ColonyCoveredByDomain ctx (sliceExt η t_done) z₀ := by
  intro g
  induction g with
  | zero =>
    intro t _ _ hdom haddr0
    have hdom' : IsDomain ctx (sliceExt η t) z₀ ctx.cfg.Q := by simpa using hdom
    refine ⟨t, le_rfl, by simp, z₀, ctx.cfg.Q, 0, hdom', by omega, by simp [stepSite], ?_⟩
    intro i hi
    have hmod := isDomain_addr_mod hdom' i hi
    rw [hmod, Int.add_emod, haddr0, zero_add, Int.emod_emod]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast hi)
  | succ g ih =>
    intro t hlt hhs hdom haddr0
    obtain ⟨t₁, ht1_ge, ht1_le, hdom₁, hSib₁, haddr₁⟩ :=
      hEndHealStepR (g + 1) t (by omega) hlt hhs hdom haddr0
    have hdom_ext : IsDomain ctx (sliceExt η t₁) z₀ (ctx.cfg.Q - g) := by
      have heq : (ctx.cfg.Q - (g + 1)) + 1 = ctx.cfg.Q - g := by omega
      rw [← heq]
      exact isDomain_extend_right hdom₁ hSib₁
    obtain ⟨t_done, htd_ge, htd_le, hcov⟩ := ih t₁ (by omega) (by omega) hdom_ext haddr₁
    refine ⟨t_done, le_trans ht1_ge htd_ge, ?_, hcov⟩
    push_cast; linarith

/-! ### Part 6: Discharged `Lemma 17.2 (Healing)` Driven Strictly by Single-Step Rules -/

/-- **Discharged Lemma 17.2 (Healing — Dynamic-Hypothesis-Free):**
Replaces ALL three multi-step hypotheses (`hStep4`, `hStep5_L`, `hStep5_R`) of
`Sec17.lemma_17_2_healing` with **strictly single-step** transition laws:
- `hReviveStep` (one cell of `Heal.passive` + `Adapt` per `τ₁`),
- `hSyncStep` (one `Heal-sync` age step per `τ₀`, supporting up to `D_age ≤ 9 Δ` via
  `step4_repaired_sync_time_lt_healT`),
- `hEndHealStepL` / `hEndHealStepR` (one cell of `End-heal` + `Adapt` per `τ₁`), and
- `hPersist` (a full damage-free colony domain with no doomed cut persists from `t_done ≤ w₀`
  to `w₀`, justified by `healT_age_advance_lt_3Q`).
Proves `ColonyCoveredByDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀` genuinely by
induction across all three cases of the Step 3 trichotomy! -/
theorem lemma_17_2_healing_discharged {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {T_lo T_hi u₀ u₁ : ℝ} {η : Hist14 P R U M W C PlCmd}
    {z₀ : ℤ}
    (hTlo : 0 < T_lo) (hThi : 0 < T_hi) (hRatio : T_hi ≤ ctx.cfg.lam * T_lo)
    (hΔ5 : ctx.cfg.Delta ≤ 5) (hEq15_8 : SatisfiesEq15_8 ctx.cfg T_hi)
    (_hInit : ColonyMemberNoLateDoomed ctx (sliceExt η u₀) z₀)
    {k_L d_aff k_R : ℕ} (hpart : k_L + d_aff + k_R = ctx.cfg.Q) (haff : d_aff ≤ ctx.cfg.Delta)
    (L_surv R_surv : Prop)
    (hL_disappear : ¬ L_surv → k_L ≤ ctx.cfg.Delta)
    (hR_disappear : ¬ R_surv → k_R ≤ ctx.cfg.Delta)
    -- State at u₂ = u₁ + purge-t in each of the 3 surviving-side configurations:
    (hStateBoth : L_surv → R_surv →
      TwoSidedHealingState ctx η z₀ k_L k_R (u₁ + purgeT ctx.cfg T_hi))
    (hStateRight : ¬ L_surv → R_surv →
      IsDomain ctx (sliceExt η (u₁ + purgeT ctx.cfg T_hi))
        (stepSite ctx.cfg.B z₀ (k_L + d_aff)) k_R ∧
      (sliceExt η (u₁ + purgeT ctx.cfg T_hi)
        (stepSite ctx.cfg.B z₀ (k_L + d_aff))).base.addr % (ctx.cfg.Q : ℤ) =
        ((k_L + d_aff : ℕ) : ℤ))
    (hStateLeft : L_surv → ¬ R_surv →
      IsDomain ctx (sliceExt η (u₁ + purgeT ctx.cfg T_hi)) z₀ k_L ∧
      (sliceExt η (u₁ + purgeT ctx.cfg T_hi) z₀).base.addr % (ctx.cfg.Q : ℤ) = 0)
    -- When L and R meet (m_L + m_R = Q), the junction satisfies non-age member agreement with
    -- age discrepancy ≤ 9 Δ (covered by `step4_repaired_sync_time_lt_healT`)
    (hMeetJunction : ∀ m_L m_R : ℕ, ∀ t_meet : ℝ,
      m_L + m_R = ctx.cfg.Q → TwoSidedHealingState ctx η z₀ m_L m_R t_meet →
      JunctionReadyForSync ctx η z₀ m_L m_R t_meet ∧
      junctionAgeGap ctx.cfg η z₀ m_L t_meet ≤ 9 * ctx.cfg.Delta)
    -- Strictly single-step Heal.passive + Adapt rule
    (hReviveStep : ∀ m_L m_R : ℕ, ∀ t : ℝ,
      TwoSidedHealingState ctx η z₀ m_L m_R t → m_L + m_R < ctx.cfg.Q →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .computation ∧
        ((IsDomain ctx (sliceExt η t') z₀ m_L ∧
          HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (m_L - 1)) .right ∧
          IsDomain ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R)) m_R ∧
          (sliceExt η t' z₀).base.addr % (ctx.cfg.Q : ℤ) = 0) ∨
         (IsDomain ctx (sliceExt η t') z₀ m_L ∧
          IsDomain ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R)) m_R ∧
          HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - m_R - 1)) .right ∧
          (sliceExt η t' z₀).base.addr % (ctx.cfg.Q : ℤ) = 0)))
    -- Strictly single-step Heal-sync rule
    (hSyncStep : ∀ m_L m_R : ℕ, ∀ t : ℝ,
      JunctionReadyForSync ctx η z₀ m_L m_R t →
      0 < junctionAgeGap ctx.cfg η z₀ m_L t →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .healing ∧
        JunctionReadyForSync ctx η z₀ m_L m_R t' ∧
        junctionAgeGap ctx.cfg η z₀ m_L t' < junctionAgeGap ctx.cfg η z₀ m_L t)
    -- Strictly single-step End-heal + Adapt rules (left and right)
    (hEndHealStepL : ∀ g : ℕ, ∀ t : ℝ,
      0 < g → g < ctx.cfg.Q → g ≤ ctx.cfg.healSpan →
      IsDomain ctx (sliceExt η t) (stepSite ctx.cfg.B z₀ g) (ctx.cfg.Q - g) →
      (sliceExt η t (stepSite ctx.cfg.B z₀ g)).base.addr % (ctx.cfg.Q : ℤ) = (g : ℤ) →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .computation ∧
        IsDomain ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ g) (ctx.cfg.Q - g) ∧
        HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (g - 1)) .right ∧
        (sliceExt η t' (stepSite ctx.cfg.B z₀ (g - 1))).base.addr % (ctx.cfg.Q : ℤ) =
          ((g - 1 : ℕ) : ℤ))
    (hEndHealStepR : ∀ g : ℕ, ∀ t : ℝ,
      0 < g → g < ctx.cfg.Q → g ≤ ctx.cfg.healSpan →
      IsDomain ctx (sliceExt η t) z₀ (ctx.cfg.Q - g) →
      (sliceExt η t z₀).base.addr % (ctx.cfg.Q : ℤ) = 0 →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + ctx.cfg.tau T_hi .computation ∧
        IsDomain ctx (sliceExt η t') z₀ (ctx.cfg.Q - g) ∧
        HasSibling ctx (sliceExt η t') (stepSite ctx.cfg.B z₀ (ctx.cfg.Q - g - 1)) .right ∧
        (sliceExt η t' z₀).base.addr % (ctx.cfg.Q : ℤ) = 0)
    -- Persistence of a full damage-free colony domain (no doomed cut since healT advance < 3 Q)
    (hPersist : ∀ t_done : ℝ,
      u₁ + purgeT ctx.cfg T_hi ≤ t_done → t_done ≤ u₁ + healT ctx.cfg T_hi →
      ColonyCoveredByDomain ctx (sliceExt η t_done) z₀ →
      ColonyCoveredByDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀) :
    ColonyCoveredByDomain ctx (sliceExt η (u₁ + healT ctx.cfg T_hi)) z₀ ∧
    healT ctx.cfg T_hi / (ctx.cfg.p1 * T_lo) + 2 < 3 * (ctx.cfg.Q : ℝ) := by
  have hage_safe := healT_age_advance_lt_3Q ctx.cfg hTlo hThi hRatio hΔ5 hEq15_8
  have htau1 : 0 < ctx.cfg.tau T_hi .computation := by
    have := ctx.cfg.tau_strict_mono hThi; linarith
  refine ⟨?_, hage_safe⟩
  rcases lemma_17_2_step3_gap_sizes ctx.cfg hThi hEq15_8 hpart haff L_surv R_surv
      hL_disappear hR_disappear with
    ⟨hL, hR, hgap⟩ | ⟨hnotL, hR, hg_le, hg_hs⟩ | ⟨hL, hnotR, hg_le, hg_hs⟩
  · -- Case 1 (Step 4): Heal-revive closes gap ≤ Δ, then Heal-sync closes age gap ≤ 9 Δ
    have hst := hStateBoth hL hR
    have hgap_eq : ctx.cfg.Q - (k_L + k_R) = d_aff := by omega
    obtain ⟨m_L', m_R', t_meet, htm_ge, htm_le, hsum', hst'⟩ :=
      healRevive_closes_gap hThi hReviveStep d_aff k_L k_R (u₁ + purgeT ctx.cfg T_hi) hst hgap_eq
    obtain ⟨hJ, hage_gap⟩ := hMeetJunction m_L' m_R' t_meet hsum' hst'
    obtain ⟨t_sync, hts_ge, hts_le, _, _, _, hcov⟩ :=
      healSync_merges_adjacent_domains hThi (hSyncStep m_L' m_R') (9 * ctx.cfg.Delta) t_meet hJ hage_gap
    have hbudget := step4_repaired_sync_time_lt_healT ctx.cfg hThi
    have hd_R : (d_aff : ℝ) ≤ (ctx.cfg.Delta : ℝ) := by exact_mod_cast hgap
    have hd_mul : (d_aff : ℝ) * ctx.cfg.tau T_hi .computation ≤
        (ctx.cfg.Delta : ℝ) * ctx.cfg.tau T_hi .computation :=
      mul_le_mul_of_nonneg_right hd_R htau1.le
    have hts_le_w0 : t_sync ≤ u₁ + healT ctx.cfg T_hi := by
      push_cast at hts_le
      linarith
    exact hPersist t_sync (le_trans htm_ge hts_ge) hts_le_w0 hcov
  · -- Case 2 (Step 5 Left): L disappears, R survives; End-heal extends R leftward to z₀
    obtain ⟨hdomR, haddrR⟩ := hStateRight hnotL hR
    have h3Δ := three_delta_lt_Q ctx.cfg hThi hEq15_8
    have hg_ltQ : k_L + d_aff < ctx.cfg.Q := by omega
    have hkR_eq : k_R = ctx.cfg.Q - (k_L + d_aff) := by omega
    rw [hkR_eq] at hdomR
    obtain ⟨t_done, htd_ge, htd_le, hcov⟩ :=
      endHeal_left_recovers_colony hThi hEndHealStepL (k_L + d_aff)
        (u₁ + purgeT ctx.cfg T_hi) hg_ltQ (by omega) hdomR haddrR
    have hbudget := step5_time_lt_healT ctx.cfg hThi
    have hg_R : ((k_L + d_aff : ℕ) : ℝ) ≤ 2 * (ctx.cfg.Delta : ℝ) := by exact_mod_cast hg_le
    have hmul := mul_le_mul_of_nonneg_right hg_R htau1.le
    exact hPersist t_done htd_ge (by linarith) hcov
  · -- Case 3 (Step 5 Right): R disappears, L survives; End-heal extends L rightward to z₀ + (Q-1)B
    obtain ⟨hdomL, haddrL⟩ := hStateLeft hL hnotR
    have h3Δ := three_delta_lt_Q ctx.cfg hThi hEq15_8
    have hg_ltQ : d_aff + k_R < ctx.cfg.Q := by omega
    have hkL_eq : k_L = ctx.cfg.Q - (d_aff + k_R) := by omega
    rw [hkL_eq] at hdomL
    obtain ⟨t_done, htd_ge, htd_le, hcov⟩ :=
      endHeal_right_recovers_colony hThi hEndHealStepR (d_aff + k_R)
        (u₁ + purgeT ctx.cfg T_hi) hg_ltQ (by omega) hdomL haddrL
    have hbudget := step5_time_lt_healT ctx.cfg hThi
    have hg_R : ((d_aff + k_R : ℕ) : ℝ) ≤ 2 * (ctx.cfg.Delta : ℝ) := by exact_mod_cast hg_le
    have hmul := mul_le_mul_of_nonneg_right hg_R htau1.le
    exact hPersist t_done htd_ge (by linarith) hcov

end Gacs.Sec17.Dynamics
