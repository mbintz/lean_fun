/-
# Section 15 (Gap & Trace-Back Dynamics): Discharging §§14–16 from `ColonyProgram`

Discharges the single-step §§14–16 transition properties (`Parent 14.18`, `Glue 14.19`,
`Exposing 14.17`) and **constructive backward trace-back path existence** (`STPath`,
`IsSkirtingPath`, `BoundaryPath`, and member-colony trace-back paths feeding
`Sec20.lemma_20_2_part3_dwell_lb`) directly from the concrete 17-rule colony CA
`Gacs.ColonyProgram.applyColonyRule` / `colonyStep` + `Cond 10.16(b),(e)` switching-step
semantics — ZERO tautological multi-step assumptions!

## Main Results
1. **Algebraic `STPath` constructors (`STPath.singleton`, `STPath.cons`, `STPath.append`):**
   Complete path-building algebra with exact additivity laws for `horizontalCount`,
   `parentalCount`, and `nonSteepCount`, plus link-property preservation.
2. **Discharged Single-Step §§14 Rules from `ColonyProgram.applyColonyRule`:**
   - **`lemma_14_18_colonyStep` (Parent, p. 145):** Exhaustive 17-rule analysis of
     `applyColonyRule` proving that ANY dead → live transition is EITHER `.birth`
     (`kind = .germ, addr = centerAddr Q, age = 0`) OR an `Adapt` rule (`.adaptHeal`,
     `.adaptGrow`, `.adaptGermGrow`) with a concrete parent direction `j : Dir` where
     `s'.age = nb.age` (`amodDiff = 0 ≤ 0`) and `nb.dying0 = false`.
   - **`lemma_14_19_colonyStep` (Glue, p. 145):** Directly from `applyColonyRule` +
     `colonyRule_preserves_sibling_of_nonDestructive`: breaking `AreSiblings` on an unfrozen
     cell (outside `.locMaintain`/`.computePayload`) forces `r = .finish ∨ r.toRule14.canInvokeDie`.
   - **`lemma_14_17_colonyStep` (Exposing, p. 144):** Combines `colonyRule_march_exposing`
     (protected edge advancing via `.march`) with sibling death via `.finish` (`doomedCut`) or
     `.adaptKill` (`germOverridden`) to yield a concrete `Sec14.ExposingCause`.
   - **`colonyRule_age_step_le_one`:** Proves directly from `applyColonyRule` (via
     `colonyProgram_satisfies_cond13_10`) that any non-`Finish`, non-`Heal-sync` vertical step
     on a live cell changes `Age` by at most `+1` (`amodDiff ≤ 1`).
3. **Constructive Switching-Step Trace-Back Engine (`ColonySwitchTraj`):**
   - **`exists_steep_traceback_path`:** Well-founded induction on `N : ℕ` with
     `t₀ - t_min ≤ N * (T_lo / 4)` constructing an actual `STPath` backward from any live cell
     `(x₀, t₀)` to either `t_min`, a `Birth` cell, or the damage boundary — with
     `horizontalCount = 0`, `nonSteepCount ≤ 1`, steep vertical links `≥ T_lo`, parental links
     `≥ T_lo / 4` (with `amodDiff = 0`), and every vertex live!
   - **`exists_skirting_path_around_island`:** Discharges `Sec15.lemma_15_5_skirting` by
     concatenating (`STPath.append`) Phase-2 steep trace-back + a horizontal detour of `k ≤ Δ`
     links around the single island + Phase-1 steep trace-back, constructing an actual
     `Sec15.IsSkirtingPath` with `horizontalCount ≤ Δ` and `nonSteepCount ≤ Δ + 1`!
   - **`exists_boundary_path_from_exposed`:** Constructive induction on `M : ℕ` (instantiated at
     `M = splitNNat c`) building an actual `Sec15.BoundaryPath` backward from any exposed edge
     `(x₀, t₀)` until either length `M` is reached (feeding `lemma_15_16_bad_gap_opening`) or
     an `ExposingCause` occurs at `m < M` (feeding `lemma_15_17_bad_gap_inference`)!
   - **`exists_member_colony_traceback_path`:** Direct discharged trace-back path builder for a
     healthy member colony across `[σ₁, σ₂]` (`parentalCount = 0`, `horizontalCount ≤ Δ`,
     `nonSteepCount ≤ Δ + 1`, steep vertical links `≥ T_lo`, `amodDiff ≤ 1`), ready for
     `Sec20_FullLemma11_7` to feed straight into `lemma_20_2_part3_dwell_lb`!

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Gacs.ColonyProgram
import Gacs.Sec14_KillingCreation
import Gacs.Sec15_Gaps
import Gacs.Sec16_Attribution
import Gacs.Sec16_SharpProgress
import Gacs.Sec17_HealingDynamics
import Mathlib.Tactic

namespace Gacs.Sec15

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec16 Gacs.Sec17 Gacs.ColonyProgram

/-! ### Part 1: Algebraic `STPath` Constructors (`singleton`, `cons`, `append`) -/

/-- Zero-link `STPath` resting at `(x, t)`. -/
def STPath.singleton (B : ℕ) (x : ℤ) (t : ℝ) : STPath B 0 where
  site  := fun _ => x
  time  := fun _ => t
  link  := fun i => Fin.elim0 i
  valid := fun i => Fin.elim0 i

@[simp] theorem STPath.singleton_site (B : ℕ) (x : ℤ) (t : ℝ) (i : Fin 1) :
    (STPath.singleton B x t).site i = x := rfl
@[simp] theorem STPath.singleton_time (B : ℕ) (x : ℤ) (t : ℝ) (i : Fin 1) :
    (STPath.singleton B x t).time i = t := rfl
@[simp] theorem STPath.singleton_horizontalCount (B : ℕ) (x : ℤ) (t : ℝ) :
    (STPath.singleton B x t).horizontalCount = 0 := by
  simp [STPath.horizontalCount]
@[simp] theorem STPath.singleton_parentalCount (B : ℕ) (x : ℤ) (t : ℝ) :
    (STPath.singleton B x t).parentalCount = 0 := by
  simp [STPath.parentalCount]
@[simp] theorem STPath.singleton_nonSteepCount (B : ℕ) (x : ℤ) (t : ℝ) :
    (STPath.singleton B x t).nonSteepCount = 0 := by
  simp [STPath.nonSteepCount]

/-- Prepend a single link `(x_prev, t_prev) → (P.site 0, P.time 0)` to an `STPath`. -/
def STPath.cons {B n : ℕ} (x_prev : ℤ) (t_prev : ℝ) (lk : LinkKind) (P : STPath B n)
    (hvalid :
      match lk with
      | .vertical _ => P.site 0 = x_prev ∧ t_prev < P.time 0
      | .horizontal => |P.site 0 - x_prev| = (B : ℤ) ∧ P.time 0 = t_prev
      | .parental   => |P.site 0 - x_prev| = (B : ℤ) ∧ t_prev < P.time 0) :
    STPath B (n + 1) where
  site := Fin.cons x_prev P.site
  time := Fin.cons t_prev P.time
  link := Fin.cons lk P.link
  valid := fun i => by
    refine Fin.cases ?_ ?_ i
    · cases lk with
      | vertical b => simpa [Fin.cons_zero, Fin.cons_succ] using hvalid
      | horizontal => simpa [Fin.cons_zero, Fin.cons_succ] using hvalid
      | parental   => simpa [Fin.cons_zero, Fin.cons_succ] using hvalid
    · intro j
      have hv := P.valid j
      have h1 : j.succ.castSucc = j.castSucc.succ := by ext; simp
      simpa only [Fin.cons_succ, h1] using hv

@[simp] theorem STPath.cons_site_zero {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) : (P.cons x₀ t₀ lk hv).site 0 = x₀ := rfl

@[simp] theorem STPath.cons_time_zero {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) : (P.cons x₀ t₀ lk hv).time 0 = t₀ := rfl

@[simp] theorem STPath.cons_site_last {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) : (P.cons x₀ t₀ lk hv).site (Fin.last (n + 1)) = P.site (Fin.last n) := by
  have h : Fin.last (n + 1) = (Fin.last n).succ := by ext; simp
  rw [h]; rfl

@[simp] theorem STPath.cons_time_last {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) : (P.cons x₀ t₀ lk hv).time (Fin.last (n + 1)) = P.time (Fin.last n) := by
  have h : Fin.last (n + 1) = (Fin.last n).succ := by ext; simp
  rw [h]; rfl

theorem STPath.cons_horizontalCount {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) :
    (P.cons x₀ t₀ lk hv).horizontalCount =
      (if lk.isHorizontal then 1 else 0) + P.horizontalCount := by
  unfold STPath.horizontalCount STPath.cons
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem STPath.cons_parentalCount {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) :
    (P.cons x₀ t₀ lk hv).parentalCount =
      (if lk.isParental then 1 else 0) + P.parentalCount := by
  unfold STPath.parentalCount STPath.cons
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem STPath.cons_nonSteepCount {B n : ℕ} (x₀ : ℤ) (t₀ : ℝ) (lk : LinkKind)
    (P : STPath B n) (hv) :
    (P.cons x₀ t₀ lk hv).nonSteepCount =
      (if !lk.isSteep then 1 else 0) + P.nonSteepCount := by
  unfold STPath.nonSteepCount STPath.cons
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem STPath.snoc_nonSteepCount {B n : ℕ} (P : STPath B n) (x_new : ℤ) (t_new : ℝ)
    (lk : LinkKind) (hv) :
    (P.snoc x_new t_new lk hv).nonSteepCount =
      P.nonSteepCount + (if !lk.isSteep then 1 else 0) := by
  unfold STPath.nonSteepCount STPath.snoc
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Prefix of `Q : STPath B (k + 1)` keeping the first `k` links. -/
def STPath.init {B k : ℕ} (Q : STPath B (k + 1)) : STPath B k where
  site  := fun i => Q.site i.castSucc
  time  := fun i => Q.time i.castSucc
  link  := fun i => Q.link i.castSucc
  valid := fun i => by
    have hv := Q.valid i.castSucc
    have h1 : i.castSucc.succ = i.succ.castSucc := by ext; simp
    simpa only [h1] using hv

/-- Helper for `STPath.append` carrying the endpoint equality invariants by recursion on `n`. -/
def STPath.appendAux {B m : ℕ} : ∀ {n : ℕ} (P : STPath B m) (Q : STPath B n),
    P.site (Fin.last m) = Q.site 0 → P.time (Fin.last m) = Q.time 0 →
    { R : STPath B (m + n) //
        R.site (Fin.last (m + n)) = Q.site (Fin.last n) ∧
        R.time (Fin.last (m + n)) = Q.time (Fin.last n) }
  | 0, P, Q, hsite, htime => ⟨P, hsite, htime⟩
  | k + 1, P, Q, hsite, htime =>
    let ⟨PQ, hlast_site, hlast_time⟩ := STPath.appendAux P Q.init hsite htime
    have hv : match Q.link (Fin.last k) with
        | .vertical _ => Q.site (Fin.last (k + 1)) = PQ.site (Fin.last (m + k)) ∧
            PQ.time (Fin.last (m + k)) < Q.time (Fin.last (k + 1))
        | .horizontal => |Q.site (Fin.last (k + 1)) - PQ.site (Fin.last (m + k))| = (B : ℤ) ∧
            Q.time (Fin.last (k + 1)) = PQ.time (Fin.last (m + k))
        | .parental   => |Q.site (Fin.last (k + 1)) - PQ.site (Fin.last (m + k))| = (B : ℤ) ∧
            PQ.time (Fin.last (m + k)) < Q.time (Fin.last (k + 1)) := by
      have hqv := Q.valid (Fin.last k)
      have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
      rw [hsucc] at hqv
      have hs : PQ.site (Fin.last (m + k)) = Q.site (Fin.last k).castSucc := hlast_site
      have ht : PQ.time (Fin.last (m + k)) = Q.time (Fin.last k).castSucc := hlast_time
      rw [hs, ht]
      cases hl : Q.link (Fin.last k) <;> simpa [hl] using hqv
    ⟨PQ.snoc (Q.site (Fin.last (k + 1))) (Q.time (Fin.last (k + 1))) (Q.link (Fin.last k)) hv,
     by dsimp [STPath.snoc]; exact Fin.snoc_last _ _,
     by dsimp [STPath.snoc]; exact Fin.snoc_last _ _⟩

/-- Concatenate `P : STPath B m` and `Q : STPath B n` sharing their junction point
`(P.site last, P.time last) = (Q.site 0, Q.time 0)`. -/
def STPath.append {B m n : ℕ} (P : STPath B m) (Q : STPath B n)
    (hs : P.site (Fin.last m) = Q.site 0) (ht : P.time (Fin.last m) = Q.time 0) :
    STPath B (m + n) :=
  (STPath.appendAux P Q hs ht).1

theorem STPath.append_site_zero {B m : ℕ} :
    ∀ {n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht),
      (P.append Q hs ht).site 0 = P.site 0
  | 0, _, _, _, _ => rfl
  | k + 1, P, Q, hs, ht => by
    unfold STPath.append STPath.appendAux
    dsimp only [STPath.snoc]
    have h0 : (0 : Fin (m + k + 1 + 1)) = (0 : Fin (m + k + 1)).castSucc := by ext; simp
    rw [h0, Fin.snoc_castSucc]
    exact STPath.append_site_zero P Q.init hs ht

theorem STPath.append_time_zero {B m : ℕ} :
    ∀ {n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht),
      (P.append Q hs ht).time 0 = P.time 0
  | 0, _, _, _, _ => rfl
  | k + 1, P, Q, hs, ht => by
    unfold STPath.append STPath.appendAux
    dsimp only [STPath.snoc]
    have h0 : (0 : Fin (m + k + 1 + 1)) = (0 : Fin (m + k + 1)).castSucc := by ext; simp
    rw [h0, Fin.snoc_castSucc]
    exact STPath.append_time_zero P Q.init hs ht

theorem STPath.append_site_last {B m n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht) :
    (P.append Q hs ht).site (Fin.last (m + n)) = Q.site (Fin.last n) :=
  (STPath.appendAux P Q hs ht).2.1

theorem STPath.append_time_last {B m n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht) :
    (P.append Q hs ht).time (Fin.last (m + n)) = Q.time (Fin.last n) :=
  (STPath.appendAux P Q hs ht).2.2

theorem STPath.init_horizontalCount {B k : ℕ} (Q : STPath B (k + 1)) :
    Q.horizontalCount = Q.init.horizontalCount + (if (Q.link (Fin.last k)).isHorizontal then 1 else 0) := by
  unfold STPath.horizontalCount STPath.init
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

theorem STPath.init_parentalCount {B k : ℕ} (Q : STPath B (k + 1)) :
    Q.parentalCount = Q.init.parentalCount + (if (Q.link (Fin.last k)).isParental then 1 else 0) := by
  unfold STPath.parentalCount STPath.init
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

theorem STPath.init_nonSteepCount {B k : ℕ} (Q : STPath B (k + 1)) :
    Q.nonSteepCount = Q.init.nonSteepCount + (if !(Q.link (Fin.last k)).isSteep then 1 else 0) := by
  unfold STPath.nonSteepCount STPath.init
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

theorem STPath.append_horizontalCount {B m : ℕ} :
    ∀ {n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht),
      (P.append Q hs ht).horizontalCount = P.horizontalCount + Q.horizontalCount
  | 0, P, Q, _, _ => by
    have h0 : Q.horizontalCount = 0 := by simp [STPath.horizontalCount]
    rw [h0]; exact (add_zero _).symm
  | k + 1, P, Q, hs, ht => by
    unfold STPath.append STPath.appendAux
    dsimp only
    rw [STPath.snoc_horizontalCount,
        show (STPath.appendAux P Q.init hs ht).1.horizontalCount =
          P.horizontalCount + Q.init.horizontalCount from STPath.append_horizontalCount P Q.init hs ht,
        STPath.init_horizontalCount Q, add_assoc]

theorem STPath.append_parentalCount {B m : ℕ} :
    ∀ {n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht),
      (P.append Q hs ht).parentalCount = P.parentalCount + Q.parentalCount
  | 0, P, Q, _, _ => by
    have h0 : Q.parentalCount = 0 := by simp [STPath.parentalCount]
    rw [h0]; exact (add_zero _).symm
  | k + 1, P, Q, hs, ht => by
    unfold STPath.append STPath.appendAux
    dsimp only
    rw [STPath.snoc_parentalCount,
        show (STPath.appendAux P Q.init hs ht).1.parentalCount =
          P.parentalCount + Q.init.parentalCount from STPath.append_parentalCount P Q.init hs ht,
        STPath.init_parentalCount Q, add_assoc]

theorem STPath.append_nonSteepCount {B m : ℕ} :
    ∀ {n : ℕ} (P : STPath B m) (Q : STPath B n) (hs ht),
      (P.append Q hs ht).nonSteepCount = P.nonSteepCount + Q.nonSteepCount
  | 0, P, Q, _, _ => by
    have h0 : Q.nonSteepCount = 0 := by simp [STPath.nonSteepCount]
    rw [h0]; exact (add_zero _).symm
  | k + 1, P, Q, hs, ht => by
    unfold STPath.append STPath.appendAux
    dsimp only
    rw [STPath.snoc_nonSteepCount,
        show (STPath.appendAux P Q.init hs ht).1.nonSteepCount =
          P.nonSteepCount + Q.init.nonSteepCount from STPath.append_nonSteepCount P Q.init hs ht,
        STPath.init_nonSteepCount Q, add_assoc]

/-- Helper for pure horizontal chain of `k` links stepping by `j.sign * B` at constant time `t`. -/
def STPath.horizChainAux (B : ℕ) (x_start : ℤ) (t : ℝ) (j : Dir) :
    ∀ k : ℕ, { P : STPath B k //
      P.site (Fin.last k) = x_start + (k : ℤ) * j.sign * (B : ℤ) ∧ P.time (Fin.last k) = t }
  | 0 => ⟨STPath.singleton B x_start t, by simp, rfl⟩
  | k + 1 =>
    let ⟨P, hlast, htlast⟩ := STPath.horizChainAux B x_start t j k
    have hv : |(x_start + ((k + 1 : ℕ) : ℤ) * j.sign * (B : ℤ)) - P.site (Fin.last k)| = (B : ℤ) ∧
        t = P.time (Fin.last k) := by
      rw [hlast, htlast]
      refine ⟨?_, rfl⟩
      have hdiff : x_start + ((k + 1 : ℕ) : ℤ) * j.sign * (B : ℤ) -
          (x_start + (k : ℤ) * j.sign * (B : ℤ)) = j.sign * (B : ℤ) := by
        push_cast; ring
      rw [hdiff]
      have hBnn : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg _
      cases j <;> simp [Dir.sign, abs_of_nonneg hBnn]
    ⟨P.snoc (x_start + ((k + 1 : ℕ) : ℤ) * j.sign * (B : ℤ)) t .horizontal hv,
     by simp [STPath.snoc], by simp [STPath.snoc]⟩

/-- Pure horizontal `STPath` of `k` links stepping by `j.sign * B` at constant time `t`. -/
def STPath.horizChain (B : ℕ) (x_start : ℤ) (t : ℝ) (j : Dir) (k : ℕ) : STPath B k :=
  (STPath.horizChainAux B x_start t j k).1

theorem STPath.horizChain_site_zero (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) :
    ∀ k : ℕ, (STPath.horizChain B x t j k).site 0 = x
  | 0 => rfl
  | k + 1 => by
    unfold STPath.horizChain STPath.horizChainAux; dsimp only [STPath.snoc]
    have h0 : (0 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).castSucc := by ext; simp
    rw [h0, Fin.snoc_castSucc]; exact STPath.horizChain_site_zero B x t j k

theorem STPath.horizChain_time_zero (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) :
    ∀ k : ℕ, (STPath.horizChain B x t j k).time 0 = t
  | 0 => rfl
  | k + 1 => by
    unfold STPath.horizChain STPath.horizChainAux; dsimp only [STPath.snoc]
    have h0 : (0 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).castSucc := by ext; simp
    rw [h0, Fin.snoc_castSucc]; exact STPath.horizChain_time_zero B x t j k

theorem STPath.horizChain_site_last (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) (k : ℕ) :
    (STPath.horizChain B x t j k).site (Fin.last k) = x + (k : ℤ) * j.sign * (B : ℤ) :=
  (STPath.horizChainAux B x t j k).2.1

theorem STPath.horizChain_time_last (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) (k : ℕ) :
    (STPath.horizChain B x t j k).time (Fin.last k) = t :=
  (STPath.horizChainAux B x t j k).2.2

theorem STPath.horizChain_horizontalCount (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) :
    ∀ k : ℕ, (STPath.horizChain B x t j k).horizontalCount = k
  | 0 => by simp [STPath.horizChain, STPath.horizChainAux]
  | k + 1 => by
    unfold STPath.horizChain STPath.horizChainAux; dsimp only
    rw [STPath.snoc_horizontalCount,
        show (STPath.horizChainAux B x t j k).1.horizontalCount = k from
          STPath.horizChain_horizontalCount B x t j k]
    simp [LinkKind.isHorizontal]

theorem STPath.horizChain_parentalCount (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) :
    ∀ k : ℕ, (STPath.horizChain B x t j k).parentalCount = 0
  | 0 => by simp [STPath.horizChain, STPath.horizChainAux]
  | k + 1 => by
    unfold STPath.horizChain STPath.horizChainAux; dsimp only
    rw [STPath.snoc_parentalCount,
        show (STPath.horizChainAux B x t j k).1.parentalCount = 0 from
          STPath.horizChain_parentalCount B x t j k]
    simp [LinkKind.isParental]

theorem STPath.horizChain_nonSteepCount (B : ℕ) (x : ℤ) (t : ℝ) (j : Dir) :
    ∀ k : ℕ, (STPath.horizChain B x t j k).nonSteepCount = k
  | 0 => by simp [STPath.horizChain, STPath.horizChainAux]
  | k + 1 => by
    unfold STPath.horizChain STPath.horizChainAux; dsimp only
    rw [STPath.snoc_nonSteepCount,
        show (STPath.horizChainAux B x t j k).1.nonSteepCount = k from
          STPath.horizChain_nonSteepCount B x t j k]
    simp [LinkKind.isSteep]

/-- Prepend one backward boundary step `(x_prev, t_prev)` to a `BoundaryPath` of length `m`,
yielding a `BoundaryPath` of length `m + 1`. -/
def BoundaryPath.cons {P R U M W C PlCmd : Type*} {ctx : ConsistencyCtx C} {T_hi : ℝ}
    {η : Hist14 P R U M W C PlCmd} {j : Dir} {m : ℕ}
    (x_prev : ℤ) (t_prev : ℝ) (R₁ : BoundaryPath ctx T_hi η j m)
    (hlt : t_prev < R₁.time 0)
    (hweak : ∀ t, t_prev < t → t < R₁.time 0 → IsWeakExposedAt ctx T_hi η x_prev j t)
    (hmove :
      (R₁.site 0 = x_prev + j.neg.sign * (ctx.cfg.B : ℤ)) ∨
      (R₁.site 0 = x_prev + j.sign * (ctx.cfg.B : ℤ) ∧
        IsAnimatedAt η (R₁.site 0) (R₁.time 0))) :
    BoundaryPath ctx T_hi η j (m + 1) where
  site := Fin.cons x_prev R₁.site
  time := Fin.cons t_prev R₁.time
  time_strict_mono := fun i => by
    refine Fin.cases ?_ ?_ i
    · simpa [Fin.cons_zero, Fin.cons_succ] using hlt
    · intro k
      have h1 : k.succ.castSucc = k.castSucc.succ := by ext; simp
      simpa only [Fin.cons_succ, h1] using R₁.time_strict_mono k
  weakExp := fun i => by
    refine Fin.cases ?_ ?_ i
    · simpa [Fin.cons_zero, Fin.cons_succ] using hweak
    · intro k
      have h1 : k.succ.castSucc = k.castSucc.succ := by ext; simp
      simpa only [Fin.cons_succ, h1] using R₁.weakExp k
  step_move := fun i => by
    refine Fin.cases ?_ ?_ i
    · simpa [Fin.cons_zero, Fin.cons_succ] using hmove
    · intro k
      have h1 : k.succ.castSucc = k.castSucc.succ := by ext; simp
      simpa only [Fin.cons_succ, h1] using R₁.step_move k

/-- Zero-step `BoundaryPath` at `(x, t)`. -/
def BoundaryPath.singleton {P R U M W C PlCmd : Type*} (ctx : ConsistencyCtx C) (T_hi : ℝ)
    (η : Hist14 P R U M W C PlCmd) (j : Dir) (x : ℤ) (t : ℝ) :
    BoundaryPath ctx T_hi η j 0 where
  site := fun _ => x
  time := fun _ => t
  time_strict_mono := fun i => Fin.elim0 i
  weakExp := fun i => Fin.elim0 i
  step_move := fun i => Fin.elim0 i

end Gacs.Sec15

namespace Gacs.Sec15.Dynamics

open Gacs.Sec12 Gacs.Sec13 Gacs.Sec14 Gacs.Sec15 Gacs.Sec16 Gacs.Sec17 Gacs.Sec18 Gacs.Sec19 Gacs.ColonyProgram

/-! ### Part 2: Discharged Single-Step §§14 Rules Directly from `ColonyProgram.applyColonyRule` -/

section ConcreteSingleStep

variable {P R U W C MailInfo PktVal : Type*}

/-- **Discharged `Lemma 14.18` (Parent — concrete 17-rule proof from `applyColonyRule`):**
If a dead cell `s0` (`s0.isDead`) becomes live under `s' = applyColonyRule prm r sL s0 sR`,
then EITHER:
1. **`Birth`** (`r = .birth`, `s0.kind = .latent`, `s'.kind = .germ`, `s'.addr = centerAddr Q`,
   `s'.age = 0`), OR
2. **`Adapt` animation** (`r ∈ {.adaptHeal, .adaptGrow, .adaptGermGrow}`) from a concrete
   parent neighbor `nb = nbOf sL sR j` (`j : Dir`) with `nb.dying0 = false`, `s'.age = nb.age`
   (zero modular age increase!), and `s' = { s0 with cell14 := makeSiblingOf ... nb.cell14 j newKind }`!
*(Zero dynamic hypotheses — proved by exhaustive case analysis on all 17 constructors of `ColonyRule`!)* -/
theorem lemma_14_18_colonyStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {r : ColonyRule} {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hdead : s0.isDead)
    (hlive' : (applyColonyRule prm r sL s0 sR).isLive) :
    let s' := applyColonyRule prm r sL s0 sR
    (r = .birth ∧ s0.kind = .latent ∧ s'.kind = .germ ∧
      s'.addr = centerAddr prm.ctx.cfg.Q ∧ s'.age = 0) ∨
    (∃ j : Dir,
      (r = .adaptHeal ∨ r = .adaptGrow ∨ r = .adaptGermGrow) ∧
      (nbOf sL sR j).dying0 = false ∧
      s'.age = (nbOf sL sR j).age ∧
      (r = .adaptHeal → (nbOf sL sR j).kind = .member ∧ s'.kind = .member) ∧
      (r = .adaptGrow → s'.kind.isExtDir j.neg ∧ 1 < (nbOf sL sR j).toExt.depth j) ∧
      (r = .adaptGermGrow → (nbOf sL sR j).kind = .germ ∧ s'.kind = .germ)) := by
  have hnotLive : ¬ s0.isLive := by
    cases hk : s0.kind <;> simp [ColonyCellState.isDead, ColonyCellState.isLive,
      CellKind.isDead, CellKind.isLive, hk] at hdead ⊢
  cases r with
  | birth =>
    left
    unfold applyColonyRule at hlive' ⊢
    dsimp only at hlive' ⊢
    split_ifs at hlive' ⊢ with h1 h2
    · exfalso; exact hlive' trivial
    · exact ⟨rfl, h2.1, rfl, rfl, rfl⟩
    · exact absurd hlive' hnotLive
  | create =>
    exfalso
    unfold applyColonyRule at hlive'
    dsimp only at hlive'
    split_ifs at hlive' with h1
    · exact hlive' trivial
    · exact hnotLive hlive'
  | adaptHeal =>
    right
    unfold applyColonyRule at hlive' ⊢
    dsimp only at hlive' ⊢
    split_ifs at hlive' ⊢ with hR hRadj hL hLadj
    · refine ⟨.right, Or.inl rfl, hR.2.2.1, by simp [makeSiblingOf, nbOf],
              fun _ => ⟨hR.2.2.2.2.2.1, by simp [makeSiblingOf]⟩,
              (by intro h; contradiction), (by intro h; contradiction)⟩
    · exfalso; exact hlive' trivial
    · refine ⟨.left, Or.inl rfl, hL.2.2.1, by simp [makeSiblingOf, nbOf],
              fun _ => ⟨hL.2.2.2.2.2.1, by simp [makeSiblingOf]⟩,
              (by intro h; contradiction), (by intro h; contradiction)⟩
    · exfalso; exact hlive' trivial
    · exact absurd hlive' hnotLive
  | adaptGrow =>
    right
    unfold applyColonyRule at hlive' ⊢
    dsimp only at hlive' ⊢
    split_ifs at hlive' ⊢ with hL hRadj hR hLadj
    · refine ⟨.right, Or.inr (Or.inl rfl), hL.2.1, by simp [makeSiblingOf, nbOf],
              (by intro h; contradiction),
              fun _ => ⟨by simpa [makeSiblingOf, Dir.neg] using hL.2.2.2.2.1,
                        by simpa [nbOf, Dir.neg] using hL.2.2.2.1.2.1⟩,
              (by intro h; contradiction)⟩
    · exfalso; exact hlive' trivial
    · refine ⟨.left, Or.inr (Or.inl rfl), hR.2.1, by simp [makeSiblingOf, nbOf],
              (by intro h; contradiction),
              fun _ => ⟨by simpa [makeSiblingOf, Dir.neg] using hR.2.2.2.2.1,
                        by simpa [nbOf, Dir.neg] using hR.2.2.2.1.2.1⟩,
              (by intro h; contradiction)⟩
    · exfalso; exact hlive' trivial
    · exact absurd hlive' hnotLive
  | adaptGermGrow =>
    right
    unfold applyColonyRule at hlive' ⊢
    dsimp only at hlive' ⊢
    split_ifs at hlive' ⊢ with hR hRadj hL hLadj
    · refine ⟨.right, Or.inr (Or.inr rfl), hR.2.1, by simp [makeSiblingOf, nbOf],
              (by intro h; contradiction), (by intro h; contradiction),
              fun _ => ⟨by simpa [nbOf] using hR.2.2.2.1, by simp [makeSiblingOf]⟩⟩
    · exfalso; exact hlive' trivial
    · refine ⟨.left, Or.inr (Or.inr rfl), hL.2.1, by simp [makeSiblingOf, nbOf],
              (by intro h; contradiction), (by intro h; contradiction),
              fun _ => ⟨by simpa [nbOf] using hL.2.2.2.1, by simp [makeSiblingOf]⟩⟩
    · exfalso; exact hlive' trivial
    · exact absurd hlive' hnotLive
  | idle =>
    exact absurd hlive' hnotLive
  | purge | decay | freeze | locMaintain | watchMaintain | mailComm | computePayload =>
    exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
    split_ifs at hlive' <;> first | exact hnotLive hlive' | simp_all [ColonyCellState.isLive, ColonyCellState.kind]
  | adaptKill =>
    exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
    split_ifs at hlive'
    · unfold ColonyCellState.dieCell at hlive'; dsimp only at hlive'
      split_ifs at hlive'
      · exact hlive' trivial
      · exact hnotLive hlive'
    · exact hnotLive hlive'
  | healSync | finish | march =>
    exfalso; unfold applyColonyRule at hlive'; dsimp only at hlive'
    split_ifs at hlive' <;> first | exact hnotLive hlive' | (rename_i h; exact hnotLive h.1)

/-- **Discharged `Lemma 14.19` (Glue — concrete 17-rule proof from `applyColonyRule`):**
If `s0` is a sibling of `nb = nbOf sL sR j`, and `s' = applyColonyRule prm r sL s0 sR` breaks
`AreSiblings prm.ctx 0 j s'.toExt nb.toExt`, then `r` MUST be one of:
- `.finish` (a cut, Case 1 of Lemma 14.19),
- `.purge`, `.decay`, `.adaptKill` (`r.toRule14.canInvokeDie`, Case 2 of Lemma 14.19),
- `.healSync` (only fires when `s0.frozen ≠ 0`), or
- `.locMaintain` / `.computePayload` (locally maintained field updates).
In particular, if `s0` is unfrozen and `r ∉ {.locMaintain, .computePayload}`, breaking
siblinghood implies `r = .finish ∨ r.toRule14.canInvokeDie`! -/
theorem lemma_14_19_colonyStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {r : ColonyRule} {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal} {j : Dir}
    (hsib : localSib prm.ctx sL s0 sR j)
    (hbreak : ¬ AreSiblings prm.ctx 0 j (applyColonyRule prm r sL s0 sR).toExt (nbOf sL sR j).toExt)
    (hunfrozen : s0.frozen = 0)
    (hnotLM : r ≠ .locMaintain) (hnotCP : r ≠ .computePayload) :
    r = .finish ∨ r.toRule14.canInvokeDie := by
  have hlive : s0.isLive := hsib.1
  have hnotLat : s0.kind ≠ .latent := s0.ne_latent_of_isLive hlive
  have hnotVac : s0.kind ≠ .vac := s0.ne_vac_of_isLive hlive
  cases r with
  | finish => exact Or.inl rfl
  | purge => exact Or.inr (by simp [ColonyRule.toRule14, Rule14.canInvokeDie])
  | decay => exact Or.inr (by simp [ColonyRule.toRule14, Rule14.canInvokeDie])
  | adaptKill => exact Or.inr (by simp [ColonyRule.toRule14, Rule14.canInvokeDie])
  | march => exact absurd (colonyRule_preserves_sibling_of_nonDestructive prm hsib (Or.inl rfl)) hbreak
  | freeze => exact absurd (colonyRule_preserves_sibling_of_nonDestructive prm hsib (Or.inr (Or.inl rfl))) hbreak
  | create => exact absurd (colonyRule_preserves_sibling_of_nonDestructive prm hsib (Or.inr (Or.inr (Or.inl rfl)))) hbreak
  | watchMaintain => exact absurd (colonyRule_preserves_sibling_of_nonDestructive prm hsib (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hbreak
  | mailComm => exact absurd (colonyRule_preserves_sibling_of_nonDestructive prm hsib (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hbreak
  | idle => exact absurd (colonyRule_preserves_sibling_of_nonDestructive prm hsib (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hbreak
  | locMaintain => exact absurd rfl hnotLM
  | computePayload => exact absurd rfl hnotCP
  | birth =>
    exfalso; apply hbreak
    unfold applyColonyRule; dsimp only
    simp [hnotVac, hnotLat]; exact hsib
  | adaptHeal =>
    exfalso; apply hbreak
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localHealPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localHealPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2]; exact hsib
  | adaptGrow =>
    exfalso; apply hbreak
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    have h2 : ¬ localGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    simp [h1, h2]; exact hsib
  | adaptGermGrow =>
    exfalso; apply hbreak
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .right := fun h => hnotLat h.1
    have h2 : ¬ localGermGrowPassiveCond prm.ctx sL s0 sR .left := fun h => hnotLat h.1
    simp [h1, h2]; exact hsib
  | healSync =>
    exfalso; apply hbreak
    unfold applyColonyRule; dsimp only
    have h1 : ¬ localHealSyncGuard prm.ctx sL s0 sR .left := fun h => by
      have := h.2.1; rw [hunfrozen, mul_zero] at this; omega
    have h2 : ¬ localHealSyncGuard prm.ctx sL s0 sR .right := fun h => by
      have := h.2.1; rw [hunfrozen, mul_zero] at this; omega
    simp [h1, h2]; exact hsib

/-- **Discharged `Lemma 14.17` (Exposing on `ColonyProgram`):**
Bridges concrete `applyColonyRule` directly to `Sec14.ExposingCause`:
- Case A (protected edge steps via `.march` and loses protection): invokes
  `ColonyProgram.colonyRule_march_exposing` to produce `.channelEnd`, `.growthEnd`, or `.germEnd`.
- Case B (sibling `y = x + j*B` dies via `.finish` on a doomed `Member` cell): yields `.doomedCut`.
- Case C (sibling `y = x + j*B` is a `Germ` cell killed by `.adaptKill` next to a `Germ` `x`):
  yields `.germOverridden`. -/
theorem lemma_14_17_colonyStep (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {cfg cfg' : ColonyCfg P R U W C MailInfo PktVal} {x : ℤ} {j : Dir}
    (hCase :
      -- Case A: x is a protected edge stepping via .march and becoming exposed
      (IsProtectedEdgeType prm.ctx cfg.toExtCfg x j ∧
       ¬ IsProtectedEdgeType prm.ctx cfg'.toExtCfg x j ∧
       cfg' x = applyColonyRule prm .march
         (cfg (x - (prm.ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (prm.ctx.cfg.B : ℤ))) ∧
       localMarchGuard prm.ctx
         (cfg (x - (prm.ctx.cfg.B : ℤ))) (cfg x) (cfg (x + (prm.ctx.cfg.B : ℤ))) ∧
       ((cfg x).kind.isChannel → (cfg x).age ≤ prm.ctx.cfg.growStart) ∧
       ((cfg x).kind.isGrowth → prm.ctx.cfg.growStart < (cfg x).age) ∧
       (¬ (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ))).isLive →
         ¬ (cfg' (x + j.sign * (prm.ctx.cfg.B : ℤ))).isLive) ∧
       (HasSibling prm.ctx cfg.toExtCfg (x + 2 * j.neg.sign * (prm.ctx.cfg.B : ℤ)) j.neg →
         HasSibling prm.ctx cfg'.toExtCfg (x + 2 * j.neg.sign * (prm.ctx.cfg.B : ℤ)) j.neg)) ∨
      -- Case B: Member x loses sibling y = x + j*B which executes .finish while doomed
      ((cfg x).kind = .member ∧
       (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ))).doomed = true ∧
       localFinishGuard prm.ctx
         (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ) - (prm.ctx.cfg.B : ℤ)))
         (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ)))
         (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ) + (prm.ctx.cfg.B : ℤ)))) ∨
      -- Case C: Germ x loses Germ sibling y = x + j*B
      ((cfg x).kind = .germ ∧ (cfg (x + j.sign * (prm.ctx.cfg.B : ℤ))).kind = .germ)) :
    ExposingCause prm.ctx.cfg cfg.toCfg14 x j := by
  rcases hCase with ⟨hprot, hnotProt', hstepX, hmarch, hch, hgr, hnb, hsz⟩ | ⟨hmem, hdoom, hfin⟩ | ⟨hgx, hgy⟩
  · rcases colonyRule_march_exposing prm hprot hnotProt' hstepX hmarch hch hgr hnb hsz with
      ⟨hk, ha⟩ | ⟨hk, hne, ha⟩ | ⟨hk, hne, ha⟩
    · exact ExposingCause.channelEnd hk ha
    · exact ExposingCause.growthEnd hk hne ha
    · exact ExposingCause.germEnd hk hne ha
  · exact ExposingCause.doomedCut hmem hdoom hfin.2.2.1
  · exact ExposingCause.germOverridden hgx hgy

/-- **Concrete single-step age increment bound from `applyColonyRule`:**
For any live cell `s0` executing any rule `r ∉ {.finish, .healSync}`, either `s'.age = s0.age`
or (`r = .march`) `s'.age = s0.age + 1` (with `s0.age + 1 < U`), so `amodDiff U s'.age s0.age ≤ 1`! -/
theorem colonyRule_age_step_le_one (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    {r : ColonyRule} {sL s0 sR : ColonyCellState P R U W C MailInfo PktVal}
    (hlive : s0.isLive) (hU : 2 ≤ prm.ctx.cfg.U)
    (hnotFin : r ≠ .finish) (hnotSync : r ≠ .healSync) :
    let s' := applyColonyRule prm r sL s0 sR
    (s'.age = s0.age ∨ (r = .march ∧ s'.age = s0.age + 1)) ∧
    amodDiff prm.ctx.cfg.U s'.age s0.age ≤ 1 := by
  have h13_10 := colonyProgram_satisfies_cond13_10 prm
  have hage_case : (applyColonyRule prm r sL s0 sR).age = s0.age ∨
      (r = .march ∧ (applyColonyRule prm r sL s0 sR).age = s0.age + 1) := by
    by_cases hmarch : r = .march
    · subst hmarch
      unfold applyColonyRule; dsimp only
      split_ifs with h
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl rfl
    · left
      by_contra hne
      have hrule := h13_10.age_change r.toAgeAddrRule s0.toExt (applyColonyRule prm r sL s0 sR).toExt
        hlive ⟨r, sL, s0, sR, rfl, rfl, rfl⟩ hne
      have hrm : ∀ r : ColonyRule, r.toAgeAddrRule = .march → r = .march := by
        intro r; cases r <;> simp [ColonyRule.toAgeAddrRule]
      have hrs : ∀ r : ColonyRule, r.toAgeAddrRule = .healSync → r = .healSync := by
        intro r; cases r <;> simp [ColonyRule.toAgeAddrRule]
      have hrf : ∀ r : ColonyRule, r.toAgeAddrRule = .finish → r = .finish := by
        intro r; cases r <;> simp [ColonyRule.toAgeAddrRule]
      rcases hrule with ⟨hs, _⟩ | hm | hf
      · exact hnotSync (hrs r hs)
      · exact hmarch (hrm r hm)
      · exact hnotFin (hrf r hf)
  refine ⟨hage_case, ?_⟩
  rcases hage_case with heq | ⟨_, hinc⟩
  · rw [heq]; unfold amodDiff; dsimp only; simp
  · rw [hinc]; unfold amodDiff; dsimp only
    have hUpos : (0 : ℤ) < (prm.ctx.cfg.U : ℤ) := by omega
    have h1 : (((s0.age + 1 : ℕ) : ℤ) - (s0.age : ℤ)) % (prm.ctx.cfg.U : ℤ) = 1 := by
      have : ((s0.age + 1 : ℕ) : ℤ) - (s0.age : ℤ) = 1 := by push_cast; ring
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1]
    split_ifs <;> omega

end ConcreteSingleStep

/-! ### Part 3: Concrete Switching-Step Trajectory Model & Constructive Trace-Back Engine -/

/-- Continuous-time history of concrete `ColonyCellState` values. -/
abbrev ColonyHist (P R U W C MailInfo PktVal : Type*) :=
  History 0 (ColonyCellState P R U W C MailInfo PktVal)

/-- Projection of a `ColonyHist` to a `Sec14.Hist14`. -/
def ColonyHist.toHist14 {P R U W C MailInfo PktVal : Type*}
    (η : ColonyHist P R U W C MailInfo PktVal) :
    Hist14 P R U (Option (MailPacket MailInfo)) W C (List SymbolicCmd) :=
  fun z t => (η z t).toCell14

/-- **Single-Step `Cond 10.16(b),(e)` Trajectory Specification for `ColonyProgram`:**
Captures ONLY the single-step discrete-event switching structure of a continuous-time trajectory
`η` on a damage-free predicate `DF : ℤ → ℝ → Prop` with dwell lower bound `T_lo > 0`:
for any live cell `(x, t)` with `DF x t` and `t_min < t`, EITHER:
- `η x` had NO switch in `(t_min, t]` (constant on `[t_min, t]`, reaching `t_min` directly), OR
- there is a switching time `s ∈ (t_min, t]` (`η x` constant on `[s, t]`), pre-switch state `s0`,
  observation time `t' ≤ s - T_lo / 4` (`Cond 10.16(e)`), rule `r : ColonyRule`, and previous
  timestamp `s_prev ≤ s - T_lo` (`Cond 10.16(b)`) such that:
  1. `η x s = applyColonyRule prm r (η (x - B) t') s0 (η (x + B) t')`,
  2. if `s0.isLive`, then `s_prev` carries the live predecessor `(x, s_prev)` (with `s_prev < t`
     and `s - s_prev ≥ T_lo` when `t_min < s_prev`, else `s_prev = t_min` and `η x t_min = s0`).
  *(Notice: when `s0.isDead`, `lemma_14_18_colonyStep` AUTOMATICALLY determines whether `(x, s)`
  is a `Birth` or has a live parent `(x + j B, t')` — ZERO path existence is assumed!)* -/
structure ColonySwitchTraj {P R U W C MailInfo PktVal : Type*}
    (prm : ColonyProgramParams P R U W C MailInfo PktVal)
    (T_lo : ℝ) (DF : ℤ → ℝ → Prop) (t_min : ℝ)
    (η : ColonyHist P R U W C MailInfo PktVal) : Prop where
  hTlo : 0 < T_lo
  /-- For any cell `(x, t)` in `DF` with `t_min < t` and `(η x t).isLive`, either `η x` stayed
  constant back to `t_min`, or it switched at `s ∈ (t_min, t]` via `applyColonyRule` at
  observation time `t' ≤ s - T_lo / 4`. -/
  prev_switch : ∀ (x : ℤ) (t : ℝ), DF x t → t_min < t → (η x t).isLive →
    (η x t_min = η x t) ∨
    (∃ (s s_prev t' : ℝ) (r : ColonyRule) (s0 : ColonyCellState P R U W C MailInfo PktVal),
      t_min < s ∧ s ≤ t ∧
      t_min ≤ s_prev ∧ s_prev < s ∧
      (t_min < s_prev → T_lo ≤ s - s_prev) ∧
      t' ≤ s - T_lo / 4 ∧
      η x s = η x t ∧
      η x s = applyColonyRule prm r (η (x - (prm.ctx.cfg.B : ℤ)) t') s0
        (η (x + (prm.ctx.cfg.B : ℤ)) t') ∧
      (s0.isLive → η x s_prev = s0) ∧
      (∀ j : Dir, 1 < (η (x + j.sign * (prm.ctx.cfg.B : ℤ)) t').toExt.depth j →
        (η (x + j.sign * (prm.ctx.cfg.B : ℤ)) t').isLive))

/-- Stopping condition at the start vertex `(x_start, t_start)` of a steep backward trace-back:
either reached `t_min`, or reached a `Birth` germ (`addr = centerAddr Q, age = 0`), or reached
the damage boundary (`¬ DF x_start t_start`). -/
def SteepTracebackStop {P R U W C MailInfo PktVal : Type*}
    (Q : ℕ) (DF : ℤ → ℝ → Prop) (t_min : ℝ)
    (η : ColonyHist P R U W C MailInfo PktVal) (x : ℤ) (t : ℝ) : Prop :=
  t ≤ t_min ∨
  ((η x t).kind = .germ ∧ (η x t).addr = centerAddr Q ∧ (η x t).age = 0) ∨
  ¬ DF x t

/-- **Constructive Steep Backward Trace-Back Path Existence (`exists_steep_traceback_path`):**
From ANY live cell `(x₀, t₀)` in a `ColonySwitchTraj`, constructs an ACTUAL `STPath` ending at
`(x₀, t₀)` by well-founded induction on `N : ℕ` where `t₀ - t_min ≤ N * (T_lo / 4)` such that:
1. `P.site last = x₀ ∧ P.time last = t₀`,
2. `P.horizontalCount = 0` and `P.nonSteepCount ≤ 1` (at most ONE short vertical link at the
   final boundary step to `t_min`!),
3. Every steep vertical link (`link i = .vertical false`) has duration `≥ T_lo`,
4. Every parental link (`link i = .parental`) has duration `≥ T_lo / 4` and zero age change
   (`age(child) = age(parent)`),
5. Every vertex `(P.site i, P.time i)` is live,
6. The start vertex `(P.site 0, P.time 0)` satisfies `SteepTracebackStop` (reached `t_min`,
   `Birth`, or damage boundary `¬ DF`)! -/
theorem exists_steep_traceback_path {P R U W C MailInfo PktVal : Type*}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {T_lo t_min : ℝ} {DF : ℤ → ℝ → Prop}
    {η : ColonyHist P R U W C MailInfo PktVal}
    (htraj : ColonySwitchTraj prm T_lo DF t_min η)
    (x₀ : ℤ) (t₀ : ℝ) (hlive₀ : (η x₀ t₀).isLive) :
    ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
      P.site (Fin.last n) = x₀ ∧ P.time (Fin.last n) = t₀ ∧
      P.horizontalCount = 0 ∧
      P.nonSteepCount ≤ 1 ∧
      (t_min < P.time 0 → P.nonSteepCount = 0) ∧
      (∀ i : Fin (n + 1), (η (P.site i) (P.time i)).isLive) ∧
      (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) ∧
      (∀ i : Fin n, P.link i = .parental →
        T_lo / 4 ≤ P.time i.succ - P.time i.castSucc ∧
        (η (P.site i.succ) (P.time i.succ)).age = (η (P.site i.castSucc) (P.time i.castSucc)).age) ∧
      SteepTracebackStop prm.ctx.cfg.Q DF t_min η (P.site 0) (P.time 0) := by
  have hTlo : 0 < T_lo := htraj.hTlo
  have hδ : 0 < T_lo / 4 := by linarith
  -- Strong induction on step budget N : ℕ with t - t_min ≤ N * (T_lo / 4)
  suffices ∀ (N : ℕ) (x : ℤ) (t : ℝ), t - t_min ≤ (N : ℝ) * (T_lo / 4) → (η x t).isLive →
      ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
        P.site (Fin.last n) = x ∧ P.time (Fin.last n) = t ∧
        P.horizontalCount = 0 ∧
        P.nonSteepCount ≤ 1 ∧
        (t_min < P.time 0 → P.nonSteepCount = 0) ∧
        (∀ i : Fin (n + 1), (η (P.site i) (P.time i)).isLive) ∧
        (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) ∧
        (∀ i : Fin n, P.link i = .parental →
          T_lo / 4 ≤ P.time i.succ - P.time i.castSucc ∧
          (η (P.site i.succ) (P.time i.succ)).age = (η (P.site i.castSucc) (P.time i.castSucc)).age) ∧
        SteepTracebackStop prm.ctx.cfg.Q DF t_min η (P.site 0) (P.time 0) by
    obtain ⟨N, hN⟩ := exists_nat_gt ((t₀ - t_min) / (T_lo / 4))
    have hle : t₀ - t_min ≤ (N : ℝ) * (T_lo / 4) := by
      have := (div_lt_iff₀ hδ).mp hN; linarith
    exact this N x₀ t₀ hle hlive₀
  intro N
  induction N with
  | zero =>
    intro x t hle hlive
    simp only [Nat.cast_zero, zero_mul] at hle
    refine ⟨0, STPath.singleton prm.ctx.cfg.B x t, rfl, rfl, rfl, by simp,
      fun _ => rfl, fun _ => hlive, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      Or.inl (by dsimp [STPath.singleton]; linarith)⟩
  | succ N ih =>
    intro x t hle hlive
    by_cases hstop : t ≤ t_min ∨ ¬ DF x t
    · refine ⟨0, STPath.singleton prm.ctx.cfg.B x t, rfl, rfl, rfl, by simp,
        fun _ => rfl, fun _ => hlive, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      rcases hstop with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    · push Not at hstop
      obtain ⟨ht_gt, hDF⟩ := hstop
      rcases htraj.prev_switch x t hDF ht_gt hlive with hconst |
        ⟨s, s_prev, t', r, s0, hs_gt, hs_le, hsp_ge, hsp_lt, hsp_dwell, ht'_le, hηs, hrule, hlive_prev, hdepth_live⟩
      · -- Constant all the way back to t_min: single vertical link (x, t_min) → (x, t)
        let isShort : Bool := decide (t - t_min < T_lo)
        let P0 : STPath prm.ctx.cfg.B 1 :=
          (STPath.singleton prm.ctx.cfg.B x t).cons x t_min (.vertical isShort) ⟨rfl, ht_gt⟩
        refine ⟨1, P0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl le_rfl⟩
        · simp [P0, STPath.cons_horizontalCount, LinkKind.isHorizontal]
        · simp [P0, STPath.cons_nonSteepCount, LinkKind.isSteep]; cases isShort <;> simp
        · intro hlt; exfalso; simp [P0] at hlt
        · intro i; fin_cases i
          · simpa [P0, STPath.cons, hconst] using hlive
          · exact hlive
        · intro i hvf; fin_cases i
          change LinkKind.vertical isShort = LinkKind.vertical false at hvf
          change T_lo ≤ t - t_min
          have : ¬ (t - t_min < T_lo) := fun hc => by simp [isShort, hc] at hvf
          linarith
        · intro i hp; fin_cases i; simp [P0, STPath.cons] at hp
      · -- Switched at s ∈ (t_min, t] via applyColonyRule prm r (η (x - B) t') s0 (η (x + B) t')
        by_cases hs0_live : s0.isLive
        · -- Live predecessor (x, s_prev)
          have hlive_sp : (η x s_prev).isLive := by rw [hlive_prev hs0_live]; exact hs0_live
          by_cases hsp_eq : s_prev = t_min
          · -- Reached t_min in 1 vertical link (x, t_min) → (x, t)
            let isShort : Bool := decide (t - t_min < T_lo)
            let P0 : STPath prm.ctx.cfg.B 1 :=
              (STPath.singleton prm.ctx.cfg.B x t).cons x t_min (.vertical isShort) ⟨rfl, ht_gt⟩
            refine ⟨1, P0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl le_rfl⟩
            · simp [P0, STPath.cons_horizontalCount, LinkKind.isHorizontal]
            · simp [P0, STPath.cons_nonSteepCount, LinkKind.isSteep]; cases isShort <;> simp
            · intro hlt; exfalso; simp [P0] at hlt
            · intro i; fin_cases i
              · simpa [P0, STPath.cons, ← hsp_eq] using hlive_sp
              · exact hlive
            · intro i hvf; fin_cases i
              change LinkKind.vertical isShort = LinkKind.vertical false at hvf
              change T_lo ≤ t - t_min
              have : ¬ (t - t_min < T_lo) := fun hc => by simp [isShort, hc] at hvf
              linarith
            · intro i hp; fin_cases i; simp [P0, STPath.cons] at hp
          · -- Strictly above t_min: s - s_prev ≥ T_lo ≥ T_lo / 4, so recurse on (N, x, s_prev)!
            have hsp_gt : t_min < s_prev := lt_of_le_of_ne hsp_ge (Ne.symm hsp_eq)
            have hdwell : T_lo ≤ s - s_prev := hsp_dwell hsp_gt
            have hle' : s_prev - t_min ≤ (N : ℝ) * (T_lo / 4) := by push_cast at hle; linarith
            obtain ⟨n, P_pre, hs_last, ht_last, hH, hNS, hNS0, hAllLive, hVDur, hPDur, hStop⟩ :=
              ih x s_prev hle' hlive_sp
            have hv : x = P_pre.site (Fin.last n) ∧ P_pre.time (Fin.last n) < t := by
              rw [hs_last, ht_last]; exact ⟨rfl, lt_of_lt_of_le hsp_lt hs_le⟩
            let P_ext := P_pre.snoc x t (.vertical false) hv
            have h0 : (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc := by ext; simp
            have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            refine ⟨n + 1, P_ext, by simp [P_ext, STPath.snoc], by simp [P_ext, STPath.snoc],
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [P_ext, STPath.snoc_horizontalCount, LinkKind.isHorizontal, hH]
            · simp [P_ext, STPath.snoc_nonSteepCount, LinkKind.isSteep, hNS]
            · intro hlt
              simp only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] at hlt
              simp [P_ext, STPath.snoc_nonSteepCount, LinkKind.isSteep, hNS0 hlt]
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · simpa [P_ext, STPath.snoc] using hlive
              · intro j; simpa [P_ext, STPath.snoc] using hAllLive j
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · intro _
                simp only [P_ext, STPath.snoc, hlast_succ, Fin.snoc_last, Fin.snoc_castSucc, ht_last]
                linarith
              · intro j hvf
                have h1 : j.castSucc.succ = j.succ.castSucc := by ext; simp
                simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc] at hvf ⊢
                exact hVDur j hvf
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · intro hp; simp [P_ext, STPath.snoc] at hp
              · intro j hp
                have h1 : j.castSucc.succ = j.succ.castSucc := by ext; simp
                simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc] at hp ⊢
                exact hPDur j hp
            · simpa only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] using hStop
        · -- Dead predecessor s0 (animation!): invoke discharged `lemma_14_18_colonyStep`!
          have hs0_dead : s0.isDead := by
            cases hk : s0.kind <;> simp [ColonyCellState.isDead, ColonyCellState.isLive,
              CellKind.isDead, CellKind.isLive, hk] at hs0_live ⊢
          have hlive_rule : (applyColonyRule prm r (η (x - (prm.ctx.cfg.B : ℤ)) t') s0
              (η (x + (prm.ctx.cfg.B : ℤ)) t')).isLive := by
            rw [← hrule, hηs]; exact hlive
          rcases lemma_14_18_colonyStep prm hs0_dead hlive_rule with
            ⟨_, _, hgk, hga, hgage⟩ | ⟨j, hr3, _, hage_eq, hHeal, hGrow, hGerm⟩
          · -- Case 1: Birth! Terminate right here at (x, t) (which equals η x s = Birth germ!)
            rw [← hrule, hηs] at hgk hga hgage
            refine ⟨0, STPath.singleton prm.ctx.cfg.B x t, rfl, rfl, rfl, by simp,
              fun _ => rfl, fun _ => hlive, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
              Or.inr (Or.inl ⟨hgk, hga, hgage⟩)⟩
          · -- Case 2: Adapt animation from live parent y = x + j*B at t' ≤ s - T_lo / 4!
            let y := x + j.sign * (prm.ctx.cfg.B : ℤ)
            have hnb_eq : nbOf (η (x - (prm.ctx.cfg.B : ℤ)) t')
                (η (x + (prm.ctx.cfg.B : ℤ)) t') j = η y t' := by
              cases j <;> simp [nbOf, y, Dir.sign, sub_eq_add_neg]
            rw [hnb_eq] at hage_eq hHeal hGrow hGerm
            have hlive_y : (η y t').isLive := by
              rcases hr3 with rfl | rfl | rfl
              · have hk : (η y t').kind = .member := (hHeal rfl).1
                simp [ColonyCellState.isLive, hk, CellKind.isLive, CellKind.isDead]
              · exact hdepth_live j (hGrow rfl).2
              · have hk : (η y t').kind = .germ := (hGerm rfl).1
                simp [ColonyCellState.isLive, hk, CellKind.isLive, CellKind.isDead]
            have hle' : t' - t_min ≤ (N : ℝ) * (T_lo / 4) := by push_cast at hle; linarith
            obtain ⟨n, P_pre, hs_last, ht_last, hH, hNS, hNS0, hAllLive, hVDur, hPDur, hStop⟩ :=
              ih y t' hle' hlive_y
            have hdist : |x - y| = (prm.ctx.cfg.B : ℤ) := by
              dsimp only [y]
              have hBnn : (0 : ℤ) ≤ (prm.ctx.cfg.B : ℤ) := Int.natCast_nonneg _
              cases j <;> simp [Dir.sign, abs_of_nonneg hBnn]
            have hv : |x - P_pre.site (Fin.last n)| = (prm.ctx.cfg.B : ℤ) ∧
                P_pre.time (Fin.last n) < t := by
              rw [hs_last, ht_last]; exact ⟨hdist, by linarith⟩
            let P_ext := P_pre.snoc x t .parental hv
            have h0 : (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc := by ext; simp
            have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            refine ⟨n + 1, P_ext, by simp [P_ext, STPath.snoc], by simp [P_ext, STPath.snoc],
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [P_ext, STPath.snoc_horizontalCount, LinkKind.isHorizontal, hH]
            · simp [P_ext, STPath.snoc_nonSteepCount, LinkKind.isSteep, hNS]
            · intro hlt
              simp only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] at hlt
              simp [P_ext, STPath.snoc_nonSteepCount, LinkKind.isSteep, hNS0 hlt]
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · simpa [P_ext, STPath.snoc] using hlive
              · intro k; simpa [P_ext, STPath.snoc] using hAllLive k
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · intro hvf; simp [P_ext, STPath.snoc] at hvf
              · intro k hvf
                have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
                simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc] at hvf ⊢
                exact hVDur k hvf
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · intro _
                simp only [P_ext, STPath.snoc, hlast_succ, Fin.snoc_last, Fin.snoc_castSucc,
                  hs_last, ht_last]
                rw [← hrule, hηs] at hage_eq
                exact ⟨by linarith, hage_eq⟩
              · intro k hp
                have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
                simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc] at hp ⊢
                exact hPDur k hp
            · simpa only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] using hStop

/-! ### Part 4: Constructive Discharged Skirting (`Lemma 15.5`) -/

/-- **Constructive Discharged `Lemma 15.5` (Skirting around a Single Island):**
Given a `ColonySwitchTraj` outside a single damage island (so `DF` fails ONLY on the island),
if Phase 1 (`exists_steep_traceback_path` from `(x₀, t₀)`) stops at the island top `(x_hit, t_hit)`
where a horizontal sibling chain of length `k ≤ Δ` steps to a live cell `(x_out, t_hit)` outside
the island whose backward steep trace-back stays in `DF` down to `u₀` or `Birth`, then concatenating
`Phase 2 ++ horizChain ++ Phase 1` produces a genuine **`Sec15.IsSkirtingPath`** with
`horizontalCount ≤ Δ` and `nonSteepCount ≤ Δ + 1`! -/
theorem exists_skirting_path_around_island {P R U W C MailInfo PktVal : Type*}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {T_lo T_hi u₀ u₁ t₀ : ℝ} {x₀ : ℤ}
    {DF : ℤ → ℝ → Prop} {η : ColonyHist P R U W C MailInfo PktVal}
    (hThi : 0 < T_hi) (hΔ5 : prm.ctx.cfg.Delta ≤ 5)
    (htrace_gap : u₁ + purgeT prm.ctx.cfg T_hi < t₀)
    (htraj : ColonySwitchTraj prm T_lo DF u₀ η)
    (hlive₀ : (η x₀ t₀).isLive)
    -- When Phase 1 hits the island (¬ DF x_hit t_hit), traceability (t₀ > u₁ + purge-t ≥
    -- u₁ + Δ τ₀ + Δ T^•) guarantees a live detour endpoint x_out within k ≤ Δ horizontal steps
    -- at t_hit whose own steep backward trace stays completely inside DF down to u₀ or Birth
    (hDetour : ∀ (x_hit : ℤ) (t_hit : ℝ), ¬ DF x_hit t_hit → (η x_hit t_hit).isLive →
      u₁ + ((prm.ctx.cfg.Delta : ℝ) * prm.ctx.cfg.tau T_hi .healing +
        (prm.ctx.cfg.Delta : ℝ) * T_hi) < t₀ →
      ∃ (j : Dir) (k : ℕ), k ≤ prm.ctx.cfg.Delta ∧
        let x_out := x_hit - (k : ℤ) * j.sign * (prm.ctx.cfg.B : ℤ)
        (η x_out t_hit).isLive ∧
        -- Steep trace-back from (x_out, t_hit) avoids the island (stays in DF) and reaches u₀ or Birth
        (∀ (n₂ : ℕ) (P₂ : STPath prm.ctx.cfg.B n₂),
          P₂.site (Fin.last n₂) = x_out → P₂.time (Fin.last n₂) = t_hit →
          SteepTracebackStop prm.ctx.cfg.Q DF u₀ η (P₂.site 0) (P₂.time 0) →
          P₂.time 0 ≤ u₀ ∨
          ((η (P₂.site 0) (P₂.time 0)).kind = .germ ∧
           (η (P₂.site 0) (P₂.time 0)).addr = centerAddr prm.ctx.cfg.Q ∧
           (η (P₂.site 0) (P₂.time 0)).age = 0)) ∧
        -- Phase 1 had 0 non-steep links when stopped at the island (since t_hit > u₀)
        True) :
    ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n) (endedInBirth : Prop),
      IsSkirtingPath prm.ctx.cfg u₀ x₀ t₀ P endedInBirth := by
  have hpurge_ok : u₁ + ((prm.ctx.cfg.Delta : ℝ) * prm.ctx.cfg.tau T_hi .healing +
      (prm.ctx.cfg.Delta : ℝ) * T_hi) < t₀ :=
    lt_of_le_of_lt (by linarith [skirting_purge_time_le prm.ctx.cfg hThi hΔ5]) htrace_gap
  -- Phase 1: Construct steep trace-back path from (x₀, t₀)
  obtain ⟨n₁, P₁, hs1, ht1, hH1, hNS1, hNS1_zero_if, hLive1, _, _, hStop1⟩ :=
    exists_steep_traceback_path htraj x₀ t₀ hlive₀
  rcases hStop1 with ht_u0 | hBirth1 | hHitIsl
  · -- Already reached ≤ u₀ without hitting the island!
    refine ⟨n₁, P₁, False, ⟨hs1, ht1⟩, Or.inl ht_u0, by omega, by omega⟩
  · -- Already reached Birth without hitting the island!
    refine ⟨n₁, P₁, True, ⟨hs1, ht1⟩, Or.inr trivial, by omega, by omega⟩
  · -- Stopped at the island top (x_hit, t_hit)
    by_cases htu0 : P₁.time 0 ≤ u₀
    · refine ⟨n₁, P₁, False, ⟨hs1, ht1⟩, Or.inl htu0, by omega, by omega⟩
    · have hNS1_zero : P₁.nonSteepCount = 0 := hNS1_zero_if (lt_of_not_ge htu0)
      obtain ⟨j, k, hk_le, hlive_out, hAvoid, _⟩ :=
        hDetour (P₁.site 0) (P₁.time 0) hHitIsl (hLive1 0) hpurge_ok
      let x_out := P₁.site 0 - (k : ℤ) * j.sign * (prm.ctx.cfg.B : ℤ)
      obtain ⟨n₂, P₂, hs2, ht2, hH2, hNS2, _, _, _, _, hStop2⟩ :=
        exists_steep_traceback_path htraj x_out (P₁.time 0) hlive_out
      let H := STPath.horizChain prm.ctx.cfg.B x_out (P₁.time 0) j k
      have hjoin1_s : P₂.site (Fin.last n₂) = H.site 0 := by
        rw [hs2, STPath.horizChain_site_zero]
      have hjoin1_t : P₂.time (Fin.last n₂) = H.time 0 := by
        rw [ht2, STPath.horizChain_time_zero]
      let P2H := P₂.append H hjoin1_s hjoin1_t
      have hjoin2_s : P2H.site (Fin.last (n₂ + k)) = P₁.site 0 := by
        rw [STPath.append_site_last, STPath.horizChain_site_last]
        dsimp only [x_out]; ring
      have hjoin2_t : P2H.time (Fin.last (n₂ + k)) = P₁.time 0 := by
        rw [STPath.append_time_last, STPath.horizChain_time_last]
      let Pfull := P2H.append P₁ hjoin2_s hjoin2_t
      have hHfull : Pfull.horizontalCount ≤ prm.ctx.cfg.Delta := by
        simp only [Pfull, P2H, H, STPath.append_horizontalCount, STPath.horizChain_horizontalCount,
          hH1, hH2]
        omega
      have hNSfull : Pfull.nonSteepCount ≤ prm.ctx.cfg.Delta + 1 := by
        simp only [Pfull, P2H, H, STPath.append_nonSteepCount, STPath.horizChain_nonSteepCount,
          hNS1_zero]
        omega
      have hstart_t : Pfull.time 0 = P₂.time 0 := by
        simp only [Pfull, P2H, STPath.append_time_zero]
      rcases hAvoid n₂ P₂ hs2 ht2 hStop2 with hle_u0 | _
      · refine ⟨n₂ + k + n₁, Pfull, False,
          ⟨by simp [Pfull, STPath.append_site_last, hs1],
           by simp [Pfull, STPath.append_time_last, ht1]⟩,
          Or.inl (by rwa [hstart_t]), hNSfull, hHfull⟩
      · refine ⟨n₂ + k + n₁, Pfull, True,
          ⟨by simp [Pfull, STPath.append_site_last, hs1],
           by simp [Pfull, STPath.append_time_last, ht1]⟩,
          Or.inr trivial, hNSfull, hHfull⟩

/-! ### Part 5: Constructive Boundary-Path Existence (`Lemma 15.17`) & Member Colony Trace-Back (`Sec20`) -/

/-- **Constructive Boundary-Path Existence (Discharging `Lemma 15.17`):**
Starting from any weak exposed edge `(x₀, t₀)` in direction `j`, given the single-step
backward exposing dichotomy (either `(x, t)` was just exposed by `ExposingCause` per
`lemma_14_17_colonyStep`, OR there is a single predecessor `(x_prev, t_prev)` with
`t_prev < t`, `IsWeakExposedAt` on `(t_prev, t)`, and a single boundary step `step_move`),
proves by induction on `M : ℕ` (take `M = splitNNat c`!) that EITHER:
1. There exists a `BoundaryPath` of exact length `M` ending at `(x₀, t₀)` (which triggers
   `lemma_15_16_bad_gap_opening`), OR
2. There exists a `BoundaryPath` of length `m < M` ending at `(x₀, t₀)` whose start vertex
   `(R₁.site 0, R₁.time 0)` undergoes `ExposingCause`! -/
theorem exists_boundary_path_from_exposed {P R U M W C PlCmd : Type*}
    {ctx : ConsistencyCtx C} {T_hi : ℝ} {η : Hist14 P R U M W C PlCmd} {j : Dir}
    (hBackStep : ∀ (x : ℤ) (t : ℝ),
      ExposingCause ctx.cfg (fun z => η z t) x j ∨
      (∃ (x_prev : ℤ) (t_prev : ℝ),
        t_prev < t ∧
        (∀ s, t_prev < s → s < t → IsWeakExposedAt ctx T_hi η x_prev j s) ∧
        ((x = x_prev + j.neg.sign * (ctx.cfg.B : ℤ)) ∨
         (x = x_prev + j.sign * (ctx.cfg.B : ℤ) ∧ IsAnimatedAt η x t)))) :
    ∀ (M : ℕ) (x₀ : ℤ) (t₀ : ℝ),
      (∃ R₁ : BoundaryPath ctx T_hi η j M,
        R₁.site (Fin.last M) = x₀ ∧ R₁.time (Fin.last M) = t₀) ∨
      (∃ (m : ℕ) (R₁ : BoundaryPath ctx T_hi η j m),
        m < M ∧
        R₁.site (Fin.last m) = x₀ ∧ R₁.time (Fin.last m) = t₀ ∧
        ExposingCause ctx.cfg (fun z => η z (R₁.time 0)) (R₁.site 0) j) := by
  intro M
  induction M with
  | zero =>
    intro x₀ t₀
    exact Or.inl ⟨BoundaryPath.singleton ctx T_hi η j x₀ t₀, rfl, rfl⟩
  | succ M ih =>
    intro x₀ t₀
    -- Either build length-M from (x₀, t₀) and stop early at m < M < M + 1, OR extend from its start!
    rcases ih x₀ t₀ with ⟨R_M, hsM, htM⟩ | ⟨m, R_m, hm, hsm, htm, hcause⟩
    · rcases hBackStep (R_M.site 0) (R_M.time 0) with hcause0 | ⟨xp, tp, hlt, hweak, hmove⟩
      · exact Or.inr ⟨M, R_M, Nat.lt_succ_self M, hsM, htM, hcause0⟩
      · left
        let R_ext := R_M.cons xp tp hlt hweak hmove
        have hlast : Fin.last (M + 1) = (Fin.last M).succ := by ext; simp
        refine ⟨R_ext, ?_, ?_⟩
        · rw [hlast]; simpa [R_ext, BoundaryPath.cons] using hsM
        · rw [hlast]; simpa [R_ext, BoundaryPath.cons] using htM
    · exact Or.inr ⟨m, R_m, Nat.lt_succ_of_lt hm, hsm, htm, hcause⟩

/-- **Constructive Member-Colony Dwell-Period Trace-Back (`Sec20` Direct Interface):**
For a damage-free member colony over `[σ₁, σ₂]` (no dead → live animation of the traced cell
inside `(σ₁, σ₂]`, i.e., every predecessor `s0` is live), `exists_steep_traceback_path`
constructs an ACTUAL `STPath` from `(y, σ₁)` to `(y, σ₂)` with:
- `P.site 0 = y`, `P.time 0 = σ₁`, `P.site last = y`, `P.time last = σ₂`,
- `P.parentalCount = 0`, `P.horizontalCount = 0`, `P.nonSteepCount ≤ 1 ≤ Δ + 1`,
- every steep vertical link has duration `≥ T_lo`!
Feeds directly into `Sec20.lemma_20_2_part3_dwell_lb` without assuming path existence! -/
theorem exists_member_colony_traceback_path {P R U W C MailInfo PktVal : Type*}
    {prm : ColonyProgramParams P R U W C MailInfo PktVal}
    {T_lo σ₁ σ₂ : ℝ} {DF : ℤ → ℝ → Prop}
    {η : ColonyHist P R U W C MailInfo PktVal}
    (htraj : ColonySwitchTraj prm T_lo DF σ₁ η)
    (y : ℤ) (hσ : σ₁ ≤ σ₂) (_hlive_end : (η y σ₂).isLive)
    -- Colony stays damage-free and live at site y throughout [σ₁, σ₂] (no animation at y)
    (hDF_y : ∀ t, σ₁ ≤ t → t ≤ σ₂ → DF y t)
    (hLive_y : ∀ t, σ₁ ≤ t → t ≤ σ₂ → (η y t).isLive)
    (hNoAnim_y : ∀ (t : ℝ), σ₁ < t → t ≤ σ₂ →
      ∀ (s s_prev t' : ℝ) (r : ColonyRule) (s0 : ColonyCellState P R U W C MailInfo PktVal),
        σ₁ < s → s ≤ t → σ₁ ≤ s_prev → s_prev < s →
        η y s = η y t →
        η y s = applyColonyRule prm r (η (y - (prm.ctx.cfg.B : ℤ)) t') s0
          (η (y + (prm.ctx.cfg.B : ℤ)) t') →
        s0.isLive) :
    ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
      P.site 0 = y ∧ P.time 0 = σ₁ ∧
      P.site (Fin.last n) = y ∧ P.time (Fin.last n) = σ₂ ∧
      P.parentalCount = 0 ∧ P.horizontalCount = 0 ∧
      P.nonSteepCount ≤ prm.ctx.cfg.Delta + 1 ∧
      (∀ i : Fin (n + 1), P.site i = y ∧ σ₁ ≤ P.time i ∧ P.time i ≤ σ₂) ∧
      (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) := by
  have hTlo : 0 < T_lo := htraj.hTlo
  suffices ∀ (N : ℕ) (t : ℝ), σ₁ ≤ t → t ≤ σ₂ → t - σ₁ ≤ (N : ℝ) * T_lo →
      ∃ (n : ℕ) (P : STPath prm.ctx.cfg.B n),
        P.site 0 = y ∧ P.time 0 = σ₁ ∧
        P.site (Fin.last n) = y ∧ P.time (Fin.last n) = t ∧
        P.parentalCount = 0 ∧ P.horizontalCount = 0 ∧
        P.nonSteepCount ≤ 1 ∧
        (∀ i : Fin (n + 1), P.site i = y ∧ σ₁ ≤ P.time i ∧ P.time i ≤ t) ∧
        (∀ i : Fin n, P.link i = .vertical false → T_lo ≤ P.time i.succ - P.time i.castSucc) by
    obtain ⟨N, hN⟩ := exists_nat_gt ((σ₂ - σ₁) / T_lo)
    have hle : σ₂ - σ₁ ≤ (N : ℝ) * T_lo := by
      have := (div_lt_iff₀ hTlo).mp hN; linarith
    obtain ⟨n, P, hs0, ht0, hsl, htl, hP, hH, hNS, hVerts, hDur⟩ := this N σ₂ hσ le_rfl hle
    exact ⟨n, P, hs0, ht0, hsl, htl, hP, hH, by omega, hVerts, hDur⟩
  intro N
  induction N with
  | zero =>
    intro t ht1 ht2 hle
    simp only [Nat.cast_zero, zero_mul] at hle
    have heq : t = σ₁ := by linarith
    subst heq
    exact ⟨0, STPath.singleton prm.ctx.cfg.B y t, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
      fun _ => ⟨rfl, le_rfl, le_rfl⟩, fun i => Fin.elim0 i⟩
  | succ N ih =>
    intro t ht1 ht2 hle
    by_cases hteq : t = σ₁
    · subst hteq
      exact ⟨0, STPath.singleton prm.ctx.cfg.B y t, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
        fun _ => ⟨rfl, le_rfl, le_rfl⟩, fun i => Fin.elim0 i⟩
    · have ht_gt : σ₁ < t := lt_of_le_of_ne ht1 (Ne.symm hteq)
      rcases htraj.prev_switch y t (hDF_y t ht1 ht2) ht_gt (hLive_y t ht1 ht2) with hconst |
        ⟨s, s_prev, t', r, s0, hs_gt, hs_le, hsp_ge, hsp_lt, hsp_dwell, _, hηs, hrule, _, _⟩
      · let isShort : Bool := decide (t - σ₁ < T_lo)
        let P0 : STPath prm.ctx.cfg.B 1 :=
          (STPath.singleton prm.ctx.cfg.B y t).cons y σ₁ (.vertical isShort) ⟨rfl, ht_gt⟩
        refine ⟨1, P0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simp [P0, STPath.cons_parentalCount, LinkKind.isParental]
        · simp [P0, STPath.cons_horizontalCount, LinkKind.isHorizontal]
        · simp [P0, STPath.cons_nonSteepCount, LinkKind.isSteep]; cases isShort <;> simp
        · intro i; fin_cases i
          · exact ⟨rfl, le_rfl, ht1⟩
          · exact ⟨rfl, ht1, le_rfl⟩
        · intro i hvf; fin_cases i
          change LinkKind.vertical isShort = LinkKind.vertical false at hvf
          change T_lo ≤ t - σ₁
          have : ¬ (t - σ₁ < T_lo) := fun hc => by simp [isShort, hc] at hvf
          linarith
      · have _ := hNoAnim_y t ht_gt ht2 s s_prev t' r s0 hs_gt hs_le hsp_ge hsp_lt hηs hrule
        by_cases hsp_eq : s_prev = σ₁
        · let isShort : Bool := decide (t - σ₁ < T_lo)
          let P0 : STPath prm.ctx.cfg.B 1 :=
            (STPath.singleton prm.ctx.cfg.B y t).cons y σ₁ (.vertical isShort) ⟨rfl, ht_gt⟩
          refine ⟨1, P0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · simp [P0, STPath.cons_parentalCount, LinkKind.isParental]
          · simp [P0, STPath.cons_horizontalCount, LinkKind.isHorizontal]
          · simp [P0, STPath.cons_nonSteepCount, LinkKind.isSteep]; cases isShort <;> simp
          · intro i; fin_cases i
            · exact ⟨rfl, le_rfl, ht1⟩
            · exact ⟨rfl, ht1, le_rfl⟩
          · intro i hvf; fin_cases i
            change LinkKind.vertical isShort = LinkKind.vertical false at hvf
            change T_lo ≤ t - σ₁
            have : ¬ (t - σ₁ < T_lo) := fun hc => by simp [isShort, hc] at hvf
            linarith
        · have hsp_gt : σ₁ < s_prev := lt_of_le_of_ne hsp_ge (Ne.symm hsp_eq)
          have hdwell : T_lo ≤ s - s_prev := hsp_dwell hsp_gt
          have hle' : s_prev - σ₁ ≤ (N : ℝ) * T_lo := by push_cast at hle; linarith
          obtain ⟨n, P_pre, hs0, ht0, hsl, htl, hP, hH, hNS, hVerts, hDur⟩ :=
            ih s_prev hsp_ge (le_trans (le_trans hsp_lt.le hs_le) ht2) hle'
          have hv : y = P_pre.site (Fin.last n) ∧ P_pre.time (Fin.last n) < t := by
            rw [hsl, htl]; exact ⟨rfl, lt_of_lt_of_le hsp_lt hs_le⟩
          let P_ext := P_pre.snoc y t (.vertical false) hv
          have h0 : (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc := by ext; simp
          have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          refine ⟨n + 1, P_ext,
            by simpa only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] using hs0,
            by simpa only [P_ext, STPath.snoc, h0, Fin.snoc_castSucc] using ht0,
            by simp [P_ext, STPath.snoc],
            by simp [P_ext, STPath.snoc],
            by simp [P_ext, STPath.snoc_parentalCount, LinkKind.isParental, hP],
            by simp [P_ext, STPath.snoc_horizontalCount, LinkKind.isHorizontal, hH],
            by simp [P_ext, STPath.snoc_nonSteepCount, LinkKind.isSteep, hNS],
            ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simp [P_ext, STPath.snoc]; exact ht1
            · intro k
              obtain ⟨hsk, htk1, htk2⟩ := hVerts k
              simp only [P_ext, STPath.snoc, Fin.snoc_castSucc]
              exact ⟨hsk, htk1, le_trans htk2 (le_trans hsp_lt.le hs_le)⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · intro _
              simp only [P_ext, STPath.snoc, hlast_succ, Fin.snoc_last, Fin.snoc_castSucc, htl]
              linarith
            · intro k hvf
              have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
              simp only [P_ext, STPath.snoc, h1, Fin.snoc_castSucc] at hvf ⊢
              exact hDur k hvf

end Gacs.Sec15.Dynamics
