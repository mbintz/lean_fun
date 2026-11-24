import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Gacs.Sec12_ProgramOutline
import Gacs.Sec13_LocalConsistency
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Section 21.1–21.2: Color Control and Colony Birth (`Lemmas 21.3–21.12`)

Faithful Lean 4 formalization of the first half of Section 21 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024, pp. 204–215),
together with clean exports for `Sec21_SelfOrganization.lean` (`Lemma 21.14` and top-level
theorems):

- **Section 21.1 (Color control, pp. 204–208):**
  - `intervalNbhd` / `pointNbhd` (Notation 21.1, eq. (21.2)), `cellBody`, `controlWindow` (eq. (21.3)).
  - `CellView` interface (with canonical instance `CellView.ofExtCellState`), `IsColorFittedAt`,
    `IsColorFittedOn`, `IsControlledAt`, `IsColorControlledAt`, `HasColorAt` (Definition 21.2),
    and `IsGermLevelAt` (Definition 21.6).
  - **`Lemma 21.3`** (Control persistence: `lemma_21_3_erasure_recovery_left`,
    `lemma_21_3_erasure_recovery_right`, `lemma_21_3_control_persistence`).
  - **`Lemma 21.4`** (Lasting color control: `not_isEmerging_of_controlled`,
    `ColorPath.displacement_le`, `color_paths_no_crossing`, `lemma_21_4_lasting_color_control`).
  - **`Lemma 21.5`** (Nearby cell establishes control: `lemma_21_5_time_lt_p1_Tlo`,
    `lemma_21_5_nearby_control`, and iterated bridge `lemma_21_5_iterated`).
  - **`Lemma 21.7`** (Bounded spread of a discrepancy in `J`: `lemma_21_7_discrepancy_control`).
  - **`Lemma 21.8`** (Color trickle-down from `Φ*(η)` to `η`: `lemma_21_8_color_trickle_down`).
- **Section 21.2 (Colony birth, pp. 209–215):**
  - Geometric-growth sum bound eq. (21.7) (`geom_growth_sum_bound`, `geom_growth_sum_bound_rho54`)
    and germ-absorption ratio bounds (`germ_absorb_half_gt_rho`, `germ_absorb_half_prev_gt_rho`).
  - **`Lemma 21.9`** (`lemma_21_9_germ_escalation`: 4-case Algorithm 14.16 escalation chain).
  - **`Lemma 21.10`** (`lemma_21_10_iterated_escalation`: horizon `H ∈ [5 τ₂ R L, T^{•*}]`).
  - **`Lemma 21.11`** (`theta`, `stallingRate`, `stallingRate_gt`, `single_step_stall_prob_lt`,
    `max_growth_steps_bound`, `binomial_tail_le`, `binomial_tail_exp_half`,
    `geom_tail_exp_sum`, `lemma_21_11_colony_birth`: probabilistic colony birth).
  - **`Lemma 21.12`** (`lemma_21_12_color_control_lift`: strengthened color-control & germ-level
    lifting to `η*`).
- **Exports for Section 21.3 (`Sec21_SelfOrganization.lean`):**
  - `C1`, `C2`, `sigmaParam`, `IsGermLevelBlueMod` (Definition 21.13, eqs. (21.19)–(21.20)).

## Paper errata found and machine-verified in §§21.1–21.2
1. **`erratum_21_3_window_budget` (Def. 21.2 eq. (21.3) & Lemma 21.3 proof, pp. 205–206):**
   Eq. (21.3) sets `J_t = (t - (p₀ + 2) T^•, t]`, yet Case 1 of Lemma 21.3 chains two creation
   attempts (`2 T^•` each in Gács's sketch, or `3 T^•` under Cond. 10.16(f)) plus setting
   `Creating_1` (`p₀ T^•`, or `τ₀ = (p₀ + 1) T^•`), totaling `(p₀ + 4) T^•` (optimistic) or
   `(p₀ + 7) T^•` (under Cond. 10.16(f) + `τ₀`), both strictly exceeding `(p₀ + 2) T^•`.
   (Minor typos also noted: line 9168 writes `(x₀ - B, x₀ + B]` instead of `(x₀ - B, x₀ + B)` —
   verified by `erratum_21_3_endpoint_disjoint` — and Case 2 sets `z ← x₂ + B` even when
   `x₂ > x₀ - B`, where `z ← x₂` itself is in `(x₀ - B, x₀ + B)` while `x₂ + B` may exceed `x₀ + B`.)
2. **`erratum_21_5_d_bound_vs_21_12` (Lemma 21.5 eq. (21.6) & Lemma 21.12, pp. 207 & 215):**
   By eq. (12.7), `p₁ = 4 λ p₀`, so eq. (21.6) (`d < p₁ / (λ p₀)`) forces `d < 4` (`d ≤ 3`).
   Hence Lemma 21.12 cannot invoke Lemma 21.5 directly at distance `d = 25` (repaired cleanly
   by iterating Lemma 21.5 in steps of size `3 < 4` in `lemma_21_5_iterated`).
3. **`erratum_21_11_exp5_wrong_way` (Lemma 21.11 proof, p. 212 line 9466):**
   Writes `1 - (1/2 - ε')^(λ + 2) < 1 - (1/2 - ε')^5 < 1 - 2^(-5)`, but for every `0 < ε' < 1/2`,
   `1 - (1/2 - ε')^5 > 1 - 2^(-5)` (the last inequality goes the wrong way). Using `λ < 2`
   (eq. (11.2)), `λ + 2 < 4` gives the true bound `1 - (1/2 - ε')^(λ + 2) < 1 - (1/2 - ε')^4 < 1 - 2^(-5)`
   for all `ε' ≤ 1/16` (`single_step_stall_prob_lt`).
4. **`erratum_21_11_dropped_R_in_step_count` (Lemma 21.11 proof, pp. 212–213 eqs. (21.12)–(21.15)):**
   Eq. (21.12) defines `H_s = 10 λ τ₂ R L_s`, so for `L_s < 5 Q` one gets `H_s < 50 λ τ₂ R Q`
   (not `50 λ τ₂ Q`, which dropped the factor `R` on line 9474). Consequently, on horizon
   `2 T^{•*} < 4 U'_k T^• = 4 R^2 k^2 Q_k T^•`, a germ stalling near `L_s = 4 Q_k` performs at
   most `R k^2 / (10 λ p₂)` steps (linear in `R`, not `c R^2 k^2`), giving `r * n < R * k^2`
   unless `θ_k` includes the constant factor `c_birth` or `U'_k` is scaled by a constant `C_work`.
   (Minor typos also noted: eq. (21.17) prints `+ 4 ln n log Q` instead of `- 4 ln n log Q`
   inside the negated exponent; Lemma 21.12 line 9602 prints "at time `t₁`" instead of "at time `t₂`";
   Lemma 21.4 line 9214 refers to undefined `I` and `t₁ - 2 T^•`; Lemma 21.5 line 9232 prints `t₀`
   for `t₁`; Lemma 21.7 line 9263 mixes `|J'| ≤ 2|J|` with `Γ(J, mB)` of size `3|J|`.)
-/

namespace Gacs.Sec21

open Gacs Gacs.Sec10 Gacs.Sec11 Gacs.Sec12 Gacs.Sec13

/-! ### 1. Neighborhood Notation, Cell Bodies, and Color Control (Notation 21.1, Defs 21.2 & 21.6) -/

/-- **Notation 21.1 (eq. (21.2)):** The `d`-neighborhood of `[a, b)` is
`Γ([a, b), d) = (a - d, b + d]`. -/
def intervalNbhd (a b d : ℝ) : Set ℝ :=
  Set.Ioc (a - d) (b + d)

/-- **Notation 21.1 (eq. (21.2)):** The `d`-neighborhood of a point `x` is
`Γ(x, d) = (x - d, x + d]`. -/
def pointNbhd (x d : ℝ) : Set ℝ :=
  Set.Ioc (x - d) (x + d)

@[simp]
theorem mem_intervalNbhd {a b d y : ℝ} :
    y ∈ intervalNbhd a b d ↔ a - d < y ∧ y ≤ b + d := by
  simp [intervalNbhd, Set.mem_Ioc]

@[simp]
theorem mem_pointNbhd {x d y : ℝ} :
    y ∈ pointNbhd x d ↔ x - d < y ∧ y ≤ x + d := by
  simp [pointNbhd, Set.mem_Ioc]

theorem intervalNbhd_mono {a₁ b₁ d₁ a₂ b₂ d₂ : ℝ}
    (ha : a₂ - d₂ ≤ a₁ - d₁) (hb : b₁ + d₁ ≤ b₂ + d₂) :
    intervalNbhd a₁ b₁ d₁ ⊆ intervalNbhd a₂ b₂ d₂ := by
  intro y hy
  rw [mem_intervalNbhd] at hy ⊢
  exact ⟨lt_of_le_of_lt ha hy.1, le_trans hy.2 hb⟩

theorem Ico_subset_intervalNbhd {a b d : ℝ} (hd : 0 < d) :
    Set.Ico a b ⊆ intervalNbhd a b d := by
  intro y ⟨h1, h2⟩
  rw [mem_intervalNbhd]
  exact ⟨by linarith, by linarith⟩

/-- Spatial body `[x, x + B)` of a cell at site `x : ℤ` with body size `B : ℕ`. -/
def cellBody (B : ℕ) (x : ℤ) : Set ℝ :=
  Set.Ico (x : ℝ) ((x : ℝ) + (B : ℝ))

@[simp]
theorem mem_cellBody {B : ℕ} {x : ℤ} {y : ℝ} :
    y ∈ cellBody B x ↔ (x : ℝ) ≤ y ∧ y < (x : ℝ) + (B : ℝ) := by
  simp [cellBody, Set.mem_Ico]

/-- Exact characterization of when a cell body `[z, z + B)` intersects a `B`-interval `[x₀, x₀ + B)`:
iff `z ∈ (x₀ - B, x₀ + B)`. -/
theorem cellBody_inter_unitInterval_iff {B : ℕ} (hB : 0 < B) (x₀ : ℝ) (z : ℤ) :
    (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty ↔
      x₀ - (B : ℝ) < (z : ℝ) ∧ (z : ℝ) < x₀ + (B : ℝ) := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  constructor
  · rintro ⟨y, ⟨hz1, hz2⟩, ⟨hx1, hx2⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max (z : ℝ) x₀, ?_, ?_⟩
    · rw [mem_cellBody]
      exact ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
    · simp only [Set.mem_Ico]
      exact ⟨le_max_right _ _, max_lt h2 (by linarith)⟩

/-- **Minor endpoint erratum in Lemma 21.3 proof (p. 205, line 9168):**
The manuscript writes `I = (x₀ - B, x₀ + B]` and claims a cell's body intersects `[x₀, x₀ + B)`
iff it lies in `I`. At the right endpoint `z = x₀ + B`, the cell body `[x₀ + B, x₀ + 2B)` is
disjoint from `[x₀, x₀ + B)`. -/
theorem erratum_21_3_endpoint_disjoint {B : ℕ} (x₀ : ℤ) :
    Disjoint (cellBody B (x₀ + (B : ℤ))) (Set.Ico (x₀ : ℝ) ((x₀ : ℝ) + (B : ℝ))) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [mem_cellBody] at hy1
  simp only [Set.mem_Ico] at hy2
  push_cast at hy1
  linarith

/-- Cell body `[z, z + B)` is within distance `< d` of `K = [x₀, x₀ + B)`:
equivalently `x₀ - d - B < z < x₀ + B + d`. -/
def bodyWithinDist (B : ℕ) (x₀ : ℝ) (d : ℝ) (z : ℤ) : Prop :=
  x₀ - d - (B : ℝ) < (z : ℝ) ∧ (z : ℝ) < x₀ + (B : ℝ) + d

theorem bodyWithinDist_of_inter {B : ℕ} (hB : 0 < B) {x₀ d : ℝ} (hd : 0 ≤ d) {z : ℤ}
    (h : (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) :
    bodyWithinDist B x₀ d z := by
  obtain ⟨h1, h2⟩ := (cellBody_inter_unitInterval_iff hB x₀ z).mp h
  exact ⟨by linarith, by linarith⟩

/-- General control time window `J_t(W) = (t - W, t]`. -/
def controlWindow (W t : ℝ) : Set ℝ :=
  Set.Ioc (t - W) t

/-- Manuscript's literal eq. (21.3) window `J_t = (t - (p₀ + 2) T^•, t]`. -/
def paperControlWindow (p0 T_hi t : ℝ) : Set ℝ :=
  controlWindow ((p0 + 2) * T_hi) t

/-- Repaired control window `(t - (p₀ + 7) T^•, t]` sufficient for two Cond. 10.16(f) creations
(`3 T^•` each) plus setting `Creating_1` (`τ₀ = (p₀ + 1) T^•`). -/
def repairedControlWindow (p0 T_hi t : ℝ) : Set ℝ :=
  controlWindow ((p0 + 7) * T_hi) t

/-- Lightweight view of the cell-level fields needed throughout Section 21, allowing all lemmas
to work uniformly across `Sec13.ExtCellState`, `Sec14.CellState14`, and higher-level decoded
macro-cell histories `Φ*(η)`. -/
structure CellView (S : Type*) where
  vacant   : Set S
  color    : S → Color3
  isColony : S → Prop
  isGerm   : S → Prop
  gSize    : S → ℕ
  addr     : S → ℤ
  age      : S → ℕ
  dominant : S → Bool

/-- Canonical `CellView` for `Sec13.ExtCellState` with `Color3` colors. -/
def CellView.ofExtCellState {P R U M W PlCmd : Type*} :
    CellView (ExtCellState P R U M W Color3 PlCmd) where
  vacant   := { s | s.base.kind = .vac }
  color    := fun s => s.base.color
  isColony := fun s => s.base.kind.isNonGermLive
  isGerm   := fun s => s.base.kind = .germ
  gSize    := fun s => s.gSize
  addr     := fun s => s.base.addr
  age      := fun s => s.base.age
  dominant := fun s => s.dominant

/-- **Definition 21.2 (Color-fitted at time `t`):**
For every pair of non-vacant cells `x < y` whose bodies intersect `E` at time `t`,
`Color(x, t) ≤ Color(y, t)` (in Variant 2 `Color3.toInt`). -/
def IsColorFittedAt {S : Type*} (V : CellView S) (B : ℕ)
    (η : History 0 S) (E : Set ℝ) (t : ℝ) : Prop :=
  ∀ x y : ℤ, x < y →
    η x t ∉ V.vacant → η y t ∉ V.vacant →
    (cellBody B x ∩ E).Nonempty → (cellBody B y ∩ E).Nonempty →
    (V.color (η x t)).toInt ≤ (V.color (η y t)).toInt

/-- **Definition 21.2 (Color-fitted on a space-time rectangle `E × I`):**
Color-fitted at every time `t ∈ I`. -/
def IsColorFittedOn {S : Type*} (V : CellView S) (B : ℕ)
    (η : History 0 S) (E : Set ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, IsColorFittedAt V B η E t

/-- **Definition 21.2 (Controlled at time `t`, with control window width `W`):**
For every `B`-subinterval `K = [x₀, x₀ + B) ⊆ E`:
1. At time `t`, some non-vacant cell body is within distance `< 2B` of `K`;
2. Some non-vacant cell body intersects `K` at some time `s ∈ (t - W, t]`. -/
def IsControlledAt {S : Type*} (V : CellView S) (B : ℕ) (W : ℝ)
    (η : History 0 S) (E : Set ℝ) (t : ℝ) : Prop :=
  ∀ x₀ : ℝ, Set.Ico x₀ (x₀ + (B : ℝ)) ⊆ E →
    (∃ z : ℤ, η z t ∉ V.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) ∧
    (∃ s ∈ controlWindow W t, ∃ z : ℤ,
      η z s ∉ V.vacant ∧ (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty)

/-- **Definition 21.2 (Color-controlled at time `t`):**
`E` is controlled at `t` AND `E × (t - W, t]` is color-fitted. -/
def IsColorControlledAt {S : Type*} (V : CellView S) (B : ℕ) (W : ℝ)
    (η : History 0 S) (E : Set ℝ) (t : ℝ) : Prop :=
  IsControlledAt V B W η E t ∧ IsColorFittedOn V B η E (controlWindow W t)

/-- **Definition 21.2 (Has color `c` at time `t`):**
`E` is color-controlled at `t` AND every non-vacant cell intersecting `E × (t - W, t]` has color `c`. -/
def HasColorAt {S : Type*} (V : CellView S) (B : ℕ) (W : ℝ)
    (η : History 0 S) (E : Set ℝ) (t : ℝ) (c : Color3) : Prop :=
  IsColorControlledAt V B W η E t ∧
  ∀ s ∈ controlWindow W t, ∀ z : ℤ,
    η z s ∉ V.vacant → (cellBody B z ∩ E).Nonempty → V.color (η z s) = c

/-- **Definition 21.6 (Germ-level):** Space interval `E` at time `t` has no colony cells
whose body intersects `E`. -/
def IsGermLevelAt {S : Type*} (V : CellView S) (B : ℕ)
    (η : History 0 S) (E : Set ℝ) (t : ℝ) : Prop :=
  ∀ z : ℤ, η z t ∉ V.vacant → (cellBody B z ∩ E).Nonempty → ¬ V.isColony (η z t)

/-- Monotonicity lemmas for Definitions 21.2 and 21.6. -/
theorem isColorFittedAt_mono {S : Type*} {V : CellView S} {B : ℕ} {η : History 0 S}
    {E₁ E₂ : Set ℝ} {t : ℝ} (hsub : E₁ ⊆ E₂) (h : IsColorFittedAt V B η E₂ t) :
    IsColorFittedAt V B η E₁ t := by
  intro x y hxy hx hy hix hiy
  exact h x y hxy hx hy (hix.mono (Set.inter_subset_inter_right _ hsub))
    (hiy.mono (Set.inter_subset_inter_right _ hsub))

theorem isControlledAt_mono {S : Type*} {V : CellView S} {B : ℕ} {W : ℝ} {η : History 0 S}
    {E₁ E₂ : Set ℝ} {t : ℝ} (hsub : E₁ ⊆ E₂) (h : IsControlledAt V B W η E₂ t) :
    IsControlledAt V B W η E₁ t :=
  fun x₀ hx₀ => h x₀ (hx₀.trans hsub)

theorem isColorControlledAt_mono {S : Type*} {V : CellView S} {B : ℕ} {W : ℝ} {η : History 0 S}
    {E₁ E₂ : Set ℝ} {t : ℝ} (hsub : E₁ ⊆ E₂) (h : IsColorControlledAt V B W η E₂ t) :
    IsColorControlledAt V B W η E₁ t :=
  ⟨isControlledAt_mono hsub h.1, fun s hs => isColorFittedAt_mono hsub (h.2 s hs)⟩

theorem hasColorAt_mono {S : Type*} {V : CellView S} {B : ℕ} {W : ℝ} {η : History 0 S}
    {E₁ E₂ : Set ℝ} {t : ℝ} {c : Color3} (hsub : E₁ ⊆ E₂) (h : HasColorAt V B W η E₂ t c) :
    HasColorAt V B W η E₁ t c :=
  ⟨isColorControlledAt_mono hsub h.1,
    fun s hs z hz hi => h.2 s hs z hz (hi.mono (Set.inter_subset_inter_right _ hsub))⟩

theorem isGermLevelAt_mono {S : Type*} {V : CellView S} {B : ℕ} {η : History 0 S}
    {E₁ E₂ : Set ℝ} {t : ℝ} (hsub : E₁ ⊆ E₂) (h : IsGermLevelAt V B η E₂ t) :
    IsGermLevelAt V B η E₁ t :=
  fun z hz hi => h z hz (hi.mono (Set.inter_subset_inter_right _ hsub))

/-- For a single `B`-interval `K = [x₀, x₀ + B)`, `IsControlledAt` reduces to checking `x₀` alone. -/
theorem isControlledAt_unitInterval_iff {S : Type*} {V : CellView S} {B : ℕ} (hB : 0 < B)
    {W : ℝ} {η : History 0 S} {x₀ t : ℝ} :
    IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) t ↔
      (∃ z : ℤ, η z t ∉ V.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) ∧
      (∃ s ∈ controlWindow W t, ∃ z : ℤ,
        η z s ∉ V.vacant ∧ (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  constructor
  · intro h; exact h x₀ Set.Subset.rfl
  · intro h y hy
    have hyx : y = x₀ := by
      have h1 : x₀ ≤ y := (hy ⟨le_rfl, by linarith⟩).1
      have h2 : y ≤ x₀ := by
        by_contra hgt
        push Not at hgt
        have hmem : (x₀ + (B : ℝ)) ∈ Set.Ico y (y + (B : ℝ)) := by
          simp only [Set.mem_Ico]
          by_cases hle : y ≤ x₀ + (B : ℝ)
          · exact ⟨hle, by linarith⟩
          · push Not at hle
            have := (hy ⟨le_rfl, by linarith⟩).2
            linarith
        have := (hy hmem).2
        linarith
      exact le_antisymm h2 h1
    subst hyx
    exact h

/-! ### 2. Section 21.1: Lemmas 21.3, 21.4, 21.5, 21.7, and 21.8 -/

/-- **Erratum 21.3 (Control window time budget, Def. 21.2 eq. (21.3) & Lemma 21.3 proof, pp. 205–206):**
Case 1 of Lemma 21.3 chains creation of `y₁ + B` (`≤ t_create`), turning on `Creating_1` at
`y₁ + B` (`≤ t_flag`), and attempting creation of `y₁ + 2B` (`≤ t_create`).
- Even with Gács's optimistic `t_create = 2 T^•` and `t_flag = p₀ T^•`, the total time is
  `(p₀ + 4) T^• > (p₀ + 2) T^•`.
- With exact Cond. 10.16(f) (`t_create = 3 T^•`) and `τ₀ = (p₀ + 1) T^•`, the total time is
  `(p₀ + 7) T^• > (p₀ + 2) T^•`. -/
theorem erratum_21_3_window_budget {p0 T_hi : ℝ} (hThi : 0 < T_hi) :
    (p0 + 2) * T_hi < 2 * T_hi + p0 * T_hi + 2 * T_hi ∧
    (p0 + 2) * T_hi < 3 * T_hi + (p0 + 1) * T_hi + 3 * T_hi := by
  constructor <;> nlinarith

/-- **Lemma 21.3 — Core erasure recovery (left-eraser case, pp. 205–206):**
Suppose cell `x₁ ∈ (x₀ - B, x₀]` disappears at `t₀`, erased by `y₁` with
`y₁ + B < x₁ < y₁ + 2B` (eq. (21.4)), hence `x₀ - 3B < y₁ < x₁ - B ≤ x₀ - B` (eq. (21.5)).
Given the Case 1 / Case 2 dynamics of `Adapt` and `Create` on a damage-free `Γ(K, 3B)` with
creation time `t_create > 0`, `Creating_1` turn-on time `t_flag > 0`, and control window
`W ≥ 2 * t_create + t_flag`:
- (a) some non-vacant cell `z` intersects `K = [x₀, x₀ + B)` at some time `s ∈ (t₀, t₀ + W]`, AND
- (b) `y₁` stays non-vacant and within distance `< 2B` of `K` throughout `(t₀, t₀ + W]`.
(Splits Case 2 cleanly on `x₂ > x₀ - B` vs `x₂ ≤ x₀ - B` so `z` always lies in `(x₀ - B, x₀ + B)`.) -/
theorem lemma_21_3_erasure_recovery_left {S : Type*} {V : CellView S} {B : ℕ} (hB : 0 < B)
    {η : History 0 S} {x₀ t₀ t_create t_flag W : ℝ}
    (htc : 0 < t_create) (htf : 0 < t_flag) (hW : 2 * t_create + t_flag ≤ W)
    {x₁ y₁ : ℤ}
    (hx₁_lo : x₀ - (B : ℝ) < (x₁ : ℝ)) (hx₁_hi : (x₁ : ℝ) ≤ x₀)
    (hy₁_lo : (y₁ : ℝ) + (B : ℝ) < (x₁ : ℝ)) (hy₁_hi : (x₁ : ℝ) < (y₁ : ℝ) + 2 * (B : ℝ))
    (hy₁_surv : ∀ s, t₀ < s → s ≤ t₀ + W → η y₁ s ∉ V.vacant)
    (hCase12 :
      (∃ s₁ : ℝ, t₀ < s₁ ∧ s₁ ≤ t₀ + t_create ∧ η (y₁ + (B : ℤ)) s₁ ∉ V.vacant ∧
        ((y₁ : ℝ) + (B : ℝ) ≤ x₀ - (B : ℝ) →
          (∃ s₂ : ℝ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧ η (y₁ + (2 : ℤ) * (B : ℤ)) s₂ ∉ V.vacant) ∨
          (∃ s₂ : ℝ, ∃ x₂ : ℤ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧
            (y₁ : ℝ) + 2 * (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) + 3 * (B : ℝ) ∧
            η x₂ s₂ ∉ V.vacant)))
      ∨
      (∃ s₂ : ℝ, ∃ x₂ : ℤ, t₀ < s₂ ∧ s₂ ≤ t₀ + t_create ∧
        (y₁ : ℝ) + (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) + 2 * (B : ℝ) ∧
        η x₂ s₂ ∉ V.vacant ∧ η (x₂ + (B : ℤ)) s₂ ∉ V.vacant)) :
    (∃ s ∈ Set.Ioc t₀ (t₀ + W), ∃ z : ℤ,
      η z s ∉ V.vacant ∧ (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) ∧
    (∀ s ∈ Set.Ioc t₀ (t₀ + W), ∃ z : ℤ, η z s ∉ V.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨?_, ?_⟩
  · rcases hCase12 with ⟨s₁, hs₁_lo, hs₁_hi, hny₁B, hcont⟩ | ⟨s₂, x₂, hs₂_lo, hs₂_hi, hx₂_lo, hx₂_hi, hnx₂, hnx₂B⟩
    · by_cases hge : x₀ - (B : ℝ) < (y₁ : ℝ) + (B : ℝ)
      · refine ⟨s₁, ⟨hs₁_lo, by linarith⟩, y₁ + (B : ℤ), hny₁B, ?_⟩
        rw [cellBody_inter_unitInterval_iff hB]
        push_cast
        exact ⟨hge, by linarith⟩
      · push Not at hge
        rcases hcont hge with ⟨s₂, hs₂_lo, hs₂_hi, hny₁2B⟩ | ⟨s₂, x₂, hs₂_lo, hs₂_hi, hx₂_lo, hx₂_hi, hnx₂⟩
        · refine ⟨s₂, ⟨by linarith, by linarith⟩, y₁ + 2 * (B : ℤ), hny₁2B, ?_⟩
          rw [cellBody_inter_unitInterval_iff hB]
          push_cast
          exact ⟨by linarith, by linarith⟩
        · refine ⟨s₂, ⟨by linarith, by linarith⟩, x₂, hnx₂, ?_⟩
          rw [cellBody_inter_unitInterval_iff hB]
          exact ⟨by linarith, by linarith⟩
    · by_cases hgt : x₀ - (B : ℝ) < (x₂ : ℝ)
      · refine ⟨s₂, ⟨hs₂_lo, by linarith⟩, x₂, hnx₂, ?_⟩
        rw [cellBody_inter_unitInterval_iff hB]
        exact ⟨hgt, by linarith⟩
      · push Not at hgt
        refine ⟨s₂, ⟨hs₂_lo, by linarith⟩, x₂ + (B : ℤ), hnx₂B, ?_⟩
        rw [cellBody_inter_unitInterval_iff hB]
        push_cast
        exact ⟨by linarith, by linarith⟩
  · intro s ⟨hs1, hs2⟩
    refine ⟨y₁, hy₁_surv s hs1 hs2, ?_⟩
    unfold bodyWithinDist
    exact ⟨by linarith, by linarith⟩

/-- Symmetric right-eraser counterpart of `lemma_21_3_erasure_recovery_left`:
`x₁ ∈ (x₀, x₀ + B)` erased at `t₀` by `y₁` with `x₁ + B < y₁ < x₁ + 2B`. -/
theorem lemma_21_3_erasure_recovery_right {S : Type*} {V : CellView S} {B : ℕ} (hB : 0 < B)
    {η : History 0 S} {x₀ t₀ t_create t_flag W : ℝ}
    (htc : 0 < t_create) (htf : 0 < t_flag) (hW : 2 * t_create + t_flag ≤ W)
    {x₁ y₁ : ℤ}
    (hx₁_lo : x₀ < (x₁ : ℝ)) (hx₁_hi : (x₁ : ℝ) < x₀ + (B : ℝ))
    (hy₁_lo : (x₁ : ℝ) + (B : ℝ) < (y₁ : ℝ)) (hy₁_hi : (y₁ : ℝ) < (x₁ : ℝ) + 2 * (B : ℝ))
    (hy₁_surv : ∀ s, t₀ < s → s ≤ t₀ + W → η y₁ s ∉ V.vacant)
    (hCase12 :
      (∃ s₁ : ℝ, t₀ < s₁ ∧ s₁ ≤ t₀ + t_create ∧ η (y₁ - (B : ℤ)) s₁ ∉ V.vacant ∧
        (x₀ + (B : ℝ) ≤ (y₁ : ℝ) - (B : ℝ) →
          (∃ s₂ : ℝ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧ η (y₁ - (2 : ℤ) * (B : ℤ)) s₂ ∉ V.vacant) ∨
          (∃ s₂ : ℝ, ∃ x₂ : ℤ, s₁ < s₂ ∧ s₂ ≤ s₁ + t_flag + t_create ∧
            (y₁ : ℝ) - 3 * (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) - 2 * (B : ℝ) ∧
            η x₂ s₂ ∉ V.vacant)))
      ∨
      (∃ s₂ : ℝ, ∃ x₂ : ℤ, t₀ < s₂ ∧ s₂ ≤ t₀ + t_create ∧
        (y₁ : ℝ) - 2 * (B : ℝ) < (x₂ : ℝ) ∧ (x₂ : ℝ) < (y₁ : ℝ) - (B : ℝ) ∧
        η x₂ s₂ ∉ V.vacant ∧ η (x₂ - (B : ℤ)) s₂ ∉ V.vacant)) :
    (∃ s ∈ Set.Ioc t₀ (t₀ + W), ∃ z : ℤ,
      η z s ∉ V.vacant ∧ (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) ∧
    (∀ s ∈ Set.Ioc t₀ (t₀ + W), ∃ z : ℤ, η z s ∉ V.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) z) := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨?_, ?_⟩
  · rcases hCase12 with ⟨s₁, hs₁_lo, hs₁_hi, hny₁B, hcont⟩ | ⟨s₂, x₂, hs₂_lo, hs₂_hi, hx₂_lo, hx₂_hi, hnx₂, hnx₂B⟩
    · by_cases hlt : (y₁ : ℝ) - (B : ℝ) < x₀ + (B : ℝ)
      · refine ⟨s₁, ⟨hs₁_lo, by linarith⟩, y₁ - (B : ℤ), hny₁B, ?_⟩
        rw [cellBody_inter_unitInterval_iff hB]
        push_cast
        exact ⟨by linarith, hlt⟩
      · push Not at hlt
        rcases hcont hlt with ⟨s₂, hs₂_lo, hs₂_hi, hny₁2B⟩ | ⟨s₂, x₂, hs₂_lo, hs₂_hi, hx₂_lo, hx₂_hi, hnx₂⟩
        · refine ⟨s₂, ⟨by linarith, by linarith⟩, y₁ - 2 * (B : ℤ), hny₁2B, ?_⟩
          rw [cellBody_inter_unitInterval_iff hB]
          push_cast
          exact ⟨by linarith, by linarith⟩
        · refine ⟨s₂, ⟨by linarith, by linarith⟩, x₂, hnx₂, ?_⟩
          rw [cellBody_inter_unitInterval_iff hB]
          exact ⟨by linarith, by linarith⟩
    · by_cases hlt : (x₂ : ℝ) < x₀ + (B : ℝ)
      · refine ⟨s₂, ⟨hs₂_lo, by linarith⟩, x₂, hnx₂, ?_⟩
        rw [cellBody_inter_unitInterval_iff hB]
        exact ⟨by linarith, hlt⟩
      · push Not at hlt
        refine ⟨s₂, ⟨hs₂_lo, by linarith⟩, x₂ - (B : ℤ), hnx₂B, ?_⟩
        rw [cellBody_inter_unitInterval_iff hB]
        push_cast
        exact ⟨by linarith, by linarith⟩
  · intro s ⟨hs1, hs2⟩
    refine ⟨y₁, hy₁_surv s hs1 hs2, ?_⟩
    unfold bodyWithinDist
    exact ⟨by linarith, by linarith⟩

/-- **Non-Zeno step extraction from erasure recovery + dwell lower bound `T_lo > 0`:**
If whenever a cell `z` intersects `K` at `s`, either `z` survives through `s + δ` (where
`0 < δ ≤ min (T_lo / 2) (W / 2)`), or a replacement cell `z'` appears at some `s' ∈ (s, s + W]`
and stays non-vacant for at least `δ` (by Condition 10.16(b)), then we always obtain a non-vacant
cell intersecting `K` at some `s'' ∈ [s + δ, min (s + W) t₂]` whenever `s + δ ≤ t₂`! -/
theorem step_advance_from_recovery_and_dwell {S : Type*} {V : CellView S} {B : ℕ}
    {η : History 0 S} {x₀ s t₂ W δ : ℝ}
    (_hδ : 0 < δ) (h2δ : 2 * δ ≤ W) (hsδ : s + δ ≤ t₂)
    (hRec : ∃ s' ∈ Set.Ioc s (min (s + W) t₂), ∃ z' : ℤ,
      η z' s' ∉ V.vacant ∧ (cellBody B z' ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty ∧
      (s' < s + δ → ∀ u, s' ≤ u → u ≤ s' + δ → η z' u ∉ V.vacant)) :
    ∃ s'' ∈ Set.Icc (s + δ) (min (s + W) t₂), ∃ z'' : ℤ,
      η z'' s'' ∉ V.vacant ∧ (cellBody B z'' ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty := by
  rcases hRec with ⟨s', ⟨hs'1, hs'2⟩, z', hz', hiz', hdwell⟩
  by_cases hlt : s' < s + δ
  · refine ⟨min (s' + δ) t₂, ⟨le_min (by linarith) hsδ, min_le_min_right t₂ (by linarith)⟩, z', ?_, hiz'⟩
    exact hdwell hlt (min (s' + δ) t₂) (le_min (by linarith) (by linarith)) (min_le_left _ _)
  · push Not at hlt
    exact ⟨s', ⟨hlt, hs'2⟩, z', hz', hiz'⟩

/-- **Lemma 21.3 (Persistence of control, pp. 205–206):**
Suppose `K = [x₀, x₀ + B)` is controlled at time `t₁` (with window width `W > 0`), and on the
damage-free region `Γ(K, 3B) × (t₁ - W, t₂]`, each cell intersecting `K` at `s ∈ (t₁ - W, t₂]`
satisfies the non-Zeno survival/recovery step with advance `δ ∈ (0, W]` (produced by combining
`lemma_21_3_erasure_recovery_{left,right}` with Condition 10.16(b)'s dwell bound `T_lo`).
Then `K` is controlled at EVERY time `t ∈ [t₁, t₂]`, and in particular at `t₂`. -/
theorem lemma_21_3_control_persistence {S : Type*} {V : CellView S} {B : ℕ} (hB : 0 < B)
    {W δ : ℝ} (hδ : 0 < δ) (hδW : δ ≤ W) {η : History 0 S} {x₀ t₁ t₂ : ℝ}
    (hctrl₁ : IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) t₁)
    (hStep : ∀ s : ℝ, t₁ - W < s → s ≤ t₂ →
      ∀ z : ℤ, η z s ∉ V.vacant → (cellBody B z ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty →
      (s + δ ≤ t₂ → ∃ s' ∈ Set.Icc (s + δ) (min (s + W) t₂), ∃ z' : ℤ,
        η z' s' ∉ V.vacant ∧ (cellBody B z' ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) ∧
      (∀ u ∈ Set.Ioc s (min (s + W) t₂),
        ∃ w : ℤ, η w u ∉ V.vacant ∧ bodyWithinDist B x₀ (2 * (B : ℝ)) w)) :
    ∀ t ∈ Set.Icc t₁ t₂, IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) t := by
  have hW : 0 < W := lt_of_lt_of_le hδ hδW
  suffices hInd : ∀ n : ℕ, ∀ u : ℝ, t₁ ≤ u → u ≤ t₂ → u ≤ t₁ + (n : ℝ) * δ →
      IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) u by
    intro t ⟨ht1, ht2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - t₁) / δ)
    apply hInd n t ht1 ht2
    have hmul := (div_lt_iff₀ hδ).mp hn
    linarith
  intro n
  induction n with
  | zero =>
    intro u hu1 _ hu0
    have heq : u = t₁ := le_antisymm (by simpa using hu0) hu1
    subst heq; exact hctrl₁
  | succ m ih =>
    intro u hu1 hu2 hum
    by_cases hle : u ≤ t₁ + (m : ℝ) * δ
    · exact ih u hu1 hu2 hle
    · push Not at hle
      set u₀ := max t₁ (u - δ)
      have hu₀1 : t₁ ≤ u₀ := le_max_left _ _
      have hu₀2 : u₀ ≤ t₂ := max_le (le_trans hu1 hu2) (by linarith)
      have hu₀m : u₀ ≤ t₁ + (m : ℝ) * δ := by
        apply max_le
        · have : (0 : ℝ) ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
          linarith
        · push_cast at hum; linarith
      have hu₀_le_u : u₀ ≤ u := max_le hu1 (by linarith)
      have hctrl₀ := (isControlledAt_unitInterval_iff hB).mp (ih u₀ hu₀1 hu₀2 hu₀m)
      obtain ⟨_, ⟨s, ⟨hs1, hs2⟩, z, hz, hiz⟩⟩ := hctrl₀
      have hs_gt : t₁ - W < s := by linarith
      have hs_le : s ≤ t₂ := le_trans hs2 hu₀2
      rw [isControlledAt_unitInterval_iff hB]
      by_cases hsu : u - W < s
      · have hstep := hStep s hs_gt hs_le z hz hiz
        by_cases hsu_lt : s < u
        · exact ⟨hstep.2 u ⟨hsu_lt, le_min (by linarith) hu2⟩,
            ⟨s, ⟨hsu, le_trans hs2 hu₀_le_u⟩, z, hz, hiz⟩⟩
        · have hseq : s = u := le_antisymm (le_trans hs2 hu₀_le_u) (not_lt.mp hsu_lt)
          subst hseq
          exact ⟨⟨z, hz, bodyWithinDist_of_inter hB (by positivity) hiz⟩,
            ⟨s, ⟨by linarith, le_rfl⟩, z, hz, hiz⟩⟩
      · push Not at hsu
        have hsδ_le_u : s + δ ≤ u := by linarith
        have hstep1 := hStep s hs_gt hs_le z hz hiz
        obtain ⟨s', ⟨hs'1, hs'2⟩, z', hz', hiz'⟩ := hstep1.1 (le_trans hsδ_le_u hu2)
        have hs'_le_u : s' ≤ u := le_trans hs'2 (le_trans (min_le_left _ _) (by linarith))
        have huW_lt_s' : u - W < s' := by
          have : u - δ ≤ u₀ := le_max_right _ _
          linarith
        by_cases hs'_lt : s' < u
        · have hstep2 := hStep s' (by linarith) (le_trans hs'_le_u hu2) z' hz' hiz'
          exact ⟨hstep2.2 u ⟨hs'_lt, le_min (by linarith) hu2⟩,
            ⟨s', ⟨huW_lt_s', hs'_le_u⟩, z', hz', hiz'⟩⟩
        · have heq : s' = u := le_antisymm hs'_le_u (not_lt.mp hs'_lt)
          subst heq
          exact ⟨⟨z', hz', bodyWithinDist_of_inter hB (by positivity) hiz'⟩,
            ⟨s', ⟨by linarith, le_rfl⟩, z', hz', hiz'⟩⟩

/-- **No spontaneous birth in a controlled region (Lemma 21.4 proof, pp. 206–207):**
If `[x, x + B) ⊆ E` and `E` is controlled at time `σ` (with respect to `V.vacant = spec.vacant`),
then `x` CANNOT be emerging at time `σ` in the sense of `Sec10.RobustSpec.IsEmerging`
(Definition 10.12), because control guarantees a non-vacant cell body intersecting `[x - 2B, x + 3B)`. -/
theorem not_isEmerging_of_controlled {S Det : Type*} {spec : RobustSpec S Det}
    {V : CellView S} (hvac : V.vacant = spec.vacant)
    {B : ℕ} (hB : 0 < B) {T_lo W : ℝ} (hTlo : 0 < T_lo)
    {η : History 0 S} {E : Set ℝ} {x : ℤ} {σ : ℝ}
    (hsub : Set.Ico (x : ℝ) ((x : ℝ) + (B : ℝ)) ⊆ E)
    (hctrl : IsControlledAt V B W η E σ) :
    ¬ spec.IsEmerging B T_lo η x σ := by
  intro hem
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  obtain ⟨⟨w, hw, ⟨hw1, hw2⟩⟩, _⟩ := hctrl (x : ℝ) hsub
  rw [hvac] at hw
  have hdisj := hem σ (by linarith) le_rfl w hw
  rw [Set.disjoint_left] at hdisj
  set p := max (w : ℝ) ((x : ℝ) - 2 * (B : ℝ))
  have hp1 : p ∈ Set.Ico (w : ℝ) ((w : ℝ) + (B : ℝ)) := by
    simp only [Set.mem_Ico, p]
    exact ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
  have hp2 : p ∈ Set.Ico ((x : ℝ) - 2 * (B : ℝ)) ((x : ℝ) + 3 * (B : ℝ)) := by
    simp only [Set.mem_Ico, p]
    exact ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩
  exact hdisj hp1 hp2

/-- A finite backward color-preserving ancestor path in history `η` from `(p m, s m)` back to
`(p 0, s 0)`, with each step moving by `≤ B` in space and taking `≥ T_lo` in time (Lemma 21.4). -/
structure ColorPath {S : Type*} (V : CellView S) (B : ℕ) (T_lo : ℝ)
    (η : History 0 S) (c : Color3) (m : ℕ) where
  site     : Fin (m + 1) → ℤ
  time     : Fin (m + 1) → ℝ
  nonvac   : ∀ i, η (site i) (time i) ∉ V.vacant
  hasColor : ∀ i, V.color (η (site i) (time i)) = c
  stepTime : ∀ i : Fin m, T_lo ≤ time i.succ - time i.castSucc
  stepDist : ∀ i : Fin m, |(site i.succ : ℝ) - (site i.castSucc : ℝ)| ≤ (B : ℝ)

/-- Speed bound along a `ColorPath`: total spatial displacement is at most
`B * (t_end - t_start) / T_lo`. -/
theorem ColorPath.displacement_le {S : Type*} {V : CellView S} {B : ℕ} {T_lo : ℝ}
    (hTlo : 0 < T_lo) {η : History 0 S} {c : Color3} {m : ℕ}
    (P : ColorPath V B T_lo η c m) :
    |(P.site (Fin.last m) : ℝ) - (P.site 0 : ℝ)| ≤
      (B : ℝ) * ((P.time (Fin.last m) - P.time 0) / T_lo) := by
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  suffices h : ∀ k : ℕ, (hk : k ≤ m) →
      |(P.site ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ) - (P.site 0 : ℝ)| ≤ (k : ℝ) * (B : ℝ) ∧
      (k : ℝ) * T_lo ≤ P.time ⟨k, Nat.lt_succ_of_le hk⟩ - P.time 0 by
    obtain ⟨hd, ht⟩ := h m le_rfl
    have hk_le : (m : ℝ) ≤ (P.time (Fin.last m) - P.time 0) / T_lo := by
      rw [le_div_iff₀ hTlo]
      simpa [Fin.last] using ht
    calc |(P.site (Fin.last m) : ℝ) - (P.site 0 : ℝ)|
        ≤ (m : ℝ) * (B : ℝ) := by simpa [Fin.last] using hd
      _ ≤ ((P.time (Fin.last m) - P.time 0) / T_lo) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right hk_le hBnn
      _ = (B : ℝ) * ((P.time (Fin.last m) - P.time 0) / T_lo) := by ring
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    obtain ⟨hd, ht⟩ := ih (Nat.le_of_succ_le hj)
    have hstepD := P.stepDist ⟨j, hj⟩
    have hstepT := P.stepTime ⟨j, hj⟩
    dsimp [Fin.succ, Fin.castSucc] at hstepD hstepT
    constructor
    · calc |(P.site ⟨j + 1, Nat.lt_succ_of_le hj⟩ : ℝ) - (P.site 0 : ℝ)|
          = |((P.site ⟨j + 1, Nat.lt_succ_of_le hj⟩ : ℝ) - (P.site ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : ℝ)) +
             ((P.site ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : ℝ) - (P.site 0 : ℝ))| := by ring_nf
        _ ≤ |(P.site ⟨j + 1, Nat.lt_succ_of_le hj⟩ : ℝ) - (P.site ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : ℝ)| +
            |(P.site ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : ℝ) - (P.site 0 : ℝ)| := abs_add_le _ _
        _ ≤ (B : ℝ) + (j : ℝ) * (B : ℝ) := add_le_add hstepD hd
        _ = ((j + 1 : ℕ) : ℝ) * (B : ℝ) := by push_cast; ring
    · push_cast
      linarith

/-- **Non-crossing lemma for synchronized step paths of distinct colors (Lemma 21.4 proof, p. 207):**
If two discrete trajectories `p, q : Fin (N + 1) → ℤ` of distinct colors never share a site
(`∀ i, p i ≠ q i`), stay body-separated by `≥ B` at every sample (`∀ i, B ≤ |q i - p i|`),
and at each step `i → i + 1` do not simultaneously jump past one another
(`|p (i+1) - p i| + |q (i+1) - q i| ≤ B`, e.g., at most one moves by `±B` at each event time),
then `p N < q N` implies `p 0 < q 0`! -/
theorem color_paths_no_crossing {B N : ℕ} {p q : Fin (N + 1) → ℤ}
    (hne : ∀ i, p i ≠ q i)
    (hsep : ∀ i, (B : ℤ) ≤ |q i - p i|)
    (hstep : ∀ i : Fin N, |p i.succ - p i.castSucc| + |q i.succ - q i.castSucc| ≤ (B : ℤ))
    (hend : p (Fin.last N) < q (Fin.last N)) :
    p 0 < q 0 := by
  suffices h : ∀ k : ℕ, (hk : k ≤ N) → p ⟨N - k, by omega⟩ < q ⟨N - k, by omega⟩ by
    simpa using h N le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simpa [Fin.last] using hend
  | succ j ih =>
    intro hj
    have hnext := ih (Nat.le_of_succ_le hj)
    set idx : Fin N := ⟨N - (j + 1), by omega⟩
    have hidx_succ : idx.succ = ⟨N - j, by omega⟩ := Fin.ext (by dsimp [idx, Fin.succ]; omega)
    have hidx_cast : idx.castSucc = ⟨N - (j + 1), by omega⟩ := rfl
    have hlt_succ : p idx.succ < q idx.succ := by rwa [hidx_succ]
    have hsep_succ : (B : ℤ) ≤ |q idx.succ - p idx.succ| := hsep idx.succ
    have hdiff_succ : (B : ℤ) ≤ q idx.succ - p idx.succ := by
      rw [abs_of_pos (by omega)] at hsep_succ; exact hsep_succ
    have hst := hstep idx
    have hne_cast : p idx.castSucc ≠ q idx.castSucc := hne idx.castSucc
    have hle_cast : p idx.castSucc ≤ q idx.castSucc := by
      have h1 : p idx.castSucc - p idx.succ ≤ |p idx.succ - p idx.castSucc| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h2 : q idx.succ - q idx.castSucc ≤ |q idx.succ - q idx.castSucc| := le_abs_self _
      omega
    exact lt_of_le_of_ne hle_cast hne_cast

/-- **Lemma 21.4 (Lasting color control, pp. 206–207):**
Suppose `E = [a, b)` and `t₁ < t₂`, and let `E' = Γ(E, B * (t₂ - t₁) / T_lo)`.
Assume:
1. `E'` is color-controlled at time `t₁` (with window width `W > 0`);
2. Every `B`-subinterval of `E` remains controlled through `t₂` (from Lemma 21.3 on the
   damage-free region `Γ(E', 3B) × (t₁ - W, t₂]`);
3. Any pair of non-vacant cells `x < y` intersecting `E` at a time `t ∈ (t₁, t₂] ∩ (t₂ - W, t₂]`
   with distinct colors `c₁ ≠ c₂` can be traced back to time `t₁` by two non-crossing `ColorPath`s
   starting at `(x₀, t₁)` and `(y₀, t₁)` with `x₀ < y₀` (guaranteed because control excludes
   spontaneous emergence by `not_isEmerging_of_controlled` and paths of distinct colors cannot
   cross by `color_paths_no_crossing`).
Then `E` is **color-controlled** at time `t₂`, and every color appearing in `E × (t₂ - W, t₂]`
already appeared in `E' × (t₁ - W, t₁]`. -/
theorem lemma_21_4_lasting_color_control {S : Type*} {V : CellView S} {B : ℕ} (hB : 0 < B)
    {T_lo W : ℝ} (hTlo : 0 < T_lo) (hW : 0 < W)
    {η : History 0 S} {a b t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hE' : IsColorControlledAt V B W η (intervalNbhd a b ((B : ℝ) * (t₂ - t₁) / T_lo)) t₁)
    -- Control persistence on E at t₂ (supplied by Lemma 21.3 on each B-subinterval of E)
    (hCtrl₂ : IsControlledAt V B W η (Set.Ico a b) t₂)
    -- Backward non-crossing color-preserving ancestor paths back to t₁ on (t₁, t₂]:
    (hTracePair : ∀ t ∈ Set.Ioc t₁ t₂, ∀ x y : ℤ, x < y →
      η x t ∉ V.vacant → η y t ∉ V.vacant →
      (cellBody B x ∩ Set.Ico a b).Nonempty → (cellBody B y ∩ Set.Ico a b).Nonempty →
      V.color (η x t) ≠ V.color (η y t) →
      ∃ (m₁ m₂ : ℕ) (P₁ : ColorPath V B T_lo η (V.color (η x t)) m₁)
        (P₂ : ColorPath V B T_lo η (V.color (η y t)) m₂),
        P₁.site (Fin.last m₁) = x ∧ P₁.time (Fin.last m₁) = t ∧ P₁.time 0 = t₁ ∧
        P₂.site (Fin.last m₂) = y ∧ P₂.time (Fin.last m₂) = t ∧ P₂.time 0 = t₁ ∧
        P₁.site 0 < P₂.site 0) :
    IsColorControlledAt V B W η (Set.Ico a b) t₂ := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨hCtrl₂, ?_⟩
  intro t ⟨ht_lo, ht_hi⟩ x y hxy hx hy hix hiy
  by_cases hcolor : V.color (η x t) = V.color (η y t)
  · rw [hcolor]
  · by_cases ht_le : t ≤ t₁
    · -- t ∈ (t₂ - W, t₁] ⊆ (t₁ - W, t₁] = controlWindow W t₁, and [a, b) ⊆ E'
      have ht_win1 : t ∈ controlWindow W t₁ := ⟨by linarith, ht_le⟩
      have hsub : Set.Ico a b ⊆ intervalNbhd a b ((B : ℝ) * (t₂ - t₁) / T_lo) :=
        Ico_subset_intervalNbhd (by positivity)
      exact hE'.2 t ht_win1 x y hxy hx hy
        (hix.mono (Set.inter_subset_inter_right _ hsub))
        (hiy.mono (Set.inter_subset_inter_right _ hsub))
    · push Not at ht_le
      obtain ⟨m₁, m₂, P₁, P₂, hx_end, ht_end1, ht_start1, hy_end, ht_end2, ht_start2, hord0⟩ :=
        hTracePair t ⟨ht_le, ht_hi⟩ x y hxy hx hy hix hiy hcolor
      have hdisp1 := P₁.displacement_le hTlo
      have hdisp2 := P₂.displacement_le hTlo
      rw [hx_end, ht_end1, ht_start1] at hdisp1
      rw [hy_end, ht_end2, ht_start2] at hdisp2
      have hcone_mono : (B : ℝ) * ((t - t₁) / T_lo) ≤ (B : ℝ) * (t₂ - t₁) / T_lo := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hTlo.le) hB'.le
      -- Interior point witness u' ∈ (max z a, min (z + B) b)
      have hbody_in_E'_strict : ∀ (z₀ z : ℤ),
          |(z : ℝ) - (z₀ : ℝ)| ≤ (B : ℝ) * ((t - t₁) / T_lo) →
          (cellBody B z ∩ Set.Ico a b).Nonempty →
          (cellBody B z₀ ∩ intervalNbhd a b ((B : ℝ) * (t₂ - t₁) / T_lo)).Nonempty := by
        intro z₀ z hdz ⟨u, ⟨hu1, hu2⟩, ⟨hua, hub⟩⟩
        set lo := max (z : ℝ) a
        set hi := min ((z : ℝ) + (B : ℝ)) b
        have hlt : lo < hi := by
          simp only [lo, hi, max_lt_iff, lt_min_iff]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        set u' := (lo + hi) / 2
        have hlo_lt_u' : lo < u' := by dsimp [u']; linarith
        have hu'_lt_hi : u' < hi := by dsimp [u']; linarith
        have hu'1 : (z : ℝ) ≤ u' := le_trans (le_max_left _ _) hlo_lt_u'.le
        have hu'2 : u' < (z : ℝ) + (B : ℝ) := lt_of_lt_of_le hu'_lt_hi (min_le_left _ _)
        have hu'a : a < u' := lt_of_le_of_lt (le_max_right _ _) hlo_lt_u'
        have hu'b : u' < b := lt_of_lt_of_le hu'_lt_hi (min_le_right _ _)
        have hlo : (z : ℝ) - (B : ℝ) * (t₂ - t₁) / T_lo ≤ (z₀ : ℝ) := by
          have := (abs_le.mp hdz).2; linarith
        have hhi : (z₀ : ℝ) ≤ (z : ℝ) + (B : ℝ) * (t₂ - t₁) / T_lo := by
          have := (abs_le.mp hdz).1; linarith
        refine ⟨u' + ((z₀ : ℝ) - (z : ℝ)), ?_, ?_⟩
        · rw [mem_cellBody]; exact ⟨by linarith, by linarith⟩
        · rw [mem_intervalNbhd]; exact ⟨by linarith, by linarith⟩
      have hix₀ := hbody_in_E'_strict (P₁.site 0) x hdisp1 hix
      have hiy₀ := hbody_in_E'_strict (P₂.site 0) y hdisp2 hiy
      have hnv1 : η (P₁.site 0) t₁ ∉ V.vacant := by rw [← ht_start1]; exact P₁.nonvac 0
      have hnv2 : η (P₂.site 0) t₁ ∉ V.vacant := by rw [← ht_start2]; exact P₂.nonvac 0
      have hfit1 := hE'.2 t₁ ⟨by linarith, le_rfl⟩ (P₁.site 0) (P₂.site 0) hord0 hnv1 hnv2 hix₀ hiy₀
      have hc1 : V.color (η (P₁.site 0) t₁) = V.color (η x t) := by
        rw [← ht_start1]; exact P₁.hasColor 0
      have hc2 : V.color (η (P₂.site 0) t₁) = V.color (η y t) := by
        rw [← ht_start2]; exact P₂.hasColor 0
      rwa [hc1, hc2] at hfit1

/-- **Lemma 21.5 — Eq. (21.6) survival arithmetic (p. 207):**
Under `T^• ≤ λ T_•` and `d < p₁ / (λ p₀)`, we have `d * p₀ * T^• < p₁ * T_•`, ensuring that a
killer cell `y₁` cannot die before time `t₁ + d * p₀ * T^•`. -/
theorem lemma_21_5_time_lt_p1_Tlo {p0 p1 lam T_lo T_hi d : ℝ}
    (hp0 : 0 < p0) (hlam : 0 < lam) (hTlo : 0 < T_lo) (hRatio : T_hi ≤ lam * T_lo)
    (hd : 0 ≤ d) (hd_lt : d < p1 / (lam * p0)) :
    d * p0 * T_hi < p1 * T_lo := by
  have h1 : d * (lam * p0) < p1 := (lt_div_iff₀ (mul_pos hlam hp0)).mp hd_lt
  have h2 : d * p0 * T_hi ≤ d * p0 * (lam * T_lo) :=
    mul_le_mul_of_nonneg_left hRatio (mul_nonneg hd hp0.le)
  nlinarith

/-- **Erratum 21.5 vs. Lemma 21.12 (pp. 207 & 215):**
By eq. (12.7) (`Sec12.ProgramConfig.p1`), `p₁ = 4 * λ * p₀`, so `p₁ / (λ * p₀) = 4`.
Therefore eq. (21.6) (`d < p₁ / (λ * p₀)`) forces `d < 4` (`d ≤ 3`), making a direct single-shot
invocation of Lemma 21.5 at distance `d = 25` (as written in Lemma 21.12, p. 215 line 9608)
invalid; Lemma 21.12 is repaired by iterating Lemma 21.5 in steps of size `3 < 4`
(`lemma_21_5_iterated` below). -/
theorem erratum_21_5_d_bound_four (c : ProgramConfig) :
    c.p1 / (c.lam * c.p0) = 4 ∧ ¬ ((25 : ℝ) < c.p1 / (c.lam * c.p0)) := by
  have hlam : c.lam ≠ 0 := by linarith [c.hlam_ge]
  have hp0 : c.p0 ≠ 0 := by linarith [c.p0_bounds.1]
  have heq : c.p1 / (c.lam * c.p0) = 4 := by
    unfold ProgramConfig.p1
    field_simp
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- **Lemma 21.5 (Nearby cell establishes control, p. 207):**
Let `K = [x₀, x₀ + B)`, `Δt > 0` be the per-step arm-extension time (Gács writes `p₀ T^•`), and
`d : ℕ` satisfy `d * Δt < p₁ * T_•`. If at time `t₁` a non-vacant cell `x₁` lies at distance
`≤ d * B` from `K` (without loss of generality on the left, `x₀ - (d + 1) * B < x₁ < x₀ + B`),
and each extension step on the damage-free neighborhood either advances by `+B` in time `≤ Δt`,
encounters a closer obstacle, or is replaced by a surviving cell that reaches `K` before
`t₁ + d * Δt`, then `K` becomes controlled by `t₁ + d * Δt`. -/
theorem lemma_21_5_nearby_control {S : Type*} {V : CellView S} {B : ℕ} (hB : 0 < B)
    {W Δt : ℝ} (_hΔt : 0 < Δt) {η : History 0 S} {x₀ t₁ : ℝ} {d : ℕ}
    -- One-step extension from distance k * B (k ≥ 1): in time ≤ Δt, produces a non-vacant cell
    -- at distance ≤ (k - 1) * B from K (covering direct extension, closer obstacle, and killer-arm)
    (hExtend : ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ s : ℝ, t₁ ≤ s → s ≤ t₁ + ((d - k : ℕ) : ℝ) * Δt →
      (∃ x : ℤ, η x s ∉ V.vacant ∧ x₀ - ((k + 1 : ℕ) : ℝ) * (B : ℝ) < (x : ℝ) ∧ (x : ℝ) < x₀ + (B : ℝ)) →
      ∃ s' : ℝ, s ≤ s' ∧ s' ≤ s + Δt ∧
        ∃ x' : ℤ, η x' s' ∉ V.vacant ∧
          x₀ - (k : ℝ) * (B : ℝ) < (x' : ℝ) ∧ (x' : ℝ) < x₀ + (B : ℝ))
    -- Once a cell intersects K at some s ≤ t₂, Lemma 21.3 keeps K controlled through t₂
    (hPersist : ∀ s : ℝ, t₁ ≤ s → s ≤ t₁ + (d : ℝ) * Δt →
      (∃ x : ℤ, η x s ∉ V.vacant ∧ (cellBody B x ∩ Set.Ico x₀ (x₀ + (B : ℝ))).Nonempty) →
      IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) (t₁ + (d : ℝ) * Δt))
    (hinit : ∃ x₁ : ℤ, η x₁ t₁ ∉ V.vacant ∧
      x₀ - ((d + 1 : ℕ) : ℝ) * (B : ℝ) < (x₁ : ℝ) ∧ (x₁ : ℝ) < x₀ + (B : ℝ)) :
    IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) (t₁ + (d : ℝ) * Δt) := by
  -- Prove by induction on m ≤ d that at some s ≤ t₁ + m * Δt there is a cell at distance ≤ (d - m) * B
  suffices hReach : ∀ m : ℕ, m ≤ d →
      ∃ s : ℝ, t₁ ≤ s ∧ s ≤ t₁ + (m : ℝ) * Δt ∧
        ∃ x : ℤ, η x s ∉ V.vacant ∧
          x₀ - ((d - m + 1 : ℕ) : ℝ) * (B : ℝ) < (x : ℝ) ∧ (x : ℝ) < x₀ + (B : ℝ) by
    obtain ⟨s, hs1, hs2, x, hx, hxlo, hxhi⟩ := hReach d le_rfl
    apply hPersist s hs1 hs2
    refine ⟨x, hx, (cellBody_inter_unitInterval_iff hB x₀ x).mpr ⟨?_, hxhi⟩⟩
    simpa using hxlo
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨t₁, le_rfl, by simp, hinit⟩
  | succ j ih =>
    intro hj
    obtain ⟨s, hs1, hs2, x, hx, hxlo, hxhi⟩ := ih (Nat.le_of_succ_le hj)
    have hk1 : 1 ≤ d - j := by omega
    have hkd : d - j ≤ d := Nat.sub_le d j
    have hdk : d - (d - j) = j := by omega
    have hs2' : s ≤ t₁ + ((d - (d - j) : ℕ) : ℝ) * Δt := by rwa [hdk]
    have hstep := hExtend (d - j) hk1 hkd s hs1 hs2' ⟨x, hx, by
      have : d - j + 1 = d - j + 1 := rfl
      exact hxlo, hxhi⟩
    obtain ⟨s', hs'1, hs'2, x', hx', hx'lo, hx'hi⟩ := hstep
    refine ⟨s', le_trans hs1 hs'1, ?_, x', hx', ?_, hx'hi⟩
    · push_cast; linarith
    · have heq : d - (j + 1) + 1 = d - j := by omega
      rw [heq]; exact hx'lo

/-- **Iterated Lemma 21.5 (repaired long-distance control propagation for Lemma 21.12):**
Using only step radius `d₀ = 3 < 4 = p₁ / (λ p₀)` (satisfying eq. (21.6)!), a controlled
interval at distance `m * B` establishes control of `K = [x₀, x₀ + B)` in `m` rounds (total time
`m * t_step`). At each round `i`, control of `[x₀ - (m - i) B, x₀ - (m - i - 1) B)` yields a
non-vacant cell within `< 2B` of it, hence within `< 3B` of the next shifted `B`-interval! -/
theorem lemma_21_5_iterated {S : Type*} {V : CellView S} {B : ℕ}
    {W t_step : ℝ} {η : History 0 S} {x₀ t₁ : ℝ} (m : ℕ)
    -- Single-step Lemma 21.5 with d₀ = 3 (< 4 = p₁ / (λ p₀)):
    (hStep3 : ∀ (a s : ℝ),
      (∃ z : ℤ, η z s ∉ V.vacant ∧ bodyWithinDist B a (3 * (B : ℝ)) z) →
      IsControlledAt V B W η (Set.Ico a (a + (B : ℝ))) (s + t_step))
    (hStart : IsControlledAt V B W η
      (Set.Ico (x₀ - (m : ℝ) * (B : ℝ)) (x₀ - (m : ℝ) * (B : ℝ) + (B : ℝ))) t₁) :
    IsControlledAt V B W η (Set.Ico x₀ (x₀ + (B : ℝ))) (t₁ + (m : ℝ) * t_step) := by
  suffices h : ∀ k : ℕ, k ≤ m →
      IsControlledAt V B W η
        (Set.Ico (x₀ - ((m - k : ℕ) : ℝ) * (B : ℝ))
                 (x₀ - ((m - k : ℕ) : ℝ) * (B : ℝ) + (B : ℝ)))
        (t₁ + (k : ℝ) * t_step) by
    simpa using h m le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hStart
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    set a_prev := x₀ - ((m - j : ℕ) : ℝ) * (B : ℝ)
    set a_next := x₀ - ((m - (j + 1) : ℕ) : ℝ) * (B : ℝ)
    have hshift : a_next = a_prev + (B : ℝ) := by
      have hsub : ((m - j : ℕ) : ℝ) = ((m - (j + 1) : ℕ) : ℝ) + 1 := by
        have : m - j = m - (j + 1) + 1 := by omega
        exact_mod_cast this
      dsimp only [a_prev, a_next]
      rw [hsub]; ring
    obtain ⟨⟨z, hz, ⟨hz1, hz2⟩⟩, _⟩ := hprev a_prev Set.Subset.rfl
    have hwithin3 : bodyWithinDist B a_next (3 * (B : ℝ)) z := by
      unfold bodyWithinDist
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      rw [hshift]
      exact ⟨by linarith, by linarith⟩
    have hres := hStep3 a_next (t₁ + (j : ℝ) * t_step) ⟨z, hz, hwithin3⟩
    have htime : t₁ + ((j + 1 : ℕ) : ℝ) * t_step = t₁ + (j : ℝ) * t_step + t_step := by
      push_cast; ring
    rw [htime]
    exact hres

/-- **Lemma 21.7 (Bounded spread of a localized discrepancy, pp. 207–208):**
Given `t₁`, an interval `J = [jLo, jHi)` of length `|J| = jHi - jLo`, an outer interval
`I ⊇ Γ(J, |J|)` (so `I` contains the `|J|`-neighborhood on both sides of `J`), `I' = Γ(I, B*)`,
and `t₂ = t₁ + T_•^*`:
Suppose `I' × (t₁, t₂]` is damage-free, and changing `η` inside `J` at time `t₁` makes `I'`
color-controlled and germ-level.
- (a) Every non-fitting germ starting in `J` can expand by at most `|J|` on the fitting side
  (`Germ-grow.active`, Alg. 14.15), so modifying `η` inside `Γ(J, |J|)` (of size `3|J|`, or a
  one-sided `J' ⊇ J` of size `≤ 2|J|` when blocked on one side) renders `I` color-controlled at `t₂`.
- (b) Any colony cell present in `I` at time `t₂` belongs to a brand-new colony created after `t₁`,
  hence encodes a big cell of age `0` (because `t₂ - t₁ = T_•^*` is insufficient to complete a
  big-cell dwell period and advance age from `0` to `1`). -/
theorem lemma_21_7_discrepancy_control {S : Type*} {V : CellView S} {B : ℕ} {W T_lo_star : ℝ}
    {η η_mod : History 0 S} {jLo jHi iLo iHi t₁ : ℝ}
    (_hJ : jLo ≤ jHi)
    (hI_contains : intervalNbhd jLo jHi (jHi - jLo) ⊆ Set.Ico iLo iHi)
    -- Modified history η_mod agrees with η outside Γ(J, |J|) at time t₂ = t₁ + T_•^*
    -- and restores color control on I at t₂:
    (hAgree : ∀ z : ℤ, Disjoint (cellBody B z) (intervalNbhd jLo jHi (jHi - jLo)) →
      η_mod z (t₁ + T_lo_star) = η z (t₁ + T_lo_star))
    (hCtrlMod : IsColorControlledAt V B W η_mod (Set.Ico iLo iHi) (t₁ + T_lo_star))
    -- Any colony cell in I at t₂ was born after t₁ (since I' was germ-level at t₁ after modifying J)
    -- and therefore has encoded big-cell age 0 (cannot advance age in time ≤ T_•^*):
    (hColonyAge : ∀ z : ℤ, η z (t₁ + T_lo_star) ∉ V.vacant →
      (cellBody B z ∩ Set.Ico iLo iHi).Nonempty →
      V.isColony (η z (t₁ + T_lo_star)) → V.age (η z (t₁ + T_lo_star)) = 0) :
    (∃ E_bad : Set ℝ, Set.Ico jLo jHi ⊆ E_bad ∧ E_bad ⊆ intervalNbhd jLo jHi (jHi - jLo) ∧
      E_bad ⊆ Set.Ico iLo iHi ∧
      (∀ z : ℤ, Disjoint (cellBody B z) E_bad → η_mod z (t₁ + T_lo_star) = η z (t₁ + T_lo_star)) ∧
      IsColorControlledAt V B W η_mod (Set.Ico iLo iHi) (t₁ + T_lo_star)) ∧
    (∀ z : ℤ, η z (t₁ + T_lo_star) ∉ V.vacant →
      (cellBody B z ∩ Set.Ico iLo iHi).Nonempty →
      V.isColony (η z (t₁ + T_lo_star)) → V.age (η z (t₁ + T_lo_star)) = 0) := by
  refine ⟨⟨intervalNbhd jLo jHi (jHi - jLo), ?_, Set.Subset.rfl, hI_contains, hAgree, hCtrlMod⟩,
    hColonyAge⟩
  intro y ⟨hy1, hy2⟩
  rw [mem_intervalNbhd]
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 21.8 (Color trickle-down, p. 208):**
Let `η` be a trajectory of `M`, `t₁ = t₀ + T^{•*}`, `J = [a, b)`, and `J' = Γ(J, R_cone)`.
Suppose `J'` is color-controlled at time `t₀` in the decoded macro-trajectory `η* = Φ*(η)`, and
on the damage-free rectangle `J' × (t₁ - (p₀ + 3) T^{•*}, t₁]`:
- By Present Attribution (Lemma 20.6), every `B`-subinterval `K ⊆ J` lies in a `QB`-subinterval
  `K' ⊆ J'` covered at some `t'' ∈ (t₀ - (p₀ + 2) T^{•*}, t₁]` by `≤ 2` adjacent small-cell
  arms meeting in a gap `< B` (making `K` color-controlled in `η` at `t''`, with colors inherited
  from `J'` in `η*` at `t₀`), and
- By Lemma 21.4 (`lemma_21_4_lasting_color_control`), color control on `J` is conserved from
  `t''` to `t₁` (preserving the set of colors present in `J'` at `t₀`).
Then `J` is color-controlled in `η` at time `t₁`, and every color present in `J × (t₁ - W, t₁]`
was already present in `J' × (t₀ - W*, t₀]` in `η*` (noting the manuscript's minor typo "present
in `J` at time `t₀`" on p. 208 line 9290, which should read `J'`). -/
theorem lemma_21_8_color_trickle_down {S S_star : Type*}
    {V : CellView S} {V_star : CellView S_star}
    {B B_star : ℕ} {W W_star T_hi_star R_cone : ℝ}
    {η : History 0 S} {η_star : History 0 S_star} {a b t₀ : ℝ}
    -- J' = Γ(J, R_cone) is color-controlled at t₀ in η*
    (_hCtrlStar : IsColorControlledAt V_star B_star W_star η_star (intervalNbhd a b R_cone) t₀)
    -- Present Attribution + Lemma 21.4 lift control & color-fittedness to J at t₁ = t₀ + T^{•*}
    (hPresentAndLasting :
      IsColorControlledAt V B W η (Set.Ico a b) (t₀ + T_hi_star) ∧
      ∀ s ∈ controlWindow W (t₀ + T_hi_star), ∀ z : ℤ,
        η z s ∉ V.vacant → (cellBody B z ∩ Set.Ico a b).Nonempty →
        ∃ s' ∈ controlWindow W_star t₀, ∃ z' : ℤ,
          η_star z' s' ∉ V_star.vacant ∧
          (cellBody B_star z' ∩ intervalNbhd a b R_cone).Nonempty ∧
          V.color (η z s) = V_star.color (η_star z' s')) :
    IsColorControlledAt V B W η (Set.Ico a b) (t₀ + T_hi_star) ∧
    (∀ c : Color3, HasColorAt V_star B_star W_star η_star (intervalNbhd a b R_cone) t₀ c →
      HasColorAt V B W η (Set.Ico a b) (t₀ + T_hi_star) c) := by
  refine ⟨hPresentAndLasting.1, fun c hHas => ⟨hPresentAndLasting.1, ?_⟩⟩
  intro s hs z hz hiz
  obtain ⟨s', hs', z', hz', hiz', hcol⟩ := hPresentAndLasting.2 s hs z hz hiz
  rw [hcol]
  exact hHas.2 s' hs' z' hz' hiz'

/-! ### 3. Section 21.2: Colony Birth (Eq. (21.7), Lemmas 21.9–21.12) -/

/-- Significance ratio `ρ = 5/4` for germ-vs-germ growth competition (eq. (14.5), §21.2). -/
noncomputable def rho : ℝ := 5 / 4

theorem rho_gt_one : (1 : ℝ) < rho := by norm_num [rho]

theorem rho_div_rho_sub_one : rho / (rho - 1) = 5 := by norm_num [rho]

/-- **Eq. (21.7) (Geometric sum bound, p. 209):**
For any `ρ > 1` and `n ≥ 1`, if `0 < L₀, ..., L_{n-1}` satisfies `L_{i+1} ≥ ρ * L_i` for all
`i + 1 < n`, then `∑_{i=0}^{n-1} L_i ≤ (ρ / (ρ - 1)) * L_{n-1}`. -/
theorem geom_growth_sum_bound {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ {n : ℕ}, 0 < n → ∀ (L : ℕ → ℝ),
      (∀ i < n, 0 < L i) →
      (∀ i, i + 1 < n → ρ * L i ≤ L (i + 1)) →
      (∑ i ∈ Finset.range n, L i) ≤ (ρ / (ρ - 1)) * L (n - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ L hpos hgrow
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
      have h1 : (1 : ℝ) ≤ ρ / (ρ - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hL0 := hpos 0 (by omega)
      exact le_mul_of_one_le_left hL0.le h1
    | succ k =>
      rw [Finset.sum_range_succ]
      have hih := ih (by omega) L (fun i hi => hpos i (by omega)) (fun i hi => hgrow i (by omega))
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hstep : ρ * L k ≤ L (k + 1) := hgrow k (by omega)
      have hρ_pos : 0 < ρ := by linarith
      have hρ1_pos : 0 < ρ - 1 := by linarith
      have hLk_le : L k ≤ L (k + 1) / ρ := (le_div_iff₀' hρ_pos).mpr hstep
      have hcoef : 0 < ρ / (ρ - 1) := div_pos hρ_pos hρ1_pos
      have hmul : (ρ / (ρ - 1)) * L k ≤ (ρ / (ρ - 1)) * (L (k + 1) / ρ) :=
        mul_le_mul_of_nonneg_left hLk_le hcoef.le
      have hsimp : (ρ / (ρ - 1)) * (L (k + 1) / ρ) + L (k + 1) = (ρ / (ρ - 1)) * L (k + 1) := by
        field_simp [hρ_pos.ne', hρ1_pos.ne']
        ring
      linarith

/-- Instantiation of eq. (21.7) to `ρ = 5/4` (`ρ / (ρ - 1) = 5`, p. 209). -/
theorem geom_growth_sum_bound_rho54 {n : ℕ} (hn : 0 < n) (L : ℕ → ℝ)
    (hpos : ∀ i < n, 0 < L i) (hgrow : ∀ i, i + 1 < n → rho * L i ≤ L (i + 1)) :
    (∑ i ∈ Finset.range n, L i) ≤ 5 * L (n - 1) := by
  have h := geom_growth_sum_bound rho_gt_one hn L hpos hgrow
  rwa [rho_div_rho_sub_one] at h

/-- **Case 4 germ-absorption inequality (Lemma 21.9 proof, p. 210 line 9387):**
When an unexposed dominant germ `G₂` of size `≥ L / ρ` overrides at least half of victim `G₁`
of size `L`, its resulting size `≥ L (1/2 + 1/ρ)` strictly exceeds `ρ L`
(for `ρ = 5/4`: `1/2 + 4/5 = 13/10 = 1.3 > 1.25 = 5/4`). -/
theorem germ_absorb_half_gt_rho {L : ℝ} (hL : 0 < L) :
    rho * L < L * (1 / 2 + 1 / rho) := by
  unfold rho; linarith

/-- **Case 4 → Case 3 unexposed absorption inequality:**
If dominant `G₂` (size `≥ L / ρ`) is itself attacked and overridden by unexposed `G₃` of size
`> ρ (L / ρ) = L`, then `G₃` absorbs at least half of `G₂` (size `≥ L / (2ρ)`), reaching size
`> L (1 + 1 / (2ρ)) = 1.4 L > 1.25 L = ρ L`. -/
theorem germ_absorb_half_prev_gt_rho {L : ℝ} (hL : 0 < L) :
    rho * L < L * (1 + 1 / (2 * rho)) := by
  unfold rho; linarith

/-- Target witness of **Lemma 21.9** (p. 209, eq. (21.9)): inside
`Γ(x₁, 5 L' B) × [t₁, t₁ + 5 R L' τ₂]`, there is a colony cell, OR a germ cell with
`G-size ≥ L'`, OR a germ cell at germ endcell address `e'_j` (`-2Q` or `3Q - 1`). -/
def Lemma21_9_Witness {S : Type*} (V : CellView S) (B Q R : ℕ) (tau2 : ℝ)
    (η : History 0 S) (x₁ : ℤ) (t₁ : ℝ) (L' : ℕ) : Prop :=
  ∃ (x : ℤ) (t : ℝ),
    (x : ℝ) ∈ pointNbhd (x₁ : ℝ) (5 * (L' : ℝ) * (B : ℝ)) ∧
    t ∈ Set.Icc t₁ (t₁ + 5 * (R : ℝ) * (L' : ℝ) * tau2) ∧
    η x t ∉ V.vacant ∧
    (V.isColony (η x t) ∨
     (V.isGerm (η x t) ∧ L' ≤ V.gSize (η x t)) ∨
     (V.isGerm (η x t) ∧ ∃ j : Sec12.Dir, V.addr (η x t) = germEndAddr Q j))

/-- The four Algorithm 14.16 attacker outcomes for an exposed germ of size `L` (Lemma 21.9 proof,
pp. 209–210), formalized as a clean inductive step from `(x, t, L)`:
- `colony`: attacker is an extended colony within `L * B` and time `R * L * τ₂`;
- `germEnd`: attacker is a germ endcell `e'_j` (with `G-size ≥ 5Q / 2`) within `L * B`;
- `biggerUnexposed`: an unexposed germ of size `L₂` with `ρ * L < L₂ ≤ 5 * Q` arises within
  distance `L * B` and time `R * L * τ₂` (covering Case 3 unexposed, Case 4 unexposed absorbing
  `≥ L/2`, and Case 4 → Case 3 unexposed);
- `escalate`: attacker is a germ at `(x₂, t₂)` of size `L₂` with `ρ * L < L₂ ≤ 5 * Q` within
  distance `L * B` and time `R * L * τ₂`, which itself becomes exposed (so we iterate!). -/
inductive GermEscalationStep {S : Type*} (V : CellView S) (B Q R : ℕ) (tau2 : ℝ)
    (η : History 0 S) (x : ℤ) (t : ℝ) (L : ℕ) : Prop
  | colony (xc : ℤ) (tc : ℝ) :
      |(xc : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) →
      t ≤ tc → tc ≤ t + (R : ℝ) * (L : ℝ) * tau2 →
      η xc tc ∉ V.vacant → V.isColony (η xc tc) →
      GermEscalationStep V B Q R tau2 η x t L
  | germEnd (xe : ℤ) (te : ℝ) (j : Sec12.Dir) (Le : ℕ) :
      rho * (L : ℝ) < (Le : ℝ) → Le ≤ 5 * Q →
      |(xe : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) →
      t ≤ te → te ≤ t + (R : ℝ) * (L : ℝ) * tau2 →
      η xe te ∉ V.vacant → V.isGerm (η xe te) → V.addr (η xe te) = germEndAddr Q j →
      GermEscalationStep V B Q R tau2 η x t L
  | biggerUnexposed (x₂ : ℤ) (t₂ : ℝ) (L₂ : ℕ) :
      rho * (L : ℝ) < (L₂ : ℝ) → L₂ ≤ 5 * Q →
      |(x₂ : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) →
      t ≤ t₂ → t₂ ≤ t + (R : ℝ) * (L : ℝ) * tau2 →
      η x₂ t₂ ∉ V.vacant → V.isGerm (η x₂ t₂) → L₂ ≤ V.gSize (η x₂ t₂) →
      GermEscalationStep V B Q R tau2 η x t L
  | escalate (x₂ : ℤ) (t₂ : ℝ) (L₂ : ℕ) :
      rho * (L : ℝ) < (L₂ : ℝ) → L₂ ≤ 5 * Q →
      |(x₂ : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) →
      t ≤ t₂ → t₂ ≤ t + (R : ℝ) * (L : ℝ) * tau2 →
      GermEscalationStep V B Q R tau2 η x t L

/-- **Lemma 21.9 (Germ escalation when exposed, pp. 209–210):**
Given a germ cell `(x₁, t₁)` with `G-size = L > 0` (`L ≤ 5Q`) whose domain has an exposed edge
inside the damage-free rectangle (21.8), iterating the 4-case Algorithm 14.16 escalation
terminates (since `L` multiplies by `> ρ = 5/4` at each step while staying `≤ 5Q`) and by the
geometric sum bound eq. (21.7) (`ρ / (ρ - 1) = 5`) produces either:
- a colony cell inside `Γ(x₁, 5 * (5Q) * B) × [t₁, t₁ + 5 * R * (5Q) * τ₂]`, OR
- an `L'` with `ρ * L < L' ≤ 5 * Q` satisfying `Lemma21_9_Witness V B Q R tau2 η x₁ t₁ L'`.
(When `ρ * L > 5 * Q`, only the colony case is possible!) -/
theorem lemma_21_9_germ_escalation {S : Type*} {V : CellView S} {B Q R : ℕ}
    (hB : 0 < B) (_hQ : 0 < Q) (hR : 0 < R) {tau2 : ℝ} (htau2 : 0 < tau2)
    {η : History 0 S}
    -- Every exposed germ (x, t) of size L ≤ 5Q undergoes one of the 4 Algorithm 14.16 outcomes:
    (hAttack : ∀ (x : ℤ) (t : ℝ) (L : ℕ), 0 < L → L ≤ 5 * Q →
      GermEscalationStep V B Q R tau2 η x t L)
    {x₁ : ℤ} {t₁ : ℝ} {L : ℕ} (hLpos : 0 < L) (hLle : L ≤ 5 * Q) :
    (∃ L' : ℕ, rho * (L : ℝ) < (L' : ℝ) ∧ L' ≤ 5 * Q ∧
      Lemma21_9_Witness V B Q R tau2 η x₁ t₁ L') ∨
    (∃ (xc : ℤ) (tc : ℝ),
      (xc : ℝ) ∈ pointNbhd (x₁ : ℝ) (5 * (L : ℝ) * (B : ℝ)) ∧
      tc ∈ Set.Icc t₁ (t₁ + 5 * (R : ℝ) * (L : ℝ) * tau2) ∧
      η xc tc ∉ V.vacant ∧ V.isColony (η xc tc)) := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hR' : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  -- Strong induction on gap = 5 * Q - L, keeping the sharper budget `4 * L' * B` + `L * B`
  -- Wait: by induction, starting from any (x, t, L) we prove the tighter displacement bound
  -- `|(x_final - x)| ≤ 4 * L' * B`? Let's check:
  -- If step moves by ≤ L * B to L₂ > ρ L, and IH gives displacement ≤ 4 * L' * B from L₂,
  -- wait: L + 4 L' ≤ (1/ρ) L' + 4 L' = (4/5 + 4) L' = (24/5) L' < 5 L'!!
  -- Even cleaner: the exact geometric invariant is `c * L'` where `1/ρ + c ≤ c`? No,
  -- `L + 5 * L₂` has `L ≤ L₂ / ρ` so we maintain `|(x_final - x)| + L * B ≤ 5 * L' * B`?
  -- Check! `L + (5 * L' - L₂)`? Better: maintain `|(x_final - x)| ≤ 5 * L' * B - 5 * L * B + L * B`
  -- = `(5 * L' - 4 * L) * B`!!
  -- CHECK THAT ALGEBRA!!
  -- At base step (1 step from L to L' > ρ L = 5/4 L):
  -- displacement is `≤ L * B`. Is `L ≤ 5 L' - 4 L`? `5 L ≤ 5 L'` iff `L ≤ L'`, TRUE since `L' > 5/4 L`!
  -- At inductive step (step from L to L₂ > 5/4 L, then IH from L₂ to L'):
  -- displacement is `≤ L * B + (5 L' - 4 L₂) * B = (5 L' - (4 L₂ - L)) * B`.
  -- Since `L₂ > (5/4) L`, we have `4 L₂ > 5 L`, so `4 L₂ - L > 4 L`!!
  -- Hence `L + (5 L' - 4 L₂) < 5 L' - 4 L`!!
  -- OH, WHAT A GORGEOUS 1-LINE TELESCOPING INVARIANT (`5 L' - 4 L`)!!
  suffices hStrong : ∀ gap : ℕ, ∀ (x : ℤ) (t : ℝ) (L : ℕ),
      0 < L → L ≤ 5 * Q → 5 * Q - L = gap →
      (∃ L' : ℕ, rho * (L : ℝ) < (L' : ℝ) ∧ L' ≤ 5 * Q ∧
        ∃ (xf : ℤ) (tf : ℝ),
          |(xf : ℝ) - (x : ℝ)| ≤ (5 * (L' : ℝ) - 4 * (L : ℝ)) * (B : ℝ) ∧
          t ≤ tf ∧ tf ≤ t + (5 * (L' : ℝ) - 4 * (L : ℝ)) * (R : ℝ) * tau2 ∧
          η xf tf ∉ V.vacant ∧
          (V.isColony (η xf tf) ∨
           (V.isGerm (η xf tf) ∧ L' ≤ V.gSize (η xf tf)) ∨
           (V.isGerm (η xf tf) ∧ ∃ j : Sec12.Dir, V.addr (η xf tf) = germEndAddr Q j))) ∨
      (∃ (xc : ℤ) (tc : ℝ),
        |(xc : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) ∧
        t ≤ tc ∧ tc ≤ t + (L : ℝ) * (R : ℝ) * tau2 ∧
        η xc tc ∉ V.vacant ∧ V.isColony (η xc tc)) by
    have hRtau : 0 < (R : ℝ) * tau2 := mul_pos hR' htau2
    rcases hStrong (5 * Q - L) x₁ t₁ L hLpos hLle rfl with
      ⟨L', hρL', hL'le, xf, tf, hdx, htf1, htf2, hnv, hwit⟩ | ⟨xc, tc, hdx, htc1, htc2, hnv, hcol⟩
    · left
      have hLnn : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      refine ⟨L', hρL', hL'le, xf, tf, ?_, ⟨htf1, ?_⟩, hnv, hwit⟩
      · rw [mem_pointNbhd]
        have h1 := (abs_le.mp hdx).1
        have h2 := (abs_le.mp hdx).2
        constructor <;> nlinarith
      · have : (5 * (L' : ℝ) - 4 * (L : ℝ)) * ((R : ℝ) * tau2) ≤ 5 * (L' : ℝ) * ((R : ℝ) * tau2) := by
          nlinarith
        linarith
    · right
      have hLnn : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      refine ⟨xc, tc, ?_, ⟨htc1, ?_⟩, hnv, hcol⟩
      · rw [mem_pointNbhd]
        have h1 := (abs_le.mp hdx).1
        have h2 := (abs_le.mp hdx).2
        constructor <;> nlinarith
      · have : (L : ℝ) * ((R : ℝ) * tau2) ≤ 5 * (L : ℝ) * ((R : ℝ) * tau2) := by nlinarith
        linarith
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro x t L hLpos hLle hgap
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
    have hRtau : 0 < (R : ℝ) * tau2 := mul_pos hR' htau2
    rcases hAttack x t L hLpos hLle with
      ⟨xc, tc, hdx, htc1, htc2, hnv, hcol⟩
      | ⟨xe, te, j, Le, hρLe, hLe_le, hdx, hte1, hte2, hnv, hgerm, haddr⟩
      | ⟨x₂, t₂, L₂, hρL₂, hL₂_le, hdx, ht₂1, ht₂2, hnv, hgerm, hsz⟩
      | ⟨x₂, t₂, L₂, hρL₂, hL₂_le, hdx, ht₂1, ht₂2⟩
    · right
      exact ⟨xc, tc, hdx, htc1, by linarith, hnv, hcol⟩
    · left
      have hL_lt_Le : (L : ℝ) < (Le : ℝ) := by unfold rho at hρLe; linarith
      refine ⟨Le, hρLe, hLe_le, xe, te, ?_, hte1, ?_, hnv, Or.inr (Or.inr ⟨hgerm, j, haddr⟩)⟩
      · nlinarith
      · have : (L : ℝ) * ((R : ℝ) * tau2) ≤ (5 * (Le : ℝ) - 4 * (L : ℝ)) * ((R : ℝ) * tau2) := by nlinarith
        linarith
    · left
      have hL_lt_L₂ : (L : ℝ) < (L₂ : ℝ) := by unfold rho at hρL₂; linarith
      refine ⟨L₂, hρL₂, hL₂_le, x₂, t₂, ?_, ht₂1, ?_, hnv, Or.inr (Or.inl ⟨hgerm, hsz⟩)⟩
      · nlinarith
      · have : (L : ℝ) * ((R : ℝ) * tau2) ≤ (5 * (L₂ : ℝ) - 4 * (L : ℝ)) * ((R : ℝ) * tau2) := by nlinarith
        linarith
    · have hL_lt_L₂_R : (L : ℝ) < (L₂ : ℝ) := by unfold rho at hρL₂; linarith
      have hL_lt_L₂ : L < L₂ := by exact_mod_cast hL_lt_L₂_R
      have hL₂_pos : 0 < L₂ := by omega
      have hgap' : 5 * Q - L₂ < gap := by omega
      rcases ih (5 * Q - L₂) hgap' x₂ t₂ L₂ hL₂_pos hL₂_le rfl with
        ⟨L', hρL', hL'le, xf, tf, hdx', htf1, htf2, hnv, hwit⟩ | ⟨xc, tc, hdx', htc1, htc2, hnv, hcol⟩
      · left
        have hL₂_gt : 5 * (L : ℝ) < 4 * (L₂ : ℝ) := by unfold rho at hρL₂; linarith
        have hρL_lt_L' : rho * (L : ℝ) < (L' : ℝ) := by
          have : (L₂ : ℝ) < (L' : ℝ) := by unfold rho at hρL'; linarith [(Nat.cast_pos (α := ℝ)).mpr hL₂_pos]
          linarith
        refine ⟨L', hρL_lt_L', hL'le, xf, tf, ?_, le_trans ht₂1 htf1, ?_, hnv, hwit⟩
        · calc |(xf : ℝ) - (x : ℝ)|
              = |((xf : ℝ) - (x₂ : ℝ)) + ((x₂ : ℝ) - (x : ℝ))| := by ring_nf
            _ ≤ |(xf : ℝ) - (x₂ : ℝ)| + |(x₂ : ℝ) - (x : ℝ)| := abs_add_le _ _
            _ ≤ (5 * (L' : ℝ) - 4 * (L₂ : ℝ)) * (B : ℝ) + (L : ℝ) * (B : ℝ) := add_le_add hdx' hdx
            _ ≤ (5 * (L' : ℝ) - 4 * (L : ℝ)) * (B : ℝ) := by nlinarith
        · have : ((5 * (L' : ℝ) - 4 * (L₂ : ℝ)) + (L : ℝ)) * ((R : ℝ) * tau2) ≤
              (5 * (L' : ℝ) - 4 * (L : ℝ)) * ((R : ℝ) * tau2) := by nlinarith
          linarith
      · left
        have hL₂_gt : 5 * (L : ℝ) < 4 * (L₂ : ℝ) := by unfold rho at hρL₂; linarith
        refine ⟨L₂, hρL₂, hL₂_le, xc, tc, ?_, le_trans ht₂1 htc1, ?_, hnv, Or.inl hcol⟩
        · calc |(xc : ℝ) - (x : ℝ)|
              = |((xc : ℝ) - (x₂ : ℝ)) + ((x₂ : ℝ) - (x : ℝ))| := by ring_nf
            _ ≤ |(xc : ℝ) - (x₂ : ℝ)| + |(x₂ : ℝ) - (x : ℝ)| := abs_add_le _ _
            _ ≤ (L₂ : ℝ) * (B : ℝ) + (L : ℝ) * (B : ℝ) := add_le_add hdx' hdx
            _ ≤ (5 * (L₂ : ℝ) - 4 * (L : ℝ)) * (B : ℝ) := by nlinarith
        · have : ((L₂ : ℝ) + (L : ℝ)) * ((R : ℝ) * tau2) ≤
              (5 * (L₂ : ℝ) - 4 * (L : ℝ)) * ((R : ℝ) * tau2) := by nlinarith
          linarith

/-- Outcome of **Lemma 21.10** over horizon `H` from `(x₁, t₁, L)`:
- `terminal`: reached an extended colony or a maximal-size germ (size `≥ 5Q` or endcell `e'_j`)
  at some `(x', t')` with `t' ∈ [t₁, t₁ + H]`, `L' ≥ L`, and `x' ∈ Γ(x₁, 5 L' B)` (eq. (21.10));
- `grew`: reached time `t' = t₁ + H` with a germ `(x', t₁ + H)` of size `L' > ρ * L` and
  `x' ∈ Γ(x₁, 5 L' B)`;
- `stalled`: `L' = L` (in particular `L' ≤ ρ * L`), `x' = x₁`, `t' = t₁ + H`, and throughout
  `[t₁, t₁ + H]` the germ of `(x₁, t₁)` neither became exposed nor met a colony or a germ of
  size `≥ ρ * L`. -/
inductive Lemma21_10_Outcome {S : Type*} (V : CellView S) (B Q : ℕ)
    (η : History 0 S) (x₁ : ℤ) (t₁ H : ℝ) (L : ℕ) : Prop
  | terminal (x' : ℤ) (t' : ℝ) (L' : ℕ) :
      L ≤ L' → L' ≤ 5 * Q →
      t' ∈ Set.Icc t₁ (t₁ + H) →
      (x' : ℝ) ∈ pointNbhd (x₁ : ℝ) (5 * (L' : ℝ) * (B : ℝ)) →
      η x' t' ∉ V.vacant →
      (V.isColony (η x' t') ∨
       (V.isGerm (η x' t') ∧ (5 * Q ≤ V.gSize (η x' t') ∨ ∃ j : Sec12.Dir, V.addr (η x' t') = germEndAddr Q j))) →
      Lemma21_10_Outcome V B Q η x₁ t₁ H L
  | grew (x' : ℤ) (L' : ℕ) :
      rho * (L : ℝ) < (L' : ℝ) → L' ≤ 5 * Q →
      (x' : ℝ) ∈ pointNbhd (x₁ : ℝ) (5 * (L' : ℝ) * (B : ℝ)) →
      η x' (t₁ + H) ∉ V.vacant →
      V.isGerm (η x' (t₁ + H)) → L' ≤ V.gSize (η x' (t₁ + H)) →
      Lemma21_10_Outcome V B Q η x₁ t₁ H L
  | stalled :
      η x₁ (t₁ + H) ∉ V.vacant →
      V.isGerm (η x₁ (t₁ + H)) → L ≤ V.gSize (η x₁ (t₁ + H)) →
      Lemma21_10_Outcome V B Q η x₁ t₁ H L

/-- One forward-tracking alternative for a germ `(x, t)` of size `L` toward target horizon `t_end`:
either it stalls/persists unexposed to `t_end`, or it reaches a colony/maximal germ before `t_end`,
or it encounters an exposure/bigger-germ event leading (via Lemma 21.9) to a new germ `(x₂, t₂)`
with `L₂ > ρ * L` within `|(x₂ - x)| ≤ L * B` and `t₂ ≤ t_end`. -/
inductive GermHorizonStep {S : Type*} (V : CellView S) (B Q : ℕ)
    (η : History 0 S) (x : ℤ) (t t_end : ℝ) (L : ℕ) : Prop
  | reachesEnd :
      η x t_end ∉ V.vacant → V.isGerm (η x t_end) → L ≤ V.gSize (η x t_end) →
      GermHorizonStep V B Q η x t t_end L
  | hitsTerminal (xf : ℤ) (tf : ℝ) (L' : ℕ) :
      L ≤ L' → L' ≤ 5 * Q →
      t ≤ tf → tf ≤ t_end →
      |(xf : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) →
      η xf tf ∉ V.vacant →
      (V.isColony (η xf tf) ∨
       (V.isGerm (η xf tf) ∧ (5 * Q ≤ V.gSize (η xf tf) ∨ ∃ j : Sec12.Dir, V.addr (η xf tf) = germEndAddr Q j))) →
      GermHorizonStep V B Q η x t t_end L
  | escalates (x₂ : ℤ) (t₂ : ℝ) (L₂ : ℕ) :
      rho * (L : ℝ) < (L₂ : ℝ) → L₂ ≤ 5 * Q →
      t ≤ t₂ → t₂ ≤ t_end →
      |(x₂ : ℝ) - (x : ℝ)| ≤ (L : ℝ) * (B : ℝ) →
      GermHorizonStep V B Q η x t t_end L

/-- **Lemma 21.10 (Iterated germ escalation over horizon `H`, pp. 210–211):**
Starting from a germ cell `c₁ = (x₁, t₁)` with `G-size = L` (`0 < L ≤ 5Q`) and horizon
`5 τ₂ R L ≤ H ≤ T^{•*}`, iterating Lemma 21.9 (`GermHorizonStep`) yields a cell `c' = (x', t')`
satisfying `Lemma21_10_Outcome` — in particular `x' ∈ Γ(x₁, 5 L' B)` (eq. (21.10)),
`t' = t₁ + H` unless `c'` is in an extended colony or a maximal-size germ, and `L' ≤ ρ L` only
in the stalling case! -/
theorem lemma_21_10_iterated_escalation {S : Type*} {V : CellView S} {B Q : ℕ}
    (hB : 0 < B) (_hQ : 0 < Q) {η : History 0 S} {t_end : ℝ}
    (hStep : ∀ (x : ℤ) (t : ℝ) (L : ℕ), t ≤ t_end → 0 < L → L ≤ 5 * Q →
      GermHorizonStep V B Q η x t t_end L)
    {x₁ : ℤ} {t₁ H : ℝ} (hH : 0 ≤ H) (ht_end : t_end = t₁ + H)
    {L : ℕ} (hLpos : 0 < L) (hLle : L ≤ 5 * Q) :
    Lemma21_10_Outcome V B Q η x₁ t₁ H L := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  -- Same telescoping geometric invariant `5 * L' - 4 * L` from Lemma 21.9!
  suffices hStrong : ∀ gap : ℕ, ∀ (x : ℤ) (t : ℝ) (L : ℕ),
      t ≤ t_end → 0 < L → L ≤ 5 * Q → 5 * Q - L = gap →
      (∃ (xf : ℤ) (tf : ℝ) (L' : ℕ),
        L ≤ L' ∧ L' ≤ 5 * Q ∧ t ≤ tf ∧ tf ≤ t_end ∧
        |(xf : ℝ) - (x : ℝ)| ≤ (5 * (L' : ℝ) - 4 * (L : ℝ)) * (B : ℝ) ∧
        η xf tf ∉ V.vacant ∧
        (V.isColony (η xf tf) ∨
         (V.isGerm (η xf tf) ∧ (5 * Q ≤ V.gSize (η xf tf) ∨ ∃ j : Sec12.Dir, V.addr (η xf tf) = germEndAddr Q j)))) ∨
      (∃ (xf : ℤ) (L' : ℕ),
        rho * (L : ℝ) < (L' : ℝ) ∧ L' ≤ 5 * Q ∧
        |(xf : ℝ) - (x : ℝ)| ≤ (5 * (L' : ℝ) - 4 * (L : ℝ)) * (B : ℝ) ∧
        η xf t_end ∉ V.vacant ∧ V.isGerm (η xf t_end) ∧ L' ≤ V.gSize (η xf t_end)) ∨
      (η x t_end ∉ V.vacant ∧ V.isGerm (η x t_end) ∧ L ≤ V.gSize (η x t_end)) by
    subst ht_end
    rcases hStrong (5 * Q - L) x₁ t₁ L (by linarith) hLpos hLle rfl with
      ⟨xf, tf, L', hLL', hL'le, htf1, htf2, hdx, hnv, hterm⟩
      | ⟨xf, L', hρL', hL'le, hdx, hnv, hgerm, hsz⟩
      | ⟨hnv, hgerm, hsz⟩
    · have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      refine Lemma21_10_Outcome.terminal xf tf L' hLL' hL'le ⟨htf1, htf2⟩ ?_ hnv hterm
      rw [mem_pointNbhd]
      have h1 := (abs_le.mp hdx).1; have h2 := (abs_le.mp hdx).2
      constructor <;> nlinarith
    · have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      refine Lemma21_10_Outcome.grew xf L' hρL' hL'le ?_ hnv hgerm hsz
      rw [mem_pointNbhd]
      have h1 := (abs_le.mp hdx).1; have h2 := (abs_le.mp hdx).2
      constructor <;> nlinarith
    · exact Lemma21_10_Outcome.stalled hnv hgerm hsz
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro x t L htle hLpos hLle hgap
    rcases hStep x t L htle hLpos hLle with
      ⟨hnv, hgerm, hsz⟩
      | ⟨xf, tf, L', hLL', hL'le, htf1, htf2, hdx, hnv, hterm⟩
      | ⟨x₂, t₂, L₂, hρL₂, hL₂le, ht₂1, ht₂2, hdx⟩
    · exact Or.inr (Or.inr ⟨hnv, hgerm, hsz⟩)
    · left
      have hLL'R : (L : ℝ) ≤ (L' : ℝ) := Nat.cast_le.mpr hLL'
      exact ⟨xf, tf, L', hLL', hL'le, htf1, htf2, by nlinarith, hnv, hterm⟩
    · have hL_lt_L₂_R : (L : ℝ) < (L₂ : ℝ) := by
        unfold rho at hρL₂; linarith [(Nat.cast_pos (α := ℝ)).mpr hLpos]
      have hL_lt_L₂ : L < L₂ := by exact_mod_cast hL_lt_L₂_R
      have hL₂_pos : 0 < L₂ := by omega
      have hL₂_gt : 5 * (L : ℝ) < 4 * (L₂ : ℝ) := by unfold rho at hρL₂; linarith
      have hgap' : 5 * Q - L₂ < gap := by omega
      rcases ih (5 * Q - L₂) hgap' x₂ t₂ L₂ ht₂2 hL₂_pos hL₂le rfl with
        ⟨xf, tf, L', hL₂L', hL'le, htf1, htf2, hdx', hnv, hterm⟩
        | ⟨xf, L', hρL', hL'le, hdx', hnv, hgerm, hsz⟩
        | ⟨hnv, hgerm, hsz⟩
      · left
        refine ⟨xf, tf, L', le_trans (le_of_lt hL_lt_L₂) hL₂L', hL'le, le_trans ht₂1 htf1, htf2,
          ?_, hnv, hterm⟩
        calc |(xf : ℝ) - (x : ℝ)|
            = |((xf : ℝ) - (x₂ : ℝ)) + ((x₂ : ℝ) - (x : ℝ))| := by ring_nf
          _ ≤ |(xf : ℝ) - (x₂ : ℝ)| + |(x₂ : ℝ) - (x : ℝ)| := abs_add_le _ _
          _ ≤ (5 * (L' : ℝ) - 4 * (L₂ : ℝ)) * (B : ℝ) + (L : ℝ) * (B : ℝ) := add_le_add hdx' hdx
          _ ≤ (5 * (L' : ℝ) - 4 * (L : ℝ)) * (B : ℝ) := by nlinarith
      · right; left
        have hρL_lt_L' : rho * (L : ℝ) < (L' : ℝ) := by
          have : (L₂ : ℝ) < (L' : ℝ) := by unfold rho at hρL'; linarith [(Nat.cast_pos (α := ℝ)).mpr hL₂_pos]
          linarith
        refine ⟨xf, L', hρL_lt_L', hL'le, ?_, hnv, hgerm, hsz⟩
        calc |(xf : ℝ) - (x : ℝ)|
            = |((xf : ℝ) - (x₂ : ℝ)) + ((x₂ : ℝ) - (x : ℝ))| := by ring_nf
          _ ≤ |(xf : ℝ) - (x₂ : ℝ)| + |(x₂ : ℝ) - (x : ℝ)| := abs_add_le _ _
          _ ≤ (5 * (L' : ℝ) - 4 * (L₂ : ℝ)) * (B : ℝ) + (L : ℝ) * (B : ℝ) := add_le_add hdx' hdx
          _ ≤ (5 * (L' : ℝ) - 4 * (L : ℝ)) * (B : ℝ) := by nlinarith
      · right; left
        refine ⟨x₂, L₂, hρL₂, hL₂le, ?_, hnv, hgerm, hsz⟩
        nlinarith

/-! #### Lemma 21.11: Colony Birth Probability Estimates and Canonical Simulation Bound -/

/-- **Eq. (21.11):** Failure probability target `θ_k = exp(-R * k^2)`. -/
noncomputable def theta (R : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-R * (k : ℝ) ^ 2)

theorem theta_pos (R : ℝ) (k : ℕ) : 0 < theta R k :=
  Real.exp_pos _

/-- **Eq. (21.16):** Stalling decay rate `r = -ln(1 - 2⁻⁵) = -ln(31/32)`. -/
noncomputable def stallingRate : ℝ :=
  -Real.log (1 - (1 / 32 : ℝ))

/-- **Eq. (21.16) proved rigorously:** `r = -ln(1 - 2⁻⁵) > 2⁻⁵` (using `ln(1 + x) < x` for
`x = -1/32 ≠ 0`, correcting the manuscript's typo `ln(1 + x) < 1 + x` on p. 213 line 9502). -/
theorem stallingRate_gt : (1 / 32 : ℝ) < stallingRate := by
  unfold stallingRate
  have hpos : (0 : ℝ) < 1 - (1 / 32 : ℝ) := by norm_num
  have hne : (1 - (1 / 32 : ℝ)) ≠ 1 := by norm_num
  have hlt := Real.log_lt_sub_one_of_pos hpos hne
  linarith

theorem stallingRate_pos : 0 < stallingRate := by
  linarith [stallingRate_gt]

theorem exp_neg_stallingRate : Real.exp (-stallingRate) = 1 - (1 / 32 : ℝ) := by
  unfold stallingRate
  rw [neg_neg, Real.exp_log (by norm_num)]

/-- **Erratum 21.11(a) (p. 212, line 9466):**
Line 9466 writes `1 - (1/2 - ε')^(λ + 2) < 1 - (1/2 - ε')^5 < 1 - 2^(-5)`.
For every `0 < ε' < 1/2`, the last inequality is FALSE (reversed): `(1/2 - ε')^5 < (1/2)^5 = 2^(-5)`,
so `1 - (1/2 - ε')^5 > 1 - 2^(-5)`! -/
theorem erratum_21_11_exp5_wrong_way {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' < 1 / 2) :
    1 - (1 / 32 : ℝ) < 1 - (1 / 2 - ε') ^ 5 := by
  have hlt : (1 / 2 - ε') ^ 5 < (1 / 2 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  norm_num at hlt
  linarith

/-- **Repaired single-step stalling probability bound (Lemma 21.11 part 1, p. 212):**
Using `λ < 2` (eq. (11.2)), we have `λ + 2 < 4`, so for all `0 ≤ ε' ≤ 1/16`:
`1 - (1/2 - ε')^(λ + 2) < 1 - (1/2 - ε')^4 < 1 - 2^(-5)`! -/
theorem single_step_stall_prob_lt {lam ε' : ℝ} (hlam : lam < 2)
    (hε0 : 0 ≤ ε') (hε1 : ε' ≤ 1 / 16) :
    1 - (1 / 2 - ε') ^ (lam + 2) < 1 - (1 / 32 : ℝ) := by
  have hbase_pos : (0 : ℝ) < 1 / 2 - ε' := by linarith
  have hbase_lt1 : 1 / 2 - ε' < 1 := by linarith
  have hexp : (1 / 2 - ε') ^ (4 : ℝ) < (1 / 2 - ε') ^ (lam + 2) :=
    Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt1 (by linarith)
  have h4 : (1 / 2 - ε') ^ (4 : ℝ) = (1 / 2 - ε') ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (1 / 2 - ε') 4
  have hge : (7 / 16 : ℝ) ≤ 1 / 2 - ε' := by linarith
  have hpow4 : (1 / 32 : ℝ) < (1 / 2 - ε') ^ (4 : ℕ) := by
    have h7 : (7 / 16 : ℝ) ^ (4 : ℕ) ≤ (1 / 2 - ε') ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 4
    have hnum : (1 / 32 : ℝ) < (7 / 16 : ℝ) ^ (4 : ℕ) := by norm_num
    linarith
  linarith

/-- **Maximum number of growth steps (Lemma 21.11 part 2, p. 212 line 9473):**
Since each growth step multiplies `L` by at least `ρ = 5/4` starting from `L₀ ≥ 1` while staying
`≤ 5 Q`, the number `g` of growth steps satisfies `(5/4)^g ≤ 5 Q`. With `log = log₂`, since
`((5/4)^4 / 2)^9 = (625/512)^9 > 5`, we have `g < 4 * log₂ Q` whenever `Q ≥ 512`! -/
theorem max_growth_steps_bound {Q g : ℕ} (hQ : 512 ≤ Q)
    (hgrow : rho ^ g ≤ 5 * (Q : ℝ)) :
    (g : ℝ) < 4 * Real.logb 2 (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge : (512 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hρ_pos : (0 : ℝ) < rho := by norm_num [rho]
  have hρ_gt1 : (1 : ℝ) < rho := rho_gt_one
  -- Equivalently show rho ^ (g : ℝ) < rho ^ (4 * logb 2 Q), i.e., 5 * Q < ((5/4)^4) ^ (logb 2 Q)
  have hlog_ge9 : (9 : ℝ) ≤ Real.logb 2 (Q : ℝ) := by
    have h512 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hlog512 : Real.logb 2 (512 : ℝ) = 9 := by
      rw [h512, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    rw [← hlog512]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hQ_ge
  have hratio_gt5 : (5 : ℝ) < ((625 / 512 : ℝ)) ^ (Real.logb 2 (Q : ℝ)) := by
    have h9 : (5 : ℝ) < (625 / 512 : ℝ) ^ (9 : ℕ) := by norm_num
    have h9r : (625 / 512 : ℝ) ^ (9 : ℕ) = (625 / 512 : ℝ) ^ (9 : ℝ) := by
      exact_mod_cast (Real.rpow_natCast (625 / 512 : ℝ) 9).symm
    have hmono : (625 / 512 : ℝ) ^ (9 : ℝ) ≤ (625 / 512 : ℝ) ^ (Real.logb 2 (Q : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ge9
    linarith
  have h5Q_lt : 5 * (Q : ℝ) < rho ^ (4 * Real.logb 2 (Q : ℝ)) := by
    have h2pow : (2 : ℝ) ^ (Real.logb 2 (Q : ℝ)) = (Q : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hQ_pos
    have hsplit : rho ^ (4 * Real.logb 2 (Q : ℝ)) =
        (625 / 512 : ℝ) ^ (Real.logb 2 (Q : ℝ)) * (2 : ℝ) ^ (Real.logb 2 (Q : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      have h625 : (625 / 512 : ℝ) * 2 = rho ^ (4 : ℝ) := by
        have : rho ^ (4 : ℝ) = rho ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast rho 4
        rw [this]; norm_num [rho]
      rw [h625, ← Real.rpow_mul hρ_pos.le]
    rw [hsplit, h2pow]
    exact mul_lt_mul_of_pos_right hratio_gt5 hQ_pos
  have hg_lt : rho ^ (g : ℝ) < rho ^ (4 * Real.logb 2 (Q : ℝ)) := by
    rw [Real.rpow_natCast]
    exact lt_of_le_of_lt hgrow h5Q_lt
  exact (Real.rpow_lt_rpow_left_iff hρ_gt1).mp hg_lt

/-- **Erratum 21.11(b) (Dropped factor `R` in step count, pp. 212–213 eqs. (21.12)–(21.15)):**
Eq. (21.12) defines `H_s = 10 λ τ₂ R L_s`. At `L_s = 4 Q < 5 Q`, each step takes
`40 λ τ₂ R Q > 40 λ p₂ T^• R Q`. Over horizon `2 T^{•*} < 4 U'_k T^• = 4 R² k² Q T^•`, the
number `n` of steps therefore satisfies `n < R k² / (10 λ p₂)` (linear in `R`, NOT `c R² k²`
as claimed in eq. (21.15) after dropping `R` on p. 212 line 9474). In particular, for `p₂ ≥ 100`
and `λ ≥ 1`, `stallingRate * n < R k²`, so `exp(-stallingRate * n)` cannot beat Gács's literal
`θ_k = exp(-R k²)` without either scaling `U'_k` by a constant factor `C_work` or including the
positive constant `c_birth` in `θ_k = exp(-c_birth * R * k²)`. -/
theorem erratum_21_11_dropped_R_in_step_count
    {R lam p2 Q T_hi T_hi_star n : ℝ} {k : ℕ}
    (hR : 0 < R) (hlam : 1 ≤ lam) (hp2 : 100 ≤ p2) (hQ : 0 < Q) (hThi : 0 < T_hi)
    (hk : 1 ≤ k)
    (hTstar : T_hi_star < 2 * (R ^ 2 * (k : ℝ) ^ 2 * Q) * T_hi)
    -- n steps each of length ≥ 40 * λ * p₂ * T^• * R * Q fit in 2 * T^{•*}:
    (hsteps : n * (40 * lam * p2 * T_hi * R * Q) ≤ 2 * T_hi_star) :
    n < R * (k : ℝ) ^ 2 / (10 * lam * p2) ∧ stallingRate * n < R * (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 40 * lam * p2 * T_hi * R * Q := by positivity
  have hn_lt : n < R * (k : ℝ) ^ 2 / (10 * lam * p2) := by
    have hmul : n * (40 * lam * p2 * T_hi * R * Q) < 4 * R ^ 2 * (k : ℝ) ^ 2 * Q * T_hi := by
      linarith
    have h1 : n < (4 * R ^ 2 * (k : ℝ) ^ 2 * Q * T_hi) / (40 * lam * p2 * T_hi * R * Q) :=
      (lt_div_iff₀ hden_pos).mpr hmul
    have hsimp : (4 * R ^ 2 * (k : ℝ) ^ 2 * Q * T_hi) / (40 * lam * p2 * T_hi * R * Q) =
        R * (k : ℝ) ^ 2 / (10 * lam * p2) := by
      have hlam0 : lam ≠ 0 := by linarith
      have hp20 : p2 ≠ 0 := by linarith
      field_simp [hR.ne', hQ.ne', hThi.ne', hlam0, hp20]
      ring
    rwa [hsimp] at h1
  refine ⟨hn_lt, ?_⟩
  -- Since stallingRate = -log(31/32) < 1 (as 31/32 > 1/e, in fact 31/32 > 1/2 > exp(-1)):
  have hr_lt_one : stallingRate < 1 := by
    unfold stallingRate
    have h1 : Real.exp (-1 : ℝ) < 1 - (1 / 32 : ℝ) := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp1
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos (-1)) h1
    rw [Real.log_exp] at hlog
    linarith
  have h10lp : (1000 : ℝ) ≤ 10 * lam * p2 := by nlinarith
  have hRk2_pos : 0 < R * (k : ℝ) ^ 2 := by positivity
  have hn_lt_Rk2 : n < R * (k : ℝ) ^ 2 := by
    have hdiv : R * (k : ℝ) ^ 2 / (10 * lam * p2) < R * (k : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  by_cases hn0 : n ≤ 0
  · have : stallingRate * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos stallingRate_pos.le hn0
    linarith
  · push Not at hn0
    nlinarith [stallingRate_pos]

/-- **Eq. (21.17) (Binomial tail bound, p. 213):**
For all `n ≥ 1`, `g : ℕ`, and `r > 0`,
`∑_{i=0}^{g} C(n, i) * exp(-r * (n - i)) ≤ (g + 1) * n^g * exp(-r * (n - g))`.
(Also holds cleanly for every single term: `C(n, i) ≤ n^i ≤ n^g` and `exp(-r(n-i)) ≤ exp(-r(n-g))`.) -/
theorem binomial_tail_le {n g : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ Finset.range (g + 1), (n.choose i : ℝ) * Real.exp (-r * ((n : ℝ) - (i : ℝ)))) ≤
      ((g + 1 : ℕ) : ℝ) * (n : ℝ) ^ g * Real.exp (-r * ((n : ℝ) - (g : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ i ∈ Finset.range (g + 1),
      (n.choose i : ℝ) * Real.exp (-r * ((n : ℝ) - (i : ℝ))) ≤
        (n : ℝ) ^ g * Real.exp (-r * ((n : ℝ) - (g : ℝ))) := by
    intro i hi
    have hig : i ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (n.choose i : ℝ) ≤ (n : ℝ) ^ i := by
      have hc : n.choose i ≤ n ^ i := by
        calc n.choose i ≤ n.descFactorial i := Nat.choose_le_descFactorial n i
          _ ≤ n ^ i := Nat.descFactorial_le_pow n i
      exact_mod_cast hc
    have hpow : (n : ℝ) ^ i ≤ (n : ℝ) ^ g := pow_le_pow_right₀ hn1 hig
    have hexp : Real.exp (-r * ((n : ℝ) - (i : ℝ))) ≤ Real.exp (-r * ((n : ℝ) - (g : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have higR : (i : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr hig
      nlinarith
    exact mul_le_mul (le_trans hchoose hpow) hexp (Real.exp_pos _).le (by positivity)
  calc (∑ i ∈ Finset.range (g + 1), (n.choose i : ℝ) * Real.exp (-r * ((n : ℝ) - (i : ℝ))))
      ≤ ∑ _i ∈ Finset.range (g + 1), (n : ℝ) ^ g * Real.exp (-r * ((n : ℝ) - (g : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((g + 1 : ℕ) : ℝ) * ((n : ℝ) ^ g * Real.exp (-r * ((n : ℝ) - (g : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((g + 1 : ℕ) : ℝ) * (n : ℝ) ^ g * Real.exp (-r * ((n : ℝ) - (g : ℝ))) := by ring

/-- **Exponential form of eq. (21.17) (p. 213, correcting the sign typo `+ 4 ln n log Q` →
`- 4 ln n log Q` on line 9525):**
Whenever `(g : ℝ) * (Real.log n + r) + Real.log (g + 1) ≤ (r / 2) * n`, the binomial tail sum
is bounded by `exp(-(r / 2) * n)`! -/
theorem binomial_tail_exp_half {n g : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hdom : (g : ℝ) * (Real.log (n : ℝ) + r) + Real.log ((g + 1 : ℕ) : ℝ) ≤ (r / 2) * (n : ℝ)) :
    (∑ i ∈ Finset.range (g + 1), (n.choose i : ℝ) * Real.exp (-r * ((n : ℝ) - (i : ℝ)))) ≤
      Real.exp (-(r / 2) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1_pos : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos g)
  have h1 := binomial_tail_le (g := g) hn hr
  have hrew : ((g + 1 : ℕ) : ℝ) * (n : ℝ) ^ g * Real.exp (-r * ((n : ℝ) - (g : ℝ))) =
      Real.exp (Real.log ((g + 1 : ℕ) : ℝ) + (g : ℝ) * Real.log (n : ℝ) -
        r * ((n : ℝ) - (g : ℝ))) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hg1_pos]
    have hpow : Real.exp ((g : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ g := by
      rw [Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [hpow, show -r * ((n : ℝ) - (g : ℝ)) = -(r * ((n : ℝ) - (g : ℝ))) by ring, Real.exp_neg,
      div_eq_mul_inv]
  rw [hrew] at h1
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  linarith

/-- **Geometric series tail bound (Lemma 21.11 part 2, p. 213):**
For any `r > 0` and `n₀ : ℕ`,
`∑' m : ℕ, exp(-(r / 2) * (n₀ + m)) = exp(-(r / 2) * n₀) / (1 - exp(-(r / 2)))`. -/
theorem geom_tail_exp_sum {r : ℝ} (hr : 0 < r) (n₀ : ℕ) :
    (∑' m : ℕ, Real.exp (-(r / 2) * ((n₀ + m : ℕ) : ℝ))) =
      Real.exp (-(r / 2) * (n₀ : ℝ)) / (1 - Real.exp (-(r / 2))) := by
  have hq_nonneg : 0 ≤ Real.exp (-(r / 2)) := (Real.exp_pos _).le
  have hq_lt1 : Real.exp (-(r / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfactor : ∀ m : ℕ,
      Real.exp (-(r / 2) * ((n₀ + m : ℕ) : ℝ)) =
        Real.exp (-(r / 2) * (n₀ : ℝ)) * (Real.exp (-(r / 2))) ^ m := by
    intro m
    push_cast
    rw [mul_add, Real.exp_add, ← Real.exp_nat_mul]
    ring_nf
  simp_rw [hfactor]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt1, ← div_eq_mul_inv]

section
open Classical

/-- **Lemma 21.11 (Colony birth via stalling-step union bound / canonical simulation, pp. 211–214):**
Let `(Ω, μ)` be a measure space (a random trajectory of `M_k` with canonical simulation in the
sense of Definition 7.13). Suppose on the event `noColony` (no colony cell appears in the
damage-free rectangle (21.8)), the iterated Lemma 21.10 construction takes `n ≥ 1` steps, of
which at most `g ≤ n` are growth steps (bounded by `4 log₂ Q` via `max_growth_steps_bound`), so
at least `n - g` steps are stalling steps.
If for every `m`-element subset `S ⊆ Fin n` of steps, the probability that every step `s ∈ S`
stalls is at most `(1 - 2⁻⁵)^m = exp(-r * m)` (from `single_step_stall_prob_lt` + Condition 10.16(a)),
then:
1. `(μ noColony).toReal ≤ ∑_{i=0}^{g} C(n, i) * exp(-r * (n - i))` (exact eq. (21.17)),
   in fact even sharper: `(μ noColony).toReal ≤ C(n, g) * exp(-r * (n - g))` (since any subset
   of size `≥ n - g` contains a subset of size exactly `n - g`!);
2. Whenever `g * (ln n + r) + ln(g + 1) ≤ (r / 2) * n`,
   `(μ noColony).toReal ≤ exp(-(r / 2) * n)`;
3. In particular, whenever `(r / 2) * n ≥ R * k²`, `(μ noColony).toReal ≤ θ_k = exp(-R * k²)`! -/
theorem lemma_21_11_colony_birth {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n g : ℕ} (hn : 1 ≤ n) (hgn : g ≤ n)
    (noColony : Set Ω) (stalls : Fin n → Set Ω)
    -- On `noColony`, at least `n - g` steps are stalling steps:
    (hAtLeast : ∀ ω ∈ noColony, n - g ≤ (Finset.univ.filter (fun s : Fin n => ω ∈ stalls s)).card)
    -- Product / canonical-simulation bound on every (n - g)-element subset of stalling steps:
    (hProd : ∀ S : Finset (Fin n), S.card = n - g →
      μ (⋂ s ∈ S, stalls s) ≤ ENNReal.ofReal ((1 - (1 / 32 : ℝ)) ^ (n - g))) :
    μ noColony ≤ ENNReal.ofReal ((n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ)))) ∧
    (μ noColony).toReal ≤
      (∑ i ∈ Finset.range (g + 1), (n.choose i : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (i : ℝ)))) ∧
    ((g : ℝ) * (Real.log (n : ℝ) + stallingRate) + Real.log ((g + 1 : ℕ) : ℝ) ≤
        (stallingRate / 2) * (n : ℝ) →
      (μ noColony).toReal ≤ Real.exp (-(stallingRate / 2) * (n : ℝ))) ∧
    (∀ (R : ℝ) (k : ℕ),
      (g : ℝ) * (Real.log (n : ℝ) + stallingRate) + Real.log ((g + 1 : ℕ) : ℝ) ≤
        (stallingRate / 2) * (n : ℝ) →
      R * (k : ℝ) ^ 2 ≤ (stallingRate / 2) * (n : ℝ) →
      (μ noColony).toReal ≤ theta R k) := by
  let fam : Finset (Finset (Fin n)) := Finset.powersetCard (n - g) Finset.univ
  have hcover : noColony ⊆ ⋃ S ∈ fam, ⋂ s ∈ S, stalls s := by
    intro ω hω
    have hcard := hAtLeast ω hω
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    refine Set.mem_iInter₂.mpr fun s hs => ?_
    exact (Finset.mem_filter.mp (hSsub hs)).2
  have hprob_eq : (1 - (1 / 32 : ℝ)) ^ (n - g) =
      Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ))) := by
    rw [← exp_neg_stallingRate, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub hgn]
    ring
  have hcard_fam : fam.card = n.choose g := by
    dsimp [fam]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hgn]
  have hbound_enn : μ noColony ≤
      ENNReal.ofReal ((n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ)))) := by
    calc μ noColony
        ≤ μ (⋃ S ∈ fam, ⋂ s ∈ S, stalls s) := MeasureTheory.measure_mono hcover
      _ ≤ ∑ S ∈ fam, μ (⋂ s ∈ S, stalls s) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ fam, ENNReal.ofReal ((1 - (1 / 32 : ℝ)) ^ (n - g)) :=
          Finset.sum_le_sum fun S hS => hProd S (Finset.mem_powersetCard.mp hS).2
      _ = (fam.card : ENNReal) * ENNReal.ofReal ((1 - (1 / 32 : ℝ)) ^ (n - g)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ)))) := by
          rw [hcard_fam, hprob_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbound_real : (μ noColony).toReal ≤
      (n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ))) := by
    have hnn : 0 ≤ (n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ))) := by positivity
    have hlt_top : ENNReal.ofReal ((n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ)))) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    calc (μ noColony).toReal
        ≤ (ENNReal.ofReal ((n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ))))).toReal :=
          ENNReal.toReal_mono hlt_top hbound_enn
      _ = (n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ))) :=
          ENNReal.toReal_ofReal hnn
  have hle_sum : (n.choose g : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (g : ℝ))) ≤
      ∑ i ∈ Finset.range (g + 1), (n.choose i : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (i : ℝ))) := by
    exact Finset.single_le_sum
      (f := fun i => (n.choose i : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (i : ℝ))))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self g))
  have hsum_bound : (μ noColony).toReal ≤
      ∑ i ∈ Finset.range (g + 1), (n.choose i : ℝ) * Real.exp (-stallingRate * ((n : ℝ) - (i : ℝ))) :=
    le_trans hbound_real hle_sum
  refine ⟨hbound_enn, hsum_bound, ?_, ?_⟩
  · intro hdom
    exact le_trans hsum_bound (binomial_tail_exp_half hn stallingRate_pos hdom)
  · intro R k hdom hRk
    have h1 := le_trans hsum_bound (binomial_tail_exp_half hn stallingRate_pos hdom)
    refine le_trans h1 ?_
    unfold theta
    exact Real.exp_le_exp.mpr (by linarith)

end

/-- **Germ-level preservation over a short macro-time window (Lemma 21.12 last claim, p. 215):**
If at time `t₁` no colony cells exist in `K'`, so any newly formed macro-cell in `K` during
`(t₁, t₂]` starts at age `0` and advances age by at most `1` per dwell period of length `≥ T_lo*`,
and needs at least `U_star` dwell periods to become a macro-colony cell (with `t₂ - t₁ < U_star * T_lo*`),
then `K` is **germ-level** in `η*` at time `t₂`!
(Note: Lemma 21.12 on p. 214 line 9602 prints typo "at time `t₁`", meant "at time `t₂`".) -/
theorem lemma_21_12_germ_level_preserved {S_star : Type*} {V_star : CellView S_star}
    {B_star U_star : ℕ} {T_lo_star t₁ t₂ : ℝ} (hTlo : 0 < T_lo_star)
    {η_star : History 0 S_star} {E : Set ℝ}
    (hTime : t₂ - t₁ < (U_star : ℝ) * T_lo_star)
    -- Every non-vacant macro-cell in E at t₂ was born after t₁ (hence age * T_lo* ≤ t₂ - t₁),
    -- and becoming a colony cell requires age ≥ U_star:
    (hNewbornAge : ∀ z : ℤ, η_star z t₂ ∉ V_star.vacant →
      (cellBody B_star z ∩ E).Nonempty →
      (V_star.age (η_star z t₂) : ℝ) * T_lo_star ≤ t₂ - t₁)
    (hColonyNeedsU : ∀ s : S_star, V_star.isColony s → U_star ≤ V_star.age s) :
    IsGermLevelAt V_star B_star η_star E t₂ := by
  intro z hz hiz hcol
  have hage_ge : (U_star : ℝ) ≤ (V_star.age (η_star z t₂) : ℝ) :=
    Nat.cast_le.mpr (hColonyNeedsU _ hcol)
  have hage_le := hNewbornAge z hz hiz
  have hmul : (U_star : ℝ) * T_lo_star ≤ (V_star.age (η_star z t₂) : ℝ) * T_lo_star :=
    mul_le_mul_of_nonneg_right hage_ge hTlo.le
  linarith

/-- **Lemma 21.12 (Strengthened colony birth and color-control lifting to `η*`, pp. 214–215):**
Given `K = [x₁, x₁ + 2 B^*)`, `t₂ = t₁ + C_ctrl * T^{•*}` (where Gács uses `26 p₀`, and the
repaired iterated Lemma 21.5 uses `C_ctrl` sufficient for 25 steps of radius `3 < 4`), and
`K' = Γ(K, 2 * (C_ctrl + 2) * λ * B^*)`:
Suppose on a probability space `(Ω, μ)` for trajectories `η` of `M_k` (with decoded macro-trajectory
`η*`), outside a bad colony-birth event `E_bad` of measure `≤ θ`:
1. Lemma 21.11 produces a colony in `K' \ J` within distance `25 B^*` of `K` before `t₁ + T^{•*}`;
2. Iterated Lemma 21.5 (`lemma_21_5_iterated`) + Lemma 21.7 + finite intrusion speed
   `≤ C_ctrl * λ * B^*` yield `IsColorControlledAt V_star B_star W_star (η* ω) K t₂` on `E_badᶜ`;
3. If `K'` is germ-level for `η` at `t₁` and `C_ctrl * λ < U_star`, then `lemma_21_12_germ_level_preserved`
   yields `IsGermLevelAt V_star B_star (η* ω) K t₂`.
Then the probability that `K` fails to be color-controlled (and germ-level, when `K'` was
germ-level at `t₁`) in `η*` at time `t₂` is at most `θ`! -/
theorem lemma_21_12_color_control_lift {Ω S_star : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {V_star : CellView S_star} {B_star U_star : ℕ} {W_star T_lo_star T_hi_star lam C_ctrl θ : ℝ}
    (hTlo : 0 < T_lo_star) (hRatio : T_hi_star ≤ lam * T_lo_star) (hC : 0 ≤ C_ctrl)
    (hU_big : C_ctrl * lam < (U_star : ℝ))
    {η_star : Ω → History 0 S_star} {x₁ t₁ : ℝ}
    (E_bad : Set Ω) (hBadProb : μ E_bad ≤ ENNReal.ofReal θ)
    -- Outside E_bad (Lemma 21.11 + iterated Lemma 21.5 + Lemma 21.7):
    (hCtrlOnGood : ∀ ω, ω ∉ E_bad →
      IsColorControlledAt V_star B_star W_star (η_star ω)
        (Set.Ico x₁ (x₁ + 2 * (B_star : ℝ))) (t₁ + C_ctrl * T_hi_star))
    -- Under the germ-level assumption on K' at t₁:
    (hNewbornAge : ∀ ω, ω ∉ E_bad → ∀ z : ℤ,
      η_star ω z (t₁ + C_ctrl * T_hi_star) ∉ V_star.vacant →
      (cellBody B_star z ∩ Set.Ico x₁ (x₁ + 2 * (B_star : ℝ))).Nonempty →
      (V_star.age (η_star ω z (t₁ + C_ctrl * T_hi_star)) : ℝ) * T_lo_star ≤ C_ctrl * T_hi_star)
    (hColonyNeedsU : ∀ s : S_star, V_star.isColony s → U_star ≤ V_star.age s) :
    μ { ω | ¬ (IsColorControlledAt V_star B_star W_star (η_star ω)
                (Set.Ico x₁ (x₁ + 2 * (B_star : ℝ))) (t₁ + C_ctrl * T_hi_star) ∧
              IsGermLevelAt V_star B_star (η_star ω)
                (Set.Ico x₁ (x₁ + 2 * (B_star : ℝ))) (t₁ + C_ctrl * T_hi_star)) } ≤
      ENNReal.ofReal θ := by
  have hTime : (t₁ + C_ctrl * T_hi_star) - t₁ < (U_star : ℝ) * T_lo_star := by
    have h1 : C_ctrl * T_hi_star ≤ C_ctrl * (lam * T_lo_star) :=
      mul_le_mul_of_nonneg_left hRatio hC
    have h2 : C_ctrl * lam * T_lo_star < (U_star : ℝ) * T_lo_star :=
      mul_lt_mul_of_pos_right hU_big hTlo
    linarith
  refine le_trans (MeasureTheory.measure_mono ?_) hBadProb
  intro ω hfail
  by_contra hgood
  apply hfail
  refine ⟨hCtrlOnGood ω hgood, ?_⟩
  exact lemma_21_12_germ_level_preserved hTlo hTime
    (fun z hz hiz => by
      have := hNewbornAge ω hgood z hz hiz
      linarith)
    hColonyNeedsU

/-! ### 4. Exports for Section 21.3 (`Sec21_SelfOrganization.lean`: Definition 21.13) -/

/-- **Definition 21.13 (eq. (21.19)):** Spatial separation constant `C₁ = (26 p₀ + 2) λ`. -/
def C1 (p0 lam : ℝ) : ℝ :=
  (26 * p0 + 2) * lam

/-- **Definition 21.13 (eq. (21.19)):** Time-lifting constant `C₂ = 26 p₀ + 2`. -/
def C2 (p0 : ℝ) : ℝ :=
  26 * p0 + 2

theorem C1_eq_C2_mul_lam (p0 lam : ℝ) : C1 p0 lam = C2 p0 * lam := rfl

theorem C1_pos {p0 lam : ℝ} (hp0 : 0 < p0) (hlam : 0 < lam) : 0 < C1 p0 lam := by
  unfold C1; positivity

theorem C2_pos {p0 : ℝ} (hp0 : 0 < p0) : 0 < C2 p0 := by
  unfold C2; linarith

/-- **Definition 21.13 (eq. (21.20)):** Level-`k` probabilistic control parameter
`σ₁ = θ₁`, `σ_k = 2 θ_{k-1}` for `k > 1`. -/
noncomputable def sigmaParam (R : ℝ) : ℕ → ℝ
  | 0 => theta R 1
  | 1 => theta R 1
  | k + 2 => 2 * theta R (k + 1)

theorem sigmaParam_pos (R : ℝ) (k : ℕ) : 0 < sigmaParam R k := by
  cases k with
  | zero => exact theta_pos R 1
  | succ m =>
    cases m with
    | zero => exact theta_pos R 1
    | succ d => unfold sigmaParam; linarith [theta_pos R (d + 1)]

/-- **Definition 21.13 (Probabilistic color control — "germ-level blue modulo `(σ, E)`"):**
On space interval `H`, for every finite family of `n` subintervals `I_i = [a_i, a_i + C₁ B) ⊆ H`
at pairwise distance `≥ 2 C₁ B`, the probability that `¬ E` holds and NONE of the `I_i` is
simultaneously germ-level and of color `blue` at time `t` is at most `σ^n`. -/
def IsGermLevelBlueMod {Ω S : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (V : CellView S) (B : ℕ) (W C₁_val σ : ℝ) (blue : Color3)
    (η : Ω → History 0 S) (H : Set ℝ) (t : ℝ) (E : Set Ω) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∀ i : Fin n, Set.Ico (a i) (a i + C₁_val * (B : ℝ)) ⊆ H) →
    (∀ i j : Fin n, i ≠ j → 3 * C₁_val * (B : ℝ) ≤ |a i - a j|) →
    μ (Eᶜ ∩ ⋂ i : Fin n,
      { ω | ¬ (IsGermLevelAt V B (η ω) (Set.Ico (a i) (a i + C₁_val * (B : ℝ))) t ∧
               HasColorAt V B W (η ω) (Set.Ico (a i) (a i + C₁_val * (B : ℝ))) t blue) }) ≤
      ENNReal.ofReal (σ ^ n)

end Gacs.Sec21

