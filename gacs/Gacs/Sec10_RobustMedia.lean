import Gacs.Sec02_Automata
import Gacs.Sec04_Codes
import Mathlib.Tactic

/-!
# Section 10: Robust Media and Lemma 10.5 (Simulation Damage Probability Bound)

Faithful Lean 4 formalization of Section 10 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Space-time rectangles & canonical disjoint grid tiling:** Bounded half-open rectangles
  `[a, b) × (u, v]` (eq. (7.2), (10.2)), translation, scaling, and partition of `ℝ × ℝ`
  into translates of `V = [-B/2, B/2) × (-T^•/2, T^•/2]`.
- **Definitions 10.2–10.3:** `Bad ⊆ Vacant`, `Damage(η)`, constants `γ = 5`, `β = 2γ + 5 = 15`
  (eq. (10.1)), *too close*, *too far*, *islands*, and the *damage map* `Damage(η*)`.
- **Condition 10.4 (Restoration Property):** Disjoint-window restoration bound `ε` over
  the continuous-time past filtration `A_{<u}`.
- **Lemma 10.5 (Simulation Damage Probability Bound):**
  Complete, axiom-free proof of:
  1. The deterministic canonical simulation inequalities (eq. (7.13)) with explicit universal
     constant `c_Dam = 14^4 = 38416` (`lemma_10_5_canonical_sim`),
  2. Full multi-window disjoint restoration preservation (`lemma_10_5_restoration_preservation`),
     establishing `HasRestorationProperty` for `η* = Φ*(η)` whenever
     `ε* ≥ c_Dam * ((B*/B) * (T^•*/T^•) * ε)^2`, and
  3. The single-window conditional probability bound (`lemma_10_5_single_window`).
- **Machine-verified errata in Section 10 (`0003117v2`):**
  1. `erratum_10_5_window_too_narrow`: With Gács's literal `(γ + 2)V* = 7 V*` (missing a
     factor of 2 because `V` has half-width `B/2`, not `B`), even for `B*/B = 1000`, `Damage*`
     can intersect `V*` while `Damage ∩ 7 V*` is a single point (covered by `βV`).
     Repairing the restoration window to `(2γ + 3)V = 13 V` (with inner capture window
     `(2γ + 2)V = 12 V`) restores the proof while keeping Gács's exact `γ = 5` and
     `β = 2γ + 5 = 15` (and providing the strict topological margin `α_W + 1 = 14 < 15 = β`
     needed for half-open rectangles).
  2. `erratum_10_5_no_scale_separation`: Lemma 10.5 assumes only `B* ≥ B, T^•* ≥ T^•`, which
     fails at `B* = B, T^•* = T^•` for any `α_W < β`. Requiring `2β B ≤ B*` and
     `2β T^• ≤ T^•*` (automatically satisfied in the Section 11 amplifier where `B*/B = Q_k ≥ R^2`)
     makes both island exclusion and inner-window containment `U'(p) ⊆ W` hold rigorously.
- **Section 10.2 (Definitions 10.6–10.17):** Non-adjacent neighbors `ϑ_j` (with uniqueness
  theorem `neighbor_unique`), robust transition function `Tr(s, a)`, `Rob(Tr, B, T_•, T^•, ε, ε')`,
  Conditions 10.9 (Time Marking), 10.10 (Latent cells), 10.11 (Cling to Life),
  Definition 10.12 (Creators & Emergence), Definition 10.13 (Special switching times `σ₁, σ₂, σ₀`),
  Definitions 10.14–10.15 (`I₀, I₁, W₀, W₁`, affecting), Condition 10.16(a)–(f) (Computation
  Property), and Example 10.17 (deterministic CA as a robust medium).
-/

namespace Gacs.Sec10

open Gacs Gacs.Sec04

/-! ### 1. Space-Time Rectangles and Canonical Disjoint Grid Tiling -/

/-- A bounded space-time rectangle `[xLo, xHi) × (tLo, tHi]` (Section 7.1, eq. (7.2)). -/
structure STRect where
  xLo : ℝ
  xHi : ℝ
  tLo : ℝ
  tHi : ℝ

namespace STRect

/-- The underlying subset `[xLo, xHi) × (tLo, tHi] ⊆ ℝ × ℝ`. -/
def toSet (R : STRect) : Set (ℝ × ℝ) :=
  Set.Ico R.xLo R.xHi ×ˢ Set.Ioc R.tLo R.tHi

@[simp]
theorem mem_toSet {R : STRect} {p : ℝ × ℝ} :
    p ∈ R.toSet ↔ (R.xLo ≤ p.1 ∧ p.1 < R.xHi) ∧ (R.tLo < p.2 ∧ p.2 ≤ R.tHi) := by
  simp [toSet, Set.mem_prod, Set.mem_Ico, Set.mem_Ioc]

/-- Translate a space-time rectangle by `c = (x, t)`. -/
def translate (c : ℝ × ℝ) (R : STRect) : STRect where
  xLo := R.xLo + c.1
  xHi := R.xHi + c.1
  tLo := R.tLo + c.2
  tHi := R.tHi + c.2

/-- Scale a space-time rectangle about the origin by `s : ℝ`. -/
def scale (s : ℝ) (R : STRect) : STRect where
  xLo := s * R.xLo
  xHi := s * R.xHi
  tLo := s * R.tLo
  tHi := s * R.tHi

/-- Fundamental cell rectangle `V = [-B/2, B/2) × (-T/2, T/2]` (Definition 10.3, eq. (10.2)). -/
noncomputable def unit (B T : ℝ) : STRect where
  xLo := -B / 2
  xHi := B / 2
  tLo := -T / 2
  tHi := T / 2

/-- Centered scaled rectangle `c + α V = [c.1 - αB/2, c.1 + αB/2) × (c.2 - αT/2, c.2 + αT/2]`. -/
noncomputable def centered (α B T : ℝ) (c : ℝ × ℝ) : STRect :=
  ((unit B T).scale α).translate c

@[simp]
theorem centered_xLo (α B T : ℝ) (c : ℝ × ℝ) :
    (centered α B T c).xLo = c.1 - α * B / 2 := by
  simp [centered, translate, scale, unit]; ring

@[simp]
theorem centered_xHi (α B T : ℝ) (c : ℝ × ℝ) :
    (centered α B T c).xHi = c.1 + α * B / 2 := by
  simp [centered, translate, scale, unit]; ring

@[simp]
theorem centered_tLo (α B T : ℝ) (c : ℝ × ℝ) :
    (centered α B T c).tLo = c.2 - α * T / 2 := by
  simp [centered, translate, scale, unit]; ring

@[simp]
theorem centered_tHi (α B T : ℝ) (c : ℝ × ℝ) :
    (centered α B T c).tHi = c.2 + α * T / 2 := by
  simp [centered, translate, scale, unit]; ring

theorem mem_centered {α B T : ℝ} {c p : ℝ × ℝ} :
    p ∈ (centered α B T c).toSet ↔
      (c.1 - α * B / 2 ≤ p.1 ∧ p.1 < c.1 + α * B / 2) ∧
      (c.2 - α * T / 2 < p.2 ∧ p.2 ≤ c.2 + α * T / 2) := by
  simp

theorem subset_of_bounds {R₁ R₂ : STRect}
    (hxLo : R₂.xLo ≤ R₁.xLo) (hxHi : R₁.xHi ≤ R₂.xHi)
    (htLo : R₂.tLo ≤ R₁.tLo) (htHi : R₁.tHi ≤ R₂.tHi) :
    R₁.toSet ⊆ R₂.toSet := by
  intro p hp
  rw [mem_toSet] at hp ⊢
  exact ⟨⟨le_trans hxLo hp.1.1, lt_of_lt_of_le hp.1.2 hxHi⟩,
         ⟨lt_of_le_of_lt htLo hp.2.1, le_trans hp.2.2 htHi⟩⟩

theorem tLo_le_of_subset {R₁ R₂ : STRect}
    (hx : R₁.xLo < R₁.xHi) (ht : R₁.tLo < R₁.tHi)
    (hsub : R₁.toSet ⊆ R₂.toSet) :
    R₂.tLo ≤ R₁.tLo := by
  by_contra hlt
  push Not at hlt
  set t := min R₁.tHi ((R₁.tLo + R₂.tLo) / 2)
  have ht1 : R₁.tLo < t := lt_min ht (by linarith)
  have ht2 : t ≤ R₁.tHi := min_le_left _ _
  have ht3 : t < R₂.tLo := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hmem : (R₁.xLo, t) ∈ R₁.toSet := by
    rw [mem_toSet]; exact ⟨⟨le_rfl, hx⟩, ⟨ht1, ht2⟩⟩
  have hmem2 := hsub hmem
  rw [mem_toSet] at hmem2
  linarith [hmem2.2.1]

end STRect

/-! ### Canonical Disjoint Grid Tiling of `ℝ × ℝ` by Copies of `V` -/

/-- Center `(i * B, j * T)` of the `(i, j)`-th tile in the canonical `V`-tiling. -/
def gridCenter (B T : ℝ) (g : ℤ × ℤ) : ℝ × ℝ :=
  ((g.1 : ℝ) * B, (g.2 : ℝ) * T)

/-- The `(i, j)`-th tile `(i*B, j*T) + V` of the canonical `V`-tiling of `ℝ × ℝ`. -/
noncomputable def gridCell (B T : ℝ) (g : ℤ × ℤ) : STRect :=
  STRect.centered 1 B T (gridCenter B T g)

/-- Unique tile index `(⌊x/B + 1/2⌋, ⌈t/T - 1/2⌉)` containing point `(x, t) ∈ ℝ × ℝ`. -/
noncomputable def gridIndex (B T : ℝ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊p.1 / B + 1 / 2⌋, ⌈p.2 / T - 1 / 2⌉)

theorem mem_gridCell_iff {B T : ℝ} (hB : 0 < B) (hT : 0 < T)
    (g : ℤ × ℤ) (p : ℝ × ℝ) :
    p ∈ (gridCell B T g).toSet ↔ g = gridIndex B T p := by
  rw [gridCell, STRect.mem_centered, gridCenter, gridIndex, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨ht1, ht2⟩⟩
    constructor
    · symm
      rw [Int.floor_eq_iff]
      constructor
      · have : ((g.1 : ℝ) - 1 / 2) * B ≤ p.1 := by linarith
        have := (le_div_iff₀ hB).mpr this
        linarith
      · have : p.1 < ((g.1 : ℝ) + 1 / 2) * B := by linarith
        have := (div_lt_iff₀ hB).mpr this
        linarith
    · symm
      rw [Int.ceil_eq_iff]
      constructor
      · have : ((g.2 : ℝ) - 1 / 2) * T < p.2 := by linarith
        have := (lt_div_iff₀ hT).mpr this
        linarith
      · have : p.2 ≤ ((g.2 : ℝ) + 1 / 2) * T := by linarith
        have := (div_le_iff₀ hT).mpr this
        linarith
  · rintro ⟨hg1, hg2⟩
    constructor
    · have hfl := Int.floor_eq_iff.mp hg1.symm
      constructor
      · have : ((g.1 : ℝ) - 1 / 2) * B ≤ p.1 := (le_div_iff₀ hB).mp (by linarith [hfl.1])
        linarith
      · have : p.1 < ((g.1 : ℝ) + 1 / 2) * B := (div_lt_iff₀ hB).mp (by linarith [hfl.2])
        linarith
    · have hcl := Int.ceil_eq_iff.mp hg2.symm
      constructor
      · have : ((g.2 : ℝ) - 1 / 2) * T < p.2 := (lt_div_iff₀ hT).mp (by linarith [hcl.1])
        linarith
      · have : p.2 ≤ ((g.2 : ℝ) + 1 / 2) * T := (div_le_iff₀ hT).mp (by linarith [hcl.2])
        linarith

theorem mem_gridCell_self {B T : ℝ} (hB : 0 < B) (hT : 0 < T) (p : ℝ × ℝ) :
    p ∈ (gridCell B T (gridIndex B T p)).toSet :=
  (mem_gridCell_iff hB hT (gridIndex B T p) p).mpr rfl

theorem gridCell_pairwise_disjoint {B T : ℝ} (hB : 0 < B) (hT : 0 < T)
    {g₁ g₂ : ℤ × ℤ} (hne : g₁ ≠ g₂) :
    Disjoint (gridCell B T g₁).toSet (gridCell B T g₂).toSet := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [mem_gridCell_iff hB hT] at hp1 hp2
  exact hne (hp1.trans hp2.symm)

/-- Finite grid box covering all `V`-tiles that intersect `c + α_in V*`. -/
noncomputable def gridCover (α_in B T Bstar Tstar : ℝ) (c : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  let iLo : ℤ := ⌊(c.1 - α_in * Bstar / 2) / B + 1 / 2⌋
  let iHi : ℤ := ⌊(c.1 + α_in * Bstar / 2) / B + 1 / 2⌋
  let jLo : ℤ := ⌈(c.2 - α_in * Tstar / 2) / T - 1 / 2⌉
  let jHi : ℤ := ⌈(c.2 + α_in * Tstar / 2) / T - 1 / 2⌉
  Finset.Icc iLo iHi ×ˢ Finset.Icc jLo jHi

theorem gridIndex_mem_gridCover {α_in B T Bstar Tstar : ℝ}
    (hB : 0 < B) (hT : 0 < T) {c p : ℝ × ℝ}
    (hp : p ∈ (STRect.centered α_in Bstar Tstar c).toSet) :
    gridIndex B T p ∈ gridCover α_in B T Bstar Tstar c := by
  rw [STRect.mem_centered] at hp
  simp only [gridCover, gridIndex, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Int.floor_mono (by linarith [div_le_div_of_nonneg_right hp.1.1 hB.le])
  · exact Int.floor_mono (by linarith [div_le_div_of_nonneg_right hp.1.2.le hB.le])
  · exact Int.ceil_mono (by linarith [div_le_div_of_nonneg_right hp.2.1.le hT.le])
  · exact Int.ceil_mono (by linarith [div_le_div_of_nonneg_right hp.2.2 hT.le])

theorem card_gridCover_le {α_in B T Bstar Tstar : ℝ}
    (hα : 0 < α_in) (hB : 0 < B) (hT : 0 < T)
    (hBle : B ≤ Bstar) (hTle : T ≤ Tstar) (c : ℝ × ℝ) :
    ((gridCover α_in B T Bstar Tstar c).card : ℝ) ≤
      (α_in + 2) ^ 2 * (Bstar / B) * (Tstar / T) := by
  have hBstar : 0 < Bstar := lt_of_lt_of_le hB hBle
  have hTstar : 0 < Tstar := lt_of_lt_of_le hT hTle
  have hBr : 1 ≤ Bstar / B := (one_le_div hB).mpr hBle
  have hTr : 1 ≤ Tstar / T := (one_le_div hT).mpr hTle
  dsimp only [gridCover]
  set iLo : ℤ := ⌊(c.1 - α_in * Bstar / 2) / B + 1 / 2⌋
  set iHi : ℤ := ⌊(c.1 + α_in * Bstar / 2) / B + 1 / 2⌋
  set jLo : ℤ := ⌈(c.2 - α_in * Tstar / 2) / T - 1 / 2⌉
  set jHi : ℤ := ⌈(c.2 + α_in * Tstar / 2) / T - 1 / 2⌉
  have hi_le : iLo ≤ iHi := by
    apply Int.floor_mono
    have : c.1 - α_in * Bstar / 2 ≤ c.1 + α_in * Bstar / 2 := by nlinarith
    linarith [div_le_div_of_nonneg_right this hB.le]
  have hj_le : jLo ≤ jHi := by
    apply Int.ceil_mono
    have : c.2 - α_in * Tstar / 2 ≤ c.2 + α_in * Tstar / 2 := by nlinarith
    linarith [div_le_div_of_nonneg_right this hT.le]
  have hcard_i : ((Finset.Icc iLo iHi).card : ℝ) ≤ (α_in + 2) * (Bstar / B) := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ iHi + 1 - iLo := by omega
    have hcast : ((iHi + 1 - iLo).toNat : ℝ) = ((iHi + 1 - iLo : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    push_cast
    have h1 : (iHi : ℝ) ≤ (c.1 + α_in * Bstar / 2) / B + 1 / 2 := Int.floor_le _
    have h2 : (c.1 - α_in * Bstar / 2) / B + 1 / 2 < (iLo : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : (c.1 + α_in * Bstar / 2) / B - (c.1 - α_in * Bstar / 2) / B =
        α_in * (Bstar / B) := by field_simp; ring
    nlinarith
  have hcard_j : ((Finset.Icc jLo jHi).card : ℝ) ≤ (α_in + 2) * (Tstar / T) := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ jHi + 1 - jLo := by omega
    have hcast : ((jHi + 1 - jLo).toNat : ℝ) = ((jHi + 1 - jLo : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    push_cast
    have h1 : (jHi : ℝ) < (c.2 + α_in * Tstar / 2) / T - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have h2 : (c.2 - α_in * Tstar / 2) / T - 1 / 2 ≤ (jLo : ℝ) := Int.le_ceil _
    have hdiff : (c.2 + α_in * Tstar / 2) / T - (c.2 - α_in * Tstar / 2) / T =
        α_in * (Tstar / T) := by field_simp; ring
    nlinarith
  rw [Finset.card_product, Nat.cast_mul]
  have hcj0 : (0 : ℝ) ≤ (Finset.Icc jLo jHi).card := Nat.cast_nonneg _
  have hmul := mul_le_mul hcard_i hcard_j hcj0 (by positivity)
  linarith

/-! ### 2. Section 10.1: Damage Sets, Islands, and the Damage Map (Defs 10.2–10.3) -/

/-- Constant `γ = 5` (Definition 10.3, eq. (10.1)). -/
def gamma : ℝ := 5

/-- Constant `β = 2γ + 5 = 15` (Definition 10.3, eq. (10.1)). -/
def beta : ℝ := 2 * gamma + 5

/-- Manuscript's literal restoration multiplier `γ + 2 = 7` (Condition 10.4), shown below
to be too narrow by a factor of 2 (`erratum_10_5_window_too_narrow`). -/
def alphaW_paper : ℝ := gamma + 2

/-- Repaired restoration window multiplier `2γ + 3 = 13`, compatible with Gács's
exact `γ = 5` and `β = 2γ + 5 = 15` (`α_W + 1 = 14 < 15 = β`). -/
def alphaW : ℝ := 2 * gamma + 3

/-- Inner capture window multiplier `2γ + 2 = 12` used in Lemma 10.5 so that all
enlarged tiles `U'(p)` stay strictly inside `W = c + alphaW * V*`. -/
def alphaIn : ℝ := 2 * gamma + 2

/-- Explicit universal damage probability constant `c_Dam = (α_in + 2)^4 = 14^4 = 38416`
for Lemma 10.5 (eq. (10.3)). -/
def cDam : ℝ := (alphaIn + 2) ^ 4

theorem cDam_ge_one : 1 ≤ cDam := by
  norm_num [cDam, alphaIn, gamma]

/-- Space-time damage set `Damage(η) = {(x, t) : η(x, t) ∈ Bad}` embedded in `ℝ × ℝ`
(Definition 10.2). -/
def damageSet {S : Type*} (Bad : Set S) (η : History 0 S) : Set (ℝ × ℝ) :=
  { p | ∃ x : ℤ, p.1 = (x : ℝ) ∧ η x p.2 ∈ Bad }

/-- Spatial damage set of a configuration `ξ` (Definition 10.2). -/
def configDamage {S : Type*} (Bad : Set S) (ξ : Config 0 S) : Set ℤ :=
  { x | ξ x ∈ Bad }

/-- A site `x` is *damage-free* on time interval `I` if `η(x, t) ∉ Bad` for all `t ∈ I`
(Definition 10.2). -/
def DamageFreeOn {S : Type*} (Bad : Set S) (η : History 0 S) (x : ℤ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, η x t ∉ Bad

/-- Two space-time points `p₁, p₂` are *too close* if they are contained in a single
translate of `βV` (Definition 10.3). -/
def TooClose (β B T : ℝ) (p₁ p₂ : ℝ × ℝ) : Prop :=
  ∃ c : ℝ × ℝ,
    p₁ ∈ (STRect.centered β B T c).toSet ∧ p₂ ∈ (STRect.centered β B T c).toSet

theorem tooClose_iff (β B T : ℝ) (p₁ p₂ : ℝ × ℝ) :
    TooClose β B T p₁ p₂ ↔ |p₁.1 - p₂.1| < β * B ∧ |p₁.2 - p₂.2| < β * T := by
  constructor
  · rintro ⟨c, hp1, hp2⟩
    rw [STRect.mem_centered] at hp1 hp2
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hx, ht⟩
    rw [abs_lt] at hx ht
    refine ⟨(min p₁.1 p₂.1 + β * B / 2, max p₁.2 p₂.2 - β * T / 2), ?_, ?_⟩
    · rw [STRect.mem_centered]
      refine ⟨⟨by linarith [min_le_left p₁.1 p₂.1], ?_⟩, ⟨?_, by linarith [le_max_left p₁.2 p₂.2]⟩⟩
      · rcases le_total p₁.1 p₂.1 with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · rcases le_total p₁.2 p₂.2 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
    · rw [STRect.mem_centered]
      refine ⟨⟨by linarith [min_le_right p₁.1 p₂.1], ?_⟩, ⟨?_, by linarith [le_max_right p₁.2 p₂.2]⟩⟩
      · rcases le_total p₁.1 p₂.1 with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · rcases le_total p₁.2 p₂.2 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith

/-- Two sets `A₁, A₂` are *too far* if no translate of `γV*` intersects both
(Definition 10.3). -/
def TooFar (γ Bstar Tstar : ℝ) (A₁ A₂ : Set (ℝ × ℝ)) : Prop :=
  ∀ c : ℝ × ℝ,
    ¬ ((∃ p ∈ A₁, p ∈ (STRect.centered γ Bstar Tstar c).toSet) ∧
       (∃ q ∈ A₂, q ∈ (STRect.centered γ Bstar Tstar c).toSet))

theorem tooFar_iff (γ Bstar Tstar : ℝ) (A₁ A₂ : Set (ℝ × ℝ)) :
    TooFar γ Bstar Tstar A₁ A₂ ↔
      ∀ p ∈ A₁, ∀ q ∈ A₂, γ * Bstar ≤ |p.1 - q.1| ∨ γ * Tstar ≤ |p.2 - q.2| := by
  constructor
  · intro h p hp q hq
    by_contra hlt
    push Not at hlt
    have htc : TooClose γ Bstar Tstar p q := (tooClose_iff γ Bstar Tstar p q).mpr hlt
    rcases htc with ⟨c, hpc, hqc⟩
    exact h c ⟨⟨p, hp, hpc⟩, ⟨q, hq, hqc⟩⟩
  · rintro h c ⟨⟨p, hp, hpc⟩, ⟨q, hq, hqc⟩⟩
    have htc : TooClose γ Bstar Tstar p q := ⟨c, hpc, hqc⟩
    have ⟨hx, ht⟩ := (tooClose_iff γ Bstar Tstar p q).mp htc
    rcases h p hp q hq with h1 | h2 <;> linarith

/-- A subset `A ⊆ D` is an *island* if `A` is covered by a translate of `βV` and is too far
from `D \ A` (Definition 10.3). -/
def IsIsland (γ β B T Bstar Tstar : ℝ) (D A : Set (ℝ × ℝ)) : Prop :=
  A ⊆ D ∧
  (∃ c : ℝ × ℝ, A ⊆ (STRect.centered β B T c).toSet) ∧
  TooFar γ Bstar Tstar A (D \ A)

/-- The *damage map* `Damage(η*)` removes all islands from `D = Damage(η)`
(Definition 10.3). -/
def damageMap (γ β B T Bstar Tstar : ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  { p ∈ D | ∀ A, IsIsland γ β B T Bstar Tstar D A → p ∉ A }

theorem damageMap_subset (γ β B T Bstar Tstar : ℝ) (D : Set (ℝ × ℝ)) :
    damageMap γ β B T Bstar Tstar D ⊆ D :=
  fun _ hp => hp.1

theorem not_mem_damageMap_of_isIsland {γ β B T Bstar Tstar : ℝ} {D A : Set (ℝ × ℝ)}
    (hIsl : IsIsland γ β B T Bstar Tstar D A) {p : ℝ × ℝ} (hp : p ∈ A) :
    p ∉ damageMap γ β B T Bstar Tstar D :=
  fun hmem => hmem.2 A hIsl hp

/-! ### 3. Machine-Verified Errata in Section 10 (`0003117v2`) -/

/-- **Erratum (Section 10, Condition 10.4 & Lemma 10.5):**
With Gács's literal restoration window `W = (x, t) + (γ + 2)V* = 7 V*` (missing a factor of 2
because `V* = [-B*/2, B*/2) × (-T^•*/2, T^•*/2]` has half-width `B*/2`), even when
`B*/B = T^•*/T^• = 1000`, `Damage*` can intersect `V*` while `Damage ∩ W` is a single point
(hence covered by a single copy of `βV`), falsifying the first claim in Lemma 10.5's proof. -/
theorem erratum_10_5_window_too_narrow :
    let D : Set (ℝ × ℝ) := {(0, 0), (3600, 0)}
    let Dstar := damageMap gamma beta 1 1 1000 1000 D
    ((0, 0) ∈ Dstar ∩ (STRect.centered 1 1000 1000 (0, 0)).toSet) ∧
    (∃ c : ℝ × ℝ, D ∩ (STRect.centered alphaW_paper 1000 1000 (0, 0)).toSet ⊆
      (STRect.centered beta 1 1 c).toSet) := by
  dsimp only
  constructor
  · constructor
    · refine ⟨by simp, ?_⟩
      intro A ⟨_, ⟨c, hAc⟩, hTF⟩ h0A
      have h3600_not : (3600, 0) ∉ A := by
        intro h3600A
        have htc : TooClose beta 1 1 (0, 0) (3600, 0) := ⟨c, hAc h0A, hAc h3600A⟩
        have hlt := ((tooClose_iff beta 1 1 _ _).mp htc).1
        norm_num [beta, gamma] at hlt
      have h3600_diff : (3600, 0) ∈ ({(0, 0), (3600, 0)} : Set (ℝ × ℝ)) \ A :=
        ⟨by simp, h3600_not⟩
      have hfar := (tooFar_iff gamma 1000 1000 _ _).mp hTF
        (0, 0) h0A (3600, 0) h3600_diff
      norm_num [gamma] at hfar
    · rw [STRect.mem_centered]; norm_num
  · refine ⟨(0, 0), ?_⟩
    intro p ⟨hpD, hpW⟩
    rw [STRect.mem_centered] at hpW ⊢
    rcases hpD with rfl | rfl
    · norm_num [beta, gamma]
    · norm_num [alphaW_paper, gamma] at hpW

/-- **Erratum (Section 10, Lemma 10.5):**
Lemma 10.5 assumes only `B* ≥ B, T^•* ≥ T^•`. When `B* = B = 1, T^•* = T^• = 1`, even with
the repaired window `W = (2γ + 3)V* = 13 V*`, `Damage*` can intersect `V*` while EVERY pair
of damage points in `W` is too close (`< 15 = β`), so no disjoint pair of `M`-windows exists. -/
theorem erratum_10_5_no_scale_separation :
    let D : Set (ℝ × ℝ) := { p | ∃ k : ℤ, p = (4 * (k : ℝ), 0) }
    let Dstar := damageMap gamma beta 1 1 1 1 D
    ((0, 0) ∈ Dstar ∩ (STRect.centered 1 1 1 (0, 0)).toSet) ∧
    (∀ p₁ ∈ D ∩ (STRect.centered alphaW 1 1 (0, 0)).toSet,
     ∀ p₂ ∈ D ∩ (STRect.centered alphaW 1 1 (0, 0)).toSet,
     TooClose beta 1 1 p₁ p₂) := by
  dsimp only
  constructor
  · constructor
    · refine ⟨⟨0, by simp⟩, ?_⟩
      intro A ⟨_, ⟨c, hAc⟩, hTF⟩ h0A
      let S : Set ℤ := { k : ℤ | (4 * (k : ℝ), 0) ∈ A }
      have h0S : (0 : ℤ) ∈ S := by simpa [S] using h0A
      have hbdd : ∃ M : ℤ, ∀ k ∈ S, k ≤ M := by
        refine ⟨⌈(c.1 + beta * 1 / 2) / 4⌉, ?_⟩
        intro k hk
        have hmem := hAc hk
        rw [STRect.mem_centered] at hmem
        have h4 : (k : ℝ) ≤ (c.1 + beta * 1 / 2) / 4 := by linarith [hmem.1.2]
        have hle : (k : ℝ) ≤ (⌈(c.1 + beta * 1 / 2) / 4⌉ : ℝ) := h4.trans (Int.le_ceil _)
        exact_mod_cast hle
      obtain ⟨kmax, hkmax_mem, hkmax_top⟩ := Int.exists_greatest_of_bdd hbdd ⟨0, h0S⟩
      have hnext_not : (4 * ((kmax + 1 : ℤ) : ℝ), 0) ∉ A := by
        intro hmem
        have hle : kmax + 1 ≤ kmax := hkmax_top (kmax + 1) hmem
        omega
      have hnext_diff : (4 * ((kmax + 1 : ℤ) : ℝ), 0) ∈
          { p : ℝ × ℝ | ∃ k : ℤ, p = (4 * (k : ℝ), 0) } \ A :=
        ⟨⟨kmax + 1, rfl⟩, hnext_not⟩
      have hfar := (tooFar_iff gamma 1 1 _ _).mp hTF
        (4 * (kmax : ℝ), 0) hkmax_mem (4 * ((kmax + 1 : ℤ) : ℝ), 0) hnext_diff
      push_cast at hfar
      have hsub : |4 * (kmax : ℝ) - 4 * ((kmax : ℝ) + 1)| = 4 := by
        rw [show 4 * (kmax : ℝ) - 4 * ((kmax : ℝ) + 1) = -4 by ring,
            abs_neg, abs_of_pos (by norm_num)]
      norm_num [gamma, hsub] at hfar
    · rw [STRect.mem_centered]; norm_num
  · intro p₁ hp1 p₂ hp2
    rw [tooClose_iff]
    have h1 := hp1.2; have h2 := hp2.2
    rw [STRect.mem_centered] at h1 h2
    exact ⟨abs_lt.mpr ⟨by norm_num [alphaW, beta, gamma] at *; linarith,
                       by norm_num [alphaW, beta, gamma] at *; linarith⟩,
           abs_lt.mpr ⟨by norm_num [alphaW, beta, gamma] at *; linarith,
                       by norm_num [alphaW, beta, gamma] at *; linarith⟩⟩

/-! ### 4. Condition 10.4 (Restoration Property) & Full Proof of Lemma 10.5 -/

/-- Continuous-time past σ-algebra `A_{< u}` generated by all site states at times
`0 ≤ t < u` (Definition 2.12 & Definition 7.2). -/
@[instance_reducible]
def pastSigmaLT {S : Type*} (H : RandomHistory 0 S) (u : ℝ) : MeasurableSpace H.Ω :=
  MeasurableSpace.generateFrom
    { E : Set H.Ω | ∃ (x : ℤ) (t : ℝ) (s : S), 0 ≤ t ∧ t < u ∧ E = { ω | H.η ω x t = s } }

/-- Event that damage set `D` intersects the middle rectangle `c + V(B, T)`
(Condition 10.4). -/
def RestorEvent (B T : ℝ) (D : Set (ℝ × ℝ)) (c : ℝ × ℝ) : Prop :=
  (D ∩ (STRect.centered 1 B T c).toSet).Nonempty

open Classical in
/-- `{0, 1}`-valued Restoration event indicator `g(α(restor), c + α_W V, η)`
(Condition 10.4, eq. (7.3)). -/
noncomputable def gRestor (B T : ℝ) (D : Set (ℝ × ℝ)) (c : ℝ × ℝ) : ℝ :=
  if RestorEvent B T D c then 1 else 0

/-- **Condition 10.4 (Restoration Property)** with window multiplier `α_W` and bound `ε`:
for every `u ≥ 0`, every finite family of pairwise disjoint restoration windows
`c_i + α_W V(B, T)` lying above time `u`, and every past event `E ∈ A_{< u}`, the joint
probability of damage in all their middle rectangles `c_i + V(B, T)` conditioned on `E`
is at most `ε^n` (Definition 7.2, eq. (7.7) + Condition 10.4). -/
def HasRestorationProperty (α_W B T ε : ℝ) {S : Type*} (Bad : Set S)
    (H : RandomHistory 0 S) : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
  ∀ (n : ℕ) (c : Fin n → ℝ × ℝ),
    (∀ i j : Fin n, i ≠ j →
      Disjoint (STRect.centered α_W B T (c i)).toSet (STRect.centered α_W B T (c j)).toSet) →
    (∀ i : Fin n, u ≤ (STRect.centered α_W B T (c i)).tLo) →
    ∀ (E : Set H.Ω), @MeasurableSet H.Ω (pastSigmaLT H u) E →
    (H.μ (E ∩ ⋂ i : Fin n, { ω | RestorEvent B T (damageSet Bad (H.η ω)) (c i) })).toReal ≤
      (H.μ E).toReal * ε ^ n

/-- **Geometric Claim A (Island exclusion inside `W_in`):**
If `damageMap(D)` intersects `W' = c + V*`, then `D ∩ (c + α_in V*)` cannot be covered by
any single translate of `βV`. Hence whenever `α_W + 1 < β`, there exist two damage points
`p₁, p₂ ∈ D ∩ (c + α_in V*)` separated by at least `(α_W + 1) B` in space or `(α_W + 1) T`
in time. -/
theorem exists_separated_pair_in_inner {γ β α_W α_in B T Bstar Tstar : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hB : 0 < B) (hT : 0 < T)
    (hBstar : 0 < Bstar) (hTstar : 0 < Tstar)
    (hGap : α_W + 1 < β)
    (hSepX : β * B ≤ ((α_in - 1) / 2 - γ) * Bstar)
    (hSepT : β * T ≤ ((α_in - 1) / 2 - γ) * Tstar)
    {D : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    (hHit : RestorEvent Bstar Tstar (damageMap γ β B T Bstar Tstar D) c) :
    ∃ p₁ ∈ D ∩ (STRect.centered α_in Bstar Tstar c).toSet,
    ∃ p₂ ∈ D ∩ (STRect.centered α_in Bstar Tstar c).toSet,
      (α_W + 1) * B ≤ |p₁.1 - p₂.1| ∨ (α_W + 1) * T ≤ |p₁.2 - p₂.2| := by
  have hα_gt_1 : 1 < α_in := by
    have : (0 : ℝ) < ((α_in - 1) / 2 - γ) * Bstar := lt_of_lt_of_le (mul_pos hβ hB) hSepX
    have hpos : 0 < (α_in - 1) / 2 - γ := by nlinarith
    linarith
  rcases hHit with ⟨p₀, hp₀_dm, hp₀_W'⟩
  set W_in := (STRect.centered α_in Bstar Tstar c).toSet
  set A := D ∩ W_in
  have hp₀_A : p₀ ∈ A := by
    refine ⟨hp₀_dm.1, ?_⟩
    rw [STRect.mem_centered] at hp₀_W' ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hnot_cov : ∀ c' : ℝ × ℝ, ¬ (A ⊆ (STRect.centered β B T c').toSet) := by
    intro c' hcov
    have hIsl : IsIsland γ β B T Bstar Tstar D A := by
      refine ⟨Set.inter_subset_left, ⟨c', hcov⟩, ?_⟩
      rw [tooFar_iff]
      intro q hq r hr
      have hr_notW : r ∉ W_in := fun h => hr.2 ⟨hr.1, h⟩
      have hqp0 : TooClose β B T q p₀ := ⟨c', hcov hq, hcov hp₀_A⟩
      have ⟨hqx, hqt⟩ := (tooClose_iff β B T q p₀).mp hqp0
      rw [STRect.mem_centered] at hp₀_W'
      have hq_cx : |q.1 - c.1| < β * B + Bstar / 2 := by
        rw [abs_lt] at hqx ⊢; constructor <;> linarith
      have hq_ct : |q.2 - c.2| < β * T + Tstar / 2 := by
        rw [abs_lt] at hqt ⊢; constructor <;> linarith
      rw [STRect.mem_centered] at hr_notW
      by_cases hrx : ¬ (c.1 - α_in * Bstar / 2 ≤ r.1 ∧ r.1 < c.1 + α_in * Bstar / 2)
      · left
        have hrc : α_in * Bstar / 2 ≤ |r.1 - c.1| := by
          rw [not_and_or, not_le, not_lt] at hrx
          rcases hrx with h | h
          · rw [abs_of_neg (by nlinarith)]; linarith
          · rw [abs_of_nonneg (by nlinarith)]; linarith
        have htri : |r.1 - c.1| ≤ |q.1 - r.1| + |q.1 - c.1| := by
          have := abs_sub_le r.1 q.1 c.1
          rwa [abs_sub_comm r.1 q.1] at this
        linarith
      · right
        push Not at hrx
        have hrt : ¬ (c.2 - α_in * Tstar / 2 < r.2 ∧ r.2 ≤ c.2 + α_in * Tstar / 2) :=
          fun h => hr_notW ⟨hrx, h⟩
        have hrc : α_in * Tstar / 2 ≤ |r.2 - c.2| := by
          rw [not_and_or, not_lt, not_le] at hrt
          rcases hrt with h | h
          · rw [abs_of_nonpos (by nlinarith)]; linarith
          · rw [abs_of_pos (by nlinarith)]; linarith
        have htri : |r.2 - c.2| ≤ |q.2 - r.2| + |q.2 - c.2| := by
          have := abs_sub_le r.2 q.2 c.2
          rwa [abs_sub_comm r.2 q.2] at this
        linarith
    exact hp₀_dm.2 A hIsl hp₀_A
  by_contra hall
  push Not at hall
  set Xs : Set ℝ := Prod.fst '' A
  set Ts : Set ℝ := Prod.snd '' A
  have hXs_ne : Xs.Nonempty := ⟨p₀.1, p₀, hp₀_A, rfl⟩
  have hTs_ne : Ts.Nonempty := ⟨p₀.2, p₀, hp₀_A, rfl⟩
  have hXs_bddB : BddBelow Xs := by
    refine ⟨p₀.1 - (α_W + 1) * B, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hx := (abs_lt.mp (hall q hq p₀ hp₀_A).1).1
    linarith
  have hXs_bddA : BddAbove Xs := by
    refine ⟨p₀.1 + (α_W + 1) * B, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hx := (abs_lt.mp (hall q hq p₀ hp₀_A).1).2
    linarith
  have hTs_bddB : BddBelow Ts := by
    refine ⟨p₀.2 - (α_W + 1) * T, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have ht := (abs_lt.mp (hall q hq p₀ hp₀_A).2).1
    linarith
  have hTs_bddA : BddAbove Ts := by
    refine ⟨p₀.2 + (α_W + 1) * T, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have ht := (abs_lt.mp (hall q hq p₀ hp₀_A).2).2
    linarith
  set xInf := sInf Xs
  set xSup := sSup Xs
  set tInf := sInf Ts
  set tSup := sSup Ts
  have hx_diam : xSup - xInf ≤ (α_W + 1) * B := by
    have hsup : xSup ≤ xInf + (α_W + 1) * B := by
      apply csSup_le hXs_ne
      rintro _ ⟨q, hq, rfl⟩
      have hinf : q.1 - (α_W + 1) * B ≤ xInf := by
        apply le_csInf hXs_ne
        rintro _ ⟨r, hr, rfl⟩
        have hx := (abs_lt.mp (hall q hq r hr).1).2
        linarith
      linarith
    linarith
  have ht_diam : tSup - tInf ≤ (α_W + 1) * T := by
    have hsup : tSup ≤ tInf + (α_W + 1) * T := by
      apply csSup_le hTs_ne
      rintro _ ⟨q, hq, rfl⟩
      have hinf : q.2 - (α_W + 1) * T ≤ tInf := by
        apply le_csInf hTs_ne
        rintro _ ⟨r, hr, rfl⟩
        have ht := (abs_lt.mp (hall q hq r hr).2).2
        linarith
      linarith
    linarith
  apply hnot_cov (xInf + (α_W + 1) * B / 2, tInf + (α_W + 1) * T / 2)
  intro q hq
  rw [STRect.mem_centered]
  have hq1_lo : xInf ≤ q.1 := csInf_le hXs_bddB ⟨q, hq, rfl⟩
  have hq1_hi : q.1 ≤ xSup := le_csSup hXs_bddA ⟨q, hq, rfl⟩
  have hq2_lo : tInf ≤ q.2 := csInf_le hTs_bddB ⟨q, hq, rfl⟩
  have hq2_hi : q.2 ≤ tSup := le_csSup hTs_bddA ⟨q, hq, rfl⟩
  have hδx : (α_W + 1) * B < β * B := mul_lt_mul_of_pos_right hGap hB
  have hδt : (α_W + 1) * T < β * T := mul_lt_mul_of_pos_right hGap hT
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Geometric Claim B (Disjointness of enlarged tiles `U'(p₁)` and `U'(p₂)`):**
If `p₁, p₂` are separated by at least `(α_W + 1) B` in space or `(α_W + 1) T` in time,
then their enlarged grid tiles `U'(p₁) = center(U(p₁)) + α_W V` and
`U'(p₂) = center(U(p₂)) + α_W V` are disjoint. -/
theorem disjoint_enlarged_of_separated {α_W B T : ℝ}
    (hB : 0 < B) (hT : 0 < T) {p₁ p₂ : ℝ × ℝ}
    (hSep : (α_W + 1) * B ≤ |p₁.1 - p₂.1| ∨ (α_W + 1) * T ≤ |p₁.2 - p₂.2|) :
    Disjoint (STRect.centered α_W B T (gridCenter B T (gridIndex B T p₁))).toSet
             (STRect.centered α_W B T (gridCenter B T (gridIndex B T p₂))).toSet := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hp1 := mem_gridCell_self hB hT p₁
  have hp2 := mem_gridCell_self hB hT p₂
  rw [gridCell, STRect.mem_centered] at hp1 hp2
  rw [STRect.mem_centered] at hz1 hz2
  rcases hSep with hx | ht
  · have hlt : |p₁.1 - p₂.1| < (α_W + 1) * B := by
      rw [abs_lt]; constructor <;>
        linarith [hp1.1.1, hp1.1.2, hp2.1.1, hp2.1.2, hz1.1.1, hz1.1.2, hz2.1.1, hz2.1.2]
    linarith
  · have hlt : |p₁.2 - p₂.2| < (α_W + 1) * T := by
      rw [abs_lt]; constructor <;>
        linarith [hp1.2.1, hp1.2.2, hp2.2.1, hp2.2.2, hz1.2.1, hz1.2.2, hz2.2.1, hz2.2.2]
    linarith

/-- **Geometric Claim C (Containment `U'(p) ⊆ W`):**
If `p ∈ W_in = c + α_in V*` and `(α_W + 1) B ≤ (α_W - α_in) B*`,
`(α_W + 1) T ≤ (α_W - α_in) T*`, then `U'(p) = center(U(p)) + α_W V ⊆ W = c + α_W V*`. -/
theorem enlarged_subset_outer {α_W α_in B T Bstar Tstar : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    (hContX : (α_W + 1) * B ≤ (α_W - α_in) * Bstar)
    (hContT : (α_W + 1) * T ≤ (α_W - α_in) * Tstar)
    {c p : ℝ × ℝ}
    (hp : p ∈ (STRect.centered α_in Bstar Tstar c).toSet) :
    (STRect.centered α_W B T (gridCenter B T (gridIndex B T p))).toSet ⊆
      (STRect.centered α_W Bstar Tstar c).toSet := by
  have hp_cell := mem_gridCell_self hB hT p
  rw [gridCell, STRect.mem_centered] at hp_cell
  rw [STRect.mem_centered] at hp
  apply STRect.subset_of_bounds <;> simp only [STRect.centered_xLo, STRect.centered_xHi,
    STRect.centered_tLo, STRect.centered_tHi] <;> linarith

section DisjointPairs
open Classical

/-- Finite set `E(c)` of ordered pairs `(g₁, g₂)` of grid indices inside `gridCover` whose
enlarged restoration windows `U'(g₁), U'(g₂)` are disjoint and both contained in
`W = c + α_W V*` (Lemma 10.5 & Definition 7.13). -/
noncomputable def disjointPairs (α_W α_in B T Bstar Tstar : ℝ) (c : ℝ × ℝ) :
    Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let cover := gridCover α_in B T Bstar Tstar c
  (cover ×ˢ cover).filter fun e =>
    Disjoint (STRect.centered α_W B T (gridCenter B T e.1)).toSet
             (STRect.centered α_W B T (gridCenter B T e.2)).toSet ∧
    (STRect.centered α_W B T (gridCenter B T e.1)).toSet ⊆
      (STRect.centered α_W Bstar Tstar c).toSet ∧
    (STRect.centered α_W B T (gridCenter B T e.2)).toSet ⊆
      (STRect.centered α_W Bstar Tstar c).toSet

theorem mem_disjointPairs {α_W α_in B T Bstar Tstar : ℝ} {c : ℝ × ℝ}
    {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ disjointPairs α_W α_in B T Bstar Tstar c ↔
      e.1 ∈ gridCover α_in B T Bstar Tstar c ∧
      e.2 ∈ gridCover α_in B T Bstar Tstar c ∧
      Disjoint (STRect.centered α_W B T (gridCenter B T e.1)).toSet
               (STRect.centered α_W B T (gridCenter B T e.2)).toSet ∧
      (STRect.centered α_W B T (gridCenter B T e.1)).toSet ⊆
        (STRect.centered α_W Bstar Tstar c).toSet ∧
      (STRect.centered α_W B T (gridCenter B T e.2)).toSet ⊆
        (STRect.centered α_W Bstar Tstar c).toSet := by
  simp only [disjointPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem card_disjointPairs_le {α_W α_in B T Bstar Tstar : ℝ}
    (hα : 0 < α_in) (hB : 0 < B) (hT : 0 < T)
    (hBle : B ≤ Bstar) (hTle : T ≤ Tstar) (c : ℝ × ℝ) :
    ((disjointPairs α_W α_in B T Bstar Tstar c).card : ℝ) ≤
      (α_in + 2) ^ 4 * ((Bstar / B) * (Tstar / T)) ^ 2 := by
  have hfilt : (disjointPairs α_W α_in B T Bstar Tstar c).card ≤
      (gridCover α_in B T Bstar Tstar c ×ˢ gridCover α_in B T Bstar Tstar c).card :=
    Finset.card_filter_le _ _
  have hcast : ((disjointPairs α_W α_in B T Bstar Tstar c).card : ℝ) ≤
      ((gridCover α_in B T Bstar Tstar c).card : ℝ) ^ 2 := by
    have : ((disjointPairs α_W α_in B T Bstar Tstar c).card : ℝ) ≤
        ((gridCover α_in B T Bstar Tstar c ×ˢ gridCover α_in B T Bstar Tstar c).card : ℝ) := by
      exact_mod_cast hfilt
    rw [Finset.card_product, Nat.cast_mul, ← sq] at this
    exact this
  have hcov := card_gridCover_le hα hB hT hBle hTle c
  have h0 : (0 : ℝ) ≤ (gridCover α_in B T Bstar Tstar c).card := Nat.cast_nonneg _
  have hsq : ((gridCover α_in B T Bstar Tstar c).card : ℝ) ^ 2 ≤
      ((α_in + 2) ^ 2 * (Bstar / B) * (Tstar / T)) ^ 2 :=
    pow_le_pow_left₀ h0 hcov 2
  calc ((disjointPairs α_W α_in B T Bstar Tstar c).card : ℝ)
      ≤ ((gridCover α_in B T Bstar Tstar c).card : ℝ) ^ 2 := hcast
    _ ≤ ((α_in + 2) ^ 2 * (Bstar / B) * (Tstar / T)) ^ 2 := hsq
    _ = (α_in + 2) ^ 4 * ((Bstar / B) * (Tstar / T)) ^ 2 := by ring

end DisjointPairs

/-- **Lemma 10.5 (Part 1 — Deterministic Canonical Simulation Inequalities, eq. (7.13)):**
With Gács's `γ = 5`, `β = 2γ + 5 = 15`, repaired restoration window `α_W = 2γ + 3 = 13`,
inner capture window `α_in = 2γ + 2 = 12`, and scale separation `2β B ≤ B*`, `2β T ≤ T*`:
for every center `c` and every damage set `D`, letting `E = disjointPairs alphaW alphaIn B T Bstar Tstar c`:
1. Every `(g₁, g₂) ∈ E` yields two disjoint `M`-restoration windows contained in `c + α_W V*`;
2. `gRestor B* T* (damageMap D) c ≤ ∑ e ∈ E, gRestor B T D (gridCenter B T e.1) * gRestor B T D (gridCenter B T e.2)`;
3. If `ε* ≥ cDam * ((B*/B) * (T*/T) * ε)^2`, then `∑ e ∈ E, ε * ε ≤ ε*`. -/
theorem lemma_10_5_canonical_sim {B T Bstar Tstar ε εstar : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    (hScaleX : 2 * beta * B ≤ Bstar) (hScaleT : 2 * beta * T ≤ Tstar)
    (hEps : cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2 ≤ εstar)
    (D : Set (ℝ × ℝ)) (c : ℝ × ℝ) :
    let E := disjointPairs alphaW alphaIn B T Bstar Tstar c
    (∀ e ∈ E,
      Disjoint (STRect.centered alphaW B T (gridCenter B T e.1)).toSet
               (STRect.centered alphaW B T (gridCenter B T e.2)).toSet ∧
      (STRect.centered alphaW B T (gridCenter B T e.1)).toSet ⊆
        (STRect.centered alphaW Bstar Tstar c).toSet ∧
      (STRect.centered alphaW B T (gridCenter B T e.2)).toSet ⊆
        (STRect.centered alphaW Bstar Tstar c).toSet) ∧
    (gRestor Bstar Tstar (damageMap gamma beta B T Bstar Tstar D) c ≤
      ∑ e ∈ E, gRestor B T D (gridCenter B T e.1) * gRestor B T D (gridCenter B T e.2)) ∧
    (∑ _e ∈ E, ε * ε ≤ εstar) := by
  have hBstar : 0 < Bstar := by norm_num [beta, gamma] at hScaleX; linarith
  have hTstar : 0 < Tstar := by norm_num [beta, gamma] at hScaleT; linarith
  have hBle : B ≤ Bstar := by norm_num [beta, gamma] at hScaleX; linarith
  have hTle : T ≤ Tstar := by norm_num [beta, gamma] at hScaleT; linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hm := mem_disjointPairs.mp he
    exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  · by_cases hHit : RestorEvent Bstar Tstar (damageMap gamma beta B T Bstar Tstar D) c
    · have hSepX : beta * B ≤ ((alphaIn - 1) / 2 - gamma) * Bstar := by
        norm_num [beta, alphaIn, gamma] at hScaleX ⊢; linarith
      have hSepT : beta * T ≤ ((alphaIn - 1) / 2 - gamma) * Tstar := by
        norm_num [beta, alphaIn, gamma] at hScaleT ⊢; linarith
      have hContX : (alphaW + 1) * B ≤ (alphaW - alphaIn) * Bstar := by
        norm_num [beta, alphaW, alphaIn, gamma] at hScaleX ⊢; linarith
      have hContT : (alphaW + 1) * T ≤ (alphaW - alphaIn) * Tstar := by
        norm_num [beta, alphaW, alphaIn, gamma] at hScaleT ⊢; linarith
      obtain ⟨p₁, hp₁, p₂, hp₂, hSep⟩ := exists_separated_pair_in_inner (α_W := alphaW)
        (by norm_num [gamma]) (by norm_num [beta, gamma]) hB hT hBstar hTstar
        (by norm_num [alphaW, beta, gamma]) hSepX hSepT hHit
      set g₁ := gridIndex B T p₁
      set g₂ := gridIndex B T p₂
      have he_mem : (g₁, g₂) ∈ disjointPairs alphaW alphaIn B T Bstar Tstar c := by
        rw [mem_disjointPairs]
        exact ⟨gridIndex_mem_gridCover hB hT hp₁.2, gridIndex_mem_gridCover hB hT hp₂.2,
               disjoint_enlarged_of_separated hB hT hSep,
               enlarged_subset_outer hB hT hContX hContT hp₁.2,
               enlarged_subset_outer hB hT hContX hContT hp₂.2⟩
      have hterm1 : gRestor B T D (gridCenter B T g₁) = 1 := by
        have hR1 : RestorEvent B T D (gridCenter B T g₁) :=
          ⟨p₁, hp₁.1, mem_gridCell_self hB hT p₁⟩
        simp [gRestor, hR1]
      have hterm2 : gRestor B T D (gridCenter B T g₂) = 1 := by
        have hR2 : RestorEvent B T D (gridCenter B T g₂) :=
          ⟨p₂, hp₂.1, mem_gridCell_self hB hT p₂⟩
        simp [gRestor, hR2]
      have hnonneg : ∀ e ∈ disjointPairs alphaW alphaIn B T Bstar Tstar c,
          0 ≤ gRestor B T D (gridCenter B T e.1) * gRestor B T D (gridCenter B T e.2) := by
        intro e _
        unfold gRestor
        split_ifs <;> norm_num
      have hle := Finset.single_le_sum hnonneg he_mem
      rw [show gRestor Bstar Tstar (damageMap gamma beta B T Bstar Tstar D) c = 1 by
        simp [gRestor, hHit]]
      simpa [hterm1, hterm2] using hle
    · rw [show gRestor Bstar Tstar (damageMap gamma beta B T Bstar Tstar D) c = 0 by
        simp [gRestor, hHit]]
      apply Finset.sum_nonneg
      intro e _
      unfold gRestor
      split_ifs <;> norm_num
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_disjointPairs_le (α_W := alphaW) (α_in := alphaIn)
      (by norm_num [alphaIn, gamma]) hB hT hBle hTle c
    have hε2 : 0 ≤ ε * ε := mul_self_nonneg ε
    calc ((disjointPairs alphaW alphaIn B T Bstar Tstar c).card : ℝ) * (ε * ε)
        ≤ ((alphaIn + 2) ^ 4 * ((Bstar / B) * (Tstar / T)) ^ 2) * (ε * ε) :=
          mul_le_mul_of_nonneg_right hcard hε2
      _ = cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2 := by unfold cDam; ring
      _ ≤ εstar := hEps

/-- A deterministic history map `Φ_star : History 0 S → History 0 Sstar` is *adapted* to
a random history `H` if its past σ-algebra `A^*_{< u}` is contained in `A_{< u}` for all `u`
(non-anticipating / causal simulation). -/
def IsAdapted {S Sstar : Type*} (Φ_star : History 0 S → History 0 Sstar)
    (H : RandomHistory 0 S) : Prop :=
  ∀ u : ℝ,
    pastSigmaLT (⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ : RandomHistory 0 Sstar) u ≤
      pastSigmaLT H u

/-- **Lemma 10.5 (Part 2 — Full Multi-Window Disjoint Restoration Preservation):**
Let `H` be a random history satisfying the Restoration Property (Condition 10.4) with
parameters `(alphaW, B, T, ε)`, and let `Φ_star` be an adapted simulation map that assigns
damage according to the damage map of Definition 10.3. Whenever `2β B ≤ B*`, `2β T ≤ T*`,
`0 ≤ ε`, and
`ε* ≥ cDam * ((B*/B) * (T*/T) * ε)^2`,
the simulated history `H* = Φ*(H)` satisfies the full multi-window Restoration Property
with parameters `(alphaW, B*, T*, ε*)`. -/
theorem lemma_10_5_restoration_preservation {S Sstar : Type*}
    {B T Bstar Tstar ε εstar : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hε : 0 ≤ ε)
    (hScaleX : 2 * beta * B ≤ Bstar) (hScaleT : 2 * beta * T ≤ Tstar)
    (hEps : cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2 ≤ εstar)
    {Bad : Set S} {Badstar : Set Sstar}
    {H : RandomHistory 0 S}
    (hRestor : HasRestorationProperty alphaW B T ε Bad H)
    (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : IsAdapted Φ_star H)
    (hDamMap : ∀ η, damageSet Badstar (Φ_star η) =
      damageMap gamma beta B T Bstar Tstar (damageSet Bad η)) :
    HasRestorationProperty alphaW Bstar Tstar εstar Badstar
      ⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ := by
  have hBstar : 0 < Bstar := by norm_num [beta, gamma] at hScaleX; linarith
  have hTstar : 0 < Tstar := by norm_num [beta, gamma] at hScaleT; linarith
  have hBle : B ≤ Bstar := by norm_num [beta, gamma] at hScaleX; linarith
  have hTle : T ≤ Tstar := by norm_num [beta, gamma] at hScaleT; linarith
  intro u hu n c hDisj hTime A hA_meas
  have hA_meas' : @MeasurableSet H.Ω (pastSigmaLT H u) A := hAdapted u A hA_meas
  let E : Fin n → Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun l => disjointPairs alphaW alphaIn B T Bstar Tstar (c l)
  let Choices : Finset (∀ l : Fin n, (ℤ × ℤ) × (ℤ × ℤ)) := Fintype.piFinset E
  let target : Set H.Ω :=
    A ∩ ⋂ l : Fin n, { ω | RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) (c l) }
  let branch : (∀ l : Fin n, (ℤ × ℤ) × (ℤ × ℤ)) → Set H.Ω := fun f =>
    A ∩ ⋂ k : Fin (n * 2),
      { ω | RestorEvent B T (damageSet Bad (H.η ω))
          (gridCenter B T (let p := finProdFinEquiv.symm k; if p.2 = 0 then (f p.1).1 else (f p.1).2)) }
  have hsub : target ⊆ ⋃ f ∈ Choices, branch f := by
    intro ω ⟨hωA, hωInter⟩
    have hchoose : ∀ l : Fin n, ∃ e ∈ E l,
        RestorEvent B T (damageSet Bad (H.η ω)) (gridCenter B T e.1) ∧
        RestorEvent B T (damageSet Bad (H.η ω)) (gridCenter B T e.2) := by
      intro l
      have hl : RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) (c l) :=
        Set.mem_iInter.mp hωInter l
      rw [hDamMap (H.η ω)] at hl
      have hcan := (lemma_10_5_canonical_sim hB hT hScaleX hScaleT hEps
        (damageSet Bad (H.η ω)) (c l)).2.1
      rw [show gRestor Bstar Tstar (damageMap gamma beta B T Bstar Tstar (damageSet Bad (H.η ω))) (c l) = 1
        by simp [gRestor, hl]] at hcan
      by_contra hnone
      push Not at hnone
      have hzero : ∑ e ∈ E l,
          gRestor B T (damageSet Bad (H.η ω)) (gridCenter B T e.1) *
          gRestor B T (damageSet Bad (H.η ω)) (gridCenter B T e.2) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        by_cases h1 : RestorEvent B T (damageSet Bad (H.η ω)) (gridCenter B T e.1)
        · have h2 : ¬ RestorEvent B T (damageSet Bad (H.η ω)) (gridCenter B T e.2) := hnone e he h1
          simp [gRestor, h1, h2]
        · simp [gRestor, h1]
      linarith
    choose f hf_mem hf_ev using hchoose
    refine Set.mem_biUnion (Fintype.mem_piFinset.mpr hf_mem) ?_
    refine ⟨hωA, Set.mem_iInter.mpr fun k => ?_⟩
    set p := finProdFinEquiv.symm k
    dsimp only
    split_ifs
    · exact (hf_ev p.1).1
    · exact (hf_ev p.1).2
  have hbranch_bound : ∀ f ∈ Choices,
      (H.μ (branch f)).toReal ≤ (H.μ A).toReal * ε ^ (n * 2) := by
    intro f hf
    have hfE : ∀ l : Fin n, f l ∈ E l := Fintype.mem_piFinset.mp hf
    let cf : Fin (n * 2) → ℝ × ℝ := fun k =>
      gridCenter B T (let p := finProdFinEquiv.symm k; if p.2 = 0 then (f p.1).1 else (f p.1).2)
    have hcf_disj : ∀ k₁ k₂ : Fin (n * 2), k₁ ≠ k₂ →
        Disjoint (STRect.centered alphaW B T (cf k₁)).toSet
                 (STRect.centered alphaW B T (cf k₂)).toSet := by
      intro k₁ k₂ hne
      rcases hsymm1 : finProdFinEquiv.symm k₁ with ⟨l₁, b₁⟩
      rcases hsymm2 : finProdFinEquiv.symm k₂ with ⟨l₂, b₂⟩
      have hp_ne : (l₁, b₁) ≠ (l₂, b₂) :=
        fun h => hne (finProdFinEquiv.symm.injective (hsymm1.trans (h.trans hsymm2.symm)))
      have hspec1 := mem_disjointPairs.mp (hfE l₁)
      have hspec2 := mem_disjointPairs.mp (hfE l₂)
      by_cases hl : l₁ = l₂
      · subst hl
        have hb_ne : b₁ ≠ b₂ := fun hb => hp_ne (Prod.ext rfl hb)
        fin_cases b₁ <;> fin_cases b₂
        · exact absurd rfl hb_ne
        · dsimp only [cf]; rw [hsymm1, hsymm2]; simpa using hspec1.2.2.1
        · dsimp only [cf]; rw [hsymm1, hsymm2]; simpa using hspec1.2.2.1.symm
        · exact absurd rfl hb_ne
      · have hsub1 : (STRect.centered alphaW B T (cf k₁)).toSet ⊆
            (STRect.centered alphaW Bstar Tstar (c l₁)).toSet := by
          dsimp only [cf]
          rw [hsymm1]
          dsimp only
          split_ifs
          · exact hspec1.2.2.2.1
          · exact hspec1.2.2.2.2
        have hsub2 : (STRect.centered alphaW B T (cf k₂)).toSet ⊆
            (STRect.centered alphaW Bstar Tstar (c l₂)).toSet := by
          dsimp only [cf]
          rw [hsymm2]
          dsimp only
          split_ifs
          · exact hspec2.2.2.2.1
          · exact hspec2.2.2.2.2
        exact (hDisj l₁ l₂ hl).mono hsub1 hsub2
    have hcf_time : ∀ k : Fin (n * 2), u ≤ (STRect.centered alphaW B T (cf k)).tLo := by
      intro k
      set p := finProdFinEquiv.symm k
      have hspec := mem_disjointPairs.mp (hfE p.1)
      have hsubk : (STRect.centered alphaW B T (cf k)).toSet ⊆
          (STRect.centered alphaW Bstar Tstar (c p.1)).toSet := by
        dsimp only [cf, p]
        split_ifs
        · exact hspec.2.2.2.1
        · exact hspec.2.2.2.2
      have hxlt : (STRect.centered alphaW B T (cf k)).xLo <
          (STRect.centered alphaW B T (cf k)).xHi := by
        simp only [STRect.centered_xLo, STRect.centered_xHi]
        have : 0 < alphaW * B := mul_pos (by norm_num [alphaW, gamma]) hB
        linarith
      have htlt : (STRect.centered alphaW B T (cf k)).tLo <
          (STRect.centered alphaW B T (cf k)).tHi := by
        simp only [STRect.centered_tLo, STRect.centered_tHi]
        have : 0 < alphaW * T := mul_pos (by norm_num [alphaW, gamma]) hT
        linarith
      exact (hTime p.1).trans (STRect.tLo_le_of_subset hxlt htlt hsubk)
    exact hRestor u hu (n * 2) cf hcf_disj hcf_time A hA_meas'
  have hμ_le : H.μ target ≤ ∑ f ∈ Choices, H.μ (branch f) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have hsum_ne_top : (∑ f ∈ Choices, H.μ (branch f)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => MeasureTheory.measure_ne_top _ _
  have hreal : (H.μ target).toReal ≤ ∑ f ∈ Choices, (H.μ (branch f)).toReal := by
    have h1 := ENNReal.toReal_mono hsum_ne_top hμ_le
    rwa [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)] at h1
  have hsum_le : ∑ f ∈ Choices, (H.μ (branch f)).toReal ≤
      (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2)) := by
    calc ∑ f ∈ Choices, (H.μ (branch f)).toReal
        ≤ ∑ _f ∈ Choices, ((H.μ A).toReal * ε ^ (n * 2)) := Finset.sum_le_sum hbranch_bound
      _ = (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_prod : (Choices.card : ℝ) ≤
      (cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n := by
    rw [show Choices.card = ∏ l : Fin n, (E l).card from Fintype.card_piFinset E, Nat.cast_prod]
    calc ∏ l : Fin n, ((E l).card : ℝ)
        ≤ ∏ _l : Fin n, (cDam * ((Bstar / B) * (Tstar / T)) ^ 2) := by
          gcongr with l _
          exact card_disjointPairs_le (α_W := alphaW) (α_in := alphaIn)
            (by norm_num [alphaIn, gamma]) hB hT hBle hTle (c l)
      _ = (cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA0 : 0 ≤ (H.μ A).toReal := ENNReal.toReal_nonneg
  have hε2n : 0 ≤ (H.μ A).toReal * ε ^ (n * 2) := mul_nonneg hA0 (pow_nonneg hε _)
  have hstep1 : (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2)) ≤
      (H.μ A).toReal * (cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) ^ n := by
    calc (Choices.card : ℝ) * ((H.μ A).toReal * ε ^ (n * 2))
        ≤ (cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n * ((H.μ A).toReal * ε ^ (n * 2)) :=
          mul_le_mul_of_nonneg_right hcard_prod hε2n
      _ = (H.μ A).toReal * ((cDam * ((Bstar / B) * (Tstar / T)) ^ 2) ^ n * (ε ^ 2) ^ n) := by
          rw [show n * 2 = 2 * n by ring, pow_mul]; ring
      _ = (H.μ A).toReal * (cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) ^ n := by
          rw [← mul_pow]; congr 2; ring
  have hstep2 : (H.μ A).toReal * (cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) ^ n ≤
      (H.μ A).toReal * εstar ^ n := by
    apply mul_le_mul_of_nonneg_left _ hA0
    apply pow_le_pow_left₀ _ hEps n
    have hc : 0 ≤ cDam := by linarith [cDam_ge_one]
    positivity
  exact hreal.trans (hsum_le.trans (hstep1.trans hstep2))

/-- **Lemma 10.5 (Part 3 — Single-Window Restoration Probability Bound):**
Direct specialization of `lemma_10_5_restoration_preservation` to a single window
`W = c + alphaW * V*`, showing `P(A ∩ {Damage* intersects c + V*}) ≤ P(A) * cDam * ((B*/B)(T*/T)ε)^2`. -/
theorem lemma_10_5_single_window {S Sstar : Type*}
    {B T Bstar Tstar ε : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hε : 0 ≤ ε)
    (hScaleX : 2 * beta * B ≤ Bstar) (hScaleT : 2 * beta * T ≤ Tstar)
    {Bad : Set S} {Badstar : Set Sstar}
    {H : RandomHistory 0 S}
    (hRestor : HasRestorationProperty alphaW B T ε Bad H)
    (Φ_star : History 0 S → History 0 Sstar)
    (hAdapted : IsAdapted Φ_star H)
    (hDamMap : ∀ η, damageSet Badstar (Φ_star η) =
      damageMap gamma beta B T Bstar Tstar (damageSet Bad η))
    {u : ℝ} (hu : 0 ≤ u) (c : ℝ × ℝ)
    (ht : u ≤ (STRect.centered alphaW Bstar Tstar c).tLo)
    {A : Set H.Ω}
    (hA : @MeasurableSet H.Ω
      (pastSigmaLT (⟨H.Ω, H.μ, fun ω => Φ_star (H.η ω)⟩ : RandomHistory 0 Sstar) u) A) :
    (H.μ (A ∩ { ω | RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) c })).toReal ≤
      (H.μ A).toReal * (cDam * ((Bstar / B) * (Tstar / T) * ε) ^ 2) := by
  have hfull := lemma_10_5_restoration_preservation hB hT hε hScaleX hScaleT le_rfl
    hRestor Φ_star hAdapted hDamMap
  have h1 := hfull u hu 1 (fun _ => c)
    (fun i j hne => absurd (Subsingleton.elim i j) hne)
    (fun _ => ht) A hA
  have hset : (⋂ _i : Fin 1,
      { ω | RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) c }) =
      { ω | RestorEvent Bstar Tstar (damageSet Badstar (Φ_star (H.η ω))) c } := by
    ext ω; simp
  simpa [hset, pow_one] using h1

/-! ### 5. Section 10.2: Robust Media and the Computation Property (Defs 10.6–10.17) -/

/-- Horizontal neighbor direction `j ∈ {-1, 1}` (Notation 10.6). -/
inductive Dir : Type
  | left  : Dir
  | right : Dir
  deriving DecidableEq, Repr

/-- Map `Dir.left ↦ -1`, `Dir.right ↦ 1`. -/
def Dir.toInt : Dir → ℤ
  | .left  => -1
  | .right => 1

/-- Opposite direction `-j`. -/
def Dir.opp : Dir → Dir
  | .left  => .right
  | .right => .left

/-- State space and transition specification of a robust medium
(Definitions 10.2, 10.7, 10.8, 10.10):
- `Bad ⊆ Vacant`, distinguished vacant state `vac ∈ Vacant \ Bad`;
- decomposition into `Rand : Bool` (first bit) and `Det` (`All \ Rand`);
- `isLatent` predicate on non-vacant states;
- transition function `Tr(s, a)` independent of `a_j` whenever `s_j` or `s_0` is vacant. -/
structure RobustSpec (S Det : Type*) where
  vacant : Set S
  bad : Set S
  bad_sub_vacant : bad ⊆ vacant
  vac : S
  vac_mem : vac ∈ vacant
  vac_not_bad : vac ∉ bad
  randBit : S → Bool
  detPart : S → Det
  isLatent : S → Prop
  Tr : (S × S × S) → (Bool × Bool) → S
  indep_adj_left : ∀ s aL aR, (s.1 ∈ vacant ∨ s.2.1 ∈ vacant) → Tr s (aL, aR) = Tr s (false, aR)
  indep_adj_right : ∀ s aL aR, (s.2.2 ∈ vacant ∨ s.2.1 ∈ vacant) → Tr s (aL, aR) = Tr s (aL, false)

namespace RobustSpec

/-! #### Notation 10.6: Non-adjacent Neighbors `ϑ_j(x, t, η)` -/

/-- Predicate asserting that `y` is the (not necessarily adjacent) neighbor `ϑ_j(x, t, η)`
of cell `x` in direction `j` at time `t` (Notation 10.6):
`y` is non-vacant, lies in direction `j` at distance `< 2B`, and there is no damage
strictly between `x` and `y` at time `t`. -/
def IsNeighbor {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ)
    (η : History 0 S) (x : ℤ) (t : ℝ) (j : Dir) (y : ℤ) : Prop :=
  η y t ∉ spec.vacant ∧
  0 < j.toInt * (y - x) ∧ j.toInt * (y - x) < 2 * (B : ℤ) ∧
  ∀ z : ℤ, min x y < z → z < max x y → η z t ∉ spec.bad

/-- **Uniqueness of non-adjacent neighbors (Notation 10.6):**
In a valid body-`B` configuration where `x` is non-vacant, there is at most one cell `y`
in direction `j` at distance `< 2B`. -/
theorem neighbor_unique {S Det : Type*} (spec : RobustSpec S Det) {B : ℕ}
    {η : History 0 S} {x : ℤ} {t : ℝ} {j : Dir}
    (hBody : IsBodyConfig spec.vacant B (fun z => η z t))
    (hx : η x t ∉ spec.vacant)
    {y₁ y₂ : ℤ} (h1 : spec.IsNeighbor B η x t j y₁) (h2 : spec.IsNeighbor B η x t j y₂) :
    y₁ = y₂ := by
  unfold IsNeighbor at h1 h2
  by_contra hne
  have h1ne : y₁ ≠ x := by rintro rfl; linarith [h1.2.1]
  have h2ne : y₂ ≠ x := by rintro rfl; linarith [h2.2.1]
  have hd1 : (B : ℤ) ≤ |y₁ - x| := hBody y₁ x h1.1 hx h1ne
  have hd2 : (B : ℤ) ≤ |y₂ - x| := hBody y₂ x h2.1 hx h2ne
  have hd12 : (B : ℤ) ≤ |y₁ - y₂| := hBody y₁ y₂ h1.1 h2.1 hne
  cases j with
  | right =>
    simp only [Dir.toInt, one_mul] at h1 h2
    have h1' : (B : ℤ) ≤ y₁ - x := by rwa [abs_of_pos h1.2.1] at hd1
    have h2' : (B : ℤ) ≤ y₂ - x := by rwa [abs_of_pos h2.2.1] at hd2
    have hlt : |y₁ - y₂| < (B : ℤ) :=
      abs_lt.mpr ⟨by linarith [h1.2.2.1, h2'], by linarith [h2.2.2.1, h1']⟩
    linarith
  | left =>
    simp only [Dir.toInt, neg_one_mul, neg_sub] at h1 h2
    have h1' : (B : ℤ) ≤ x - y₁ := by
      rw [abs_sub_comm, abs_of_pos h1.2.1] at hd1; exact hd1
    have h2' : (B : ℤ) ≤ x - y₂ := by
      rw [abs_sub_comm, abs_of_pos h2.2.1] at hd2; exact hd2
    have hlt : |y₁ - y₂| < (B : ℤ) :=
      abs_lt.mpr ⟨by linarith [h2.2.2.1, h1'], by linarith [h1.2.2.1, h2']⟩
    linarith

open Classical in
/-- Position of neighbor `ϑ_j(x, t, η)`, or `none` if undefined (Notation 10.6). -/
noncomputable def neighborPos {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ)
    (η : History 0 S) (x : ℤ) (t : ℝ) (j : Dir) : Option ℤ :=
  if h : ∃ y : ℤ, spec.IsNeighbor B η x t j y then some (Classical.choose h) else none

open Classical in
/-- State `η(ϑ_j(x, t, η), t)` of neighbor in direction `j`, defaulting to `vac` when
`ϑ_j` is undefined (Notation 10.6). -/
noncomputable def neighborState {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ)
    (η : History 0 S) (x : ℤ) (t : ℝ) (j : Dir) : S :=
  match spec.neighborPos B η x t j with
  | some y => η y t
  | none   => spec.vac

open Classical in
/-- Adjacency indicator `a_j(x, t, η)`: `true` iff `ϑ_j(x, t, η) = x + j * B`
(Definition 10.7). -/
noncomputable def neighborAdj {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ)
    (η : History 0 S) (x : ℤ) (t : ℝ) (j : Dir) : Bool :=
  match spec.neighborPos B η x t j with
  | some y => decide (y = x + j.toInt * (B : ℤ))
  | none   => false

open Classical in
/-- Evaluated transition function `Tr(η, x, t)` (Definition 10.7, eq. (10.4)). -/
noncomputable def trEval {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ)
    (η : History 0 S) (x : ℤ) (t : ℝ) : S :=
  spec.Tr
    (spec.neighborState B η x t .left, η x t, spec.neighborState B η x t .right)
    (spec.neighborAdj B η x t .left, spec.neighborAdj B η x t .right)

/-! #### Conditions 10.9, 10.10, 10.11 & Legality -/

/-- **Condition 10.9 (Time Marking):** If a cell is non-vacant, the transition function
always changes its deterministic part `Det` (and hence its state). -/
def TimeMarking {S Det : Type*} (spec : RobustSpec S Det) : Prop :=
  ∀ (sL s0 sR : S) (a : Bool × Bool),
    sL ∉ spec.bad → s0 ∉ spec.vacant → sR ∉ spec.bad →
    spec.detPart (spec.Tr (sL, s0, sR) a) ≠ spec.detPart s0

/-- **Condition 10.10 (Latent cells):**
1. Every newborn (vacant → non-vacant) cell produced by `Tr` is latent;
2. `Tr` does not distinguish between a vacant neighbor and a latent neighbor. -/
def LatentProperty {S Det : Type*} (spec : RobustSpec S Det) : Prop :=
  (∀ (sL s0 sR : S) (a : Bool × Bool),
    sL ∉ spec.bad → s0 ∈ spec.vacant → s0 ∉ spec.bad → sR ∉ spec.bad →
    spec.Tr (sL, s0, sR) a ∉ spec.vacant →
    spec.isLatent (spec.Tr (sL, s0, sR) a)) ∧
  (∀ (sL s0 sR : S) (aL aR : Bool),
    (sL ∈ spec.vacant ∨ spec.isLatent sL) → sL ∉ spec.bad →
    spec.Tr (sL, s0, sR) (aL, aR) = spec.Tr (spec.vac, s0, sR) (false, aR)) ∧
  (∀ (sL s0 sR : S) (aL aR : Bool),
    (sR ∈ spec.vacant ∨ spec.isLatent sR) → sR ∉ spec.bad →
    spec.Tr (sL, s0, sR) (aL, aR) = spec.Tr (sL, s0, spec.vac) (aL, false))

/-- **Condition 10.11 (Cling to Life):** A non-vacant cell is erased (`Tr(u, a) ∈ vacant`)
only if it has a non-vacant non-adjacent neighbor (`u_j ∉ vacant ∧ a_j = false`). -/
def ClingToLife {S Det : Type*} (spec : RobustSpec S Det) : Prop :=
  ∀ (uL u0 uR : S) (aL aR : Bool),
    uL ∉ spec.bad → u0 ∉ spec.vacant → uR ∉ spec.bad →
    spec.Tr (uL, u0, uR) (aL, aR) ∈ spec.vacant →
    (uL ∉ spec.vacant ∧ aL = false) ∨ (uR ∉ spec.vacant ∧ aR = false)

/-- Legality relation `legal(s, s')` for a robust transition function (Definition 2.8 &
Condition 10.16c,d): `s'.Det` is achievable from `s` under `Tr` with non-bad neighbors. -/
def legal {S Det : Type*} (spec : RobustSpec S Det) (s s' : S) : Prop :=
  ∃ (sL sR : S) (a : Bool × Bool),
    sL ∉ spec.bad ∧ s ∉ spec.bad ∧ sR ∉ spec.bad ∧
    spec.detPart s' = spec.detPart (spec.Tr (sL, s, sR) a)

/-! #### Definition 10.12 (Creators, Emergence) & Switching Times (Definition 10.13) -/

/-- `(j, v)` is a *potential creator* of non-vacant state `s` if `s.Det = Tr(u, a).Det`
where `u_j = v` and `u_0 = u_{-j} = Vac` (Definition 10.12). -/
def IsPotentialCreator {S Det : Type*} (spec : RobustSpec S Det)
    (j : Dir) (v s : S) : Prop :=
  s ∉ spec.vacant ∧ v ∉ spec.bad ∧
  match j with
  | .left  => spec.detPart s = spec.detPart (spec.Tr (v, spec.vac, spec.vac) (true, false))
  | .right => spec.detPart s = spec.detPart (spec.Tr (spec.vac, spec.vac, v) (false, true))

/-- Left-hand limit `η(x, σ-) = s_prev` in the discrete topology on `S`. -/
def HasLeftLimit {S : Type*} (η : History 0 S) (x : ℤ) (σ : ℝ) (s_prev : S) : Prop :=
  ∃ δ > 0, ∀ t : ℝ, σ - δ ≤ t → t < σ → η x t = s_prev

theorem hasLeftLimit_unique {S : Type*} {η : History 0 S} {x : ℤ} {σ : ℝ} {s₁ s₂ : S}
    (h1 : HasLeftLimit η x σ s₁) (h2 : HasLeftLimit η x σ s₂) : s₁ = s₂ := by
  rcases h1 with ⟨δ₁, hδ₁, hs₁⟩
  rcases h2 with ⟨δ₂, hδ₂, hs₂⟩
  have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hlt : σ - min δ₁ δ₂ / 2 < σ := by linarith
  have hle1 : σ - δ₁ ≤ σ - min δ₁ δ₂ / 2 := by linarith [min_le_left δ₁ δ₂]
  have hle2 : σ - δ₂ ≤ σ - min δ₁ δ₂ / 2 := by linarith [min_le_right δ₁ δ₂]
  exact (hs₁ _ hle1 hlt).symm.trans (hs₂ _ hle2 hlt)

/-- Switching time of cell `x` in history `η` (Definition 10.13):
`0` is a switching time if `η(x, 0) ∉ vacant`; any `σ > 0` is a switching time if
`η(x, σ)` differs from its left limit `η(x, σ-)`. -/
def IsSwitchingTime {S Det : Type*} (spec : RobustSpec S Det)
    (η : History 0 S) (x : ℤ) (σ : ℝ) : Prop :=
  (σ = 0 ∧ η x 0 ∉ spec.vacant) ∨
  (0 < σ ∧ ∃ s_prev : S, HasLeftLimit η x σ s_prev ∧ s_prev ≠ η x σ)

/-- Cell `y = x + jB` is a *creator* of `x` at switching time `σ` (Definition 10.12):
`(j, η(y, σ-))` is a potential creator of `η(x, σ)` and `η(y, t)` stays non-vacant
throughout `(σ - T_• / 2, σ + T_•)`. -/
def IsCreator {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ) (T_lo : ℝ)
    (η : History 0 S) (x : ℤ) (σ : ℝ) (j : Dir) : Prop :=
  let y := x + j.toInt * (B : ℤ)
  ∃ v_prev : S,
    HasLeftLimit η y σ v_prev ∧
    spec.IsPotentialCreator j v_prev (η x σ) ∧
    ∀ t : ℝ, σ - T_lo / 2 < t → t < σ + T_lo → η y t ∉ spec.vacant

/-- Cell `x` *emerged* at time `σ` (Definition 10.12): no cell body `[y, y + B)`
intersects `[x - 2B, x + 3B)` at any time `t ∈ (σ - T_• / 2, σ]`. -/
def IsEmerging {S Det : Type*} (spec : RobustSpec S Det) (B : ℕ) (T_lo : ℝ)
    (η : History 0 S) (x : ℤ) (σ : ℝ) : Prop :=
  ∀ t : ℝ, σ - T_lo / 2 < t → t ≤ σ →
  ∀ y : ℤ, η y t ∉ spec.vacant →
    Disjoint (Set.Ico (y : ℝ) ((y : ℝ) + (B : ℝ)))
             (Set.Ico ((x : ℝ) - 2 * (B : ℝ)) ((x : ℝ) + 3 * (B : ℝ)))

/-- `σ` is the first switching time of cell `x` in time interval `I` (Definition 10.13). -/
def IsFirstSwitchingIn {S Det : Type*} (spec : RobustSpec S Det)
    (η : History 0 S) (x : ℤ) (I : Set ℝ) (σ : ℝ) : Prop :=
  σ ∈ I ∧ spec.IsSwitchingTime η x σ ∧
  ∀ s ∈ I, spec.IsSwitchingTime η x s → σ ≤ s

theorem isFirstSwitchingIn_unique {S Det : Type*} (spec : RobustSpec S Det)
    {η : History 0 S} {x : ℤ} {I : Set ℝ} {σ₁ σ₂ : ℝ}
    (h1 : spec.IsFirstSwitchingIn η x I σ₁) (h2 : spec.IsFirstSwitchingIn η x I σ₂) :
    σ₁ = σ₂ :=
  le_antisymm (h1.2.2 σ₂ h2.1 h2.2.1) (h2.2.2 σ₁ h1.1 h1.2.1)

/-- First special switching time `σ₁` in `(a, a + 2T^•]`, with `σ₁ = 0` when `a = 0`
and `η(x, 0)` is non-vacant (Definition 10.13). -/
def IsSigma1 {S Det : Type*} (spec : RobustSpec S Det) (T_hi : ℝ)
    (η : History 0 S) (x : ℤ) (a σ₁ : ℝ) : Prop :=
  ((a = 0 ∧ η x 0 ∉ spec.vacant) ∧ σ₁ = 0) ∨
  (¬ (a = 0 ∧ η x 0 ∉ spec.vacant) ∧ spec.IsFirstSwitchingIn η x (Set.Ioc a (a + 2 * T_hi)) σ₁)

/-- Second special switching time `σ₂` in `(σ₁, a + 2T^•]`, defined only when `η(x, σ₁)`
is non-vacant (Definition 10.13). -/
def IsSigma2 {S Det : Type*} (spec : RobustSpec S Det) (T_hi : ℝ)
    (η : History 0 S) (x : ℤ) (a σ₁ σ₂ : ℝ) : Prop :=
  spec.IsSigma1 T_hi η x a σ₁ ∧
  η x σ₁ ∉ spec.vacant ∧
  spec.IsFirstSwitchingIn η x (Set.Ioc σ₁ (a + 2 * T_hi)) σ₂

/-- Birth switching time `σ₀` in `(a + T^•, a + 2T^•]`, defined only when `η(x, a + T^•)`
is vacant (Definition 10.13; upper bound `a + 2T^•` ensures creator survival `(σ₀ - T_•/2, σ₀ + T_•)`
stays within `W₁(x, a)`). -/
def IsSigma0 {S Det : Type*} (spec : RobustSpec S Det) (T_hi : ℝ)
    (η : History 0 S) (x : ℤ) (a σ₀ : ℝ) : Prop :=
  η x (a + T_hi) ∈ spec.vacant ∧
  spec.IsFirstSwitchingIn η x (Set.Ioc (a + T_hi) (a + 2 * T_hi)) σ₀

end RobustSpec

/-! #### Definitions 10.14–10.15: Rectangles `I₀, I₁, W₀, W₁`, Indicators `f₀, f₁`, and Affecting -/

/-- Direct neighborhood interval `I₀(x) = [x - 0.1 B, x + 1.1 B)` (Definition 10.14). -/
def I0 (B : ℕ) (x : ℤ) : Set ℝ :=
  Set.Ico ((x : ℝ) - (1 / 10 : ℝ) * (B : ℝ)) ((x : ℝ) + (11 / 10 : ℝ) * (B : ℝ))

/-- Extended neighborhood interval `I₁(x) = [x - 2.1 B, x + 3.1 B)` (Definition 10.14). -/
def I1 (B : ℕ) (x : ℤ) : Set ℝ :=
  Set.Ico ((x : ℝ) - (21 / 10 : ℝ) * (B : ℝ)) ((x : ℝ) + (31 / 10 : ℝ) * (B : ℝ))

/-- Direct computation window `W₀(x, a) = I₀(x) × (a - 2T^•, a + 3T^•]` (Definition 10.14). -/
noncomputable def W0 (B : ℕ) (T_hi : ℝ) (x : ℤ) (a : ℝ) : STRect where
  xLo := (x : ℝ) - (1 / 10 : ℝ) * (B : ℝ)
  xHi := (x : ℝ) + (11 / 10 : ℝ) * (B : ℝ)
  tLo := a - 2 * T_hi
  tHi := a + 3 * T_hi

/-- Neighbor computation window `W₁(x, a) = I₁(x) × (a - 2T^•, a + 3T^•]` (Definition 10.14). -/
noncomputable def W1 (B : ℕ) (T_hi : ℝ) (x : ℤ) (a : ℝ) : STRect where
  xLo := (x : ℝ) - (21 / 10 : ℝ) * (B : ℝ)
  xHi := (x : ℝ) + (31 / 10 : ℝ) * (B : ℝ)
  tLo := a - 2 * T_hi
  tHi := a + 3 * T_hi

theorem I0_subset_I1 (B : ℕ) (x : ℤ) : I0 B x ⊆ I1 B x := by
  intro y ⟨h1, h2⟩
  have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  exact ⟨by linarith, by linarith⟩

theorem W0_subset_W1 (B : ℕ) (T_hi : ℝ) (x : ℤ) (a : ℝ) :
    (W0 B T_hi x a).toSet ⊆ (W1 B T_hi x a).toSet := by
  apply STRect.subset_of_bounds <;> simp only [W0, W1] <;>
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B <;> linarith

/-- Event `f₀(x, a, η)`: `W₀(x, a)` is damage-free (Definition 10.14). -/
def f0 {S : Type*} (Bad : Set S) (B : ℕ) (T_hi : ℝ) (x : ℤ) (a : ℝ) (η : History 0 S) : Prop :=
  Disjoint (damageSet Bad η) (W0 B T_hi x a).toSet

/-- Event `f₁(x, a, η)`: `W₁(x, a)` is damage-free (Definition 10.14). -/
def f1 {S : Type*} (Bad : Set S) (B : ℕ) (T_hi : ℝ) (x : ℤ) (a : ℝ) (η : History 0 S) : Prop :=
  Disjoint (damageSet Bad η) (W1 B T_hi x a).toSet

theorem f0_of_f1 {S : Type*} {Bad : Set S} {B : ℕ} {T_hi : ℝ} {x : ℤ} {a : ℝ} {η : History 0 S}
    (h : f1 Bad B T_hi x a η) : f0 Bad B T_hi x a η :=
  h.mono_right (W0_subset_W1 B T_hi x a)

/-- Damage *affects cell `(x, t)` directly* if it intersects `I₀(x)` at time `t`
(Definition 10.15). -/
def DirectlyAffected {S : Type*} (Bad : Set S) (B : ℕ) (η : History 0 S)
    (x : ℤ) (t : ℝ) : Prop :=
  ∃ y : ℤ, (y : ℝ) ∈ I0 B x ∧ η y t ∈ Bad

/-- Damage *affects cell `(x, t)` via neighbors* if it intersects `I₁(x)` at time `t`
(Definition 10.15). -/
def AffectedViaNeighbors {S : Type*} (Bad : Set S) (B : ℕ) (η : History 0 S)
    (x : ℤ) (t : ℝ) : Prop :=
  ∃ y : ℤ, (y : ℝ) ∈ I1 B x ∧ η y t ∈ Bad

theorem affectedViaNeighbors_of_directlyAffected {S : Type*} {Bad : Set S} {B : ℕ}
    {η : History 0 S} {x : ℤ} {t : ℝ} (h : DirectlyAffected Bad B η x t) :
    AffectedViaNeighbors Bad B η x t := by
  rcases h with ⟨y, hy, hbad⟩
  exact ⟨y, I0_subset_I1 B x hy, hbad⟩

/-! #### Condition 10.16: The Computation Property (Parts a–f) -/

/-- **Condition 10.16(a) (Coin-tossing):**
For every `u ≥ 0`, every finite family of pairwise disjoint windows `W₀(x_i, a_i)` lying
above `u`, every sequence of bit targets `j_i : Bool`, and every past event `E ∈ A_{< u}`,
the joint conditional probability that each `W₀(x_i, a_i)` is damage-free with `σ₂` existing
and `η(x_i, σ₂).Rand = j_i` is at most `(0.5 + ε')^n`. -/
def Cond_10_16_a {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_hi ε' : ℝ) (H : RandomHistory 0 S) : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
  ∀ (n : ℕ) (x : Fin n → ℤ) (a : Fin n → ℝ) (j : Fin n → Bool),
    (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      Disjoint (W0 B T_hi (x i₁) (a i₁)).toSet (W0 B T_hi (x i₂) (a i₂)).toSet) →
    (∀ i : Fin n, 0 ≤ a i ∧ u ≤ (W0 B T_hi (x i) (a i)).tLo) →
    ∀ (E : Set H.Ω), @MeasurableSet H.Ω (pastSigmaLT H u) E →
    (H.μ (E ∩ ⋂ i : Fin n,
      { ω | f0 spec.bad B T_hi (x i) (a i) (H.η ω) ∧
            ∃ σ₁ σ₂, spec.IsSigma2 T_hi (H.η ω) (x i) (a i) σ₁ σ₂ ∧
              spec.randBit (H.η ω (x i) σ₂) = j i })).toReal ≤
      (H.μ E).toReal * (1 / 2 + ε') ^ n

/-- **Condition 10.16(b) (Dwell period bounds in `W₀(x, a)`):**
Whenever `W₀(x, a)` is damage-free, every dwell period of a non-vacant cell at `x` inside
`(a - 2T^•, a + 3T^•]` has length in `[T_•, T^•]`. -/
def Cond_10_16_b {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_lo T_hi : ℝ) (η : History 0 S) : Prop :=
  ∀ (x : ℤ) (a : ℝ), 0 ≤ a → f0 spec.bad B T_hi x a η →
    (∀ s₁ s₂ : ℝ, a - 2 * T_hi < s₁ → s₁ < s₂ → s₂ ≤ a + 3 * T_hi →
      spec.IsSwitchingTime η x s₁ → spec.IsSwitchingTime η x s₂ →
      T_lo ≤ s₂ - s₁) ∧
    (∀ t₁ t₂ : ℝ, a - 2 * T_hi < t₁ → t₂ ≤ a + 3 * T_hi → T_hi < t₂ - t₁ →
      (∀ t : ℝ, t₁ < t → t ≤ t₂ → η x t ∉ spec.vacant) →
      ∃ σ : ℝ, t₁ < σ ∧ σ ≤ t₂ ∧ spec.IsSwitchingTime η x σ)

/-- **Condition 10.16(c) (Legal computation transition at `σ₂`):**
Whenever `W₀(x, a)` is damage-free and `σ₂` exists, the transition at `σ₂` is legal. -/
def Cond_10_16_c {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_hi : ℝ) (η : History 0 S) : Prop :=
  ∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
    f0 spec.bad B T_hi x a η →
    spec.IsSigma2 T_hi η x a σ₁ σ₂ →
    ∃ s_prev : S, RobustSpec.HasLeftLimit η x σ₂ s_prev ∧ spec.legal s_prev (η x σ₂)

/-- **Condition 10.16(d) (Newborn / legal birth at `σ₀`):**
1. Whenever `W₁(x, a)` is damage-free and `σ₀` exists, `x` either has a creator or is emerging;
2. Whenever `W₀(x, a)` is damage-free and `σ₀` exists, the transition at `σ₀` is legal. -/
def Cond_10_16_d {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_lo T_hi : ℝ) (η : History 0 S) : Prop :=
  (∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
    f1 spec.bad B T_hi x a η →
    spec.IsSigma0 T_hi η x a σ₀ →
    (∃ j : Dir, spec.IsCreator B T_lo η x σ₀ j) ∨ spec.IsEmerging B T_lo η x σ₀) ∧
  (∀ (x : ℤ) (a σ₀ : ℝ), 0 ≤ a →
    f0 spec.bad B T_hi x a η →
    spec.IsSigma0 T_hi η x a σ₀ →
    ∃ s_prev : S, RobustSpec.HasLeftLimit η x σ₀ s_prev ∧ spec.legal s_prev (η x σ₀))

/-- **Condition 10.16(e) (Transition / Atomicity):**
Whenever `W₁(x, a)` is damage-free and `σ₁, σ₂` exist, there is an observation time
`t' ∈ (σ₁, σ₂ - T_• / 4]` such that `η(x, σ₂).Det = Tr(η, x, t').Det`. -/
def Cond_10_16_e {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_lo T_hi : ℝ) (η : History 0 S) : Prop :=
  ∀ (x : ℤ) (a σ₁ σ₂ : ℝ), 0 ≤ a →
    f1 spec.bad B T_hi x a η →
    spec.IsSigma2 T_hi η x a σ₁ σ₂ →
    ∃ t' : ℝ, σ₁ < t' ∧ t' ≤ σ₂ - T_lo / 4 ∧
      spec.detPart (η x σ₂) = spec.detPart (spec.trEval B η x t')

/-- **Condition 10.16(f) (No-birth prohibition):**
Whenever `W₁(x, a)` is damage-free, if throughout `[a, a + 2T^•]` cell `x` has a potential
creator neighbor and throughout `[a, a + 3T^•]` no non-vacant cell sits at distance `< B`
from `x`, then `x` cannot remain vacant throughout `[a, a + 3T^•]`. -/
def Cond_10_16_f {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_hi : ℝ) (η : History 0 S) : Prop :=
  ∀ (x : ℤ) (a : ℝ), 0 ≤ a →
    f1 spec.bad B T_hi x a η →
    (∀ t : ℝ, a ≤ t → t ≤ a + 2 * T_hi →
      ∃ (j : Dir) (s : S), spec.IsPotentialCreator j (spec.neighborState B η x t j) s) →
    (∀ y : ℤ, 0 < |y - x| → |y - x| < (B : ℤ) →
      ∀ t : ℝ, a ≤ t → t ≤ a + 3 * T_hi → η y t ∈ spec.vacant) →
    ∃ t : ℝ, a ≤ t ∧ t ≤ a + 3 * T_hi ∧ η x t ∉ spec.vacant

/-- Complete **Condition 10.16 (Computation Property)** for a random history `H`:
coin-tossing (a) holds probabilistically with bound `0.5 + ε'`, while the `b = 0`
prohibited events (b)–(f) hold almost surely. -/
def HasComputationProperty {S Det : Type*} (spec : RobustSpec S Det)
    (B : ℕ) (T_lo T_hi ε' : ℝ) (H : RandomHistory 0 S) : Prop :=
  Cond_10_16_a spec B T_hi ε' H ∧
  (∀ᵐ ω ∂H.μ,
    Cond_10_16_b spec B T_lo T_hi (H.η ω) ∧
    Cond_10_16_c spec B T_hi (H.η ω) ∧
    Cond_10_16_d spec B T_lo T_hi (H.η ω) ∧
    Cond_10_16_e spec B T_lo T_hi (H.η ω) ∧
    Cond_10_16_f spec B T_hi (H.η ω))

/-! #### Definition 10.8: Robust Medium `Rob(Tr, B, T_•, T^•, ε, ε')` -/

/-- **Definition 10.8:** A robust medium `Rob(Tr, B, T_•, T^•, ε, ε')` over state space `S`
with deterministic part `Det`, bundling Conditions 10.9 (Time Marking), 10.10 (Latent),
and 10.11 (Cling to Life) on `Tr`. -/
structure RobustMedium (S Det : Type*) where
  spec : RobustSpec S Det
  B : ℕ
  hB : 0 < B
  T_lo : ℝ
  T_hi : ℝ
  hT_lo : 0 < T_lo
  hT : T_lo ≤ T_hi
  ε : ℝ
  ε' : ℝ
  hε : 0 ≤ ε
  hε' : 0 ≤ ε'
  /-- Restoration window multiplier (defaults to the repaired `alphaW = 2γ + 3 = 13`). -/
  α_W : ℝ := alphaW
  timeMarking : spec.TimeMarking
  latentProp : spec.LatentProperty
  clingToLife : spec.ClingToLife

namespace RobustMedium

/-- A random history `H` is a *trajectory* of robust medium `M = Rob(Tr, B, T_•, T^•, ε, ε')`
if every sample slice is a valid body-`B` configuration and `H` satisfies both
Condition 10.4 (Restoration Property) and Condition 10.16 (Computation Property). -/
def IsTrajectory {S Det : Type*} (M : RobustMedium S Det) (H : RandomHistory 0 S) : Prop :=
  (∀ ω (t : ℝ), IsBodyConfig M.spec.vacant M.B (fun x => H.η ω x t)) ∧
  HasRestorationProperty M.α_W (M.B : ℝ) M.T_hi M.ε M.spec.bad H ∧
  HasComputationProperty M.spec M.B M.T_lo M.T_hi M.ε' H

/-- View any robust medium `M` as an `AbstractMedium S` in the sense of Section 4.3. -/
def toAbstractMedium {S Det : Type*} (M : RobustMedium S Det) : AbstractMedium S where
  B := M.B
  hB := M.hB
  vacant := M.spec.vacant
  vac := M.spec.vac
  vac_mem := M.spec.vac_mem
  isTraj := M.IsTrajectory

end RobustMedium

/-! #### Example 10.17: Deterministic CA as a Special Case of Robust Media -/

/-- Lift a deterministic CA transition function `Tr : DetTr S` to a
`RobustSpec (Option S) (Option S)` with `vac = none`, `Bad = ∅`, and no creation or erasure
(Example 10.17). -/
def detCAToRobustSpec {S : Type*} (Tr : DetTr S) : RobustSpec (Option S) (Option S) where
  vacant := {none}
  bad := ∅
  bad_sub_vacant := Set.empty_subset _
  vac := none
  vac_mem := rfl
  vac_not_bad := Set.notMem_empty _
  randBit _ := false
  detPart s := s
  isLatent _ := False
  Tr s _ :=
    match s.2.1 with
    | none => none
    | some b => some (Tr (s.1.getD b, b, s.2.2.getD b))
  indep_adj_left := fun _ _ _ _ => rfl
  indep_adj_right := fun _ _ _ _ => rfl

/-- **Example 10.17 (Deterministic CA as a Robust Medium):**
Any time-marking deterministic CA `Tr : DetTr S` (`∀ r, Tr r ≠ r.2.1`) yields a valid
`RobustMedium (Option S) (Option S)` with `B = 1`, `T_• = T^• = 1`, `ε = 0`, `ε' = 1/2`,
satisfying Conditions 10.9, 10.10, and 10.11. -/
noncomputable def detCAToRobustMedium {S : Type*} (Tr : DetTr S) (hTM : ∀ r : S × S × S, Tr r ≠ r.2.1) :
    RobustMedium (Option S) (Option S) where
  spec := detCAToRobustSpec Tr
  B := 1
  hB := Nat.one_pos
  T_lo := 1
  T_hi := 1
  hT_lo := one_pos
  hT := le_rfl
  ε := 0
  ε' := 1 / 2
  hε := le_rfl
  hε' := by norm_num
  timeMarking := by
    intro sL s0 sR a _ hs0 _
    cases s0 with
    | none => exact absurd rfl hs0
    | some b =>
      simp only [detCAToRobustSpec, ne_eq, Option.some.injEq]
      exact hTM (sL.getD b, b, sR.getD b)
  latentProp := by
    refine ⟨?_, ?_, ?_⟩
    · intro sL s0 sR a _ hs0 _ _ hne
      cases s0 with
      | none => exact absurd rfl hne
      | some _ => exact absurd hs0 (by simp [detCAToRobustSpec])
    · intro sL s0 sR aL aR hL _
      rcases hL with hvac | hlat
      · cases sL with
        | none => rfl
        | some _ => exact absurd hvac (by simp [detCAToRobustSpec])
      · exact False.elim hlat
    · intro sL s0 sR aL aR hR _
      rcases hR with hvac | hlat
      · cases sR with
        | none => rfl
        | some _ => exact absurd hvac (by simp [detCAToRobustSpec])
      · exact False.elim hlat
  clingToLife := by
    intro uL u0 uR aL aR _ hu0 _ hvac
    cases u0 with
    | none => exact absurd rfl hu0
    | some _ => exact absurd hvac (by simp [detCAToRobustSpec])

/-- Any random history with `Bad = ∅` (as in Example 10.17) automatically satisfies
Condition 10.4 (Restoration Property) with `ε = 0`. -/
theorem emptyDamage_hasRestorationProperty {S : Type*} (α_W B T : ℝ)
    (H : RandomHistory 0 S) :
    HasRestorationProperty α_W B T 0 (∅ : Set S) H := by
  intro u _ n c _ _ E _
  cases n with
  | zero =>
    simp only [Set.iInter_of_empty, Set.inter_univ, pow_zero, mul_one, le_refl]
  | succ m =>
    have hempty : (E ∩ ⋂ i : Fin (m + 1),
        { ω | RestorEvent B T (damageSet (∅ : Set S) (H.η ω)) (c i) }) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _ h
      rcases h 0 with ⟨p, ⟨x, _, hbad⟩, _⟩
      exact hbad
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_pow (Nat.succ_ne_zero m),
      mul_zero]

end Gacs.Sec10
