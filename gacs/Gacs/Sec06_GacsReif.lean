import Gacs.Sec06_FiniteSpace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Section 6.2: Complete Proof of Proposition 6.15 (Gács–Reif 3D Reliable Simulation)

Faithful Lean 4 formalization of **Proposition 6.15 (Gács–Reif / Berman–Simon / Toom)**
from Section 6.2 of Peter Gács, *Reliable Cellular Automata with Self-Organization*
(arXiv:math/0003117v2, Jan 2024), using Gács's polar-functional explanation-tree method
(`arXiv:2105.05968`):

1. **Formalization Subtlety & Machine-Verified Disproof (`not_proposition_6_15_stmt`):**
   In `Gacs/Sec06_FiniteSpace.lean`, `Random3DHistory` omits measurability of the sample
   history `H.η` with respect to `H.mΩ` (unlike Definition 2.9 of the paper, where a random
   history is a measurable map / probability distribution on histories). Without measurability,
   outer-measure subadditivity allows non-measurable partitions to violate `Proposition_6_15_Stmt`
   already at `t = 2` on a finite `2 M r`-point space. We construct this explicit finite
   counterexample and prove `not_proposition_6_15_stmt : ¬ Proposition_6_15_Stmt`.
2. **Fault-Set Probability Bound (`prob_faultEvent_le`):**
   Under the standard measurability hypothesis `IsMeasurable3DHistory H`
   (`∀ w t s, MeasurableSet { ω | H.η ω w t = s }`, equivalent to `∀ t, H.pastSigma t ≤ H.mΩ`),
   we prove by induction on time that for every finite space-time fault set `F` with times `≥ 1`,
   `(H.μ (FaultEvent Tr H F)).toReal ≤ ε ^ F.card`.
3. **Polar Explanation-Tree Refinement (`refine_cluster`, `exists_explanation_subgraph`):**
   Lifting the `ℤ_m × ℤ_m` planes to `ℤ × ℤ`, we define the three balanced Toom polar
   functionals `L₁(a, b, t) = -3a - t`, `L₂(a, b, t) = -3b - t`, `L₃(a, b, t) = 3a + 3b + 2t`
   (`L₁ + L₂ + L₃ = 0`), causal arrows (`9` types, `ΔL_k = +1`), and horizontal forks
   (`6` types, `Span ≥ -3`). By strong induction on cluster cardinality, every deviation `v₀` is
   explained by a connected subgraph `(A_E, F_E)` containing `k ≥ 1` distinct lifted faults with
   `F_E.card ≤ k - 1` and `A_E.card ≤ 3 * (k - 1)` (at most `4 * (k - 1)` total edges).
4. **Closed Walk Encoding & Sub-Walk Pigeonhole (`exists_closed_walk_covering`, `subwalk_pigeonhole`):**
   Every connected explanation subgraph with `k` faults is covered by a `24`-branching walk of
   length `≤ 8 * (k - 1)`. When `k < K₀ := m / 32`, the walk has length `< m / 2`, so torus
   projection is injective and yields `k` distinct torus faults; when `k ≥ K₀`, partitioning
   the fault-discovery indices into `q = k / K₀` blocks of `K₀` faults yields a sub-walk of
   length `< 16 * K₀ ≤ m / 2` visiting `K₀` distinct torus faults.
5. **Complete Proof of `proposition_6_15_measurable`:**
   Combining the small-`k` Peierls sum (`≤ 8 * ε`) and the wrap-around union bound over
   `m² N L` starting torus points (`≤ 4 * ε`) proves **`Proposition_6_15_Measurable_Stmt`**
   with explicit universal constants `ε₀ = 1 / (10 * 48^16)`, `c₁ = 4000`, `d₁ = 12`.
-/

namespace Gacs.Sec06.GacsReif

open MeasureTheory Gacs Gacs.Sec06

/-! ### 1. Disproof of Literal `Proposition_6_15_Stmt` Without Measurability -/

section Counterexample

/-- Finite `2 * M * r`-element sample space where left elements `(j, inl k)` are measurable
singletons of weight `1 / (2 M r)` and each right block `{j} × inr '' univ` is a single
indivisible measurable atom of weight `1 / (2 M)`. -/
abbrev CounterOmega (M r : ℕ) : Type := Fin M × (Fin r ⊕ Fin r)

/-- Atom map collapsing each right block `{j} × inr '' univ` to `(j, none)` while keeping every
left singleton `(j, inl k)` distinct as `(j, some k)`. -/
def counterAtom {M r : ℕ} : CounterOmega M r → (Fin M × Option (Fin r))
  | (j, Sum.inl k) => (j, some k)
  | (j, Sum.inr _) => (j, none)

/-- Non-discrete σ-algebra on `CounterOmega M r` pulled back from `counterAtom`. -/
@[instance_reducible]
def counterMeasSpace (M r : ℕ) : MeasurableSpace (CounterOmega M r) :=
  MeasurableSpace.comap counterAtom ⊤

/-- Weight of each atom in `Fin M × Option (Fin r)`. -/
noncomputable def atomWeight (M r : ℕ) : (Fin M × Option (Fin r)) → ENNReal
  | (_, some _) => ENNReal.ofReal (1 / (2 * (M : ℝ) * (r : ℝ)))
  | (_, none)   => ENNReal.ofReal (1 / (2 * (M : ℝ)))

open Classical in
/-- Exact outer-measure sum assigned to any subset `S` via the atoms it hits. -/
noncomputable def atomSum (M r : ℕ) (S : Set (CounterOmega M r)) : ENNReal :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin M × Option (Fin r) => ∃ ω ∈ S, counterAtom ω = a),
    atomWeight M r a

theorem atomSum_eq {M r : ℕ} {S : Set (CounterOmega M r)} {F : Finset (Fin M × Option (Fin r))}
    (hF : ∀ a, a ∈ F ↔ ∃ ω ∈ S, counterAtom ω = a) :
    atomSum M r S = ∑ a ∈ F, atomWeight M r a := by
  unfold atomSum
  congr 1
  ext a
  simp [hF]

theorem counterMeasSpace_saturated {M r : ℕ} {S : Set (CounterOmega M r)}
    (hS : @MeasurableSet (CounterOmega M r) (counterMeasSpace M r) S) :
    ∀ ω₁ ω₂ : CounterOmega M r, counterAtom ω₁ = counterAtom ω₂ → ω₁ ∈ S → ω₂ ∈ S := by
  rcases hS with ⟨A, _, rfl⟩
  intro ω₁ ω₂ heq h1
  change counterAtom ω₂ ∈ A
  rw [← heq]
  exact h1

/-- Explicit measure on `(CounterOmega M r, counterMeasSpace M r)` via `Measure.ofMeasurable`. -/
noncomputable def counterMeasure (M r : ℕ) : @Measure (CounterOmega M r) (counterMeasSpace M r) :=
  @Measure.ofMeasurable (CounterOmega M r) (counterMeasSpace M r)
    (fun S _ => atomSum M r S)
    (by simp [atomSum])
    (by
      classical
      intro f hf hdisj
      let A : ℕ → Finset (Fin M × Option (Fin r)) := fun n =>
        Finset.univ.filter fun a => ∃ ω ∈ f n, counterAtom ω = a
      let U : Finset (Fin M × Option (Fin r)) :=
        Finset.univ.filter fun a => ∃ ω ∈ ⋃ n, f n, counterAtom ω = a
      have hA_disj : ∀ m n, m ≠ n → Disjoint (A m) (A n) := by
        intro m n hmn
        rw [Finset.disjoint_left]
        intro a ham han
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ham han
        rcases ham with ⟨ω₁, hω₁, ha₁⟩
        rcases han with ⟨ω₂, hω₂, ha₂⟩
        have hω₂m : ω₂ ∈ f m := counterMeasSpace_saturated (hf m) ω₁ ω₂ (ha₁.trans ha₂.symm) hω₁
        exact Set.disjoint_left.mp (hdisj hmn) hω₂m hω₂
      have hU_eq : ∀ a, a ∈ U ↔ ∃ n, a ∈ A n := by
        intro a
        simp only [U, A, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion]
        exact ⟨fun ⟨ω, ⟨n, hω⟩, ha⟩ => ⟨n, ω, hω, ha⟩, fun ⟨n, ω, hω, ha⟩ => ⟨ω, ⟨n, hω⟩, ha⟩⟩
      have hfinA : { n : ℕ | (A n).Nonempty }.Finite := by
        let pick : { n // (A n).Nonempty } → Fin M × Option (Fin r) := fun x => x.2.choose
        have hpick_inj : Function.Injective pick := by
          intro x y hxy
          apply Subtype.ext
          by_contra hne
          have hx : pick x ∈ A x.1 := x.2.choose_spec
          have hy : pick y ∈ A y.1 := y.2.choose_spec
          rw [← hxy] at hy
          exact Finset.disjoint_left.mp (hA_disj x.1 y.1 hne) hx hy
        have hfinSub : Finite { n // (A n).Nonempty } := Finite.of_injective pick hpick_inj
        exact Set.finite_coe_iff.mp hfinSub
      obtain ⟨N, hN⟩ := hfinA.bddAbove
      have htsum : (∑' n, atomSum M r (f n)) =
          ∑ n ∈ Finset.range (N + 1), ∑ a ∈ A n, atomWeight M r a := by
        rw [tsum_eq_sum (s := Finset.range (N + 1))]
        · refine Finset.sum_congr rfl fun n _ => atomSum_eq fun a => ?_
          simp [A]
        · intro n hn
          simp only [Finset.mem_range, not_lt] at hn
          have hempty : A n = ∅ := by
            by_contra hne
            have hmem : n ∈ { k : ℕ | (A k).Nonempty } := Finset.nonempty_iff_ne_empty.mpr hne
            have hle := hN hmem
            omega
          rw [atomSum_eq (F := A n) (fun a => by simp [A]), hempty, Finset.sum_empty]
      rw [htsum, ← Finset.sum_biUnion (fun m _ n _ hmn => hA_disj m n hmn)]
      rw [atomSum_eq (F := U) (fun a => by simp [U])]
      congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, hU_eq]
      constructor
      · rintro ⟨n, hn⟩
        have hle : n ≤ N := hN ⟨a, hn⟩
        exact ⟨n, by omega, hn⟩
      · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩)

theorem counterMeasure_apply {M r : ℕ} (S : Set (CounterOmega M r)) :
    letI : MeasurableSpace (CounterOmega M r) := counterMeasSpace M r
    counterMeasure M r S = atomSum M r S := by
  classical
  let _ : MeasurableSpace (CounterOmega M r) := counterMeasSpace M r
  let satS : Set (CounterOmega M r) := counterAtom ⁻¹' (counterAtom '' S)
  have hsat_meas : MeasurableSet satS := ⟨counterAtom '' S, trivial, rfl⟩
  have hsub : S ⊆ satS := Set.subset_preimage_image _ _
  have hle : counterMeasure M r S ≤ counterMeasure M r satS := measure_mono hsub
  have hge : counterMeasure M r satS ≤ counterMeasure M r S := by
    conv_rhs => rw [measure_eq_iInf]
    refine le_iInf fun T => le_iInf fun hST => le_iInf fun hTm => ?_
    apply measure_mono
    intro ω hω
    rcases hω with ⟨ω', hω'S, hEq⟩
    exact counterMeasSpace_saturated hTm ω' ω hEq (hST hω'S)
  rw [le_antisymm hle hge]
  unfold counterMeasure
  rw [Measure.ofMeasurable_apply satS hsat_meas]
  unfold atomSum
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, satS, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨ω, ⟨ω', hω'S, hEq⟩, ha⟩
    exact ⟨ω', hω'S, hEq.trans ha⟩
  · rintro ⟨ω, hωS, ha⟩
    exact ⟨ω, ⟨ω, hωS, rfl⟩, ha⟩

theorem counterMeasure_isProb {M r : ℕ} (hM : 0 < M) (hr : 0 < r) :
    letI : MeasurableSpace (CounterOmega M r) := counterMeasSpace M r
    IsProbabilityMeasure (counterMeasure M r) := by
  classical
  let _ : MeasurableSpace (CounterOmega M r) := counterMeasSpace M r
  constructor
  rw [counterMeasure_apply Set.univ]
  rw [atomSum_eq (F := Finset.univ) (by
    rintro ⟨j, ok⟩
    simp only [Finset.mem_univ, Set.mem_univ, true_and, true_iff]
    cases ok with
    | none   => exact ⟨(j, Sum.inr ⟨0, hr⟩), rfl⟩
    | some k => exact ⟨(j, Sum.inl k), rfl⟩)]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ j : Fin M,
      ∑ ok : Option (Fin r), atomWeight M r (j, ok) = ENNReal.ofReal (1 / (M : ℝ)) := by
    intro j
    rw [Fintype.sum_option]
    simp only [atomWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (Nat.cast_nonneg r),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp
  rw [h1, ENNReal.ofReal_one]

/-- When `m ≥ 2`, a single `true` site in a `Bool` 3D configuration is completely erased by
`gacsReifStep` for the identity 1D rule `idTr`. -/
theorem gacsReifStep_id_single_true {m N : ℕ} (hm : 2 ≤ m) (wStar : Site3D m N) :
    gacsReifStep (fun r : Bool × Bool × Bool => r.2.1)
      (fun w : Site3D m N => decide (w = wStar)) = fun _ => false := by
  have h01 : (0 : ZMod m) ≠ 1 := by
    have : Fact (1 < m) := ⟨by omega⟩
    intro h
    have hval := congrArg ZMod.val h
    simp [ZMod.val_zero, ZMod.val_one] at hval
  have hplane : ∀ (i j : ZMod m) (n : ZMod N),
      maj3 (decide ((i, j, n) = wStar))
           (decide ((i, j + 1, n) = wStar))
           (decide ((i + 1, j, n) = wStar)) = false := by
    intro i j n
    have hne1 : (i, j, n) ≠ (i, j + 1, n) := by
      intro h; apply h01
      have hj : j = j + 1 := congrArg (fun p : Site3D m N => p.2.1) h
      linear_combination hj
    have hne2 : (i, j, n) ≠ (i + 1, j, n) := by
      intro h; apply h01
      have hi : i = i + 1 := congrArg (fun p : Site3D m N => p.1) h
      linear_combination hi
    have hne3 : (i, j + 1, n) ≠ (i + 1, j, n) := by
      intro h; apply h01
      have hi : i = i + 1 := congrArg (fun p : Site3D m N => p.1) h
      linear_combination hi
    by_cases h1 : (i, j, n) = wStar
    · have h2 : (i, j + 1, n) ≠ wStar := fun h => hne1 (h1.trans h.symm)
      have h3 : (i + 1, j, n) ≠ wStar := fun h => hne2 (h1.trans h.symm)
      simp [h2, h3, maj3]
    · by_cases h2 : (i, j + 1, n) = wStar
      · have h3 : (i + 1, j, n) ≠ wStar := fun h => hne3 (h2.trans h.symm)
        simp [h1, h2, h3, maj3]
      · simp [h1, h2, maj3]
  funext ⟨i, j, n⟩
  simp [gacsReifStep, hplane]

/-- **Machine-Verified Disproof of Literal `Proposition_6_15_Stmt`:**
Because `Sec06_FiniteSpace.Random3DHistory` does not require `H.η` to be `H.mΩ`-measurable,
a finite `2 M r`-point space with measurable left singletons and indivisible right blocks
satisfies `IsPerturbedGacsReifTrajectory` for the identity CA on `Bool`, yet exhibits error
probability `1/2 > d₁ * ε` at `t = 2`! Thus `IsMeasurable3DHistory H` (Definition 2.9 of
the paper) is strictly necessary for Proposition 6.15. -/
theorem not_proposition_6_15_stmt : ¬ Proposition_6_15_Stmt := by
  classical
  intro hProp
  let idTr : DetTr Bool := fun r => r.2.1
  obtain ⟨ε₀, c₁, d₁, hε₀, hc₁, hd₁, hMain⟩ := hProp Bool idTr
  let ε : ℝ := min (ε₀ / 2) (min (1 / 4) (1 / (4 * d₁)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_d1 : d₁ * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * d₁) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hd₁.le
    have hEq : d₁ * (1 / (4 * d₁)) = 1 / 4 := by field_simp [hd₁.ne']
    linarith
  let M : ℕ := Nat.ceil (1 / ε) + 1
  let r : ℕ := Nat.ceil (1 / ε) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hr : 0 < r := Nat.succ_pos _
  have hinvM : 1 / (M : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [div_le_iff₀ hMpos]
    have := (div_le_iff₀ hε_pos).mp h1
    linarith
  have hinvr : 1 / (r : ℝ) ≤ ε := hinvM
  let L : ℕ := 2
  let N : ℕ := max (M * r + 4) (Nat.ceil (Real.exp (2 / c₁)) + 2)
  have hN_pos : 0 < N := by omega
  have hL_pos : 0 < L := by omega
  have hMR_lt_N : M * r + 4 ≤ N := le_max_left _ _
  let m : ℕ := max 1 (Nat.ceil (c₁ * Real.log ((N * L : ℕ) : ℝ)))
  have hm_ge2 : 2 ≤ m := by
    have hexp_lt : Real.exp (2 / c₁) < ((N * L : ℕ) : ℝ) := by
      have h1 : Real.exp (2 / c₁) ≤ (Nat.ceil (Real.exp (2 / c₁)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp (2 / c₁)) + 2 ≤ N := le_max_right _ _
      have h3 : (Nat.ceil (Real.exp (2 / c₁)) + 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      have h4 : (N : ℝ) ≤ ((N * L : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right N hL_pos
      linarith
    have hlog : 2 / c₁ < Real.log ((N * L : ℕ) : ℝ) := by
      rw [← Real.log_exp (2 / c₁)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hmul : 2 < c₁ * Real.log ((N * L : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left hlog hc₁
      have hc : c₁ * (2 / c₁) = 2 := by field_simp [hc₁.ne']
      linarith
    have hceil : 2 ≤ Nat.ceil (c₁ * Real.log ((N * L : ℕ) : ℝ)) := by
      by_contra hlt
      have hle : Nat.ceil (c₁ * Real.log ((N * L : ℕ) : ℝ)) ≤ 1 := by omega
      have hreal : c₁ * Real.log ((N * L : ℕ) : ℝ) ≤ (1 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle)
      linarith
    exact le_trans hceil (le_max_right _ _)
  -- Reference trajectory `ξ = const false`, `ζ = const false`.
  let ξ : DiscreteHistory N Bool := fun _ _ => false
  have hξ : idTr.IsTrajectory ξ := fun _ _ => rfl
  -- Map `(j, k) : Fin M × Fin r` injectively to sites `siteOf j k ≠ (0, 0, 0)` in `Site3D m N`.
  let siteOf : Fin M → Fin r → Site3D m N := fun j k =>
    (0, 0, ((j.1 * r + k.1 + 2 : ℕ) : ZMod N))
  have hsite_inj : ∀ j₁ k₁ j₂ k₂, siteOf j₁ k₁ = siteOf j₂ k₂ → j₁ = j₂ ∧ k₁ = k₂ := by
    intro j₁ k₁ j₂ k₂ heq
    have hz : ((j₁.1 * r + k₁.1 + 2 : ℕ) : ZMod N) = ((j₂.1 * r + k₂.1 + 2 : ℕ) : ZMod N) :=
      congrArg (fun p : Site3D m N => p.2.2) heq
    have hlt1 : j₁.1 * r + k₁.1 + 2 < N := by
      have : j₁.1 * r + k₁.1 < M * r := by
        calc j₁.1 * r + k₁.1 < j₁.1 * r + r := by omega
          _ = (j₁.1 + 1) * r := by ring
          _ ≤ M * r := Nat.mul_le_mul_right r j₁.2
      omega
    have hlt2 : j₂.1 * r + k₂.1 + 2 < N := by
      have : j₂.1 * r + k₂.1 < M * r := by
        calc j₂.1 * r + k₂.1 < j₂.1 * r + r := by omega
          _ = (j₂.1 + 1) * r := by ring
          _ ≤ M * r := Nat.mul_le_mul_right r j₂.2
      omega
    have : NeZero N := ⟨by omega⟩
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hdiv : j₁.1 * r + k₁.1 = j₂.1 * r + k₂.1 := by omega
    have hj : j₁.1 = j₂.1 := by
      have h1 := congrArg (· / r) hdiv
      rw [Nat.mul_comm j₁.1 r, Nat.mul_comm j₂.1 r,
          Nat.mul_add_div hr, Nat.mul_add_div hr,
          Nat.div_eq_of_lt k₁.2, Nat.div_eq_of_lt k₂.2] at h1
      omega
    have hk : k₁.1 = k₂.1 := by rw [hj] at hdiv; omega
    exact ⟨Fin.ext hj, Fin.ext hk⟩
  -- Build the non-measurable `Random3DHistory m N Bool` on `(CounterOmega M r, counterMeasSpace M r)`.
  let ηFun : CounterOmega M r → DiscreteHistory3D m N Bool := fun ω =>
    let j := ω.1
    let k := match ω.2 with | Sum.inl k => k | Sum.inr k => k
    let isLeft := match ω.2 with | Sum.inl _ => true | Sum.inr _ => false
    fun w t =>
      match t with
      | 0 => false
      | 1 => decide (w = siteOf j k)
      | 2 => if isLeft then decide (w = (0, 0, 0)) else false
      | _ + 3 => false
  let _ : MeasurableSpace (CounterOmega M r) := counterMeasSpace M r
  have _ : IsProbabilityMeasure (counterMeasure M r) := counterMeasure_isProb hM hr
  let H : Random3DHistory m N Bool :=
    { Ω := CounterOmega M r
      mΩ := counterMeasSpace M r
      μ := counterMeasure M r
      isProb := counterMeasure_isProb hM hr
      η := ηFun }
  -- Helper: any event in `H.pastSigma 1` cannot distinguish `(j, inl k)` from `(j, inr k)`.
  have hpast1_symm : ∀ E : Set H.Ω, @MeasurableSet H.Ω (H.pastSigma 1) E →
      ∀ (j : Fin M) (k : Fin r), (j, Sum.inl k) ∈ E ↔ (j, Sum.inr k) ∈ E := by
    intro E hE
    refine MeasurableSpace.generateFrom_induction _
      (fun E _ => ∀ (j : Fin M) (k : Fin r), (j, Sum.inl k) ∈ E ↔ (j, Sum.inr k) ∈ E)
      ?_ ?_ ?_ ?_ E hE
    · rintro E ⟨w, u, s, hu, rfl⟩ j k
      have hu01 : u = 0 ∨ u = 1 := by omega
      rcases hu01 with rfl | rfl <;> simp [H, ηFun]
    · intro j k; simp
    · intro A _ ih j k; simp [ih j k]
    · intro f _ ih j k; simp [ih _ j k]
  have hpast0_const : ∀ E : Set H.Ω, @MeasurableSet H.Ω (H.pastSigma 0) E →
      E = ∅ ∨ E = Set.univ := by
    intro E hE
    refine MeasurableSpace.generateFrom_induction _
      (fun E _ => E = ∅ ∨ E = Set.univ) ?_ ?_ ?_ ?_ E hE
    · rintro E ⟨w, u, s, hu, rfl⟩ _
      have hu0 : u = 0 := by omega
      subst hu0
      cases s
      · right; ext ω; simp [H, ηFun]
      · left; ext ω; simp [H, ηFun]
    · exact Or.inl rfl
    · intro A _ ih; rcases ih with rfl | rfl <;> simp
    · intro f _ ih
      by_cases hex : ∃ n, f n = Set.univ
      · rcases hex with ⟨n, hn⟩
        right; ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨n, by rw [hn]; trivial⟩
      · left; ext ω; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro n
        rcases ih n with h0 | h1
        · rw [h0]; exact id
        · exact absurd ⟨n, h1⟩ hex
  -- Verify `IsPerturbedGacsReifTrajectory idTr ε H`!
  have hPert : IsPerturbedGacsReifTrajectory idTr ε H := by
    intro t I cfg E hE
    dsimp only
    by_cases hI : I = ∅
    · subst hI
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.univ_inter,
        Finset.card_empty, pow_zero, one_mul, le_refl]
    cases t with
    | zero =>
      -- At `t = 0`: `prevEv` is nonempty only for `cfg = const false`.
      by_cases hcfg : cfg = fun _ => false
      · subst hcfg
        have hprev : { ω : H.Ω | ∀ w : Site3D m N, H.η ω w 0 = false } = Set.univ := by
          ext ω; simp [H, ηFun]
        rw [hprev, Set.inter_univ, Set.inter_univ]
        rcases hpast0_const E hE with rfl | rfl
        · simp [H]
        · rw [Set.inter_univ, measure_univ, ENNReal.toReal_one, mul_one]
          have hstep0 : gacsReifStep idTr (fun _ : Site3D m N => false) = fun _ => false := by
            funext ⟨i, j, n⟩; simp [gacsReifStep, idTr, maj3]
          rw [hstep0]
          obtain ⟨w₁, hw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hI
          by_cases hcard : I.card = 1
          · have hIeq : I = {w₁} := Finset.card_eq_one.mp hcard |>.elim fun w hw => by
              rw [hw] at hw₁; simp at hw₁; rw [hw, hw₁]
            rw [hcard, pow_one, hIeq]
            by_cases hex : ∃ j k, siteOf j k = w₁
            · rcases hex with ⟨j, k, rfl⟩
              have herr : (⋂ w ∈ ({siteOf j k} : Finset (Site3D m N)),
                  { ω : H.Ω | H.η ω w 1 ≠ false }) = {(j, Sum.inl k), (j, Sum.inr k)} := by
                ext ⟨j', x'⟩
                simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_ofPred_eq,
                  Set.mem_insert_iff, Set.mem_singleton_iff, H, ηFun]
                cases x' with
                | inl k' =>
                  simp only [ne_eq, decide_eq_false_iff_not, not_not, Prod.mk.injEq,
                    Sum.inl.injEq, reduceCtorEq, and_false, or_false]
                  exact ⟨fun h => (hsite_inj j' k' j k h.symm), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
                | inr k' =>
                  simp only [ne_eq, decide_eq_false_iff_not, not_not, Prod.mk.injEq,
                    Sum.inr.injEq, reduceCtorEq, and_false, false_or]
                  exact ⟨fun h => (hsite_inj j' k' j k h.symm), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
              rw [herr]
              change (counterMeasure M r {(j, Sum.inl k), (j, Sum.inr k)}).toReal ≤ ε
              rw [counterMeasure_apply]
              rw [atomSum_eq (F := {(j, some k), (j, none)}) (by
                intro a
                simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff]
                constructor
                · rintro (rfl | rfl)
                  · exact ⟨(j, Sum.inl k), Or.inl rfl, rfl⟩
                  · exact ⟨(j, Sum.inr k), Or.inr rfl, rfl⟩
                · rintro ⟨ω, rfl | rfl, rfl⟩ <;> simp [counterAtom])]
              rw [Finset.sum_pair (by simp)]
              simp only [atomWeight]
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.toReal_ofReal (by positivity)]
              have hle1 : 1 / (2 * (M : ℝ) * (r : ℝ)) ≤ 1 / (2 * (M : ℝ)) := by
                have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
                have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
                have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              have hadd : 1 / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) = 1 / (M : ℝ) := by ring
              linarith [hinvM, hadd]
            · have herr : (⋂ w ∈ ({w₁} : Finset (Site3D m N)),
                  { ω : H.Ω | H.η ω w 1 ≠ false }) = ∅ := by
                ext ⟨j', x'⟩
                simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_ofPred_eq,
                  Set.mem_empty_iff_false, iff_false, not_not, H, ηFun]
                cases x' with
                | inl k' =>
                  simp only [decide_eq_false_iff_not]
                  intro h; exact hex ⟨j', k', h.symm⟩
                | inr k' =>
                  simp only [decide_eq_false_iff_not]
                  intro h; exact hex ⟨j', k', h.symm⟩
              rw [herr, measure_empty, ENNReal.toReal_zero]
              exact hε_pos.le
          · -- `I.card ≥ 2`: at time 1, each `ω` has ONLY ONE site equal to `true`, so `errEv = ∅`!
            have h2 : 2 ≤ I.card := by
              have : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
              omega
            obtain ⟨w₂, hw₂, hne⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) w₁
            have herr : (⋂ w ∈ I, { ω : H.Ω | H.η ω w 1 ≠ false }) = ∅ := by
              ext ⟨j', x'⟩
              simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hall
              have h1 := hall w₁ hw₁
              have h2' := hall w₂ hw₂
              cases x' with
              | inl k' =>
                simp [H, ηFun] at h1 h2'
                exact hne (h2'.trans h1.symm)
              | inr k' =>
                simp [H, ηFun] at h1 h2'
                exact hne (h2'.trans h1.symm)
            rw [herr, measure_empty, ENNReal.toReal_zero]
            exact pow_nonneg hε_pos.le _
      · have hprev : { ω : H.Ω | ∀ w : Site3D m N, H.η ω w 0 = cfg w } = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, H, ηFun]
          intro hall
          exact hcfg (funext fun w => (hall w).symm)
        rw [hprev, Set.inter_empty, Set.inter_empty, measure_empty, ENNReal.toReal_zero, mul_zero]
    | succ t' =>
      cases t' with
      | zero =>
        -- `t = 1`: `prevEv` is nonempty only when `cfg = fun w => decide (w = siteOf j k)`.
        by_cases hex : ∃ j k, cfg = fun w => decide (w = siteOf j k)
        · rcases hex with ⟨j, k, rfl⟩
          have hprev : { ω : H.Ω | ∀ w : Site3D m N, H.η ω w 1 = decide (w = siteOf j k) } =
              {(j, Sum.inl k), (j, Sum.inr k)} := by
            ext ⟨j', x'⟩
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, H, ηFun]
            cases x' with
            | inl k' =>
              simp only [Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false, or_false]
              constructor
              · intro hall
                have h := hall (siteOf j k)
                simp only [decide_true, decide_eq_true_eq] at h
                exact hsite_inj j' k' j k h.symm
              · rintro ⟨rfl, rfl⟩ w; rfl
            | inr k' =>
              simp only [Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or]
              constructor
              · intro hall
                have h := hall (siteOf j k)
                simp only [decide_true, decide_eq_true_eq] at h
                exact hsite_inj j' k' j k h.symm
              · rintro ⟨rfl, rfl⟩ w; rfl
          rw [hprev]
          have hstep1 : gacsReifStep idTr (fun w : Site3D m N => decide (w = siteOf j k)) =
              fun _ => false := gacsReifStep_id_single_true hm_ge2 (siteOf j k)
          rw [hstep1]
          by_cases hmem : (j, Sum.inl k) ∈ E
          · have hmemR : (j, Sum.inr k) ∈ E := (hpast1_symm E hE j k).mp hmem
            have hEprev : E ∩ {(j, Sum.inl k), (j, Sum.inr k)} =
                {(j, Sum.inl k), (j, Sum.inr k)} := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            have hEprev' : (⋂ w ∈ I, { ω : H.Ω | H.η ω w 2 ≠ false }) ∩ E ∩
                {(j, Sum.inl k), (j, Sum.inr k)} =
                (⋂ w ∈ I, { ω : H.Ω | H.η ω w 2 ≠ false }) ∩
                {(j, Sum.inl k), (j, Sum.inr k)} := by
              rw [Set.inter_assoc, hEprev]
            rw [hEprev, hEprev']
            by_cases hI0 : I = {(0, 0, 0)}
            · rw [hI0, Finset.card_singleton, pow_one]
              have hLhs : (⋂ w ∈ ({(0, 0, 0)} : Finset (Site3D m N)),
                  { ω : H.Ω | H.η ω w 2 ≠ false }) ∩ {(j, Sum.inl k), (j, Sum.inr k)} =
                  {(j, Sum.inl k)} := by
                ext ω
                simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_inter_iff,
                  Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨h1, rfl | rfl⟩
                  · rfl
                  · simp [H, ηFun] at h1
                · rintro rfl; exact ⟨by simp [H, ηFun], Or.inl rfl⟩
              rw [hLhs]
              change (counterMeasure M r {(j, Sum.inl k)}).toReal ≤
                ε * (counterMeasure M r {(j, Sum.inl k), (j, Sum.inr k)}).toReal
              rw [counterMeasure_apply, counterMeasure_apply]
              rw [atomSum_eq (F := {(j, some k)}) (by
                    intro a; simp [counterAtom, eq_comm]),
                  atomSum_eq (F := {(j, some k), (j, none)}) (by
                    intro a
                    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
                      Set.mem_singleton_iff]
                    constructor
                    · rintro (rfl | rfl)
                      · exact ⟨(j, Sum.inl k), Or.inl rfl, rfl⟩
                      · exact ⟨(j, Sum.inr k), Or.inr rfl, rfl⟩
                    · rintro ⟨ω, rfl | rfl, rfl⟩ <;> simp [counterAtom]),
                  Finset.sum_singleton, Finset.sum_pair (by simp)]
              simp only [atomWeight]
              rw [ENNReal.toReal_ofReal (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.toReal_ofReal (by positivity)]
              have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
              have hstep : 1 / (2 * (M : ℝ) * (r : ℝ)) = (1 / (r : ℝ)) * (1 / (2 * (M : ℝ))) := by
                ring
              conv_lhs => rw [hstep]
              have hle1 : (1 / (r : ℝ)) * (1 / (2 * (M : ℝ))) ≤ ε * (1 / (2 * (M : ℝ))) :=
                mul_le_mul_of_nonneg_right hinvr (by positivity)
              have hle2 : 1 / (2 * (M : ℝ)) ≤
                  1 / (2 * (M : ℝ) * (r : ℝ)) + 1 / (2 * (M : ℝ)) := by
                linarith [show (0 : ℝ) ≤ 1 / (2 * (M : ℝ) * (r : ℝ)) by positivity]
              exact le_trans hle1 (mul_le_mul_of_nonneg_left hle2 hε_pos.le)
            · -- Some `w₁ ∈ I` with `w₁ ≠ (0, 0, 0)`, so `H.η ω w₁ 2 = false` for all `ω`, hence LHS = ∅!
              have hex_ne : ∃ w₁ ∈ I, w₁ ≠ (0, 0, 0) := by
                by_contra hall
                push Not at hall
                apply hI0
                ext w
                simp only [Finset.mem_singleton]
                constructor
                · exact hall w
                · rintro rfl
                  obtain ⟨w', hw'⟩ := Finset.nonempty_iff_ne_empty.mpr hI
                  rwa [← hall w' hw']
              rcases hex_ne with ⟨w₁, hw₁, hw₁ne⟩
              have hempty : (⋂ w ∈ I, { ω : H.Ω | H.η ω w 2 ≠ false }) ∩
                  {(j, Sum.inl k), (j, Sum.inr k)} = ∅ := by
                ext ω
                simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
                  Set.mem_empty_iff_false, iff_false]
                rintro ⟨h1, rfl | rfl⟩
                · have h := h1 w₁ hw₁; simp [H, ηFun, hw₁ne] at h
                · have h := h1 w₁ hw₁; simp [H, ηFun] at h
              rw [hempty, measure_empty, ENNReal.toReal_zero]
              exact mul_nonneg (pow_nonneg hε_pos.le _) ENNReal.toReal_nonneg
          · have hmemR : (j, Sum.inr k) ∉ E := fun h => hmem ((hpast1_symm E hE j k).mpr h)
            have hempty : E ∩ {(j, Sum.inl k), (j, Sum.inr k)} = ∅ := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨h1, rfl | rfl⟩
              · exact hmem h1
              · exact hmemR h1
            rw [Set.inter_assoc, hempty, Set.inter_empty, measure_empty, ENNReal.toReal_zero,
                mul_zero]
        · have hprev : { ω : H.Ω | ∀ w : Site3D m N, H.η ω w 1 = cfg w } = ∅ := by
            ext ⟨j', x'⟩
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, H, ηFun]
            intro hall
            cases x' with
            | inl k' => exact hex ⟨j', k', funext fun w => (hall w).symm⟩
            | inr k' => exact hex ⟨j', k', funext fun w => (hall w).symm⟩
          rw [hprev, Set.inter_empty, Set.inter_empty, measure_empty, ENNReal.toReal_zero, mul_zero]
      | succ t'' =>
        -- `t ≥ 2`: at time `t + 1 ≥ 3`, `H.η ω w (t + 1) = false` everywhere, AND `H.η ω · t` has at
        -- most one `true` site (`(0, 0, 0)` at `t = 2`, none at `t ≥ 3`), so `gacsReifStep = false`!
        obtain ⟨w₁, hw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hI
        have hempty : (⋂ w ∈ I, { ω : H.Ω | H.η ω w (t'' + 3) ≠ gacsReifStep idTr cfg w }) ∩
            E ∩ { ω : H.Ω | ∀ w : Site3D m N, H.η ω w (t'' + 2) = cfg w } = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨herr, _⟩, hcfg⟩
          have h1 := herr w₁ hw₁
          have hstep : gacsReifStep idTr cfg = fun _ => false := by
            cases t'' with
            | zero =>
              rcases ω with ⟨j', x'⟩
              cases x' with
              | inl k' =>
                have hcf : cfg = fun w : Site3D m N => decide (w = (0, 0, 0)) :=
                  funext fun w => (hcfg w).symm
                rw [hcf]; exact gacsReifStep_id_single_true hm_ge2 (0, 0, 0)
              | inr k' =>
                have hcf : cfg = fun _ : Site3D m N => false := funext fun w => (hcfg w).symm
                rw [hcf]; funext ⟨i, j, n⟩; simp [gacsReifStep, idTr, maj3]
            | succ _ =>
              have hcf : cfg = fun _ : Site3D m N => false := funext fun w => (hcfg w).symm
              rw [hcf]; funext ⟨i, j, n⟩; simp [gacsReifStep, idTr, maj3]
          rw [hstep] at h1
          exact h1 rfl
        rw [hempty, measure_empty, ENNReal.toReal_zero]
        exact mul_nonneg (pow_nonneg hε_pos.le _) ENNReal.toReal_nonneg
  -- Now apply `hMain` at `t = 2`, `w₀ = (0, 0, 0)` and derive `1 / 2 ≤ d₁ * ε ≤ 1 / 4`!
  have hbound := hMain N L hN_pos hL_pos ξ hξ ε hε_pos hε_lt H hPert
    (fun ω w => rfl) 2 (by omega) le_rfl (0, 0, 0)
  have hev : { ω : H.Ω | H.η ω (0, 0, 0) 2 ≠ gacsReifLift (m := m) ξ (0, 0, 0) 2 } =
      { ω : CounterOmega M r | ∃ k, ω.2 = Sum.inl k } := by
    ext ⟨j, x⟩
    cases x <;> simp [H, ηFun, gacsReifLift, ξ]
  rw [hev] at hbound
  change (counterMeasure M r { ω : CounterOmega M r | ∃ k, ω.2 = Sum.inl k }).toReal ≤ d₁ * ε at hbound
  rw [counterMeasure_apply] at hbound
  rw [atomSum_eq (F := Finset.univ.image (fun p : Fin M × Fin r => (p.1, some p.2))) (by
    rintro ⟨j, ok⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j', k'⟩, hEq⟩
      simp only [Prod.mk.injEq] at hEq
      exact ⟨(j', Sum.inl k'), ⟨k', rfl⟩, by simp [counterAtom, hEq.1, hEq.2]⟩
    · rintro ⟨⟨j', x'⟩, ⟨k', hx'⟩, hEq⟩
      dsimp only at hx'
      subst hx'
      simp only [counterAtom, Prod.mk.injEq] at hEq
      exact ⟨(j', k'), by simp [hEq.1, hEq.2]⟩)] at hbound
  rw [Finset.sum_image (by
      rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact Prod.ext h.1 h.2)] at hbound
  simp only [atomWeight, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul] at hbound
  rw [← ENNReal.ofReal_natCast (M * r), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at hbound
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf : ((M * r : ℕ) : ℝ) * (1 / (2 * (M : ℝ) * (r : ℝ))) = 1 / 2 := by
    push_cast; field_simp
  rw [hhalf] at hbound
  linarith

end Counterexample

/-! ### 2. Measurable 3D Random Histories & Fault-Set Measure Bound (`prob_faultEvent_le`) -/

section FaultMeasure

/-- Standard measurability of a 3D random history (Definition 2.9): every cylinder event
`{ω | η ω w t = s}` is measurable in `H.mΩ`. -/
def IsMeasurable3DHistory {m N : ℕ} {S : Type*} (H : Random3DHistory m N S) : Prop :=
  ∀ (w : Site3D m N) (t : ℕ) (s : S), MeasurableSet { ω | H.η ω w t = s }

theorem pastSigma_le_of_isMeasurable {m N : ℕ} {S : Type*} {H : Random3DHistory m N S}
    (hM : IsMeasurable3DHistory H) (t : ℕ) : H.pastSigma t ≤ H.mΩ := by
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨w, u, s, _, rfl⟩
  exact hM w u s

/-- Fault predicate at space-time point `(w, t)` (`t ≥ 1`): `η(w, t)` deviates from
`gacsReifStep Tr (η · (t - 1)) w`. -/
def IsFault {S : Type*} [DecidableEq S] (Tr : DetTr S) {m N : ℕ}
    (ζ : DiscreteHistory3D m N S) (w : Site3D m N) (t : ℕ) : Prop :=
  1 ≤ t ∧ ζ w t ≠ gacsReifStep Tr (fun u => ζ u (t - 1)) w

/-- Event that every space-time point `p ∈ F` is a fault in `H`. -/
def FaultEvent {S : Type*} [DecidableEq S] (Tr : DetTr S) {m N : ℕ}
    (H : Random3DHistory m N S) (F : Finset (Site3D m N × ℕ)) : Set H.Ω :=
  { ω | ∀ p ∈ F, IsFault Tr (H.η ω) p.1 p.2 }

theorem measurableSet_pastSigma_siteEq {m N : ℕ} {S : Type*} (H : Random3DHistory m N S)
    {w : Site3D m N} {u T : ℕ} (hu : u ≤ T) (s : S) :
    @MeasurableSet H.Ω (H.pastSigma T) { ω | H.η ω w u = s } :=
  MeasurableSpace.measurableSet_generateFrom ⟨w, u, s, hu, rfl⟩

theorem measurableSet_pastSigma_faultEvent {S : Type*} [Fintype S] [DecidableEq S]
    (Tr : DetTr S) {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (H : Random3DHistory m N S) {T : ℕ} (F : Finset (Site3D m N × ℕ))
    (hF : ∀ p ∈ F, 1 ≤ p.2 ∧ p.2 ≤ T) :
    @MeasurableSet H.Ω (H.pastSigma T) (FaultEvent Tr H F) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have heq : FaultEvent Tr H F =
      ⋂ p ∈ F, ⋃ cfg : Site3D m N → S,
        ((⋂ w : Site3D m N, { ω | H.η ω w (p.2 - 1) = cfg w }) ∩
          { ω | H.η ω p.1 p.2 = gacsReifStep Tr cfg p.1 }ᶜ) := by
    ext ω
    simp only [FaultEvent, IsFault, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · intro h p hp
      have hp1 := (h p hp).1
      have hp2 := (h p hp).2
      exact ⟨fun w => H.η ω w (p.2 - 1), fun _ => rfl, hp2⟩
    · intro h p hp
      rcases h p hp with ⟨cfg, hcfg, hne⟩
      have hcfg_eq : (fun w => H.η ω w (p.2 - 1)) = cfg := funext hcfg
      rw [hcfg_eq]
      exact ⟨(hF p hp).1, hne⟩
  rw [heq]
  refine @MeasurableSet.biInter _ _ (H.pastSigma T) _ _ (Finset.countable_toSet F) fun p hp => ?_
  refine @MeasurableSet.iUnion _ _ (H.pastSigma T) _ _ fun cfg => ?_
  refine @MeasurableSet.inter _ (H.pastSigma T) _ _ ?_ ?_
  · refine @MeasurableSet.iInter _ _ (H.pastSigma T) _ _ fun w => ?_
    exact measurableSet_pastSigma_siteEq H (by have := (hF p hp).2; omega) (cfg w)
  · exact @MeasurableSet.compl _ _ (H.pastSigma T)
      (measurableSet_pastSigma_siteEq H (hF p hp).2 (gacsReifStep Tr cfg p.1))

/-- **Fault-Set Probability Bound (`prob_faultEvent_le`):**
For any measurable `ε`-perturbed Gács–Reif trajectory `H` (`0 < m`, `0 < N`, `0 ≤ ε`) and any
finite set `F` of space-time points with times `≥ 1`,
`(H.μ (FaultEvent Tr H F)).toReal ≤ ε ^ F.card`. -/
theorem prob_faultEvent_le {S : Type*} [Fintype S] [DecidableEq S]
    (Tr : DetTr S) {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (H : Random3DHistory m N S)
    (hMeas : IsMeasurable3DHistory H)
    (hPert : IsPerturbedGacsReifTrajectory Tr ε H) :
    ∀ (T : ℕ) (F : Finset (Site3D m N × ℕ)),
      (∀ p ∈ F, 1 ≤ p.2 ∧ p.2 ≤ T) →
      (H.μ (FaultEvent Tr H F)).toReal ≤ ε ^ F.card := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  intro T
  induction T with
  | zero =>
    intro F hF
    have hF0 : F = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hF p hp; omega
    subst hF0
    have hu : FaultEvent Tr H ∅ = Set.univ := by ext ω; simp [FaultEvent]
    rw [hu, measure_univ, ENNReal.toReal_one, Finset.card_empty, pow_zero]
  | succ T ih =>
    intro F hF
    let F_prev : Finset (Site3D m N × ℕ) := F.filter fun p => p.2 ≤ T
    let F_top : Finset (Site3D m N × ℕ) := F.filter fun p => p.2 = T + 1
    let I : Finset (Site3D m N) := F_top.image Prod.fst
    have hcard_I : I.card = F_top.card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq heq
      simp only [F_top, Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext heq (hp.2.trans hq.2.symm)
    have hF_disj : Disjoint F_prev F_top := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [F_prev, F_top, Finset.mem_filter] at h1 h2; omega
    have hF_union : F_prev ∪ F_top = F := by
      ext p
      simp only [Finset.mem_union, F_prev, F_top, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases hle : p.2 ≤ T
        · exact Or.inl ⟨hp, hle⟩
        · have := (hF p hp).2; exact Or.inr ⟨hp, by omega⟩
    have hF_card : F.card = F_prev.card + I.card := by
      rw [← hF_union, Finset.card_union_of_disjoint hF_disj, hcard_I]
    have hFprev_bound : ∀ p ∈ F_prev, 1 ≤ p.2 ∧ p.2 ≤ T := by
      intro p hp; simp only [F_prev, Finset.mem_filter] at hp; exact ⟨(hF p hp.1).1, hp.2⟩
    let E : Set H.Ω := FaultEvent Tr H F_prev
    have hE_past : @MeasurableSet H.Ω (H.pastSigma T) E :=
      measurableSet_pastSigma_faultEvent Tr hm hN H F_prev hFprev_bound
    have hE_mΩ : MeasurableSet E := pastSigma_le_of_isMeasurable hMeas T E hE_past
    let prevEv : (Site3D m N → S) → Set H.Ω := fun cfg => { ω | ∀ w, H.η ω w T = cfg w }
    let errEv : (Site3D m N → S) → Set H.Ω := fun cfg =>
      ⋂ w ∈ I, { ω | H.η ω w (T + 1) ≠ gacsReifStep Tr cfg w }
    have hprev_meas : ∀ cfg, MeasurableSet (prevEv cfg) := by
      intro cfg
      have h : prevEv cfg = ⋂ w : Site3D m N, { ω | H.η ω w T = cfg w } := by
        ext ω; simp [prevEv]
      rw [h]
      exact MeasurableSet.iInter fun w => hMeas w T (cfg w)
    have hprev_disj : Pairwise fun cfg₁ cfg₂ => Disjoint (prevEv cfg₁) (prevEv cfg₂) := by
      intro cfg₁ cfg₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (funext fun w => (h1 w).symm.trans (h2 w))
    have hprev_univ : (⋃ cfg : Site3D m N → S, prevEv cfg) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨fun w => H.η ω w T, fun _ => rfl⟩
    have hsplit : FaultEvent Tr H F = ⋃ cfg : Site3D m N → S, (errEv cfg ∩ E ∩ prevEv cfg) := by
      ext ω
      simp only [FaultEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        errEv, E, prevEv, Set.mem_iInter]
      constructor
      · intro h
        refine ⟨fun w => H.η ω w T, ⟨⟨fun w hw => ?_, fun p hp => h p (Finset.mem_of_mem_filter p hp)⟩,
          fun _ => rfl⟩⟩
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        simp only [F_top, Finset.mem_filter] at hp
        have hf := (h p hp.1).2
        rw [hp.2] at hf
        simpa using hf
      · rintro ⟨cfg, ⟨⟨herr, hEp⟩, hcfg⟩⟩ p hp
        have hcfg_eq : (fun w => H.η ω w T) = cfg := funext hcfg
        have hp_le := (hF p hp).2
        by_cases hle : p.2 ≤ T
        · exact hEp p (Finset.mem_filter.mpr ⟨hp, hle⟩)
        · have heq : p.2 = T + 1 := by omega
          have hw : p.1 ∈ I := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩, rfl⟩
          have hne := herr p.1 hw
          refine ⟨(hF p hp).1, ?_⟩
          rw [heq]; simpa [hcfg_eq] using hne
    have hsubadd : H.μ (FaultEvent Tr H F) ≤ ∑ cfg : Site3D m N → S, H.μ (errEv cfg ∩ E ∩ prevEv cfg) := by
      rw [hsplit]
      have h1 := measure_iUnion_fintype_le H.μ (fun cfg => errEv cfg ∩ E ∩ prevEv cfg)
      simpa using h1
    have htoReal_le : (H.μ (FaultEvent Tr H F)).toReal ≤
        ∑ cfg : Site3D m N → S, (H.μ (errEv cfg ∩ E ∩ prevEv cfg)).toReal := by
      rw [← ENNReal.toReal_sum (fun cfg _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hsubadd
    have hE_sum : ∑ cfg : Site3D m N → S, (H.μ (E ∩ prevEv cfg)).toReal = (H.μ E).toReal := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      congr 1
      have hdisjE : Set.PairwiseDisjoint (Finset.univ : Finset (Site3D m N → S))
          (fun cfg => E ∩ prevEv cfg) := by
        intro c₁ _ c₂ _ hne
        exact (hprev_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [← measure_biUnion_finset hdisjE (fun cfg _ => hE_mΩ.inter (hprev_meas cfg))]
      congr 1
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
      exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨fun w => H.η ω w T, h1, fun _ => rfl⟩⟩
    calc (H.μ (FaultEvent Tr H F)).toReal
        ≤ ∑ cfg : Site3D m N → S, (H.μ (errEv cfg ∩ E ∩ prevEv cfg)).toReal := htoReal_le
      _ ≤ ∑ cfg : Site3D m N → S, ε ^ I.card * (H.μ (E ∩ prevEv cfg)).toReal := by
          refine Finset.sum_le_sum fun cfg _ => hPert T I cfg E hE_past
      _ = ε ^ I.card * ∑ cfg : Site3D m N → S, (H.μ (E ∩ prevEv cfg)).toReal := by
          rw [Finset.mul_sum]
      _ = ε ^ I.card * (H.μ E).toReal := by rw [hE_sum]
      _ ≤ ε ^ I.card * ε ^ F_prev.card :=
          mul_le_mul_of_nonneg_left (ih F_prev hFprev_bound) (pow_nonneg hε _)
      _ = ε ^ F.card := by rw [hF_card, pow_add, mul_comm]

end FaultMeasure

/-! ### 3. Polar Functionals, Causal Arrows & Forks, and Explanation-Tree Refinement -/

section ExplanationTree

/-- Universal-cover space-time vertex `(a, b, u, t) ∈ ℤ × ℤ × ZMod N × ℕ`. -/
abbrev LiftV (N : ℕ) : Type := ℤ × ℤ × ZMod N × ℕ

/-- Projection from the universal cover `LiftV N` onto the finite torus `Site3D m N × ℕ`. -/
def projLift (m N : ℕ) (v : LiftV N) : Site3D m N × ℕ :=
  (((v.1 : ZMod m), (v.2.1 : ZMod m), v.2.2.1), v.2.2.2)

/-- The three balanced Toom polar functionals (`L₁ + L₂ + L₃ = 0` identically):
- `L1(a, b, u, t) = -3a - t`
- `L2(a, b, u, t) = -3b - t`
- `L3(a, b, u, t) = 3a + 3b + 2t`. -/
def L1 {N : ℕ} (v : LiftV N) : ℤ := -3 * v.1 - (v.2.2.2 : ℤ)
def L2 {N : ℕ} (v : LiftV N) : ℤ := -3 * v.2.1 - (v.2.2.2 : ℤ)
def L3 {N : ℕ} (v : LiftV N) : ℤ := 3 * v.1 + 3 * v.2.1 + 2 * (v.2.2.2 : ℤ)

theorem L_sum_zero {N : ℕ} (v : LiftV N) : L1 v + L2 v + L3 v = 0 := by
  unfold L1 L2 L3; ring

/-- Polar span of a triple of poles `(v₁, v₂, v₃)`: `L1(v₁) + L2(v₂) + L3(v₃)`. -/
def polarSpan {N : ℕ} (v₁ v₂ v₃ : LiftV N) : ℤ :=
  L1 v₁ + L2 v₂ + L3 v₃

theorem polarSpan_self {N : ℕ} (v : LiftV N) : polarSpan v v v = 0 :=
  L_sum_zero v

/-- Causal backward arrow `v → w`: `w.t + 1 = v.t`, `(w.a - v.a, w.b - v.b) ∈ {(0,0), (0,1), (1,0)}`,
and `w.u - v.u ∈ {-1, 0, 1}`. -/
def IsArrow {N : ℕ} (v w : LiftV N) : Prop :=
  w.2.2.2 + 1 = v.2.2.2 ∧
  ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨ (w.1 = v.1 ∧ w.2.1 = v.2.1 + 1) ∨
    (w.1 = v.1 + 1 ∧ w.2.1 = v.2.1)) ∧
  (w.2.2.1 = v.2.2.1 - 1 ∨ w.2.2.1 = v.2.2.1 ∨ w.2.2.1 = v.2.2.1 + 1)

/-- Horizontal fork `{v, w}`: same `(u, t)` and `(w.a - v.a, w.b - v.b) ∈ H - H \ {(0, 0)}`. -/
def IsFork {N : ℕ} (v w : LiftV N) : Prop :=
  w.2.2.2 = v.2.2.2 ∧
  w.2.2.1 = v.2.2.1 ∧
  ((w.1 = v.1 + 1 ∧ w.2.1 = v.2.1) ∨
   (w.1 = v.1 - 1 ∧ w.2.1 = v.2.1) ∨
   (w.1 = v.1 ∧ w.2.1 = v.2.1 + 1) ∨
   (w.1 = v.1 ∧ w.2.1 = v.2.1 - 1) ∨
   (w.1 = v.1 + 1 ∧ w.2.1 = v.2.1 - 1) ∨
   (w.1 = v.1 - 1 ∧ w.2.1 = v.2.1 + 1))

theorem IsFork.symm {N : ℕ} {v w : LiftV N} (h : IsFork v w) : IsFork w v := by
  rcases h with ⟨ht, hu, hd⟩
  refine ⟨ht.symm, hu.symm, ?_⟩
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))

/-- **Key Fork Span Lower Bound:** For any fork `{w₁, w₂}` and any choice of three vertices
`r₁, r₂, r₃ ∈ {w₁, w₂}`, `polarSpan r₁ r₂ r₃ ≥ -3`. -/
theorem fork_polarSpan_ge_neg_three {N : ℕ} {w₁ w₂ r₁ r₂ r₃ : LiftV N}
    (hf : IsFork w₁ w₂)
    (hr₁ : r₁ = w₁ ∨ r₁ = w₂) (hr₂ : r₂ = w₁ ∨ r₂ = w₂) (hr₃ : r₃ = w₁ ∨ r₃ = w₂) :
    -3 ≤ polarSpan r₁ r₂ r₃ := by
  rcases hf with ⟨ht, _, hd⟩
  rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> rcases hr₃ with rfl | rfl <;>
  · unfold polarSpan L1 L2 L3
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Key Polar Advance Lemma:** If `w₁, w₂` are two distinct Toom predecessors of `v` in the
same plane (`IsArrow v w₁`, `IsArrow v w₂`, `IsFork w₁ w₂`), then for EACH polar direction
`k ∈ {1, 2, 3}`, at least one of `{w₁, w₂}` strictly advances `L_k` by `+1`! -/
theorem exists_polar_advance {N : ℕ} {v w₁ w₂ : LiftV N}
    (ha₁ : IsArrow v w₁) (ha₂ : IsArrow v w₂) (hf : IsFork w₁ w₂) :
    (∃ p, (p = w₁ ∨ p = w₂) ∧ L1 p = L1 v + 1) ∧
    (∃ p, (p = w₁ ∨ p = w₂) ∧ L2 p = L2 v + 1) ∧
    (∃ p, (p = w₁ ∨ p = w₂) ∧ L3 p = L3 v + 1) := by
  rcases ha₁ with ⟨ht1, hxy1, _⟩
  rcases ha₂ with ⟨ht2, hxy2, _⟩
  rcases hf with ⟨_, _, hfd⟩
  unfold L1 L2 L3
  rcases hxy1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
  rcases hxy2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exfalso; rcases hfd with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · exact ⟨⟨w₁, Or.inl rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩, ⟨w₂, Or.inr rfl, by omega⟩⟩
  · exact ⟨⟨w₁, Or.inl rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩, ⟨w₂, Or.inr rfl, by omega⟩⟩
  · exact ⟨⟨w₂, Or.inr rfl, by omega⟩, ⟨w₂, Or.inr rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩⟩
  · exfalso; rcases hfd with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · exact ⟨⟨w₁, Or.inl rfl, by omega⟩, ⟨w₂, Or.inr rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩⟩
  · exact ⟨⟨w₂, Or.inr rfl, by omega⟩, ⟨w₂, Or.inr rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩⟩
  · exact ⟨⟨w₂, Or.inr rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩, ⟨w₁, Or.inl rfl, by omega⟩⟩
  · exfalso; rcases hfd with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Undirected edge relation generated by a finite set of directed edges `E`. -/
def EdgeStep {α : Type*} (E : Finset (α × α)) (x y : α) : Prop :=
  (x, y) ∈ E ∨ (y, x) ∈ E

/-- Undirected reachability in a finite edge set `E`. -/
def EdgeReach {α : Type*} (E : Finset (α × α)) (x y : α) : Prop :=
  Relation.ReflTransGen (EdgeStep E) x y

theorem edgeReach_refl {α : Type*} (E : Finset (α × α)) (x : α) : EdgeReach E x x :=
  Relation.ReflTransGen.refl

theorem edgeReach_symm {α : Type*} {E : Finset (α × α)} {x y : α}
    (h : EdgeReach E x y) : EdgeReach E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (by rcases hstep with h1 | h2; exact Or.inr h1; exact Or.inl h2) ih

theorem edgeReach_trans {α : Type*} {E : Finset (α × α)} {x y z : α}
    (h1 : EdgeReach E x y) (h2 : EdgeReach E y z) : EdgeReach E x z :=
  Relation.ReflTransGen.trans h1 h2

theorem edgeReach_mono {α : Type*} {E₁ E₂ : Finset (α × α)} (hsub : E₁ ⊆ E₂) {x y : α}
    (h : EdgeReach E₁ x y) : EdgeReach E₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (by rcases hstep with h1 | h2; exact Or.inl (hsub h1); exact Or.inr (hsub h2))

theorem edgeReach_of_mem {α : Type*} {E : Finset (α × α)} {x y : α} (h : (x, y) ∈ E) :
    EdgeReach E x y :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Undirected adjacency in the arrow-only cause graph restricted to cluster `C`. -/
def CauseAdj {N : ℕ} (isFault : LiftV N → Prop) (predPair : LiftV N → LiftV N × LiftV N)
    (C : Finset (LiftV N)) (x y : LiftV N) : Prop :=
  x ∈ C ∧ y ∈ C ∧
  ((¬ isFault x ∧ (y = (predPair x).1 ∨ y = (predPair x).2)) ∨
   (¬ isFault y ∧ (x = (predPair y).1 ∨ x = (predPair y).2)))

theorem causeAdj_symm {N : ℕ} {isFault : LiftV N → Prop} {predPair : LiftV N → LiftV N × LiftV N}
    {C : Finset (LiftV N)} {x y : LiftV N} (h : CauseAdj isFault predPair C x y) :
    CauseAdj isFault predPair C y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem causeReach_symm {N : ℕ} {isFault : LiftV N → Prop} {predPair : LiftV N → LiftV N × LiftV N}
    {C : Finset (LiftV N)} {x y : LiftV N}
    (h : Relation.ReflTransGen (CauseAdj isFault predPair C) x y) :
    Relation.ReflTransGen (CauseAdj isFault predPair C) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (causeAdj_symm hstep) ih

/-- **Core Polar Explanation-Tree Refinement Theorem (Gács `arXiv:2105.05968`, Section 3):**
For any nonempty finite cluster `C ⊆ LiftV N` that is downward-closed and connected in the
arrow-only cause graph (where every non-fault `x ∈ C` has two predecessors `predPair x` forming
a fork of arrows), and ANY three poles `v₁, v₂, v₃ ∈ C`, there exist:
- a nonempty fault subset `S ⊆ C` (`∀ f ∈ S, isFault f`),
- arrows `A_E` (each `IsArrow` with endpoints in `C`),
- forks `F_E` (each `IsFork` with endpoints in `C`),
such that:
1. `{v₁, v₂, v₃} ∪ S` is connected in `A_E ∪ F_E`,
2. `F_E.card ≤ S.card - 1`, and
3. `(A_E.card : ℤ) ≤ - polarSpan v₁ v₂ v₃ + 3 * (F_E.card : ℤ)`. -/
theorem refine_cluster {N : ℕ} (isFault : LiftV N → Prop) (predPair : LiftV N → LiftV N × LiftV N)
    (hPred : ∀ x, ¬ isFault x → 1 ≤ x.2.2.2 →
      IsArrow x (predPair x).1 ∧ IsArrow x (predPair x).2 ∧ IsFork (predPair x).1 (predPair x).2) :
    ∀ (n : ℕ) (C : Finset (LiftV N)),
      C.card = n →
      C.Nonempty →
      (∀ x ∈ C, 1 ≤ x.2.2.2) →
      (∀ x ∈ C, ¬ isFault x → (predPair x).1 ∈ C ∧ (predPair x).2 ∈ C) →
      (∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (CauseAdj isFault predPair C) x y) →
      ∀ v₁ v₂ v₃ : LiftV N, v₁ ∈ C → v₂ ∈ C → v₃ ∈ C →
      ∃ (S : Finset (LiftV N)) (A_E F_E : Finset (LiftV N × LiftV N)),
        S.Nonempty ∧
        (∀ f ∈ S, f ∈ C ∧ isFault f) ∧
        (∀ e ∈ A_E, e.1 ∈ C ∧ e.2 ∈ C ∧ IsArrow e.1 e.2) ∧
        (∀ e ∈ F_E, e.1 ∈ C ∧ e.2 ∈ C ∧ IsFork e.1 e.2) ∧
        (∀ x ∈ ({v₁, v₂, v₃} : Finset (LiftV N)) ∪ S,
          ∀ y ∈ ({v₁, v₂, v₃} : Finset (LiftV N)) ∪ S, EdgeReach (A_E ∪ F_E) x y) ∧
        F_E.card ≤ S.card - 1 ∧
        (A_E.card : ℤ) ≤ - polarSpan v₁ v₂ v₃ + 3 * (F_E.card : ℤ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hcard hne hpos hdown hconn v₁ v₂ v₃ hv₁ hv₂ hv₃
    -- Pick a vertex `v ∈ C` maximizing time `x.2.2.2`.
    obtain ⟨v, hvC, hvMax⟩ := C.exists_max_image (fun x : LiftV N => x.2.2.2) hne
    -- Case 1: `v` is a fault. Then `v` has degree 0 in `C`, so `C = {v}`!
    by_cases hvF : isFault v
    · have hC_eq : ∀ x ∈ C, x = v := by
        intro x hxC
        rcases Relation.ReflTransGen.cases_head (hconn v hvC x hxC) with hxv | ⟨y, hfirst, _⟩
        · exact hxv.symm
        · exfalso
          rcases hfirst with ⟨_, hyC, ⟨hnf, _⟩ | ⟨hnfy, hxy⟩⟩
          · exact hnf hvF
          · have hypos := hpos y hyC
            have hpa := hPred y hnfy hypos
            have hle := hvMax y hyC
            rcases hxy with h | h
            · have := hpa.1.1; rw [← h] at this; omega
            · have := hpa.2.1.1; rw [← h] at this; omega
      have h1 : v₁ = v := hC_eq v₁ hv₁
      have h2 : v₂ = v := hC_eq v₂ hv₂
      have h3 : v₃ = v := hC_eq v₃ hv₃
      rw [h1, h2, h3]
      refine ⟨{v}, ∅, ∅, Finset.singleton_nonempty v, ?_, by simp, by simp, ?_, by simp, ?_⟩
      · intro f hf; simp at hf; subst hf; exact ⟨hvC, hvF⟩
      · intro x hx y hy
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hx' : x = v := by rcases hx with (rfl | rfl | rfl) | rfl <;> rfl
        have hy' : y = v := by rcases hy with (rfl | rfl | rfl) | rfl <;> rfl
        rw [hx', hy']; exact edgeReach_refl _ _
      · simp [polarSpan_self]
    · -- Case 2: `v` is NOT a fault. Let `w₁, w₂` be its two predecessors in `C \ {v}`!
      set w₁ := (predPair v).1
      set w₂ := (predPair v).2
      have ⟨ha₁, ha₂, hfork⟩ := hPred v hvF (hpos v hvC)
      have ⟨hw₁C, hw₂C⟩ := hdown v hvC hvF
      have hw₁_ne : w₁ ≠ v := fun h => by
        have h1 : w₁.2.2.2 + 1 = v.2.2.2 := ha₁.1
        rw [h] at h1; omega
      have hw₂_ne : w₂ ≠ v := fun h => by
        have h2 : w₂.2.2.2 + 1 = v.2.2.2 := ha₂.1
        rw [h] at h2; omega
      let C' : Finset (LiftV N) := C.erase v
      have hC'_card : C'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvC
      have hw₁C' : w₁ ∈ C' := Finset.mem_erase.mpr ⟨hw₁_ne, hw₁C⟩
      have hw₂C' : w₂ ∈ C' := Finset.mem_erase.mpr ⟨hw₂_ne, hw₂C⟩
      have hC'_pos : ∀ x ∈ C', 1 ≤ x.2.2.2 := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
      have hC'_down : ∀ x ∈ C', ¬ isFault x → (predPair x).1 ∈ C' ∧ (predPair x).2 ∈ C' := by
        intro x hx hnf
        have hxC := Finset.mem_of_mem_erase hx
        have ⟨h1, h2⟩ := hdown x hxC hnf
        have ⟨hpa1, hpa2, _⟩ := hPred x hnf (hpos x hxC)
        have hxle := hvMax x hxC
        exact ⟨Finset.mem_erase.mpr ⟨fun he => by rw [he] at hpa1; have := hpa1.1; omega, h1⟩,
               Finset.mem_erase.mpr ⟨fun he => by rw [he] at hpa2; have := hpa2.1; omega, h2⟩⟩
      -- Every `x ∈ C'` is connected in `C'` to EITHER `w₁` OR `w₂`!
      have hC'_two_comp : ∀ x ∈ C',
          Relation.ReflTransGen (CauseAdj isFault predPair C') w₁ x ∨
          Relation.ReflTransGen (CauseAdj isFault predPair C') w₂ x := by
        intro x hx
        have hxC := Finset.mem_of_mem_erase hx
        -- Induct on a path in `C` from `v` to `x`!
        have hpath := hconn v hvC x hxC
        -- Prove for any `y ∈ C` reachable from `v` in `C`: either `y = v`, or reachable from `w₁`/`w₂` in `C'`.
        suffices ∀ y, Relation.ReflTransGen (CauseAdj isFault predPair C) v y →
            y = v ∨
            Relation.ReflTransGen (CauseAdj isFault predPair C') w₁ y ∨
            Relation.ReflTransGen (CauseAdj isFault predPair C') w₂ y by
          rcases this x hpath with heq | h12
          · exact absurd heq (Finset.ne_of_mem_erase hx)
          · exact h12
        intro y hy
        induction hy with
        | refl => exact Or.inl rfl
        | @tail a b _ hab iha =>
          by_cases hb : b = v
          · exact Or.inl hb
          · rcases iha with rfl | h1 | h2
            · -- Step directly from `v` to `b`: since `v` is max-time, `b` must be `w₁` or `w₂`!
              rcases hab with ⟨_, hbC, ⟨_, hbw⟩ | ⟨hnfb, hvb⟩⟩
              · rcases hbw with rfl | rfl
                · exact Or.inr (Or.inl Relation.ReflTransGen.refl)
                · exact Or.inr (Or.inr Relation.ReflTransGen.refl)
              · exfalso
                have hpa := hPred b hnfb (hpos b hbC)
                have hle := hvMax b hbC
                rcases hvb with h | h
                · have := hpa.1.1; rw [← h] at this; omega
                · have := hpa.2.1.1; rw [← h] at this; omega
            · have ha_ne : a ≠ v := by
                intro hav
                have haC' : a ∈ C' := by
                  cases h1 with
                  | refl => exact hw₁C'
                  | tail _ hlast => exact hlast.2.1
                rw [hav] at haC'
                exact (Finset.notMem_erase v C) haC'
              have hab' : CauseAdj isFault predPair C' a b :=
                ⟨Finset.mem_erase.mpr ⟨ha_ne, hab.1⟩, Finset.mem_erase.mpr ⟨hb, hab.2.1⟩, hab.2.2⟩
              exact Or.inr (Or.inl (Relation.ReflTransGen.tail h1 hab'))
            · have ha_ne : a ≠ v := by
                intro hav
                have haC' : a ∈ C' := by
                  cases h2 with
                  | refl => exact hw₂C'
                  | tail _ hlast => exact hlast.2.1
                rw [hav] at haC'
                exact (Finset.notMem_erase v C) haC'
              have hab' : CauseAdj isFault predPair C' a b :=
                ⟨Finset.mem_erase.mpr ⟨ha_ne, hab.1⟩, Finset.mem_erase.mpr ⟨hb, hab.2.1⟩, hab.2.2⟩
              exact Or.inr (Or.inr (Relation.ReflTransGen.tail h2 hab'))
      -- Choose advancing predecessors `p₁, p₂, p₃ ∈ {w₁, w₂}` for `L1, L2, L3`!
      obtain ⟨⟨p₁, hp₁w, hp₁L⟩, ⟨p₂, hp₂w, hp₂L⟩, ⟨p₃, hp₃w, hp₃L⟩⟩ :=
        exists_polar_advance ha₁ ha₂ hfork
      let v₁' : LiftV N := if v₁ = v then p₁ else v₁
      let v₂' : LiftV N := if v₂ = v then p₂ else v₂
      let v₃' : LiftV N := if v₃ = v then p₃ else v₃
      have hv₁'C' : v₁' ∈ C' := by
        dsimp [v₁']; split_ifs with h
        · rcases hp₁w with rfl | rfl <;> assumption
        · exact Finset.mem_erase.mpr ⟨h, hv₁⟩
      have hv₂'C' : v₂' ∈ C' := by
        dsimp [v₂']; split_ifs with h
        · rcases hp₂w with rfl | rfl <;> assumption
        · exact Finset.mem_erase.mpr ⟨h, hv₂⟩
      have hv₃'C' : v₃' ∈ C' := by
        dsimp [v₃']; split_ifs with h
        · rcases hp₃w with rfl | rfl <;> assumption
        · exact Finset.mem_erase.mpr ⟨h, hv₃⟩
      let m : ℕ := (if v₁ = v then 1 else 0) + (if v₂ = v then 1 else 0) + (if v₃ = v then 1 else 0)
      have hspan_adv : polarSpan v₁' v₂' v₃' = polarSpan v₁ v₂ v₃ + (m : ℤ) := by
        have hL1 : L1 v₁' = L1 v₁ + (if v₁ = v then (1 : ℤ) else 0) := by
          dsimp only [v₁']; split_ifs with h
          · rw [h, hp₁L]
          · simp
        have hL2 : L2 v₂' = L2 v₂ + (if v₂ = v then (1 : ℤ) else 0) := by
          dsimp only [v₂']; split_ifs with h
          · rw [h, hp₂L]
          · simp
        have hL3 : L3 v₃' = L3 v₃ + (if v₃ = v then (1 : ℤ) else 0) := by
          dsimp only [v₃']; split_ifs with h
          · rw [h, hp₃L]
          · simp
        unfold polarSpan
        dsimp only [m]
        simp only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
        linarith
      -- Helper to lift an explanation of `(v₁', v₂', v₃')` inside `C'` up to `(v₁, v₂, v₃)` in `C`!
      have hLift : ∀ (S : Finset (LiftV N)) (A_E F_E : Finset (LiftV N × LiftV N)),
          S.Nonempty →
          (∀ f ∈ S, f ∈ C' ∧ isFault f) →
          (∀ e ∈ A_E, e.1 ∈ C' ∧ e.2 ∈ C' ∧ IsArrow e.1 e.2) →
          (∀ e ∈ F_E, e.1 ∈ C' ∧ e.2 ∈ C' ∧ IsFork e.1 e.2) →
          (∀ x ∈ ({v₁', v₂', v₃'} : Finset (LiftV N)) ∪ S,
            ∀ y ∈ ({v₁', v₂', v₃'} : Finset (LiftV N)) ∪ S, EdgeReach (A_E ∪ F_E) x y) →
          F_E.card ≤ S.card - 1 →
          (A_E.card : ℤ) ≤ - polarSpan v₁' v₂' v₃' + 3 * (F_E.card : ℤ) →
          ∃ (S' : Finset (LiftV N)) (A_E' F_E' : Finset (LiftV N × LiftV N)),
            S'.Nonempty ∧
            (∀ f ∈ S', f ∈ C ∧ isFault f) ∧
            (∀ e ∈ A_E', e.1 ∈ C ∧ e.2 ∈ C ∧ IsArrow e.1 e.2) ∧
            (∀ e ∈ F_E', e.1 ∈ C ∧ e.2 ∈ C ∧ IsFork e.1 e.2) ∧
            (∀ x ∈ ({v₁, v₂, v₃} : Finset (LiftV N)) ∪ S',
              ∀ y ∈ ({v₁, v₂, v₃} : Finset (LiftV N)) ∪ S', EdgeReach (A_E' ∪ F_E') x y) ∧
            F_E'.card ≤ S'.card - 1 ∧
            (A_E'.card : ℤ) ≤ - polarSpan v₁ v₂ v₃ + 3 * (F_E'.card : ℤ) := by
        intro S A_E F_E hSne hSF hA hF hConn' hFK hAF
        by_cases hm0 : m = 0
        · have h1 : v₁ ≠ v := by dsimp [m] at hm0; split_ifs at hm0 <;> omega
          have h2 : v₂ ≠ v := by dsimp [m] at hm0; split_ifs at hm0 <;> omega
          have h3 : v₃ ≠ v := by dsimp [m] at hm0; split_ifs at hm0 <;> omega
          have heq1 : v₁' = v₁ := by simp [v₁', h1]
          have heq2 : v₂' = v₂ := by simp [v₂', h2]
          have heq3 : v₃' = v₃ := by simp [v₃', h3]
          rw [heq1, heq2, heq3] at hConn' hAF
          exact ⟨S, A_E, F_E, hSne,
            fun f hf => ⟨Finset.mem_of_mem_erase (hSF f hf).1, (hSF f hf).2⟩,
            fun e he => ⟨Finset.mem_of_mem_erase (hA e he).1,
              Finset.mem_of_mem_erase (hA e he).2.1, (hA e he).2.2⟩,
            fun e he => ⟨Finset.mem_of_mem_erase (hF e he).1,
              Finset.mem_of_mem_erase (hF e he).2.1, (hF e he).2.2⟩,
            hConn', hFK, hAF⟩
        · -- `m ≥ 1`: pick ONE `w* ∈ {v₁', v₂', v₃'}` with `IsArrow v w*` and add arrow `(v, w*)`!
          have hm1 : 1 ≤ m := by omega
          have hexW : ∃ wStar : LiftV N, wStar ∈ ({v₁', v₂', v₃'} : Finset (LiftV N)) ∧
              wStar ∈ C' ∧ IsArrow v wStar := by
            by_cases h1 : v₁ = v
            · refine ⟨v₁', by simp, hv₁'C', ?_⟩
              simp only [v₁', h1, ite_true]; rcases hp₁w with rfl | rfl <;> assumption
            · by_cases h2 : v₂ = v
              · refine ⟨v₂', by simp, hv₂'C', ?_⟩
                simp only [v₂', h2, ite_true]; rcases hp₂w with rfl | rfl <;> assumption
              · have h3 : v₃ = v := by dsimp [m] at hm1; split_ifs at hm1 <;> omega
                refine ⟨v₃', by simp, hv₃'C', ?_⟩
                simp only [v₃', h3, ite_true]; rcases hp₃w with rfl | rfl <;> assumption
          rcases hexW with ⟨wStar, hwStar_mem, hwStar_C', hwStar_arr⟩
          let A_E' := insert (v, wStar) A_E
          have hA'_card : A_E'.card ≤ A_E.card + 1 := Finset.card_insert_le _ _
          have hsub : A_E ∪ F_E ⊆ A_E' ∪ F_E :=
            Finset.union_subset_union_left (Finset.subset_insert _ _)
          have hreach_v : EdgeReach (A_E' ∪ F_E) v wStar :=
            edgeReach_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          have hmap : ∀ x ∈ ({v₁, v₂, v₃} : Finset (LiftV N)) ∪ S,
              EdgeReach (A_E' ∪ F_E) x wStar := by
            intro x hx
            by_cases hxv : x = v
            · rwa [hxv]
            · have hx' : x ∈ ({v₁', v₂', v₃'} : Finset (LiftV N)) ∪ S := by
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with (rfl | rfl | rfl) | hxS
                · exact Or.inl (Or.inl (by simp [v₁', hxv]))
                · exact Or.inl (Or.inr (Or.inl (by simp [v₂', hxv])))
                · exact Or.inl (Or.inr (Or.inr (by simp [v₃', hxv])))
                · exact Or.inr hxS
              exact edgeReach_mono hsub (hConn' x hx' wStar (Finset.mem_union_left _ hwStar_mem))
          refine ⟨S, A_E', F_E, hSne,
            fun f hf => ⟨Finset.mem_of_mem_erase (hSF f hf).1, (hSF f hf).2⟩, ?_, ?_, ?_, hFK, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he0
            · exact ⟨hvC, Finset.mem_of_mem_erase hwStar_C', hwStar_arr⟩
            · exact ⟨Finset.mem_of_mem_erase (hA e he0).1,
                Finset.mem_of_mem_erase (hA e he0).2.1, (hA e he0).2.2⟩
          · intro e he
            exact ⟨Finset.mem_of_mem_erase (hF e he).1,
              Finset.mem_of_mem_erase (hF e he).2.1, (hF e he).2.2⟩
          · intro x hx y hy
            exact edgeReach_trans (hmap x hx) (edgeReach_symm (hmap y hy))
          · have hA'_int : (A_E'.card : ℤ) ≤ (A_E.card : ℤ) + 1 := by exact_mod_cast hA'_card
            have hm1_int : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
            linarith [hA'_int, hAF, hspan_adv, hm1_int]
      -- Now split into: `w₁` and `w₂` connected in `C'` vs disconnected in `C'`!
      by_cases h12 : Relation.ReflTransGen (CauseAdj isFault predPair C') w₁ w₂
      · -- Subcase A: `C'` stays connected! Apply IH directly to `C'`.
        have hC'_conn : ∀ x ∈ C', ∀ y ∈ C',
            Relation.ReflTransGen (CauseAdj isFault predPair C') x y := by
          intro x hx y hy
          have hx1 : Relation.ReflTransGen (CauseAdj isFault predPair C') w₁ x := by
            rcases hC'_two_comp x hx with h | h
            · exact h
            · exact Relation.ReflTransGen.trans h12 h
          have hy1 : Relation.ReflTransGen (CauseAdj isFault predPair C') w₁ y := by
            rcases hC'_two_comp y hy with h | h
            · exact h
            · exact Relation.ReflTransGen.trans h12 h
          exact Relation.ReflTransGen.trans (causeReach_symm hx1) hy1
        obtain ⟨S, A_E, F_E, hSne, hSF, hA, hF, hConn', hFK, hAF⟩ :=
          ih C'.card hC'_card C' rfl ⟨w₁, hw₁C'⟩ hC'_pos hC'_down hC'_conn
            v₁' v₂' v₃' hv₁'C' hv₂'C' hv₃'C'
        exact hLift S A_E F_E hSne hSF hA hF hConn' hFK hAF
      · -- Subcase B: `C'` splits into TWO disjoint connected components `C₁` (of `w₁`) and `C₂` (of `w₂`)!
        let C₁ : Finset (LiftV N) :=
          C'.filter fun x => Relation.ReflTransGen (CauseAdj isFault predPair C') w₁ x
        let C₂ : Finset (LiftV N) :=
          C'.filter fun x => Relation.ReflTransGen (CauseAdj isFault predPair C') w₂ x
        have hw₁C₁ : w₁ ∈ C₁ := Finset.mem_filter.mpr ⟨hw₁C', Relation.ReflTransGen.refl⟩
        have hw₂C₂ : w₂ ∈ C₂ := Finset.mem_filter.mpr ⟨hw₂C', Relation.ReflTransGen.refl⟩
        have hC₁_sub : C₁ ⊆ C' := Finset.filter_subset _ _
        have hC₂_sub : C₂ ⊆ C' := Finset.filter_subset _ _
        have hC₁₂_disj : Disjoint C₁ C₂ := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [C₁, C₂, Finset.mem_filter] at hx₁ hx₂
          exact h12 (Relation.ReflTransGen.trans hx₁.2 (causeReach_symm hx₂.2))
        have hC₁₂_cover : ∀ x ∈ C', x ∈ C₁ ∨ x ∈ C₂ := by
          intro x hx
          rcases hC'_two_comp x hx with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h⟩)
        have hC₁_card : C₁.card < n := lt_of_le_of_lt (Finset.card_le_card hC₁_sub) hC'_card
        have hC₂_card : C₂.card < n := lt_of_le_of_lt (Finset.card_le_card hC₂_sub) hC'_card
        -- Downward closure & connectivity on `C₁` and `C₂`:
        have hCompProps : ∀ (D : Finset (LiftV N)) (w : LiftV N),
            D = C'.filter (fun x => Relation.ReflTransGen (CauseAdj isFault predPair C') w x) →
            w ∈ C' →
            (∀ x ∈ D, 1 ≤ x.2.2.2) ∧
            (∀ x ∈ D, ¬ isFault x → (predPair x).1 ∈ D ∧ (predPair x).2 ∈ D) ∧
            (∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen (CauseAdj isFault predPair D) x y) := by
          intro D w hDeq hwC'
          have hDsub : D ⊆ C' := by rw [hDeq]; exact Finset.filter_subset _ _
          refine ⟨fun x hx => hC'_pos x (hDsub hx), ?_, ?_⟩
          · intro x hx hnf
            have hx' := hDsub hx
            have ⟨h1, h2⟩ := hC'_down x hx' hnf
            have hrx : Relation.ReflTransGen (CauseAdj isFault predPair C') w x := by
              rw [hDeq] at hx; exact (Finset.mem_filter.mp hx).2
            rw [hDeq]
            refine ⟨Finset.mem_filter.mpr ⟨h1, Relation.ReflTransGen.tail hrx ⟨hx', h1, Or.inl ⟨hnf, Or.inl rfl⟩⟩⟩,
                    Finset.mem_filter.mpr ⟨h2, Relation.ReflTransGen.tail hrx ⟨hx', h2, Or.inl ⟨hnf, Or.inr rfl⟩⟩⟩⟩
          · -- Every path in `C'` from `w` to `x ∈ D` stays entirely inside `D`!
            have hstay : ∀ x ∈ D, Relation.ReflTransGen (CauseAdj isFault predPair D) w x := by
              intro x hx
              have hrx : Relation.ReflTransGen (CauseAdj isFault predPair C') w x := by
                rw [hDeq] at hx; exact (Finset.mem_filter.mp hx).2
              induction hrx with
              | refl => exact Relation.ReflTransGen.refl
              | @tail a b hra hab iha =>
                have haD : a ∈ D := by rw [hDeq]; exact Finset.mem_filter.mpr ⟨hab.1, hra⟩
                have hbD : b ∈ D := by rw [hDeq]; exact Finset.mem_filter.mpr ⟨hab.2.1, Relation.ReflTransGen.tail hra hab⟩
                exact Relation.ReflTransGen.tail (iha haD) ⟨haD, hbD, hab.2.2⟩
            intro x hx y hy
            exact Relation.ReflTransGen.trans (causeReach_symm (hstay x hx)) (hstay y hy)
        have ⟨hC₁_pos, hC₁_down, hC₁_conn⟩ := hCompProps C₁ w₁ rfl hw₁C'
        have ⟨hC₂_pos, hC₂_down, hC₂_conn⟩ := hCompProps C₂ w₂ rfl hw₂C'
        -- Check whether all 3 poles `v₁', v₂', v₃'` lie in `C₁`, or all 3 in `C₂`, or split!
        by_cases hall1 : v₁' ∈ C₁ ∧ v₂' ∈ C₁ ∧ v₃' ∈ C₁
        · obtain ⟨S, A_E, F_E, hSne, hSF, hA, hF, hConn', hFK, hAF⟩ :=
            ih C₁.card hC₁_card C₁ rfl ⟨w₁, hw₁C₁⟩ hC₁_pos hC₁_down hC₁_conn
              v₁' v₂' v₃' hall1.1 hall1.2.1 hall1.2.2
          exact hLift S A_E F_E hSne
            (fun f hf => ⟨hC₁_sub (hSF f hf).1, (hSF f hf).2⟩)
            (fun e he => ⟨hC₁_sub (hA e he).1, hC₁_sub (hA e he).2.1, (hA e he).2.2⟩)
            (fun e he => ⟨hC₁_sub (hF e he).1, hC₁_sub (hF e he).2.1, (hF e he).2.2⟩)
            hConn' hFK hAF
        · by_cases hall2 : v₁' ∈ C₂ ∧ v₂' ∈ C₂ ∧ v₃' ∈ C₂
          · obtain ⟨S, A_E, F_E, hSne, hSF, hA, hF, hConn', hFK, hAF⟩ :=
              ih C₂.card hC₂_card C₂ rfl ⟨w₂, hw₂C₂⟩ hC₂_pos hC₂_down hC₂_conn
                v₁' v₂' v₃' hall2.1 hall2.2.1 hall2.2.2
            exact hLift S A_E F_E hSne
              (fun f hf => ⟨hC₂_sub (hSF f hf).1, (hSF f hf).2⟩)
              (fun e he => ⟨hC₂_sub (hA e he).1, hC₂_sub (hA e he).2.1, (hA e he).2.2⟩)
              (fun e he => ⟨hC₂_sub (hF e he).1, hC₂_sub (hF e he).2.1, (hF e he).2.2⟩)
              hConn' hFK hAF
          · -- Genuine split: BOTH `C₁` and `C₂` contain at least one pole of `{v₁', v₂', v₃'}`!
            let p₁1 : LiftV N := if v₁' ∈ C₁ then v₁' else w₁
            let p₂1 : LiftV N := if v₂' ∈ C₁ then v₂' else w₁
            let p₃1 : LiftV N := if v₃' ∈ C₁ then v₃' else w₁
            let p₁2 : LiftV N := if v₁' ∈ C₁ then w₂ else v₁'
            let p₂2 : LiftV N := if v₂' ∈ C₁ then w₂ else v₂'
            let p₃2 : LiftV N := if v₃' ∈ C₁ then w₂ else v₃'
            have hp1C₁ : p₁1 ∈ C₁ ∧ p₂1 ∈ C₁ ∧ p₃1 ∈ C₁ := by
              refine ⟨?_, ?_, ?_⟩ <;> dsimp [p₁1, p₂1, p₃1] <;> split_ifs <;> assumption
            have hp2C₂ : p₁2 ∈ C₂ ∧ p₂2 ∈ C₂ ∧ p₃2 ∈ C₂ := by
              have h1 := hC₁₂_cover v₁' hv₁'C'
              have h2 := hC₁₂_cover v₂' hv₂'C'
              have h3 := hC₁₂_cover v₃' hv₃'C'
              refine ⟨?_, ?_, ?_⟩ <;> dsimp [p₁2, p₂2, p₃2] <;> split_ifs with h <;>
                first | assumption | (rcases h1 with h' | h'; exact absurd h' h; exact h')
                      | (rcases h2 with h' | h'; exact absurd h' h; exact h')
                      | (rcases h3 with h' | h'; exact absurd h' h; exact h')
            -- Key span inequality: `polarSpan C₁ + polarSpan C₂ ≥ polarSpan (v₁', v₂', v₃') - 3`!
            have hspan_split : polarSpan v₁' v₂' v₃' - 3 ≤
                polarSpan p₁1 p₂1 p₃1 + polarSpan p₁2 p₂2 p₃2 := by
              let r₁ : LiftV N := if v₁' ∈ C₁ then w₂ else w₁
              let r₂ : LiftV N := if v₂' ∈ C₁ then w₂ else w₁
              let r₃ : LiftV N := if v₃' ∈ C₁ then w₂ else w₁
              have hge : -3 ≤ polarSpan r₁ r₂ r₃ := fork_polarSpan_ge_neg_three hfork
                (by dsimp only [r₁]; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
                (by dsimp only [r₂]; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
                (by dsimp only [r₃]; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
              have hid : polarSpan p₁1 p₂1 p₃1 + polarSpan p₁2 p₂2 p₃2 =
                  polarSpan v₁' v₂' v₃' + polarSpan r₁ r₂ r₃ := by
                unfold polarSpan
                dsimp only [p₁1, p₂1, p₃1, p₁2, p₂2, p₃2, r₁, r₂, r₃]
                split_ifs <;> ring
              linarith
            obtain ⟨S₁, A₁, F₁, hS₁ne, hS₁F, hA₁, hF₁, hConn₁, hFK₁, hAF₁⟩ :=
              ih C₁.card hC₁_card C₁ rfl ⟨w₁, hw₁C₁⟩ hC₁_pos hC₁_down hC₁_conn
                p₁1 p₂1 p₃1 hp1C₁.1 hp1C₁.2.1 hp1C₁.2.2
            obtain ⟨S₂, A₂, F₂, hS₂ne, hS₂F, hA₂, hF₂, hConn₂, hFK₂, hAF₂⟩ :=
              ih C₂.card hC₂_card C₂ rfl ⟨w₂, hw₂C₂⟩ hC₂_pos hC₂_down hC₂_conn
                p₁2 p₂2 p₃2 hp2C₂.1 hp2C₂.2.1 hp2C₂.2.2
            have hS_disj : Disjoint S₁ S₂ := by
              rw [Finset.disjoint_left]
              intro f hf1 hf2
              exact Finset.disjoint_left.mp hC₁₂_disj (hS₁F f hf1).1 (hS₂F f hf2).1
            have hF_disj : Disjoint F₁ F₂ := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              exact Finset.disjoint_left.mp hC₁₂_disj (hF₁ e he1).1 (hF₂ e he2).1
            have hw_not_F1 : (w₁, w₂) ∉ F₁ := fun h =>
              Finset.disjoint_left.mp hC₁₂_disj (hF₁ _ h).2.1 hw₂C₂
            have hw_not_F2 : (w₁, w₂) ∉ F₂ := fun h =>
              Finset.disjoint_left.mp hC₁₂_disj hw₁C₁ (hF₂ _ h).1
            let S := S₁ ∪ S₂
            let A_E := A₁ ∪ A₂
            let F_E := insert (w₁, w₂) (F₁ ∪ F₂)
            have hS_card : S.card = S₁.card + S₂.card := Finset.card_union_of_disjoint hS_disj
            have hF_card : F_E.card = F₁.card + F₂.card + 1 := by
              rw [Finset.card_insert_of_notMem (by simp [hw_not_F1, hw_not_F2]),
                  Finset.card_union_of_disjoint hF_disj]
            have hA_card : A_E.card ≤ A₁.card + A₂.card := Finset.card_union_le _ _
            have hS1_pos : 1 ≤ S₁.card := Finset.card_pos.mpr hS₁ne
            have hS2_pos : 1 ≤ S₂.card := Finset.card_pos.mpr hS₂ne
            -- Show `w₁ ∈ {p₁1, p₂1, p₃1}` (since not all 3 in `C₁`) and `w₂ ∈ {p₁2, p₂2, p₃2}`!
            have hw₁_pole : w₁ ∈ ({p₁1, p₂1, p₃1} : Finset (LiftV N)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h1 : v₁' ∈ C₁
              · by_cases h2 : v₂' ∈ C₁
                · have h3 : v₃' ∉ C₁ := fun h => hall1 ⟨h1, h2, h⟩
                  exact Or.inr (Or.inr (by simp [p₃1, h3]))
                · exact Or.inr (Or.inl (by simp [p₂1, h2]))
              · exact Or.inl (by simp [p₁1, h1])
            have hw₂_pole : w₂ ∈ ({p₁2, p₂2, p₃2} : Finset (LiftV N)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h1 : v₁' ∈ C₁
              · exact Or.inl (by simp [p₁2, h1])
              · by_cases h2 : v₂' ∈ C₁
                · exact Or.inr (Or.inl (by simp [p₂2, h2]))
                · have h3 : v₃' ∈ C₁ := by
                    by_contra h3
                    have hc1 := hC₁₂_cover v₁' hv₁'C'
                    have hc2 := hC₁₂_cover v₂' hv₂'C'
                    have hc3 := hC₁₂_cover v₃' hv₃'C'
                    exact hall2 ⟨hc1.resolve_left h1, hc2.resolve_left h2, hc3.resolve_left h3⟩
                  exact Or.inr (Or.inr (by simp [p₃2, h3]))
            have hsub1 : A₁ ∪ F₁ ⊆ A_E ∪ F_E :=
              Finset.union_subset_union Finset.subset_union_left
                (Finset.subset_union_left.trans (Finset.subset_insert _ _))
            have hsub2 : A₂ ∪ F₂ ⊆ A_E ∪ F_E :=
              Finset.union_subset_union Finset.subset_union_right
                (Finset.subset_union_right.trans (Finset.subset_insert _ _))
            have hreach12 : EdgeReach (A_E ∪ F_E) w₁ w₂ :=
              edgeReach_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            have hConnSplit : ∀ x ∈ ({v₁', v₂', v₃'} : Finset (LiftV N)) ∪ S,
                EdgeReach (A_E ∪ F_E) x w₁ := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S] at hx
              rcases hx with (rfl | rfl | rfl) | (hx1 | hx2)
              · by_cases h : v₁' ∈ C₁
                · exact edgeReach_mono hsub1 (hConn₁ v₁' (by simp [p₁1, h]) w₁ (Finset.mem_union_left _ hw₁_pole))
                · exact edgeReach_trans
                    (edgeReach_mono hsub2 (hConn₂ v₁' (by simp [p₁2, h]) w₂ (Finset.mem_union_left _ hw₂_pole)))
                    (edgeReach_symm hreach12)
              · by_cases h : v₂' ∈ C₁
                · exact edgeReach_mono hsub1 (hConn₁ v₂' (by simp [p₂1, h]) w₁ (Finset.mem_union_left _ hw₁_pole))
                · exact edgeReach_trans
                    (edgeReach_mono hsub2 (hConn₂ v₂' (by simp [p₂2, h]) w₂ (Finset.mem_union_left _ hw₂_pole)))
                    (edgeReach_symm hreach12)
              · by_cases h : v₃' ∈ C₁
                · exact edgeReach_mono hsub1 (hConn₁ v₃' (by simp [p₃1, h]) w₁ (Finset.mem_union_left _ hw₁_pole))
                · exact edgeReach_trans
                    (edgeReach_mono hsub2 (hConn₂ v₃' (by simp [p₃2, h]) w₂ (Finset.mem_union_left _ hw₂_pole)))
                    (edgeReach_symm hreach12)
              · exact edgeReach_mono hsub1 (hConn₁ x (Finset.mem_union_right _ hx1) w₁ (Finset.mem_union_left _ hw₁_pole))
              · exact edgeReach_trans
                  (edgeReach_mono hsub2 (hConn₂ x (Finset.mem_union_right _ hx2) w₂ (Finset.mem_union_left _ hw₂_pole)))
                  (edgeReach_symm hreach12)
            refine hLift S A_E F_E (hS₁ne.mono Finset.subset_union_left) ?_ ?_ ?_ ?_ ?_ ?_
            · intro f hf
              rcases Finset.mem_union.mp hf with hf1 | hf2
              · exact ⟨hC₁_sub (hS₁F f hf1).1, (hS₁F f hf1).2⟩
              · exact ⟨hC₂_sub (hS₂F f hf2).1, (hS₂F f hf2).2⟩
            · intro e he
              rcases Finset.mem_union.mp he with he1 | he2
              · exact ⟨hC₁_sub (hA₁ e he1).1, hC₁_sub (hA₁ e he1).2.1, (hA₁ e he1).2.2⟩
              · exact ⟨hC₂_sub (hA₂ e he2).1, hC₂_sub (hA₂ e he2).2.1, (hA₂ e he2).2.2⟩
            · intro e he
              rcases Finset.mem_insert.mp he with rfl | he0
              · exact ⟨hw₁C', hw₂C', hfork⟩
              · rcases Finset.mem_union.mp he0 with he1 | he2
                · exact ⟨hC₁_sub (hF₁ e he1).1, hC₁_sub (hF₁ e he1).2.1, (hF₁ e he1).2.2⟩
                · exact ⟨hC₂_sub (hF₂ e he2).1, hC₂_sub (hF₂ e he2).2.1, (hF₂ e he2).2.2⟩
            · intro x hx y hy
              exact edgeReach_trans (hConnSplit x hx) (edgeReach_symm (hConnSplit y hy))
            · omega
            · omega

/-- Backward light-cone `Finset` in `LiftV N` containing all causal ancestors of `v₀ = (0, 0, n₀, t₀)`. -/
def backwardCone {N : ℕ} (hN : 0 < N) (t₀ : ℕ) : Finset (LiftV N) :=
  haveI : NeZero N := ⟨by omega⟩
  (Finset.Icc (0 : ℤ) (t₀ : ℤ)) ×ˢ
    ((Finset.Icc (0 : ℤ) (t₀ : ℤ)) ×ˢ
      ((Finset.univ : Finset (ZMod N)) ×ˢ Finset.Icc 1 t₀))

theorem mem_backwardCone {N : ℕ} (hN : 0 < N) {t₀ : ℕ} {v : LiftV N} :
    v ∈ backwardCone hN t₀ ↔
      0 ≤ v.1 ∧ v.1 ≤ (t₀ : ℤ) ∧
      0 ≤ v.2.1 ∧ v.2.1 ≤ (t₀ : ℤ) ∧
      1 ≤ v.2.2.2 ∧ v.2.2.2 ≤ t₀ := by
  have : NeZero N := ⟨by omega⟩
  simp [backwardCone, and_assoc]

/-- **Main Deterministic Explanation-Subgraph Theorem:**
Given any deterministic trajectory `ξ` of `Tr` on `ℤ_N`, any sample 3D history `ζ` on
`Site3D m N` agreeing with `gacsReifLift ξ` at `t = 0`, and any deviation `ζ w₀ t₀ ≠ ξ w₀.2.2 t₀`
(`t₀ ≥ 1`), lifting `(w₀, t₀)` to `v₀ = (0, 0, w₀.2.2, t₀)` (with plane offset `(w₀.1, w₀.2.1)`),
there exist:
- a nonempty finset `S` of lifted faults (`∀ f ∈ S, 1 ≤ f.2.2.2 ≤ t₀` and `IsFault` at shifted projection),
- a finset `E` of arrow/fork edges with `E.card ≤ 4 * (S.card - 1)` and all vertices in `1..t₀`,
such that every `f ∈ S` is reachable from `v₀` in `E`! -/
theorem exists_explanation_subgraph {S_st : Type*} [DecidableEq S_st] (Tr : DetTr S_st)
    {m N : ℕ} (hN : 0 < N) {ξ : DiscreteHistory N S_st} (hξ : Tr.IsTrajectory ξ)
    (ζ : DiscreteHistory3D m N S_st) (hinit : ∀ w, ζ w 0 = gacsReifLift (m := m) ξ w 0)
    (i₀ j₀ : ZMod m) (n₀ : ZMod N) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdev : ζ (i₀, j₀, n₀) t₀ ≠ ξ n₀ t₀) :
    let shiftProj : LiftV N → Site3D m N × ℕ :=
      fun v => ((i₀ + (v.1 : ZMod m), j₀ + (v.2.1 : ZMod m), v.2.2.1), v.2.2.2)
    let v₀ : LiftV N := (0, 0, n₀, t₀)
    ∃ (S : Finset (LiftV N)) (E : Finset (LiftV N × LiftV N)),
      S.Nonempty ∧
      (∀ f ∈ S, 1 ≤ f.2.2.2 ∧ f.2.2.2 ≤ t₀ ∧
        IsFault Tr ζ (shiftProj f).1 (shiftProj f).2) ∧
      (∀ e ∈ E, (IsArrow e.1 e.2 ∨ IsFork e.1 e.2) ∧
        1 ≤ e.1.2.2.2 ∧ e.1.2.2.2 ≤ t₀ ∧ 1 ≤ e.2.2.2.2 ∧ e.2.2.2.2 ≤ t₀) ∧
      (∀ f ∈ S, EdgeReach E v₀ f) ∧
      E.card ≤ 4 * (S.card - 1) := by
  classical
  let shiftProj : LiftV N → Site3D m N × ℕ :=
    fun v => ((i₀ + (v.1 : ZMod m), j₀ + (v.2.1 : ZMod m), v.2.2.1), v.2.2.2)
  let bad : LiftV N → Prop := fun v => ζ (shiftProj v).1 (shiftProj v).2 ≠ ξ v.2.2.1 v.2.2.2
  let isFlt : LiftV N → Prop := fun v => IsFault Tr ζ (shiftProj v).1 (shiftProj v).2
  -- Key causal step: every non-fault `bad` vertex `v` (`1 ≤ v.t`) has two `bad` predecessors forming a fork!
  have hBadPred : ∀ v : LiftV N, bad v → ¬ isFlt v →
      ∃ w₁ w₂ : LiftV N, bad w₁ ∧ bad w₂ ∧ IsArrow v w₁ ∧ IsArrow v w₂ ∧ IsFork w₁ w₂ := by
    intro ⟨a, b, n, t⟩ hbad hnf
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      exact hbad (hinit _)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨t', rfl⟩
    have hstep : ζ (i₀ + (a : ZMod m), j₀ + (b : ZMod m), n) (t' + 1) =
        gacsReifStep Tr (fun u => ζ u t') (i₀ + (a : ZMod m), j₀ + (b : ZMod m), n) := by
      by_contra hne
      exact hnf ⟨ht_pos, hne⟩
    have htr : ξ n (t' + 1) = Tr (ξ (n - 1) t', ξ n t', ξ (n + 1) t') := hξ n t'
    -- So at least one `δ ∈ {-1, 0, 1}` has `planeMaj (..., n + δ) ≠ ξ (n + δ) t'`!
    have hex_u : ∃ u' : ZMod N, (u' = n - 1 ∨ u' = n ∨ u' = n + 1) ∧
        maj3 (ζ (i₀ + (a : ZMod m), j₀ + (b : ZMod m), u') t')
             (ζ (i₀ + (a : ZMod m), j₀ + (b : ZMod m) + 1, u') t')
             (ζ (i₀ + (a : ZMod m) + 1, j₀ + (b : ZMod m), u') t') ≠ ξ u' t' := by
      by_contra hall
      push Not at hall
      have hm1 := hall (n - 1) (Or.inl rfl)
      have hm2 := hall n (Or.inr (Or.inl rfl))
      have hm3 := hall (n + 1) (Or.inr (Or.inr rfl))
      apply hbad
      change ζ (i₀ + (a : ZMod m), j₀ + (b : ZMod m), n) (t' + 1) = ξ n (t' + 1)
      rw [hstep, htr]
      unfold gacsReifStep
      dsimp only
      rw [hm1, hm2, hm3]
    rcases hex_u with ⟨u', hu', hmaj_ne⟩
    let p0 : LiftV N := (a, b, u', t')
    let p1 : LiftV N := (a, b + 1, u', t')
    let p2 : LiftV N := (a + 1, b, u', t')
    have hcast1 : j₀ + ((b + 1 : ℤ) : ZMod m) = j₀ + (b : ZMod m) + 1 := by push_cast; ring
    have hcast2 : i₀ + ((a + 1 : ℤ) : ZMod m) = i₀ + (a : ZMod m) + 1 := by push_cast; ring
    -- At least two of `{p0, p1, p2}` are `bad`!
    by_cases h0 : bad p0
    · by_cases h1 : bad p1
      · exact ⟨p0, p1, h0, h1, ⟨rfl, Or.inl ⟨rfl, rfl⟩, hu'⟩,
          ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hu'⟩, ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      · have h2 : bad p2 := by
          by_contra h2
          simp only [bad, shiftProj, p1, p2, not_not, hcast1, hcast2] at h1 h2
          exact hmaj_ne (by simp [maj3, h1, h2])
        exact ⟨p0, p2, h0, h2, ⟨rfl, Or.inl ⟨rfl, rfl⟩, hu'⟩,
          ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), hu'⟩, ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · have h1 : bad p1 := by
        by_contra h1
        simp only [bad, shiftProj, p0, p1, not_not, hcast1] at h0 h1
        exact hmaj_ne (by simp [maj3, h0, h1])
      have h2 : bad p2 := by
        by_contra h2
        simp only [bad, shiftProj, p0, p2, not_not, hcast2] at h0 h2
        exact hmaj_ne (by simp [maj3, h0, h2])
      exact ⟨p1, p2, h1, h2, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hu'⟩,
        ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), hu'⟩,
        ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [p1, p2]; omega⟩))))⟩⟩
  let predPair : LiftV N → LiftV N × LiftV N := fun v =>
    if h : bad v ∧ ¬ isFlt v then
      let w₁ := Classical.choose (hBadPred v h.1 h.2)
      let w₂ := Classical.choose (Classical.choose_spec (hBadPred v h.1 h.2))
      (w₁, w₂)
    else (v, v)
  have hPredSpec : ∀ v, bad v → ¬ isFlt v →
      bad (predPair v).1 ∧ bad (predPair v).2 ∧
      IsArrow v (predPair v).1 ∧ IsArrow v (predPair v).2 ∧
      IsFork (predPair v).1 (predPair v).2 := by
    intro v hb hnf
    have h : bad v ∧ ¬ isFlt v := ⟨hb, hnf⟩
    simp only [predPair, h]
    exact Classical.choose_spec (Classical.choose_spec (hBadPred v hb hnf))
  -- Define `U := {v ∈ backwardCone hN t₀ | bad v ∧ v.1 + v.2.1 + v.2.2.2 ≤ t₀}`!
  let U : Finset (LiftV N) := (backwardCone hN t₀).filter fun v =>
    bad v ∧ v.1 + v.2.1 + (v.2.2.2 : ℤ) ≤ (t₀ : ℤ)
  let v₀ : LiftV N := (0, 0, n₀, t₀)
  have hv₀U : v₀ ∈ U := by
    simp only [U, Finset.mem_filter, mem_backwardCone, v₀]
    refine ⟨⟨le_rfl, by omega, le_rfl, by omega, ht₀, le_rfl⟩, ?_, by omega⟩
    simpa [bad, shiftProj] using hdev
  have hU_down : ∀ x ∈ U, ¬ isFlt x → (predPair x).1 ∈ U ∧ (predPair x).2 ∈ U := by
    intro x hx hnf
    simp only [U, Finset.mem_filter, mem_backwardCone] at hx ⊢
    have ⟨hb1, hb2, ha1, ha2, _⟩ := hPredSpec x hx.2.1 hnf
    have hstep : ∀ w, bad w → IsArrow x w →
        (0 ≤ w.1 ∧ w.1 ≤ (t₀ : ℤ) ∧ 0 ≤ w.2.1 ∧ w.2.1 ≤ (t₀ : ℤ) ∧ 1 ≤ w.2.2.2 ∧ w.2.2.2 ≤ t₀) ∧
        bad w ∧ w.1 + w.2.1 + (w.2.2.2 : ℤ) ≤ (t₀ : ℤ) := by
      intro w hbw ⟨htw, hxyw, _⟩
      have hwpos : 1 ≤ w.2.2.2 := by
        by_contra h0
        have hw0 : w.2.2.2 = 0 := by omega
        apply hbw
        change ζ (shiftProj w).1 w.2.2.2 = ξ w.2.2.1 w.2.2.2
        rw [hw0]; exact hinit _
      rcases hxyw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨⟨by omega, by omega, by omega, by omega, hwpos, by omega⟩, hbw, by omega⟩
    exact ⟨hstep _ hb1 ha1, hstep _ hb2 ha2⟩
  -- Connected component `C₀` of `v₀` in `U`!
  let C₀ : Finset (LiftV N) := U.filter fun x =>
    Relation.ReflTransGen (CauseAdj isFlt predPair U) v₀ x
  have hv₀C₀ : v₀ ∈ C₀ := Finset.mem_filter.mpr ⟨hv₀U, Relation.ReflTransGen.refl⟩
  have hC₀_sub : C₀ ⊆ U := Finset.filter_subset _ _
  have hC₀_pos : ∀ x ∈ C₀, 1 ≤ x.2.2.2 := fun x hx => by
    have := hC₀_sub hx; simp only [U, Finset.mem_filter, mem_backwardCone] at this; exact this.1.2.2.2.2.1
  have hC₀_down : ∀ x ∈ C₀, ¬ isFlt x → (predPair x).1 ∈ C₀ ∧ (predPair x).2 ∈ C₀ := by
    intro x hx hnf
    have hxU := hC₀_sub hx
    have ⟨h1, h2⟩ := hU_down x hxU hnf
    have hrx := (Finset.mem_filter.mp hx).2
    exact ⟨Finset.mem_filter.mpr ⟨h1, Relation.ReflTransGen.tail hrx ⟨hxU, h1, Or.inl ⟨hnf, Or.inl rfl⟩⟩⟩,
           Finset.mem_filter.mpr ⟨h2, Relation.ReflTransGen.tail hrx ⟨hxU, h2, Or.inl ⟨hnf, Or.inr rfl⟩⟩⟩⟩
  have hC₀_conn : ∀ x ∈ C₀, ∀ y ∈ C₀, Relation.ReflTransGen (CauseAdj isFlt predPair C₀) x y := by
    have hstay : ∀ x ∈ C₀, Relation.ReflTransGen (CauseAdj isFlt predPair C₀) v₀ x := by
      intro x hx
      have hrx := (Finset.mem_filter.mp hx).2
      induction hrx with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b hra hab iha =>
        have ha : a ∈ C₀ := Finset.mem_filter.mpr ⟨hab.1, hra⟩
        have hb : b ∈ C₀ := Finset.mem_filter.mpr ⟨hab.2.1, Relation.ReflTransGen.tail hra hab⟩
        exact Relation.ReflTransGen.tail (iha ha) ⟨ha, hb, hab.2.2⟩
    intro x hx y hy
    exact Relation.ReflTransGen.trans (causeReach_symm (hstay x hx)) (hstay y hy)
  -- Restrict `predPair` check to `C₀` by passing `bad` inside `isFlt'`? Even cleaner: `isFlt'` := `isFlt ∨ ¬ bad`!
  let isFlt' : LiftV N → Prop := fun x => isFlt x ∨ ¬ bad x
  have hC₀_bad : ∀ x ∈ C₀, bad x := fun x hx => (Finset.mem_filter.mp (hC₀_sub hx)).2.1
  have hPred' : ∀ x, ¬ isFlt' x → 1 ≤ x.2.2.2 →
      IsArrow x (predPair x).1 ∧ IsArrow x (predPair x).2 ∧ IsFork (predPair x).1 (predPair x).2 := by
    intro x hnf _
    have hnf1 : ¬ isFlt x := fun h => hnf (Or.inl h)
    have hbad : bad x := Classical.byContradiction fun h => hnf (Or.inr h)
    have ⟨_, _, h1, h2, h3⟩ := hPredSpec x hbad hnf1
    exact ⟨h1, h2, h3⟩
  have hC₀_down' : ∀ x ∈ C₀, ¬ isFlt' x → (predPair x).1 ∈ C₀ ∧ (predPair x).2 ∈ C₀ :=
    fun x hx hnf => hC₀_down x hx (fun h => hnf (Or.inl h))
  have hC₀_conn' : ∀ x ∈ C₀, ∀ y ∈ C₀, Relation.ReflTransGen (CauseAdj isFlt' predPair C₀) x y := by
    intro x hx y hy
    have h := hC₀_conn x hx y hy
    clear hx hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      refine Relation.ReflTransGen.tail ih ⟨hab.1, hab.2.1, ?_⟩
      rcases hab.2.2 with ⟨hnf, h12⟩ | ⟨hnf, h12⟩
      · exact Or.inl ⟨fun h => h.elim hnf (fun hnb => hnb (hC₀_bad a hab.1)), h12⟩
      · exact Or.inr ⟨fun h => h.elim hnf (fun hnb => hnb (hC₀_bad b hab.2.1)), h12⟩
  obtain ⟨S, A_E, F_E, hSne, hSF, hA, hF, hReach, hFK, hAF⟩ :=
    refine_cluster isFlt' predPair hPred' C₀.card C₀ rfl ⟨v₀, hv₀C₀⟩ hC₀_pos hC₀_down' hC₀_conn'
      v₀ v₀ v₀ hv₀C₀ hv₀C₀ hv₀C₀
  rw [polarSpan_self] at hAF
  refine ⟨S, A_E ∪ F_E, hSne, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have ⟨hfC, hfF⟩ := hSF f hf
    have hfU := hC₀_sub hfC
    simp only [U, Finset.mem_filter, mem_backwardCone] at hfU
    exact ⟨hfU.1.2.2.2.2.1, hfU.1.2.2.2.2.2, hfF.resolve_right (fun hnb => hnb hfU.2.1)⟩
  · intro e he
    rcases Finset.mem_union.mp he with heA | heF
    · have ⟨h1, h2, ha⟩ := hA e heA
      have h1U := hC₀_sub h1; have h2U := hC₀_sub h2
      simp only [U, Finset.mem_filter, mem_backwardCone] at h1U h2U
      exact ⟨Or.inl ha, h1U.1.2.2.2.2.1, h1U.1.2.2.2.2.2, h2U.1.2.2.2.2.1, h2U.1.2.2.2.2.2⟩
    · have ⟨h1, h2, hf⟩ := hF e heF
      have h1U := hC₀_sub h1; have h2U := hC₀_sub h2
      simp only [U, Finset.mem_filter, mem_backwardCone] at h1U h2U
      exact ⟨Or.inr hf, h1U.1.2.2.2.2.1, h1U.1.2.2.2.2.2, h2U.1.2.2.2.2.1, h2U.1.2.2.2.2.2⟩
  · intro f hf
    exact hReach v₀ (by simp) f (Finset.mem_union_right _ hf)
  · have hle := Finset.card_union_le A_E F_E
    omega

end ExplanationTree

/-! ### 4. 24-Branching Walk Encoding, Closed Walk Covering, and Sub-Walk Pigeonhole -/

section WalkEncoding

/-- The 24 possible single-edge moves from any vertex `v ∈ LiftV N`:
- `0..8`: forward arrows (`3` xy-steps × `3` `ZMod N` steps, `t → t - 1`)
- `9..17`: reverse arrows (`3` xy-steps × `3` `ZMod N` steps, `t → t + 1`)
- `18..23`: horizontal forks (`6` xy-steps, `u` and `t` unchanged). -/
abbrev Move : Type := Fin 24

/-- Apply one of the 24 moves to a vertex `v ∈ LiftV N`. -/
def applyMove {N : ℕ} (mv : Move) (v : LiftV N) : LiftV N :=
  let (a, b, u, t) := v
  let du : ℕ → ZMod N := fun r => if r = 0 then -1 else if r = 1 then 0 else 1
  if mv.1 < 9 then
    let xy := mv.1 / 3
    let r := mv.1 % 3
    let da : ℤ := if xy = 2 then 1 else 0
    let db : ℤ := if xy = 1 then 1 else 0
    (a + da, b + db, u + du r, t - 1)
  else if mv.1 < 18 then
    let k := mv.1 - 9
    let xy := k / 3
    let r := k % 3
    let da : ℤ := if xy = 2 then -1 else 0
    let db : ℤ := if xy = 1 then -1 else 0
    (a + da, b + db, u + du r, t + 1)
  else
    match mv.1 - 18 with
    | 0 => (a + 1, b, u, t)
    | 1 => (a - 1, b, u, t)
    | 2 => (a, b + 1, u, t)
    | 3 => (a, b - 1, u, t)
    | 4 => (a + 1, b - 1, u, t)
    | _ => (a - 1, b + 1, u, t)

theorem applyMove_ab_dist_le_one {N : ℕ} (mv : Move) (v : LiftV N) :
    |(applyMove mv v).1 - v.1| ≤ 1 ∧ |(applyMove mv v).2.1 - v.2.1| ≤ 1 := by
  rcases v with ⟨a, b, u, t⟩
  fin_cases mv <;> simp [applyMove]

theorem exists_move_of_arrow {N : ℕ} {v w : LiftV N} (h : IsArrow v w) :
    ∃ mv : Move, applyMove mv v = w := by
  rcases v with ⟨a, b, u, t⟩
  rcases w with ⟨a', b', u', t'⟩
  rcases h with ⟨ht, hxy, hu⟩
  dsimp only at ht hxy hu
  have ht' : t - 1 = t' := by omega
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hu with rfl | rfl | rfl
  · exact ⟨⟨0, by omega⟩, by simp [applyMove, ht', sub_eq_add_neg]⟩
  · exact ⟨⟨1, by omega⟩, by simp [applyMove, ht']⟩
  · exact ⟨⟨2, by omega⟩, by simp [applyMove, ht']⟩
  · exact ⟨⟨3, by omega⟩, by simp [applyMove, ht', sub_eq_add_neg]⟩
  · exact ⟨⟨4, by omega⟩, by simp [applyMove, ht']⟩
  · exact ⟨⟨5, by omega⟩, by simp [applyMove, ht']⟩
  · exact ⟨⟨6, by omega⟩, by simp [applyMove, ht', sub_eq_add_neg]⟩
  · exact ⟨⟨7, by omega⟩, by simp [applyMove, ht']⟩
  · exact ⟨⟨8, by omega⟩, by simp [applyMove, ht']⟩

theorem exists_move_of_arrow_rev {N : ℕ} {v w : LiftV N} (h : IsArrow w v) :
    ∃ mv : Move, applyMove mv v = w := by
  rcases v with ⟨a, b, u, t⟩
  rcases w with ⟨a', b', u', t'⟩
  rcases h with ⟨ht, hxy, hu⟩
  dsimp only at ht hxy hu
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases hu with hu | hu | hu
  · exact ⟨⟨11, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨10, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨9, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨14, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨13, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨12, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨17, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨16, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩
  · exact ⟨⟨15, by omega⟩, by simp [applyMove, ht]; refine ⟨by omega, by omega, ?_⟩; linear_combination hu⟩

theorem exists_move_of_fork {N : ℕ} {v w : LiftV N} (h : IsFork v w) :
    ∃ mv : Move, applyMove mv v = w := by
  rcases v with ⟨a, b, u, t⟩
  rcases w with ⟨a', b', u', t'⟩
  rcases h with ⟨ht, hu, hxy⟩
  dsimp only at ht hu hxy
  subst ht; subst hu
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨18, by omega⟩, by simp [applyMove]⟩
  · exact ⟨⟨19, by omega⟩, by simp [applyMove]⟩
  · exact ⟨⟨20, by omega⟩, by simp [applyMove]⟩
  · exact ⟨⟨21, by omega⟩, by simp [applyMove]⟩
  · exact ⟨⟨22, by omega⟩, by simp [applyMove]⟩
  · exact ⟨⟨23, by omega⟩, by simp [applyMove]⟩

/-- Walk vertices obtained by starting at `v₀` and following `steps : List Move`. -/
def walkVerts {N : ℕ} (v₀ : LiftV N) : List Move → List (LiftV N)
  | [] => [v₀]
  | mv :: rest => v₀ :: walkVerts (applyMove mv v₀) rest

/-- Endpoint of a walk `steps : List Move` starting at `v₀`. -/
def walkEnd {N : ℕ} (v₀ : LiftV N) : List Move → LiftV N
  | [] => v₀
  | mv :: rest => walkEnd (applyMove mv v₀) rest

theorem walkVerts_length {N : ℕ} (v₀ : LiftV N) (steps : List Move) :
    (walkVerts v₀ steps).length = steps.length + 1 := by
  induction steps generalizing v₀ with
  | nil => rfl
  | cons mv rest ih => simp [walkVerts, ih]

theorem walkEnd_append {N : ℕ} (v₀ : LiftV N) (s₁ s₂ : List Move) :
    walkEnd v₀ (s₁ ++ s₂) = walkEnd (walkEnd v₀ s₁) s₂ := by
  induction s₁ generalizing v₀ with
  | nil => rfl
  | cons mv rest ih => exact ih (applyMove mv v₀)

theorem mem_walkVerts_append {N : ℕ} (v₀ : LiftV N) (s₁ s₂ : List Move) (x : LiftV N) :
    x ∈ walkVerts v₀ (s₁ ++ s₂) ↔ x ∈ walkVerts v₀ s₁ ∨ x ∈ walkVerts (walkEnd v₀ s₁) s₂ := by
  induction s₁ generalizing v₀ with
  | nil =>
    simp only [List.nil_append, walkVerts, walkEnd, List.mem_singleton]
    constructor
    · intro h; exact Or.inr h
    · rintro (rfl | h)
      · cases s₂ <;> simp [walkVerts]
      · exact h
  | cons mv rest ih =>
    simp only [List.cons_append, walkVerts, walkEnd, List.mem_cons]
    rw [ih (applyMove mv v₀)]
    tauto

theorem walkVerts_head_mem {N : ℕ} (v₀ : LiftV N) (steps : List Move) :
    v₀ ∈ walkVerts v₀ steps := by
  cases steps <;> simp [walkVerts]

/-- Split a walk at any vertex `p ∈ walkVerts v₀ steps` into prefix `s₁` ending at `p` and suffix `s₂`. -/
theorem walk_split_at_mem {N : ℕ} {v₀ p : LiftV N} {steps : List Move}
    (hp : p ∈ walkVerts v₀ steps) :
    ∃ s₁ s₂ : List Move, steps = s₁ ++ s₂ ∧ walkEnd v₀ s₁ = p := by
  induction steps generalizing v₀ with
  | nil =>
    simp only [walkVerts, List.mem_singleton] at hp
    exact ⟨[], [], rfl, hp.symm⟩
  | cons mv rest ih =>
    simp only [walkVerts, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨[], mv :: rest, rfl, rfl⟩
    · obtain ⟨s₁, s₂, heq, hend⟩ := ih hrest
      exact ⟨mv :: s₁, s₂, by simp [heq], hend⟩

/-- **Splicing Closed-Walk Covering Lemma:**
For any finite edge set `E` of arrows/forks and any vertex `v₀`, there exists a closed `Move`-walk
`steps` starting and ending at `v₀` of length `≤ 2 * E.card` visiting EVERY vertex reachable from
`v₀` in `E`. -/
theorem exists_closed_walk_covering {N : ℕ}
    (E : Finset (LiftV N × LiftV N)) (hE : ∀ e ∈ E, IsArrow e.1 e.2 ∨ IsFork e.1 e.2)
    (v₀ : LiftV N) :
    ∃ steps : List Move,
      steps.length ≤ 2 * E.card ∧
      walkEnd v₀ steps = v₀ ∧
      ∀ x : LiftV N, EdgeReach E v₀ x → x ∈ walkVerts v₀ steps := by
  classical
  -- Helper lemma: shortest-path witness exists for any `x` with `EdgeReach E' v₀ x`.
  have hdist_ex : ∀ (E' : Finset (LiftV N × LiftV N)) (x : LiftV N),
      EdgeReach E' v₀ x → ∃ d : ℕ, ∃ path : Fin (d + 1) → LiftV N,
        path 0 = v₀ ∧ path ⟨d, by omega⟩ = x ∧
        ∀ i : Fin d, EdgeStep E' (path ⟨i.1, by omega⟩) (path ⟨i.1 + 1, by omega⟩) := by
    intro E' x hx
    induction hx with
    | refl => exact ⟨0, fun _ => v₀, rfl, rfl, fun i => Fin.elim0 i⟩
    | @tail a b _ hab ih =>
      rcases ih with ⟨d, path, hp0, hpd, hst⟩
      refine ⟨d + 1, fun i => if h : i.1 ≤ d then path ⟨i.1, by omega⟩ else b, ?_, ?_, ?_⟩
      · simp [hp0]
      · simp
      · intro i
        by_cases hlt : i.1 < d
        · have h1 : i.1 ≤ d := by omega
          have h2 : i.1 + 1 ≤ d := by omega
          simp only [h1, h2, dite_true]
          exact hst ⟨i.1, hlt⟩
        · have heq : i.1 = d := by omega
          have h1 : i.1 ≤ d := by omega
          have h2 : ¬ (i.1 + 1 ≤ d) := by omega
          simp only [h1, h2, dite_true, dite_false]
          have hpeq : path ⟨i.1, by omega⟩ = a := by
            have : (⟨i.1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext heq
            rw [this, hpd]
          rw [hpeq]; exact hab
  -- Strong induction on `m = E'.card`!
  have hmain : ∀ (m : ℕ) (E' : Finset (LiftV N × LiftV N)),
      E'.card = m →
      (∀ e ∈ E', IsArrow e.1 e.2 ∨ IsFork e.1 e.2) →
      ∃ steps : List Move,
        steps.length ≤ 2 * E'.card ∧
        walkEnd v₀ steps = v₀ ∧
        ∀ x : LiftV N, EdgeReach E' v₀ x → x ∈ walkVerts v₀ steps := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro E' hcard hE'
      let V_all : Finset (LiftV N) := insert v₀ (E'.image Prod.fst ∪ E'.image Prod.snd)
      let R : Finset (LiftV N) := V_all.filter fun x => EdgeReach E' v₀ x
      have hv0R : v₀ ∈ R :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, edgeReach_refl _ _⟩
      have hR_spec : ∀ x, EdgeReach E' v₀ x → x ∈ R := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨?_, hx⟩
        cases hx with
        | refl => exact Finset.mem_insert_self _ _
        | @tail a _ _ hab =>
          apply Finset.mem_insert_of_mem
          rcases hab with h | h
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, x), h, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, a), h, rfl⟩)
      have hR : ∀ x ∈ R, EdgeReach E' v₀ x := fun x hx => (Finset.mem_filter.mp hx).2
      by_cases hR1 : R.card ≤ 1
      · have hReq : ∀ x ∈ R, x = v₀ := by
          intro x hx
          by_contra hne
          have h2 : 2 ≤ R.card := Finset.one_lt_card.mpr ⟨v₀, hv0R, x, hx, Ne.symm hne⟩
          omega
        exact ⟨[], by simp, rfl, fun x hx => by rw [hReq x (hR_spec x hx)]; simp [walkVerts]⟩
      · -- `R.card ≥ 2`: pick `u ∈ R` maximizing shortest-path distance `dist`!
        let dist : LiftV N → ℕ := fun x =>
          if h : EdgeReach E' v₀ x then Nat.find (hdist_ex E' x h) else 0
        obtain ⟨u, huR, huMax⟩ := R.exists_max_image dist ⟨v₀, hv0R⟩
        have hu_pos : 0 < dist u := by
          have hR2 : 1 < R.card := by omega
          obtain ⟨y, hyR, hyv0⟩ := Finset.exists_mem_ne hR2 v₀
          have hy_pos : 0 < dist y := by
            simp only [dist, hR y hyR, dite_true]
            by_contra h0
            have hd0 : Nat.find (hdist_ex E' y (hR y hyR)) = 0 := by omega
            obtain ⟨path, hp0, hpd, _⟩ := Nat.find_spec (hdist_ex E' y (hR y hyR))
            have hzero : (⟨Nat.find (hdist_ex E' y (hR y hyR)), by omega⟩ :
                Fin (Nat.find (hdist_ex E' y (hR y hyR)) + 1)) = 0 := Fin.ext hd0
            rw [hzero, hp0] at hpd
            exact hyv0 hpd.symm
          exact lt_of_lt_of_le hy_pos (huMax y hyR)
        have huSpec := Nat.find_spec (hdist_ex E' u (hR u huR))
        set du := Nat.find (hdist_ex E' u (hR u huR))
        have hdu_eq : dist u = du := dite_eq_left_of_eq_true (eq_true (hR u huR))
        have hdu_pos : 0 < du := by omega
        obtain ⟨upath, hup0, hupd, hupst⟩ := huSpec
        let p : LiftV N := upath ⟨du - 1, by omega⟩
        have hpu_step : EdgeStep E' p u := by
          have h := hupst ⟨du - 1, by omega⟩
          have heq : (⟨du - 1 + 1, by omega⟩ : Fin (du + 1)) = ⟨du, by omega⟩ :=
            Fin.ext (show du - 1 + 1 = du by omega)
          rwa [heq, hupd] at h
        have hp_reach : EdgeReach E' v₀ p := by
          suffices ∀ j (hj : j ≤ du), EdgeReach E' v₀ (upath ⟨j, by omega⟩) from this (du - 1) (by omega)
          intro j hj
          induction j with
          | zero =>
            change EdgeReach E' v₀ (upath 0)
            rw [hup0]; exact edgeReach_refl _ _
          | succ j ihj => exact Relation.ReflTransGen.tail (ihj (by omega)) (hupst ⟨j, by omega⟩)
        have hp_dist : dist p ≤ du := by
          simp only [dist, hp_reach, dite_true]
          have hex : ∃ path : Fin (du - 1 + 1) → LiftV N,
              path 0 = v₀ ∧ path ⟨du - 1, by omega⟩ = p ∧
              ∀ i : Fin (du - 1), EdgeStep E' (path ⟨i.1, by omega⟩) (path ⟨i.1 + 1, by omega⟩) :=
            ⟨fun i => upath ⟨i.1, by omega⟩, hup0, rfl, fun i => hupst ⟨i.1, by omega⟩⟩
          exact le_trans (Nat.find_min' (hdist_ex E' p hp_reach) hex) (by omega)
        have hp_ne_u : p ≠ u := by
          intro hpu
          have hlt : du - 1 < du := by omega
          have hex : ∃ path : Fin (du - 1 + 1) → LiftV N,
              path 0 = v₀ ∧ path ⟨du - 1, by omega⟩ = u ∧
              ∀ i : Fin (du - 1), EdgeStep E' (path ⟨i.1, by omega⟩) (path ⟨i.1 + 1, by omega⟩) :=
            ⟨fun i => upath ⟨i.1, by omega⟩, hup0, hpu, fun i => hupst ⟨i.1, by omega⟩⟩
          exact Nat.find_min (hdist_ex E' u (hR u huR)) hlt hex
        -- Remove all edges incident to `u` from `E'`!
        let E'' : Finset (LiftV N × LiftV N) := E'.filter fun e => e.1 ≠ u ∧ e.2 ≠ u
        have hE''_lt : E''.card < m := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          rcases hpu_step with h | h
          · rw [← heq] at h; exact (Finset.mem_filter.mp h).2.2 rfl
          · rw [← heq] at h; exact (Finset.mem_filter.mp h).2.1 rfl
        have hE'' : ∀ e ∈ E'', IsArrow e.1 e.2 ∨ IsFork e.1 e.2 :=
          fun e he => hE' e (Finset.mem_of_mem_filter e he)
        -- Every `x` reachable in `E'` with `dist x ≤ du` and `x ≠ u` is still reachable in `E''`!
        have hreach_in_E'' : ∀ x, EdgeReach E' v₀ x → dist x ≤ du → x ≠ u → EdgeReach E'' v₀ x := by
          intro x hx hdx hxu
          have hspec := Nat.find_spec (hdist_ex E' x hx)
          set dx := Nat.find (hdist_ex E' x hx)
          have hdx_eq : dist x = dx := dite_eq_left_of_eq_true (eq_true hx)
          obtain ⟨xpath, hxp0, hxpd, hxpst⟩ := hspec
          have hno_u : ∀ j : Fin (dx + 1), xpath j ≠ u := by
            intro j heq
            by_cases hjd : j.1 = dx
            · have : j = ⟨dx, by omega⟩ := Fin.ext hjd
              rw [this, hxpd] at heq; exact hxu heq
            · have hjlt : j.1 < dx := by omega
              have hle_j : du ≤ j.1 := by
                have hex : ∃ path : Fin (j.1 + 1) → LiftV N,
                    path 0 = v₀ ∧ path ⟨j.1, by omega⟩ = u ∧
                    ∀ i : Fin j.1, EdgeStep E' (path ⟨i.1, by omega⟩) (path ⟨i.1 + 1, by omega⟩) :=
                  ⟨fun i => xpath ⟨i.1, by omega⟩, hxp0, heq, fun i => hxpst ⟨i.1, by omega⟩⟩
                exact Nat.find_min' (hdist_ex E' u (hR u huR)) hex
              omega
          suffices ∀ j (hj : j ≤ dx), EdgeReach E'' v₀ (xpath ⟨j, by omega⟩) by
            have h := this dx le_rfl
            rwa [hxpd] at h
          intro j hj
          induction j with
          | zero =>
            change EdgeReach E'' v₀ (xpath 0)
            rw [hxp0]; exact edgeReach_refl _ _
          | succ j ihj =>
            have hstep := hxpst ⟨j, by omega⟩
            have hne1 : xpath ⟨j, by omega⟩ ≠ u := hno_u ⟨j, by omega⟩
            have hne2 : xpath ⟨j + 1, by omega⟩ ≠ u := hno_u ⟨j + 1, by omega⟩
            have hstep'' : EdgeStep E'' (xpath ⟨j, by omega⟩) (xpath ⟨j + 1, by omega⟩) := by
              rcases hstep with h | h
              · exact Or.inl (Finset.mem_filter.mpr ⟨h, hne1, hne2⟩)
              · exact Or.inr (Finset.mem_filter.mpr ⟨h, hne2, hne1⟩)
            exact Relation.ReflTransGen.tail (ihj (by omega)) hstep''
        obtain ⟨steps', hlen', hend', hcov'⟩ := ih E''.card hE''_lt E'' rfl hE''
        have hp_mem : p ∈ walkVerts v₀ steps' :=
          hcov' p (hreach_in_E'' p hp_reach hp_dist hp_ne_u)
        obtain ⟨s₁, s₂, hs_eq, hs₁_end⟩ := walk_split_at_mem hp_mem
        -- Find forward & backward moves between `p` and `u`!
        have hmoves : ∃ mv_pu mv_up : Move, applyMove mv_pu p = u ∧ applyMove mv_up u = p := by
          rcases hpu_step with h | h
          · rcases hE' (p, u) h with ha | hf
            · obtain ⟨m1, hm1⟩ := exists_move_of_arrow ha
              obtain ⟨m2, hm2⟩ := exists_move_of_arrow_rev ha
              exact ⟨m1, m2, hm1, hm2⟩
            · obtain ⟨m1, hm1⟩ := exists_move_of_fork hf
              obtain ⟨m2, hm2⟩ := exists_move_of_fork hf.symm
              exact ⟨m1, m2, hm1, hm2⟩
          · rcases hE' (u, p) h with ha | hf
            · obtain ⟨m1, hm1⟩ := exists_move_of_arrow_rev ha
              obtain ⟨m2, hm2⟩ := exists_move_of_arrow ha
              exact ⟨m1, m2, hm1, hm2⟩
            · obtain ⟨m1, hm1⟩ := exists_move_of_fork hf.symm
              obtain ⟨m2, hm2⟩ := exists_move_of_fork hf
              exact ⟨m1, m2, hm1, hm2⟩
        rcases hmoves with ⟨mv_pu, mv_up, hpu_mv, hup_mv⟩
        let steps := s₁ ++ [mv_pu, mv_up] ++ s₂
        refine ⟨steps, ?_, ?_, ?_⟩
        · have hlen_eq : steps.length = steps'.length + 2 := by
            simp only [steps, hs_eq, List.length_append, List.length_cons, List.length_nil]
            omega
          omega
        · simp only [steps, walkEnd_append, hs₁_end, walkEnd, hpu_mv, hup_mv]
          have : walkEnd p s₂ = v₀ := by
            rw [← hs₁_end, ← walkEnd_append, ← hs_eq, hend']
          exact this
        · intro x hx
          by_cases hxu : x = u
          · subst hxu
            simp only [steps, mem_walkVerts_append, walkEnd_append, hs₁_end, walkEnd, hpu_mv, hup_mv]
            refine Or.inl (Or.inr ?_)
            simp [walkVerts, hpu_mv]
          · have hxR : x ∈ R := hR_spec x hx
            have hx_cov : x ∈ walkVerts v₀ steps' :=
              hcov' x (hreach_in_E'' x hx (by rw [← hdu_eq]; exact huMax x hxR) hxu)
            rw [hs_eq, mem_walkVerts_append, hs₁_end] at hx_cov
            simp only [steps, mem_walkVerts_append, walkEnd_append, hs₁_end, walkEnd, hpu_mv, hup_mv]
            rcases hx_cov with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
  exact hmain E.card E rfl hE

/-! #### Walk Distance Bounds, Torus Projection Injectivity, Translation, and Sub-Walk Pigeonhole -/

theorem walkVerts_ab_dist_from_start {N : ℕ} (v₀ : LiftV N) (steps : List Move) :
    ∀ x ∈ walkVerts v₀ steps,
      |x.1 - v₀.1| ≤ (steps.length : ℤ) ∧ |x.2.1 - v₀.2.1| ≤ (steps.length : ℤ) := by
  induction steps generalizing v₀ with
  | nil =>
    intro x hx
    simp only [walkVerts, List.mem_singleton] at hx
    subst hx; simp
  | cons mv rest ih =>
    intro x hx
    simp only [walkVerts, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · simp; omega
    · have ⟨h1, h2⟩ := ih (applyMove mv v₀) x hrest
      have ⟨d1, d2⟩ := applyMove_ab_dist_le_one mv v₀
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor
      · calc |x.1 - v₀.1| = |(x.1 - (applyMove mv v₀).1) + ((applyMove mv v₀).1 - v₀.1)| := by ring_nf
          _ ≤ |x.1 - (applyMove mv v₀).1| + |(applyMove mv v₀).1 - v₀.1| := abs_add_le _ _
          _ ≤ (rest.length : ℤ) + 1 := by omega
      · calc |x.2.1 - v₀.2.1| = |(x.2.1 - (applyMove mv v₀).2.1) + ((applyMove mv v₀).2.1 - v₀.2.1)| := by ring_nf
          _ ≤ |x.2.1 - (applyMove mv v₀).2.1| + |(applyMove mv v₀).2.1 - v₀.2.1| := abs_add_le _ _
          _ ≤ (rest.length : ℤ) + 1 := by omega

theorem walkVerts_ab_dist_le {N : ℕ} (v₀ : LiftV N) (steps : List Move) :
    ∀ x ∈ walkVerts v₀ steps, ∀ y ∈ walkVerts v₀ steps,
      |x.1 - y.1| ≤ (steps.length : ℤ) ∧ |x.2.1 - y.2.1| ≤ (steps.length : ℤ) := by
  induction steps generalizing v₀ with
  | nil =>
    intro x hx y hy
    simp only [walkVerts, List.mem_singleton] at hx hy
    subst hx; subst hy; simp
  | cons mv rest ih =>
    intro x hx y hy
    simp only [walkVerts, List.mem_cons] at hx hy
    rcases hx with rfl | hx'
    · exact walkVerts_ab_dist_from_start x (mv :: rest) y (by simp [walkVerts, hy]) |>
        fun ⟨h1, h2⟩ => ⟨by simpa [abs_sub_comm] using h1, by simpa [abs_sub_comm] using h2⟩
    · rcases hy with rfl | hy'
      · exact walkVerts_ab_dist_from_start y (mv :: rest) x (by simp [walkVerts, hx'])
      · have ⟨h1, h2⟩ := ih (applyMove mv v₀) x hx' y hy'
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega

/-- Shifted torus projection `LiftV N → Site3D m N × ℕ` anchored at plane offset `(i₀, j₀)`. -/
def shiftProjLift {m N : ℕ} (i₀ j₀ : ZMod m) (v : LiftV N) : Site3D m N × ℕ :=
  ((i₀ + (v.1 : ZMod m), j₀ + (v.2.1 : ZMod m), v.2.2.1), v.2.2.2)

/-- Any walk of length `< m` embeds injectively into the finite 3D torus `Site3D m N × ℕ`! -/
theorem shiftProjLift_injOn_walk {m N : ℕ} (i₀ j₀ : ZMod m) (v₀ : LiftV N) (steps : List Move)
    (hlen : steps.length < m) :
    ∀ x ∈ walkVerts v₀ steps, ∀ y ∈ walkVerts v₀ steps,
      shiftProjLift i₀ j₀ x = shiftProjLift i₀ j₀ y → x = y := by
  intro x hx y hy hEq
  have ⟨h1, h2⟩ := walkVerts_ab_dist_le v₀ steps x hx y hy
  simp only [shiftProjLift, Prod.mk.injEq] at hEq
  rcases hEq with ⟨⟨hi, hj, hu⟩, ht⟩
  have hcast : ∀ a b : ℤ, i₀ + (a : ZMod m) = i₀ + (b : ZMod m) → |a - b| < (m : ℤ) → a = b := by
    intro a b hab hlt
    have hmod : (a : ZMod m) = (b : ZMod m) := add_left_cancel hab
    have hdvd : (m : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hmod
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      have h1k : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      have habs : (m : ℤ) ≤ |a - b| := by
        rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ))]
        nlinarith
      linarith
    rw [hk0, mul_zero] at hk
    omega
  have hcast' : ∀ a b : ℤ, j₀ + (a : ZMod m) = j₀ + (b : ZMod m) → |a - b| < (m : ℤ) → a = b := by
    intro a b hab hlt
    have hmod : (a : ZMod m) = (b : ZMod m) := add_left_cancel hab
    have hdvd : (m : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hmod
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      have h1k : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      have habs : (m : ℤ) ≤ |a - b| := by
        rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ))]
        nlinarith
      linarith
    rw [hk0, mul_zero] at hk
    omega
  have hx1 : x.1 = y.1 := hcast x.1 y.1 hi (by omega)
  have hx2 : x.2.1 = y.2.1 := hcast' x.2.1 y.2.1 hj (by omega)
  rcases x with ⟨xa, xb, xu, xt⟩
  rcases y with ⟨ya, yb, yu, yt⟩
  dsimp at hx1 hx2 hu ht
  subst hx1; subst hx2; subst hu; subst ht; rfl

/-- Indexing lemma: the `k`-th vertex of `walkVerts v₀ steps` equals `walkEnd v₀ (steps.take k)`. -/
theorem walkVerts_getElem {N : ℕ} (v₀ : LiftV N) (steps : List Move) (k : ℕ) (hk : k ≤ steps.length) :
    (walkVerts v₀ steps)[k]'(by rw [walkVerts_length]; omega) = walkEnd v₀ (steps.take k) := by
  induction k generalizing v₀ steps with
  | zero =>
    cases steps <;> rfl
  | succ k ih =>
    cases steps with
    | nil => simp at hk
    | cons mv rest =>
      simp only [walkVerts, List.getElem_cons_succ, List.take_succ_cons, walkEnd]
      exact ih (applyMove mv v₀) rest (by simpa using hk)

theorem mem_walkVerts_iff_exists_take {N : ℕ} (v₀ : LiftV N) (steps : List Move) (x : LiftV N) :
    x ∈ walkVerts v₀ steps ↔ ∃ k ≤ steps.length, walkEnd v₀ (steps.take k) = x := by
  constructor
  · intro hx
    obtain ⟨⟨k, hk⟩, hget⟩ := List.mem_iff_get.mp hx
    have hk' : k ≤ steps.length := by rw [walkVerts_length] at hk; omega
    refine ⟨k, hk', ?_⟩
    rw [← walkVerts_getElem v₀ steps k hk']
    exact hget
  · rintro ⟨k, hk, rfl⟩
    rw [← walkVerts_getElem v₀ steps k hk]
    exact List.getElem_mem _

/-- Translation in the `(a, b)`-plane on `LiftV N`. -/
def transLift {N : ℕ} (da db : ℤ) (v : LiftV N) : LiftV N :=
  (v.1 + da, v.2.1 + db, v.2.2.1, v.2.2.2)

theorem applyMove_transLift {N : ℕ} (da db : ℤ) (mv : Move) (v : LiftV N) :
    applyMove mv (transLift da db v) = transLift da db (applyMove mv v) := by
  rcases v with ⟨a, b, u, t⟩
  fin_cases mv <;> simp [applyMove, transLift] <;> omega

theorem walkEnd_transLift {N : ℕ} (da db : ℤ) (v : LiftV N) (steps : List Move) :
    walkEnd (transLift da db v) steps = transLift da db (walkEnd v steps) := by
  induction steps generalizing v with
  | nil => rfl
  | cons mv rest ih =>
    simp only [walkEnd, applyMove_transLift]
    exact ih (applyMove mv v)

theorem shiftProjLift_transLift {m N : ℕ} (i₀ j₀ : ZMod m) (da db : ℤ) (v : LiftV N) :
    shiftProjLift i₀ j₀ (transLift da db v) =
      shiftProjLift (i₀ + (da : ZMod m)) (j₀ + (db : ZMod m)) v := by
  simp only [shiftProjLift, transLift, Prod.mk.injEq, Int.cast_add, and_true]
  constructor <;> ring

/-- **Sub-Walk Pigeonhole Lemma (Wrap-Around Peierls Engine):**
If a walk `steps` from `v₀` of length `≤ 8 * (S.card - 1)` visits all `S.card ≥ K₀` (`1 ≤ K₀`)
distinct faults in `S`, then there exist a fault `vStar ∈ S`, a sub-walk `sub : List Move` with
`sub.length < 16 * K₀`, and a subset `S' ⊆ S` of size `K₀` all lying in `walkVerts vStar sub`! -/
theorem subwalk_pigeonhole {N : ℕ} (v₀ : LiftV N) (steps : List Move) (S : Finset (LiftV N))
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hKS : K₀ ≤ S.card)
    (hlen : steps.length ≤ 8 * (S.card - 1))
    (hcov : ∀ f ∈ S, f ∈ walkVerts v₀ steps) :
    ∃ (vStar : LiftV N) (sub : List Move) (S' : Finset (LiftV N)),
      vStar ∈ S ∧
      sub.length < 16 * K₀ ∧
      S' ⊆ S ∧
      S'.card = K₀ ∧
      ∀ f ∈ S', f ∈ walkVerts vStar sub := by
  classical
  -- Map each `f ∈ S` to a step index `idxOf f ≤ steps.length` where `walkEnd v₀ (steps.take (idxOf f)) = f`.
  let idxOf : LiftV N → ℕ := fun f =>
    if h : f ∈ S then Classical.choose ((mem_walkVerts_iff_exists_take v₀ steps f).mp (hcov f h)) else 0
  have hidx_spec : ∀ f ∈ S, idxOf f ≤ steps.length ∧ walkEnd v₀ (steps.take (idxOf f)) = f := by
    intro f hf
    simp only [idxOf, hf, dite_true]
    exact Classical.choose_spec ((mem_walkVerts_iff_exists_take v₀ steps f).mp (hcov f hf))
  have hidx_inj : Set.InjOn idxOf (S : Set (LiftV N)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have h1 := (hidx_spec f₁ hf₁).2
    have h2 := (hidx_spec f₂ hf₂).2
    rw [← h1, ← h2, heq]
  let I : Finset ℕ := S.image idxOf
  have hI_card : I.card = S.card := Finset.card_image_of_injOn hidx_inj
  have hI_spec : ∀ i ∈ I, i ≤ steps.length ∧ walkEnd v₀ (steps.take i) ∈ S := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨f, hf, rfl⟩
    exact ⟨(hidx_spec f hf).1, by rw [(hidx_spec f hf).2]; exact hf⟩
  have hI_inj : Set.InjOn (fun i => walkEnd v₀ (steps.take i)) (I : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rcases Finset.mem_image.mp hi₁ with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨f₂, hf₂, rfl⟩
    dsimp only at heq
    rw [(hidx_spec f₁ hf₁).2, (hidx_spec f₂ hf₂).2] at heq
    rw [heq]
  -- Sort `I` in strictly increasing order via `Finset.orderEmbOfFin`!
  let e : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  let q : ℕ := S.card / K₀
  have hq_pos : 1 ≤ q := Nat.div_pos hKS hK₀
  have hqK_le : q * K₀ ≤ I.card := by rw [hI_card]; exact Nat.div_mul_le_self S.card K₀
  have hS_lt_2qK : S.card < 2 * q * K₀ := by
    have hdiv := Nat.div_add_mod S.card K₀
    have hmod := Nat.mod_lt S.card (by omega : 0 < K₀)
    have hmul : q * K₀ + S.card % K₀ = S.card := by
      change (S.card / K₀) * K₀ + S.card % K₀ = S.card; rw [Nat.mul_comm]; exact hdiv
    nlinarith
  let a : Fin q → ℕ := fun r => e ⟨r.1 * K₀, by
    have hr := r.2
    have : r.1 * K₀ + K₀ ≤ q * K₀ := by
      have : r.1 + 1 ≤ q := hr
      nlinarith
    omega⟩
  let b : Fin q → ℕ := fun r => e ⟨(r.1 + 1) * K₀ - 1, by
    have hr := r.2
    have : (r.1 + 1) * K₀ ≤ q * K₀ := by nlinarith
    omega⟩
  have ha_le_b : ∀ r : Fin q, a r ≤ b r := by
    intro r
    apply e.monotone
    change r.1 * K₀ ≤ (r.1 + 1) * K₀ - 1
    rw [Nat.add_mul, one_mul]; omega
  have hb_le_next_a : ∀ (r : ℕ) (hr : r + 1 < q),
      b ⟨r, by omega⟩ ≤ a ⟨r + 1, hr⟩ := by
    intro r hr
    apply e.monotone
    change (r + 1) * K₀ - 1 ≤ (r + 1) * K₀
    omega
  -- Telescoping bound: `∑ r : Fin q, (b r - a r) ≤ steps.length`!
  have hsum_le : ∀ m (hm : m ≤ q),
      ∑ r ∈ (Finset.univ : Finset (Fin q)).filter (fun r => r.1 < m), (b r - a r) ≤
        if h : 0 < m then b ⟨m - 1, by omega⟩ else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have hsplit : (Finset.univ : Finset (Fin q)).filter (fun r => r.1 < m + 1) =
          insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin q)).filter (fun r => r.1 < m)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hprev := ihm (by omega)
      simp only [Nat.succ_pos, dite_true, Nat.add_sub_cancel]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [lt_self_iff_false, dite_false] at hprev
        have : ∑ r ∈ (Finset.univ : Finset (Fin q)).filter (fun r => r.1 < 0), (b r - a r) = 0 := by
          simp
        rw [this]; omega
      · have hm_pos : 0 < m := by omega
        simp only [hm_pos, dite_true] at hprev
        have hstep := hb_le_next_a (m - 1) (by omega)
        have heq_a : a ⟨m - 1 + 1, by omega⟩ = a ⟨m, by omega⟩ := by
          congr 1; exact Fin.ext (show m - 1 + 1 = m by omega)
        rw [heq_a] at hstep
        have hab := ha_le_b ⟨m, by omega⟩
        omega
  have htotal : ∑ r : Fin q, (b r - a r) ≤ steps.length := by
    have h := hsum_le q le_rfl
    have hfilt : (Finset.univ : Finset (Fin q)).filter (fun r => r.1 < q) = Finset.univ := by
      ext r; simp
    rw [hfilt] at h
    simp only [show 0 < q by omega, dite_true] at h
    have hb_mem : b ⟨q - 1, by omega⟩ ∈ I := Finset.orderEmbOfFin_mem I rfl _
    exact le_trans h (hI_spec _ hb_mem).1
  -- Pigeonhole: some `r* : Fin q` has `b r* - a r* < 16 * K₀`!
  have hex_r : ∃ r : Fin q, b r - a r < 16 * K₀ := by
    by_contra hall
    push Not at hall
    have hge : q * (16 * K₀) ≤ ∑ r : Fin q, (b r - a r) := by
      calc q * (16 * K₀) = ∑ _r : Fin q, (16 * K₀) := by simp
        _ ≤ ∑ r : Fin q, (b r - a r) := Finset.sum_le_sum fun r _ => hall r
    have hlt : steps.length < q * (16 * K₀) := by
      have : 8 * (2 * q * K₀) = q * (16 * K₀) := by ring
      omega
    omega
  rcases hex_r with ⟨r, hr_len⟩
  have ha_mem : a r ∈ I := Finset.orderEmbOfFin_mem I rfl _
  have hb_mem : b r ∈ I := Finset.orderEmbOfFin_mem I rfl _
  have hb_le_steps : b r ≤ steps.length := (hI_spec _ hb_mem).1
  have hidx_lt : ∀ j : Fin K₀, r.1 * K₀ + j.1 < I.card := by
    intro j
    have h1 : (r.1 + 1) * K₀ ≤ q * K₀ := Nat.mul_le_mul_right K₀ r.2
    rw [Nat.add_mul, one_mul] at h1
    have hj := j.2
    omega
  let vStar : LiftV N := walkEnd v₀ (steps.take (a r))
  let sub : List Move := (steps.drop (a r)).take (b r - a r)
  let g : Fin K₀ → LiftV N := fun j =>
    walkEnd v₀ (steps.take (e ⟨r.1 * K₀ + j.1, hidx_lt j⟩))
  let S' : Finset (LiftV N) := Finset.univ.image g
  refine ⟨vStar, sub, S', (hI_spec _ ha_mem).2, ?_, ?_, ?_, ?_⟩
  · have : sub.length = b r - a r := by
      simp only [sub, List.length_take, List.length_drop]
      omega
    omega
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
    exact (hI_spec _ (Finset.orderEmbOfFin_mem I rfl _)).2
  · rw [Finset.card_image_of_injective _ (by
      intro j₁ j₂ heq
      have h1 := Finset.orderEmbOfFin_mem I rfl ⟨r.1 * K₀ + j₁.1, hidx_lt j₁⟩
      have h2 := Finset.orderEmbOfFin_mem I rfl ⟨r.1 * K₀ + j₂.1, hidx_lt j₂⟩
      have heq_e := hI_inj h1 h2 heq
      have heq_idx := e.injective heq_e
      simp only [Fin.mk.injEq] at heq_idx
      exact Fin.ext (by omega))]
    simp
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
    let idx : ℕ := e ⟨r.1 * K₀ + j.1, hidx_lt j⟩
    have ha_le : a r ≤ idx := by
      apply e.monotone; change r.1 * K₀ ≤ r.1 * K₀ + j.1; omega
    have h_le_b : idx ≤ b r := by
      apply e.monotone; change r.1 * K₀ + j.1 ≤ (r.1 + 1) * K₀ - 1
      rw [Nat.add_mul, one_mul]; have := j.2; omega
    have hsub_len : sub.length = b r - a r := by
      simp only [sub, List.length_take, List.length_drop]; omega
    rw [mem_walkVerts_iff_exists_take]
    refine ⟨idx - a r, by omega, ?_⟩
    have htake_sub : sub.take (idx - a r) = (steps.drop (a r)).take (idx - a r) := by
      simp only [sub, List.take_take, Nat.min_eq_left (by omega : idx - a r ≤ b r - a r)]
    rw [htake_sub, ← walkEnd_append]
    have hcat : steps.take (a r) ++ (steps.drop (a r)).take (idx - a r) = steps.take idx := by
      have h1 : steps.take idx = (steps.take idx).take (a r) ++ (steps.take idx).drop (a r) :=
        (List.take_append_drop (a r) (steps.take idx)).symm
      rw [h1, List.take_take, Nat.min_eq_left ha_le, List.drop_take]
    rw [hcat]

end WalkEncoding

/-! ### 5. Peierls Union Bound and Proof of Measurable Proposition 6.15 -/

section PeierlsBound

/-- **Measurable Proposition 6.15 (faithful repair of `Sec06.Proposition_6_15_Stmt`):**
Identical to `Sec06.Proposition_6_15_Stmt`, adding the standard cylinder-measurability hypothesis
`IsMeasurable3DHistory H` (omitted in `Sec06_FiniteSpace.Random3DHistory` and shown necessary by
`not_proposition_6_15_stmt` in Section 1). -/
def Proposition_6_15_Measurable_Stmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (Tr : DetTr S),
    ∃ (ε₀ c₁ d₁ : ℝ), 0 < ε₀ ∧ 0 < c₁ ∧ 0 < d₁ ∧
      ∀ (N L : ℕ), 0 < N → 0 < L →
        let m : ℕ := max 1 (Nat.ceil (c₁ * Real.log ((N * L : ℕ) : ℝ)))
        ∀ (ξ : DiscreteHistory N S), Tr.IsTrajectory ξ →
          ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
            ∀ (H : Random3DHistory m N S),
              IsMeasurable3DHistory H →
              IsPerturbedGacsReifTrajectory Tr ε H →
              (∀ ω w, H.η ω w 0 = gacsReifLift (m := m) ξ w 0) →
              ∀ (t : ℕ), 0 < t → t ≤ L → ∀ (w : Site3D m N),
                (H.μ { ω | H.η ω w t ≠ gacsReifLift (m := m) ξ w t }).toReal ≤ d₁ * ε

private theorem toReal_measure_biUnion_finset_le {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Finset β) (f : β → Set α) :
    (μ (⋃ b ∈ s, f b)).toReal ≤ ∑ b ∈ s, (μ (f b)).toReal := by
  rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top μ (f b))]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun b _ => measure_ne_top μ (f b))
    (measure_biUnion_finset_le s f)

private theorem geom_sum_48_le (B : ℕ) :
    ∑ len ∈ Finset.range (B + 1), (2 : ℝ) * (48 : ℝ) ^ len ≤ 4 * (48 : ℝ) ^ B := by
  induction B with
  | zero => norm_num
  | succ B ih =>
    rw [Finset.sum_range_succ]
    have hpow : (0 : ℝ) ≤ (48 : ℝ) ^ B := by positivity
    rw [pow_succ]
    linarith

private theorem geom_sum_half_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
  have hle : ∑ j ∈ Finset.range n, r ^ j ≤ ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hr0 hr j
  have h2 : ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n
    rw [hgeom]
    have hdiv : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n := by ring
    rw [hdiv]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  exact le_trans hle h2

/-- Elementary asymptotic inequality for the wrap-around union bound when `x = N * L ≥ 2`:
with `m = max 1 ⌈4000 * log x⌉₊` and `K₀ = m / 32`, we have `m^2 * x * 48^16 ≤ 10^(K₀ - 1)`. -/
private theorem wrap_asymptotic_bound {x : ℕ} (hx : 2 ≤ x) :
    let m : ℕ := max 1 (Nat.ceil ((4000 : ℝ) * Real.log (x : ℝ)))
    let K₀ : ℕ := m / 32
    2 ≤ K₀ ∧ 16 * K₀ < m ∧
      (m : ℝ) ^ 2 * (x : ℝ) * (48 : ℝ) ^ 16 ≤ (10 : ℝ) ^ (K₀ - 1) := by
  intro m K₀
  have hx_ge2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogx_ge : (1 / 2 : ℝ) < Real.log (x : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx_ge2)
  have hm_ge_real : (4000 : ℝ) * Real.log (x : ℝ) ≤ (m : ℝ) := by
    have h1 : (Nat.ceil ((4000 : ℝ) * Real.log (x : ℝ)) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 1 _
    exact le_trans (Nat.le_ceil _) h1
  have hm_ge2000 : 2000 ≤ m := by
    have : (2000 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this.le
  have hK₀_ge2 : 2 ≤ K₀ := by dsimp [K₀]; omega
  have h16K₀_lt : 16 * K₀ < m := by dsimp [K₀]; omega
  refine ⟨hK₀_ge2, h16K₀_lt, ?_⟩
  -- Upper bound `m ≤ 4000 * x`:
  have hlog_le_x : Real.log (x : ℝ) ≤ (x : ℝ) := by
    have := Real.log_le_sub_one_of_pos hx_pos; linarith
  have hm_le_4000x : (m : ℝ) ≤ 4000 * (x : ℝ) := by
    have hceil : Nat.ceil ((4000 : ℝ) * Real.log (x : ℝ)) ≤ 4000 * x := by
      rw [Nat.ceil_le]
      push_cast
      linarith
    have hm_nat : m ≤ 4000 * x := max_le (by omega) hceil
    exact_mod_cast hm_nat
  -- Lower bound `100 * log x ≤ (K₀ - 1 : ℕ)`:
  have hK₀_sub : (100 : ℝ) * Real.log (x : ℝ) ≤ ((K₀ - 1 : ℕ) : ℝ) := by
    have hdiv : m < 32 * (K₀ + 1) := by dsimp [K₀]; omega
    have hdivR : (m : ℝ) < 32 * ((K₀ : ℝ) + 1) := by exact_mod_cast hdiv
    have hcast : ((K₀ - 1 : ℕ) : ℝ) = (K₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K₀), Nat.cast_one]
    rw [hcast]
    linarith
  -- Step 1: `(x : ℝ) ^ 200 ≤ 10 ^ (K₀ - 1)` via `exp 2 < 10`:
  have hexp2_lt10 : Real.exp 2 ≤ 10 := by
    have he1 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he2]
    have he1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  have hx200_le : (x : ℝ) ^ 200 ≤ (10 : ℝ) ^ (K₀ - 1) := by
    calc (x : ℝ) ^ 200
        = (Real.exp (Real.log (x : ℝ))) ^ 200 := by rw [Real.exp_log hx_pos]
      _ = Real.exp ((200 : ℕ) * Real.log (x : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (((K₀ - 1 : ℕ) : ℝ) * 2) := by
          apply Real.exp_le_exp.mpr
          push_cast; linarith
      _ = (Real.exp 2) ^ (K₀ - 1) := by rw [Real.exp_nat_mul]
      _ ≤ (10 : ℝ) ^ (K₀ - 1) := pow_le_pow_left₀ (Real.exp_pos 2).le hexp2_lt10 _
  -- Step 2: `m^2 * x * 48^16 ≤ x^200`:
  have hm_le_x13 : (m : ℝ) ≤ (x : ℝ) ^ 13 := by
    have h4000 : (4000 : ℝ) ≤ (x : ℝ) ^ 12 := by
      calc (4000 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
        _ ≤ (x : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hx_ge2 12
    calc (m : ℝ) ≤ 4000 * (x : ℝ) := hm_le_4000x
      _ ≤ (x : ℝ) ^ 12 * (x : ℝ) := mul_le_mul_of_nonneg_right h4000 hx_pos.le
      _ = (x : ℝ) ^ 13 := by ring
  have h48_le_x96 : (48 : ℝ) ^ 16 ≤ (x : ℝ) ^ 96 := by
    calc (48 : ℝ) ^ 16 ≤ ((2 : ℝ) ^ 6) ^ 16 := by norm_num
      _ = (2 : ℝ) ^ 96 := by ring
      _ ≤ (x : ℝ) ^ 96 := pow_le_pow_left₀ (by norm_num) hx_ge2 96
  have hprod_le : (m : ℝ) ^ 2 * (x : ℝ) * (48 : ℝ) ^ 16 ≤ (x : ℝ) ^ 200 := by
    have hm2 : (m : ℝ) ^ 2 ≤ ((x : ℝ) ^ 13) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_x13 2
    calc (m : ℝ) ^ 2 * (x : ℝ) * (48 : ℝ) ^ 16
        ≤ ((x : ℝ) ^ 13) ^ 2 * (x : ℝ) * (x : ℝ) ^ 96 := by
          gcongr
      _ = (x : ℝ) ^ 123 := by ring
      _ ≤ (x : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by omega)
  exact le_trans hprod_le hx200_le

/-- Torus fault set extracted from a finite `Move`-walk `stepsVec` starting at `vStart` with
plane anchor `(i₀, j₀)` and selected fault-visit indices `mask`. -/
def walkFaultSet {m N : ℕ} (i₀ j₀ : ZMod m) (vStart : LiftV N)
    {len : ℕ} (stepsVec : Fin len → Move) (mask : Finset (Fin (len + 1))) :
    Finset (Site3D m N × ℕ) :=
  let steps := List.ofFn stepsVec
  mask.image fun j => shiftProjLift i₀ j₀ (walkEnd vStart (steps.take j.1))

/-- **Main Theorem (`proposition_6_15_measurable` — Gács–Reif 3D Reliable Simulation):**
Faithful proof of Proposition 6.15 of Peter Gács, *Reliable Cellular Automata with
Self-Organization* (`arXiv:math/0003117v2`, Section 6.2), with explicit universal constants
`ε₀ = 1 / (10 * 48^16)`, `c₁ = 4000`, `d₁ = 12`, for all measurable `ε`-perturbed 3D Gács–Reif
trajectories. -/
theorem proposition_6_15_measurable : Proposition_6_15_Measurable_Stmt := by
  classical
  intro S _ _ Tr
  refine ⟨1 / (10 * (48 : ℝ) ^ 16), 4000, 12, by positivity, by norm_num, by norm_num, ?_⟩
  intro N L hN hL
  dsimp only
  set m : ℕ := max 1 (Nat.ceil ((4000 : ℝ) * Real.log ((N * L : ℕ) : ℝ))) with hm_def
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  intro ξ hξ ε hε_pos hε_lt H hMeas hPert hinit t ht_pos ht_le w₀
  rcases w₀ with ⟨i₀, j₀, n₀⟩
  let Dev : Set H.Ω :=
    { ω | H.η ω (i₀, j₀, n₀) t ≠ gacsReifLift (m := m) ξ (i₀, j₀, n₀) t }
  -- Case 1: `N * L = 1` (so `t = 1` and a deviation at `(w₀, 1)` is itself a single fault!).
  by_cases hNL1 : N * L ≤ 1
  · have hL1 : L = 1 := by nlinarith
    have ht1 : t = 1 := by omega
    subst ht1
    have hsub : Dev ⊆ FaultEvent Tr H {((i₀, j₀, n₀), 1)} := by
      intro ω hω
      simp only [FaultEvent, Finset.mem_singleton, forall_eq, IsFault]
      refine ⟨le_rfl, ?_⟩
      have h0 : (fun u => H.η ω u 0) = (fun u => gacsReifLift (m := m) ξ u 0) :=
        funext fun u => hinit ω u
      rw [show (1 : ℕ) - 1 = 0 from rfl, h0, ← gacsReifLift_isTrajectory Tr hξ (i₀, j₀, n₀) 0]
      exact hω
    have hmeas_le : (H.μ Dev).toReal ≤ (H.μ (FaultEvent Tr H {((i₀, j₀, n₀), 1)})).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hflt := prob_faultEvent_le Tr hm_pos hN hε_pos.le H hMeas hPert 1 {((i₀, j₀, n₀), 1)}
      (by intro p hp; simp at hp; subst hp; omega)
    simp only [Finset.card_singleton, pow_one] at hflt
    linarith
  · -- Case 2: `2 ≤ N * L` (Peierls union bound split at `K₀ = m / 32`).
    have hNL2 : 2 ≤ N * L := by omega
    set K₀ : ℕ := m / 32
    have ⟨hK₀_ge2, h16K₀_lt, hwrap⟩ := wrap_asymptotic_bound hNL2
    change 2 ≤ K₀ at hK₀_ge2
    change 16 * K₀ < m at h16K₀_lt
    change (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) * (48 : ℝ) ^ 16 ≤ (10 : ℝ) ^ (K₀ - 1) at hwrap
    let v₀ : LiftV N := (0, 0, n₀, t)
    -- Small-cluster finite event family (`1 ≤ k < K₀`):
    let SmallData (k : ℕ) : Type :=
      Σ (len : Fin (8 * (k - 1) + 1)), (Fin len.1 → Move) × Finset (Fin (len.1 + 1))
    let F_small (k : ℕ) (d : SmallData k) : Finset (Site3D m N × ℕ) :=
      walkFaultSet i₀ j₀ v₀ d.2.1 d.2.2
    let ValidSmall (k : ℕ) : Finset (SmallData k) :=
      Finset.univ.filter fun d => (F_small k d).card = k ∧ ∀ p ∈ F_small k d, 1 ≤ p.2 ∧ p.2 ≤ t
    -- Large-cluster (wrap-around) finite event family (`k ≥ K₀`):
    let LargeData : Type :=
      Site3D m N × Fin L ×
        Σ (len : Fin (16 * K₀)), (Fin len.1 → Move) × Finset (Fin (len.1 + 1))
    let F_large (d : LargeData) : Finset (Site3D m N × ℕ) :=
      let wStar := d.1
      let tStar := d.2.1.1 + 1
      walkFaultSet wStar.1 wStar.2.1 (0, 0, wStar.2.2, tStar) d.2.2.2.1 d.2.2.2.2
    let ValidLarge : Finset LargeData :=
      Finset.univ.filter fun d => (F_large d).card = K₀ ∧ ∀ p ∈ F_large d, 1 ≤ p.2 ∧ p.2 ≤ t
    let SmallEv : Set H.Ω :=
      ⋃ k ∈ Finset.Ico 1 K₀, ⋃ d ∈ ValidSmall k, FaultEvent Tr H (F_small k d)
    let LargeEv : Set H.Ω :=
      ⋃ d ∈ ValidLarge, FaultEvent Tr H (F_large d)
    -- Step 1: Deterministic covering `Dev ⊆ SmallEv ∪ LargeEv`!
    have hDev_sub : Dev ⊆ SmallEv ∪ LargeEv := by
      intro ω hω
      have hdev : H.η ω (i₀, j₀, n₀) t ≠ ξ n₀ t := hω
      obtain ⟨S, E, hSne, hSF, hE_af, hReach, hE_card⟩ :=
        exists_explanation_subgraph Tr hN hξ (H.η ω) (hinit ω) i₀ j₀ n₀ ht_pos hdev
      obtain ⟨steps, hsteps_len, _, hsteps_cov⟩ :=
        exists_closed_walk_covering E (fun e he => (hE_af e he).1) v₀
      have hsteps_bd : steps.length ≤ 8 * (S.card - 1) := by omega
      have hS_cov : ∀ f ∈ S, f ∈ walkVerts v₀ steps := fun f hf => hsteps_cov f (hReach f hf)
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      by_cases hsmall : S.card < K₀
      · left
        simp only [SmallEv, Set.mem_iUnion, exists_prop]
        refine ⟨S.card, Finset.mem_Ico.mpr ⟨hS_pos, hsmall⟩, ?_⟩
        let len : Fin (8 * (S.card - 1) + 1) := ⟨steps.length, by omega⟩
        let stepsVec : Fin len.1 → Move := fun i => steps[i.1]'i.2
        have hofFn : List.ofFn stepsVec = steps := List.ofFn_getElem
        let mask : Finset (Fin (len.1 + 1)) :=
          Finset.univ.filter fun j => walkEnd v₀ (steps.take j.1) ∈ S
        let d : SmallData S.card := ⟨len, stepsVec, mask⟩
        have hF_eq : F_small S.card d = S.image (shiftProjLift i₀ j₀) := by
          ext p
          simp only [F_small, walkFaultSet, d, hofFn, Finset.mem_image, mask, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hjS, rfl⟩
            exact ⟨walkEnd v₀ (steps.take j.1), hjS, rfl⟩
          · rintro ⟨f, hfS, rfl⟩
            obtain ⟨j, hjle, hjeq⟩ := (mem_walkVerts_iff_exists_take v₀ steps f).mp (hS_cov f hfS)
            exact ⟨⟨j, show j < len.1 + 1 by dsimp [len]; omega⟩, by simpa [hjeq] using hfS, by simp [hjeq]⟩
        have hlen_lt_m : steps.length < m := by
          have : 8 * (S.card - 1) < 16 * K₀ := by omega
          omega
        have hinj : Set.InjOn (shiftProjLift i₀ j₀) (S : Set (LiftV N)) :=
          fun x hx y hy hEq =>
            shiftProjLift_injOn_walk i₀ j₀ v₀ steps hlen_lt_m x (hS_cov x hx) y (hS_cov y hy) hEq
        have hcard_F : (F_small S.card d).card = S.card := by
          rw [hF_eq, Finset.card_image_of_injOn hinj]
        have hvalid : d ∈ ValidSmall S.card := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_F, ?_⟩
          intro p hp
          rw [hF_eq] at hp
          rcases Finset.mem_image.mp hp with ⟨f, hfS, rfl⟩
          exact ⟨(hSF f hfS).1, (hSF f hfS).2.1⟩
        refine ⟨d, hvalid, ?_⟩
        intro p hp
        rw [hF_eq] at hp
        rcases Finset.mem_image.mp hp with ⟨f, hfS, rfl⟩
        exact (hSF f hfS).2.2
      · right
        have hKS : K₀ ≤ S.card := by omega
        obtain ⟨vStar, sub, S', hvStarS, hsub_lt, hS'_sub, hS'_card, hS'_cov⟩ :=
          subwalk_pigeonhole v₀ steps S (by omega) hKS hsteps_bd hS_cov
        let wStar : Site3D m N := (shiftProjLift i₀ j₀ vStar).1
        have htStar_bounds : 1 ≤ vStar.2.2.2 ∧ vStar.2.2.2 ≤ t :=
          ⟨(hSF vStar hvStarS).1, (hSF vStar hvStarS).2.1⟩
        let tIdx : Fin L := ⟨vStar.2.2.2 - 1, by omega⟩
        have htIdx_eq : tIdx.1 + 1 = vStar.2.2.2 := by dsimp [tIdx]; omega
        let len : Fin (16 * K₀) := ⟨sub.length, hsub_lt⟩
        let stepsVec : Fin len.1 → Move := fun i => sub[i.1]'i.2
        have hofFn : List.ofFn stepsVec = sub := List.ofFn_getElem
        let mask : Finset (Fin (len.1 + 1)) :=
          Finset.univ.filter fun j => walkEnd vStar (sub.take j.1) ∈ S'
        let d : LargeData := (wStar, tIdx, ⟨len, stepsVec, mask⟩)
        have hvStar_trans : vStar = transLift vStar.1 vStar.2.1 (0, 0, wStar.2.2, tIdx.1 + 1) := by
          rcases vStar with ⟨va, vb, vu, vt⟩
          simp [transLift, wStar, shiftProjLift, htIdx_eq]
        have hF_eq : F_large d = S'.image (shiftProjLift i₀ j₀) := by
          ext p
          simp only [F_large, walkFaultSet, d, hofFn, Finset.mem_image, mask, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hproj_eq : ∀ j : Fin (len.1 + 1),
              shiftProjLift wStar.1 wStar.2.1
                (walkEnd (0, 0, wStar.2.2, tIdx.1 + 1) (sub.take j.1)) =
              shiftProjLift i₀ j₀ (walkEnd vStar (sub.take j.1)) := by
            intro j
            conv_rhs => rw [hvStar_trans, walkEnd_transLift, shiftProjLift_transLift]
            rfl
          constructor
          · rintro ⟨j, hjS', rfl⟩
            exact ⟨walkEnd vStar (sub.take j.1), hjS', (hproj_eq j).symm⟩
          · rintro ⟨f, hfS', rfl⟩
            obtain ⟨j, hjle, hjeq⟩ := (mem_walkVerts_iff_exists_take vStar sub f).mp (hS'_cov f hfS')
            have hjlt : j < len.1 + 1 := by dsimp [len]; omega
            refine ⟨⟨j, hjlt⟩, by simpa [hjeq] using hfS', ?_⟩
            rw [hproj_eq ⟨j, hjlt⟩, hjeq]
        have hsub_lt_m : sub.length < m := lt_trans hsub_lt h16K₀_lt
        have hinj : Set.InjOn (shiftProjLift i₀ j₀) (S' : Set (LiftV N)) :=
          fun x hx y hy hEq =>
            shiftProjLift_injOn_walk i₀ j₀ vStar sub hsub_lt_m x (hS'_cov x hx) y (hS'_cov y hy) hEq
        have hcard_F : (F_large d).card = K₀ := by
          rw [hF_eq, Finset.card_image_of_injOn hinj, hS'_card]
        have hvalid : d ∈ ValidLarge := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_F, ?_⟩
          intro p hp
          rw [hF_eq] at hp
          rcases Finset.mem_image.mp hp with ⟨f, hfS', rfl⟩
          exact ⟨(hSF f (hS'_sub hfS')).1, (hSF f (hS'_sub hfS')).2.1⟩
        simp only [LargeEv, Set.mem_iUnion, exists_prop]
        refine ⟨d, hvalid, ?_⟩
        intro p hp
        rw [hF_eq] at hp
        rcases Finset.mem_image.mp hp with ⟨f, hfS', rfl⟩
        exact (hSF f (hS'_sub hfS')).2.2
    -- Step 2: Union bound for `SmallEv`: `(H.μ SmallEv).toReal ≤ 8 * ε`!
    have hSmall_le : (H.μ SmallEv).toReal ≤ 8 * ε := by
      have h1 : (H.μ SmallEv).toReal ≤
          ∑ k ∈ Finset.Ico 1 K₀, (H.μ (⋃ d ∈ ValidSmall k, FaultEvent Tr H (F_small k d))).toReal :=
        toReal_measure_biUnion_finset_le H.μ _ _
      have h2 : ∀ k ∈ Finset.Ico 1 K₀,
          (H.μ (⋃ d ∈ ValidSmall k, FaultEvent Tr H (F_small k d))).toReal ≤
            4 * (48 : ℝ) ^ (8 * (k - 1)) * ε ^ k := by
        intro k _
        have hu := toReal_measure_biUnion_finset_le H.μ (ValidSmall k) (fun d => FaultEvent Tr H (F_small k d))
        have hterm : ∑ d ∈ ValidSmall k, (H.μ (FaultEvent Tr H (F_small k d))).toReal ≤
            ((ValidSmall k).card : ℝ) * ε ^ k := by
          calc ∑ d ∈ ValidSmall k, (H.μ (FaultEvent Tr H (F_small k d))).toReal
              ≤ ∑ _d ∈ ValidSmall k, ε ^ k := by
                refine Finset.sum_le_sum fun d hd => ?_
                have ⟨hcard, hbd⟩ := (Finset.mem_filter.mp hd).2
                have hb := prob_faultEvent_le Tr hm_pos hN hε_pos.le H hMeas hPert t (F_small k d) hbd
                rwa [hcard] at hb
            _ = ((ValidSmall k).card : ℝ) * ε ^ k := by simp
        have hcard_le : ((ValidSmall k).card : ℝ) ≤ 4 * (48 : ℝ) ^ (8 * (k - 1)) := by
          have hsub_card : (ValidSmall k).card ≤ Fintype.card (SmallData k) :=
            Finset.card_le_univ _
          have hft : (Fintype.card (SmallData k) : ℝ) =
              ∑ len ∈ Finset.range (8 * (k - 1) + 1), (2 : ℝ) * (48 : ℝ) ^ len := by
            simp only [SmallData, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi,
              Fintype.card_finset, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
            rw [Fin.sum_univ_eq_sum_range (fun len => 24 ^ len * 2 ^ (len + 1))]
            push_cast
            refine Finset.sum_congr rfl fun len _ => ?_
            rw [pow_succ, show (48 : ℝ) = 24 * 2 by norm_num, mul_pow]
            ring
          calc ((ValidSmall k).card : ℝ) ≤ (Fintype.card (SmallData k) : ℝ) := by exact_mod_cast hsub_card
            _ = ∑ len ∈ Finset.range (8 * (k - 1) + 1), (2 : ℝ) * (48 : ℝ) ^ len := hft
            _ ≤ 4 * (48 : ℝ) ^ (8 * (k - 1)) := geom_sum_48_le _
        exact le_trans hu (le_trans hterm (mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hε_pos.le _)))
      have hsum3 : ∑ k ∈ Finset.Ico 1 K₀, 4 * (48 : ℝ) ^ (8 * (k - 1)) * ε ^ k ≤ 8 * ε := by
        have hreindex : ∑ k ∈ Finset.Ico 1 K₀, 4 * (48 : ℝ) ^ (8 * (k - 1)) * ε ^ k =
            4 * ε * ∑ j ∈ Finset.range (K₀ - 1), ((48 : ℝ) ^ 8 * ε) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq
            simp only [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            have hk_eq : k = (k - 1) + 1 := by omega
            calc 4 * (48 : ℝ) ^ (8 * (k - 1)) * ε ^ k
                = 4 * (48 : ℝ) ^ (8 * (k - 1)) * (ε ^ (k - 1) * ε) := by rw [← pow_succ, ← hk_eq]
              _ = 4 * ε * ((48 : ℝ) ^ 8 * ε) ^ (k - 1) := by rw [pow_mul, mul_pow]; ring
        rw [hreindex]
        have hr_le : (48 : ℝ) ^ 8 * ε ≤ 1 / 2 := by
          have h48_pos : (0 : ℝ) < (48 : ℝ) ^ 8 := by positivity
          have h10 : 2 * (48 : ℝ) ^ 8 ≤ 10 * (48 : ℝ) ^ 16 := by
            have : (1 : ℝ) ≤ (48 : ℝ) ^ 8 := by norm_num
            have hsq : (48 : ℝ) ^ 16 = (48 : ℝ) ^ 8 * (48 : ℝ) ^ 8 := by ring
            nlinarith
          have hε_le : ε ≤ 1 / (2 * (48 : ℝ) ^ 8) :=
            le_trans hε_lt.le (one_div_le_one_div_of_le (by positivity) h10)
          calc (48 : ℝ) ^ 8 * ε ≤ (48 : ℝ) ^ 8 * (1 / (2 * (48 : ℝ) ^ 8)) :=
                mul_le_mul_of_nonneg_left hε_le h48_pos.le
            _ = 1 / 2 := by field_simp
        have hg := geom_sum_half_le (by positivity : (0 : ℝ) ≤ (48 : ℝ) ^ 8 * ε) hr_le (K₀ - 1)
        nlinarith
      exact le_trans h1 (le_trans (Finset.sum_le_sum h2) hsum3)
    -- Step 3: Union bound for `LargeEv`: `(H.μ LargeEv).toReal ≤ 4 * ε`!
    have hLarge_le : (H.μ LargeEv).toReal ≤ 4 * ε := by
      have hu := toReal_measure_biUnion_finset_le H.μ ValidLarge (fun d => FaultEvent Tr H (F_large d))
      have hterm : ∑ d ∈ ValidLarge, (H.μ (FaultEvent Tr H (F_large d))).toReal ≤
          (ValidLarge.card : ℝ) * ε ^ K₀ := by
        calc ∑ d ∈ ValidLarge, (H.μ (FaultEvent Tr H (F_large d))).toReal
            ≤ ∑ _d ∈ ValidLarge, ε ^ K₀ := by
              refine Finset.sum_le_sum fun d hd => ?_
              have ⟨hcard, hbd⟩ := (Finset.mem_filter.mp hd).2
              have hb := prob_faultEvent_le Tr hm_pos hN hε_pos.le H hMeas hPert t (F_large d) hbd
              rwa [hcard] at hb
          _ = (ValidLarge.card : ℝ) * ε ^ K₀ := by simp
      have hcard_le : (ValidLarge.card : ℝ) ≤
          (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) * (4 * (48 : ℝ) ^ (16 * K₀)) := by
        have hsub_card : ValidLarge.card ≤ Fintype.card LargeData := Finset.card_le_univ _
        have hft : (Fintype.card LargeData : ℝ) =
            (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) *
              ∑ len ∈ Finset.range (16 * K₀), (2 : ℝ) * (48 : ℝ) ^ len := by
          simp only [LargeData, Site3D, Fintype.card_prod, Fintype.card_sigma, Fintype.card_pi,
            Fintype.card_finset, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
          rw [Fin.sum_univ_eq_sum_range (fun len => 24 ^ len * 2 ^ (len + 1))]
          push_cast
          have hsum_eq : ∑ len ∈ Finset.range (16 * K₀), ((24 : ℝ) ^ len * 2 ^ (len + 1)) =
              ∑ len ∈ Finset.range (16 * K₀), (2 : ℝ) * (48 : ℝ) ^ len := by
            refine Finset.sum_congr rfl fun len _ => ?_
            rw [pow_succ, show (48 : ℝ) = 24 * 2 by norm_num, mul_pow]
            ring
          rw [hsum_eq]; ring
        have hgeom : ∑ len ∈ Finset.range (16 * K₀), (2 : ℝ) * (48 : ℝ) ^ len ≤
            4 * (48 : ℝ) ^ (16 * K₀) := by
          have h1 : 16 * K₀ = (16 * K₀ - 1) + 1 := by omega
          rw [h1]
          calc ∑ len ∈ Finset.range ((16 * K₀ - 1) + 1), (2 : ℝ) * (48 : ℝ) ^ len
              ≤ 4 * (48 : ℝ) ^ (16 * K₀ - 1) := geom_sum_48_le _
            _ ≤ 4 * (48 : ℝ) ^ ((16 * K₀ - 1) + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        calc (ValidLarge.card : ℝ) ≤ (Fintype.card LargeData : ℝ) := by exact_mod_cast hsub_card
          _ = (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) *
                ∑ len ∈ Finset.range (16 * K₀), (2 : ℝ) * (48 : ℝ) ^ len := hft
          _ ≤ (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) * (4 * (48 : ℝ) ^ (16 * K₀)) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
      have hfactor : (48 : ℝ) ^ 16 * ε ≤ 1 / 10 := by
        have h48 : (0 : ℝ) < (48 : ℝ) ^ 16 := by positivity
        calc (48 : ℝ) ^ 16 * ε ≤ (48 : ℝ) ^ 16 * (1 / (10 * (48 : ℝ) ^ 16)) :=
              mul_le_mul_of_nonneg_left hε_lt.le h48.le
          _ = 1 / 10 := by field_simp
      have hK_eq : K₀ = (K₀ - 1) + 1 := by omega
      have hfinal : (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) * (4 * (48 : ℝ) ^ (16 * K₀)) * ε ^ K₀ ≤ 4 * ε := by
        have hpow_split : (48 : ℝ) ^ (16 * K₀) * ε ^ K₀ =
            (48 : ℝ) ^ 16 * ε * ((48 : ℝ) ^ 16 * ε) ^ (K₀ - 1) := by
          have hexp : 16 * K₀ = 16 * (K₀ - 1) + 16 := by omega
          calc (48 : ℝ) ^ (16 * K₀) * ε ^ K₀
              = (48 : ℝ) ^ (16 * (K₀ - 1) + 16) * (ε ^ (K₀ - 1) * ε) := by
                  rw [hexp, ← pow_succ, ← hK_eq]
            _ = (48 : ℝ) ^ 16 * ε * ((48 : ℝ) ^ 16 * ε) ^ (K₀ - 1) := by
                  rw [pow_add, pow_mul, mul_pow]; ring
        have hpow_le : ((48 : ℝ) ^ 16 * ε) ^ (K₀ - 1) ≤ 1 / (10 : ℝ) ^ (K₀ - 1) := by
          rw [← one_div_pow]
          exact pow_le_pow_left₀ (by positivity) hfactor (K₀ - 1)
        calc (m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) * (4 * (48 : ℝ) ^ (16 * K₀)) * ε ^ K₀
            = 4 * ((m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ)) * ((48 : ℝ) ^ (16 * K₀) * ε ^ K₀) := by ring
          _ = 4 * ε * ((m : ℝ) ^ 2 * ((N * L : ℕ) : ℝ) * (48 : ℝ) ^ 16 *
                ((48 : ℝ) ^ 16 * ε) ^ (K₀ - 1)) := by rw [hpow_split]; ring
          _ ≤ 4 * ε * ((10 : ℝ) ^ (K₀ - 1) * (1 / (10 : ℝ) ^ (K₀ - 1))) := by
              gcongr
          _ = 4 * ε := by
              have h10 : (10 : ℝ) ^ (K₀ - 1) ≠ 0 := by positivity
              field_simp
      exact le_trans hu (le_trans hterm
        (le_trans (mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hε_pos.le _)) hfinal))
    -- Step 4: Combine `SmallEv` and `LargeEv`: `≤ 8 * ε + 4 * ε = 12 * ε`!
    have hcomb : (H.μ Dev).toReal ≤ (H.μ SmallEv).toReal + (H.μ LargeEv).toReal := by
      have h1 : H.μ Dev ≤ H.μ SmallEv + H.μ LargeEv :=
        le_trans (measure_mono hDev_sub) (measure_union_le SmallEv LargeEv)
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    linarith

end PeierlsBound

end Gacs.Sec06.GacsReif
