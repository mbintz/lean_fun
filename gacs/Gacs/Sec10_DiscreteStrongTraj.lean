import Gacs.Sec07_Media
import Gacs.Sec10_BaseLevel
import Gacs.Sec20_ColonyTower
import Gacs.Sec21_SelfOrgHooks
import Gacs.Sec21_DeterministicConeCover
import Gacs.Sec20_ReliableCompConeCover
import Gacs.MainTheorems
import Mathlib.Tactic

/-!
# Section 10 Discrete-Time Strong-Trajectory Embeddings & `c * ε` Base-Level Rescaling

Closes two concrete end-to-end gaps between the discrete-time base level (`Sec10_BaseLevel`,
`Sec21_SelfOrgHooks`) and the pure-geometric cone-cover hooks (`Sec21_DeterministicConeCover`,
`Sec20_ReliableCompConeCover`):

1. **Part 1 — Discrete `IsPCATrajectory` → `Sec07.IsPCABTTrajectory` → `IsStrongTrajectory`:**
   - Embeds any measurable `RandomDiscreteHistory 0 S` into a continuous-time filtered history
     `discFilteredHistory H hMeas : Sec07.FilteredHistory S` (`η(x, t) = η_disc(x, ⌊t⌋₊)`,
     `ℱ_t = pastSigma ⌊t⌋₊`).
   - Proves periodic lifting `Site N → Site 0` preserves both `IsMeasurableDiscreteHistory` and
     `IsPCATrajectory P H`.
   - Proves `isPCABTTrajectory_of_isPCATrajectory`: every measurable `Sec02.IsPCATrajectory P H`
     (with arbitrary finite `X : Finset ℤ` cylinder conditioning derived from block `IsPCATrajectory`
     via `Fintype.prod_sum` + `P.sum_one`) satisfies `Sec07.IsPCABTTrajectory P 1 1`.
   - Immediately lifts every discrete PCA trajectory (infinite `ℤ` or lifted `ℤ_N`) into a strong
     trajectory of `Sec07.pcaCombinedMedium P 1 1 one_pos` and `Sec07.pcaSubsetMedium P 1 1 one_pos`
     (via `Sec07.proposition_7_12_pca`), delivering the exact disjoint-rectangle 3-cause product bound
     (`Sec10Base.isStrongTrajectory_prob_iInter_three_causes_le`) for `Lemma 21.14`.
   - Connects `IsPCATrajectory P H` with `(fairCoinMatrix Tr).IsTVPerturbation P ε` directly to
     the base-level `pertCABaseMedium Tr ε` strong trajectory on `discToBaseFilteredHistory Tr H hMeas`.

2. **Part 2 — Direct `IsPerturbedCATrajectory` → `Sec07.ConstraintMedium.IsStrongTrajectory`:**
   - Defines `pertCADiscMedium Tr ε hε0 hε1 : ConstraintMedium S` (3 condition types: `killer`,
     `dummy`, `stepErr` on single-site step rectangles `{x} × (k, k + 1]`).
   - Proves `pertCADisc_isStrongTrajectory` (and its `Site N` periodic lift
     `pertCADisc_fin_isStrongTrajectory`) directly from `Sec02.IsPerturbedCATrajectory Tr ε H`
     via a self-contained discrete-time `ConstraintTree` supermartingale proof.
   - Lifts to `pertCABaseMedium Tr ε hε0 hε1` on `discToBaseFilteredHistory Tr H hMeas`, giving
     the exact same disjoint-rectangle 3-cause product bound for Theorems 3.3, 3.4, and 6.1.

3. **Part 3 — General `c * ε` (`1 ≤ c`, especially `c = 2`) Base-Level Rescaling Bridges:**
   - Proves `finite_space_eps_bound_of_params_scaled` for any `1 ≤ c_eps`, using `c_new = √c_orig`
     and `γ = 1 / √c_orig` to absorb `c_eps` into BOTH `Gacs.h0` and `Sec21.h0Paper` simultaneously
     for all `N ≥ N₀` without increasing `N₀`!
   - Defines `ScaledLemma_11_7_SelfOrgFamily`, `ScaledLemma_11_7_StringStorage`, and
     `ScaledLemma_11_7_ReliableCompFamily` (factor `c_eps ≥ 1`), proving all headline theorems
     (`Theorem_3_1_InfStmt`, `Theorem_3_1_FinStmtLarge`, `Theorem_3_3_InfStmt`,
     `Theorem_3_3_FinStmtLarge`, `Theorem_3_4_Stmt`, `Theorem_3_4_PaperStmt`,
     `Theorem_6_1_FinStmtLarge` public & paper).
   - Defines `ScaledDiscreteGeometricColonyHierarchy`, `ScaledGeometricStringStorageHierarchy`,
     `ScaledGeometricReliableCompHierarchy`, and `ScaledGeometricAllHooks` (allowing
     `discBase_hasRestorationProperty`'s exact `2 * ε` rate via `c_eps = 2`), proving
     `all_main_theorems_of_scaledGeometricHooks` for all 12 headline theorems!
-/

namespace Gacs.Sec10Discrete

open scoped ENNReal BigOperators
open MeasureTheory Filter Gacs Gacs.Sec04 Gacs.Sec05 Gacs.Sec06 Gacs.Sec07
  Gacs.Sec10 Gacs.Sec10Base Gacs.Sec11 Gacs.Sec20 Gacs.Sec20.ColonyTower
  Gacs.Sec20.ReliableCompConeCover Gacs.Sec21 Gacs.Sec21.SelfOrgHooks
  Gacs.Sec21.ConeCover Gacs.MainTheorems

/-! ### Part 1: Discrete-Time Filtration & `IsPCATrajectory` → `Sec07.IsStrongTrajectory` -/

section DiscretePCA

/-- Piecewise-constant continuous-time embedding of a discrete history on `ℤ`:
`discContHist η x t = η x ⌊t⌋₊`. -/
noncomputable def discContHist {S : Type*} (η : DiscreteHistory 0 S) : History 0 S :=
  fun x t => η x (Nat.floor t)

theorem discContHist_natCast {S : Type*} (η : DiscreteHistory 0 S) (x : ℤ) (k : ℕ) :
    discContHist η x (k : ℝ) = η x k := by
  simp [discContHist]

theorem discContHist_natCast_mul_one {S : Type*} (η : DiscreteHistory 0 S) (x : ℤ) (k : ℕ) :
    discContHist η x ((k : ℝ) * 1) = η x k := by
  simp [discContHist]

theorem discContHist_piecewise_const {S : Type*} (η : DiscreteHistory 0 S)
    (x : ℤ) (k : ℕ) {t : ℝ} (hlo : (k : ℝ) ≤ t) (hhi : t < ((k + 1 : ℕ) : ℝ)) :
    discContHist η x t = η x k := by
  have hfl : Nat.floor t = k := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)]
    exact ⟨hlo, by simpa using hhi⟩
  simp [discContHist, hfl]

/-- Canonical continuous-time filtration attached to a measurable discrete random history:
`ℱ_t = H.pastSigma ⌊t⌋₊`. -/
noncomputable def discFiltration {S : Type*} (H : RandomDiscreteHistory 0 S)
    (hMeas : IsMeasurableDiscreteHistory H) : Filtration H.Ω where
  sigma t := H.pastSigma (Nat.floor t)
  le_ambient t := pastSigma_le_ambient hMeas (Nat.floor t)
  mono htu := H.pastSigma_mono (Nat.floor_mono htu)

/-- Continuous-time `Sec07.FilteredHistory` embedding of a measurable discrete random history. -/
noncomputable def discFilteredHistory {S : Type*} (H : RandomDiscreteHistory 0 S)
    (hMeas : IsMeasurableDiscreteHistory H) : FilteredHistory S where
  H := { Ω := H.Ω, instMeas := H.instMeas, μ := H.μ, isProb := H.isProb,
         η := fun ω => discContHist (H.η ω) }
  ℱ := discFiltration H hMeas

theorem discFilteredHistory_isAdapted {S : Type*} (H : RandomDiscreteHistory 0 S)
    (hMeas : IsMeasurableDiscreteHistory H) :
    IsAdaptedHistory (discFilteredHistory H hMeas) := by
  intro x t s _
  change @MeasurableSet H.Ω (H.pastSigma (Nat.floor t)) (H.siteEq x (Nat.floor t) s)
  exact measurableSet_pastSigma_siteEq H le_rfl s

/-- Periodic lifting `Site N → Site 0` preserves `IsMeasurableDiscreteHistory`. -/
theorem liftRandomDiscreteHistory_isMeasurable (N : ℕ) {S : Type*}
    {H : RandomDiscreteHistory N S} (hMeas : IsMeasurableDiscreteHistory H) :
    IsMeasurableDiscreteHistory (liftRandomDiscreteHistory N H) := by
  intro x t s
  let xZ : ℤ := x
  exact hMeas (xZ : Site N) t s

/-- Periodic lifting `Site N → Site 0` preserves `Sec02.IsPCATrajectory` verbatim! -/
theorem liftRandomDiscreteHistory_isPCATrajectory (N : ℕ) {S : Type*} [Fintype S]
    {P : TransitionMatrix S} {H : RandomDiscreteHistory N S}
    (hPCA : IsPCATrajectory P H) :
    IsPCATrajectory P (liftRandomDiscreteHistory N H) := by
  intro t x₀ n r s E hE
  have hE_N : @MeasurableSet H.Ω (H.pastSigma t) E :=
    liftRandomDiscreteHistory_pastSigma_le N H t E hE
  let x₀Z : ℤ := x₀
  have hstep := hPCA t (x₀Z : Site N) n r s E hE_N
  dsimp only at hstep ⊢
  convert hstep using 5
  · ext ω
    simp only [Set.mem_iInter, RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq,
      liftDiscreteHistory, x₀Z]
    congr! 4
    exact Int.cast_add (R := Site N) x₀ ((_ : ℕ) + (1 : ℤ))
  · ext i ω
    simp only [RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq, liftDiscreteHistory, x₀Z]
    congr! 3
    exact Int.cast_add (R := Site N) x₀ (i.1 : ℤ)
  · ext ω
    simp only [Set.mem_iInter, RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq,
      liftDiscreteHistory, x₀Z]
    congr! 4
    exact Int.cast_add (R := Site N) x₀ (_ : ℤ)

/-- **Core Discrete-to-Continuous PCA Bridge:**
Every measurable `Sec02.IsPCATrajectory P H` on `Site 0` satisfies `Sec07.IsPCABTTrajectory P 1 1`
under the piecewise-constant embedding `discFilteredHistory H hMeas`. -/
theorem isPCABTTrajectory_of_isPCATrajectory {S : Type*} [Fintype S] [DecidableEq S]
    {P : TransitionMatrix S} {H : RandomDiscreteHistory 0 S}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    IsPCABTTrajectory P 1 1 (discFilteredHistory H hMeas) where
  hB := one_pos
  hT := one_pos
  piecewise_const ω x k t hlo hhi := by
    change discContHist (H.η ω) x t = discContHist (H.η ω) x ((k : ℝ) * 1)
    rw [discContHist_natCast_mul_one]
    exact discContHist_piecewise_const (H.η ω) x k (by linarith) (by linarith)
  adapted x k s := by
    change @MeasurableSet H.Ω (H.pastSigma (Nat.floor ((k : ℝ) * 1)))
      { ω | discContHist (H.η ω) x ((k : ℝ) * 1) = s }
    have hfl : Nat.floor ((k : ℝ) * 1) = k := by simp
    rw [hfl]
    simpa [discContHist_natCast_mul_one] using measurableSet_pastSigma_siteEq H (t := k) le_rfl s
  step_law k X r s E hE := by
    classical
    have hfl_k : Nat.floor ((k : ℝ) * 1) = k := by simp
    have hE_past : @MeasurableSet H.Ω (H.pastSigma k) E := by
      simpa [discFilteredHistory, discFiltration, hfl_k] using hE
    have hE_amb : MeasurableSet E := pastSigma_le_ambient hMeas k E hE_past
    -- Simplify `discContHist` at grid times `k * 1` and `(k + 1) * 1`.
    dsimp only [discFilteredHistory]
    have hnbhd_simp : (⋂ x : X, { ω : H.Ω |
        (discContHist (H.η ω) (x.1 - (1 : ℤ)) ((k : ℝ) * 1),
         discContHist (H.η ω) x.1 ((k : ℝ) * 1),
         discContHist (H.η ω) (x.1 + (1 : ℤ)) ((k : ℝ) * 1)) = r x }) =
        ⋂ x : X, { ω : H.Ω |
          (H.η ω (x.1 - 1) k, H.η ω x.1 k, H.η ω (x.1 + 1) k) = r x } := by
      ext ω; simp [discContHist_natCast_mul_one]
    have hnext_simp : (⋂ x : X, { ω : H.Ω |
        discContHist (H.η ω) x.1 (((k + 1 : ℕ) : ℝ) * 1) = s x }) =
        ⋂ x : X, H.siteEq x.1 (k + 1) (s x) := by
      ext ω; simp [discContHist_natCast_mul_one, RandomDiscreteHistory.siteEq]
    rw [hnbhd_simp, hnext_simp]
    by_cases hX : X = ∅
    · subst hX
      simp
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
      let xMin : ℤ := X.min' hXne
      let xMax : ℤ := X.max' hXne
      let x₀ : ℤ := xMin - 1
      let n : ℕ := (xMax - xMin).toNat + 1
      -- Index embedding `X → Fin n`
      have hidx_lt : ∀ x : X, (x.1 - xMin).toNat < n := fun x => by
        have hlo : xMin ≤ x.1 := Finset.min'_le X x.1 x.2
        have hhi : x.1 ≤ xMax := Finset.le_max' X x.1 x.2
        dsimp [n]; omega
      let idxOf : X → Fin n := fun x => ⟨(x.1 - xMin).toNat, hidx_lt x⟩
      have hidx_eq : ∀ x : X, x₀ + ((idxOf x).1 + 1 : ℤ) = x.1 := fun x => by
        have hlo : xMin ≤ x.1 := Finset.min'_le X x.1 x.2
        have hnat : ((x.1 - xMin).toNat : ℤ) = x.1 - xMin := Int.toNat_of_nonneg (by omega)
        dsimp [idxOf, x₀]; omega
      have hidx_inj : Function.Injective idxOf := by
        intro x₁ x₂ h
        have h1 := hidx_eq x₁
        have h2 := hidx_eq x₂
        have hval : (idxOf x₁).1 = (idxOf x₂).1 := congrArg Fin.val h
        exact Subtype.ext (by omega)
      -- Full block events at step `k` and step `k + 1`.
      let prevEv : (Fin (n + 2) → S) → Set H.Ω := fun rFull =>
        ⋂ j : Fin (n + 2), H.siteEq (x₀ + (j.1 : ℤ)) k (rFull j)
      let nextEvFull : (Fin n → S) → Set H.Ω := fun sFull =>
        ⋂ i : Fin n, H.siteEq (x₀ + (i.1 + 1 : ℤ)) (k + 1) (sFull i)
      let nbhdOf : (Fin (n + 2) → S) → Fin n → S × S × S := fun rFull i =>
        (rFull ⟨i.1, by omega⟩, rFull ⟨i.1 + 1, by omega⟩, rFull ⟨i.1 + 2, by omega⟩)
      -- Consistent full configs `rFull` with `r` on `X`, and `sFull` with `s` on `X`.
      let R_cons : Finset (Fin (n + 2) → S) := Finset.univ.filter fun rFull =>
        ∀ x : X, nbhdOf rFull (idxOf x) = r x
      let allowedS : Fin n → Finset S := fun i =>
        if h : ∃ x : X, idxOf x = i then {s (Classical.choose h)} else Finset.univ
      let S_cons : Finset (Fin n → S) := Fintype.piFinset allowedS
      have hS_cons_iff : ∀ sFull : Fin n → S, sFull ∈ S_cons ↔ ∀ x : X, sFull (idxOf x) = s x := by
        intro sFull
        rw [Fintype.mem_piFinset]
        constructor
        · intro h x
          have hx := h (idxOf x)
          have hex : ∃ y : X, idxOf y = idxOf x := ⟨x, rfl⟩
          simp only [allowedS, hex, dite_true, Finset.mem_singleton] at hx
          have hch : Classical.choose hex = x := hidx_inj (Classical.choose_spec hex)
          rwa [hch] at hx
        · intro h i
          dsimp only [allowedS]
          split_ifs with hex
          · simp only [Finset.mem_singleton]
            rw [← Classical.choose_spec hex]
            exact h (Classical.choose hex)
          · exact Finset.mem_univ _
      -- Measurability & disjointness of `prevEv` and `nextEvFull`.
      have hprev_meas : ∀ rFull, MeasurableSet (prevEv rFull) := fun rFull =>
        MeasurableSet.iInter fun j => hMeas (x₀ + (j.1 : ℤ)) k (rFull j)
      have hnext_meas : ∀ sFull, MeasurableSet (nextEvFull sFull) := fun sFull =>
        MeasurableSet.iInter fun i => hMeas (x₀ + (i.1 + 1 : ℤ)) (k + 1) (sFull i)
      have hprev_disj : Pairwise fun r₁ r₂ => Disjoint (prevEv r₁) (prevEv r₂) := by
        intro r₁ r₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; apply hne; funext j
        exact (Set.mem_iInter.mp h1 j).symm.trans (Set.mem_iInter.mp h2 j)
      have hnext_disj : Pairwise fun s₁ s₂ => Disjoint (nextEvFull s₁) (nextEvFull s₂) := by
        intro s₁ s₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; apply hne; funext i
        exact (Set.mem_iInter.mp h1 i).symm.trans (Set.mem_iInter.mp h2 i)
      -- Partition `E ∩ nbhdEv` over `R_cons` and `nextEv ∩ (E ∩ nbhdEv)` over `R_cons × S_cons`.
      let nbhdEv : Set H.Ω := ⋂ x : X, { ω | (H.η ω (x.1 - 1) k, H.η ω x.1 k, H.η ω (x.1 + 1) k) = r x }
      let nextEv : Set H.Ω := ⋂ x : X, H.siteEq x.1 (k + 1) (s x)
      have hnbhd_part : E ∩ nbhdEv = ⋃ rFull ∈ R_cons, (E ∩ prevEv rFull) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, R_cons, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hωE, hωN⟩
          let rFull : Fin (n + 2) → S := fun j => H.η ω (x₀ + (j.1 : ℤ)) k
          refine ⟨rFull, ?_, hωE, Set.mem_iInter.mpr fun j => rfl⟩
          intro x
          have h1 : x₀ + (((idxOf x).1 : ℕ) : ℤ) = x.1 - 1 := by have := hidx_eq x; omega
          have h2 : x₀ + (((idxOf x).1 + 1 : ℕ) : ℤ) = x.1 := by have := hidx_eq x; omega
          have h3 : x₀ + (((idxOf x).1 + 2 : ℕ) : ℤ) = x.1 + 1 := by have := hidx_eq x; omega
          have hEq : nbhdOf rFull (idxOf x) = (H.η ω (x.1 - 1) k, H.η ω x.1 k, H.η ω (x.1 + 1) k) := by
            simp only [nbhdOf, rFull, h1, h2, h3]
          rw [hEq]
          exact Set.mem_iInter.mp hωN x
        · rintro ⟨rFull, hcons, hωE, hωP⟩
          refine ⟨hωE, Set.mem_iInter.mpr fun x => ?_⟩
          have h1 : x₀ + (((idxOf x).1 : ℕ) : ℤ) = x.1 - 1 := by have := hidx_eq x; omega
          have h2 : x₀ + (((idxOf x).1 + 1 : ℕ) : ℤ) = x.1 := by have := hidx_eq x; omega
          have h3 : x₀ + (((idxOf x).1 + 2 : ℕ) : ℤ) = x.1 + 1 := by have := hidx_eq x; omega
          have hP1 : H.η ω (x.1 - 1) k = rFull ⟨(idxOf x).1, by omega⟩ := by
            rw [← h1]; exact Set.mem_iInter.mp hωP ⟨(idxOf x).1, by omega⟩
          have hP2 : H.η ω x.1 k = rFull ⟨(idxOf x).1 + 1, by omega⟩ := by
            rw [← h2]; exact Set.mem_iInter.mp hωP ⟨(idxOf x).1 + 1, by omega⟩
          have hP3 : H.η ω (x.1 + 1) k = rFull ⟨(idxOf x).1 + 2, by omega⟩ := by
            rw [← h3]; exact Set.mem_iInter.mp hωP ⟨(idxOf x).1 + 2, by omega⟩
          rw [hP1, hP2, hP3]
          exact hcons x
      have hnext_part : nextEv ∩ (E ∩ nbhdEv) =
          ⋃ rFull ∈ R_cons, ⋃ sFull ∈ S_cons, (nextEvFull sFull ∩ E ∩ prevEv rFull) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hωNext, hωEN⟩
          rw [hnbhd_part] at hωEN
          rcases Set.mem_iUnion₂.mp hωEN with ⟨rFull, hrMem, hωE, hωP⟩
          let sFull : Fin n → S := fun i => H.η ω (x₀ + (i.1 + 1 : ℤ)) (k + 1)
          have hsMem : sFull ∈ S_cons := (hS_cons_iff sFull).mpr fun x => by
            dsimp [sFull]; rw [hidx_eq x]; exact Set.mem_iInter.mp hωNext x
          exact ⟨rFull, hrMem, sFull, hsMem, ⟨Set.mem_iInter.mpr fun _ => rfl, hωE⟩, hωP⟩
        · rintro ⟨rFull, hrMem, sFull, hsMem, ⟨hωSF, hωE⟩, hωP⟩
          refine ⟨Set.mem_iInter.mpr fun x => ?_, ?_⟩
          · have hxs := (hS_cons_iff sFull).mp hsMem x
            have hsf := Set.mem_iInter.mp hωSF (idxOf x)
            simp only [RandomDiscreteHistory.siteEq, Set.mem_ofPred_eq, hidx_eq x] at hsf
            exact hsf.trans hxs
          · rw [hnbhd_part]
            exact Set.mem_iUnion₂.mpr ⟨rFull, hrMem, hωE, hωP⟩
      -- Convert equality of measures via `.toReal` (since `H.μ` is finite!).
      have hμ_nbhd : H.μ (E ∩ nbhdEv) = ∑ rFull ∈ R_cons, H.μ (E ∩ prevEv rFull) := by
        rw [hnbhd_part]
        refine measure_biUnion_finset ?_ (fun rFull _ => hE_amb.inter (hprev_meas rFull))
        intro r₁ _ r₂ _ hne
        exact (hprev_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      have hμ_next : H.μ (nextEv ∩ (E ∩ nbhdEv)) =
          ∑ rFull ∈ R_cons, ∑ sFull ∈ S_cons, H.μ (nextEvFull sFull ∩ E ∩ prevEv rFull) := by
        rw [hnext_part]
        have houter : Set.PairwiseDisjoint (R_cons : Set _)
            (fun rFull => ⋃ sFull ∈ S_cons, (nextEvFull sFull ∩ E ∩ prevEv rFull)) := by
          intro r₁ _ r₂ _ hne
          rw [Set.disjoint_left]
          intro ω h1 h2
          rcases Set.mem_iUnion₂.mp h1 with ⟨_, _, _, hr1⟩
          rcases Set.mem_iUnion₂.mp h2 with ⟨_, _, _, hr2⟩
          exact Set.disjoint_left.mp (hprev_disj hne) hr1 hr2
        rw [measure_biUnion_finset houter (fun rFull _ =>
          Finset.measurableSet_biUnion S_cons fun sFull _ =>
            ((hnext_meas sFull).inter hE_amb).inter (hprev_meas rFull))]
        refine Finset.sum_congr rfl fun rFull _ => ?_
        refine measure_biUnion_finset ?_ (fun sFull _ =>
          ((hnext_meas sFull).inter hE_amb).inter (hprev_meas rFull))
        intro s₁ _ s₂ _ hne
        exact (hnext_disj hne).mono (Set.inter_subset_left.trans Set.inter_subset_left)
          (Set.inter_subset_left.trans Set.inter_subset_left)
      -- For each `rFull ∈ R_cons`, evaluate the inner sum over `S_cons` using `hPCA` + `Fintype.prod_sum`!
      have hinner : ∀ rFull ∈ R_cons,
          ∑ sFull ∈ S_cons, (H.μ (nextEvFull sFull ∩ E ∩ prevEv rFull)).toReal =
            (H.μ (E ∩ prevEv rFull)).toReal * ∏ x : X, P.prob (s x) (r x) := by
        intro rFull hrFull
        have hcons : ∀ x : X, nbhdOf rFull (idxOf x) = r x := (Finset.mem_filter.mp hrFull).2
        have h1 : ∀ sFull ∈ S_cons, (H.μ (nextEvFull sFull ∩ E ∩ prevEv rFull)).toReal =
            (H.μ (E ∩ prevEv rFull)).toReal *
              ∏ i : Fin n, P.prob (sFull i) (nbhdOf rFull i) :=
          fun sFull _ => hPCA k x₀ n rFull sFull E hE_past
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        congr 1
        have hprod_sum : ∑ sFull ∈ S_cons, ∏ i : Fin n, P.prob (sFull i) (nbhdOf rFull i) =
            ∏ i : Fin n, ∑ q ∈ allowedS i, P.prob q (nbhdOf rFull i) := by
          calc ∑ sFull ∈ S_cons, ∏ i : Fin n, P.prob (sFull i) (nbhdOf rFull i)
              = ∑ f : (∀ i : Fin n, allowedS i), ∏ i : Fin n, P.prob (f i).1 (nbhdOf rFull i) := by
                symm
                refine Finset.sum_bij (fun f _ => fun i => (f i).1)
                  (fun f _ => Fintype.mem_piFinset.mpr fun i => (f i).2)
                  (fun f₁ _ f₂ _ h => funext fun i => Subtype.ext (congrFun h i))
                  (fun sFull hsFull =>
                    ⟨fun i => ⟨sFull i, Fintype.mem_piFinset.mp hsFull i⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
            _ = ∏ i : Fin n, ∑ q : allowedS i, P.prob q.1 (nbhdOf rFull i) :=
                (Fintype.prod_sum (fun i (q : allowedS i) => P.prob q.1 (nbhdOf rFull i))).symm
            _ = ∏ i : Fin n, ∑ q ∈ allowedS i, P.prob q (nbhdOf rFull i) :=
                Finset.prod_congr rfl fun i _ => Finset.sum_coe_sort (allowedS i) _
        rw [hprod_sum]
        let I_X : Finset (Fin n) := Finset.univ.image idxOf
        have hsplit : ∏ i : Fin n, ∑ q ∈ allowedS i, P.prob q (nbhdOf rFull i) =
            ∏ i ∈ I_X, ∑ q ∈ allowedS i, P.prob q (nbhdOf rFull i) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ I_X) fun i _ hi => ?_
          have hnex : ¬ ∃ x : X, idxOf x = i := by
            rintro ⟨x, rfl⟩
            exact hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
          simp only [allowedS, hnex, dite_false, P.sum_one]
        rw [hsplit]
        refine Finset.prod_bij (fun i _ => Classical.choose (Finset.mem_image.mp ‹i ∈ I_X›))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_image.mp hi₁).choose_spec.2
          have h2 := (Finset.mem_image.mp hi₂).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro x _
          refine ⟨idxOf x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
          exact hidx_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)).choose_spec.2
        · intro i hi
          let x : X := Classical.choose (Finset.mem_image.mp hi)
          have hx : idxOf x = i := (Classical.choose_spec (Finset.mem_image.mp hi)).2
          have hex : ∃ y : X, idxOf y = i := ⟨x, hx⟩
          have hch : Classical.choose hex = x := hidx_inj ((Classical.choose_spec hex).trans hx.symm)
          simp only [allowedS, hex, dite_true, Finset.sum_singleton, hch, ← hx, hcons x]
      -- Assemble back in `ℝ≥0∞` via `ENNReal.toReal_eq_toReal_iff'`.
      have hprod_nn : 0 ≤ ∏ x : X, P.prob (s x) (r x) :=
        Finset.prod_nonneg fun x _ => P.nonneg (s x) (r x)
      have hprod_ofReal : (∏ x : X, ENNReal.ofReal (P.prob (s x) (r x))) =
          ENNReal.ofReal (∏ x : X, P.prob (s x) (r x)) :=
        (ENNReal.ofReal_prod_of_nonneg (fun x _ => P.nonneg (s x) (r x))).symm
      rw [hprod_ofReal]
      have hne1 : H.μ (nextEv ∩ (E ∩ nbhdEv)) ≠ ⊤ := measure_ne_top _ _
      have hne2 : H.μ (E ∩ nbhdEv) * ENNReal.ofReal (∏ x : X, P.prob (s x) (r x)) ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
      rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hprod_nn, hμ_next, hμ_nbhd,
        ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      calc ∑ rFull ∈ R_cons, (∑ sFull ∈ S_cons, H.μ (nextEvFull sFull ∩ E ∩ prevEv rFull)).toReal
          = ∑ rFull ∈ R_cons, ∑ sFull ∈ S_cons, (H.μ (nextEvFull sFull ∩ E ∩ prevEv rFull)).toReal :=
            Finset.sum_congr rfl fun _ _ => ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)
        _ = ∑ rFull ∈ R_cons, ((H.μ (E ∩ prevEv rFull)).toReal * ∏ x : X, P.prob (s x) (r x)) :=
            Finset.sum_congr rfl hinner
        _ = (∑ rFull ∈ R_cons, (H.μ (E ∩ prevEv rFull)).toReal) * ∏ x : X, P.prob (s x) (r x) :=
            (Finset.sum_mul _ _ _).symm

/-- **Discrete-Time PCA Strong Trajectory (Combined Medium, `Site 0`):**
Every measurable `IsPCATrajectory P H` lifts into a strong trajectory of
`Sec07.pcaCombinedMedium P 1 1 one_pos`. -/
theorem discPCA_combined_isStrongTrajectory {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {H : RandomDiscreteHistory 0 S}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    (pcaCombinedMedium P 1 1 one_pos).EventsMeasurable (discFilteredHistory H hMeas) ∧
    (pcaCombinedMedium P 1 1 one_pos).IsStrongTrajectory (discFilteredHistory H hMeas) :=
  let hBT := isPCABTTrajectory_of_isPCATrajectory hMeas hPCA
  ⟨pcaCombinedMedium_eventsMeasurable hBT, hBT.isStrongTrajectory_combined⟩

/-- **Discrete-Time PCA Strong Trajectory (Subset Medium, `Site 0`):**
Every measurable `IsPCATrajectory P H` lifts into a strong trajectory of
`Sec07.pcaSubsetMedium P 1 1 one_pos` (via `Sec07.proposition_7_12_pca`). -/
theorem discPCA_isStrongTrajectory {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {H : RandomDiscreteHistory 0 S}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    (pcaSubsetMedium P 1 1 one_pos).EventsMeasurable (discFilteredHistory H hMeas) ∧
    (pcaSubsetMedium P 1 1 one_pos).IsStrongTrajectory (discFilteredHistory H hMeas) :=
  let hBT := isPCABTTrajectory_of_isPCATrajectory hMeas hPCA
  ⟨pcaSubsetMedium_eventsMeasurable hBT, proposition_7_12_pca hBT⟩

/-- **Discrete-Time PCA Strong Trajectory on Any Space (`Site N`, `N = 0` or `N ≠ 0`):**
Periods-lifts `H : RandomDiscreteHistory N S` to `Site 0` on the SAME probability space (`π = id`),
producing `(pcaSubsetMedium P 1 1 one_pos).EventsMeasurable FH ∧ .IsStrongTrajectory FH` with
`FH.H.μ (id ⁻¹' E) = H.μ E`! -/
theorem discPCA_fin_isStrongTrajectory {N : ℕ} {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {H : RandomDiscreteHistory N S}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    let hMeas0 := liftRandomDiscreteHistory_isMeasurable N hMeas
    let FH := discFilteredHistory (liftRandomDiscreteHistory N H) hMeas0
    (∀ E : Set H.Ω, FH.H.μ (id ⁻¹' E) = H.μ E) ∧
    (pcaSubsetMedium P 1 1 one_pos).EventsMeasurable FH ∧
    (pcaSubsetMedium P 1 1 one_pos).IsStrongTrajectory FH := by
  refine ⟨fun _ => rfl, ?_⟩
  exact discPCA_isStrongTrajectory (liftRandomDiscreteHistory_isMeasurable N hMeas)
    (liftRandomDiscreteHistory_isPCATrajectory N hPCA)

/-- **Disjoint-Rectangle 3-Cause Product Bound for Discrete-Time PCA (for `Lemma 21.14`):**
Direct instantiation of `Sec10Base.isStrongTrajectory_prob_iInter_three_causes_le` for any
measurable `IsPCATrajectory P H` on `Site N` (`N = 0` or `N ≠ 0`). -/
theorem discPCA_three_causes_bound {N : ℕ} {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : TransitionMatrix S} {H : RandomDiscreteHistory N S}
    (hMeas : IsMeasurableDiscreteHistory H) (hPCA : IsPCATrajectory P H)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (W : Fin L → SpaceTimeRect)
    (hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet)
    (hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t)
    (m : Fin 3 → Fin L → ℕ)
    (k : ∀ (a : Fin 3) (l : Fin L), Fin (m a l) → ℕ)
    (α : ∀ (a : Fin 3) (l : Fin L) (c : Fin (m a l)), Fin (k a l c) → PCASubsetCond S)
    (V : ∀ (a : Fin 3) (l : Fin L) (c : Fin (m a l)), Fin (k a l c) → SpaceTimeRect)
    (hV_sub : ∀ a l c r, (V a l c r).toSet ⊆ (W l).toSet)
    (hV_disj : ∀ a l c, Pairwise fun r₁ r₂ => Disjoint (V a l c r₁).toSet (V a l c r₂).toSet)
    (F : Fin 3 → Fin L → Set H.Ω)
    (hF_cov : ∀ a l ω, ω ∈ F a l →
      ∃ c : Fin (m a l), ∀ r : Fin (k a l c),
        (pcaSubsetMedium P 1 1 one_pos).g (α a l c r) (V a l c r)
          (discContHist (liftDiscreteHistory N (H.η ω))))
    (p_bd : Fin 3 → Fin L → ℝ)
    (hp_bd : ∀ a l, (∑ c : Fin (m a l), ∏ r : Fin (k a l c),
      (pcaSubsetMedium P 1 1 one_pos).b (α a l c r)) ≤ p_bd a l)
    {E : Set H.Ω}
    (hE : @MeasurableSet H.Ω
      ((discFilteredHistory (liftRandomDiscreteHistory N H)
        (liftRandomDiscreteHistory_isMeasurable N hMeas)).ℱ.strictPast u) E) :
    (H.μ (E ∩ ⋂ l : Fin L, (F 0 l ∪ F 1 l ∪ F 2 l))).toReal ≤
      (H.μ E).toReal * ∏ l : Fin L, (p_bd 0 l + p_bd 1 l + p_bd 2 l) := by
  have ⟨_, hEM, hST⟩ := discPCA_fin_isStrongTrajectory hMeas hPCA
  exact isStrongTrajectory_prob_iInter_three_causes_le hEM hST hu0 W hW_disj hW_time
    m k α V hV_sub hV_disj F hF_cov p_bd hp_bd hE

/-- **Combined Discrete TV-Perturbation Strong Trajectory + Robust Base Level (`k = 1`):**
For any time-marking `Tr : DetTr (DetRandState D)`, `0 ≤ ε`, `ε`-TV perturbation `P` of
`fairCoinMatrix Tr`, and measurable `IsPCATrajectory P H`, simultaneously delivers:
1. `(pcaSubsetMedium P 1 1 one_pos).EventsMeasurable` & `.IsStrongTrajectory` on `discFilteredHistory H hMeas`,
2. `(baseRobustMedium Tr hTM 1 1 (2 * ε) ε ...).IsTrajectory (discToBaseRandomHistory Tr H)`! -/
theorem discPCA_tvPerturbation_strongAndRobust {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {Tr : DetTr (DetRandState D)} (hTM : IsTimeMarking Tr)
    {P : TransitionMatrix (DetRandState D)} {ε : ℝ} (hε : 0 ≤ ε)
    (hTV : (fairCoinMatrix Tr).IsTVPerturbation P ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    (pcaSubsetMedium P 1 1 one_pos).EventsMeasurable (discFilteredHistory H hMeas) ∧
    (pcaSubsetMedium P 1 1 one_pos).IsStrongTrajectory (discFilteredHistory H hMeas) ∧
    (baseRobustMedium Tr hTM 1 1 (2 * ε) ε one_pos le_rfl (by linarith) hε).IsTrajectory
      (discToBaseRandomHistory Tr H) :=
  let ⟨hEM, hST⟩ := discPCA_isStrongTrajectory hMeas hPCA
  ⟨hEM, hST, tvPerturbation_fairCoin_realizes_robustMedium hTM hε hTV hMeas hPCA⟩

end DiscretePCA

/-! ### Part 2: Direct `IsPerturbedCATrajectory` → `Sec07.ConstraintMedium.IsStrongTrajectory` -/

section DiscretePerturbedCA

/-- Three-constructor condition type for a discrete-time `ε`-perturbed CA constraint medium:
`killer`, `dummy`, and single-step transition error `stepErr`. -/
inductive PertCACond : Type
  | killer
  | dummy
  | stepErr
  deriving DecidableEq

/-- Single-step full-state error predicate at site `x` and step `k → k + 1` in continuous time. -/
def pertStepErrAt {S : Type*} (Tr : DetTr S) (η : History 0 S) (x : ℤ) (k : ℕ) : Prop :=
  η x (((k + 1 : ℕ) : ℝ) * 1) ≠
    Tr (η (x - 1) ((k : ℝ) * 1), η x ((k : ℝ) * 1), η (x + 1) ((k : ℝ) * 1))

/-- **Discrete-Time Perturbed-CA Constraint Medium (`pertCADiscMedium`):**
Models `CA_ε(Tr, ℤ)` directly as a `Sec07.ConstraintMedium S` with `b .stepErr = ε` on single-site
step rectangles `{x} × (k, k + 1]`. -/
noncomputable def pertCADiscMedium {S : Type*} (Tr : DetTr S)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ConstraintMedium S where
  CondType := PertCACond
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .stepErr => ∃ (x : ℤ) (k : ℕ), IsGridSiteRect 1 V x k (k + 1) ∧ pertStepErrAt Tr η x k
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .stepErr => ε
  b_nonneg a := by cases a <;> simp [hε0]
  b_le_one a := by cases a <;> simp [hε1]
  g_killer _ _ := id
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | stepErr =>
      rintro ⟨x, k, hV, _⟩
      have hmem : (x, (((k + 1 : ℕ) : ℝ) * 1)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        exact ⟨rfl, by linarith, le_rfl⟩
      rw [hempty] at hmem
      exact hmem

/-- `pertStepErrAt` at step `k` is `H.pastSigma (k + 1)`-measurable (and hence ambient-measurable). -/
theorem measurableSet_pertStepErrAt {S : Type*} [Fintype S] [DecidableEq S]
    (Tr : DetTr S) {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H)
    (x : ℤ) (k : ℕ) :
    @MeasurableSet H.Ω (H.pastSigma (k + 1))
      { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k } := by
  classical
  have heq : { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k } =
      ⋃ r : S × S × S, ⋃ s ∈ (Finset.univ.filter fun s : S => s ≠ Tr r),
        (H.siteEq (x - 1) k r.1 ∩ H.siteEq x k r.2.1 ∩ H.siteEq (x + 1) k r.2.2 ∩
          H.siteEq x (k + 1) s) := by
    ext ω
    simp only [pertStepErrAt, discContHist_natCast_mul_one, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      RandomDiscreteHistory.siteEq]
    constructor
    · intro hne
      exact ⟨(H.η ω (x - 1) k, H.η ω x k, H.η ω (x + 1) k), H.η ω x (k + 1), hne,
        ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨r1, r2, r3⟩, s, hne, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      rw [h1, h2, h3, h4]; exact hne
  rw [heq]
  refine MeasurableSet.iUnion (m := H.pastSigma (k + 1)) fun r =>
    MeasurableSet.biUnion (m := H.pastSigma (k + 1)) (Finset.countable_toSet _) fun s _ => ?_
  have h1 := measurableSet_pastSigma_siteEq H (x := x - 1) (u := k) (t := k + 1) (Nat.le_succ k) r.1
  have h2 := measurableSet_pastSigma_siteEq H (x := x) (u := k) (t := k + 1) (Nat.le_succ k) r.2.1
  have h3 := measurableSet_pastSigma_siteEq H (x := x + 1) (u := k) (t := k + 1) (Nat.le_succ k) r.2.2
  have h4 := measurableSet_pastSigma_siteEq H (x := x) (u := k + 1) (t := k + 1) le_rfl s
  exact ((h1.inter (m := H.pastSigma (k + 1)) h2).inter (m := H.pastSigma (k + 1)) h3).inter
    (m := H.pastSigma (k + 1)) h4

theorem pertCADiscMedium_eventsMeasurable {S : Type*} [Fintype S] [DecidableEq S]
    (Tr : DetTr S) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H) :
    (pertCADiscMedium Tr ε hε0 hε1).EventsMeasurable (discFilteredHistory H hMeas) := by
  intro a V
  cases a with
  | killer => exact MeasurableSet.empty
  | dummy => exact MeasurableSet.univ
  | stepErr =>
    by_cases hex : ∃ (x : ℤ) (k : ℕ), IsGridSiteRect 1 V x k (k + 1)
    · rcases hex with ⟨x, k, hV⟩
      have heq : { ω | (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V (discContHist (H.η ω)) } =
          { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k } := by
        ext ω
        constructor
        · rintro ⟨x', k', hV', herr⟩
          have ⟨hx, hk, _⟩ := IsGridSiteRect.unique one_pos hV' hV
          rwa [← hx, ← hk]
        · intro herr; exact ⟨x, k, hV, herr⟩
      change MeasurableSet { ω | (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V (discContHist (H.η ω)) }
      rw [heq]
      exact pastSigma_le_ambient hMeas (k + 1) _ (measurableSet_pertStepErrAt Tr hMeas x k)
    · have heq : { ω | (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V (discContHist (H.η ω)) } = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, k, hV, _⟩; exact hex ⟨x, k, hV⟩
      change MeasurableSet { ω | (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V (discContHist (H.η ω)) }
      rw [heq]; exact MeasurableSet.empty

/-- One-step simultaneous-error bound on an arbitrary `Finset ℤ` directly from
`Sec02.IsPerturbedCATrajectory Tr ε H`. -/
theorem pertCA_step_err_iInter_le {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} (hε0 : 0 ≤ ε)
    {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H)
    (k : ℕ) (X : Finset ℤ)
    (A : Set H.Ω) (hA : @MeasurableSet H.Ω (H.pastSigma k) A) :
    H.μ (A ∩ ⋂ x ∈ X, { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k }) ≤
      H.μ A * (ENNReal.ofReal ε) ^ X.card := by
  classical
  have hA_amb : MeasurableSet A := pastSigma_le_ambient hMeas k A hA
  by_cases hX : X = ∅
  · subst hX; simp
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    let xMin : ℤ := X.min' hXne
    let xMax : ℤ := X.max' hXne
    let x₀ : ℤ := xMin - 1
    let n : ℕ := (xMax - xMin).toNat + 1
    let I : Finset (Fin n) := Finset.univ.filter fun i => x₀ + (i.1 + 1 : ℤ) ∈ X
    have hI_card : I.card = X.card := by
      refine Finset.card_bij (fun i _ => x₀ + (i.1 + 1 : ℤ))
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => Fin.ext (by omega)) ?_
      intro y hy
      have hlo : xMin ≤ y := Finset.min'_le X y hy
      have hhi : y ≤ xMax := Finset.le_max' X y hy
      have hi_lt : (y - xMin).toNat < n := by dsimp [n]; omega
      let i : Fin n := ⟨(y - xMin).toNat, hi_lt⟩
      have hxe : x₀ + (i.1 + 1 : ℤ) = y := by
        have hnat : ((y - xMin).toNat : ℤ) = y - xMin := Int.toNat_of_nonneg (by omega)
        dsimp [i, x₀]; omega
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxe.symm ▸ hy⟩, hxe⟩
    let prevEv : (Fin (n + 2) → S) → Set H.Ω := fun r =>
      ⋂ j : Fin (n + 2), H.siteEq (x₀ + (j.1 : ℤ)) k (r j)
    let errEv : (Fin (n + 2) → S) → Set H.Ω := fun r =>
      ⋂ i ∈ I, { ω | H.η ω (x₀ + (i.1 + 1 : ℤ)) (k + 1) ≠
        Tr (r ⟨i.1, by omega⟩, r ⟨i.1 + 1, by omega⟩, r ⟨i.1 + 2, by omega⟩) }
    have hprev_meas : ∀ r, MeasurableSet (prevEv r) := fun r =>
      MeasurableSet.iInter fun j => hMeas (x₀ + (j.1 : ℤ)) k (r j)
    have hprev_disj : Pairwise fun r₁ r₂ => Disjoint (prevEv r₁) (prevEv r₂) := by
      intro r₁ r₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; apply hne; funext j
      exact (Set.mem_iInter.mp h1 j).symm.trans (Set.mem_iInter.mp h2 j)
    have hprev_univ : (⋃ r : Fin (n + 2) → S, prevEv r) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨fun j => H.η ω (x₀ + (j.1 : ℤ)) k, Set.mem_iInter.mpr fun _ => rfl⟩
    have hsub : (A ∩ ⋂ x ∈ X, { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k }) ⊆
        ⋃ r : Fin (n + 2) → S, (errEv r ∩ A ∩ prevEv r) := by
      intro ω ⟨hωA, hωE⟩
      let r : Fin (n + 2) → S := fun j => H.η ω (x₀ + (j.1 : ℤ)) k
      refine Set.mem_iUnion.mpr ⟨r, ⟨Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_, hωA⟩,
        Set.mem_iInter.mpr fun _ => rfl⟩
      have hxX : x₀ + (i.1 + 1 : ℤ) ∈ X := (Finset.mem_filter.mp hi).2
      have herr := Set.mem_iInter.mp (Set.mem_iInter.mp hωE (x₀ + (i.1 + 1 : ℤ))) hxX
      simp only [pertStepErrAt, discContHist_natCast_mul_one, Set.mem_ofPred_eq] at herr
      have h1 : x₀ + (i.1 + 1 : ℤ) - 1 = x₀ + ((i.1 : ℕ) : ℤ) := by omega
      have h2 : x₀ + (i.1 + 1 : ℤ) = x₀ + ((i.1 + 1 : ℕ) : ℤ) := by push_cast; omega
      have h3 : x₀ + (i.1 + 1 : ℤ) + 1 = x₀ + ((i.1 + 2 : ℕ) : ℤ) := by push_cast; omega
      simpa [r, h1, h2, h3] using herr
    have hμ_le : H.μ (A ∩ ⋂ x ∈ X, { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k }) ≤
        ∑ r : Fin (n + 2) → S, H.μ (errEv r ∩ A ∩ prevEv r) := by
      calc H.μ _ ≤ H.μ (⋃ r : Fin (n + 2) → S, (errEv r ∩ A ∩ prevEv r)) := measure_mono hsub
        _ ≤ ∑' r : Fin (n + 2) → S, H.μ (errEv r ∩ A ∩ prevEv r) := measure_iUnion_le _
        _ = ∑ r : Fin (n + 2) → S, H.μ (errEv r ∩ A ∩ prevEv r) := tsum_fintype _
    have hpart_A : H.μ A = ∑ r : Fin (n + 2) → S, H.μ (A ∩ prevEv r) := by
      have hunion : A = ⋃ r ∈ (Finset.univ : Finset (Fin (n + 2) → S)), (A ∩ prevEv r) := by
        rw [← Set.inter_iUnion₂]; simp [hprev_univ]
      conv_lhs => rw [hunion]
      exact measure_biUnion_finset
        (fun r₁ _ r₂ _ hne => (hprev_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun r _ => hA_amb.inter (hprev_meas r))
    have hpow_ofReal : (ENNReal.ofReal ε) ^ X.card = ENNReal.ofReal (ε ^ X.card) :=
      (ENNReal.ofReal_pow hε0 X.card).symm
    have hper_r : ∀ r : Fin (n + 2) → S,
        H.μ (errEv r ∩ A ∩ prevEv r) ≤ H.μ (A ∩ prevEv r) * (ENNReal.ofReal ε) ^ X.card := by
      intro r
      have hreal := hPert k x₀ n r I A hA
      rw [hI_card, mul_comm] at hreal
      rw [hpow_ofReal]
      have hne1 : H.μ (errEv r ∩ A ∩ prevEv r) ≠ ⊤ := measure_ne_top _ _
      have hne2 : H.μ (A ∩ prevEv r) * ENNReal.ofReal (ε ^ X.card) ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
      rw [← ENNReal.toReal_le_toReal hne1 hne2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hε0 X.card)]
      exact hreal
    calc H.μ (A ∩ ⋂ x ∈ X, { ω | pertStepErrAt Tr (discContHist (H.η ω)) x k })
        ≤ ∑ r : Fin (n + 2) → S, H.μ (errEv r ∩ A ∩ prevEv r) := hμ_le
      _ ≤ ∑ r : Fin (n + 2) → S, (H.μ (A ∩ prevEv r) * (ENNReal.ofReal ε) ^ X.card) :=
          Finset.sum_le_sum fun r _ => hper_r r
      _ = (∑ r : Fin (n + 2) → S, H.μ (A ∩ prevEv r)) * (ENNReal.ofReal ε) ^ X.card :=
          (Finset.sum_mul _ _ _).symm
      _ = H.μ A * (ENNReal.ofReal ε) ^ X.card := by rw [← hpart_A]

/-- Simple-function lifting helper: if `∫⁻ ω in A, G ω ∂μ ≤ μ A * C` for all `m`-measurable `A`,
then `∫⁻ ω, Z ω * G ω ∂μ ≤ ∫⁻ ω, Z ω * C ∂μ` for every `m`-measurable `Z : Ω → ℝ≥0∞`. -/
private theorem lintegral_mul_le_of_set_le' {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hstep : ∀ A, @MeasurableSet Ω m A → ∫⁻ ω in A, G ω ∂μ ≤ μ A * C)
    (Z : Ω → ℝ≥0∞) (hZ : @Measurable Ω ℝ≥0∞ m _ Z) :
    ∫⁻ ω, Z ω * G ω ∂μ ≤ ∫⁻ ω, Z ω * C ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  have hsimp : ∀ (s : @SimpleFunc Ω m ℝ≥0∞),
      ∫⁻ ω, s ω * G ω ∂μ ≤ ∫⁻ ω, s ω * C ∂μ := by
    intro s
    let rng : Finset ℝ≥0∞ := @SimpleFunc.range Ω ℝ≥0∞ m s
    have hs_eq : ∀ ω, s ω = ∑ a ∈ rng, a * (s ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      rw [Finset.sum_eq_single (s ω)]
      · simp
      · intro b _ hne; simp [Set.indicator, hne.symm]
      · intro hnot; exact absurd (@SimpleFunc.mem_range_self Ω ℝ≥0∞ m s ω) hnot
    have hsG_eq : (fun ω => s ω * G ω) = fun ω =>
        ∑ a ∈ rng, a * (s ⁻¹' {a}).indicator G ω := by
      funext ω; conv_lhs => rw [hs_eq ω]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by by_cases h : ω ∈ s ⁻¹' {a} <;> simp [h]
    have hsC_eq : (fun ω => s ω * C) = fun ω =>
        ∑ a ∈ rng, a * (s ⁻¹' {a}).indicator (fun _ => C) ω := by
      funext ω; conv_lhs => rw [hs_eq ω]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by by_cases h : ω ∈ s ⁻¹' {a} <;> simp [h]
    have hsf_meas : ∀ a, @MeasurableSet Ω m (s ⁻¹' {a}) := fun a =>
      @SimpleFunc.measurableSet_fiber Ω ℝ≥0∞ m s a
    have htermG : ∀ a ∈ rng, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => a * (s ⁻¹' {a}).indicator G ω) :=
      fun a _ => measurable_const.mul (hG.indicator (hm _ (hsf_meas a)))
    have htermC : ∀ a ∈ rng, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => a * (s ⁻¹' {a}).indicator (fun _ => C) ω) :=
      fun a _ => measurable_const.mul (measurable_const.indicator (hm _ (hsf_meas a)))
    rw [hsG_eq, lintegral_finsetSum rng htermG, hsC_eq, lintegral_finsetSum rng htermC]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [lintegral_const_mul _ (hG.indicator (hm _ (hsf_meas a))),
      lintegral_const_mul _ (measurable_const.indicator (hm _ (hsf_meas a))),
      lintegral_indicator (hm _ (hsf_meas a)), lintegral_indicator (hm _ (hsf_meas a)),
      setLIntegral_const, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hstep _ (hsf_meas a)) bot_le
  let app : ℕ → @SimpleFunc Ω m ℝ≥0∞ := @SimpleFunc.eapprox Ω m Z
  have hZ_sup : ∀ ω, Z ω = ⨆ n, app n ω := fun ω =>
    (@SimpleFunc.iSup_eapprox_apply Ω m Z hZ ω).symm
  have hZG_sup : (fun ω => Z ω * G ω) = fun ω => ⨆ n, app n ω * G ω := by
    funext ω; rw [hZ_sup ω, ENNReal.iSup_mul]
  have happ_meas : ∀ n, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω => app n ω * G ω) := fun n =>
    ((@SimpleFunc.measurable Ω ℝ≥0∞ m _ (app n)).mono hm le_rfl).mul hG
  have happ_mono : Monotone (fun n ω => app n ω * G ω) := fun n₁ n₂ hle ω =>
    mul_le_mul_of_nonneg_right (@SimpleFunc.monotone_eapprox Ω m Z n₁ n₂ hle ω) bot_le
  rw [hZG_sup, lintegral_iSup happ_meas happ_mono]
  refine iSup_le fun n => le_trans (hsimp (app n)) ?_
  refine lintegral_mono fun ω => ?_
  rw [hZ_sup ω]
  exact mul_le_mul_of_nonneg_right (le_iSup (fun m => app m ω) n) bot_le

/-- One-step `H.pastSigma k`-measurable weighted error-indicator lintegral bound from
`IsPerturbedCATrajectory`. -/
theorem pertCA_step_mul_err_lintegral_le {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} (hε0 : 0 ≤ ε)
    {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H)
    (k : ℕ) (X : Finset ℤ)
    (Z : H.Ω → ℝ≥0∞) (hZ : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ Z) :
    ∫⁻ ω, Z ω * (⋂ x ∈ X, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k }).indicator
      (fun _ => (1 : ℝ≥0∞)) ω ∂H.μ ≤
      ∫⁻ ω, Z ω * (ENNReal.ofReal ε) ^ X.card ∂H.μ := by
  let S_err : Set H.Ω := ⋂ x ∈ X, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k }
  have hS_meas : MeasurableSet S_err :=
    Finset.measurableSet_biInter X fun x _ =>
      pastSigma_le_ambient hMeas (k + 1) _ (measurableSet_pertStepErrAt Tr hMeas x k)
  refine lintegral_mul_le_of_set_le' H.μ (S_err.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hS_meas) ((ENNReal.ofReal ε) ^ X.card)
    (H.pastSigma k) (pastSigma_le_ambient hMeas k) ?_ Z hZ
  intro A hA
  rw [lintegral_indicator_one hS_meas, Measure.restrict_apply hS_meas, Set.inter_comm]
  exact pertCA_step_err_iInter_le hε0 hMeas hPert k X A hA

/-! #### Supermartingale Potential for `pertCADiscMedium` -/

/-- Step-`k` supermartingale potential for a single condition `(a, V, c)` of `pertCADiscMedium`. -/
noncomputable def pertLeafVal {S : Type*} (Tr : DetTr S) (ε : ℝ)
    (a : PertCACond) (V : SpaceTimeRect) (c : ℝ≥0∞) (η : History 0 S) (k : ℕ) : ℝ≥0∞ :=
  match a with
  | .killer => 0
  | .dummy => 1 / c
  | .stepErr =>
    match decodeGridRect 1 V with
    | some (x, m, n) =>
      if n = m + 1 then
        if k ≤ m then ENNReal.ofReal ε / c
        else (by classical exact if pertStepErrAt Tr η x m then (1 : ℝ≥0∞) else 0) / c
      else 0
    | none => 0

private theorem div_le_one_of_le_enn {a c : ℝ≥0∞} (h : a ≤ c) : a / c ≤ 1 := by
  by_cases hc0 : c = 0
  · subst hc0
    have ha0 : a = 0 := le_antisymm h bot_le
    simp [ha0]
  · by_cases hct : c = ⊤
    · subst hct; simp
    · rw [ENNReal.div_le_iff hc0 hct, one_mul]; exact h

private theorem pertLeafVal_le_one_of_lowerBound {S : Type*} (Tr : DetTr S)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {a : PertCACond} {V : SpaceTimeRect} {c : ℝ≥0∞}
    (hbc : (pertCADiscMedium Tr ε hε0 hε1).bENN a ≤ c)
    (η : History 0 S) {k : ℕ} {r : ℝ}
    (hr : ∀ t ∈ V.timeProj, r ≤ t) (hkr : ∀ m : ℕ, r ≤ (m : ℝ) → k ≤ m) :
    pertLeafVal Tr ε a V c η k ≤ 1 := by
  cases a with
  | killer => simp [pertLeafVal]
  | dummy =>
    simp only [pertLeafVal]
    have h1 : (1 : ℝ≥0∞) ≤ c := by simpa [pertCADiscMedium, ConstraintMedium.bENN] using hbc
    exact div_le_one_of_le_enn h1
  | stepErr =>
    simp only [pertLeafVal]
    cases hd : decodeGridRect 1 V with
    | none => exact bot_le
    | some p =>
      rcases p with ⟨x, m, n⟩
      split_ifs with hnm hkm
      · have hεc : ENNReal.ofReal ε ≤ c := by
          simpa [pertCADiscMedium, ConstraintMedium.bENN] using hbc
        exact div_le_one_of_le_enn hεc
      · exfalso
        subst hnm
        have ⟨hV, _⟩ := (decodeGridRect_eq_some_iff one_pos).mp hd
        -- Show `r ≤ m` by picking `t = m + 1/2`? Wait: `t ∈ (m, m + 1]` for all `t > m` → `r ≤ t` → `r ≤ m`!
        have hrm : r ≤ (m : ℝ) := by
          by_contra hlt
          push_neg at hlt
          let t : ℝ := min ((m : ℝ) + 1) ((r + (m : ℝ)) / 2)
          have ht_in : t ∈ V.timeProj := by
            refine ⟨x, ?_⟩
            rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
            refine ⟨rfl, ?_, ?_⟩
            · simp only [mul_one, t]; exact lt_min (by linarith) (by linarith)
            · simp only [mul_one, t]; push_cast; exact min_le_left _ _
          have hrt : r ≤ t := hr t ht_in
          have ht_lt : t < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          linarith
        exact hkm (hkr m hrm)
      · exact bot_le

private theorem pertLeafVal_eq_eval_of_after {S : Type*} (Tr : DetTr S)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a : PertCACond) (V : SpaceTimeRect) (c : ℝ≥0∞) (η : History 0 S)
    {k : ℕ} (htHi : V.tHi ≤ (k : ℝ)) :
    pertLeafVal Tr ε a V c η k = (pertCADiscMedium Tr ε hε0 hε1).gInd a V η / c := by
  classical
  cases a with
  | killer => simp [pertLeafVal, ConstraintMedium.gInd, pertCADiscMedium]
  | dummy => simp [pertLeafVal, ConstraintMedium.gInd, pertCADiscMedium]
  | stepErr =>
    simp only [pertLeafVal]
    cases hd : decodeGridRect 1 V with
    | none =>
      have hnot : ¬ (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V η := by
        rintro ⟨x, m, hV, _⟩
        exact (decodeGridRect_eq_none_iff one_pos).mp hd x m (m + 1) ⟨hV, Nat.lt_succ_self m⟩
      simp [ConstraintMedium.gInd, hnot]
    | some p =>
      rcases p with ⟨x, m, n⟩
      have ⟨hV, hmn⟩ := (decodeGridRect_eq_some_iff one_pos).mp hd
      by_cases hnm : n = m + 1
      · subst hnm
        have hm1_le : m + 1 ≤ k := by
          have ht : V.tHi = ((m + 1 : ℕ) : ℝ) := by
            rw [hV.1]; simp [SpaceTimeRect.siteRect]
          rw [ht] at htHi
          exact_mod_cast htHi
        have hnot_le : ¬ (k ≤ m) := by omega
        have hiff : (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V η ↔ pertStepErrAt Tr η x m := by
          constructor
          · rintro ⟨x', m', hV', herr⟩
            have ⟨hx, hm, _⟩ := IsGridSiteRect.unique one_pos hV' hV
            rwa [← hx, ← hm]
          · intro herr; exact ⟨x, m, hV, herr⟩
        simp only [ite_true, hnot_le, ite_false, ConstraintMedium.gInd, hiff]
      · have hnot : ¬ (pertCADiscMedium Tr ε hε0 hε1).g .stepErr V η := by
          rintro ⟨x', m', hV', _⟩
          have ⟨_, hm, hn⟩ := IsGridSiteRect.unique one_pos hV' hV
          exact hnm (hn.symm.trans (by omega))
        simp [hnm, ConstraintMedium.gInd, hnot]

/-- Step-`k` supermartingale potential for a `ConstraintTree` over `pertCADiscMedium`. -/
noncomputable def pertTreeVal {S : Type*} {Tr : DetTr S} {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1}
    {FH : FilteredHistory S} {J : Set ℝ} :
    ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) FH J → ℕ → FH.H.Ω → ℝ≥0∞
  | .leaf Pr c, k, ω =>
      if Pr.σ ω ≤ (k : ℝ) then
        pertLeafVal Tr ε (Pr.α ω) (Pr.V ω) (c ω) (FH.H.η ω) k
      else 1
  | .branch σ _ _ _ w _ sub, k, ω =>
      if σ ω ≤ (k : ℝ) then
        ∑ i, w i ω * ∏ j, pertTreeVal (sub i j) k ω
      else 1

private theorem pertTreeVal_le_one_of_lowerBound {S : Type*} {Tr : DetTr S}
    {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1} {FH : FilteredHistory S} {J : Set ℝ}
    (tr : ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) FH J)
    (htr : tr.Valid) (k : ℕ) (ω : FH.H.Ω) (r : ℝ)
    (hr : ∀ t ∈ (tr.envelope ω).timeProj, r ≤ t)
    (hkr : ∀ m : ℕ, r ≤ (m : ℝ) → k ≤ m) :
    pertTreeVal tr k ω ≤ 1 := by
  induction tr with
  | leaf Pr c =>
    rcases htr with ⟨_, hbc⟩
    simp only [pertTreeVal]
    split_ifs
    · exact pertLeafVal_le_one_of_lowerBound Tr hε0 hε1 (hbc ω) (FH.H.η ω) hr hkr
    · exact le_rfl
  | branch σ hσ env m w kb sub ih =>
    rcases htr with ⟨_, _, _, hw_sum, hsub_val, _, hsub_env, _⟩
    simp only [pertTreeVal]
    split_ifs
    · calc ∑ i, w i ω * ∏ j, pertTreeVal (sub i j) k ω
          ≤ ∑ i, w i ω * ∏ _j : Fin (kb i), (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ bot_le
            refine Finset.prod_le_prod fun j _ => ?_
            refine ih i j (hsub_val i j) (fun t ht => hr t ?_)
            rcases ht with ⟨x, hx⟩
            exact ⟨x, hsub_env i j ω hx⟩
        _ = ∑ i, w i ω := by simp
        _ ≤ 1 := hw_sum ω
    · exact le_rfl

private theorem pertTreeVal_le_one_of_start_gt {S : Type*} {Tr : DetTr S}
    {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1} {FH : FilteredHistory S} {J : Set ℝ}
    (tr : ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) FH J)
    (htr : tr.Valid) (k : ℕ) (ω : FH.H.Ω) (hgt : (k : ℝ) < tr.startTime ω) :
    pertTreeVal tr (k + 1) ω ≤ 1 := by
  have hr : ∀ t ∈ (tr.envelope ω).timeProj, tr.startTime ω ≤ t := by
    cases tr with
    | leaf Pr c => exact fun t ht => (Pr.time_subset ω t ht).2
    | branch σ _ env _ _ _ _ => exact fun t ht => (htr.2.1 ω t ht).2
  refine pertTreeVal_le_one_of_lowerBound tr htr (k + 1) ω (tr.startTime ω) hr ?_
  intro m hm
  have hlt : (k : ℝ) < (m : ℝ) := lt_of_lt_of_le hgt hm
  have hkm : k < m := by exact_mod_cast hlt
  omega

private theorem pertTreeVal_eventually_eq_eval {S : Type*} {Tr : DetTr S}
    {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1} {FH : FilteredHistory S} {J : Set ℝ}
    (tr : ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) FH J) (ω : FH.H.Ω) :
    ∃ K : ℕ, ∀ k ≥ K, pertTreeVal tr k ω = tr.eval ω := by
  induction tr with
  | leaf Pr c =>
    obtain ⟨K, hK⟩ := exists_nat_gt (max (Pr.σ ω) (Pr.V ω).tHi)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : max (Pr.σ ω) (Pr.V ω).tHi < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
    have hσ : Pr.σ ω ≤ (k : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) h1)
    have htHi : (Pr.V ω).tHi ≤ (k : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1)
    simp only [pertTreeVal, hσ, ite_true, ConstraintTree.eval]
    exact pertLeafVal_eq_eval_of_after Tr hε0 hε1 (Pr.α ω) (Pr.V ω) (c ω) (FH.H.η ω) htHi
  | branch σ _ _ m w kb sub ih =>
    choose Ksub hKsub using ih
    obtain ⟨K0, hK0⟩ := exists_nat_gt (σ ω)
    let K : ℕ := max K0 (Finset.univ.sup fun i : Fin m => Finset.univ.sup fun j : Fin (kb i) => Ksub i j)
    refine ⟨K, fun k hk => ?_⟩
    have hσ : σ ω ≤ (k : ℝ) :=
      le_of_lt (lt_of_lt_of_le hK0 (by exact_mod_cast le_trans (le_max_left _ _) hk))
    simp only [pertTreeVal, hσ, ite_true, ConstraintTree.eval]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i ω * ·) ?_
    refine Finset.prod_congr rfl fun j _ => hKsub i j k ?_
    have hle1 : Ksub i j ≤ Finset.univ.sup fun j' : Fin (kb i) => Ksub i j' :=
      Finset.le_sup (f := fun j' => Ksub i j') (Finset.mem_univ j)
    have hle2 : (Finset.univ.sup fun j' : Fin (kb i) => Ksub i j') ≤
        Finset.univ.sup fun i' : Fin m => Finset.univ.sup fun j' : Fin (kb i') => Ksub i' j' :=
      Finset.le_sup (f := fun i' => Finset.univ.sup fun j' => Ksub i' j') (Finset.mem_univ i)
    exact le_trans (le_trans (le_trans hle1 hle2) (le_max_right _ _)) hk

/-- Helper: if `f` is `stoppedSigma σ`-measurable, then `{σ ≤ t}.indicator f` is `ℱ_t`-measurable. -/
private theorem measurable_indicator_stoppedSigma {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration Ω} {σ : Ω → ℝ} (hσ : ℱ.IsStoppingTime σ) {t : ℝ}
    {f : Ω → ℝ≥0∞} (hf : @Measurable Ω ℝ≥0∞ (ℱ.stoppedSigma σ hσ) _ f) :
    @Measurable Ω ℝ≥0∞ (ℱ.sigma t) _ ({ ω | σ ω ≤ t }.indicator f) := by
  let _ : MeasurableSpace Ω := ℱ.sigma t
  intro s hs
  have h1 : ({ ω | σ ω ≤ t }.indicator f) ⁻¹' s =
      ((f ⁻¹' s) ∩ { ω | σ ω ≤ t }) ∪ (if (0 : ℝ≥0∞) ∈ s then { ω | σ ω ≤ t }ᶜ else ∅) := by
    ext ω
    by_cases h : σ ω ≤ t <;> simp [h]
  rw [h1]
  refine MeasurableSet.union (hf hs t) ?_
  split_ifs
  · exact (hσ.2 t).compl
  · exact MeasurableSet.empty

private theorem pertTreeVal_measurable {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1}
    {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H)
    {J : Set ℝ}
    (tr : ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) (discFilteredHistory H hMeas) J)
    (htr : tr.Valid) (k : ℕ) :
    @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ (pertTreeVal tr k) := by
  classical
  have hfl_k : (discFilteredHistory H hMeas).ℱ.sigma (k : ℝ) = H.pastSigma k := by
    simp [discFilteredHistory, discFiltration]
  induction tr with
  | leaf Pr c =>
    rcases htr with ⟨hc_meas, _⟩
    let Rng := Set.range (fun ω => (Pr.α ω, Pr.V ω))
    have : Countable Rng := Set.countable_coe_iff.mpr Pr.countable_range
    let cell : Rng → Set H.Ω := fun q =>
      { ω | Pr.α ω = q.1.1 ∧ Pr.V ω = q.1.2 } ∩ { ω | Pr.σ ω ≤ (k : ℝ) }
    have hcell_meas : ∀ q, @MeasurableSet H.Ω (H.pastSigma k) (cell q) := fun q =>
      hfl_k ▸ Pr.measurable_pair q.1.1 q.1.2 (k : ℝ)
    let cInd : H.Ω → ℝ≥0∞ := { ω | Pr.σ ω ≤ (k : ℝ) }.indicator c
    have hcInd_meas : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ cInd :=
      hfl_k ▸ measurable_indicator_stoppedSigma Pr.hσ hc_meas
    let term : Rng → H.Ω → ℝ≥0∞ := fun q =>
      (cell q).indicator (fun ω => pertLeafVal Tr ε q.1.1 q.1.2 (cInd ω) (discContHist (H.η ω)) k)
    have hterm_meas : ∀ q, @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ (term q) := fun q => by
      let _ : MeasurableSpace H.Ω := H.pastSigma k
      refine Measurable.indicator ?_ (hcell_meas q)
      cases ha : q.1.1 with
      | killer => simp only [pertLeafVal]; exact measurable_const
      | dummy => simp only [pertLeafVal]; exact measurable_const.div hcInd_meas
      | stepErr =>
        simp only [pertLeafVal]
        cases hd : decodeGridRect 1 q.1.2 with
        | none => exact measurable_const
        | some p =>
          rcases p with ⟨x, m, n⟩
          by_cases hnm : n = m + 1
          · by_cases hkm : k ≤ m
            · simp only [hnm, ite_true, hkm]; exact measurable_const.div hcInd_meas
            · simp only [hnm, ite_true, hkm, ite_false]
              have hm1_le : m + 1 ≤ k := by omega
              have herr_meas : @MeasurableSet H.Ω (H.pastSigma k)
                  { ω | pertStepErrAt Tr (discContHist (H.η ω)) x m } :=
                H.pastSigma_mono hm1_le _ (measurableSet_pertStepErrAt Tr hMeas x m)
              have hind_eq : (fun ω => if pertStepErrAt Tr (discContHist (H.η ω)) x m
                  then (1 : ℝ≥0∞) else 0) =
                  { ω | pertStepErrAt Tr (discContHist (H.η ω)) x m }.indicator (fun _ => 1) := by
                funext ω; by_cases h : pertStepErrAt Tr (discContHist (H.η ω)) x m <;> simp [h]
              rw [hind_eq]
              exact (measurable_const.indicator herr_meas).div hcInd_meas
          · simp only [hnm, ite_false]; exact measurable_const
    have hcompl_meas : @MeasurableSet H.Ω (H.pastSigma k) ({ ω | Pr.σ ω ≤ (k : ℝ) }ᶜ) :=
      MeasurableSet.compl (m := H.pastSigma k) (hfl_k ▸ Pr.hσ.2 (k : ℝ))
    have heq : pertTreeVal (.leaf Pr c) k = fun ω =>
        ({ ω | Pr.σ ω ≤ (k : ℝ) }ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ∑' q : Rng, term q ω := by
      funext ω
      by_cases hσ : Pr.σ ω ≤ (k : ℝ)
      · have hnotc : ω ∉ ({ ω' | Pr.σ ω' ≤ (k : ℝ) }ᶜ) := by simp [hσ]
        simp only [pertTreeVal, hσ, ite_true, Set.indicator_of_notMem hnotc, zero_add]
        let q₀ : Rng := ⟨(Pr.α ω, Pr.V ω), ⟨ω, rfl⟩⟩
        rw [tsum_eq_single q₀]
        · have hmem : ω ∈ cell q₀ := ⟨⟨rfl, rfl⟩, hσ⟩
          have hcInd_eq : cInd ω = c ω := Set.indicator_of_mem (s := { ω' | Pr.σ ω' ≤ (k : ℝ) }) hσ c
          simp only [term, Set.indicator_of_mem hmem, hcInd_eq, q₀]
          rfl
        · intro q hne
          have hnot : ω ∉ cell q := by
            intro hmem; apply hne
            exact Subtype.ext (Prod.ext hmem.1.1.symm hmem.1.2.symm)
          simp [term, Set.indicator_of_notMem hnot]
      · have hc' : ω ∈ ({ ω' | Pr.σ ω' ≤ (k : ℝ) }ᶜ) := by simp [hσ]
        simp only [pertTreeVal, hσ, ite_false, Set.indicator_of_mem hc']
        have hzero : ∀ q, term q ω = 0 := fun q => by
          have hnot : ω ∉ cell q := fun hmem => hσ hmem.2
          simp [term, Set.indicator_of_notMem hnot]
        simp [hzero]
    rw [heq]
    let _ : MeasurableSpace H.Ω := H.pastSigma k
    exact (measurable_const.indicator hcompl_meas).add (Measurable.tsum hterm_meas)
  | branch σ hσ env m w kb sub ih =>
    rcases htr with ⟨_, _, hw_meas, _, hsub_val, _, _, _⟩
    have hcompl_meas : @MeasurableSet H.Ω (H.pastSigma k) ({ ω | σ ω ≤ (k : ℝ) }ᶜ) :=
      MeasurableSet.compl (m := H.pastSigma k) (hfl_k ▸ hσ.2 (k : ℝ))
    have heq : pertTreeVal (.branch σ hσ env m w kb sub) k = fun ω =>
        ({ ω | σ ω ≤ (k : ℝ) }ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ∑ i : Fin m, ({ ω | σ ω ≤ (k : ℝ) }.indicator (w i) ω) *
          ∏ j : Fin (kb i), pertTreeVal (sub i j) k ω := by
      funext ω
      by_cases hσle : σ ω ≤ (k : ℝ)
      · have hnotc : ω ∉ ({ ω' | σ ω' ≤ (k : ℝ) }ᶜ) := by simp [hσle]
        simp only [pertTreeVal, hσle, ite_true, Set.indicator_of_notMem hnotc, zero_add]
        refine Finset.sum_congr rfl fun i _ => by simp [Set.indicator_of_mem (s := { ω' | σ ω' ≤ (k : ℝ) }) hσle]
      · have hc' : ω ∈ ({ ω' | σ ω' ≤ (k : ℝ) }ᶜ) := by simp [hσle]
        simp only [pertTreeVal, hσle, ite_false, Set.indicator_of_mem hc']
        have hzero : ∀ i : Fin m,
            ({ ω' | σ ω' ≤ (k : ℝ) }.indicator (w i) ω) * ∏ j, pertTreeVal (sub i j) k ω = 0 := fun i => by
          simp [Set.indicator_of_notMem (show ω ∉ { ω' | σ ω' ≤ (k : ℝ) } from hσle)]
        simp [hzero]
    rw [heq]
    let _ : MeasurableSpace H.Ω := H.pastSigma k
    refine (measurable_const.indicator hcompl_meas).add (Finset.measurable_sum Finset.univ fun i _ => ?_)
    exact (hfl_k ▸ measurable_indicator_stoppedSigma hσ (hw_meas i)).mul
      (Finset.measurable_prod Finset.univ fun j _ => ih i j (hsub_val i j))

/-- One-step supermartingale inequality for any finite disjoint family of valid `ConstraintTree`s
over `pertCADiscMedium`, proved by strong induction on total tree size `∑ l, (tr l).size`. -/
private theorem pertTreeVal_step_le_aux {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1}
    {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) {J : Set ℝ}
    (k : ℕ) :
    ∀ (N : ℕ) {L : ℕ}
      (tr : Fin L → ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) (discFilteredHistory H hMeas) J),
      (∑ l : Fin L, (tr l).size) ≤ N →
      (∀ l, (tr l).Valid) →
      (∀ ω, Pairwise fun l₁ l₂ => Disjoint ((tr l₁).envelope ω).toSet ((tr l₂).envelope ω).toSet) →
      ∀ (Z : H.Ω → ℝ≥0∞), @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ Z →
      ∫⁻ ω, Z ω * (∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω) ∂H.μ ≤
        ∫⁻ ω, Z ω * (∏ l : Fin L, pertTreeVal (tr l) k ω) ∂H.μ := by
  classical
  have hfl_k : (discFilteredHistory H hMeas).ℱ.sigma (k : ℝ) = H.pastSigma k := by
    simp [discFilteredHistory, discFiltration]
  intro N
  induction N with
  | zero =>
    intro L tr hN _ _ Z _
    cases L with
    | zero => simp
    | succ L' =>
      exfalso
      have hpos : 0 < ∑ l : Fin (L' + 1), (tr l).size :=
        lt_of_lt_of_le (tr 0).size_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
      omega
  | succ N ih =>
    intro L tr hN hval hdisj Z hZ
    -- Check if any tree in `tr` is a `.branch` node.
    by_cases hbranch : ∃ l₀ : Fin L, match tr l₀ with | .leaf _ _ => False | .branch _ _ _ _ _ _ _ => True
    · rcases hbranch with ⟨l₀, hl₀⟩
      cases htr0 : tr l₀ with
      | leaf _ _ => rw [htr0] at hl₀; exact False.elim hl₀
      | branch σ hσ env m w kb sub =>
        have hval0 := htr0 ▸ hval l₀
        rcases hval0 with ⟨_, _, hw_meas, _, hsub_val, _, hsub_env, hsub_disj⟩
        -- Split `Ω` into `A_on := {σ ≤ k}` and `A_off := {¬ (σ ≤ k)}` (`H.pastSigma k`-measurable!).
        let A_on : Set H.Ω := { ω | σ ω ≤ (k : ℝ) }
        let A_off : Set H.Ω := A_onᶜ
        have hAon_meas : @MeasurableSet H.Ω (H.pastSigma k) A_on := hfl_k ▸ hσ.2 (k : ℝ)
        have hAoff_meas : @MeasurableSet H.Ω (H.pastSigma k) A_off := hAon_meas.compl
        let Z_on : H.Ω → ℝ≥0∞ := A_on.indicator Z
        let Z_off : H.Ω → ℝ≥0∞ := A_off.indicator Z
        have hZon : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ Z_on := by
          let _ : MeasurableSpace H.Ω := H.pastSigma k; exact hZ.indicator hAon_meas
        have hZoff : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ Z_off := by
          let _ : MeasurableSpace H.Ω := H.pastSigma k; exact hZ.indicator hAoff_meas
        have hZ_split : ∀ ω, Z ω = Z_on ω + Z_off ω := fun ω => by
          by_cases h : ω ∈ A_on
          · simp [Z_on, Z_off, A_off, h]
          · simp [Z_on, Z_off, A_off, h]
        -- Remaining indices `{l : Fin L // l ≠ l₀}` indexed by `Fin (L - 1)` via equivalence.
        let others : Finset (Fin L) := Finset.univ.erase l₀
        have hothers_card : others.card + 1 = L := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ, Fintype.card_fin]
          have : 0 < L := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ l₀))
          omega
        let e_oth : Fin others.card ≃ { l : Fin L // l ∈ others } :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let tr_oth : Fin others.card →
            ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) (discFilteredHistory H hMeas) J :=
          fun idx => tr (e_oth idx).1
        have hprod_split : ∀ (t : ℕ) (ω : H.Ω),
            (∏ l : Fin L, pertTreeVal (tr l) t ω) =
              pertTreeVal (tr l₀) t ω * ∏ idx : Fin others.card, pertTreeVal (tr_oth idx) t ω := by
          intro t ω
          rw [← Finset.mul_prod_erase Finset.univ (fun l => pertTreeVal (tr l) t ω) (Finset.mem_univ l₀)]
          congr 1
          rw [← Finset.prod_coe_sort others (fun l => pertTreeVal (tr l) t ω)]
          exact (Equiv.prod_comp e_oth (fun l : { l : Fin L // l ∈ others } => pertTreeVal (tr l.1) t ω)).symm
        have hsum_oth : (∑ idx : Fin others.card, (tr_oth idx).size) + (tr l₀).size =
            ∑ l : Fin L, (tr l).size := by
          rw [add_comm, ← Finset.add_sum_erase Finset.univ (fun l => (tr l).size) (Finset.mem_univ l₀)]
          congr 1
          rw [← Finset.sum_coe_sort others (fun l => (tr l).size)]
          exact (Equiv.sum_comp e_oth (fun l : { l : Fin L // l ∈ others } => (tr l.1).size)).symm
        have hoth_val : ∀ idx, (tr_oth idx).Valid := fun idx => hval (e_oth idx).1
        have hoth_disj : ∀ ω, Pairwise fun idx₁ idx₂ =>
            Disjoint ((tr_oth idx₁).envelope ω).toSet ((tr_oth idx₂).envelope ω).toSet :=
          fun ω idx₁ idx₂ hne => hdisj ω (fun h => hne (e_oth.injective (Subtype.ext h)))
        -- Bound on `A_off`: `tr l₀` has `pertTreeVal (k + 1) ≤ 1 = pertTreeVal k`!
        have hbound_off : ∫⁻ ω, Z_off ω * (∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω) ∂H.μ ≤
            ∫⁻ ω, Z_off ω * (∏ l : Fin L, pertTreeVal (tr l) k ω) ∂H.μ := by
          have h1 : ∫⁻ ω, Z_off ω * (∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω) ∂H.μ ≤
              ∫⁻ ω, Z_off ω * (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) (k + 1) ω) ∂H.μ := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : ω ∈ A_off
            · rw [hprod_split (k + 1) ω]
              have hgt : (k : ℝ) < (tr l₀).startTime ω := by
                rw [htr0]; simp only [ConstraintTree.startTime]; exact lt_of_not_ge hω
              have hle1 : pertTreeVal (tr l₀) (k + 1) ω ≤ 1 :=
                pertTreeVal_le_one_of_start_gt (tr l₀) (hval l₀) k ω hgt
              calc Z_off ω * (pertTreeVal (tr l₀) (k + 1) ω * ∏ idx, pertTreeVal (tr_oth idx) (k + 1) ω)
                  ≤ Z_off ω * (1 * ∏ idx, pertTreeVal (tr_oth idx) (k + 1) ω) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 bot_le) bot_le
                _ = Z_off ω * ∏ idx, pertTreeVal (tr_oth idx) (k + 1) ω := by rw [one_mul]
            · simp [Z_off, Set.indicator_of_notMem hω]
          have h2 : ∫⁻ ω, Z_off ω * (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) (k + 1) ω) ∂H.μ ≤
              ∫⁻ ω, Z_off ω * (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) k ω) ∂H.μ := by
            refine ih tr_oth ?_ hoth_val hoth_disj Z_off hZoff
            have hsz := (tr l₀).size_pos
            omega
          have h3 : ∫⁻ ω, Z_off ω * (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) k ω) ∂H.μ =
              ∫⁻ ω, Z_off ω * (∏ l : Fin L, pertTreeVal (tr l) k ω) ∂H.μ := by
            congr 1; funext ω
            by_cases hω : ω ∈ A_off
            · rw [hprod_split k ω, htr0]
              have hnot : ¬ (σ ω ≤ (k : ℝ)) := hω
              simp [pertTreeVal, hnot]
            · simp [Z_off, Set.indicator_of_notMem hω]
          exact (h1.trans h2).trans h3.le
        -- Bound on `A_on`: expand branch sum over `i : Fin m` and apply IH to `sub i ++ tr_oth`!
        have hbound_on : ∫⁻ ω, Z_on ω * (∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω) ∂H.μ ≤
            ∫⁻ ω, Z_on ω * (∏ l : Fin L, pertTreeVal (tr l) k ω) ∂H.μ := by
          have hexp : ∀ (t : ℕ), t = k ∨ t = k + 1 →
              (fun ω => Z_on ω * ∏ l : Fin L, pertTreeVal (tr l) t ω) =
                fun ω => ∑ i : Fin m, (A_on.indicator (fun ω' => Z ω' * w i ω') ω) *
                  ((∏ j : Fin (kb i), pertTreeVal (sub i j) t ω) *
                   (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) t ω)) := by
            intro t ht
            funext ω
            by_cases hω : ω ∈ A_on
            · have hσt : σ ω ≤ (t : ℝ) := by
                rcases ht with rfl | rfl
                · exact hω
                · exact le_trans hω (by push_cast; linarith)
              rw [hprod_split t ω, htr0]
              simp only [pertTreeVal, hσt, ite_true, Z_on, Set.indicator_of_mem hω]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            · simp [Z_on, Set.indicator_of_notMem hω]
          have hterm_meas : ∀ (t : ℕ) (i : Fin m), Measurable (fun ω =>
              (A_on.indicator (fun ω' => Z ω' * w i ω') ω) *
              ((∏ j : Fin (kb i), pertTreeVal (sub i j) t ω) *
               (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) t ω))) := fun t i => by
            have hZw_k : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _
                (A_on.indicator (fun ω' => Z ω' * w i ω')) := by
              have hEq : A_on.indicator (fun ω' => Z ω' * w i ω') =
                  fun ω' => Z ω' * A_on.indicator (w i) ω' := by
                funext ω'; by_cases h : ω' ∈ A_on <;> simp [h]
              rw [hEq]
              let _ : MeasurableSpace H.Ω := H.pastSigma k
              exact hZ.mul (hfl_k ▸ measurable_indicator_stoppedSigma hσ (hw_meas i))
            refine (hZw_k.mono (pastSigma_le_ambient hMeas k) le_rfl).mul ?_
            refine (Finset.measurable_prod Finset.univ fun j _ =>
              (pertTreeVal_measurable hMeas (sub i j) (hsub_val i j) t).mono
                (pastSigma_le_ambient hMeas t) le_rfl).mul ?_
            exact Finset.measurable_prod Finset.univ fun idx _ =>
              (pertTreeVal_measurable hMeas (tr_oth idx) (hoth_val idx) t).mono
                (pastSigma_le_ambient hMeas t) le_rfl
          rw [hexp (k + 1) (Or.inr rfl), hexp k (Or.inl rfl),
            lintegral_finsetSum Finset.univ (fun i _ => hterm_meas (k + 1) i),
            lintegral_finsetSum Finset.univ (fun i _ => hterm_meas k i)]
          refine Finset.sum_le_sum fun i _ => ?_
          -- Combine `sub i` (`Fin (kb i)`) and `tr_oth` (`Fin others.card`) into `Fin (kb i + others.card)`.
          let comb : Fin (kb i + others.card) →
              ConstraintTree (pertCADiscMedium Tr ε hε0 hε1) (discFilteredHistory H hMeas) J :=
            Fin.append (sub i) tr_oth
          have hcomb_prod : ∀ (t : ℕ) (ω : H.Ω),
              (∏ u : Fin (kb i + others.card), pertTreeVal (comb u) t ω) =
                (∏ j : Fin (kb i), pertTreeVal (sub i j) t ω) *
                (∏ idx : Fin others.card, pertTreeVal (tr_oth idx) t ω) := fun t ω => by
            rw [Fin.prod_univ_add]
            congr 1
            · exact Finset.prod_congr rfl fun j _ => by simp [comb]
            · exact Finset.prod_congr rfl fun idx _ => by simp [comb]
          have hcomb_size : (∑ u : Fin (kb i + others.card), (comb u).size) ≤ N := by
            rw [Fin.sum_univ_add]
            have h1 : (∑ j : Fin (kb i), (comb (Fin.castAdd others.card j)).size) =
                ∑ j : Fin (kb i), (sub i j).size :=
              Finset.sum_congr rfl fun j _ => by simp [comb]
            have h2 : (∑ idx : Fin others.card, (comb (Fin.natAdd (kb i) idx)).size) =
                ∑ idx : Fin others.card, (tr_oth idx).size :=
              Finset.sum_congr rfl fun idx _ => by simp [comb]
            rw [h1, h2]
            have hsub_le : (∑ j : Fin (kb i), (sub i j).size) + 1 ≤ (tr l₀).size := by
              rw [htr0]; simp only [ConstraintTree.size]
              have := Finset.single_le_sum (f := fun i' : Fin m => ∑ j : Fin (kb i'), (sub i' j).size)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            omega
          have hcomb_val : ∀ u, (comb u).Valid := fun u => by
            refine Fin.addCases (fun j => ?_) (fun idx => ?_) u
            · simpa [comb] using hsub_val i j
            · simpa [comb] using hoth_val idx
          have hcomb_disj : ∀ ω, Pairwise fun u₁ u₂ =>
              Disjoint ((comb u₁).envelope ω).toSet ((comb u₂).envelope ω).toSet := by
            intro ω u₁ u₂ hne
            refine Fin.addCases (fun j₁ => ?_) (fun idx₁ => ?_) u₁
            · refine Fin.addCases (fun j₂ => ?_) (fun idx₂ => ?_) u₂
              · simp only [comb, Fin.append_left]
                exact hsub_disj i ω (fun h => hne (by subst h; rfl))
              · simp only [comb, Fin.append_left, Fin.append_right]
                have hne_l : l₀ ≠ (e_oth idx₂).1 := (Finset.ne_of_mem_erase (e_oth idx₂).2).symm
                have hdl := hdisj ω hne_l
                rw [htr0, ConstraintTree.envelope] at hdl
                exact hdl.mono_left (hsub_env i j₁ ω)
            · refine Fin.addCases (fun j₂ => ?_) (fun idx₂ => ?_) u₂
              · simp only [comb, Fin.append_left, Fin.append_right]
                have hne_l : (e_oth idx₁).1 ≠ l₀ := Finset.ne_of_mem_erase (e_oth idx₁).2
                have hdl := hdisj ω hne_l
                rw [htr0, ConstraintTree.envelope] at hdl
                exact hdl.mono_right (hsub_env i j₂ ω)
              · simp only [comb, Fin.append_right]
                exact hoth_disj ω (fun h => hne (by subst h; rfl))
          have hZw_k : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _
              (A_on.indicator (fun ω' => Z ω' * w i ω')) := by
            have hEq : A_on.indicator (fun ω' => Z ω' * w i ω') =
                fun ω' => Z ω' * A_on.indicator (w i) ω' := by
              funext ω'; by_cases h : ω' ∈ A_on <;> simp [h]
            rw [hEq]
            let _ : MeasurableSpace H.Ω := H.pastSigma k
            exact hZ.mul (hfl_k ▸ measurable_indicator_stoppedSigma hσ (hw_meas i))
          simpa [hcomb_prod] using ih comb hcomb_size hcomb_val hcomb_disj _ hZw_k
        -- Recombine `A_on` and `A_off`.
        have hm_all : ∀ (t : ℕ) (W : H.Ω → ℝ≥0∞), @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ W →
            Measurable (fun ω => W ω * ∏ l : Fin L, pertTreeVal (tr l) t ω) := fun t W hW =>
          (hW.mono (pastSigma_le_ambient hMeas k) le_rfl).mul
            (Finset.measurable_prod Finset.univ fun l _ =>
              (pertTreeVal_measurable hMeas (tr l) (hval l) t).mono
                (pastSigma_le_ambient hMeas t) le_rfl)
        have hadd_eq : ∀ t : ℕ,
            (fun ω => Z ω * ∏ l : Fin L, pertTreeVal (tr l) t ω) =
              fun ω => Z_on ω * (∏ l : Fin L, pertTreeVal (tr l) t ω) +
                       Z_off ω * (∏ l : Fin L, pertTreeVal (tr l) t ω) := fun t => by
          funext ω; rw [hZ_split ω, add_mul]
        rw [hadd_eq (k + 1), hadd_eq k,
          lintegral_add_left (hm_all (k + 1) Z_on hZon),
          lintegral_add_left (hm_all k Z_on hZon)]
        exact add_le_add hbound_on hbound_off
    · -- Base case: EVERY `tr l` is a `.leaf (Pr l) (c l)`!
      push_neg at hbranch
      have hall_leaf : ∀ l : Fin L, ∃ (Pr : ConstraintProcess (pertCADiscMedium Tr ε hε0 hε1)
          (discFilteredHistory H hMeas) J) (c : H.Ω → ℝ≥0∞), tr l = .leaf Pr c := by
        intro l
        cases htl : tr l with
        | leaf Pr c => exact ⟨Pr, c, rfl⟩
        | branch _ _ _ _ _ _ _ =>
          have := hbranch l; rw [htl] at this; exact False.elim (this trivial)
      choose Pr c htr_leaf using hall_leaf
      -- Countable partition of `Ω` by `q : ∀ l : Fin L, Option (Rng l)` where `none` means `¬ Pr.σ ω ≤ k`
      -- and `some ⟨(a, v), _⟩` means `Pr.σ ω ≤ k ∧ Pr.α ω = a ∧ Pr.V ω = v`.
      let Rng : Fin L → Type := fun l => Set.range (fun ω => ((Pr l).α ω, (Pr l).V ω))
      haveI : ∀ l, Countable (Rng l) := fun l => Set.countable_coe_iff.mpr (Pr l).countable_range
      let QType := ∀ l : Fin L, Option (Rng l)
      haveI : Countable QType := Pi.countable
      let cell : QType → Set H.Ω := fun q =>
        ⋂ l : Fin L, match q l with
          | none => { ω | ¬ ((Pr l).σ ω ≤ (k : ℝ)) }
          | some r => { ω | (Pr l).α ω = r.1.1 ∧ (Pr l).V ω = r.1.2 } ∩ { ω | (Pr l).σ ω ≤ (k : ℝ) }
      have hcell_meas : ∀ q : QType, @MeasurableSet H.Ω (H.pastSigma k) (cell q) := fun q => by
        refine MeasurableSet.iInter (m := H.pastSigma k) fun l => ?_
        cases hql : q l with
        | none => exact MeasurableSet.compl (m := H.pastSigma k) (hfl_k ▸ (Pr l).hσ.2 (k : ℝ))
        | some r => exact hfl_k ▸ (Pr l).measurable_pair r.1.1 r.1.2 (k : ℝ)
      have hcell_amb : ∀ q : QType, MeasurableSet (cell q) := fun q =>
        pastSigma_le_ambient hMeas k _ (hcell_meas q)
      have hcell_disj : Pairwise fun q₁ q₂ => Disjoint (cell q₁) (cell q₂) := by
        intro q₁ q₂ hne
        rw [Set.disjoint_left]; intro ω h1 h2; apply hne; funext l
        have hl1 := Set.mem_iInter.mp h1 l
        have hl2 := Set.mem_iInter.mp h2 l
        cases hq1 : q₁ l with
        | none =>
          rw [hq1] at hl1
          cases hq2 : q₂ l with
          | none => rfl
          | some r₂ => rw [hq2] at hl2; exact False.elim (hl1 hl2.2)
        | some r₁ =>
          rw [hq1] at hl1
          cases hq2 : q₂ l with
          | none => rw [hq2] at hl2; exact False.elim (hl2 hl1.2)
          | some r₂ =>
            rw [hq2] at hl2
            exact congrArg some (Subtype.ext (Prod.ext (hl1.1.1.symm.trans hl2.1.1)
              (hl1.1.2.symm.trans hl2.1.2)))
      have hcell_cov : ∀ ω : H.Ω, ∃ q : QType, ω ∈ cell q := fun ω => by
        refine ⟨fun l => if (Pr l).σ ω ≤ (k : ℝ) then
            some ⟨((Pr l).α ω, (Pr l).V ω), ⟨ω, rfl⟩⟩ else none, Set.mem_iInter.mpr fun l => ?_⟩
        by_cases hσ : (Pr l).σ ω ≤ (k : ℝ) <;> simp [hσ]
      have htsum_eq : ∀ f : H.Ω → ℝ≥0∞, ∀ ω, f ω = ∑' q : QType, (cell q).indicator f ω := by
        intro f ω
        obtain ⟨q₀, hq₀⟩ := hcell_cov ω
        rw [tsum_eq_single q₀]
        · exact (Set.indicator_of_mem hq₀ f).symm
        · intro q hne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hcell_disj hne) hq₀) f
      -- Reduce to a per-cell inequality!
      have hper_q : ∀ q : QType,
          ∫⁻ ω, (cell q).indicator (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω') ω ∂H.μ ≤
            ∫⁻ ω, (cell q).indicator (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) k ω') ω ∂H.μ := by
        intro q
        by_cases hqne : (cell q).Nonempty
        · rcases hqne with ⟨ω₀, hω₀⟩
          -- Active leaves: `q l = some ⟨(.stepErr, v), _⟩` with `decodeGridRect 1 v = some (x, k, k + 1)`.
          let activeSite : Fin L → Option ℤ := fun l =>
            match q l with
            | some ⟨(.stepErr, v), _⟩ =>
              match decodeGridRect 1 v with
              | some (x, m, n) => if m = k ∧ n = k + 1 then some x else none
              | none => none
            | _ => none
          let Act : Finset (Fin L) := Finset.univ.filter fun l => (activeSite l).isSome
          let Inact : Finset (Fin L) := Finset.univ.filter fun l => ¬ (activeSite l).isSome
          -- Active leaves have pairwise distinct sites (by envelope disjointness at `ω₀`!).
          have hact_inj : ∀ l₁ ∈ Act, ∀ l₂ ∈ Act, activeSite l₁ = activeSite l₂ → l₁ = l₂ := by
            intro l₁ hl₁ l₂ hl₂ heq
            by_contra hne
            have hdisj0 := hdisj ω₀ hne
            rw [htr_leaf l₁, htr_leaf l₂] at hdisj0
            simp only [ConstraintTree.envelope] at hdisj0
            have h1 := Set.mem_iInter.mp hω₀ l₁
            have h2 := Set.mem_iInter.mp hω₀ l₂
            have hs1 : (activeSite l₁).isSome := (Finset.mem_filter.mp hl₁).2
            cases hq1 : q l₁ with
            | none => simp [activeSite, hq1] at hs1
            | some r₁ =>
              rcases r₁ with ⟨⟨a₁, v₁⟩, _⟩
              cases a₁ with
              | killer => simp [activeSite, hq1] at hs1
              | dummy => simp [activeSite, hq1] at hs1
              | stepErr =>
                cases hd1 : decodeGridRect 1 v₁ with
                | none => simp [activeSite, hq1, hd1] at hs1
                | some p₁ =>
                  rcases p₁ with ⟨x₁, m₁, n₁⟩
                  have hmn1 : m₁ = k ∧ n₁ = k + 1 := by
                    by_contra hnot; simp [activeSite, hq1, hd1, hnot] at hs1
                  rcases hmn1 with ⟨rfl, rfl⟩
                  have hs2 : (activeSite l₂).isSome := (Finset.mem_filter.mp hl₂).2
                  cases hq2 : q l₂ with
                  | none => simp [activeSite, hq2] at hs2
                  | some r₂ =>
                    rcases r₂ with ⟨⟨a₂, v₂⟩, _⟩
                    cases a₂ with
                    | killer => simp [activeSite, hq2] at hs2
                    | dummy => simp [activeSite, hq2] at hs2
                    | stepErr =>
                      cases hd2 : decodeGridRect 1 v₂ with
                      | none => simp [activeSite, hq2, hd2] at hs2
                      | some p₂ =>
                        rcases p₂ with ⟨x₂, m₂, n₂⟩
                        have hmn2 : m₂ = k ∧ n₂ = k + 1 := by
                          by_contra hnot; simp [activeSite, hq2, hd2, hnot] at hs2
                        rcases hmn2 with ⟨rfl, rfl⟩
                        have hx12 : x₁ = x₂ := by
                          simp [activeSite, hq1, hq2, hd1, hd2] at heq; exact heq
                        subst hx12
                        rw [hq1] at h1; rw [hq2] at h2
                        have hV1 := ((decodeGridRect_eq_some_iff one_pos).mp hd1).1
                        have hV2 := ((decodeGridRect_eq_some_iff one_pos).mp hd2).1
                        have hmem1 : (x₁, (((k + 1 : ℕ) : ℝ) * 1)) ∈ ((Pr l₁).V ω₀).toSet := by
                          rw [h1.1.2, hV1.1, SpaceTimeRect.mem_siteRect_iff]
                          exact ⟨rfl, by push_cast; linarith, le_rfl⟩
                        have hmem2 : (x₁, (((k + 1 : ℕ) : ℝ) * 1)) ∈ ((Pr l₂).V ω₀).toSet := by
                          rw [h2.1.2, hV2.1, SpaceTimeRect.mem_siteRect_iff]
                          exact ⟨rfl, by push_cast; linarith, le_rfl⟩
                        exact Set.disjoint_left.mp hdisj0 hmem1 hmem2
          let X_q : Finset ℤ := Act.attach.image fun l => (activeSite l.1).get (Finset.mem_filter.mp l.2).2
          have hXq_card : X_q.card = Act.card := by
            rw [Finset.card_image_of_injective, Finset.card_attach]
            intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hget
            apply Subtype.ext
            refine hact_inj l₁ hl₁ l₂ hl₂ ?_
            have h1 := Option.some_get (Finset.mem_filter.mp hl₁).2
            have h2 := Option.some_get (Finset.mem_filter.mp hl₂).2
            rw [← h1, ← h2, hget]
          -- On `cell q`:
          -- (1) For `l ∈ Inact`: `pertTreeVal (tr l) (k + 1) ω ≤ pertTreeVal (tr l) k ω`!
          have hinact_le : ∀ ω ∈ cell q, ∀ l ∈ Inact,
              pertTreeVal (tr l) (k + 1) ω ≤ pertTreeVal (tr l) k ω := by
            intro ω hω l hl
            have hnotAct : ¬ (activeSite l).isSome := (Finset.mem_filter.mp hl).2
            have hlω := Set.mem_iInter.mp hω l
            cases hql : q l with
            | none =>
              rw [hql] at hlω
              have hgt : (k : ℝ) < (tr l).startTime ω := by
                rw [htr_leaf l]; simp only [ConstraintTree.startTime]; exact lt_of_not_ge hlω
              have hle1 := pertTreeVal_le_one_of_start_gt (tr l) (hval l) k ω hgt
              have heq1 : pertTreeVal (tr l) k ω = 1 := by
                rw [htr_leaf l]; simp [pertTreeVal, hlω]
              rw [heq1]; exact hle1
            | some r =>
              rcases r with ⟨⟨a, v⟩, _⟩
              rw [hql] at hlω
              have hσk : (Pr l).σ ω ≤ (k : ℝ) := hlω.2
              have hσk1 : (Pr l).σ ω ≤ ((k + 1 : ℕ) : ℝ) := le_trans hσk (by push_cast; linarith)
              rw [htr_leaf l]
              simp only [pertTreeVal, hσk, hσk1, ite_true, hlω.1.1, hlω.1.2]
              cases a with
              | killer => simp [pertLeafVal]
              | dummy => simp [pertLeafVal]
              | stepErr =>
                simp only [pertLeafVal]
                cases hd : decodeGridRect 1 v with
                | none => rfl
                | some p =>
                  rcases p with ⟨x, m, n⟩
                  by_cases hnm : n = m + 1
                  · subst hnm
                    have hmk : m ≠ k := by
                      intro hEq; subst hEq
                      simp [activeSite, hql, hd] at hnotAct
                    have hiff : k + 1 ≤ m ↔ k ≤ m := by omega
                    simp [hiff]
                  · simp [hnm]
          -- (2) For `l ∈ Act`: exact formulas for `k + 1` and `k`!
          have hact_vals : ∀ ω ∈ cell q, ∀ l (hl : l ∈ Act),
              pertTreeVal (tr l) (k + 1) ω =
                (1 / c l ω) * (if pertStepErrAt Tr (discContHist (H.η ω))
                  ((activeSite l).get (Finset.mem_filter.mp hl).2) k then 1 else 0) ∧
              pertTreeVal (tr l) k ω = ENNReal.ofReal ε / c l ω := by
            intro ω hω l hl
            have hsome : (activeSite l).isSome := (Finset.mem_filter.mp hl).2
            have hlω := Set.mem_iInter.mp hω l
            cases hql : q l with
            | none => simp [activeSite, hql] at hsome
            | some r =>
              rcases r with ⟨⟨a, v⟩, _⟩
              cases a with
              | killer => simp [activeSite, hql] at hsome
              | dummy => simp [activeSite, hql] at hsome
              | stepErr =>
                cases hd : decodeGridRect 1 v with
                | none => simp [activeSite, hql, hd] at hsome
                | some p =>
                  rcases p with ⟨x, m, n⟩
                  have hmn : m = k ∧ n = k + 1 := by
                    by_contra hnot; simp [activeSite, hql, hd, hnot] at hsome
                  rcases hmn with ⟨rfl, rfl⟩
                  rw [hql] at hlω
                  have hσk : (Pr l).σ ω ≤ (k : ℝ) := hlω.2
                  have hσk1 : (Pr l).σ ω ≤ ((k + 1 : ℕ) : ℝ) := le_trans hσk (by push_cast; linarith)
                  have hget_x : (activeSite l).get hsome = x := by
                    have h1 : activeSite l = some x := by simp [activeSite, hql, hd]
                    exact Option.some.inj ((Option.some_get hsome).symm.trans h1)
                  rw [htr_leaf l, hget_x]
                  simp only [pertTreeVal, hσk, hσk1, ite_true, hlω.1.1, hlω.1.2, pertLeafVal, hd,
                    le_refl, show ¬ (k + 1 ≤ k) by omega, ite_false]
                  constructor
                  · by_cases herr : pertStepErrAt Tr (discContHist (H.η ω)) x k
                    · simp [herr]
                    · simp [herr]
                  · rfl
          -- Construct `H.pastSigma k`-measurable weight `Z_q` absorbing `cell q`, `Z`, `Inact`, and `∏ Act (1 / c l)`.
          let Z_q : H.Ω → ℝ≥0∞ := (cell q).indicator (fun ω =>
            Z ω * (∏ l ∈ Inact, pertTreeVal (tr l) k ω) *
              (∏ l ∈ Act, (1 / ({ ω' | (Pr l).σ ω' ≤ (k : ℝ) }.indicator (c l) ω))))
          have hZq_meas : @Measurable H.Ω ℝ≥0∞ (H.pastSigma k) _ Z_q := by
            let _ : MeasurableSpace H.Ω := H.pastSigma k
            refine Measurable.indicator ?_ (hcell_meas q)
            refine (hZ.mul (Finset.measurable_prod Inact fun l _ =>
              pertTreeVal_measurable hMeas (tr l) (hval l) k)).mul ?_
            refine Finset.measurable_prod Act fun l _ => measurable_const.div ?_
            have hc_m := (htr_leaf l ▸ hval l).1
            exact hfl_k ▸ measurable_indicator_stoppedSigma (Pr l).hσ hc_m
          -- Pointwise upper bound on the LHS integrand by `Z_q * indicator(⋂_{x ∈ X_q} err_x)`.
          have hlhs_le : ∀ ω,
              (cell q).indicator (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω') ω ≤
              Z_q ω * (⋂ x ∈ X_q, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k }).indicator
                (fun _ => (1 : ℝ≥0∞)) ω := by
            intro ω
            by_cases hω : ω ∈ cell q
            · simp only [Set.indicator_of_mem hω, Z_q]
              have hpart : (∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω) =
                  (∏ l ∈ Inact, pertTreeVal (tr l) (k + 1) ω) *
                  (∏ l ∈ Act, pertTreeVal (tr l) (k + 1) ω) := by
                rw [mul_comm]
                exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
                  (fun l : Fin L => (activeSite l).isSome)
                  (fun l => pertTreeVal (tr l) (k + 1) ω)).symm
              rw [hpart]
              have h1 : (∏ l ∈ Inact, pertTreeVal (tr l) (k + 1) ω) ≤
                  ∏ l ∈ Inact, pertTreeVal (tr l) k ω :=
                Finset.prod_le_prod fun l hl => hinact_le ω hω l hl
              have hact_c : ∀ l ∈ Act,
                  ({ ω' | (Pr l).σ ω' ≤ (k : ℝ) }.indicator (c l) ω) = c l ω := by
                intro l hl
                have hsome := (Finset.mem_filter.mp hl).2
                have hlω := Set.mem_iInter.mp hω l
                cases hql : q l with
                | none => simp [activeSite, hql] at hsome
                | some r =>
                  rw [hql] at hlω
                  exact Set.indicator_of_mem (s := { ω' | (Pr l).σ ω' ≤ (k : ℝ) }) hlω.2 (c l)
              have h2 : (∏ l ∈ Act, pertTreeVal (tr l) (k + 1) ω) =
                  (∏ l ∈ Act, (1 / ({ ω' | (Pr l).σ ω' ≤ (k : ℝ) }.indicator (c l) ω))) *
                  (⋂ x ∈ X_q, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k }).indicator
                    (fun _ => (1 : ℝ≥0∞)) ω := by
                by_cases hall : ∀ x ∈ X_q, pertStepErrAt Tr (discContHist (H.η ω)) x k
                · have hmem : ω ∈ ⋂ x ∈ X_q, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k } :=
                    Set.mem_iInter₂.mpr hall
                  rw [Set.indicator_of_mem hmem, mul_one]
                  refine Finset.prod_congr rfl fun l hl => ?_
                  rw [(hact_vals ω hω l hl).1, hact_c l hl]
                  have hxmem : (activeSite l).get (Finset.mem_filter.mp hl).2 ∈ X_q :=
                    Finset.mem_image.mpr ⟨⟨l, hl⟩, Finset.mem_attach _ _, rfl⟩
                  simp [hall _ hxmem]
                · have hnot : ω ∉ ⋂ x ∈ X_q, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k } := by
                    intro hmem; exact hall fun x hx => Set.mem_iInter₂.mp hmem x hx
                  rw [Set.indicator_of_notMem hnot, mul_zero]
                  push_neg at hall
                  rcases hall with ⟨x, hxX, hnoerr⟩
                  rcases Finset.mem_image.mp hxX with ⟨⟨l, hl⟩, _, rfl⟩
                  refine Finset.prod_eq_zero hl ?_
                  rw [(hact_vals ω hω l hl).1]
                  simp [hnoerr]
              rw [h2, ← mul_assoc, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 bot_le) bot_le) bot_le
            · simp [Set.indicator_of_notMem hω, Z_q]
          -- Pointwise equality on the RHS integrand!
          have hrhs_eq : ∀ ω, Z_q ω * (ENNReal.ofReal ε) ^ X_q.card =
              (cell q).indicator (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) k ω') ω := by
            intro ω
            by_cases hω : ω ∈ cell q
            · simp only [Set.indicator_of_mem hω, Z_q, hXq_card]
              have hpart : (∏ l : Fin L, pertTreeVal (tr l) k ω) =
                  (∏ l ∈ Inact, pertTreeVal (tr l) k ω) *
                  (∏ l ∈ Act, pertTreeVal (tr l) k ω) := by
                rw [mul_comm]
                exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
                  (fun l : Fin L => (activeSite l).isSome)
                  (fun l => pertTreeVal (tr l) k ω)).symm
              rw [hpart]
              have hact_prod : (∏ l ∈ Act, (1 / ({ ω' | (Pr l).σ ω' ≤ (k : ℝ) }.indicator (c l) ω))) *
                  (ENNReal.ofReal ε) ^ Act.card =
                  ∏ l ∈ Act, pertTreeVal (tr l) k ω := by
                have hpow : (ENNReal.ofReal ε) ^ Act.card = ∏ _l ∈ Act, ENNReal.ofReal ε := by
                  rw [Finset.prod_const]
                rw [hpow, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun l hl => ?_
                have hsome := (Finset.mem_filter.mp hl).2
                have hlω := Set.mem_iInter.mp hω l
                have hσk : (Pr l).σ ω ≤ (k : ℝ) := by
                  cases hql : q l with
                  | none => simp [activeSite, hql] at hsome
                  | some r => rw [hql] at hlω; exact hlω.2
                rw [Set.indicator_of_mem (s := { ω' | (Pr l).σ ω' ≤ (k : ℝ) }) hσk (c l),
                  (hact_vals ω hω l hl).2, div_eq_mul_inv, one_div, mul_comm]
              rw [mul_assoc (Z ω * ∏ l ∈ Inact, pertTreeVal (tr l) k ω), hact_prod, mul_assoc]
            · simp [Set.indicator_of_notMem hω, Z_q]
          calc ∫⁻ ω, (cell q).indicator (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω') ω ∂H.μ
              ≤ ∫⁻ ω, Z_q ω * (⋂ x ∈ X_q, { ω' | pertStepErrAt Tr (discContHist (H.η ω')) x k }).indicator
                  (fun _ => (1 : ℝ≥0∞)) ω ∂H.μ := lintegral_mono hlhs_le
            _ ≤ ∫⁻ ω, Z_q ω * (ENNReal.ofReal ε) ^ X_q.card ∂H.μ :=
                pertCA_step_mul_err_lintegral_le hε0 hMeas hPert k X_q Z_q hZq_meas
            _ = ∫⁻ ω, (cell q).indicator (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) k ω') ω ∂H.μ :=
                by simp_rw [hrhs_eq]
        · have hemp : cell q = ∅ := Set.not_nonempty_iff_eq_empty.mp hqne
          simp [hemp]
      -- Sum `hper_q` over countable `q : QType` via `lintegral_tsum`!
      have hmeas_q : ∀ (t : ℕ) (q : QType), Measurable ((cell q).indicator
          (fun ω => Z ω * ∏ l : Fin L, pertTreeVal (tr l) t ω)) := fun t q =>
        ((hZ.mono (pastSigma_le_ambient hMeas k) le_rfl).mul
          (Finset.measurable_prod Finset.univ fun l _ =>
            (pertTreeVal_measurable hMeas (tr l) (hval l) t).mono
              (pastSigma_le_ambient hMeas t) le_rfl)).indicator (hcell_amb q)
      calc ∫⁻ ω, Z ω * ∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω ∂H.μ
          = ∫⁻ ω, ∑' q : QType, (cell q).indicator
              (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω') ω ∂H.μ := by
            congr 1; funext ω; exact htsum_eq _ ω
        _ = ∑' q : QType, ∫⁻ ω, (cell q).indicator
              (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) (k + 1) ω') ω ∂H.μ :=
            lintegral_tsum fun q => (hmeas_q (k + 1) q).aemeasurable
        _ ≤ ∑' q : QType, ∫⁻ ω, (cell q).indicator
              (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) k ω') ω ∂H.μ :=
            ENNReal.tsum_le_tsum hper_q
        _ = ∫⁻ ω, ∑' q : QType, (cell q).indicator
              (fun ω' => Z ω' * ∏ l : Fin L, pertTreeVal (tr l) k ω') ω ∂H.μ :=
            (lintegral_tsum fun q => (hmeas_q k q).aemeasurable).symm
        _ = ∫⁻ ω, Z ω * ∏ l : Fin L, pertTreeVal (tr l) k ω ∂H.μ := by
            congr 1; funext ω; exact (htsum_eq _ ω).symm

/-- **Discrete-Time Perturbed-CA Strong Trajectory (`Site 0`):**
Every measurable `Sec02.IsPerturbedCATrajectory Tr ε H` (`0 ≤ ε ≤ 1`, finite state space `S`)
is a strong trajectory of `pertCADiscMedium Tr ε hε0 hε1`! -/
theorem pertCADisc_isStrongTrajectory {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : RandomDiscreteHistory 0 S} (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    (pertCADiscMedium Tr ε hε0 hε1).IsStrongTrajectory (discFilteredHistory H hMeas) := by
  intro J u hu hJu L tr hval hdisj E hE
  let k₀ : ℕ := Nat.ceil u
  have hu_le : u ≤ (k₀ : ℝ) := Nat.le_ceil u
  have hE_k0 : @MeasurableSet H.Ω (H.pastSigma k₀) E := by
    have hle_m : (discFilteredHistory H hMeas).ℱ.strictPast u ≤
        (discFilteredHistory H hMeas).ℱ.sigma (k₀ : ℝ) :=
      iSup_le fun s => (discFilteredHistory H hMeas).ℱ.mono (le_trans (le_of_lt s.2) hu_le)
    simpa [discFilteredHistory, discFiltration] using hle_m E hE
  have hE_amb : MeasurableSet E := pastSigma_le_ambient hMeas k₀ E hE_k0
  have hstep_all : ∀ d : ℕ,
      ∫⁻ ω in E, (∏ l, pertTreeVal (tr l) (k₀ + d) ω) ∂H.μ ≤ H.μ E := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      calc ∫⁻ ω in E, (∏ l, pertTreeVal (tr l) k₀ ω) ∂H.μ
          ≤ ∫⁻ _ in E, (1 : ℝ≥0∞) ∂H.μ := by
            refine lintegral_mono fun ω => Finset.prod_le_one fun l _ => ?_
            refine pertTreeVal_le_one_of_lowerBound (tr l) (hval l) k₀ ω u ?_ ?_
            · intro t ht
              cases htl : tr l with
              | leaf Pr c =>
                rw [htl, ConstraintTree.envelope] at ht
                exact hJu t (Pr.time_subset ω t ht).1
              | branch σ hσ env mb w kb sub =>
                rw [htl, ConstraintTree.envelope] at ht
                exact hJu t ((htl ▸ hval l).2.1 ω t ht).1
            · intro m hm; exact Nat.ceil_le.mpr hm
        _ = H.μ E := by rw [setLIntegral_const, one_mul]
    | succ d ih =>
      have hE_kd : @MeasurableSet H.Ω (H.pastSigma (k₀ + d)) E :=
        H.pastSigma_mono (Nat.le_add_right k₀ d) E hE_k0
      let Z : H.Ω → ℝ≥0∞ := E.indicator (fun _ => 1)
      have hZ : @Measurable H.Ω ℝ≥0∞ (H.pastSigma (k₀ + d)) _ Z := by
        let _ : MeasurableSpace H.Ω := H.pastSigma (k₀ + d)
        exact measurable_const.indicator hE_kd
      have hrewrite : ∀ n, ∫⁻ ω in E, (∏ l, pertTreeVal (tr l) n ω) ∂H.μ =
          ∫⁻ ω, Z ω * ∏ l, pertTreeVal (tr l) n ω ∂H.μ := fun n => by
        rw [← lintegral_indicator hE_amb]
        congr 1; funext ω; by_cases h : ω ∈ E <;> simp [Z, h]
      rw [hrewrite (k₀ + (d + 1)), show k₀ + (d + 1) = (k₀ + d) + 1 by omega]
      calc ∫⁻ ω, Z ω * ∏ l, pertTreeVal (tr l) ((k₀ + d) + 1) ω ∂H.μ
          ≤ ∫⁻ ω, Z ω * ∏ l, pertTreeVal (tr l) (k₀ + d) ω ∂H.μ :=
            pertTreeVal_step_le_aux hMeas hPert (k₀ + d) (∑ l, (tr l).size) tr le_rfl hval hdisj Z hZ
        _ = ∫⁻ ω in E, (∏ l, pertTreeVal (tr l) (k₀ + d) ω) ∂H.μ := (hrewrite (k₀ + d)).symm
        _ ≤ H.μ E := ih
  have hmeas_d : ∀ d, Measurable (fun ω => ∏ l, pertTreeVal (tr l) (k₀ + d) ω) := fun d =>
    Finset.measurable_prod Finset.univ fun l _ =>
      (pertTreeVal_measurable hMeas (tr l) (hval l) (k₀ + d)).mono
        (pastSigma_le_ambient hMeas (k₀ + d)) le_rfl
  have hlim_eq : ∀ ω, (∏ l, (tr l).eval ω) =
      Filter.liminf (fun d => ∏ l, pertTreeVal (tr l) (k₀ + d) ω) Filter.atTop := by
    intro ω
    choose Kl hKl using fun l => pertTreeVal_eventually_eq_eval (tr l) ω
    let K : ℕ := Finset.univ.sup Kl
    have hev : ∀ᶠ d in Filter.atTop,
        (∏ l, (tr l).eval ω) = ∏ l, pertTreeVal (tr l) (k₀ + d) ω := by
      refine Filter.eventually_atTop.mpr ⟨K, fun d hd => Finset.prod_congr rfl fun l _ => ?_⟩
      have hle : Kl l ≤ K := Finset.le_sup (f := Kl) (Finset.mem_univ l)
      exact (hKl l (k₀ + d) (by omega)).symm
    exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' hev)).symm
  calc ∫⁻ ω in E, (∏ l, (tr l).eval ω) ∂H.μ
      = ∫⁻ ω in E, Filter.liminf (fun d => ∏ l, pertTreeVal (tr l) (k₀ + d) ω) Filter.atTop ∂H.μ := by
        simp_rw [hlim_eq]
    _ ≤ Filter.liminf (fun d => ∫⁻ ω in E, (∏ l, pertTreeVal (tr l) (k₀ + d) ω) ∂H.μ) Filter.atTop :=
        lintegral_liminf_le hmeas_d
    _ ≤ H.μ E := by
        refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
        exact le_trans (hN N le_rfl) (hstep_all N)

/-- **Discrete-Time Perturbed-CA Strong Trajectory on Any Space (`Site N`, `N = 0` or `N ≠ 0`):**
Periods-lifts `H : RandomDiscreteHistory N S` to `Site 0` on the SAME probability space (`π = id`),
producing `(pertCADiscMedium Tr ε hε0 hε1).EventsMeasurable FH ∧ .IsStrongTrajectory FH`! -/
theorem pertCADisc_fin_isStrongTrajectory {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : RandomDiscreteHistory N S} (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    let hMeas0 := liftRandomDiscreteHistory_isMeasurable N hMeas
    let FH := discFilteredHistory (liftRandomDiscreteHistory N H) hMeas0
    (∀ E : Set H.Ω, FH.H.μ (id ⁻¹' E) = H.μ E) ∧
    (pertCADiscMedium Tr ε hε0 hε1).EventsMeasurable FH ∧
    (pertCADiscMedium Tr ε hε0 hε1).IsStrongTrajectory FH := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · exact pertCADiscMedium_eventsMeasurable Tr hε0 hε1 (liftRandomDiscreteHistory_isMeasurable N hMeas)
  · exact pertCADisc_isStrongTrajectory hε0 hε1 (liftRandomDiscreteHistory_isMeasurable N hMeas)
      (liftRandomDiscreteHistory_isPerturbedCATrajectory N hPert)

/-- **Disjoint-Rectangle 3-Cause Product Bound for Discrete-Time Perturbed CA (for `Lemma 21.14`):**
Direct instantiation of `Sec10Base.isStrongTrajectory_prob_iInter_three_causes_le` for any
measurable `IsPerturbedCATrajectory Tr ε H` on `Site N` (`N = 0` or `N ≠ 0`). -/
theorem pertCADisc_three_causes_bound {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Tr : DetTr S} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : RandomDiscreteHistory N S} (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H)
    {u : ℝ} (hu0 : 0 ≤ u) {L : ℕ}
    (W : Fin L → SpaceTimeRect)
    (hW_disj : Pairwise fun l₁ l₂ => Disjoint (W l₁).toSet (W l₂).toSet)
    (hW_time : ∀ l t, t ∈ (W l).timeProj → u ≤ t)
    (m : Fin 3 → Fin L → ℕ)
    (k : ∀ (a : Fin 3) (l : Fin L), Fin (m a l) → ℕ)
    (α : ∀ (a : Fin 3) (l : Fin L) (c : Fin (m a l)), Fin (k a l c) → PertCACond)
    (V : ∀ (a : Fin 3) (l : Fin L) (c : Fin (m a l)), Fin (k a l c) → SpaceTimeRect)
    (hV_sub : ∀ a l c r, (V a l c r).toSet ⊆ (W l).toSet)
    (hV_disj : ∀ a l c, Pairwise fun r₁ r₂ => Disjoint (V a l c r₁).toSet (V a l c r₂).toSet)
    (F : Fin 3 → Fin L → Set H.Ω)
    (hF_cov : ∀ a l ω, ω ∈ F a l →
      ∃ c : Fin (m a l), ∀ r : Fin (k a l c),
        (pertCADiscMedium Tr ε hε0 hε1).g (α a l c r) (V a l c r)
          (discContHist (liftDiscreteHistory N (H.η ω))))
    (p_bd : Fin 3 → Fin L → ℝ)
    (hp_bd : ∀ a l, (∑ c : Fin (m a l), ∏ r : Fin (k a l c),
      (pertCADiscMedium Tr ε hε0 hε1).b (α a l c r)) ≤ p_bd a l)
    {E : Set H.Ω}
    (hE : @MeasurableSet H.Ω
      ((discFilteredHistory (liftRandomDiscreteHistory N H)
        (liftRandomDiscreteHistory_isMeasurable N hMeas)).ℱ.strictPast u) E) :
    (H.μ (E ∩ ⋂ l : Fin L, (F 0 l ∪ F 1 l ∪ F 2 l))).toReal ≤
      (H.μ E).toReal * ∏ l : Fin L, (p_bd 0 l + p_bd 1 l + p_bd 2 l) := by
  have ⟨_, hEM, hST⟩ := pertCADisc_fin_isStrongTrajectory hε0 hε1 hMeas hPert
  exact isStrongTrajectory_prob_iInter_three_causes_le hEM hST hu0 W hW_disj hW_time
    m k α V hV_sub hV_disj F hF_cov p_bd hp_bd hE

/-! #### Base-Level `BaseRobustState D` Pushforward (`pertCABaseMedium` on `discToBaseRandomHistory`) -/

/-- Filtered version of `discToBaseRandomHistory Tr H` sharing the discrete filtration
`discFiltration H hMeas`. -/
noncomputable def discToBaseFilteredHistory {D : Type} (Tr : DetTr (DetRandState D))
    (H : RandomDiscreteHistory 0 (DetRandState D))
    (hMeas : IsMeasurableDiscreteHistory H) : FilteredHistory (BaseRobustState D) where
  H := discToBaseRandomHistory Tr H
  ℱ := discFiltration H hMeas

/-- Base-level `ConstraintMedium (BaseRobustState D)` whose `.stepErr` condition directly tests
`η(x, k + 1) ∈ (baseRobustSpec Tr).bad` on single-site step rectangles `{x} × (k, k + 1]`,
with probability bound `b .stepErr = ε`. -/
noncomputable def pertCABaseMedium {D : Type} (Tr : DetTr (DetRandState D))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ConstraintMedium (BaseRobustState D) where
  CondType := PertCACond
  killer := .killer
  dummy := .dummy
  g a V η :=
    match a with
    | .killer => False
    | .dummy => True
    | .stepErr =>
      ∃ (x : ℤ) (k : ℕ), IsGridSiteRect 1 V x k (k + 1) ∧
        η x (((k + 1 : ℕ) : ℝ) * 1) ∈ (baseRobustSpec Tr).bad
  b a :=
    match a with
    | .killer => 0
    | .dummy => 1
    | .stepErr => ε
  b_nonneg a := by cases a <;> simp [hε0]
  b_le_one a := by cases a <;> simp [hε1]
  g_killer _ _ := id
  b_killer := rfl
  g_dummy _ _ := trivial
  b_dummy := rfl
  g_empty a V η hne hempty := by
    cases a with
    | killer => exact id
    | dummy => exact absurd rfl hne
    | stepErr =>
      rintro ⟨x, k, hV, _⟩
      have hmem : (x, (((k + 1 : ℕ) : ℝ) * 1)) ∈ V.toSet := by
        rw [hV.1, SpaceTimeRect.mem_siteRect_iff]
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        exact ⟨rfl, by linarith, le_rfl⟩
      rw [hempty] at hmem
      exact hmem

theorem pertCABaseMedium_eventsMeasurable {D : Type} [Fintype D] [DecidableEq D]
    (Tr : DetTr (DetRandState D)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : RandomDiscreteHistory 0 (DetRandState D)} (hMeas : IsMeasurableDiscreteHistory H) :
    (pertCABaseMedium Tr ε hε0 hε1).EventsMeasurable (discToBaseFilteredHistory Tr H hMeas) := by
  intro a V
  cases a with
  | killer => exact MeasurableSet.empty
  | dummy => exact MeasurableSet.univ
  | stepErr =>
    by_cases hex : ∃ (x : ℤ) (k : ℕ), IsGridSiteRect 1 V x k (k + 1)
    · rcases hex with ⟨x, k, hV⟩
      have heq : { ω | (pertCABaseMedium Tr ε hε0 hε1).g .stepErr V
          (discToBaseHistory Tr (H.η ω)) } = { ω | discStepErr Tr (H.η ω) x (k + 1) } := by
        ext ω
        constructor
        · rintro ⟨x', k', hV', hbad⟩
          have ⟨hx, hk, _⟩ := IsGridSiteRect.unique one_pos hV' hV
          rw [hx, hk] at hbad
          have hnn : ¬ ((((k + 1 : ℕ) : ℝ) * 1) < 0) := by positivity
          have hfl : Nat.floor (((k + 1 : ℕ) : ℝ) * 1) = k + 1 := by simp
          by_contra hno
          simp [discToBaseHistory, hnn, hfl, hno, baseRobustSpec, BaseRobustState.isBad] at hbad
        · intro herr
          refine ⟨x, k, hV, ?_⟩
          have hnn : ¬ ((((k + 1 : ℕ) : ℝ) * 1) < 0) := by positivity
          have hfl : Nat.floor (((k + 1 : ℕ) : ℝ) * 1) = k + 1 := by simp
          simp [discToBaseHistory, hnn, hfl, herr, baseRobustSpec, BaseRobustState.isBad]
      change MeasurableSet { ω | (pertCABaseMedium Tr ε hε0 hε1).g .stepErr V
          (discToBaseHistory Tr (H.η ω)) }
      rw [heq]
      exact pastSigma_le_ambient hMeas (k + 1) _ (measurableSet_pastSigma_discStepErr Tr H x (k + 1))
    · have heq : { ω | (pertCABaseMedium Tr ε hε0 hε1).g .stepErr V
          (discToBaseHistory Tr (H.η ω)) } = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, k, hV, _⟩; exact hex ⟨x, k, hV⟩
      change MeasurableSet { ω | (pertCABaseMedium Tr ε hε0 hε1).g .stepErr V
          (discToBaseHistory Tr (H.η ω)) }
      rw [heq]; exact MeasurableSet.empty

/-- Helper: transport `ConstraintProcess` and `ConstraintTree` between two `FilteredHistory`s on the
EXACT SAME probability space and filtration (`FH₁.H.Ω = FH₂.H.Ω`, `FH₁.H.μ = FH₂.H.μ`, `FH₁.ℱ = FH₂.ℱ`)
along a condition-implication map `f : M₂.CondType → M₁.CondType`. -/
private def transportProcessSameSpace {S₁ S₂ : Type*}
    {M₁ : ConstraintMedium S₁} {M₂ : ConstraintMedium S₂}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration Ω} {η₁ : Ω → History 0 S₁} {η₂ : Ω → History 0 S₂} {J : Set ℝ}
    (f : M₂.CondType → M₁.CondType)
    (P : ConstraintProcess M₂ ⟨⟨Ω, μ, η₂⟩, ℱ⟩ J) :
    ConstraintProcess M₁ ⟨⟨Ω, μ, η₁⟩, ℱ⟩ J where
  σ := P.σ
  hσ := P.hσ
  σ_mem := P.σ_mem
  α := fun ω => f (P.α ω)
  V := P.V
  countable_range := by
    have hsub : Set.range (fun ω => (f (P.α ω), P.V ω)) ⊆
        (fun p : M₂.CondType × SpaceTimeRect => (f p.1, p.2)) '' Set.range (fun ω => (P.α ω, P.V ω)) := by
      rintro _ ⟨ω, rfl⟩; exact ⟨(P.α ω, P.V ω), ⟨ω, rfl⟩, rfl⟩
    exact (P.countable_range.image _).mono hsub
  measurable_pair a₁ v := by
    let S₂' : Set (M₂.CondType × SpaceTimeRect) :=
      { p ∈ Set.range (fun ω => (P.α ω, P.V ω)) | f p.1 = a₁ ∧ p.2 = v }
    have hS₂' : S₂'.Countable := P.countable_range.mono fun _ h => h.1
    have heq : { ω | f (P.α ω) = a₁ ∧ P.V ω = v } =
        ⋃ p ∈ S₂', { ω | P.α ω = p.1 ∧ P.V ω = p.2 } := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S₂', Set.mem_range]
      constructor
      · rintro ⟨hf, hv⟩; exact ⟨(P.α ω, P.V ω), ⟨⟨ω, rfl⟩, hf, hv⟩, rfl, rfl⟩
      · rintro ⟨⟨a₂, v₂⟩, ⟨_, hf, hv⟩, rfl, rfl⟩; exact ⟨hf, hv⟩
    rw [heq]
    exact MeasurableSet.biUnion (m := ℱ.stoppedSigma P.σ P.hσ) hS₂' (fun p _ => P.measurable_pair p.1 p.2)
  time_subset := P.time_subset

private def transportTreeSameSpace {S₁ S₂ : Type*}
    {M₁ : ConstraintMedium S₁} {M₂ : ConstraintMedium S₂}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration Ω} {η₁ : Ω → History 0 S₁} {η₂ : Ω → History 0 S₂} {J : Set ℝ}
    (f : M₂.CondType → M₁.CondType) :
    ConstraintTree M₂ ⟨⟨Ω, μ, η₂⟩, ℱ⟩ J → ConstraintTree M₁ ⟨⟨Ω, μ, η₁⟩, ℱ⟩ J
  | .leaf P c => .leaf (transportProcessSameSpace f P) c
  | .branch σ hσ env m w k sub =>
      .branch σ hσ env m w k fun i j => transportTreeSameSpace f (sub i j)

private theorem isStrongTrajectory_transportSameSpace {S₁ S₂ : Type*}
    {M₁ : ConstraintMedium S₁} {M₂ : ConstraintMedium S₂}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration Ω} {η₁ : Ω → History 0 S₁} {η₂ : Ω → History 0 S₂}
    (f : M₂.CondType → M₁.CondType)
    (hg : ∀ a V ω, M₂.g a V (η₂ ω) → M₁.g (f a) V (η₁ ω))
    (hb : ∀ a, M₁.b (f a) ≤ M₂.b a)
    (hST₁ : M₁.IsStrongTrajectory ⟨⟨Ω, μ, η₁⟩, ℱ⟩) :
    M₂.IsStrongTrajectory ⟨⟨Ω, μ, η₂⟩, ℱ⟩ := by
  have hstart : ∀ {J} (T : ConstraintTree M₂ ⟨⟨Ω, μ, η₂⟩, ℱ⟩ J),
      (transportTreeSameSpace (η₁ := η₁) f T).startTime = T.startTime := fun T => by
    cases T <;> rfl
  have henv : ∀ {J} (T : ConstraintTree M₂ ⟨⟨Ω, μ, η₂⟩, ℱ⟩ J),
      (transportTreeSameSpace (η₁ := η₁) f T).envelope = T.envelope := fun T => by
    cases T <;> rfl
  have hval : ∀ {J} (T : ConstraintTree M₂ ⟨⟨Ω, μ, η₂⟩, ℱ⟩ J),
      T.Valid → (transportTreeSameSpace (η₁ := η₁) f T).Valid := by
    intro J T
    induction T with
    | leaf P c =>
      rintro ⟨hc, hbc⟩
      refine ⟨hc, fun ω => le_trans ?_ (hbc ω)⟩
      exact ENNReal.ofReal_le_ofReal (hb (P.α ω))
    | branch σ hσ env m w k sub ih =>
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h1, h2, h3, h4, fun i j => ih i j (h5 i j), ?_, ?_, ?_⟩
      · intro i j ω; rw [hstart]; exact h6 i j ω
      · intro i j ω; rw [henv]; exact h7 i j ω
      · intro i ω j₁ j₂ hne; rw [henv, henv]; exact h8 i ω hne
  have heval : ∀ {J} (T : ConstraintTree M₂ ⟨⟨Ω, μ, η₂⟩, ℱ⟩ J) (ω : Ω),
      T.eval ω ≤ (transportTreeSameSpace (η₁ := η₁) f T).eval ω := by
    intro J T ω
    induction T with
    | leaf P c =>
      simp only [transportTreeSameSpace, ConstraintTree.eval, transportProcessSameSpace]
      refine ENNReal.div_le_div_right ?_ (c ω)
      by_cases h : M₂.g (P.α ω) (P.V ω) (η₂ ω)
      · simp [ConstraintMedium.gInd, h, hg _ _ ω h]
      · simp [ConstraintMedium.gInd, h]
    | branch σ hσ env m w k sub ih =>
      simp only [transportTreeSameSpace, ConstraintTree.eval]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun j _ => ih i j) bot_le
  intro J u hu hJu L T hT hdisj E hE
  have h1 : ∫⁻ ω in E, (∏ l : Fin L, (T l).eval ω) ∂μ ≤
      ∫⁻ ω in E, (∏ l : Fin L, (transportTreeSameSpace (η₁ := η₁) f (T l)).eval ω) ∂μ :=
    lintegral_mono fun ω => Finset.prod_le_prod fun l _ => heval (T l) ω
  refine h1.trans (hST₁ J u hu hJu (fun l => transportTreeSameSpace (η₁ := η₁) f (T l))
    (fun l => hval (T l) (hT l)) ?_ E hE)
  intro ω l₁ l₂ hne
  rw [henv, henv]
  exact hdisj ω hne

/-- **Base-Level Strong Trajectory from `IsPerturbedCATrajectory`:**
For any measurable `IsPerturbedCATrajectory Tr ε H` (`0 ≤ ε ≤ 1`), the base-level causal lift
`discToBaseFilteredHistory Tr H hMeas` is a strong trajectory of `pertCABaseMedium Tr ε hε0 hε1`! -/
theorem discToBase_isStrongTrajectory_of_perturbedCA {D : Type} [Fintype D] [DecidableEq D]
    {Tr : DetTr (DetRandState D)} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPert : IsPerturbedCATrajectory Tr ε H) :
    (pertCABaseMedium Tr ε hε0 hε1).EventsMeasurable (discToBaseFilteredHistory Tr H hMeas) ∧
    (pertCABaseMedium Tr ε hε0 hε1).IsStrongTrajectory (discToBaseFilteredHistory Tr H hMeas) := by
  refine ⟨pertCABaseMedium_eventsMeasurable Tr hε0 hε1 hMeas, ?_⟩
  refine isStrongTrajectory_transportSameSpace (M₁ := pertCADiscMedium Tr ε hε0 hε1)
    (M₂ := pertCABaseMedium Tr ε hε0 hε1) id ?_ (fun a => by cases a <;> exact le_rfl)
    (pertCADisc_isStrongTrajectory hε0 hε1 hMeas hPert)
  intro a V ω h
  cases a with
  | killer => exact h
  | dummy => trivial
  | stepErr =>
    rcases h with ⟨x, k, hV, hbad⟩
    refine ⟨x, k, hV, ?_⟩
    have hnn : ¬ ((((k + 1 : ℕ) : ℝ) * 1) < 0) := by positivity
    have hfl : Nat.floor (((k + 1 : ℕ) : ℝ) * 1) = k + 1 := by simp
    have herr : discStepErr Tr (H.η ω) x (k + 1) := by
      by_contra hno
      simp [discToBaseHistory, hnn, hfl, hno, baseRobustSpec, BaseRobustState.isBad] at hbad
    simp only [pertStepErrAt, discContHist_natCast_mul_one]
    intro heq
    exact herr.2 (by rw [Nat.add_sub_cancel]; exact congrArg DetRandState.det heq)

/-- **Base-Level Strong Trajectory from `IsPCATrajectory` + `(fairCoinMatrix Tr).IsTVPerturbation P ε`:**
For Theorem 3.1, every measurable `IsPCATrajectory P H` of an `ε`-TV perturbation `P` of
`fairCoinMatrix Tr` (`0 ≤ ε ≤ 1`) makes `discToBaseFilteredHistory Tr H hMeas` a strong trajectory
of the EXACT SAME `pertCABaseMedium Tr ε hε0 hε1`! -/
theorem discToBase_isStrongTrajectory_of_tvPerturbation {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] {Tr : DetTr (DetRandState D)} {P : TransitionMatrix (DetRandState D)}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hTV : (fairCoinMatrix Tr).IsTVPerturbation P ε)
    {H : RandomDiscreteHistory 0 (DetRandState D)}
    (hMeas : IsMeasurableDiscreteHistory H)
    (hPCA : IsPCATrajectory P H) :
    (pertCABaseMedium Tr ε hε0 hε1).EventsMeasurable (discToBaseFilteredHistory Tr H hMeas) ∧
    (pertCABaseMedium Tr ε hε0 hε1).IsStrongTrajectory (discToBaseFilteredHistory Tr H hMeas) := by
  classical
  refine ⟨pertCABaseMedium_eventsMeasurable Tr hε0 hε1 hMeas, ?_⟩
  let K_all : LocalSubsetFn (DetRandState D) := ⟨fun _ => Finset.univ⟩
  let K_detErr : LocalSubsetFn (DetRandState D) :=
    ⟨fun r => Finset.univ.filter fun s : DetRandState D => s.det ≠ (Tr r).det⟩
  have hSub : ∀ r, K_detErr.fn r ⊆ K_all.fn r := fun _ _ _ => Finset.mem_univ _
  let f : PertCACond → PCASubsetCond (DetRandState D)
    | .killer => .killer
    | .dummy => .dummy
    | .stepErr => .subsetHit K_all K_detErr hSub 0
  refine isStrongTrajectory_transportSameSpace (M₁ := pcaSubsetMedium P 1 1 one_pos)
    (M₂ := pertCABaseMedium Tr ε hε0 hε1) f ?_ ?_ (discPCA_isStrongTrajectory hMeas hPCA).2
  · intro a V ω h
    cases a with
    | killer => exact h
    | dummy => trivial
    | stepErr =>
      rcases h with ⟨x, k, hV, hbad⟩
      have hnn : ¬ ((((k + 1 : ℕ) : ℝ) * 1) < 0) := by positivity
      have hfl : Nat.floor (((k + 1 : ℕ) : ℝ) * 1) = k + 1 := by simp
      have herr : discStepErr Tr (H.η ω) x (k + 1) := by
        by_contra hno
        simp [discToBaseHistory, hnn, hfl, hno, baseRobustSpec, BaseRobustState.isBad] at hbad
      refine ⟨x, k, k + 1, hV, Nat.lt_succ_self k, ?_⟩
      have hprev : subsetHitStatus 1 1 K_all K_detErr (discContHist (H.η ω)) x k 0 k = none :=
        subsetHitStatus_of_le 1 1 K_all K_detErr _ x le_rfl
      have hcnt : hitCount 1 1 K_all (discContHist (H.η ω)) x k k = 0 :=
        hitCount_of_le 1 1 K_all _ x le_rfl
      have hhit1 : hitAt 1 1 K_all (discContHist (H.η ω)) x k := Finset.mem_univ _
      have hhit2 : hitAt 1 1 K_detErr (discContHist (H.η ω)) x k := by
        simp only [hitAt, K_detErr, Finset.mem_filter, Finset.mem_univ, true_and, nbhdAt,
          discContHist_natCast_mul_one, Int.cast_one]
        simpa [Nat.add_sub_cancel] using herr.2
      simp [subsetHitStatus, hprev, hcnt, hhit1, hhit2]
  · intro a
    cases a with
    | killer => exact le_rfl
    | dummy => exact le_rfl
    | stepErr =>
      change condMaxP P K_all K_detErr ≤ ε
      unfold condMaxP
      refine Finset.sup'_le _ _ fun r _ => ?_
      have hall1 : probSet P (K_all.fn r) r = 1 := by
        simp [probSet, K_all, P.sum_one]
      rw [hall1]
      simp only [lt_self_iff_false, not_false_eq_true, zero_lt_one, ite_true, div_one]
      exact tvPerturbation_detErr_le hTV r

end DiscretePerturbedCA

/-! ### Part 3: `c * ε` (`1 ≤ c`, Especially `c = 2`) Base-Level Rescaling Bridges (Gap 5) -/

section EpsRescaling

/-- **Scaled Finite-Space Super-Exponential Bound (`1 ≤ c_eps`):**
For ANY `p : Sec11.Params`, `1 ≤ C_fin`, and `1 ≤ c_eps`, absorbs `c_eps` into BOTH `h0Paper`
and `Gacs.h0` simultaneously via `c_new := √c_orig > 1` and `γ := 1 / √c_orig ∈ (0, 1)` for all
`N ≥ max N₀ 2` and `0 < ε ≤ ε₀`! -/
theorem finite_space_eps_bound_of_params_scaled (p : Params)
    {C_fin c_eps : ℝ} (hC : 1 ≤ C_fin) (hc_eps : 1 ≤ c_eps) :
    ∃ (c : ℝ) (N₀ : ℕ) (ε₀ : ℝ),
      1 < c ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ 2 ≤ N₀ ∧
      ∀ (N K : ℕ), N₀ ≤ N → 1 ≤ K → (N : ℝ) < 5 * p.B (K + 1) →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          C_fin * p.eps (c_eps * ε) K ≤ ε ^ h0Paper (N : ℝ) c ∧
          C_fin * p.eps (c_eps * ε) K ≤ ε ^ Gacs.h0 (N : ℝ) c ∧
          p.eps (c_eps * ε) K ≤ c_eps * ε := by
  obtain ⟨c_orig, N_orig, ε_orig, hc_orig, hε_orig_pos, hε_orig_lt, hfin_orig⟩ :=
    finite_space_eps_bound_of_params p hC
  have hc_orig_pos : 0 < c_orig := by linarith
  set c_new : ℝ := Real.sqrt c_orig
  have hc_new_gt1 : 1 < c_new := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one hc_orig
  have hc_new_pos : 0 < c_new := by linarith
  have hc_new_sq : c_new * c_new = c_orig := Real.mul_self_sqrt hc_orig_pos.le
  set γ : ℝ := 1 / c_new
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt1 : γ < 1 := (div_lt_one hc_new_pos).mpr hc_new_gt1
  have h1mγ_pos : 0 < 1 - γ := by linarith
  have hc_eps_pos : 0 < c_eps := by linarith
  set ε_pow : ℝ := (1 / c_eps) ^ (1 / (1 - γ))
  have hε_pow_pos : 0 < ε_pow := Real.rpow_pos_of_pos (by positivity) _
  have hε_pow_le1 : ε_pow ≤ 1 := Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hc_eps hc_eps_pos.le) (by positivity)
  set ε₀ : ℝ := min (ε_orig / c_eps) ε_pow
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hε_orig_pos hc_eps_pos) hε_pow_pos
  have hε₀_lt1 : ε₀ < 1 := by
    have hdiv_lt : ε_orig / c_eps < 1 := (div_lt_one hc_eps_pos).mpr (lt_of_lt_of_le hε_orig_lt hc_eps)
    exact lt_of_le_of_lt (min_le_left _ _) hdiv_lt
  refine ⟨c_new, max N_orig 2, ε₀, hc_new_gt1, hε₀_pos, hε₀_lt1, le_max_right _ _, ?_⟩
  intro N K hN hK hNB ε hε_pos hε_le
  have hN_orig : N_orig ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN : 2 ≤ N)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε_le hε₀_lt1
  have hε_le1 : ε ≤ 1 := hε_lt1.le
  have hcε_pos : 0 < c_eps * ε := mul_pos hc_eps_pos hε_pos
  have hcε_le_orig : c_eps * ε ≤ ε_orig := by
    have h1 : ε ≤ ε_orig / c_eps := le_trans hε_le (min_le_left _ _)
    exact (le_div_iff₀' hc_eps_pos).mp h1
  have hε_le_pow : ε ≤ ε_pow := le_trans hε_le (min_le_right _ _)
  -- Key rescaling inequality: `c_eps * ε ≤ ε ^ γ`!
  have hcε_le_rpow : c_eps * ε ≤ ε ^ γ := by
    have h1 : ε ^ (1 - γ) ≤ ε_pow ^ (1 - γ) :=
      Real.rpow_le_rpow hε_pos.le hε_le_pow h1mγ_pos.le
    have h2 : ε_pow ^ (1 - γ) = 1 / c_eps := by
      dsimp [ε_pow]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / c_eps)]
      have hmul : 1 / (1 - γ) * (1 - γ) = 1 := div_mul_cancel₀ 1 h1mγ_pos.ne'
      rw [hmul, Real.rpow_one]
    rw [h2] at h1
    have h3 : c_eps * ε ^ (1 - γ) ≤ 1 := by
      calc c_eps * ε ^ (1 - γ) ≤ c_eps * (1 / c_eps) := mul_le_mul_of_nonneg_left h1 hc_eps_pos.le
        _ = 1 := mul_one_div_cancel hc_eps_pos.ne'
    have hsplit : ε = ε ^ (1 - γ) * ε ^ γ := by
      rw [← Real.rpow_add hε_pos, sub_add_cancel, Real.rpow_one]
    calc c_eps * ε = (c_eps * ε ^ (1 - γ)) * ε ^ γ := by rw [hsplit]; ring
      _ ≤ 1 * ε ^ γ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hε_pos.le _)
      _ = ε ^ γ := one_mul _
  -- Exponent comparisons for `N ≥ 2` (`u = (log₂ N)^(1/2) ≥ 1`).
  set u : ℝ := (Real.logb 2 (N : ℝ)) ^ (1 / 2 : ℝ)
  have hlogN_ge1 : 1 ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN_ge2
  have hu_ge1 : 1 ≤ u := by
    dsimp [u]; conv_lhs => rw [← Real.one_rpow (1 / 2 : ℝ)]
    exact Real.rpow_le_rpow (by norm_num) hlogN_ge1 (by norm_num)
  have hu_nn : 0 ≤ u := by linarith
  have h0_eq : Gacs.h0 (N : ℝ) c_new = γ * Gacs.h0 (N : ℝ) c_orig := by
    simp only [Gacs.h0, γ, one_div]
    field_simp [hc_new_pos.ne']
    nlinarith [hc_new_sq]
  have h0P_le : h0Paper (N : ℝ) c_new ≤ γ * h0Paper (N : ℝ) c_orig := by
    simp only [h0Paper]
    have hc_new_rpow : c_new = c_orig ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow c_orig
    have hγ_rpow : γ = c_orig ^ (-(1 / 2 : ℝ)) := by
      rw [show γ = c_new⁻¹ from one_div c_new, hc_new_rpow, Real.rpow_neg hc_orig_pos.le]
    rw [hc_new_rpow, hγ_rpow, ← Real.rpow_mul hc_orig_pos.le, ← Real.rpow_add hc_orig_pos]
    exact Real.rpow_le_rpow_of_exponent_le hc_orig.le (by linarith)
  have hfb := (hfin_orig N K hN_orig hK hNB).2.2 (c_eps * ε) hcε_pos hcε_le_orig
  refine ⟨?_, ?_, hfb.2.2⟩
  · -- `C_fin * p.eps (c_eps * ε) K ≤ ε ^ h0Paper N c_new`
    have hH_nn : 0 ≤ h0Paper (N : ℝ) c_orig := Real.rpow_nonneg hc_orig_pos.le _
    calc C_fin * p.eps (c_eps * ε) K
        ≤ (c_eps * ε) ^ h0Paper (N : ℝ) c_orig := hfb.1
      _ ≤ (ε ^ γ) ^ h0Paper (N : ℝ) c_orig :=
          Real.rpow_le_rpow hcε_pos.le hcε_le_rpow hH_nn
      _ = ε ^ (γ * h0Paper (N : ℝ) c_orig) := (Real.rpow_mul hε_pos.le _ _).symm
      _ ≤ ε ^ h0Paper (N : ℝ) c_new :=
          Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 h0P_le
  · -- `C_fin * p.eps (c_eps * ε) K ≤ ε ^ Gacs.h0 N c_new`
    have hH_nn : 0 ≤ Gacs.h0 (N : ℝ) c_orig := mul_nonneg hc_orig_pos.le hu_nn
    calc C_fin * p.eps (c_eps * ε) K
        ≤ (c_eps * ε) ^ Gacs.h0 (N : ℝ) c_orig := hfb.2.1
      _ ≤ (ε ^ γ) ^ Gacs.h0 (N : ℝ) c_orig :=
          Real.rpow_le_rpow hcε_pos.le hcε_le_rpow hH_nn
      _ = ε ^ (γ * Gacs.h0 (N : ℝ) c_orig) := (Real.rpow_mul hε_pos.le _ _).symm
      _ = ε ^ Gacs.h0 (N : ℝ) c_new := by rw [← h0_eq]

/-- Local copy of `mkParamsShift2` matching `Sec21_SelfOrganization.lean`. -/
private noncomputable def mkParamsShift2' (R : ℝ) (hR : 960 ≤ R) : Params where
  R := R
  cDam := 2 * Sec10.cDam
  c₀ := R ^ 2 * Real.logb 2 (R ^ (6 : ℕ)) + 1
  shift := 2
  hR := by linarith
  hcDam := by linarith [Sec10.cDam_ge_one]
  hc₀ := by
    have hR1 : (1 : ℝ) ≤ R ^ (6 : ℕ) := one_le_pow₀ (by linarith)
    have hlog : 0 ≤ Real.logb 2 (R ^ (6 : ℕ)) := Real.logb_nonneg (by norm_num) hR1
    nlinarith [sq_nonneg R]

private theorem mkParamsShift2'_ready (R : ℝ) (hR : 960 ≤ R) :
    let p := mkParamsShift2' R hR
    960 ≤ p.R ∧ p.shift = 2 ∧ 2 * Sec10.cDam ≤ p.cDam ∧
    p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ := by
  dsimp only [mkParamsShift2']
  refine ⟨hR, rfl, le_rfl, ?_⟩
  have hU1 : (mkParamsShift2' R hR).U' 1 = R ^ (6 : ℕ) := by
    rw [(mkParamsShift2' R hR).U'_eq (le_refl 1)]
    dsimp only [mkParamsShift2']; norm_num
  change R ^ 2 * Real.logb 2 ((mkParamsShift2' R hR).U' 1) ≤ R ^ 2 * Real.logb 2 (R ^ (6 : ℕ)) + 1
  rw [hU1]; linarith

/-! #### Scaled `Lemma_11_7_*` Families (`c_eps ≥ 1`) → All Headline Theorems -/

/-- **Scaled `Lemma_11_7_SelfOrgFamily` (`c_eps ≥ 1`, e.g. `c_eps = 2` from `discBase_hasRestorationProperty`):**
Exact counterpart of `Sec21.Lemma_11_7_SelfOrgFamily` using `p.eps (c_eps * ε)` and
`p.eps'' (c_eps * ε)`. -/
structure ScaledLemma_11_7_SelfOrgFamily where
  c_eps : ℝ
  hc_eps : 1 ≤ c_eps
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_org : ℝ
  hC_org : 1 ≤ C_org
  C_last : ℝ
  hC_last : 1 ≤ C_last
  C_fin : ℝ
  hC_fin : 1 ≤ C_fin
  C_time : ℝ
  hC_time : 1 ≤ C_time
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap)
      (q : F.Value → BitString Cap) (ε_sim : ℝ),
      0 < ε_sim ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ ε_sim →
        ∀ (P : TransitionMatrix (BitString Cap)), P₀.IsTVPerturbation P ε →
        ∀ (s : F.Value) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPCATrajectory P H →
          (∀ ω y, H.η ω y 0 = q s) →
          ∀ (x : Site N) (t : ℕ),
            ∃ (n : ℕ) (Fk : ℕ → Set H.Ω) (B : Set H.Ω),
              1 ≤ n ∧
              { ω | F.proj (H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ ∧
              (∀ k ∈ Finset.Ico 1 n, (H.μ (Fk (k + 1) \ Fk k)).toReal ≤ C_td * p.eps'' (c_eps * ε) k) ∧
              (H.μ Bᶜ).toReal ≤ C_org * p.U' n * sigmaShift p.R n ∧
              (((t : ℝ) ≤ C_time * p.T_hi tHi₁ (n + 1) ∧
                (H.μ (B \ Fk n)).toReal ≤ C_last * (p.U' n) ^ 2 * p.eps (c_eps * ε) n) ∨
               (N ≠ 0 ∧ (N : ℝ) < 5 * p.B (n + 1) ∧
                (H.μ (B \ Fk n)).toReal ≤ C_fin * ((t : ℝ) + 1) * p.eps (c_eps * ε) n))

/-- **Theorem 3.1 (Large-`N` finite & infinite space) from `ScaledLemma_11_7_SelfOrgFamily`!** -/
theorem theorem_3_1_fin_large_of_scaled_lemma_11_7 (W : ScaledLemma_11_7_SelfOrgFamily) :
    Theorem_3_1_FinStmtLarge := by
  intro c₁ hc₁
  have hc_pos : 0 < W.c_eps := by linarith [W.hc_eps]
  obtain ⟨R_org, _, hU_sig⟩ :=
    U'_mul_sigmaShift_lt_exp_half (C_org := W.C_org) (by linarith [W.hC_org]) 2
  set C_log : ℝ := max (Real.log (W.C_time * W.tHi₁ + 1) + 7 + 2) 14
  obtain ⟨R, hR_ge, _⟩ :=
    exists_R_for_poly_decay_general (A := c₁ * (2 * C_log)) (by positivity)
      (max 960 (max W.R_min R_org))
  have hR_960 : 960 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge)
  have hR_min : W.R_min ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  have hR_org : R_org ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge))
  let p : Params := mkParamsShift2' R hR_960
  have hpR : p.R = R := rfl
  obtain ⟨hp960, hpShift, hpcDam, hpc0⟩ := mkParamsShift2'_ready R hR_960
  obtain ⟨Cap, P₀, F, q, ε_sim, hε_sim, hbuild⟩ := W.build p hp960 hR_min hpShift hpcDam hpc0
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps p
  obtain ⟨ε₂, hε₂_pos, _, hU2_eps⟩ := U'_sq_eps_le_C_mul_eps p
  obtain ⟨c₂, N₀, ε₃, hc₂, hε₃_pos, _, _, hfin_eps⟩ :=
    finite_space_eps_bound_of_params_scaled p W.hC_fin W.hc_eps
  set ε₀ : ℝ := min ε_sim (min (ε₁ / W.c_eps) (min (ε₂ / W.c_eps) ε₃))
  set C : ℝ := W.c_eps * (W.C_td * (4 * p.Q 1 * p.U' 1 + 1) + W.C_last * max 1 ((p.U' 1) ^ 2) + W.C_fin)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have := W.hC_td; have := W.hC_last; have := W.hC_fin
    have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le
    have : (0 : ℝ) ≤ max 1 ((p.U' 1) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  refine ⟨Cap, P₀, F, c₂, ε₀, C, N₀, q, hc₂,
    lt_min hε_sim (lt_min (div_pos hε₁_pos hc_pos) (lt_min (div_pos hε₂_pos hc_pos) hε₃_pos)), hC_nn, ?_⟩
  intro N hN ε hε_pos hε_le P hP s H hTraj hinit x t
  have hcε_pos : 0 < W.c_eps * ε := mul_pos hc_pos hε_pos
  have hε_s : ε ≤ ε_sim := le_trans hε_le (min_le_left _ _)
  have hcε_1 : W.c_eps * ε ≤ ε₁ :=
    (le_div_iff₀' hc_pos).mp (le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hcε_2 : W.c_eps * ε ≤ ε₂ :=
    (le_div_iff₀' hc_pos).mp
      (le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε_3 : ε ≤ ε₃ :=
    le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨n, Fk, B, hn, hsub, htd, horg, hbranch⟩ := hbuild N ε hε_pos hε_s P hP s H hTraj hinit x t
  have hmono : (H.μ { ω | F.proj (H.η ω x t) ≠ s }).toReal ≤ (H.μ (Fk 1)ᶜ).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have htel := telescope_selfOrg_bound H.μ hn Fk B
  have htd_sum : (∑ k ∈ Finset.Ico 1 n, (H.μ (Fk (k + 1) \ Fk k)).toReal) ≤
      W.c_eps * (W.C_td * (4 * p.Q 1 * p.U' 1 + 1)) * ε := by
    calc (∑ k ∈ Finset.Ico 1 n, (H.μ (Fk (k + 1) \ Fk k)).toReal)
        ≤ ∑ k ∈ Finset.Ico 1 n, W.C_td * p.eps'' (W.c_eps * ε) k := Finset.sum_le_sum htd
      _ = W.C_td * ∑ k ∈ Finset.Ico 1 n, p.eps'' (W.c_eps * ε) k := (Finset.mul_sum _ _ _).symm
      _ ≤ W.C_td * ((4 * p.Q 1 * p.U' 1 + 1) * (W.c_eps * ε)) :=
          mul_le_mul_of_nonneg_left ((hlin_all (W.c_eps * ε) hcε_pos hcε_1).2.2.2 n) (by linarith [W.hC_td])
      _ = W.c_eps * (W.C_td * (4 * p.Q 1 * p.U' 1 + 1)) * ε := by ring
  have horg_exp : (H.μ Bᶜ).toReal < Real.exp (-R * (n : ℝ) ^ 2 / 2) :=
    lt_of_le_of_lt horg (hU_sig p hR_org hpShift n hn)
  have hC_log_pos : 0 < C_log := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rcases hbranch with ⟨ht_le, hlast⟩ | ⟨hN0, hNB, hfin⟩
  · have hlog_t : Real.log ((t : ℝ) + 1) ≤ C_log * (n : ℝ) ^ 2 * Real.log R := by
      have h1 := log_time_le_quad_log_R p W.hC_time W.htHi₁ (Nat.cast_nonneg t) hn ht_le
      rw [hpR] at h1
      have hClog_ge : Real.log (W.C_time * W.tHi₁ + 1) + 7 + (p.shift : ℝ) ≤ C_log := by
        rw [hpShift]; push_cast; exact le_max_left _ _
      have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hClog_ge (mul_nonneg (sq_nonneg (n : ℝ)) hlogR_nn)
      linarith
    have hexp_t : Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ ((t : ℝ) + 1) ^ (-c₁) :=
      exp_neg_R_sq_le_pow_general (C_log := C_log) (by linarith) (Nat.cast_nonneg t) (by linarith)
        (by linarith) hlog_t
    have hlast_ε : (H.μ (B \ Fk n)).toReal ≤ W.c_eps * (W.C_last * max 1 ((p.U' 1) ^ 2)) * ε := by
      calc (H.μ (B \ Fk n)).toReal
          ≤ W.C_last * (p.U' n) ^ 2 * p.eps (W.c_eps * ε) n := hlast
        _ = W.C_last * ((p.U' n) ^ 2 * p.eps (W.c_eps * ε) n) := by ring
        _ ≤ W.C_last * (max 1 ((p.U' 1) ^ 2) * (W.c_eps * ε)) :=
            mul_le_mul_of_nonneg_left (hU2_eps (W.c_eps * ε) hcε_pos hcε_2 n hn) (by linarith [W.hC_last])
        _ = W.c_eps * (W.C_last * max 1 ((p.U' 1) ^ 2)) * ε := by ring
    have hfin_nn : 0 ≤ (t : ℝ) * finiteErrRate N ε c₂ := by
      unfold finiteErrRate; split_ifs
      · simp
      · exact mul_nonneg (Nat.cast_nonneg t) (Real.rpow_nonneg hε_pos.le _)
    have hNterm_nn : 0 ≤ (if N = 0 then (0 : ℝ) else (N : ℝ) ^ (-c₁)) := by
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hCfin_nn : 0 ≤ W.c_eps * W.C_fin * ε := by
      have := W.hC_fin; positivity
    dsimp [C] at *
    linarith
  · have hN_ge : N₀ ≤ N := hN.resolve_left hN0
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0 : 1 ≤ N)
    have hexp_N : Real.exp (-R * (n : ℝ) ^ 2 / 2) ≤ (N : ℝ) ^ (-c₁) := by
      have h5B : 5 * p.B (n + 1) ≤ R ^ (14 * n ^ 2) := by
        have h5 : (5 : ℝ) ≤ R ^ (2 : ℕ) := by nlinarith
        have hB := B_upper_bound p n
        rw [hpR, hpShift] at hB
        have hexp : 2 + (1 + 2) * (n + 1) ^ 2 ≤ 14 * n ^ 2 := by nlinarith
        calc 5 * p.B (n + 1)
            ≤ R ^ (2 : ℕ) * R ^ ((1 + 2) * (n + 1) ^ 2) :=
              mul_le_mul h5 hB (p.B_pos _).le (by positivity)
          _ = R ^ (2 + (1 + 2) * (n + 1) ^ 2) := (pow_add _ _ _).symm
          _ ≤ R ^ (14 * n ^ 2) := pow_le_pow_right₀ (by linarith) hexp
      have hlogN : Real.log (N : ℝ) ≤ C_log * (n : ℝ) ^ 2 * Real.log R := by
        have hlt := Real.log_le_log (by linarith) (le_trans hNB.le h5B)
        rw [Real.log_pow] at hlt; push_cast at hlt
        have h14 : (14 : ℝ) ≤ C_log := le_max_right _ _
        have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
        have hmul := mul_le_mul_of_nonneg_right h14 (mul_nonneg (sq_nonneg (n : ℝ)) hlogR_nn)
        linarith
      have hN1 : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
      rw [← hN1]
      exact exp_neg_R_sq_le_pow_general (C_log := C_log) (by linarith) (by linarith) (by linarith)
        (by linarith) (by rwa [hN1])
    have hfb := hfin_eps N n hN_ge hn hNB ε hε_pos hε_3
    have hfin_bound : (H.μ (B \ Fk n)).toReal ≤ W.c_eps * W.C_fin * ε + (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c₂ := by
      have h1 : W.C_fin * ((t : ℝ) + 1) * p.eps (W.c_eps * ε) n =
          W.C_fin * p.eps (W.c_eps * ε) n + (t : ℝ) * (W.C_fin * p.eps (W.c_eps * ε) n) := by ring
      have h2 : W.C_fin * p.eps (W.c_eps * ε) n ≤ W.c_eps * W.C_fin * ε := by
        have := mul_le_mul_of_nonneg_left hfb.2.2 (by linarith [W.hC_fin]); linarith
      have h3 : (t : ℝ) * (W.C_fin * p.eps (W.c_eps * ε) n) ≤ (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c₂ :=
        mul_le_mul_of_nonneg_left hfb.2.1 (Nat.cast_nonneg t)
      linarith
    have hlast_nn : 0 ≤ W.c_eps * (W.C_last * max 1 ((p.U' 1) ^ 2)) * ε := by
      have : (0 : ℝ) ≤ max 1 ((p.U' 1) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
      have := W.hC_last; positivity
    have ht_pow_nn : 0 ≤ ((t : ℝ) + 1) ^ (-c₁) := Real.rpow_nonneg (by positivity) _
    unfold finiteErrRate
    simp only [hN0, ↓reduceIte]
    dsimp [C] at *
    linarith

theorem theorem_3_1_inf_of_scaled_lemma_11_7 (W : ScaledLemma_11_7_SelfOrgFamily) :
    Theorem_3_1_InfStmt :=
  theorem_3_1_fin_large_implies_inf (theorem_3_1_fin_large_of_scaled_lemma_11_7 W)

/-- **Scaled `Lemma_11_7_StringStorage` (`c_eps ≥ 1`):**
Exact counterpart of `Sec21.Lemma_11_7_StringStorage` using `p.eps (c_eps * ε)` and
`p.eps'' (c_eps * ε)`. -/
structure ScaledLemma_11_7_StringStorage (Alph : Type) [Fintype Alph] [Nonempty Alph] where
  c_eps : ℝ
  hc_eps : 1 ≤ c_eps
  p : Params
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  Cap : ℕ
  Tr : DetTr (BitString Cap)
  readF : BitString Cap → Alph
  ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap)
  ε_sim : ℝ
  hε_sim : 0 < ε_sim
  infAmp : ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site 0 → Alph) (H : RandomDiscreteHistory 0 (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star 0 ρ y) →
      ∀ (x : Site 0) (t : ℕ),
        ∃ (A : AmplifierSystem) (ξ : ∀ k, ℤ → A.S k) (xSeq : ℕ → ℤ) (a : ∀ k, Fin (A.Q k))
          (H_cont : RandomHistory 0 (A.S 0)) (n : ℕ),
          (∀ k, A.eps k = p.eps (c_eps * ε) (k + 1)) ∧
          (∀ k, A.eps'' k = p.eps'' (c_eps * ε) (k + 1)) ∧
          (∀ k, (A.Φ k).encCfg (ξ (k + 1)) = ξ k) ∧
          (∀ k y, ξ k y ∉ (A.M k).vacant) ∧
          (∀ k, (A.M k).InitiallyStable (ξ k) (A.eps k) (2 * A.D k)) ∧
          (∀ k, xSeq k = xSeq (k + 1) + ((a k).1 : ℤ) * ((A.M k).B : ℤ)) ∧
          (∀ k, A.proj k (ξ k (xSeq k)) = A.proj k (A.ϕ_enc k (ξ (k + 1) (xSeq (k + 1))) (a k))) ∧
          (A.M 0).isTraj H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (t : ℝ) < A.D n ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (A.M 0).vacant ∨
                            A.proj 0 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ A.proj 0 (ξ 0 (xSeq 0)) }).toReal
  finAmp : ∀ (N : ℕ), N ≠ 0 → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star N ρ y) →
      ∀ (x : Site N) (t : ℕ),
        ∃ (L : ℕ) (A : FiniteAmplifierSystem N L)
          (ξ : ∀ k : Fin (L + 1), Config N (A.S k))
          (xSeq : Fin (L + 1) → Site N) (a : ∀ k : Fin L, Fin (A.Q k))
          (H_cont : RandomHistory N (A.S 0)),
          (N : ℝ) < 5 * p.B (L + 2) ∧
          A.epsTop = p.eps (c_eps * ε) (L + 1) ∧
          (∀ k : Fin L, A.eps'' k = p.eps'' (c_eps * ε) (k.1 + 1)) ∧
          1 ≤ A.D (Fin.last L) ∧
          (∀ k : Fin L, (A.Φ k).encCfg (ξ k.succ) = ξ k.castSucc) ∧
          (A.M (Fin.last L)).WindowStable (A.proj (Fin.last L)) (ξ (Fin.last L))
            A.epsTop (A.D (Fin.last L)) ∧
          (∀ k : Fin L, xSeq k.castSucc = xSeq k.succ + (((a k).1 * (A.M k.castSucc).B : ℕ) : Site N)) ∧
          (∀ k : Fin L, A.proj k.castSucc (ξ k.castSucc (xSeq k.castSucc)) =
            A.proj k.castSucc (A.ϕ_enc k (ξ k.succ (xSeq k.succ)) (a k))) ∧
          (A.M 0).isTraj H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (A.M 0).vacant ∨
                            A.proj 0 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ A.proj 0 (ξ 0 (xSeq 0)) }).toReal

/-- **Theorem 3.3 (Large-`N` finite & infinite space) from `ScaledLemma_11_7_StringStorage`!** -/
theorem theorem_3_3_fin_large_of_scaled_lemma_11_7
    (W : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], ScaledLemma_11_7_StringStorage Alph) :
    Theorem_3_3_FinStmtLarge := by
  intro Alph _ _
  let w := W Alph
  have hc_pos : 0 < w.c_eps := by linarith [w.hc_eps]
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps w.p
  obtain ⟨c, N₀, ε₂, hc, hε₂_pos, _, _, hfin_eps⟩ :=
    finite_space_eps_bound_of_params_scaled w.p (C_fin := 1) (le_refl 1) w.hc_eps
  set ε₀ : ℝ := min w.ε_sim (min (ε₁ / w.c_eps) ε₂)
  set C : ℝ := w.c_eps * (4 * w.p.Q 1 * w.p.U' 1 + 3)
  have hC : 0 ≤ C := by
    dsimp [C]; have := (w.p.Q_pos 1).le; have := (w.p.U'_pos (le_refl 1)).le; positivity
  refine ⟨w.Cap, w.Tr, w.readF, w.ψ_star, c, ε₀, C, N₀, hc,
    lt_min w.hε_sim (lt_min (div_pos hε₁_pos hc_pos) hε₂_pos), hC, ?_⟩
  intro N hN ε hε_pos hε_le ρ H hTraj hinit x t
  have hcε_pos : 0 < w.c_eps * ε := mul_pos hc_pos hε_pos
  have hε_sim : ε ≤ w.ε_sim := le_trans hε_le (min_le_left _ _)
  have hcε_1 : w.c_eps * ε ≤ ε₁ :=
    (le_div_iff₀' hc_pos).mp (le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_2 : ε ≤ ε₂ := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hinf_case : ∀ (ρ0 : Site 0 → Alph) (H0 : RandomDiscreteHistory 0 (BitString w.Cap)),
      IsPerturbedCATrajectory w.Tr ε H0 →
      (∀ ω y, H0.η ω y 0 = w.ψ_star 0 ρ0 y) →
      ∀ (x0 : Site 0),
      (H0.μ { ω | w.readF (H0.η ω x0 t) ≠ ρ0 x0 }).toReal ≤ C * ε := by
    intro ρ0 H0 hTr0 hIn0 x0
    obtain ⟨A, ξ, xSeq, a, H_cont, n, heps_eq, heps''_eq, hcompat, hnonvac, hstable, hxrel, hcode,
            hHcont, hH0, htDn, hle_cont⟩ := w.infAmp ε hε_pos hε_sim ρ0 H0 hTr0 hIn0 x0 t
    have hstor := A.storage_error_bound ξ hcompat hnonvac hstable xSeq a hxrel hcode
      H_cont hHcont hH0 (t : ℝ) (Nat.cast_nonneg t) n htDn
    have hrew : A.eps n + ∑ k ∈ Finset.range n, A.eps'' k =
        w.p.eps (w.c_eps * ε) (n + 1) + ∑ k ∈ Finset.range n, w.p.eps'' (w.c_eps * ε) (k + 1) := by
      rw [heps_eq n]; congr 1; exact Finset.sum_congr rfl fun k _ => heps''_eq k
    rw [hrew] at hstor
    have hlin := (hlin_all (w.c_eps * ε) hcε_pos hcε_1).2.2.1 n
    have : (4 * w.p.Q 1 * w.p.U' 1 + 2) * (w.c_eps * ε) ≤ C * ε := by dsimp [C]; nlinarith
    exact le_trans (le_trans hle_cont hstor) (le_trans hlin this)
  rcases hN with rfl | hN_ge
  · rw [finiteErrRate_zero, mul_zero, add_zero]; exact hinf_case ρ H hTraj hinit x
  · by_cases hN0 : N = 0
    · subst hN0; rw [finiteErrRate_zero, mul_zero, add_zero]; exact hinf_case ρ H hTraj hinit x
    · unfold finiteErrRate; simp only [hN0, ↓reduceIte]
      obtain ⟨L, A, ξ, xSeq, a, H_cont, hNB, hepsTop, heps''_eq, hDL, hcompat, htop, hxrel, hcode,
              hHcont, hH0, hle_cont⟩ := w.finAmp N hN0 ε hε_pos hε_sim ρ H hTraj hinit x t
      have hstor := A.finite_storage_error_bound ξ hcompat htop xSeq a hxrel hcode
        H_cont hHcont hH0 (t : ℝ) (Nat.cast_nonneg t)
      have hsum_eq : ∑ k : Fin L, A.eps'' k = ∑ k ∈ Finset.range L, w.p.eps'' (w.c_eps * ε) (k + 1) := by
        rw [Finset.sum_congr rfl fun k _ => heps''_eq k,
            Fin.sum_univ_eq_sum_range (fun k => w.p.eps'' (w.c_eps * ε) (k + 1)) L]
      have hsum_le : ∑ k : Fin L, A.eps'' k ≤ (4 * w.p.Q 1 * w.p.U' 1 + 1) * (w.c_eps * ε) := by
        rw [hsum_eq]; exact (hlin_all (w.c_eps * ε) hcε_pos hcε_1).2.1 L
      have hfl_le : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) ≤ (t : ℝ) + 2 := by
        push_cast
        have hfl := Nat.floor_le (div_nonneg (Nat.cast_nonneg t) (by linarith : (0 : ℝ) ≤ A.D (Fin.last L)))
        have hdiv := div_le_self (Nat.cast_nonneg t) hDL
        linarith
      have hfb := hfin_eps N (L + 1) hN_ge (by omega) hNB ε hε_pos hε_2
      have hepsTop_h0 : A.epsTop ≤ ε ^ Gacs.h0 (N : ℝ) c := by rw [hepsTop]; simpa using hfb.2.1
      have hepsTop_ε : A.epsTop ≤ w.c_eps * ε := by rw [hepsTop]; exact hfb.2.2
      have htop_bound : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) * A.epsTop ≤
          2 * (w.c_eps * ε) + (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c := by
        have h1 := mul_le_mul_of_nonneg_right hfl_le A.epsTop_nonneg
        have h2 := mul_le_mul_of_nonneg_left hepsTop_h0 (Nat.cast_nonneg t)
        linarith
      have htot : ((Nat.floor ((t : ℝ) / A.D (Fin.last L)) + 2 : ℕ) : ℝ) * A.epsTop +
          ∑ k : Fin L, A.eps'' k ≤ C * ε + (t : ℝ) * ε ^ Gacs.h0 (N : ℝ) c := by
        dsimp [C]; linarith
      exact le_trans (le_trans hle_cont hstor) htot

theorem theorem_3_3_inf_of_scaled_lemma_11_7
    (W : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph], ScaledLemma_11_7_StringStorage Alph) :
    Theorem_3_3_InfStmt :=
  theorem_3_3_fin_large_implies_inf (theorem_3_3_fin_large_of_scaled_lemma_11_7 W)

/-- **Scaled `Lemma_11_7_ReliableCompFamily` (`c_eps ≥ 1`):**
Exact counterpart of `Sec21.Lemma_11_7_ReliableCompFamily` using `p.eps (c_eps * ε)` and
`p.eps'' (c_eps * ε)`. -/
structure ScaledLemma_11_7_ReliableCompFamily {A : Type} [Fintype A]
    (M : StandardComputingTr A) (slowdown : ℝ → ℝ → ℝ) where
  c_eps : ℝ
  hc_eps : 1 ≤ c_eps
  R_min : ℝ
  C_org : ℝ
  hC_org : 1 ≤ C_org
  C_td : ℝ
  hC_td : 1 ≤ C_td
  C_fin : ℝ
  hC_fin : 1 ≤ C_fin
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ ε_sim : ℝ),
      1 < c₁ ∧ 0 < ε_sim ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (N : ℕ) (ρ : List StdSym), (N = 0 ∨ 2 * ρ.length < N) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
        ∀ (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCATrajectory Tr' ε H →
          (∀ ω y, H.η ω y 0 = InitSite N s₀ setColor ψ_star ρ y) →
          ∀ (ζ : DiscreteHistory 0 A),
            M.Tr.IsTrajectory ζ →
            (∀ y : ℤ,
              if h : 0 ≤ y ∧ y.toNat < ρ.length
              then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
              else ζ y 0 = M.allStar) →
            ∀ (t t' : ℕ) (x : ℤ),
              UsesSpaceAtMost M ζ t N →
              (t' : ℝ) > (t : ℝ) * slowdown (t : ℝ) c₁ →
              ∃ (k : ℕ) (Gk TopBad : Set H.Ω) (TD : ℕ → Set H.Ω),
                1 ≤ k ∧
                { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                  Gk ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                (H.μ Gk).toReal ≤ C_org * thetaShift p.R 1 ∧
                (∀ i ∈ Finset.Ico 1 k, (H.μ (TD i)).toReal ≤ C_td * p.eps'' (c_eps * ε) i) ∧
                ((N = 0 ∧ (H.μ TopBad).toReal ≤ C_fin * p.eps (c_eps * ε) k) ∨
                 (N ≠ 0 ∧ (N : ℝ) < 5 * p.B (k + 1) ∧
                  (H.μ TopBad).toReal ≤ C_fin * ((t' : ℝ) + 1) * p.eps (c_eps * ε) k))

private theorem theorem_6_1_fin_large_scaled_core (slowdown : ℝ → ℝ → ℝ)
    (usePaper : Bool)
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledLemma_11_7_ReliableCompFamily M slowdown) :
    Theorem_6_1_FinStmtLarge slowdown (if usePaper then finiteErrRatePaper else finiteErrRate) := by
  intro A _ M δ hδ
  let w := W A M
  have hc_pos : 0 < w.c_eps := by linarith [w.hc_eps]
  set R : ℝ := max (max 960 w.R_min) (Real.log (3 * w.C_org / δ + 1) + 1)
  have hR_960 : 960 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_min : w.R_min ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_δ : Real.log (3 * w.C_org / δ + 1) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have horg_lt : w.C_org * thetaShift R 1 < δ / 3 := by
    unfold thetaShift
    have hexp_lt : Real.exp (-R * ((1 + 2 : ℕ) : ℝ) ^ 2) < Real.exp (-R) :=
      Real.exp_lt_exp.mpr (by push_cast; linarith)
    have hlog_pos : 0 < 3 * w.C_org / δ + 1 := by have := w.hC_org; positivity
    have hinv : Real.exp (-R) < 1 / (3 * w.C_org / δ + 1) := by
      rw [Real.exp_neg, one_div]
      have h1 : 3 * w.C_org / δ + 1 < Real.exp R := by
        rw [← Real.exp_log hlog_pos]; exact Real.exp_lt_exp.mpr hR_δ
      exact inv_strictAnti₀ hlog_pos h1
    have hmul := mul_lt_mul_of_pos_left (lt_trans hexp_lt hinv) (by linarith [w.hC_org])
    have hfrac : w.C_org * (1 / (3 * w.C_org / δ + 1)) < δ / 3 := by
      rw [mul_one_div, div_lt_div_iff₀ hlog_pos (by norm_num)]
      have hdiv : (3 * w.C_org / δ) * δ = 3 * w.C_org := div_mul_cancel₀ _ hδ.ne'
      linarith
    exact lt_trans hmul hfrac
  let p : Params := mkParamsShift2' R hR_960
  obtain ⟨hp960, hpShift, hpcDam, hpc0⟩ := mkParamsShift2'_ready R hR_960
  obtain ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim, hc₁, hε_sim, hlen, hbuild⟩ :=
    w.build p hp960 hR_min hpShift hpcDam hpc0
  obtain ⟨ε₁, hε₁_pos, _, hlin_all⟩ := eps''_sum_linear_in_eps p
  obtain ⟨c₂, N₀, ε₂, hc₂, hε₂_pos, _, _, hfin_eps⟩ :=
    finite_space_eps_bound_of_params_scaled p w.hC_fin w.hc_eps
  set C_tot : ℝ := w.c_eps * (w.C_td * (4 * p.Q 1 * p.U' 1 + 1) + w.C_fin)
  have hCtot_pos : 0 < C_tot := by
    dsimp [C_tot]; have := w.hC_td; have := w.hC_fin
    have := (p.Q_pos 1).le; have := (p.U'_pos (le_refl 1)).le; positivity
  set ε₀ : ℝ := min ε_sim (min (ε₁ / w.c_eps) (min ε₂ (δ / (2 * C_tot))))
  refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, c₂, ε₀, N₀, hc₁, hc₂,
    lt_min hε_sim (lt_min (div_pos hε₁_pos hc_pos) (lt_min hε₂_pos (by positivity))), hlen, ?_⟩
  intro N ρ hN ε hε_pos hε_le H hTraj hinit ζ hζ hζ0 t t' x hspace ht'
  have hcε_pos : 0 < w.c_eps * ε := mul_pos hc_pos hε_pos
  have hε_s : ε ≤ ε_sim := le_trans hε_le (min_le_left _ _)
  have hcε_1 : w.c_eps * ε ≤ ε₁ :=
    (le_div_iff₀' hc_pos).mp (le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_2 : ε ≤ ε₂ :=
    le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_δ : ε ≤ δ / (2 * C_tot) :=
    le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hCε_half : C_tot * ε ≤ δ / 2 := by
    calc C_tot * ε ≤ C_tot * (δ / (2 * C_tot)) := mul_le_mul_of_nonneg_left hε_δ hCtot_pos.le
      _ = δ / 2 := by field_simp [hCtot_pos.ne']
  have hN_valid : N = 0 ∨ 2 * ρ.length < N := by
    rcases hN with rfl | ⟨_, h2⟩
    · exact Or.inl rfl
    · exact Or.inr h2
  obtain ⟨k, Gk, TopBad, TD, hk, hsub, hGk, hTD, hTop⟩ :=
    hbuild N ρ hN_valid ε hε_pos hε_s H hTraj hinit ζ hζ hζ0 t t' x hspace ht'
  have hTD_sum : (∑ i ∈ Finset.Ico 1 k, (H.μ (TD i)).toReal) ≤
      w.c_eps * (w.C_td * (4 * p.Q 1 * p.U' 1 + 1)) * ε := by
    calc (∑ i ∈ Finset.Ico 1 k, (H.μ (TD i)).toReal)
        ≤ ∑ i ∈ Finset.Ico 1 k, w.C_td * p.eps'' (w.c_eps * ε) i := Finset.sum_le_sum hTD
      _ = w.C_td * ∑ i ∈ Finset.Ico 1 k, p.eps'' (w.c_eps * ε) i := (Finset.mul_sum _ _ _).symm
      _ ≤ w.C_td * ((4 * p.Q 1 * p.U' 1 + 1) * (w.c_eps * ε)) :=
          mul_le_mul_of_nonneg_left ((hlin_all (w.c_eps * ε) hcε_pos hcε_1).2.2.2 k) (by linarith [w.hC_td])
      _ = w.c_eps * (w.C_td * (4 * p.Q 1 * p.U' 1 + 1)) * ε := by ring
  apply reliableComp_union_bound H.μ hsub
  rcases hTop with ⟨rfl, hTop0⟩ | ⟨hN0, hNB, hTopFin⟩
  · have hTop_ε : (H.μ TopBad).toReal ≤ w.c_eps * w.C_fin * ε := by
      have h1 := le_trans hTop0
        (mul_le_mul_of_nonneg_left ((hlin_all (w.c_eps * ε) hcε_pos hcε_1).1 k hk) (by linarith [w.hC_fin]))
      linarith
    have herr0 : (if usePaper then finiteErrRatePaper else finiteErrRate) 0 ε c₂ = 0 := by
      cases usePaper <;> simp [finiteErrRatePaper, finiteErrRate]
    rw [herr0, mul_zero, add_zero]
    have hGk_lt : (H.μ Gk).toReal < δ / 3 := lt_of_le_of_lt hGk horg_lt
    dsimp [C_tot] at hCε_half
    linarith
  · have hN_ge : N₀ ≤ N := (hN.resolve_left hN0).1
    have hfb := hfin_eps N k hN_ge hk hNB ε hε_pos hε_2
    have hTop_split : w.C_fin * ((t' : ℝ) + 1) * p.eps (w.c_eps * ε) k =
        w.C_fin * p.eps (w.c_eps * ε) k + (t' : ℝ) * (w.C_fin * p.eps (w.c_eps * ε) k) := by ring
    have hTop_ε : w.C_fin * p.eps (w.c_eps * ε) k ≤ w.c_eps * w.C_fin * ε := by
      have := mul_le_mul_of_nonneg_left hfb.2.2 (by linarith [w.hC_fin]); linarith
    have hTop_rate : (t' : ℝ) * (w.C_fin * p.eps (w.c_eps * ε) k) ≤
        (t' : ℝ) * (if usePaper then finiteErrRatePaper else finiteErrRate) N ε c₂ := by
      cases usePaper
      · simp only [Bool.false_eq_true, ↓reduceIte, finiteErrRate, hN0]
        exact mul_le_mul_of_nonneg_left hfb.2.1 (Nat.cast_nonneg t')
      · simp only [↓reduceIte, finiteErrRatePaper, hN0]
        exact mul_le_mul_of_nonneg_left hfb.1 (Nat.cast_nonneg t')
    have hGk_lt : (H.μ Gk).toReal < δ / 3 := lt_of_le_of_lt hGk horg_lt
    dsimp [C_tot] at hCε_half
    linarith

theorem theorem_6_1_fin_large_of_scaled_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledLemma_11_7_ReliableCompFamily M h1) :
    Theorem_6_1_FinStmtLarge h1 finiteErrRate :=
  theorem_6_1_fin_large_scaled_core h1 false W

theorem theorem_6_1_paper_fin_large_of_scaled_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledLemma_11_7_ReliableCompFamily M h1Paper) :
    Theorem_6_1_FinStmtLarge h1Paper finiteErrRatePaper :=
  theorem_6_1_fin_large_scaled_core h1Paper true W

theorem theorem_3_4_of_scaled_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledLemma_11_7_ReliableCompFamily M h1) :
    Theorem_3_4_Stmt :=
  theorem_6_1_fin_large_implies_3_4 (theorem_6_1_fin_large_of_scaled_lemma_11_7 W)

theorem theorem_3_4_paper_of_scaled_lemma_11_7
    (W : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledLemma_11_7_ReliableCompFamily M h1Paper) :
    Theorem_3_4_PaperStmt :=
  theorem_6_1_paper_fin_large_implies_3_4_paper (theorem_6_1_paper_fin_large_of_scaled_lemma_11_7 W)

/-! #### Scaled Pure-Geometric Colony Hierarchies (`c_eps ≥ 1`, Directly Accepting `2 * ε`) -/

/-- **Scaled Pure-Geometric Discrete Colony Hierarchy (for `Theorem 3.1`):**
Identical to `DiscreteGeometricColonyHierarchy`, except parameterized by `c_eps ≥ 1` (e.g.,
`c_eps = 2` directly matching `Sec10Base.discBase_hasRestorationProperty` and
`Sec21.SelfOrgHooks.discBase_hasRestorationProperty_of_tvPerturbation`)! -/
structure ScaledDiscreteGeometricColonyHierarchy where
  c_eps : ℝ
  hc_eps : 1 ≤ c_eps
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 2 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  cX_td : ℝ
  hcX_td : 0 ≤ cX_td
  cT_td : ℝ
  hcT_td : 0 ≤ cT_td
  cX_cone : ℝ
  hcX_cone : 0 ≤ cX_cone
  cX_fin : ℝ
  hcX_fin : 0 ≤ cX_fin
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap)
      (q : F.Value → BitString Cap) (ε_sim : ℝ),
      0 < ε_sim ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ ε_sim →
        ∀ (P : TransitionMatrix (BitString Cap)), P₀.IsTVPerturbation P ε →
        ∀ (s : F.Value) (H : RandomDiscreteHistory N (BitString Cap)),
          IsPCATrajectory P H →
          (∀ ω y, H.η ω y 0 = q s) →
          ∀ (x : Site N) (t : ℕ),
            ∃ (S_base : Type) (M_base : ConstraintMedium S_base) (FH : Sec07.FilteredHistory S_base)
              (π : FH.H.Ω → H.Ω)
              (P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev : ℕ → Type)
              (Bad_lev : ∀ k, Set (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                Color3 (Mail_lev k) (Pkt_lev k)))
              (B_lev U_lev : ℕ → ℕ) (W_lev T_lo_lev : ℕ → ℝ) (lam : ℝ)
              (η_lev : ∀ k, H.Ω → History 0
                (ColonyCellState (P_lev k) (R_lev k) (Ut_lev k) (Wt_lev k)
                  Color3 (Mail_lev k) (Pkt_lev k)))
              (blue : Color3)
              (a_lev b_lev t_lev R_cone_lev : ℕ → ℝ)
              (xLo_td xHi_td tLo_td tHi_td : ℕ → ℝ)
              (xLo_top xHi_top tLo_top tHi_top : ℕ → ℝ)
              (xLo_fin xHi_fin tLo_fin tHi_fin : ℕ → ℝ),
              (∀ E : Set H.Ω, FH.H.μ (π ⁻¹' E) = H.μ E) ∧
              M_base.EventsMeasurable FH ∧
              M_base.IsStrongTrajectory FH ∧
              (∀ k : ℕ, 1 ≤ k → 0 < B_lev k) ∧
              (∀ k : ℕ, 1 ≤ k → p.B k ≤ (B_lev k : ℝ)) ∧
              (∀ k : ℕ, 1 ≤ k → 0 < T_lo_lev (k + 1)) ∧
              (∀ k : ℕ, 1 ≤ k → p.T_hi tHi₁ (k + 1) ≤ lam * T_lo_lev (k + 1)) ∧
              (∀ k : ℕ, 1 ≤ k → C₂ * lam < (U_lev (k + 1) : ℝ)) ∧
              (∀ k : ℕ, 1 ≤ k →
                ∀ st : ColonyCellState (P_lev (k + 1)) (R_lev (k + 1)) (Ut_lev (k + 1)) (Wt_lev (k + 1))
                  Color3 (Mail_lev (k + 1)) (Pkt_lev (k + 1)),
                  st.kind.isNonGermLive → U_lev (k + 1) ≤ st.age) ∧
              (∀ k : ℕ, 1 ≤ k →
                Sec10.HasRestorationProperty alphaW (B_lev k : ℝ) (p.T_hi tHi₁ k)
                  (p.eps (c_eps * ε) k) (Bad_lev k) ⟨H.Ω, H.μ, η_lev k⟩) ∧
              (∀ ω a,
                IsGermLevelAt ColonyCellState.toCellView (B_lev 1) (η_lev 1 ω)
                  (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 ∧
                HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                  (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 blue) ∧
              (∀ k : ℕ, 1 ≤ k →
                let t₁ := selfOrgTime C₂ (p.T_hi tHi₁) k
                let T_hi_star := p.T_hi tHi₁ (k + 1)
                let η_k := fun ω : FH.H.Ω => η_lev k (π ω)
                let η_k1 := fun ω : FH.H.Ω => η_lev (k + 1) (π ω)
                ∀ (n : ℕ) (a : Fin n → ℝ),
                  (∀ i j : Fin n, i ≠ j → 3 * C₁ * (B_lev (k + 1) : ℝ) ≤ |a i - a j|) →
                  ∃ (M_tile : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ E_birth : Fin n → Set FH.H.Ω)
                    (W_rect : Fin n → SpaceTimeRect)
                    (m : Fin 3 → Fin n → ℕ)
                    (kc : ∀ (a_idx : Fin 3) (j : Fin n), Fin (m a_idx j) → ℕ)
                    (α : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → M_base.CondType)
                    (V : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → SpaceTimeRect),
                    (Pairwise fun j₁ j₂ => Disjoint (W_rect j₁).toSet (W_rect j₂).toSet) ∧
                    (∀ j u, u ∈ (W_rect j).timeProj → 0 ≤ u) ∧
                    (∀ a_idx j c r, (V a_idx j c r).toSet ⊆ (W_rect j).toSet) ∧
                    (∀ a_idx j c, Pairwise fun r₁ r₂ => Disjoint (V a_idx j c r₁).toSet (V a_idx j c r₂).toSet) ∧
                    (∀ j ω, ω ∈ F₁ j → ∃ c, ∀ r, M_base.g (α 0 j c r) (V 0 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 0 j), ∏ r : Fin (kc 0 j c), M_base.b (α 0 j c r)) ≤
                      4 * C₁ * C₂ * p.Q k * p.U' k * p.eps (c_eps * ε) k) ∧
                    (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁
                        blue η_k t₁ ∅ (M_tile j) (x₀ j) →
                      ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                      (3 * C₁ * p.Q k * sigmaShift p.R k) ^ 2) ∧
                    (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                    (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                      thetaShift p.R k) ∧
                    (∀ j ω, ω ∉ F₁ j →
                      (∃ a_bad : ℝ, ∀ i : Fin (M_tile j),
                        ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_k ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)) + C₁ * (B_lev k : ℝ))) t₁ ∧
                           HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_k ω)
                            (Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                     (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)) + C₁ * (B_lev k : ℝ))) t₁ blue) →
                        Set.Ico (x₀ j + (i.1 : ℝ) * (C₁ * (B_lev k : ℝ)))
                                (x₀ j + ((i.1 + 1 : ℕ) : ℝ) * (C₁ * (B_lev k : ℝ))) ⊆
                          Set.Ico a_bad (a_bad + 4 * (C₁ * (B_lev k : ℝ)))) →
                      ω ∉ E_birth j →
                      HasColorAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1)) (η_k1 ω)
                        (Set.Ico (a j) (a j + C₁ * (B_lev (k + 1) : ℝ))) (t₁ + C₂ * T_hi_star) blue) ∧
                    (∀ j ω, ω ∉ F₁ j →
                      ω ∉ badPairEvent ColonyCellState.toCellView (B_lev k) (W_lev k) C₁
                        blue η_k t₁ ∅ (M_tile j) (x₀ j) →
                      ω ∉ E_birth j → ∀ z : ℤ,
                      (η_k1 ω z (t₁ + C₂ * T_hi_star)).kind ≠ .vac →
                      (cellBody (B_lev (k + 1)) z ∩ Set.Ico (a j) (a j + C₁ * (B_lev (k + 1) : ℝ))).Nonempty →
                      ((η_k1 ω z (t₁ + C₂ * T_hi_star)).age : ℝ) * T_lo_lev (k + 1) ≤
                        C₂ * T_hi_star)) ∧
              (∀ ω, HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                (Set.Ico (a_lev 1) (b_lev 1)) (t_lev 1) blue → F.proj (H.η ω x t) = s) ∧
              (∀ k : ℕ, 1 ≤ k →
                t_lev k = t_lev (k + 1) + p.T_hi tHi₁ (k + 1) ∧
                intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k) ⊆ Set.Ico (a_lev (k + 1)) (b_lev (k + 1)) ∧
                xLo_td k ≤ xHi_td k ∧ xHi_td k - xLo_td k ≤ cX_td * p.Q k * (B_lev k : ℝ) ∧
                tLo_td k ≤ tHi_td k ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_td k ∧
                tHi_td k - tLo_td k ≤ cT_td * p.U' k * p.T_hi tHi₁ k ∧
                (∀ ω,
                  (¬ ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                    q.1 ∈ Set.Ico (xLo_td k) (xHi_td k) ∧ q.2 ∈ Set.Ioc (tLo_td k) (tHi_td k)) →
                  IsColorControlledAt ColonyCellState.toCellView (B_lev (k + 1)) (W_lev (k + 1))
                    (η_lev (k + 1) ω) (intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k)) (t_lev (k + 1)) →
                  IsColorControlledAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                    (Set.Ico (a_lev k) (b_lev k)) (t_lev (k + 1) + p.T_hi tHi₁ (k + 1)) ∧
                  ∀ s' ∈ controlWindow (W_lev k) (t_lev (k + 1) + p.T_hi tHi₁ (k + 1)), ∀ z : ℤ,
                    η_lev k ω z s' ∉ ColonyCellState.toCellView.vacant →
                    (cellBody (B_lev k) z ∩ Set.Ico (a_lev k) (b_lev k)).Nonempty →
                    ∃ s'' ∈ controlWindow (W_lev (k + 1)) (t_lev (k + 1)), ∃ z' : ℤ,
                      η_lev (k + 1) ω z' s'' ∉ ColonyCellState.toCellView.vacant ∧
                      (cellBody (B_lev (k + 1)) z' ∩ intervalNbhd (a_lev k) (b_lev k) (R_cone_lev k)).Nonempty ∧
                      (η_lev k ω z s').color = (η_lev (k + 1) ω z' s'').color)) ∧
              (∀ n : ℕ, 1 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (t : ℝ) →
                (t : ℝ) ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) →
                xLo_top n ≤ xHi_top n ∧
                xHi_top n - xLo_top n ≤ cX_cone * p.U' n * (B_lev n : ℝ) ∧
                tLo_top n ≤ tHi_top n ∧
                (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo_top n ∧
                tHi_top n - tLo_top n ≤ (2 * C₂) * p.T_hi tHi₁ (n + 1) ∧
                (∀ ω,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                    (Set.Ico (xLo_top n) (xHi_top n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (xLo_top n) (xHi_top n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) blue →
                  (¬ ∃ q ∈ damageSet (Bad_lev n) (η_lev n ω),
                    q.1 ∈ Set.Ico (xLo_top n) (xHi_top n) ∧ q.2 ∈ Set.Ioc (tLo_top n) (tHi_top n)) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (a_lev n) (b_lev n)) (t_lev n) blue)) ∧
              (∀ n : ℕ, 2 ≤ n → selfOrgTime C₂ (p.T_hi tHi₁) n ≤ (t : ℝ) →
                N ≠ 0 → (N : ℝ) < 5 * p.B (n + 1) →
                xLo_fin n ≤ xHi_fin n ∧
                xHi_fin n - xLo_fin n ≤ cX_fin * (N : ℝ) ∧
                tLo_fin n ≤ tHi_fin n ∧
                (alphaW - 1) * p.T_hi tHi₁ n / 2 ≤ tLo_fin n ∧
                tHi_fin n - tLo_fin n ≤ (t : ℝ) ∧
                (∀ ω,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                    (Set.Ico (xLo_fin n) (xHi_fin n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (xLo_fin n) (xHi_fin n)) (selfOrgTime C₂ (p.T_hi tHi₁) n) blue →
                  (¬ ∃ q ∈ damageSet (Bad_lev n) (η_lev n ω),
                    q.1 ∈ Set.Ico (xLo_fin n) (xHi_fin n) ∧ q.2 ∈ Set.Ioc (tLo_fin n) (tHi_fin n)) →
                  HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                    (Set.Ico (a_lev n) (b_lev n)) (t_lev n) blue))

/-- Embeds any unscaled `DiscreteGeometricColonyHierarchy` into `ScaledDiscreteGeometricColonyHierarchy`
with `c_eps = 1`. -/
def ScaledDiscreteGeometricColonyHierarchy.ofUnscaled (G : DiscreteGeometricColonyHierarchy) :
    ScaledDiscreteGeometricColonyHierarchy where
  c_eps := 1
  hc_eps := le_rfl
  R_min := G.R_min
  tHi₁ := G.tHi₁
  htHi₁ := G.htHi₁
  C₁ := G.C₁
  hC₁ := G.hC₁
  C₂ := G.C₂
  hC₂ := G.hC₂
  cX_td := G.cX_td
  hcX_td := G.hcX_td
  cT_td := G.cT_td
  hcT_td := G.hcT_td
  cX_cone := G.cX_cone
  hcX_cone := G.hcX_cone
  cX_fin := G.cX_fin
  hcX_fin := G.hcX_fin
  build := by
    intro p hp960 hpR hpShift hpcDam hpc0
    simpa only [one_mul] using G.build p hp960 hpR hpShift hpcDam hpc0

/-- Constructive reduction `ScaledDiscreteGeometricColonyHierarchy → ScaledLemma_11_7_SelfOrgFamily`! -/
noncomputable def ScaledDiscreteGeometricColonyHierarchy.toScaledSelfOrgFamily
    (G : ScaledDiscreteGeometricColonyHierarchy) : ScaledLemma_11_7_SelfOrgFamily :=
  let hTowerAll := inductive_isGermLevelBlueMod_tower (C₁_val := G.C₁) (C₂_val := G.C₂)
    (by linarith [G.hC₁]) (by linarith [G.hC₂]) 2
  { c_eps := G.c_eps
    hc_eps := G.hc_eps
    R_min := max G.R_min (Classical.choose hTowerAll)
    tHi₁ := G.tHi₁
    htHi₁ := G.htHi₁
    C_td := (G.cX_td + 1) * (G.cT_td + 1)
    hC_td := by nlinarith [G.hcX_td, G.hcT_td]
    C_org := max (G.cX_cone + 2) (5 * G.cX_fin + 2)
    hC_org := le_trans (by linarith [G.hcX_cone]) (le_max_left _ _)
    C_last := (G.cX_cone + 1) * (4 * G.C₂ + 1)
    hC_last := by nlinarith [G.hcX_cone, G.hC₂]
    C_fin := 10 * G.cX_fin + 2
    hC_fin := by linarith [G.hcX_fin]
    C_time := 2 * G.C₂
    hC_time := by linarith [G.hC₂]
    build := by
      intro p hp960 hpR hpShift hpcDam hpc0
      have hc_pos : 0 < G.c_eps := by linarith [G.hc_eps]
      have hR_G : G.R_min ≤ p.R := le_trans (le_max_left _ _) hpR
      have hR_0 : Classical.choose hTowerAll ≤ p.R := le_trans (le_max_right _ _) hpR
      obtain ⟨Cap, P₀, F, q, ε_sim, hε_sim, hbuild⟩ := G.build p hp960 hR_G hpShift hpcDam hpc0
      obtain ⟨ε_tower, hε_tower_pos, _, hTower⟩ := (Classical.choose_spec hTowerAll).2 p hR_0 hpShift
      refine ⟨Cap, P₀, F, q, min ε_sim (ε_tower / G.c_eps), lt_min hε_sim (div_pos hε_tower_pos hc_pos), ?_⟩
      intro N ε hε_pos hε_le P hTV s H hPCA hinit x t
      have hcε_pos : 0 < G.c_eps * ε := mul_pos hc_pos hε_pos
      have hcε_tower : G.c_eps * ε ≤ ε_tower :=
        (le_div_iff₀' hc_pos).mp (le_trans hε_le (min_le_right _ _))
      obtain ⟨S_base, M_base, FH, π, P_lev, R_lev, Ut_lev, Wt_lev, Mail_lev, Pkt_lev,
              Bad_lev, B_lev, U_lev, W_lev, T_lo_lev, lam, η_lev, blue,
              a_lev, b_lev, t_lev, R_cone_lev, xLo_td, xHi_td, tLo_td, tHi_td,
              xLo_top, xHi_top, tLo_top, tHi_top, xLo_fin, xHi_fin, tLo_fin, tHi_fin,
              hμ_eq, hMeas, hStrong, hB_pos, hB_ge, hTlo_pos, hRatio, hU_big, hColonyNeedsU,
              hRestor, hInit, hStepCauses, hRead, hTD, hTop, hFin⟩ :=
        hbuild N ε hε_pos (le_trans hε_le (min_le_left _ _)) P hTV s H hPCA hinit x t
      have hBlueFH := hTower hcε_pos hcε_tower hMeas hStrong
        P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev B_lev U_lev W_lev T_lo_lev G.tHi₁ lam blue
        (fun k ω => η_lev k (π ω))
        hB_pos hTlo_pos hRatio hU_big hColonyNeedsU (fun ω a => hInit (π ω) a) hStepCauses
      have hBlueH : ∀ k : ℕ, 1 ≤ k →
          IsGermLevelBlueMod H.μ ColonyCellState.toCellView (B_lev k) (W_lev k) G.C₁
            (sigmaShift p.R k) blue (η_lev k) Set.univ (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) ∅ := by
        intro k hk m a ha_sub ha_sep
        have h1 := hBlueFH k hk m a ha_sub ha_sep
        have hEqSet : (π ⁻¹' ((∅ : Set H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_lev k ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) blue) })) =
          ((∅ : Set FH.H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev k) (η_lev k (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev k : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) k) blue) }) := by
          ext ω; simp
        rw [← hμ_eq, hEqSet]
        exact h1
      let Fk : ℕ → Set H.Ω := fun k =>
        { ω | HasColorAt ColonyCellState.toCellView (B_lev k) (W_lev k) (η_lev k ω)
                (Set.Ico (a_lev k) (b_lev k)) (t_lev k) blue }
      obtain ⟨n, hn1, hn_so, hn_branch⟩ :=
        exists_fin_selfOrg_level_ge_two p G.hC₂ G.htHi₁ N (Nat.cast_nonneg t)
      have hTD_prob : ∀ k ∈ Finset.Ico 1 n,
          (H.μ (Fk (k + 1) \ Fk k)).toReal ≤ ((G.cX_td + 1) * (G.cT_td + 1)) * p.eps'' (G.c_eps * ε) k := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        obtain ⟨ht_eq, hNbhdSub, hx_le, hx_w, ht_le, htLo, ht_h, hCleanPresent⟩ := hTD k hk1
        have hTrig : (Fk (k + 1) \ Fk k) ⊆
            { ω | ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
              q.1 ∈ Set.Ico (xLo_td k) (xHi_td k) ∧ q.2 ∈ Set.Ioc (tLo_td k) (tHi_td k) } := by
          dsimp only [Fk]; rw [ht_eq]
          exact trickle_down_damage_trigger_of_lemma_21_8 hNbhdSub hCleanPresent
        obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ :=
          trickle_cylinder_restor_cover p hk1 (Nat.cast_pos.mpr (hB_pos k hk1))
            (p.T_hi_pos (by linarith [G.htHi₁]) k) G.hcX_td G.hcT_td
            hx_le hx_w ht_le htLo ht_h (fun ω hω => hTrig hω)
        exact trickle_prob_le_of_restorCover p hcε_pos.le (hRestor k hk1) c_td hc_t hK_le hcov
      have hReadSub : { ω | F.proj (H.η ω x t) ≠ s } ⊆ (Fk 1)ᶜ := fun ω hne hcol => hne (hRead ω hcol)
      rcases hn_branch with ht_le | ⟨hn2, hN0, hNB⟩
      · obtain ⟨hx_le, hx_w, ht_le', htLo, ht_h, hCleanTop⟩ := hTop n hn1 hn_so ht_le
        obtain ⟨M_n, a_n, hMn_le, hGlue⟩ :=
          short_cone_base_overlap_cover (V := ColonyCellState.toCellView) p hn1 (hB_pos n hn1)
            G.hC₁ G.hcX_cone hx_le hx_w (W_n := W_lev n) (u := selfOrgTime G.C₂ (p.T_hi G.tHi₁) n)
            (blue := blue)
        let B_ev : Set H.Ω := ⋂ i : Fin M_n,
          { ω | IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) ∧
                HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) blue }
        have hMn_org : (M_n : ℝ) ≤ max (G.cX_cone + 2) (5 * G.cX_fin + 2) * p.U' n :=
          hMn_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p.U'_pos hn1).le)
        have hOrg := selfOrg_cone_prob_le_of_isGermLevelBlueMod H.μ (sigmaShift_pos p.R n).le
          (hBlueH n hn1) a_n hMn_org
        obtain ⟨K_last, c_last, hK_last, hc_last, hcov_last⟩ :=
          short_cone_restor_cover p hn1 (by linarith [G.htHi₁]) (by linarith [G.hC₂])
            (Nat.cast_pos.mpr (hB_pos n hn1)) G.hcX_cone hx_le hx_w ht_le' htLo ht_h
            (Bad := Bad_lev n) (η := η_lev n) (Bad_ev := B_ev \ Fk n) (fun ω ⟨hB_ev, hNotF⟩ => by
              obtain ⟨hGermBase, hColorBase⟩ := hGlue (η_lev n ω) (fun i => Set.mem_iInter.mp hB_ev i)
              by_contra hClean
              exact hNotF (hCleanTop ω hGermBase hColorBase hClean))
        exact ⟨n, Fk, B_ev, hn1, hReadSub, hTD_prob, hOrg,
          Or.inl ⟨ht_le, topCone_prob_le_of_restorCover p hcε_pos.le (hRestor n hn1)
            c_last hc_last hK_last hcov_last⟩⟩
      · obtain ⟨hx_le, hx_w, ht_le', htLo, ht_h, hCleanFin⟩ := hFin n hn2 hn_so hN0 hNB
        obtain ⟨M_n, a_n, hMn_le, hGlue⟩ :=
          fin_cone_base_overlap_cover (V := ColonyCellState.toCellView) p hn1 (hB_ge n hn1) hNB
            G.hC₁ G.hcX_fin hx_le hx_w (W_n := W_lev n) (u := selfOrgTime G.C₂ (p.T_hi G.tHi₁) n)
            (blue := blue)
        let B_ev : Set H.Ω := ⋂ i : Fin M_n,
          { ω | IsGermLevelAt ColonyCellState.toCellView (B_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) ∧
                HasColorAt ColonyCellState.toCellView (B_lev n) (W_lev n) (η_lev n ω)
                  (Set.Ico (a_n i) (a_n i + G.C₁ * (B_lev n : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) n) blue }
        have hMn_org : (M_n : ℝ) ≤ max (G.cX_cone + 2) (5 * G.cX_fin + 2) * p.U' n :=
          hMn_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (p.U'_pos hn1).le)
        have hOrg := selfOrg_cone_prob_le_of_isGermLevelBlueMod H.μ (sigmaShift_pos p.R n).le
          (hBlueH n hn1) a_n hMn_org
        obtain ⟨K_fin, c_fin, hK_fin, hc_fin, hcov_fin⟩ :=
          fin_cylinder_restor_cover_ge_two p hn2 G.hC₂ G.htHi₁ hn_so hNB (hB_ge n hn1)
            G.hcX_fin hx_le hx_w ht_le' htLo ht_h
            (Bad := Bad_lev n) (η := η_lev n) (Bad_ev := B_ev \ Fk n) (fun ω ⟨hB_ev, hNotF⟩ => by
              obtain ⟨hGermBase, hColorBase⟩ := hGlue (η_lev n ω) (fun i => Set.mem_iInter.mp hB_ev i)
              by_contra hClean
              exact hNotF (hCleanFin ω hGermBase hColorBase hClean))
        exact ⟨n, Fk, B_ev, hn1, hReadSub, hTD_prob, hOrg,
          Or.inr ⟨hN0, hNB, finCone_prob_le_of_restorCover p hcε_pos.le (hRestor n hn1)
            c_fin hc_fin hK_fin hcov_fin⟩⟩ }

/-- **Theorem 3.1 (infinite & large-`N` finite) from `ScaledDiscreteGeometricColonyHierarchy`!** -/
theorem theorem_3_1_of_scaledDiscreteGeometric (G : ScaledDiscreteGeometricColonyHierarchy) :
    Theorem_3_1_InfStmt ∧ Theorem_3_1_FinStmtLarge :=
  ⟨theorem_3_1_inf_of_scaled_lemma_11_7 G.toScaledSelfOrgFamily,
   theorem_3_1_fin_large_of_scaled_lemma_11_7 G.toScaledSelfOrgFamily⟩

/-- **Scaled Pure-Geometric String-Storage Hierarchy (for `Theorem 3.3`):**
Identical to `GeometricStringStorageHierarchy Alph`, except parameterized by `c_eps ≥ 1`
(e.g. `c_eps = 2` directly matching `Sec10Base.discBase_hasRestorationProperty`)! -/
structure ScaledGeometricStringStorageHierarchy (Alph : Type) [Fintype Alph] [Nonempty Alph] where
  c_eps : ℝ
  hc_eps : 1 ≤ c_eps
  R_nat : ℕ
  hR : 960 ≤ R_nat
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  Cap : ℕ
  Tr : DetTr (BitString Cap)
  readF : BitString Cap → Alph
  ψ_star : ∀ N : ℕ, (Site N → Alph) → Config N (BitString Cap)
  ε_sim : ℝ
  hε_sim : 0 < ε_sim
  infTower : ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site 0 → Alph) (H : RandomDiscreteHistory 0 (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star 0 ρ y) →
      ∀ (x : Site 0) (t : ℕ),
        ∃ (S V Det : ℕ → Type) (Q : ℕ → ℕ)
          (M : ∀ k, Sec10.RobustMedium (S k) (Det k))
          (proj : ∀ k, S k → V k)
          (Φ : ∀ k, Sec04.GeneralSimulation (M (k + 1)).toAbstractMedium (M (k + 2)).toAbstractMedium)
          (ϕ_enc : ∀ k, S (k + 2) → Fin (Q (k + 1)) → S (k + 1))
          (ξ : ∀ k, ℤ → S (k + 1)) (xSeq : ℕ → ℤ) (a : ∀ k, Fin (Q (k + 1)))
          (H_cont : RandomHistory 0 (S 1)),
          (∀ k, 1 ≤ Q k) ∧
          (∀ k, (M (k + 1)).ε = (natParamsShift2 R_nat hR).eps (c_eps * ε) (k + 1)) ∧
          (∀ k (u v : S (k + 2)), proj (k + 2) u = proj (k + 2) v →
            ∀ b : Fin (Q (k + 1)), proj (k + 1) (ϕ_enc k u b) = proj (k + 1) (ϕ_enc k v b)) ∧
          (∀ k, (Φ k).HasTrickleDown (ϕ_enc k) (proj (k + 1)) (proj (k + 2))
            ((natParamsShift2 R_nat hR).D tHi₁ (k + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (k + 2))
            ((natParamsShift2 R_nat hR).eps'' (c_eps * ε) (k + 1))) ∧
          (∀ k, (Φ k).encCfg (ξ (k + 1)) = ξ k) ∧
          (∀ k y, ξ k y ∉ (M (k + 1)).spec.vacant) ∧
          (∀ k (Hk : RandomHistory 0 (S (k + 1))), (M (k + 1)).IsTrajectory Hk →
            (∀ ω z, Hk.η ω z 0 = ξ k z) →
            ∀ y : ℤ, ∃ (xLo tLo : ℝ),
              ((M (k + 1)).α_W - 1) * (M (k + 1)).T_hi / 2 ≤ tLo ∧
              ∀ ω, (∃ u : ℝ, 0 ≤ u ∧ u < 2 * (natParamsShift2 R_nat hR).D tHi₁ (k + 1) ∧
                    Hk.η ω y u ≠ Hk.η ω y 0) →
                ∃ q ∈ damageSet (M (k + 1)).spec.bad (Hk.η ω),
                  q.1 ∈ Set.Ico xLo (xLo + ((M (k + 1)).B : ℝ)) ∧
                  q.2 ∈ Set.Ioc tLo (tLo + (M (k + 1)).T_hi)) ∧
          (∀ k, xSeq k = xSeq (k + 1) + ((a k).1 : ℤ) * ((M (k + 1)).B : ℤ)) ∧
          (∀ k, proj (k + 1) (ξ k (xSeq k)) =
            proj (k + 1) (ϕ_enc k (ξ (k + 1) (xSeq (k + 1))) (a k))) ∧
          (M 1).IsTrajectory H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (M 1).spec.vacant ∨
                            proj 1 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ proj 1 (ξ 0 (xSeq 0)) }).toReal
  finTower : ∀ (N : ℕ), N ≠ 0 → ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
    ∀ (ρ : Site N → Alph) (H : RandomDiscreteHistory N (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω y, H.η ω y 0 = ψ_star N ρ y) →
      ∀ (x : Site N) (t : ℕ),
        ∃ (L : ℕ) (S V : Fin (L + 1) → Type) (Q : Fin L → ℕ)
          (M : ∀ k, Sec06.FiniteMedium N (S k))
          (proj : ∀ k, S k → V k)
          (Φ : ∀ k : Fin L, Sec06.FiniteGeneralSimulation (M k.castSucc) (M k.succ))
          (ϕ_enc : ∀ k : Fin L, S k.succ → Fin (Q k) → S k.castSucc)
          (ξ : ∀ k : Fin (L + 1), Config N (S k))
          (xSeq : Fin (L + 1) → Site N) (a : ∀ k : Fin L, Fin (Q k))
          (H_cont : RandomHistory N (S 0)),
          (∀ k, 1 ≤ Q k) ∧
          (∀ (k : Fin L) (u v : S k.succ), proj k.succ u = proj k.succ v →
            ∀ b : Fin (Q k), proj k.castSucc (ϕ_enc k u b) = proj k.castSucc (ϕ_enc k v b)) ∧
          (∀ k : Fin L, (Φ k).HasTrickleDown (ϕ_enc k) (proj k.castSucc) (proj k.succ)
            ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (k.1 + 2))
            ((natParamsShift2 R_nat hR).eps'' (c_eps * ε) (k.1 + 1))) ∧
          (N : ℝ) < 5 * (natParamsShift2 R_nat hR).B (L + 2) ∧
          (∀ k : Fin L, (Φ k).encCfg (ξ k.succ) = ξ k.castSucc) ∧
          (M (Fin.last L)).WindowStable (proj (Fin.last L)) (ξ (Fin.last L))
            ((natParamsShift2 R_nat hR).eps (c_eps * ε) (L + 1))
            ((natParamsShift2 R_nat hR).D tHi₁ (L + 1)) ∧
          (∀ k : Fin L, xSeq k.castSucc = xSeq k.succ + (((a k).1 * (M k.castSucc).B : ℕ) : Site N)) ∧
          (∀ k : Fin L, proj k.castSucc (ξ k.castSucc (xSeq k.castSucc)) =
            proj k.castSucc (ϕ_enc k (ξ k.succ (xSeq k.succ)) (a k))) ∧
          (M 0).isTraj H_cont ∧
          (∀ ω z, H_cont.η ω z 0 = ξ 0 z) ∧
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤
            (H_cont.μ { ω | H_cont.η ω (xSeq 0) (t : ℝ) ∈ (M 0).vacant ∨
                            proj 0 (H_cont.η ω (xSeq 0) (t : ℝ)) ≠ proj 0 (ξ 0 (xSeq 0)) }).toReal

def ScaledGeometricStringStorageHierarchy.ofUnscaled {Alph : Type} [Fintype Alph] [Nonempty Alph]
    (G : GeometricStringStorageHierarchy Alph) : ScaledGeometricStringStorageHierarchy Alph where
  c_eps := 1
  hc_eps := le_rfl
  R_nat := G.R_nat
  hR := G.hR
  tHi₁ := G.tHi₁
  htHi₁ := G.htHi₁
  Cap := G.Cap
  Tr := G.Tr
  readF := G.readF
  ψ_star := G.ψ_star
  ε_sim := G.ε_sim
  hε_sim := G.hε_sim
  infTower := by
    intro ε hε_pos hε_le ρ H hPert hInit x t
    simpa only [one_mul] using G.infTower ε hε_pos hε_le ρ H hPert hInit x t
  finTower := by
    intro N hN ε hε_pos hε_le ρ H hPert hInit x t
    simpa only [one_mul] using G.finTower N hN ε hε_pos hε_le ρ H hPert hInit x t

/-- Converts `ScaledGeometricStringStorageHierarchy Alph` directly into
`ScaledLemma_11_7_StringStorage Alph`! -/
noncomputable def ScaledGeometricStringStorageHierarchy.toScaledLemma_11_7
    {Alph : Type} [Fintype Alph] [Nonempty Alph]
    (G : ScaledGeometricStringStorageHierarchy Alph) :
    ScaledLemma_11_7_StringStorage Alph where
  c_eps := G.c_eps
  hc_eps := G.hc_eps
  p := natParamsShift2 G.R_nat G.hR
  tHi₁ := G.tHi₁
  htHi₁ := G.htHi₁
  Cap := G.Cap
  Tr := G.Tr
  readF := G.readF
  ψ_star := G.ψ_star
  ε_sim := G.ε_sim
  hε_sim := G.hε_sim
  infAmp := by
    intro ε hε_pos hε_le ρ H hTraj hinit x t
    have hcε_pos : 0 < G.c_eps * ε := mul_pos (by linarith [G.hc_eps]) hε_pos
    obtain ⟨S, V, Det, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
            hQ, hMeps, hagg, htrickle, hcompat, hnonvac, hBox, hxrel, hcode, hH1, hH0, hle⟩ :=
      G.infTower ε hε_pos hε_le ρ H hTraj hinit x t
    let A := robustTowerToAmplifierSystem (natParamsShift2 G.R_nat G.hR)
      (by linarith [G.htHi₁]) hcε_pos.le S V Det Q hQ M proj Φ ϕ_enc hagg htrickle
    obtain ⟨n, hn⟩ := A.D_unbounded (t : ℝ)
    have hstable : ∀ k, (A.M k).InitiallyStable (ξ k) (A.eps k) (2 * A.D k) := fun k => by
      have h1 := singleCenter_initiallyStable_of_damage_box (M (k + 1)) (ξ k)
        (2 * (natParamsShift2 G.R_nat G.hR).D G.tHi₁ (k + 1)) (hBox k)
      rw [hMeps k] at h1
      exact h1
    exact ⟨A, ξ, xSeq, a, H_cont, n, fun _ => rfl, fun _ => rfl,
      hcompat, hnonvac, hstable, hxrel, hcode, hH1, hH0, hn, hle⟩
  finAmp := by
    intro N hN ε hε_pos hε_le ρ H hTraj hinit x t
    have hcε_pos : 0 < G.c_eps * ε := mul_pos (by linarith [G.hc_eps]) hε_pos
    obtain ⟨L, S, V, Q, M, proj, Φ, ϕ_enc, ξ, xSeq, a, H_cont,
            hQ, hagg, htrickle, hNB, hcompat, htop, hxrel, hcode, hH0t, hH0, hle⟩ :=
      G.finTower N hN ε hε_pos hε_le ρ H hTraj hinit x t
    let A := finiteTowerToFiniteAmplifierSystem (natParamsShift2 G.R_nat G.hR)
      G.htHi₁ hcε_pos.le S V Q hQ M proj Φ ϕ_enc hagg htrickle
    exact ⟨L, A, ξ, xSeq, a, H_cont, hNB, rfl, fun _ => rfl,
      params_D_ge_one (natParamsShift2 G.R_nat G.hR) G.htHi₁ L,
      hcompat, htop, hxrel, hcode, hH0t, hH0, hle⟩

/-- **Theorem 3.3 (infinite & large-`N` finite) from `ScaledGeometricStringStorageHierarchy`!** -/
theorem theorem_3_3_of_scaledGeometricStringStorage
    (G : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
      ScaledGeometricStringStorageHierarchy Alph) :
    Theorem_3_3_InfStmt ∧ Sec21.Theorem_3_3_FinStmtLarge :=
  ⟨theorem_3_3_inf_of_scaled_lemma_11_7 (fun Alph _ _ => (G Alph).toScaledLemma_11_7),
   theorem_3_3_fin_large_of_scaled_lemma_11_7 (fun Alph _ _ => (G Alph).toScaledLemma_11_7)⟩

/-- **Scaled Pure-Geometric Reliable-Computation Hierarchy (for `Theorems 3.4 & 6.1`):**
Identical to `GeometricReliableCompHierarchy M slowdown`, except parameterized by `c_eps ≥ 1`
(e.g. `c_eps = 2` directly matching `Sec10Base.discBase_hasRestorationProperty`)! -/
structure ScaledGeometricReliableCompHierarchy {A : Type} [Fintype A]
    (M : StandardComputingTr A) (slowdown : ℝ → ℝ → ℝ) where
  c_eps : ℝ
  hc_eps : 1 ≤ c_eps
  R_min : ℝ
  tHi₁ : ℝ
  htHi₁ : 1 ≤ tHi₁
  C₁ : ℝ
  hC₁ : 2 ≤ C₁
  C₂ : ℝ
  hC₂ : 1 ≤ C₂
  cX_org : ℝ
  hcX_org : 0 ≤ cX_org
  cX_td : ℝ
  hcX_td : 0 ≤ cX_td
  cT_td : ℝ
  hcT_td : 0 ≤ cT_td
  cX_inf : ℝ
  hcX_inf : 0 ≤ cX_inf
  cT_inf : ℝ
  hcT_inf : 0 ≤ cT_inf
  cX_fin : ℝ
  hcX_fin : 0 ≤ cX_fin
  c₀_fin : ℝ
  hc₀_fin : 0 ≤ c₀_fin
  c_v_fin : ℝ
  hc_v_fin : 0 ≤ c_v_fin
  build : ∀ (p : Params), 960 ≤ p.R → R_min ≤ p.R → p.shift = 2 →
    2 * Sec10.cDam ≤ p.cDam → p.R ^ 2 * Real.logb 2 (p.U' 1) ≤ p.c₀ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ ε_sim : ℝ),
      1 < c₁ ∧ 0 < ε_sim ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (N : ℕ) (ρ : List StdSym), (N = 0 ∨ 2 * ρ.length < N) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε_sim →
        ∀ (H : RandomDiscreteHistory N (BitString Cap)),
          IsPerturbedCATrajectory Tr' ε H →
          (∀ ω y, H.η ω y 0 = InitSite N s₀ setColor ψ_star ρ y) →
          ∀ (ζ : DiscreteHistory 0 A),
            M.Tr.IsTrajectory ζ →
            (∀ y : ℤ,
              if h : 0 ≤ y ∧ y.toNat < ρ.length
              then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
              else ζ y 0 = M.allStar) →
            ∀ (t t' : ℕ) (x : ℤ),
              UsesSpaceAtMost M ζ t N →
              (t' : ℝ) > (t : ℝ) * slowdown (t : ℝ) c₁ →
              ∃ (S_base : Type) (M_base : ConstraintMedium S_base) (FH : Sec07.FilteredHistory S_base)
                (π : FH.H.Ω → H.Ω)
                (P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev : ℕ → Type)
                (Bad_lev : ∀ i, Set (ColonyCellState (P_lev i) (R_lev i) (Ut_lev i) (Wt_lev i)
                  Color3 (Mail_lev i) (Pkt_lev i)))
                (B_lev U_lev : ℕ → ℕ) (W_lev T_lo_lev : ℕ → ℝ) (lam : ℝ)
                (η_lev : ∀ i, H.Ω → History 0
                  (ColonyCellState (P_lev i) (R_lev i) (Ut_lev i) (Wt_lev i)
                    Color3 (Mail_lev i) (Pkt_lev i)))
                (l_org : ℕ) (blue : Color3)
                (xLo_org xHi_org : ℝ)
                (TD : ℕ → Set H.Ω)
                (xLo_td xHi_td tLo_td tHi_td : ℕ → ℝ),
                (∀ E : Set H.Ω, FH.H.μ (π ⁻¹' E) = H.μ E) ∧
                M_base.EventsMeasurable FH ∧
                M_base.IsStrongTrajectory FH ∧
                (∀ i : ℕ, 1 ≤ i → 0 < B_lev i) ∧
                (∀ i : ℕ, 1 ≤ i → p.B i ≤ (B_lev i : ℝ)) ∧
                (∀ i : ℕ, 1 ≤ i → 0 < T_lo_lev (i + 1)) ∧
                (∀ i : ℕ, 1 ≤ i → p.T_hi tHi₁ (i + 1) ≤ lam * T_lo_lev (i + 1)) ∧
                (∀ i : ℕ, 1 ≤ i → C₂ * lam < (U_lev (i + 1) : ℝ)) ∧
                (∀ i : ℕ, 1 ≤ i →
                  ∀ st : ColonyCellState (P_lev (i + 1)) (R_lev (i + 1)) (Ut_lev (i + 1)) (Wt_lev (i + 1))
                    Color3 (Mail_lev (i + 1)) (Pkt_lev (i + 1)),
                    st.kind.isNonGermLive → U_lev (i + 1) ≤ st.age) ∧
                (∀ i : ℕ, 1 ≤ i →
                  Sec10.HasRestorationProperty alphaW (B_lev i : ℝ) (p.T_hi tHi₁ i)
                    (p.eps (c_eps * ε) i) (Bad_lev i) ⟨H.Ω, H.μ, η_lev i⟩) ∧
                (∀ ω a,
                  IsGermLevelAt ColonyCellState.toCellView (B_lev 1) (η_lev 1 ω)
                    (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 ∧
                  HasColorAt ColonyCellState.toCellView (B_lev 1) (W_lev 1) (η_lev 1 ω)
                    (Set.Ico a (a + C₁ * (B_lev 1 : ℝ))) 0 blue) ∧
                (∀ i : ℕ, 1 ≤ i →
                  let t₁ := selfOrgTime C₂ (p.T_hi tHi₁) i
                  let T_hi_star := p.T_hi tHi₁ (i + 1)
                  let η_i := fun ω : FH.H.Ω => η_lev i (π ω)
                  let η_i1 := fun ω : FH.H.Ω => η_lev (i + 1) (π ω)
                  ∀ (n : ℕ) (a : Fin n → ℝ),
                    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → 3 * C₁ * (B_lev (i + 1) : ℝ) ≤ |a j₁ - a j₂|) →
                    ∃ (M_tile : Fin n → ℕ) (x₀ : Fin n → ℝ) (F₁ E_birth : Fin n → Set FH.H.Ω)
                      (W_rect : Fin n → SpaceTimeRect)
                      (m : Fin 3 → Fin n → ℕ)
                      (kc : ∀ (a_idx : Fin 3) (j : Fin n), Fin (m a_idx j) → ℕ)
                      (α : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → M_base.CondType)
                      (V : ∀ (a_idx : Fin 3) (j : Fin n) (c : Fin (m a_idx j)), Fin (kc a_idx j c) → SpaceTimeRect),
                      (Pairwise fun j₁ j₂ => Disjoint (W_rect j₁).toSet (W_rect j₂).toSet) ∧
                      (∀ j u, u ∈ (W_rect j).timeProj → 0 ≤ u) ∧
                      (∀ a_idx j c r, (V a_idx j c r).toSet ⊆ (W_rect j).toSet) ∧
                      (∀ a_idx j c, Pairwise fun r₁ r₂ => Disjoint (V a_idx j c r₁).toSet (V a_idx j c r₂).toSet) ∧
                      (∀ j ω, ω ∈ F₁ j → ∃ c, ∀ r, M_base.g (α 0 j c r) (V 0 j c r) (FH.H.η ω)) ∧
                      (∀ j, (∑ c : Fin (m 0 j), ∏ r : Fin (kc 0 j c), M_base.b (α 0 j c r)) ≤
                        4 * C₁ * C₂ * p.Q i * p.U' i * p.eps (c_eps * ε) i) ∧
                      (∀ j ω, ω ∈ badPairEvent ColonyCellState.toCellView (B_lev i) (W_lev i) C₁
                          blue η_i t₁ ∅ (M_tile j) (x₀ j) →
                        ∃ c, ∀ r, M_base.g (α 1 j c r) (V 1 j c r) (FH.H.η ω)) ∧
                      (∀ j, (∑ c : Fin (m 1 j), ∏ r : Fin (kc 1 j c), M_base.b (α 1 j c r)) ≤
                        (3 * C₁ * p.Q i * sigmaShift p.R i) ^ 2) ∧
                      (∀ j ω, ω ∈ E_birth j → ∃ c, ∀ r, M_base.g (α 2 j c r) (V 2 j c r) (FH.H.η ω)) ∧
                      (∀ j, (∑ c : Fin (m 2 j), ∏ r : Fin (kc 2 j c), M_base.b (α 2 j c r)) ≤
                        thetaShift p.R i) ∧
                      (∀ j ω, ω ∉ F₁ j →
                        (∃ a_bad : ℝ, ∀ r : Fin (M_tile j),
                          ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev i) (η_i ω)
                              (Set.Ico (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)))
                                       (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)) + C₁ * (B_lev i : ℝ))) t₁ ∧
                             HasColorAt ColonyCellState.toCellView (B_lev i) (W_lev i) (η_i ω)
                              (Set.Ico (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)))
                                       (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)) + C₁ * (B_lev i : ℝ))) t₁ blue) →
                          Set.Ico (x₀ j + (r.1 : ℝ) * (C₁ * (B_lev i : ℝ)))
                                  (x₀ j + ((r.1 + 1 : ℕ) : ℝ) * (C₁ * (B_lev i : ℝ))) ⊆
                            Set.Ico a_bad (a_bad + 4 * (C₁ * (B_lev i : ℝ)))) →
                        ω ∉ E_birth j →
                        HasColorAt ColonyCellState.toCellView (B_lev (i + 1)) (W_lev (i + 1)) (η_i1 ω)
                          (Set.Ico (a j) (a j + C₁ * (B_lev (i + 1) : ℝ))) (t₁ + C₂ * T_hi_star) blue) ∧
                      (∀ j ω, ω ∉ F₁ j →
                        ω ∉ badPairEvent ColonyCellState.toCellView (B_lev i) (W_lev i) C₁
                          blue η_i t₁ ∅ (M_tile j) (x₀ j) →
                        ω ∉ E_birth j → ∀ z : ℤ,
                        (η_i1 ω z (t₁ + C₂ * T_hi_star)).kind ≠ .vac →
                        (cellBody (B_lev (i + 1)) z ∩ Set.Ico (a j) (a j + C₁ * (B_lev (i + 1) : ℝ))).Nonempty →
                        ((η_i1 ω z (t₁ + C₂ * T_hi_star)).age : ℝ) * T_lo_lev (i + 1) ≤
                          C₂ * T_hi_star)) ∧
                1 ≤ l_org ∧
                xLo_org ≤ xHi_org ∧
                xHi_org - xLo_org ≤ cX_org * (B_lev l_org : ℝ) ∧
                (∀ i : ℕ, 1 ≤ i →
                  xLo_td i ≤ xHi_td i ∧ xHi_td i - xLo_td i ≤ cX_td * p.Q i * (B_lev i : ℝ) ∧
                  tLo_td i ≤ tHi_td i ∧ (alphaW - 1) * p.T_hi tHi₁ i / 2 ≤ tLo_td i ∧
                  tHi_td i - tLo_td i ≤ cT_td * p.U' i * p.T_hi tHi₁ i ∧
                  (∀ ω ∈ TD i, ∃ q ∈ damageSet (Bad_lev i) (η_lev i ω),
                    q.1 ∈ Set.Ico (xLo_td i) (xHi_td i) ∧ q.2 ∈ Set.Ioc (tLo_td i) (tHi_td i))) ∧
                (let Gk_zone : Set H.Ω :=
                  { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                             (Set.Ico xLo_org xHi_org) (selfOrgTime C₂ (p.T_hi tHi₁) l_org) ∧
                           HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                             (Set.Ico xLo_org xHi_org) (selfOrgTime C₂ (p.T_hi tHi₁) l_org) blue) }
                 (N = 0 →
                   ∃ (k : ℕ) (TopBad : Set H.Ω) (xLo_inf xHi_inf tLo_inf tHi_inf : ℝ),
                     1 ≤ k ∧
                     { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                       Gk_zone ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                     xLo_inf ≤ xHi_inf ∧ xHi_inf - xLo_inf ≤ cX_inf * (B_lev k : ℝ) ∧
                     tLo_inf ≤ tHi_inf ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_inf ∧
                     tHi_inf - tLo_inf ≤ cT_inf * p.T_hi tHi₁ k ∧
                     (∀ ω ∈ TopBad, ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                       q.1 ∈ Set.Ico xLo_inf xHi_inf ∧ q.2 ∈ Set.Ioc tLo_inf tHi_inf)) ∧
                 (N ≠ 0 → ∀ k : ℕ, 2 ≤ k → (N : ℝ) < 5 * p.B (k + 1) →
                   ∃ (TopBad : Set H.Ω) (xLo_fin xHi_fin tLo_fin tHi_fin : ℝ),
                     { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω (x : Site N) t')) } ⊆
                       Gk_zone ∪ TopBad ∪ ⋃ i ∈ Finset.Ico 1 k, TD i ∧
                     xLo_fin ≤ xHi_fin ∧
                     xHi_fin - xLo_fin ≤ cX_fin * (N : ℝ) ∧
                     xHi_fin - xLo_fin ≤
                       c₀_fin * (B_lev k : ℝ) + c_v_fin * (t' : ℝ) * ((B_lev k : ℝ) / p.T_hi tHi₁ k) ∧
                     tLo_fin ≤ tHi_fin ∧ (alphaW - 1) * p.T_hi tHi₁ k / 2 ≤ tLo_fin ∧
                     tHi_fin - tLo_fin ≤ (t' : ℝ) ∧
                     (∀ ω ∈ TopBad, ∃ q ∈ damageSet (Bad_lev k) (η_lev k ω),
                       q.1 ∈ Set.Ico xLo_fin xHi_fin ∧ q.2 ∈ Set.Ioc tLo_fin tHi_fin)))

def ScaledGeometricReliableCompHierarchy.ofUnscaled {A : Type} [Fintype A]
    {M : StandardComputingTr A} {slowdown : ℝ → ℝ → ℝ}
    (G : GeometricReliableCompHierarchy M slowdown) :
    ScaledGeometricReliableCompHierarchy M slowdown where
  c_eps := 1
  hc_eps := le_rfl
  R_min := G.R_min
  tHi₁ := G.tHi₁
  htHi₁ := G.htHi₁
  C₁ := G.C₁
  hC₁ := G.hC₁
  C₂ := G.C₂
  hC₂ := G.hC₂
  cX_org := G.cX_org
  hcX_org := G.hcX_org
  cX_td := G.cX_td
  hcX_td := G.hcX_td
  cT_td := G.cT_td
  hcT_td := G.hcT_td
  cX_inf := G.cX_inf
  hcX_inf := G.hcX_inf
  cT_inf := G.cT_inf
  hcT_inf := G.hcT_inf
  cX_fin := G.cX_fin
  hcX_fin := G.hcX_fin
  c₀_fin := G.c₀_fin
  hc₀_fin := G.hc₀_fin
  c_v_fin := G.c_v_fin
  hc_v_fin := G.hc_v_fin
  build := by
    intro p hp960 hpR hpShift hpcDam hpc0
    simpa only [one_mul] using G.build p hp960 hpR hpShift hpcDam hpc0

/-- Constructive reduction
`ScaledGeometricReliableCompHierarchy M slowdown → ScaledLemma_11_7_ReliableCompFamily M slowdown`! -/
noncomputable def ScaledGeometricReliableCompHierarchy.toScaledReliableCompFamily
    {A : Type} [Fintype A] {M : StandardComputingTr A} {slowdown : ℝ → ℝ → ℝ}
    (G : ScaledGeometricReliableCompHierarchy M slowdown) :
    ScaledLemma_11_7_ReliableCompFamily M slowdown :=
  let hTowerAll := inductive_isGermLevelBlueMod_tower (C₁_val := G.C₁) (C₂_val := G.C₂)
    (by linarith [G.hC₁]) (by linarith [G.hC₂]) 2
  { c_eps := G.c_eps
    hc_eps := G.hc_eps
    R_min := max G.R_min (Classical.choose hTowerAll)
    C_org := 2 * (G.cX_org + 2)
    hC_org := by linarith [G.hcX_org]
    C_td := (G.cX_td + 1) * (G.cT_td + 1)
    hC_td := by nlinarith [G.hcX_td, G.hcT_td]
    C_fin := max ((G.cX_inf + 1) * (G.cT_inf + 1)) (max (G.c₀_fin + G.c_v_fin + 1) (10 * G.cX_fin + 2))
    hC_fin := le_trans (by nlinarith [G.hcX_inf, G.hcT_inf]) (le_max_left _ _)
    build := by
      intro p hp960 hpR hpShift hpcDam hpc0
      have hc_pos : 0 < G.c_eps := by linarith [G.hc_eps]
      have hR_G : G.R_min ≤ p.R := le_trans (le_max_left _ _) hpR
      have hR_0 : Classical.choose hTowerAll ≤ p.R := le_trans (le_max_right _ _) hpR
      obtain ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, ε_sim, hc₁, hε_sim, hlen, hbuild⟩ :=
        G.build p hp960 hR_G hpShift hpcDam hpc0
      obtain ⟨ε_tower, hε_tower_pos, _, hTower⟩ := (Classical.choose_spec hTowerAll).2 p hR_0 hpShift
      refine ⟨Cap, Tr', input', output', s₀, setColor, ψ_star, c₁, min ε_sim (ε_tower / G.c_eps),
        hc₁, lt_min hε_sim (div_pos hε_tower_pos hc_pos), hlen, ?_⟩
      intro N ρ hN ε hε_pos hε_le H hPert hInit ζ hζ hζ0 t t' x hspace ht'
      have hcε_pos : 0 < G.c_eps * ε := mul_pos hc_pos hε_pos
      have hcε_tower : G.c_eps * ε ≤ ε_tower :=
        (le_div_iff₀' hc_pos).mp (le_trans hε_le (min_le_right _ _))
      obtain ⟨S_base, M_base, FH, π, P_lev, R_lev, Ut_lev, Wt_lev, Mail_lev, Pkt_lev,
              Bad_lev, B_lev, U_lev, W_lev, T_lo_lev, lam, η_lev, l_org, blue,
              xLo_org, xHi_org, TD, xLo_td, xHi_td, tLo_td, tHi_td,
              hμ_eq, hMeas, hStrong, hB_pos, hB_ge, hTlo_pos, hRatio, hU_big, hColonyNeedsU,
              hRestor, hInit1, hStepCauses, hl_org, hx_org_le, hx_org_w, hTD_geom, hInf, hFin⟩ :=
        hbuild N ρ hN ε hε_pos (le_trans hε_le (min_le_left _ _)) H hPert hInit ζ hζ hζ0 t t' x hspace ht'
      have hBlueFH := hTower hcε_pos hcε_tower hMeas hStrong
        P_lev R_lev Ut_lev Wt_lev Mail_lev Pkt_lev B_lev U_lev W_lev T_lo_lev G.tHi₁ lam blue
        (fun i ω => η_lev i (π ω))
        hB_pos hTlo_pos hRatio hU_big hColonyNeedsU (fun ω a => hInit1 (π ω) a) hStepCauses
      have hBlue_l : IsGermLevelBlueMod H.μ ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) G.C₁
          (sigmaShift p.R l_org) blue (η_lev l_org) Set.univ
          (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∅ := by
        intro m a ha_sub ha_sep
        have h1 := hBlueFH l_org hl_org m a ha_sub ha_sep
        have hEqSet : (π ⁻¹' ((∅ : Set H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue) })) =
          ((∅ : Set FH.H.Ω)ᶜ ∩ ⋂ i : Fin m,
            { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                     HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org (π ω))
                      (Set.Ico (a i) (a i + G.C₁ * (B_lev l_org : ℝ))) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue) }) := by
          ext ω; simp
        rw [← hμ_eq, hEqSet]
        exact h1
      obtain ⟨M_org, a_org, hM_org, hGlue_org⟩ :=
        org_zone_overlap_cover (V := ColonyCellState.toCellView) (hB_pos l_org hl_org)
          G.hC₁ G.hcX_org hx_org_le hx_org_w
          (W_l := W_lev l_org) (u_l := selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) (blue := blue)
      let Gk_zone : Set H.Ω :=
        { ω | ¬ (IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                   (Set.Ico xLo_org xHi_org) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                 HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                   (Set.Ico xLo_org xHi_org) (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue) }
      have hGk_sub : Gk_zone ⊆ (⋂ i : Fin M_org,
          { ω | IsGermLevelAt ColonyCellState.toCellView (B_lev l_org) (η_lev l_org ω)
                  (Set.Ico (a_org i) (a_org i + G.C₁ * (B_lev l_org : ℝ)))
                  (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) ∧
                HasColorAt ColonyCellState.toCellView (B_lev l_org) (W_lev l_org) (η_lev l_org ω)
                  (Set.Ico (a_org i) (a_org i + G.C₁ * (B_lev l_org : ℝ)))
                  (selfOrgTime G.C₂ (p.T_hi G.tHi₁) l_org) blue })ᶜ := by
        intro ω hbad hall
        exact hbad (hGlue_org (η_lev l_org ω) (fun i => Set.mem_iInter.mp hall i))
      have hGk_bd : (H.μ Gk_zone).toReal ≤ (2 * (G.cX_org + 2)) * thetaShift p.R 1 :=
        orgFailure_prob_le_of_isGermLevelBlueMod H.μ p hl_org (by linarith [G.hcX_org])
          hBlue_l a_org hM_org hGk_sub
      have hTD_bd : ∀ i : ℕ, 1 ≤ i →
          (H.μ (TD i)).toReal ≤ ((G.cX_td + 1) * (G.cT_td + 1)) * p.eps'' (G.c_eps * ε) i := by
        intro i hi1
        obtain ⟨hx_le, hx_w, ht_le, htLo, ht_h, hTrig⟩ := hTD_geom i hi1
        obtain ⟨K_td, c_td, hK_le, hc_t, hcov⟩ :=
          trickle_cylinder_restor_cover p hi1 (Nat.cast_pos.mpr (hB_pos i hi1))
            (p.T_hi_pos (by linarith [G.htHi₁]) i) G.hcX_td G.hcT_td
            hx_le hx_w ht_le htLo ht_h hTrig
        exact trickle_prob_le_of_restorCover p hcε_pos.le (hRestor i hi1) c_td hc_t hK_le hcov
      by_cases hN0 : N = 0
      · obtain ⟨k, TopBad, xLo_inf, xHi_inf, tLo_inf, tHi_inf, hk1, hSub,
                hx_le, hx_w, ht_le, htLo, ht_h, hTrig⟩ := hInf hN0
        obtain ⟨K_top, c_top, hK_top, hc_top, hcov_top⟩ :=
          topBad_inf_rect_restor_cover (Nat.cast_pos.mpr (hB_pos k hk1))
            (p.T_hi_pos (by linarith [G.htHi₁]) k) G.hcX_inf G.hcT_inf
            hx_le hx_w ht_le htLo ht_h hTrig
        have hK_le_Cfin : (K_top : ℝ) ≤
            max ((G.cX_inf + 1) * (G.cT_inf + 1)) (max (G.c₀_fin + G.c_v_fin + 1) (10 * G.cX_fin + 2)) :=
          hK_top.trans (le_max_left _ _)
        refine ⟨k, Gk_zone, TopBad, TD, hk1, hSub, hGk_bd,
          fun i hi => hTD_bd i (Finset.mem_Ico.mp hi).1, Or.inl ⟨hN0, ?_⟩⟩
        exact topBad_inf_prob_le_of_restorCover p hcε_pos.le (hRestor k hk1)
          c_top hc_top hK_le_Cfin hcov_top
      · obtain ⟨k, hk2, hNB⟩ := exists_reliableComp_level_fin_ge_two p N
        have hk1 : 1 ≤ k := by omega
        obtain ⟨TopBad, xLo_fin, xHi_fin, tLo_fin, tHi_fin, hSub,
                hx_le, hx_ring, hx_cone, ht_le, htLo, ht_h, hTrig⟩ := hFin hN0 k hk2 hNB
        obtain ⟨K_fin, c_fin, hK_fin, hc_fin, hcov_fin⟩ :=
          fin_reliableComp_cylinder_restor_cover_ge_two p hk2 G.htHi₁ (Nat.cast_nonneg t')
            hNB (hB_ge k hk1) G.hcX_fin G.hc₀_fin G.hc_v_fin
            hx_le hx_ring hx_cone ht_le htLo ht_h hTrig
        have hK_le_Cfin : (K_fin : ℝ) ≤
            max ((G.cX_inf + 1) * (G.cT_inf + 1)) (max (G.c₀_fin + G.c_v_fin + 1) (10 * G.cX_fin + 2)) *
              ((t' : ℝ) + 1) :=
          hK_fin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        refine ⟨k, Gk_zone, TopBad, TD, hk1, hSub, hGk_bd,
          fun i hi => hTD_bd i (Finset.mem_Ico.mp hi).1, Or.inr ⟨hN0, hNB, ?_⟩⟩
        exact finCone_prob_le_of_restorCover p hcε_pos.le (hRestor k hk1)
          c_fin hc_fin hK_le_Cfin hcov_fin }

/-- **All Four Reliable-Computation Headline Theorems (`Theorem 3.4` & `Theorem 6.1`, public & paper)
directly from `ScaledGeometricReliableCompHierarchy`!** -/
theorem theorem_3_4_and_6_1_of_scaledGeometricReliableComp
    (Hpub : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledGeometricReliableCompHierarchy M h1)
    (Hpap : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
      ScaledGeometricReliableCompHierarchy M h1Paper) :
    Theorem_3_4_Stmt ∧
    Sec21.Theorem_3_4_PaperStmt ∧
    Sec21.Theorem_6_1_FinStmtLarge h1 Sec06.finiteErrRate ∧
    Sec21.Theorem_6_1_FinStmtLarge Sec21.h1Paper Sec21.finiteErrRatePaper :=
  ⟨theorem_3_4_of_scaled_lemma_11_7 (fun A _ M => (Hpub A M).toScaledReliableCompFamily),
   theorem_3_4_paper_of_scaled_lemma_11_7 (fun A _ M => (Hpap A M).toScaledReliableCompFamily),
   theorem_6_1_fin_large_of_scaled_lemma_11_7 (fun A _ M => (Hpub A M).toScaledReliableCompFamily),
   theorem_6_1_paper_fin_large_of_scaled_lemma_11_7 (fun A _ M => (Hpap A M).toScaledReliableCompFamily)⟩

/-- **Unified Scaled Pure-Geometric Hook Bundle (`ScaledGeometricAllHooks`):**
Directly accepts base-level `2 * ε` (or any `c_eps ≥ 1`) restoration rates from
`Sec10Base.discBase_hasRestorationProperty` and `Sec21.SelfOrgHooks.discBase_hasRestorationProperty_of_tvPerturbation`
across all discrete branches (`Theorems 3.1, 3.3, 3.4, 6.1`) alongside continuous `Theorem 3.2`! -/
structure ScaledGeometricAllHooks where
  discSelfOrg : ScaledDiscreteGeometricColonyHierarchy
  contSelfOrg : ContinuousGeometricColonyHierarchy
  stringStore : ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
    ScaledGeometricStringStorageHierarchy Alph
  reliableComp : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    ScaledGeometricReliableCompHierarchy M h1
  reliableCompPaper : ∀ (A : Type) [Fintype A] (M : StandardComputingTr A),
    ScaledGeometricReliableCompHierarchy M h1Paper

def ScaledGeometricAllHooks.ofUnscaled (H : GeometricAllHooks) : ScaledGeometricAllHooks where
  discSelfOrg := .ofUnscaled H.discSelfOrg
  contSelfOrg := H.contSelfOrg
  stringStore := fun Alph _ _ => .ofUnscaled (H.stringStore Alph)
  reliableComp := fun A _ M => .ofUnscaled (H.reliableComp A M)
  reliableCompPaper := fun A _ M => .ofUnscaled (H.reliableCompPaper A M)

/-- **GRAND MASTER THEOREM FROM SCALED PURE-GEOMETRIC HOOKS (`all_main_theorems_of_scaledGeometricHooks`):**
Discharges ALL 12 headline theorems of Peter Gács's paper directly from `ScaledGeometricAllHooks`
(accepting `2 * ε` base-level restoration rates via `c_eps = 2` with ZERO loss of any inequality)! -/
theorem all_main_theorems_of_scaledGeometricHooks (H : ScaledGeometricAllHooks) :
    Theorem_3_1_InfStmt ∧
    Sec21.Theorem_3_1_FinStmtLarge ∧
    Sec21.Theorem_3_2_Stmt ∧
    Theorem_3_3_InfStmt ∧
    Sec21.Theorem_3_3_FinStmtLarge ∧
    Theorem_3_4_Stmt ∧
    Sec21.Theorem_3_4_PaperStmt ∧
    Sec21.Theorem_6_1_FinStmtLarge h1 Sec06.finiteErrRate ∧
    Sec21.Theorem_6_1_FinStmtLarge Sec21.h1Paper Sec21.finiteErrRatePaper ∧
    Sec04.IsIntrinsicallyUniversal Sec04.UnivTr ∧
    Sec06.GacsReif.Proposition_6_15_Measurable_Stmt ∧
    ¬ Sec06.Proposition_6_15_Stmt := by
  have h31 := theorem_3_1_of_scaledDiscreteGeometric H.discSelfOrg
  have h32 := H.contSelfOrg.toTheorem_3_2
  have h33 := theorem_3_3_of_scaledGeometricStringStorage H.stringStore
  have h3461 := theorem_3_4_and_6_1_of_scaledGeometricReliableComp H.reliableComp H.reliableCompPaper
  exact ⟨h31.1, h31.2, h32, h33.1, h33.2, h3461.1, h3461.2.1, h3461.2.2.1, h3461.2.2.2,
    Sec04.theorem_4_1, Sec06.GacsReif.proposition_6_15_measurable, Sec06.erratum_proposition_6_15_false⟩

end EpsRescaling

end Gacs.Sec10Discrete
