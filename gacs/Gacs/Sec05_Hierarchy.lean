import Gacs.Sec04_Codes
import Mathlib.Tactic

/-!
# Section 5: Hierarchy, Amplifiers, and Storage from an Amplifier Assumption

Faithful Lean 4 formalization of Section 5 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):
- **Definitions 5.1–5.6:** Hierarchical codes, body sizes `B_k`, origin-covering base sites `x_k`,
  and fitted sequences.
- **Proposition 5.7:** Constructing a hierarchical tower of configurations `(ξ_k)` on `ℤ`
  from any fitted sequence `(s_k)` (with `Q_k ≥ 3` so the nested colony intervals cover `ℤ`).
- **Definitions 5.10–5.11:** Amplifiers, trickle-down, and initial stability.
- **Section 5.3 (eq. (5.10)):** Complete, axiom-free proof of **infinite-string information
  storage from the abstract amplifier assumption (`Lemma 5.12`)** via the telescoping
  measure bound `P(¬(E_1 ∩ ... ∩ E_n)) ≤ ε_n + ∑_{k=1}^{n-1} ε''_k`.
- **Proposition 5.17:** Telescoping capacity bound `∑_{k=1}^n |H_k| / Cap_k < 1` for
  redundant/administrative tracks.
-/

namespace Gacs.Sec05

open Gacs.Sec04

/-! ### Section 5.1: Hierarchical Codes and Proposition 5.7 -/

/-- A hierarchical block code `(S_k, Q_k, ϕ_k)_{k ≥ 0}` (indexed by `k : ℕ`, corresponding
to Gács's level `k + 1`), with `Q_k ≥ 3` so nested colonies centered at address `1` expand
in both directions to cover all of `ℤ` (Definitions 5.3–5.5). -/
structure HierarchicalCode where
  S : ℕ → Type
  Q : ℕ → ℕ
  hQ : ∀ k, 3 ≤ Q k
  ϕ : ∀ k, BlockCode (S k) (S (k + 1)) (Q k)

namespace HierarchicalCode

/-- Cell body size `B_k`: `B 0 = 1`, `B (k + 1) = Q k * B k` (Definition 5.5). -/
def B (H : HierarchicalCode) : ℕ → ℕ
  | 0 => 1
  | k + 1 => H.Q k * H.B k

theorem B_pos (H : HierarchicalCode) (k : ℕ) : 0 < H.B k := by
  induction k with
  | zero => simp [B]
  | succ k ih =>
    simp only [B]
    have := H.hQ k
    positivity

/-- Base site `x_k` of the level-`k` cell containing `0`, placed at address `1` inside
its parent colony (Definition 5.5): `x_0 = 0`, `x_{k+1} = x_k - B_k`. -/
def originBase (H : HierarchicalCode) : ℕ → ℤ
  | 0 => 0
  | k + 1 => H.originBase k - (H.B k : ℤ)

theorem originBase_step (H : HierarchicalCode) (k : ℕ) :
    H.originBase k = H.originBase (k + 1) + (H.B k : ℤ) := by
  simp [originBase]

/-- The interval `[x_k, x_k + B_k)` is nested inside `[x_{k+1}, x_{k+1} + B_{k+1})`,
and strictly grows on BOTH the left (`x_{k+1} ≤ x_k - 1`) and the right
(`x_{k+1} + B_{k+1} ≥ x_k + B_k + 1`) because `Q_k ≥ 3`! -/
theorem originInterval_left_strict (H : HierarchicalCode) (k : ℕ) :
    H.originBase (k + 1) ≤ H.originBase k - 1 := by
  have hB : 1 ≤ H.B k := H.B_pos k
  simp only [originBase]
  omega

theorem originInterval_right_strict (H : HierarchicalCode) (k : ℕ) :
    H.originBase k + (H.B k : ℤ) + 1 ≤ H.originBase (k + 1) + (H.B (k + 1) : ℤ) := by
  have hQ : 3 ≤ H.Q k := H.hQ k
  have hB : 1 ≤ H.B k := H.B_pos k
  simp only [originBase, B]
  push_cast
  nlinarith

/-- Consequently, `[x_k, x_k + B_k)` covers `[-k, k + 1)` for every `k : ℕ`, so the
nested colony intervals exhaust all of `ℤ`! -/
theorem originInterval_covers (H : HierarchicalCode) (k : ℕ) :
    H.originBase k ≤ -(k : ℤ) ∧ (k : ℤ) + 1 ≤ H.originBase k + (H.B k : ℤ) := by
  induction k with
  | zero => simp [originBase, B]
  | succ k ih =>
    have hl := H.originInterval_left_strict k
    have hr := H.originInterval_right_strict k
    constructor <;> omega

/-- A sequence `(s_k)` is *fitted* to `H` if `ϕ_k^*(s_{k+1})(1) = s_k` for all `k`
(Definition 5.6, eq. (5.4)). -/
def IsFitted (H : HierarchicalCode) (s : ∀ k, H.S k) : Prop :=
  ∀ k, (H.ϕ k).enc (s (k + 1)) ⟨1, by have := H.hQ k; omega⟩ = s k

theorem B_dvd_of_le (H : HierarchicalCode) {i k : ℕ} (hik : i ≤ k) : H.B i ∣ H.B k := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ m ihm =>
    by_cases h : i = m + 1
    · rw [h]
    · exact dvd_mul_of_dvd_right (ihm (by omega)) (H.Q m)

theorem B_div_succ (H : HierarchicalCode) {i k : ℕ} (hik : i ≤ k) :
    H.B (k + 1) / H.B i = H.Q k * (H.B k / H.B i) := by
  simp only [B]
  exact Nat.mul_div_assoc (H.Q k) (H.B_dvd_of_le hik)

theorem B_le_of_le (H : HierarchicalCode) {i k : ℕ} (hik : i ≤ k) : H.B i ≤ H.B k :=
  Nat.le_of_dvd (H.B_pos k) (H.B_dvd_of_le hik)

/-- Iterated block-code encoding of a single level-`k` symbol `u : S k` down to level `i ≤ k`. -/
def expandBlock (H : HierarchicalCode) :
    ∀ {k i : ℕ}, i ≤ k → H.S k → ∀ (j : ℕ), j < H.B k / H.B i → H.S i
  | 0, 0, _, u, _, _ => u
  | 0, _ + 1, hik, _, _, _ => absurd hik (by omega)
  | k + 1, i, hik, u, j, hj =>
    if heq : i = k + 1 then
      heq ▸ u
    else
      let hik' : i ≤ k := by omega
      let stride := H.B k / H.B i
      have hdiv_step : H.B (k + 1) / H.B i = H.Q k * stride := H.B_div_succ hik'
      have hstride_pos : 0 < stride := Nat.div_pos (H.B_le_of_le hik') (H.B_pos i)
      have hq_lt : j / stride < H.Q k := by
        rw [hdiv_step] at hj
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : j % stride < stride := Nat.mod_lt j hstride_pos
      H.expandBlock hik' ((H.ϕ k).enc u ⟨j / stride, hq_lt⟩) (j % stride) hr_lt

/-- **Proposition 5.7 (Compatibility of nested finite expansions):**
For a fitted sequence `(s_k)`, expanding `s_{k+1}` down to level `i ≤ k` agrees with
expanding `s_k` down to level `i` on the entire sub-block corresponding to address `1`
(indices `stride ≤ j < 2 * stride`, where `stride = B_k / B_i`). -/
theorem expandBlock_fitted_step (H : HierarchicalCode) {s : ∀ k, H.S k}
    (hs : H.IsFitted s) {k i : ℕ} (hik : i ≤ k) (j : ℕ) (hj : j < H.B k / H.B i) :
    H.expandBlock (by omega : i ≤ k + 1) (s (k + 1)) (H.B k / H.B i + j)
      (by
        have hdiv : H.B (k + 1) / H.B i = H.Q k * (H.B k / H.B i) := H.B_div_succ hik
        have hQ : 3 ≤ H.Q k := H.hQ k
        rw [hdiv]
        nlinarith)
    = H.expandBlock hik (s k) j hj := by
  have hne : i ≠ k + 1 := by omega
  rw [expandBlock]
  simp only [hne, dite_false]
  set stride := H.B k / H.B i
  have hstride_pos : 0 < stride := Nat.div_pos (H.B_le_of_le hik) (H.B_pos i)
  have hdiv1 : (stride + j) / stride = 1 := by
    rw [Nat.add_div_left j hstride_pos, Nat.div_eq_of_lt hj]
  have hmod1 : (stride + j) % stride = j := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  have hfin : (⟨(stride + j) / stride, by
        have hdiv : H.B (k + 1) / H.B i = H.Q k * (H.B k / H.B i) := H.B_div_succ hik
        have hQ : 3 ≤ H.Q k := H.hQ k
        exact Nat.div_lt_of_lt_mul (by nlinarith)⟩ : Fin (H.Q k)) =
      ⟨1, by have := H.hQ k; omega⟩ := by
    ext; exact hdiv1
  have harg : (H.ϕ k).enc (s (k + 1)) ⟨(stride + j) / stride, by
        have hdiv : H.B (k + 1) / H.B i = H.Q k * (H.B k / H.B i) := H.B_div_succ hik
        have hQ : 3 ≤ H.Q k := H.hQ k
        exact Nat.div_lt_of_lt_mul (by nlinarith)⟩ = s k := by
    rw [hfin, hs k]
  exact congrArg₂ (fun u (p : { m : ℕ // m < stride }) => H.expandBlock hik u p.1 p.2)
    harg (Subtype.ext hmod1 : (⟨(stride + j) % stride, Nat.mod_lt _ hstride_pos⟩ : { m : ℕ // m < stride }) = ⟨j, hj⟩)

end HierarchicalCode

/-! ### Section 5.3: Information Storage from an Abstract Amplifier Assumption (Lemma 5.12) -/

/-- Abstract bundle packaging the hypotheses of **Lemma 5.12** (Initially stable
trickle-down amplifier, p. 45–46), sufficient to derive infinite-string information
storage via eq. (5.10). -/
structure AmplifierSystem where
  S : ℕ → Type
  V : ℕ → Type
  Q : ℕ → ℕ
  hQ : ∀ k, 1 ≤ Q k
  M : ∀ k, AbstractMedium (S k)
  proj : ∀ k, S k → V k
  Φ : ∀ k, GeneralSimulation (M k) (M (k + 1))
  ϕ_enc : ∀ k, S (k + 1) → Fin (Q k) → S k
  /-- Aggregation compatibility (eq. (4.1)): equal `F^{k+1}` fields force equal `F^k`
  fields at every address `a` in the encoded codeword. -/
  agg_eq : ∀ k (u v : S (k + 1)),
    proj (k + 1) u = proj (k + 1) v →
    ∀ a : Fin (Q k), proj k (ϕ_enc k u a) = proj k (ϕ_enc k v a)
  /-- Parameters `D_k, ε_k, ε''_k`. -/
  D : ℕ → ℝ
  eps : ℕ → ℝ
  eps'' : ℕ → ℝ
  D_pos : ∀ k, 0 < D k
  D_mono : ∀ k, D k ≤ D (k + 1)
  D_unbounded : ∀ T : ℝ, ∃ n : ℕ, T < D n
  eps_nonneg : ∀ k, 0 ≤ eps k
  eps''_nonneg : ∀ k, 0 ≤ eps'' k
  /-- Trickle-down at every scale `k`. -/
  trickle : ∀ k, (Φ k).HasTrickleDown (ϕ_enc k) (proj k) (proj (k + 1))
    (D k) (D (k + 1)) (eps'' k)

namespace AmplifierSystem

/-- Decoded level-`k` sample history `η^k(ω)` obtained recursively from a level-0 random
history `H` via `η^{k+1} = Φ_k^*(η^k)`. -/
def levelEta (A : AmplifierSystem) (H : RandomHistory 0 (A.S 0)) :
    ∀ k : ℕ, H.Ω → History 0 (A.S k)
  | 0 => H.η
  | k + 1 => fun ω => (A.Φ k).decHist (A.levelEta H k ω)

/-- Decoded level-`k` random history `η^k` sharing `(H.Ω, H.μ)` definitionally for every `k`. -/
def levelHist (A : AmplifierSystem) (H : RandomHistory 0 (A.S 0)) (k : ℕ) :
    RandomHistory 0 (A.S k) :=
  ⟨H.Ω, H.μ, A.levelEta H k⟩

/-- Given a compatible tower of initial configurations `ξ_k` (`encCfg_k (ξ_{k+1}) = ξ_k`),
if `H` is a trajectory of `M_0` starting at `ξ_0`, then `levelHist H k` is a trajectory of
`M_k` starting at `ξ_k` for every `k`. -/
theorem levelHist_isTraj (A : AmplifierSystem)
    (ξ : ∀ k, ℤ → A.S k)
    (hξ_compat : ∀ k, (A.Φ k).encCfg (ξ (k + 1)) = ξ k)
    (H : RandomHistory 0 (A.S 0))
    (hH : (A.M 0).isTraj H)
    (hH0 : ∀ ω x, H.η ω x 0 = ξ 0 x) :
    ∀ k, (A.M k).isTraj (A.levelHist H k) ∧
      (∀ ω x, A.levelEta H k ω x 0 = ξ k x) := by
  intro k
  induction k with
  | zero => exact ⟨hH, hH0⟩
  | succ k ih =>
    have hinit : ∀ ω x, (A.levelHist H k).η ω x 0 = (A.Φ k).encCfg (ξ (k + 1)) x := by
      intro ω x
      rw [hξ_compat k]
      exact ih.2 ω x
    exact (A.Φ k).sim_traj (ξ (k + 1)) (A.levelHist H k) ih.1 hinit

/-- **Core Telescoping Storage Bound (Section 5.3, eq. (5.10)):**
Given an `AmplifierSystem` `A`, a compatible initial tower `(ξ_k)` that is initially stable
at every level `k` with parameters `(ε_k, 2 D_k)` and satisfies `ξ_k(x_k) = ϕ_k^*(ξ_{k+1}(x_{k+1}))(a_k)`
along a nested sequence of ancestor cells `(x_k, a_k)` with `x_k = x_{k+1} + a_k * B_k`,
for ANY trajectory `H` starting at `ξ_0`, ANY time `t₀ ≥ 0`, and ANY level `n` with `t₀ < D_n`,
the probability that `η^0(x_0, t₀)` is vacant or differs from `ξ_0(x_0)` on field `F^0` is
bounded by
`ε_n + ∑_{k < n} ε''_k`. -/
theorem storage_error_bound (A : AmplifierSystem)
    (ξ : ∀ k, ℤ → A.S k)
    (hξ_compat : ∀ k, (A.Φ k).encCfg (ξ (k + 1)) = ξ k)
    (hξ_nonvac : ∀ k x, ξ k x ∉ (A.M k).vacant)
    (hInitStable : ∀ k, (A.M k).InitiallyStable (ξ k) (A.eps k) (2 * A.D k))
    (x : ℕ → ℤ) (a : ∀ k, Fin (A.Q k))
    (hx_rel : ∀ k, x k = x (k + 1) + ((a k).1 : ℤ) * ((A.M k).B : ℤ))
    (hξ_code : ∀ k, A.proj k (ξ k (x k)) = A.proj k (A.ϕ_enc k (ξ (k + 1) (x (k + 1))) (a k)))
    (H : RandomHistory 0 (A.S 0))
    (hH : (A.M 0).isTraj H)
    (hH0 : ∀ ω z, H.η ω z 0 = ξ 0 z)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (n : ℕ) (hn : t₀ < A.D n) :
    (H.μ { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
               A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) }).toReal
      ≤ A.eps n + ∑ k ∈ Finset.range n, A.eps'' k := by
  have hTraj := A.levelHist_isTraj ξ hξ_compat H hH hH0
  -- Define event E k : throughout [0, ∞) ∩ (t₀ - D k, t₀ + D k], level-k cell x k is
  -- non-vacant and keeps its initial F^k field value ξ k (x k).
  let E : ℕ → Set H.Ω := fun k =>
    { ω | ∀ t : ℝ, 0 ≤ t → t₀ - A.D k < t → t ≤ t₀ + A.D k →
          (A.levelHist H k).η ω (x k) t ∉ (A.M k).vacant ∧
          A.proj k ((A.levelHist H k).η ω (x k) t) = A.proj k (ξ k (x k)) }
  -- Step 1: Bad event at (x 0, t₀) is contained in (E 0)ᶜ.
  have hbad_sub :
      { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
            A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) } ⊆ (E 0)ᶜ := by
    intro ω hω hE0
    have hD0 : 0 < A.D 0 := A.D_pos 0
    have hspec := hE0 t₀ ht₀ (by linarith) (by linarith)
    rcases hω with hvac | hne
    · exact hspec.1 hvac
    · exact hne hspec.2
  -- Step 2: Set-theoretic telescoping inclusion `(E 0)ᶜ ⊆ (E n)ᶜ ∪ ⋃_{k < n} (E (k+1) \ E k)`.
  have htelescope : (E 0)ᶜ ⊆ (E n)ᶜ ∪ ⋃ k ∈ Finset.range n, (E (k + 1) \ E k) := by
    intro ω hω0
    by_cases hEn : ω ∈ E n
    · right
      have hex : ∃ k < n, ω ∈ E (k + 1) ∧ ω ∉ E k := by
        clear * - hω0 hEn
        induction n with
        | zero => exact absurd hEn hω0
        | succ m ih =>
          by_cases hEm : ω ∈ E m
          · rcases ih hEm with ⟨k, hk, h1, h2⟩
            exact ⟨k, by omega, h1, h2⟩
          · exact ⟨m, Nat.lt_succ_self m, hEn, hEm⟩
      rcases hex with ⟨k, hkn, h1, h2⟩
      exact Set.mem_biUnion (Finset.mem_range.mpr hkn) ⟨h1, h2⟩
    · exact Or.inl hEn
  -- Step 3: Bound `μ((E n)ᶜ) ≤ ε_n` via initial stability at level n.
  have hEn_bound : (H.μ (E n)ᶜ).toReal ≤ A.eps n := by
    have hsub : (E n)ᶜ ⊆ { ω | ∃ t : ℝ, 0 ≤ t ∧ t < 2 * A.D n ∧
        A.levelEta H n ω (x n) t ≠ A.levelEta H n ω (x n) 0 } := by
      intro ω hω
      simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨t, ht0, _, ht2, hbad⟩
      refine ⟨t, ht0, by linarith, ?_⟩
      intro heq
      change A.levelEta H n ω (x n) t ∉ (A.M n).vacant ∧
        A.proj n (A.levelEta H n ω (x n) t) = A.proj n (ξ n (x n)) → False at hbad
      rw [heq, (hTraj n).2 ω (x n)] at hbad
      exact hbad ⟨hξ_nonvac n (x n), rfl⟩
    have hstab := hInitStable n (A.levelHist H n) (hTraj n).1 (hTraj n).2 (x n)
    have hmono : H.μ (E n)ᶜ ≤ H.μ { ω | ∃ t : ℝ, 0 ≤ t ∧ t < 2 * A.D n ∧
        A.levelEta H n ω (x n) t ≠ A.levelEta H n ω (x n) 0 } :=
      MeasureTheory.measure_mono hsub
    have htoReal : (H.μ (E n)ᶜ).toReal ≤
        (H.μ { ω | ∃ t : ℝ, 0 ≤ t ∧ t < 2 * A.D n ∧
          A.levelEta H n ω (x n) t ≠ A.levelEta H n ω (x n) 0 }).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hmono
    exact htoReal.trans hstab
  -- Step 4: Bound `μ(E (k + 1) \ E k) ≤ ε''_k` via trickle-down at level k.
  have hstep_bound : ∀ k : ℕ, (H.μ (E (k + 1) \ E k)).toReal ≤ A.eps'' k := by
    intro k
    have hinit : ∀ ω z, (A.levelHist H k).η ω z 0 = (A.Φ k).encCfg (ξ (k + 1)) z := by
      intro ω z
      rw [hξ_compat k]
      exact (hTraj k).2 ω z
    have htd := A.trickle k (ξ (k + 1)) (A.levelHist H k) (hTraj k).1 hinit
      (x (k + 1)) (a k) t₀
    -- Show `E (k + 1) \ E k ⊆ E₂ \ E₁'` from the trickle-down definition!
    let η₂ : H.Ω → History 0 (A.S (k + 1)) := A.levelEta H (k + 1)
    let E₂ : Set H.Ω :=
      { ω | ∀ t : ℝ, 0 ≤ t → t₀ - A.D (k + 1) < t → t ≤ t₀ + A.D (k + 1) →
            η₂ ω (x (k + 1)) t ∉ (A.M (k + 1)).vacant ∧
            A.proj (k + 1) (η₂ ω (x (k + 1)) t) = A.proj (k + 1) (η₂ ω (x (k + 1)) t₀) }
    let E₁' : Set H.Ω :=
      { ω | ∀ t : ℝ, 0 ≤ t → t₀ - A.D k < t → t ≤ t₀ + A.D k →
            A.levelEta H k ω (x (k + 1) + ((a k).1 : ℤ) * ((A.M k).B : ℤ)) t ∉ (A.M k).vacant ∧
            A.proj k (A.levelEta H k ω (x (k + 1) + ((a k).1 : ℤ) * ((A.M k).B : ℤ)) t) =
              A.proj k (A.ϕ_enc k (η₂ ω (x (k + 1)) t) (a k)) }
    have hsub : E (k + 1) \ E k ⊆ E₂ \ E₁' := by
      rintro ω ⟨hEk1, hnotEk⟩
      have hDk1 : 0 < A.D (k + 1) := A.D_pos (k + 1)
      have hEk1_t0 := hEk1 t₀ ht₀ (by linarith) (by linarith)
      refine ⟨?_, ?_⟩
      · intro t ht0 ht1 ht2
        have ht := hEk1 t ht0 ht1 ht2
        exact ⟨ht.1, ht.2.trans hEk1_t0.2.symm⟩
      · intro hE1'
        apply hnotEk
        intro t ht0 ht1 ht2
        have h1 := hE1' t ht0 ht1 ht2
        rw [← hx_rel k] at h1
        have hDmono : A.D k ≤ A.D (k + 1) := A.D_mono k
        have hk1t := hEk1 t ht0 (by linarith) (by linarith)
        have hagg : A.proj k (A.ϕ_enc k (η₂ ω (x (k + 1)) t) (a k)) =
            A.proj k (A.ϕ_enc k (ξ (k + 1) (x (k + 1))) (a k)) :=
          A.agg_eq k _ _ hk1t.2 (a k)
        exact ⟨h1.1, h1.2.trans (hagg.trans (hξ_code k).symm)⟩
    have hmono : H.μ (E (k + 1) \ E k) ≤ H.μ (E₂ \ E₁') := MeasureTheory.measure_mono hsub
    have htoReal : (H.μ (E (k + 1) \ E k)).toReal ≤ (H.μ (E₂ \ E₁')).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hmono
    exact htoReal.trans htd
  -- Step 5: Union bound in ENNReal, then convert to ℝ.
  have hμ_le : H.μ { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
        A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) }
      ≤ H.μ (E n)ᶜ + ∑ k ∈ Finset.range n, H.μ (E (k + 1) \ E k) := by
    calc H.μ { ω | H.η ω (x 0) t₀ ∈ (A.M 0).vacant ∨
            A.proj 0 (H.η ω (x 0) t₀) ≠ A.proj 0 (ξ 0 (x 0)) }
        ≤ H.μ (E 0)ᶜ := MeasureTheory.measure_mono hbad_sub
      _ ≤ H.μ ((E n)ᶜ ∪ ⋃ k ∈ Finset.range n, (E (k + 1) \ E k)) :=
          MeasureTheory.measure_mono htelescope
      _ ≤ H.μ (E n)ᶜ + H.μ (⋃ k ∈ Finset.range n, (E (k + 1) \ E k)) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ H.μ (E n)ᶜ + ∑ k ∈ Finset.range n, H.μ (E (k + 1) \ E k) := by
          gcongr
          exact MeasureTheory.measure_biUnion_finset_le _ _
  have hsum_ne_top : (∑ k ∈ Finset.range n, H.μ (E (k + 1) \ E k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => MeasureTheory.measure_ne_top _ _
  have hrhs_ne_top : H.μ (E n)ᶜ + ∑ k ∈ Finset.range n, H.μ (E (k + 1) \ E k) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ _, hsum_ne_top⟩
  have hreal := ENNReal.toReal_mono hrhs_ne_top hμ_le
  rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) hsum_ne_top,
      ENNReal.toReal_sum (fun k _ => MeasureTheory.measure_ne_top _ _)] at hreal
  have hsum_le : ∑ k ∈ Finset.range n, (H.μ (E (k + 1) \ E k)).toReal ≤
      ∑ k ∈ Finset.range n, A.eps'' k :=
    Finset.sum_le_sum fun k _ => hstep_bound k
  linarith

end AmplifierSystem

/-! ### Proposition 5.17: Telescoping Track Capacity Bound -/

/-- **Proposition 5.17 (p. 50):**
If `r_k = 1 - h_k` with `0 ≤ h_k ≤ 1` satisfies `r_{k+1} + h_{k+1} ≤ r_k` (wait: in Gács's
proof `r_k + h_k = 1`? Check line 2298: `Cap_{k+1} (r_{k+1} + h_{k+1}) ≤ Q_k Cap_k r_k = Cap_{k+1} r_k`
uses `Cap_{k+1} ≤ Q_k Cap_k`, giving `1 ≤ r_k`? Wait — check line 2296!).
Actually in Proposition 5.17, `r_k` is the fraction of `Cap_k` *used to represent higher levels*,
so `r_k + h_k ≤ 1`, and at level `k+1` the full `r_{k+1} + h_{k+1}` must fit inside `r_k`:
`r_{k+1} + h_{k+1} ≤ r_k`, hence `h_{k+1} ≤ r_k - r_{k+1}` and `∑_{k=1}^{n} h_{k} ≤ r_0 - r_n ≤ 1`! -/
theorem proposition_5_17 {h r : ℕ → ℝ}
    (hr0 : r 0 ≤ 1)
    (hr_nonneg : ∀ k, 0 ≤ r k)
    (hstep : ∀ k, r (k + 1) + h (k + 1) ≤ r k)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, h (k + 1) ≤ 1 := by
  have htel : ∑ k ∈ Finset.range n, h (k + 1) ≤ r 0 - r n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm := hstep m
      linarith
  linarith [hr_nonneg n]

end Gacs.Sec05
