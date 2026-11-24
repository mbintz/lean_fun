import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Mathlib.Tactic

/-!
# Section 4: Codes, Media, and Simulations

Faithful Lean 4 formalization of Section 4 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):
- **Definitions 4.1–4.3:** Colonies, addresses, work periods.
- **Definitions 4.5, 4.9, 4.10, 4.15:** Codes on strings, block codes, aggregating a field,
  controlling an address, overlap-free block codes.
- **Section 4.3 & Definitions 4.11–4.18:** Generalized cellular automata (media), cell bodies,
  non-overlapping configurations, block codes on configurations, and **Proposition 4.17**.
- **Definitions 4.23–4.26:** General simulations, local simulations, trickle-down, and
  initial stability.
-/

namespace Gacs.Sec04

/-- A code `ϕ = (ϕ_*, ϕ^*)` between sets `R` and `S` with distinguished vacant states
and special vacant symbol `vac ∈ vacant` (Definition 4.5). -/
structure Code (R S : Type*) where
  enc : R → S
  dec : S → R
  vacant : Set R
  vac : R
  vac_mem : vac ∈ vacant
  dec_enc : ∀ r : R, dec (enc r) = r

namespace Code

/-- An element `s ∈ S` is *accepted* by `ϕ` if `ϕ^*(s) ≠ Vac` (Definition 4.5). -/
def accepted {R S : Type*} (ϕ : Code R S) (s : S) : Prop :=
  ϕ.dec s ≠ ϕ.vac

/-- Composition of two codes `(ϕ ∘ ψ)_* = ϕ_* ∘ ψ_*`, `(ϕ ∘ ψ)^* = ψ^* ∘ ϕ^*`
(Definition 5.1, placed here for reuse). -/
def comp {R S T : Type*} (ϕ : Code S T) (ψ : Code R S) : Code R T where
  enc r := ϕ.enc (ψ.enc r)
  dec t := ψ.dec (ϕ.dec t)
  vacant := ψ.vacant
  vac := ψ.vac
  vac_mem := ψ.vac_mem
  dec_enc r := by simp [ϕ.dec_enc, ψ.dec_enc]

end Code

/-- A block code of block size `Q` encoding symbols of `S₂` as length-`Q` blocks of `S₁`
(Definition 4.5). -/
abbrev BlockCode (S₁ S₂ : Type*) (Q : ℕ) : Type _ :=
  Code S₂ (Fin Q → S₁)

/-- A block code `ϕ` is *overlap-free* if two accepted length-`Q` windows inside a common
string cannot overlap nontrivially (Definition 4.15). -/
def BlockCode.OverlapFree {S₁ S₂ : Type*} {Q : ℕ} (ϕ : BlockCode S₁ S₂ Q) : Prop :=
  ∀ (w : ℤ → S₁) (x y : ℤ),
    ϕ.accepted (fun i : Fin Q => w (x + i.1)) →
    ϕ.accepted (fun i : Fin Q => w (y + i.1)) →
    x ≠ y → (Q : ℤ) ≤ |x - y|

/-- Field aggregation property (Definition 4.9): `ϕ` aggregates field `F₁` of `S₁` into
field `F₂` of `S₂` if `ϕ^*(s).F₂` is determined coordinatewise by `(s(0).F₁, ..., s(Q-1).F₁)`. -/
def BlockCode.Aggregates {S₁ S₂ V₁ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (proj₁ : S₁ → V₁) (proj₂ : S₂ → Fin Q → V₁) : Prop :=
  ∀ s : Fin Q → S₁, proj₂ (ϕ.dec s) = fun a => proj₁ (s a)

/-- Equation (4.1) (Definition 4.9): if `ϕ` aggregates `F₁` into `F₂`, then equal `F₂`-fields
on `u, v ∈ S₂` force equal `F₁`-fields at every address `a ∈ [0, Q)` of their codewords. -/
theorem BlockCode.aggregates_enc_eq {S₁ S₂ V₁ : Type*} {Q : ℕ}
    {ϕ : BlockCode S₁ S₂ Q} {proj₁ : S₁ → V₁} {proj₂ : S₂ → Fin Q → V₁}
    (hAgg : ϕ.Aggregates proj₁ proj₂) {u v : S₂} (huv : proj₂ u = proj₂ v) (a : Fin Q) :
    proj₁ (ϕ.enc u a) = proj₁ (ϕ.enc v a) := by
  have hu : proj₂ (ϕ.dec (ϕ.enc u)) = fun i => proj₁ (ϕ.enc u i) := hAgg (ϕ.enc u)
  have hv : proj₂ (ϕ.dec (ϕ.enc v)) = fun i => proj₁ (ϕ.enc v i) := hAgg (ϕ.enc v)
  rw [ϕ.dec_enc] at hu hv
  have hfun : (fun i => proj₁ (ϕ.enc u i)) = (fun i => proj₁ (ϕ.enc v i)) := by
    rw [← hu, ← hv, huv]
  exact congrFun hfun a

/-- Field `F₁` controls address `a` via `γ : V₁ → S₁` if every codeword `w = ϕ_*(u)` satisfies
`w(a) = γ(w(a).F₁)` (Definition 4.10). -/
def BlockCode.ControlsAddress {S₁ S₂ V₁ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (proj₁ : S₁ → V₁) (a : Fin Q) (γ : V₁ → S₁) : Prop :=
  ∀ u : S₂, ϕ.enc u a = γ (proj₁ (ϕ.enc u a))

/-! ### Section 4.3: Generalized Cellular Automata (Media) and Block Codes on Configurations -/

/-- A valid configuration of body size `B > 0` on `ℤ` with vacant state set `Vacant`:
any two distinct non-vacant sites are at distance at least `B` (non-overlapping bodies
`[x, x + B)`, Section 4.3, p. 29). -/
def IsBodyConfig {S : Type*} (vacant : Set S) (B : ℕ) (ξ : ℤ → S) : Prop :=
  ∀ x y : ℤ, ξ x ∉ vacant → ξ y ∉ vacant → x ≠ y → (B : ℤ) ≤ |x - y|

/-- A configuration on `ℤ` covers the space with adjacent cells of body size `B`
starting from phase `x₀` if its non-vacant sites are precisely `{x₀ + k * B | k ∈ ℤ}`. -/
def CoversSpace {S : Type*} (vacant : Set S) (B : ℕ) (x₀ : ℤ) (ξ : ℤ → S) : Prop :=
  ∀ x : ℤ, ξ x ∉ vacant ↔ ∃ k : ℤ, x = x₀ + k * (B : ℤ)

open Classical in
/-- Block-code encoding on configurations over `ℤ` (Definition 4.16):
given a configuration `ξ` of body size `Q * B`, `encodeConfig` places codeword `ϕ_*(ξ(y))`
on sites `y + i * B` (`0 ≤ i < Q`) for every non-vacant cell `y` of `ξ`, and `vac₁` elsewhere. -/
noncomputable def BlockCode.encodeConfig {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (vac₁ : S₁) (B : ℕ) (ξ : ℤ → S₂) : ℤ → S₁ :=
  fun z =>
    if h : ∃ (y : ℤ) (i : Fin Q), ξ y ∉ ϕ.vacant ∧ z = y + (i.1 : ℤ) * (B : ℤ) then
      let y := Classical.choose h
      let hi := Classical.choose_spec h
      let i := Classical.choose hi
      ϕ.enc (ξ y) i
    else
      vac₁

/-- Raw pre-decoded configuration `ξ'(x) = ϕ^*(ξ(x), ξ(x+B), ..., ξ(x+(Q-1)B))`
(eq. (4.4), Definition 4.16). -/
def BlockCode.rawDecodeConfig {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (B : ℕ) (ξ : ℤ → S₁) : ℤ → S₂ :=
  fun x => ϕ.dec (fun i : Fin Q => ξ (x + (i.1 : ℤ) * (B : ℤ)))

open Classical in
/-- Decoded configuration `ξ^* = ϕ^*(ξ)` of body size `Q * B` (Definition 4.16):
equals `ξ'(x)` if `ξ'(x)` is vacant or no other `y` with `|y - x| < Q * B` has `ξ'(y)` non-vacant;
otherwise equals `ϕ.vac`. -/
noncomputable def BlockCode.decodeConfig {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (B : ℕ) (ξ : ℤ → S₁) : ℤ → S₂ :=
  let ξ' := ϕ.rawDecodeConfig B ξ
  fun x =>
    if ξ' x ∈ ϕ.vacant ∨ ∀ y : ℤ, y ≠ x → ξ' y ∉ ϕ.vacant → ((Q * B : ℕ) : ℤ) ≤ |y - x|
    then ξ' x
    else ϕ.vac

/-- Every decoded configuration `ϕ^*(ξ)` automatically has non-overlapping cell bodies of
size `Q * B` (Section 4.3, p. 32). -/
theorem BlockCode.decodeConfig_isBodyConfig {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (B : ℕ) (ξ : ℤ → S₁) :
    IsBodyConfig ϕ.vacant (Q * B) (ϕ.decodeConfig B ξ) := by
  intro x y hx hy hxy
  dsimp [decodeConfig] at hx hy
  split_ifs at hx with hcond
  · rcases hcond with hvac | hsep
    · exact absurd hvac hx
    · split_ifs at hy with hcondy
      · have hne : ϕ.rawDecodeConfig B ξ y ∉ ϕ.vacant := hy
        have h := hsep y hxy.symm hne
        rwa [abs_sub_comm] at h
      · exact absurd ϕ.vac_mem hy
  · exact absurd ϕ.vac_mem hx

/-- Helper: on a valid `Q * B`-spaced configuration `ξ`, the codeword placed at `y` has
unique owner `y` and address `i`, so `encodeConfig` recovers `ϕ_*(ξ(y))(i)` exactly. -/
theorem BlockCode.encodeConfig_at_cell {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (vac₁ : S₁) {B : ℕ} (hB : 0 < B)
    {ξ : ℤ → S₂} (hξ : IsBodyConfig ϕ.vacant (Q * B) ξ)
    {y : ℤ} (hy : ξ y ∉ ϕ.vacant) (i : Fin Q) :
    ϕ.encodeConfig vac₁ B ξ (y + (i.1 : ℤ) * (B : ℤ)) = ϕ.enc (ξ y) i := by
  have hex : ∃ (y' : ℤ) (i' : Fin Q), ξ y' ∉ ϕ.vacant ∧
      y + (i.1 : ℤ) * (B : ℤ) = y' + (i'.1 : ℤ) * (B : ℤ) := ⟨y, i, hy, rfl⟩
  unfold encodeConfig
  simp only [hex, dite_true]
  set y' := Classical.choose hex
  have hy'spec := Classical.choose_spec hex
  set i' := Classical.choose hy'spec
  have ⟨hy'nv, heq⟩ := Classical.choose_spec hy'spec
  have hy_eq : y' = y := by
    by_contra hne
    have hdist : ((Q * B : ℕ) : ℤ) ≤ |y' - y| := hξ y' y hy'nv hy hne
    have hdiff : y' - y = ((i.1 : ℤ) - (i'.1 : ℤ)) * (B : ℤ) := by linarith
    have habs : |y' - y| < ((Q * B : ℕ) : ℤ) := by
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ B)]
      have hi1 : (i.1 : ℤ) < Q := by exact_mod_cast i.2
      have hi2 : (i'.1 : ℤ) < Q := by exact_mod_cast i'.2
      have hsub : |(i.1 : ℤ) - (i'.1 : ℤ)| < Q := by
        rw [abs_lt]; constructor <;> linarith
      push_cast
      nlinarith
    linarith
  have hi_eq : i' = i := by
    ext
    have hB0 : (B : ℤ) ≠ 0 := by positivity
    have hmul : ((i.1 : ℤ) - (i'.1 : ℤ)) * (B : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · omega
    · exact absurd h hB0
  change ϕ.enc (ξ y') i' = ϕ.enc (ξ y) i
  rw [hy_eq, hi_eq]

/-- **Proposition 4.17 (Block code on configurations is a code):**
For any `Q * B`-spaced configuration `ξ` with unique vacant symbol `ϕ.vac` and no spurious
raw decodings outside the cells of `ξ`, `ϕ^*(ϕ_*(ξ)) = ξ`. -/
theorem proposition_4_17 {S₁ S₂ : Type*} {Q : ℕ}
    (ϕ : BlockCode S₁ S₂ Q) (vac₁ : S₁) {B : ℕ} (hB : 0 < B)
    {ξ : ℤ → S₂} (hξ : IsBodyConfig ϕ.vacant (Q * B) ξ)
    (hvac_unique : ∀ r, r ∈ ϕ.vacant → r = ϕ.vac)
    (hno_spurious : ∀ x : ℤ, ξ x ∈ ϕ.vacant →
      ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) x ∈ ϕ.vacant) :
    ϕ.decodeConfig B (ϕ.encodeConfig vac₁ B ξ) = ξ := by
  funext x
  have hraw_cell : ∀ y : ℤ, ξ y ∉ ϕ.vacant →
      ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) y = ξ y := by
    intro y hy
    unfold BlockCode.rawDecodeConfig
    have hfun : (fun i : Fin Q => ϕ.encodeConfig vac₁ B ξ (y + (i.1 : ℤ) * (B : ℤ))) =
        ϕ.enc (ξ y) := by
      funext i
      exact ϕ.encodeConfig_at_cell vac₁ hB hξ hy i
    rw [hfun, ϕ.dec_enc]
  by_cases hx : ξ x ∈ ϕ.vacant
  · have hraw_vac : ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) x ∈ ϕ.vacant :=
      hno_spurious x hx
    unfold BlockCode.decodeConfig
    simp only [hraw_vac, true_or, ite_true]
    rw [hvac_unique _ hraw_vac, hvac_unique _ hx]
  · have hraw_x : ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) x = ξ x := hraw_cell x hx
    unfold BlockCode.decodeConfig
    have hsep : ∀ y : ℤ, y ≠ x →
        ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) y ∉ ϕ.vacant →
        ((Q * B : ℕ) : ℤ) ≤ |y - x| := by
      intro y hyx hynv
      have hyξ : ξ y ∉ ϕ.vacant := fun h => hynv (hno_spurious y h)
      exact hξ y x hyξ hx hyx
    have hcond : ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) x ∈ ϕ.vacant ∨
        ∀ y : ℤ, y ≠ x → ϕ.rawDecodeConfig B (ϕ.encodeConfig vac₁ B ξ) y ∉ ϕ.vacant →
          ((Q * B : ℕ) : ℤ) ≤ |y - x| := Or.inr hsep
    simp only [hcond, ite_true]
    exact hraw_x

/-! ### Abstract Media, General Simulations, Trickle-Down, and Initial Stability (§§4.3, 4.6) -/

/-- An abstract medium `Med(S, ℤ, B, Vacant, Vac, Trajs)` on the infinite 1D line `ℤ`
(Section 4.3, p. 29–30). -/
structure AbstractMedium (S : Type*) where
  B : ℕ
  hB : 0 < B
  vacant : Set S
  vac : S
  vac_mem : vac ∈ vacant
  isTraj : RandomHistory 0 S → Prop

/-- A general simulation `Φ = (ϕ, Φ^*)` of medium `M₂` by medium `M₁` (Definition 4.23):
given a configuration encoding `encCfg : (ℤ → S₂) → (ℤ → S₁)` and a history decoding
`decHist : History 0 S₁ → History 0 S₂`, every trajectory `η` of `M₁` initialized at
`encCfg ξ` decodes to a trajectory `Φ^*(η)` of `M₂` initialized at `ξ`. -/
structure GeneralSimulation {S₁ S₂ : Type*}
    (M₁ : AbstractMedium S₁) (M₂ : AbstractMedium S₂) where
  encCfg : (ℤ → S₂) → (ℤ → S₁)
  decHist : History 0 S₁ → History 0 S₂
  sim_traj : ∀ (ξ : ℤ → S₂) (H : RandomHistory 0 S₁),
    M₁.isTraj H →
    (∀ ω x, H.η ω x 0 = encCfg ξ x) →
    M₂.isTraj ⟨H.Ω, H.μ, fun ω => decHist (H.η ω)⟩ ∧
      (∀ ω x, decHist (H.η ω) x 0 = ξ x)

/-- Initial stability of an abstract medium `M` for initial configuration `ξ` with
parameters `(ε, T)` (Definition 4.26): for every trajectory `H` starting at `ξ` and every
site `x`, `P{∃ t ∈ [0, T), η(x, t) ≠ η(x, 0)} ≤ ε`. -/
def AbstractMedium.InitiallyStable {S : Type*} (M : AbstractMedium S)
    (ξ : ℤ → S) (ε T : ℝ) : Prop :=
  ∀ (H : RandomHistory 0 S),
    M.isTraj H →
    (∀ ω x, H.η ω x 0 = ξ x) →
    ∀ x : ℤ, (H.μ { ω | ∃ t : ℝ, 0 ≤ t ∧ t < T ∧ H.η ω x t ≠ H.η ω x 0 }).toReal ≤ ε

/-- Trickle-down property of a simulation `Φ : M₁ → M₂` for fields `proj₁ : S₁ → V₁`,
`proj₂ : S₂ → V₂` and block-encoding `ϕ_enc : S₂ → Fin Q → S₁` with parameters `D₁, D₂, ε`
(Definition 4.25, restricted to physical times `t ≥ 0` as in Definition 2.3). -/
def GeneralSimulation.HasTrickleDown {S₁ S₂ V₁ V₂ : Type*} {Q : ℕ}
    {M₁ : AbstractMedium S₁} {M₂ : AbstractMedium S₂}
    (Φ : GeneralSimulation M₁ M₂)
    (ϕ_enc : S₂ → Fin Q → S₁)
    (proj₁ : S₁ → V₁) (proj₂ : S₂ → V₂)
    (D₁ D₂ ε : ℝ) : Prop :=
  ∀ (ξ : ℤ → S₂) (H : RandomHistory 0 S₁),
    M₁.isTraj H →
    (∀ ω x, H.η ω x 0 = Φ.encCfg ξ x) →
    ∀ (x₂ : ℤ) (a : Fin Q) (t₀ : ℝ),
      let x₁ : ℤ := x₂ + (a.1 : ℤ) * (M₁.B : ℤ)
      let η₂ : H.Ω → History 0 S₂ := fun ω => Φ.decHist (H.η ω)
      let E₂ : Set H.Ω :=
        { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₂ < t → t ≤ t₀ + D₂ →
              η₂ ω x₂ t ∉ M₂.vacant ∧ proj₂ (η₂ ω x₂ t) = proj₂ (η₂ ω x₂ t₀) }
      let E₁' : Set H.Ω :=
        { ω | ∀ t : ℝ, 0 ≤ t → t₀ - D₁ < t → t ≤ t₀ + D₁ →
              H.η ω x₁ t ∉ M₁.vacant ∧
              proj₁ (H.η ω x₁ t) = proj₁ (ϕ_enc (η₂ ω x₂ t) a) }
      (H.μ (E₂ \ E₁')).toReal ≤ ε

end Gacs.Sec04
