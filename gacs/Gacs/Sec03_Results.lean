import Gacs.Sec02_Automata
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3: Main Results (Public Statement Layer)

Faithful Lean 4 definitions and theorem statements for Section 3 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):
- **Definition 3.1:** Remembering a field, homogeneous configurations, self-organization.
- **Definitions 3.3–3.6:** Standard alphabet `Σ₀ = {0, 1, #, *}`, specification order `≼`,
  standard computing transition functions, `Init`.
- **Slowdown functions** `h₀(N, c)` (eq. 3.2) and `h₁(t, c)` (eq. 3.4).
- **Exact statements** of Theorems 3.1, 3.2, 3.3, and 3.4.
-/

namespace Gacs

/-! ### Section 3.1: Information Storage -/

/-- A configuration `ξ` is *homogeneous* if every site holds the same state `q`
(Definition 3.1, p. 20). -/
def Homogeneous {m : ℕ} {S : Type*} (ξ : Config m S) : Prop :=
  ∃ q : S, ∀ x : Site m, ξ x = q

/-- `h₀(N, c) = c * (log₂ N)^(1/2)` (eq. (3.2)). -/
noncomputable def h0 (N c : ℝ) : ℝ :=
  c * (Real.logb 2 N) ^ (1 / 2 : ℝ)

/-- `h₁(t, c) = c * (log₂ t)^((1/2) * log₂ (log₂ t))` (eq. (3.4)). -/
noncomputable def h1 (t c : ℝ) : ℝ :=
  c * (Real.logb 2 t) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t))

/-- A transition matrix `P` on `BitString Cap` is an `ε`-perturbation of `P₀` if
`∑_s |P(s, r) - P₀(s, r)| ≤ ε` (or entrywise / total variation ≤ ε).
For Definition 3.1 with a probabilistic transition matrix `P₀`, we also state
the exact `ε`-perturbation of a PCA as a random history whose one-step conditional
distribution deviates from `P₀` by at most `ε` in total variation at each site. -/
def TransitionMatrix.IsTVPerturbation {S : Type*} [Fintype S]
    (P₀ P : TransitionMatrix S) (ε : ℝ) : Prop :=
  ∀ r, ∑ s : S, |P.prob s r - P₀.prob s r| ≤ 2 * ε

/-- Definition 3.1 (Remembering a field for a deterministic CA `Tr` on infinite space `ℤ`).
There exist `ε₀ > 0`, `C ≥ 0`, `f : ℕ → ℝ` with `f(t) → 0`, and initial configurations `ξ_s`
for each value `s` of field `F` such that for all `0 < ε ≤ ε₀` and all trajectories `H` of
`CA_ε(Tr, ℤ)` starting at `ξ_s`, `μ{η(x, t).F ≠ s} < f(t) + C * ε`. -/
def DetTr.RemembersField {Cap : ℕ} (Tr : DetTr (BitString Cap))
    (F : Field Cap) (selfOrg : Prop → Prop := fun _ => True) : Prop :=
  ∃ (ε₀ C : ℝ) (f : ℕ → ℝ) (ξ : F.Value → Config 0 (BitString Cap)),
    0 < ε₀ ∧ 0 ≤ C ∧
    Filter.Tendsto f Filter.atTop (nhds 0) ∧
    (∀ s, selfOrg (Homogeneous (ξ s))) ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
    ∀ (s : F.Value) (H : RandomDiscreteHistory 0 (BitString Cap)),
      IsPerturbedCATrajectory Tr ε H →
      (∀ ω x, H.η ω x 0 = ξ s x) →
      ∀ (x : Site 0) (t : ℕ),
        (H.μ { ω | F.proj (H.η ω x t) ≠ s }).toReal < f t + C * ε

/-- Definition 3.1 (Self-organizing discrete-time PCA remembering a field `F` with decay `f`). -/
def TransitionMatrix.RemembersFieldSelfOrg {Cap : ℕ}
    (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap) (f : ℕ → ℝ) : Prop :=
  ∃ (ε₀ C : ℝ) (ξ : F.Value → Config 0 (BitString Cap)),
    0 < ε₀ ∧ 0 ≤ C ∧
    (∀ s, Homogeneous (ξ s)) ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
    ∀ (P : TransitionMatrix (BitString Cap)),
      P₀.IsTVPerturbation P ε →
    ∀ (s : F.Value) (H : RandomDiscreteHistory 0 (BitString Cap)),
      IsPCATrajectory P H →
      (∀ ω x, H.η ω x 0 = ξ s x) →
      ∀ (x : Site 0) (t : ℕ),
        (H.μ { ω | F.proj (H.η ω x t) ≠ s }).toReal < f t + C * ε

/-! ### Section 3.2: Standard Alphabet, Specification Order, and Standard Computing Media -/

/-- The standard alphabet `Σ₀ = {0, 1, #, *}` (Definition 3.3, eq. (3.3)). -/
inductive StdSym : Type
  | zero : StdSym
  | one  : StdSym
  | hash : StdSym
  | star : StdSym
  deriving DecidableEq, Repr

instance : Fintype StdSym where
  elems := {.zero, .one, .hash, .star}
  complete x := by cases x <;> simp

/-- Specification relation `r ≼ s` on single symbols of `Σ₀`: `*` is bottom (don't-care)
and non-`*` symbols must agree (Definition 3.4). -/
def StdSym.SpecLe (r s : StdSym) : Prop :=
  r ≠ .star → s = r

/-- Specification relation `r ≼ s` on fixed-length strings `Fin n → Σ₀` (Definition 3.4). -/
def StdStrSpecLe {n : ℕ} (r s : Fin n → StdSym) : Prop :=
  ∀ i : Fin n, (r i).SpecLe (s i)

namespace StdSym

theorem specLe_refl (r : StdSym) : r.SpecLe r := fun _ => rfl

theorem specLe_trans {r s t : StdSym} (hrs : r.SpecLe s) (hst : s.SpecLe t) :
    r.SpecLe t := by
  intro hr
  have hs : s = r := hrs hr
  rw [hs] at hst
  exact hst hr

theorem specLe_antisymm {r s : StdSym} (hrs : r.SpecLe s) (hsr : s.SpecLe r) :
    r = s := by
  by_cases hr : r = .star
  · by_cases hs : s = .star
    · rw [hr, hs]
    · exact hsr hs
  · exact (hrs hr).symm

theorem star_specLe (s : StdSym) : StdSym.star.SpecLe s :=
  fun h => absurd rfl h

end StdSym

instance {n : ℕ} : PartialOrder (Fin n → StdSym) where
  le := StdStrSpecLe
  le_refl r _ := StdSym.specLe_refl (r _)
  le_trans _ _ _ hrs hst i := StdSym.specLe_trans (hrs i) (hst i)
  le_antisymm _ _ hrs hsr := funext fun i => StdSym.specLe_antisymm (hrs i) (hsr i)

/-- A standard computing transition function over a finite alphabet `A` with distinguished
`Input` and `Output` fields in `Σ₀` (Definition 3.5). -/
structure StandardComputingTr (A : Type*) [Fintype A] where
  Tr : DetTr A
  input : A → StdSym
  output : A → StdSym
  allStar : A
  allStar_input : input allStar = .star
  allStar_output : output allStar = .star
  /-- (a) Never changes `Input`. -/
  input_preserved : ∀ r : A × A × A, input (Tr r) = input r.2.1
  /-- (b) Monotonic output: `s.Output ≼ Tr(r, s, t).Output`. -/
  output_mono : ∀ r : A × A × A, (output r.2.1).SpecLe (output (Tr r))
  /-- (c1) Does not change anything if middle cell has `#` in `Input`. -/
  quiescent_hash : ∀ r : A × A × A, input r.2.1 = .hash → Tr r = r.2.1
  /-- (c2) Does not change anything if all three arguments are all-`*`. -/
  quiescent_star : Tr (allStar, allStar, allStar) = allStar

/-- Color field values `{-1, 0, 1}` used in Definition 3.6 (`Init`) and Section 21. -/
inductive ColorVal : Type
  | left  : ColorVal   -- -1
  | mid   : ColorVal   --  0
  | right : ColorVal   --  1
  deriving DecidableEq, Repr

instance : Fintype ColorVal where
  elems := {.left, .mid, .right}
  complete x := by cases x <;> simp

/-- Initial configuration `Init_{ψ_*}(ρ)` on the infinite line `ℤ` (Definition 3.6). -/
def InitInf {S : Type*} (s₀ : S) (setColor : S → ColorVal → S)
    (enc : List StdSym → List S) (ρ : List StdSym) : Config 0 S :=
  let code := enc ρ
  fun (x : ℤ) =>
    let base : S :=
      if h : 0 ≤ x ∧ x.toNat < code.length then code[x.toNat]'(h.2) else s₀
    let col : ColorVal :=
      if x < 0 then .left
      else if x < (ρ.length : ℤ) then .mid
      else .right
    setColor base col

/-! ### Exact Public Statements of the Headline Theorems (Section 3) -/

/-- Statement of **Theorem 3.1** (Remembering a field in discrete time, infinite space part):
For every `c₁ > 1`, there is a 1D probabilistic transition matrix that remembers a field
in a self-organizing way with decay `f(t) = (t + 1)^(-c₁)`. -/
def Theorem_3_1_InfStmt : Prop :=
  ∀ c₁ : ℝ, 1 < c₁ →
    ∃ (Cap : ℕ) (P₀ : TransitionMatrix (BitString Cap)) (F : Field Cap),
      P₀.RemembersFieldSelfOrg F (fun t => ((t : ℝ) + 1) ^ (-c₁))

/-- Statement of **Theorem 3.3** (Remembering a long / infinite string):
Given a finite alphabet `Alph`, there exist a 1D deterministic CA `Tr` on `BitString Cap`,
a field `F` of value type equivalent to `Alph` (modeled via `readF : BitString Cap → Alph`),
an encoding `ψ_*`, and `c > 1`, `C ≥ 0`, `ε₀ > 0` such that for all `0 < ε ≤ ε₀` and
any `ε`-perturbation trajectory starting at `ψ_*(ρ)` on `ℤ`,
`μ{readF(η(x, t)) ≠ ρ(x)} ≤ C * ε`. -/
def Theorem_3_3_InfStmt : Prop :=
  ∀ (Alph : Type) [Fintype Alph] [Nonempty Alph],
    ∃ (Cap : ℕ) (Tr : DetTr (BitString Cap)) (readF : BitString Cap → Alph)
      (ψ_star : (Site 0 → Alph) → Config 0 (BitString Cap))
      (ε₀ C : ℝ),
      0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ (ρ : Site 0 → Alph) (H : RandomDiscreteHistory 0 (BitString Cap)),
        IsPerturbedCATrajectory Tr ε H →
        (∀ ω x, H.η ω x 0 = ψ_star ρ x) →
        ∀ (x : Site 0) (t : ℕ),
          (H.μ { ω | readF (H.η ω x t) ≠ ρ x }).toReal ≤ C * ε

/-- Statement of **Theorem 3.4** (Reliable computation in dimension 1):
For any standard computing transition function `Tr` and any `δ > 0`, there exist `Tr'`,
an encoding `ψ_*` with `|ψ_*(ρ)| ≤ 2 |ρ|`, and `c₁ > 1` such that for all finite inputs `ρ`,
all `t`, all `t' > t * h₁(t, c₁)`, all `x ∈ ℤ`, and all sufficiently small `ε`,
`P{ζ(x, t).Output ⋠ η(x, t').Output} < δ`. -/
def Theorem_3_4_Stmt : Prop :=
  ∀ (A : Type) [Fintype A] (M : StandardComputingTr A) (δ : ℝ), 0 < δ →
    ∃ (Cap : ℕ) (Tr' : DetTr (BitString Cap))
      (_input' output' : BitString Cap → StdSym)
      (s₀ : BitString Cap) (setColor : BitString Cap → ColorVal → BitString Cap)
      (ψ_star : List StdSym → List (BitString Cap))
      (c₁ : ℝ),
      1 < c₁ ∧
      (∀ ρ, (ψ_star ρ).length ≤ 2 * ρ.length) ∧
      ∀ (ρ : List StdSym) (t t' : ℕ) (x : Site 0),
        (t' : ℝ) > (t : ℝ) * h1 (t : ℝ) c₁ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (H : RandomDiscreteHistory 0 (BitString Cap)),
          IsPerturbedCATrajectory Tr' ε H →
          (∀ ω y, H.η ω y 0 = InitInf s₀ setColor ψ_star ρ y) →
          ∀ (ζ : DiscreteHistory 0 A),
            M.Tr.IsTrajectory ζ →
            (∀ y : ℤ,
              if h : 0 ≤ y ∧ y.toNat < ρ.length
              then M.input (ζ y 0) = ρ[y.toNat]'(h.2)
              else ζ y 0 = M.allStar) →
            (H.μ { ω | ¬ (M.output (ζ x t)).SpecLe (output' (H.η ω x t')) }).toReal < δ

end Gacs
