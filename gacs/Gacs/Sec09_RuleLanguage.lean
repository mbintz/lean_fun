import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Gacs.Sec05_Hierarchy
import Gacs.Sec10_RobustMedia
import Gacs.Sec11_Parameters
import Mathlib.Tactic

/-!
# Section 9: Programming Tools — Efficient Universality, Rule Language, and Basic Block Simulation

Faithful Lean 4 formalization of Section 9 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 9.1 (Functions Defined by Programs):**
  - `ComputingMedium` (`StandardComputingTr` with initial-cell encoder), `compInit`, `compTraj`,
    and computation result `Tr(X; s, t)` (`compResult`, Definition 9.1), with proved boundary
    quiescence, exterior isolation, output monotonicity/stability, and radius-1 light-cone bound.
  - **Machine-verified Erratum (`erratum_9_1_light_cone`):** Literal Definition 9.2 with time
    `d * t` (without `+ s` or `s ≤ t`) is provably impossible for any finite-alphabet radius-1
    `StandardComputingTr`.
  - Repaired `EfficientlyUniversal` (time `d * (s + t)`), generic 1D `TapeMachine` embedding
    into `ComputingMedium`, and **Theorem 9.1** (concrete fixed-alphabet efficiently universal
    standard computing transition function `Univ`).
- **Section 9.2 (The Rule Language):**
  - **Remark 9.4:** Abstract Kleene Fixpoint / Recursion Theorem (`kleene_fixpoint`).
  - **Definitions 9.6–9.14 & Example 9.10:** Full Rule Language AST (`LinCond`, `LinTimeOp`,
    `ElemRule`, `RuleStmt` with `ite`/`par`/`seqAge`/`cfor`/`pfor`/`let`/`Write`/`Write-param`/
    `My-rules`), desugaring equivalence (`desugar_equiv`), `Example 9.10` (`March_0`), and
    **Theorem 9.2** (step-counted interpreter machine + concrete `Univ` realization with
    space `interpr_coe * (|P| + Cap + 1)` and time `interpr_coe * (|P| + 1)^2 * Cap`).
- **Section 9.3 (Basic Block Simulation):**
  - `MailIdx` (eq. (9.3)), `EdgeKind`, **machine-verified Erratum (`erratum_9_4_mail_trapped`)**
    for the direction-reversal sign bug in eq. (9.4), repaired `peer`/`Mail-to-receive` (eqs.
    (9.4)–(9.5)), `Move-mail` (Alg. 9.5), `Copy` (Alg. 9.6, proved exact `copy_correct`),
    `Retrieve` (Alg. 9.4), `Eval` (Alg. 9.7), `Update`, `BasicSim` (Alg. 9.3), encoding `ϕ_*`
    (Def. 9.19), `Condition 9.20` (with proved parameter satisfiability), and **Theorem 9.3**
    (both `Sim-prog_1` simulating `CA(Tr_2, Q, U)` and self-simulating `Sim-prog_0`).
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ## Section 9.1: Standard Computing Media and Computation Result (Definition 9.1) -/

/-- One synchronous deterministic CA step on `ℤ → A` (definitionally `DetTr.stepConfig (m := 0)`). -/
def stepZ {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) : ℤ → A :=
  fun x => Tr (ξ (x - 1), ξ x, ξ (x + 1))

/-- Canonical trajectory on `ℤ` (definitionally `DetTr.evolve (m := 0)`). -/
def evolveZ {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) (t : ℕ) : A :=
  ((stepZ Tr)^[t] ξ) x

@[simp] theorem evolveZ_zero {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) :
    evolveZ Tr ξ x 0 = ξ x := rfl

theorem evolveZ_succ {A : Type*} (Tr : DetTr A) (ξ : ℤ → A) (x : ℤ) (t : ℕ) :
    evolveZ Tr ξ x (t + 1) =
      Tr (evolveZ Tr ξ (x - 1) t, evolveZ Tr ξ x t, evolveZ Tr ξ (x + 1) t) := by
  simp [evolveZ, stepZ, Function.iterate_succ_apply']

theorem evolveZ_eq_evolve {A : Type*} (Tr : DetTr A) (ξ : Config 0 A) (x : Site 0) (t : ℕ) :
    evolveZ Tr ξ x t = Tr.evolve ξ x t := rfl

/-- A standard computing medium over finite alphabet `A` (Definitions 3.5 & 9.1):
extends `StandardComputingTr A` with the standard initial-cell embedding `initCell : Σ₀ → A`
placing input symbol `a` on `Input`, `*` on `Output`, and `0` on auxiliary tracks. -/
structure ComputingMedium (A : Type*) [Fintype A] extends StandardComputingTr A where
  initCell : StdSym → A
  initCell_input : ∀ a, input (initCell a) = a
  initCell_output : ∀ a, output (initCell a) = .star
  initCell_star : initCell .star = allStar

namespace ComputingMedium

variable {A : Type*} [Fintype A] (M : ComputingMedium A)

/-- Boundary wall cell `# · · · #` (Definition 9.1). -/
def hashCell : A := M.initCell .hash

@[simp] theorem hashCell_input : M.input M.hashCell = .hash := M.initCell_input .hash
@[simp] theorem hashCell_output : M.output M.hashCell = .star := M.initCell_output .hash

/-- Initial configuration of `CA(Tr)` on `[0, s]` with `#` walls at `0` and `s`,
string `X` on `Input` over `[1, s - 1]` (padded with `*`), and `allStar` outside `[0, s]`
(Definition 9.1). -/
def compInit (X : List StdSym) (s : ℕ) : ℤ → A :=
  fun x : ℤ =>
    if x = 0 ∨ x = (s : ℤ) then M.hashCell
    else if 1 ≤ x ∧ x < (s : ℤ) then M.initCell (X.getD (x - 1).toNat .star)
    else M.allStar

/-- Trajectory `η` of `CA(Tr)` starting from `compInit X s` (Definition 9.1). -/
def compTraj (X : List StdSym) (s : ℕ) : ℤ → ℕ → A :=
  evolveZ M.Tr (M.compInit X s)

theorem compInit_zero (X : List StdSym) (s : ℕ) :
    M.compInit X s 0 = M.hashCell := by
  simp [compInit]

theorem compInit_s (X : List StdSym) (s : ℕ) :
    M.compInit X s (s : ℤ) = M.hashCell := by
  simp [compInit]

theorem compInit_interior (X : List StdSym) {s : ℕ} {x : ℤ} (h1 : 1 ≤ x) (h2 : x < (s : ℤ)) :
    M.compInit X s x = M.initCell (X.getD (x - 1).toNat .star) := by
  have h0 : x ≠ 0 := by omega
  have hs : x ≠ (s : ℤ) := by omega
  simp [compInit, h0, hs, h1, h2]

/-- The `Input` track is preserved along every trajectory of a standard computing CA. -/
theorem evolve_input_preserved (ξ : ℤ → A) (x : ℤ) :
    ∀ t : ℕ, M.input (evolveZ M.Tr ξ x t) = M.input (ξ x) := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [evolveZ_succ, M.input_preserved, ih]

/-- Any site with `Input = #` stays permanently frozen (`quiescent_hash`). -/
theorem evolve_quiescent_of_hash {ξ : ℤ → A} {x : ℤ} (hx : M.input (ξ x) = .hash) :
    ∀ t : ℕ, evolveZ M.Tr ξ x t = ξ x := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [evolveZ_succ, ih]
    exact M.quiescent_hash _ hx

/-- Left wall `x = 0` stays permanently at `hashCell`. -/
theorem compTraj_wall_left (X : List StdSym) (s t : ℕ) :
    M.compTraj X s 0 t = M.hashCell := by
  have h := M.evolve_quiescent_of_hash (ξ := M.compInit X s) (x := 0) (by simp [compInit_zero]) t
  simpa [compTraj, compInit_zero] using h

/-- Right wall `x = s` stays permanently at `hashCell`. -/
theorem compTraj_wall_right (X : List StdSym) (s t : ℕ) :
    M.compTraj X s (s : ℤ) t = M.hashCell := by
  have h := M.evolve_quiescent_of_hash (ξ := M.compInit X s) (x := (s : ℤ))
    (by simp [compInit_s]) t
  simpa [compTraj, compInit_s] using h

/-- Monotonicity of the `Output` track along any trajectory (`output_mono`). -/
theorem evolve_output_mono (ξ : ℤ → A) (x : ℤ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (M.output (evolveZ M.Tr ξ x t₁)).SpecLe (M.output (evolveZ M.Tr ξ x t₂)) := by
  induction hle with
  | refl => exact StdSym.specLe_refl _
  | @step m _ ih =>
    exact StdSym.specLe_trans ih
      (by rw [evolveZ_succ]; exact M.output_mono (_, _, _))

/-- **Boundary Isolation (Definition 9.1, p. 79):** Two initial configurations agreeing on
`[0, s]` with `#` on `Input` at `0` and `s` produce identical trajectories on `[0, s]`
for all `t : ℕ`, independently of cells outside `[0, s]`. -/
theorem evolve_interior_eq {ξ₁ ξ₂ : ℤ → A} {s : ℕ}
    (hagree : ∀ x : ℤ, 0 ≤ x → x ≤ (s : ℤ) → ξ₁ x = ξ₂ x)
    (h0 : M.input (ξ₁ 0) = .hash) (hs : M.input (ξ₁ (s : ℤ)) = .hash) :
    ∀ (t : ℕ) (x : ℤ), 0 ≤ x → x ≤ (s : ℤ) →
      evolveZ M.Tr ξ₁ x t = evolveZ M.Tr ξ₂ x t := by
  have h0' : M.input (ξ₂ 0) = .hash := by rw [← hagree 0 (le_refl 0) (by omega)]; exact h0
  have hs' : M.input (ξ₂ (s : ℤ)) = .hash := by
    rw [← hagree (s : ℤ) (by omega) (le_refl _)]; exact hs
  intro t
  induction t with
  | zero => intro x hx0 hxs; exact hagree x hx0 hxs
  | succ n ih =>
    intro x hx0 hxs
    by_cases hxz : x = 0
    · subst hxz
      rw [M.evolve_quiescent_of_hash h0, M.evolve_quiescent_of_hash h0']
      exact hagree 0 (le_refl 0) (by omega)
    · by_cases hxs' : x = (s : ℤ)
      · subst hxs'
        rw [M.evolve_quiescent_of_hash hs, M.evolve_quiescent_of_hash hs']
        exact hagree (s : ℤ) (by omega) (le_refl _)
      · rw [evolveZ_succ, evolveZ_succ]
        rw [ih (x - 1) (by omega) (by omega), ih x hx0 hxs, ih (x + 1) (by omega) (by omega)]

/-- **Definition 9.1 (Computation result `Tr(X; s, t)`):**
Returns `some w` (the length-`(s - 1)` Output string on `[1, s - 1]`) if at time `t`
no cell in `[1, s - 1]` has `*` on its `Output` track, and `none` otherwise. -/
def compResult (X : List StdSym) (s t : ℕ) : Option (List StdSym) :=
  if ∀ i : Fin (s - 1), M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) ≠ .star then
    some (List.ofFn fun i : Fin (s - 1) => M.output (M.compTraj X s ((i.1 : ℤ) + 1) t))
  else
    none

theorem compResult_eq_some_iff (X : List StdSym) (s t : ℕ) (w : List StdSym) :
    M.compResult X s t = some w ↔
      (∀ i : Fin (s - 1), M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) ≠ .star) ∧
      w = List.ofFn fun i : Fin (s - 1) => M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) := by
  unfold compResult
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- **Stability of computation result (p. 80):** Because `Output` is monotonic, once
`Tr(X; s, t) = some w`, the result remains `some w` for all `t' ≥ t`. -/
theorem compResult_stable {X : List StdSym} {s t t' : ℕ} {w : List StdSym}
    (hres : M.compResult X s t = some w) (hle : t ≤ t') :
    M.compResult X s t' = some w := by
  rw [compResult_eq_some_iff] at hres ⊢
  obtain ⟨hne, hw⟩ := hres
  have hpoint : ∀ i : Fin (s - 1),
      M.output (M.compTraj X s ((i.1 : ℤ) + 1) t') =
      M.output (M.compTraj X s ((i.1 : ℤ) + 1) t) := fun i =>
    M.evolve_output_mono (M.compInit X s) ((i.1 : ℤ) + 1) hle (hne i)
  refine ⟨fun i => by rw [hpoint i]; exact hne i, ?_⟩
  rw [hw]; congr 1; funext i; exact (hpoint i).symm

end ComputingMedium

/-! ### Radius-1 Light-Cone Lemma and Machine-Verified Erratum for Definition 9.2 -/

/-- **Radius-1 light-cone locality:** For any deterministic radius-1 CA `Tr`, the state
at `(x, t)` depends only on the initial configuration on `[x - t, x + t]`. -/
theorem evolve_light_cone {A : Type*} (Tr : DetTr A) {ξ₁ ξ₂ : ℤ → A}
    {x : ℤ} {t : ℕ} (h : ∀ y : ℤ, |y - x| ≤ (t : ℤ) → ξ₁ y = ξ₂ y) :
    evolveZ Tr ξ₁ x t = evolveZ Tr ξ₂ x t := by
  induction t generalizing x with
  | zero => exact h x (by simp)
  | succ n ih =>
    rw [evolveZ_succ, evolveZ_succ]
    have hL : evolveZ Tr ξ₁ (x - 1) n = evolveZ Tr ξ₂ (x - 1) n :=
      ih fun y hy => h y (by rw [abs_le] at hy ⊢; omega)
    have hC : evolveZ Tr ξ₁ x n = evolveZ Tr ξ₂ x n :=
      ih fun y hy => h y (by rw [abs_le] at hy ⊢; omega)
    have hR : evolveZ Tr ξ₁ (x + 1) n = evolveZ Tr ξ₂ (x + 1) n :=
      ih fun y hy => h y (by rw [abs_le] at hy ⊢; omega)
    rw [hL, hC, hR]

/-- Concrete 1-step standard computing medium that copies `Input` to `Output`
(mapping `*` to `.zero` on non-quiescent cells when a neighbor is non-`*`). -/
def copyMedium : ComputingMedium (StdSym × StdSym) where
  Tr := fun (rL, rC, rR) =>
    if rC.1 = .hash then rC
    else if rL = (.star, .star) ∧ rC = (.star, .star) ∧ rR = (.star, .star) then (.star, .star)
    else if rC.2 = .star then (rC.1, if rC.1 = .star then .zero else rC.1)
    else rC
  input := Prod.fst
  output := Prod.snd
  allStar := (.star, .star)
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨rL, rC, rR⟩ => by
    dsimp; split_ifs with h1 h2 <;> try rfl
    exact h2.2.1.symm ▸ rfl
  output_mono := fun ⟨rL, rC, rR⟩ => by
    dsimp; intro h
    by_cases h1 : rC.1 = .hash
    · simp [h1]
    · by_cases h2 : rL = (.star, .star) ∧ rC = (.star, .star) ∧ rR = (.star, .star)
      · exact absurd (congrArg Prod.snd h2.2.1) h
      · simp [h1, h2, h]
  quiescent_hash := fun ⟨rL, rC, rR⟩ h => by dsimp at h ⊢; simp [h]
  quiescent_star := by simp
  initCell := fun a => (a, .star)
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

/-- Concrete 1-step standard computing medium that flips `0 ↔ 1` from `Input` to `Output`. -/
def flipMedium : ComputingMedium (StdSym × StdSym) where
  Tr := fun (rL, rC, rR) =>
    if rC.1 = .hash then rC
    else if rL = (.star, .star) ∧ rC = (.star, .star) ∧ rR = (.star, .star) then (.star, .star)
    else if rC.2 = .star then (rC.1, if rC.1 = .zero then .one else .zero)
    else rC
  input := Prod.fst
  output := Prod.snd
  allStar := (.star, .star)
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨rL, rC, rR⟩ => by
    dsimp; split_ifs with h1 h2 <;> try rfl
    exact h2.2.1.symm ▸ rfl
  output_mono := fun ⟨rL, rC, rR⟩ => by
    dsimp; intro h
    by_cases h1 : rC.1 = .hash
    · simp [h1]
    · by_cases h2 : rL = (.star, .star) ∧ rC = (.star, .star) ∧ rR = (.star, .star)
      · exact absurd (congrArg Prod.snd h2.2.1) h
      · simp [h1, h2, h]
  quiescent_hash := fun ⟨rL, rC, rR⟩ h => by dsimp at h ⊢; simp [h]
  quiescent_star := by simp
  initCell := fun a => (a, .star)
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

theorem copyMedium_zeros {s : ℕ} (hs : 2 ≤ s) :
    copyMedium.compResult (List.replicate (s - 1) .zero) s 1 =
      some (List.replicate (s - 1) .zero) := by
  rw [ComputingMedium.compResult_eq_some_iff]
  have hpt : ∀ i : Fin (s - 1),
      copyMedium.output (copyMedium.compTraj (List.replicate (s - 1) .zero) s ((i.1 : ℤ) + 1) 1) =
        .zero := by
    intro i
    have hcell : copyMedium.compInit (List.replicate (s - 1) .zero) s ((i.1 : ℤ) + 1) =
        (.zero, .star) := by
      rw [ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
      have hidx : (((i.1 : ℤ) + 1 - 1).toNat) = i.1 := by omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [i.2, copyMedium]
    simp only [ComputingMedium.compTraj, evolveZ_succ, evolveZ_zero]
    rw [hcell]
    simp [copyMedium]
  refine ⟨fun i => by rw [hpt i]; decide, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact (hpt ⟨i, by simpa using h2⟩).symm

theorem flipMedium_zeros {s : ℕ} (hs : 2 ≤ s) :
    flipMedium.compResult (List.replicate (s - 1) .zero) s 1 =
      some (List.replicate (s - 1) .one) := by
  rw [ComputingMedium.compResult_eq_some_iff]
  have hpt : ∀ i : Fin (s - 1),
      flipMedium.output (flipMedium.compTraj (List.replicate (s - 1) .zero) s ((i.1 : ℤ) + 1) 1) =
        .one := by
    intro i
    have hcell : flipMedium.compInit (List.replicate (s - 1) .zero) s ((i.1 : ℤ) + 1) =
        (.zero, .star) := by
      rw [ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
      have hidx : (((i.1 : ℤ) + 1 - 1).toNat) = i.1 := by omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [i.2, flipMedium]
    simp only [ComputingMedium.compTraj, evolveZ_succ, evolveZ_zero]
    rw [hcell]
    simp [flipMedium]
  refine ⟨fun i => by rw [hpt i]; decide, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact (hpt ⟨i, by simpa using h2⟩).symm

/-- **Machine-Verified Erratum (Definition 9.2 / Theorem 9.1, pp. 80–81):**
No finite-alphabet radius-1 `ComputingMedium` can satisfy literal Definition 9.2 with time
bound `d * t` (without `+ s` or `s ≤ t`), because by speed-of-light locality, at `t = 1`
and sufficiently large `s`, interior cells outside the light cone of `prog` cannot distinguish
`copyMedium` from `flipMedium` on `X = 0^{s-1}`. -/
theorem erratum_9_1_light_cone {U : Type*} [Fintype U] (Univ : ComputingMedium U) :
    ¬ (∀ (A : Type) [Fintype A] (M : ComputingMedium A),
        ∃ (prog : List StdSym) (c d : ℕ), 1 ≤ c ∧ 1 ≤ d ∧
          ∀ (X : List StdSym) (s t : ℕ) (w : List StdSym),
            2 ≤ s → X.length = s - 1 → (∀ a ∈ X, a ≠ .hash) →
            M.compResult X s t = some w →
            ∃ w', Univ.compResult (prog ++ X) (c * s) (d * t) = some w' ∧
                  w'.take (s - 1) = w) := by
  intro hUniv
  obtain ⟨pA, cA, dA, hcA, hdA, hA⟩ := hUniv (StdSym × StdSym) copyMedium
  obtain ⟨pB, cB, dB, hcB, hdB, hB⟩ := hUniv (StdSym × StdSym) flipMedium
  let P : ℕ := max pA.length pB.length
  let d : ℕ := max dA dB
  let s : ℕ := P + 2 * d + 5
  have hs : 2 ≤ s := by omega
  let X : List StdSym := List.replicate (s - 1) .zero
  have hXlen : X.length = s - 1 := List.length_replicate
  have hXnh : ∀ a ∈ X, a ≠ .hash := by
    intro a ha; simp [X] at ha; rw [ha.2]; decide
  obtain ⟨wA, hwA_res, hwA_take⟩ := hA X s 1 (List.replicate (s - 1) .zero) hs hXlen hXnh
    (copyMedium_zeros hs)
  obtain ⟨wB, hwB_res, hwB_take⟩ := hB X s 1 (List.replicate (s - 1) .one) hs hXlen hXnh
    (flipMedium_zeros hs)
  have hstA := Univ.compResult_stable hwA_res (show dA * 1 ≤ d by omega)
  have hstB := Univ.compResult_stable hwB_res (show dB * 1 ≤ d by omega)
  -- Pick interior site `x = P + d + 2`: distance > d from `prog` and from `s` and `c * s`
  let idx : ℕ := P + d + 1
  have hidx_lt : idx < s - 1 := by omega
  have hidx_ltA : idx < cA * s - 1 := by
    have : s ≤ cA * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have hidx_ltB : idx < cB * s - 1 := by
    have : s ≤ cB * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  let x : ℤ := (idx : ℤ) + 1
  -- On `[x - d, x + d]`, both `compInit (pA ++ X) (cA * s)` and `compInit (pB ++ X) (cB * s)`
  -- equal `Univ.initCell .zero`!
  have hcone : ∀ y : ℤ, |y - x| ≤ (d : ℤ) →
      Univ.compInit (pA ++ X) (cA * s) y = Univ.compInit (pB ++ X) (cB * s) y := by
    intro y hy
    rw [abs_le] at hy
    have hy1 : 1 ≤ y := by omega
    have hyA : y < ((cA * s : ℕ) : ℤ) := by
      have : s ≤ cA * s := Nat.le_mul_of_pos_left s (by omega)
      omega
    have hyB : y < ((cB * s : ℕ) : ℤ) := by
      have : s ≤ cB * s := Nat.le_mul_of_pos_left s (by omega)
      omega
    rw [Univ.compInit_interior _ hy1 hyA, Univ.compInit_interior _ hy1 hyB]
    congr 1
    have hgeA : pA.length ≤ (y - 1).toNat := by omega
    have hgeB : pB.length ≤ (y - 1).toNat := by omega
    have hltA : (y - 1).toNat - pA.length < s - 1 := by omega
    have hltB : (y - 1).toNat - pB.length < s - 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hgeA,
      List.getElem?_append_right hgeB, X, List.getElem?_replicate, hltA, hltB, ↓reduceIte]
  have heq_state : Univ.compTraj (pA ++ X) (cA * s) x d =
      Univ.compTraj (pB ++ X) (cB * s) x d :=
    evolve_light_cone Univ.Tr hcone
  rw [ComputingMedium.compResult_eq_some_iff] at hstA hstB
  have houtA : Univ.output (Univ.compTraj (pA ++ X) (cA * s) x d) = .zero := by
    have h1 : (wA.take (s - 1))[idx]? = wA[idx]? := List.getElem?_take_of_lt hidx_lt
    rw [hwA_take, List.getElem?_replicate, hstA.2, List.getElem?_ofFn] at h1
    simp [hidx_lt, hidx_ltA] at h1
    exact h1.symm
  have houtB : Univ.output (Univ.compTraj (pB ++ X) (cB * s) x d) = .one := by
    have h1 : (wB.take (s - 1))[idx]? = wB[idx]? := List.getElem?_take_of_lt hidx_lt
    rw [hwB_take, List.getElem?_replicate, hstB.2, List.getElem?_ofFn] at h1
    simp [hidx_lt, hidx_ltB] at h1
    exact h1.symm
  rw [heq_state] at houtA
  have : StdSym.zero = StdSym.one := houtA.symm.trans houtB
  cases this

/-! ### Repaired Definition 9.2 (Efficient Universality) and Definition 9.3 -/

/-- **Definition 9.2 (Efficient universality, repaired with time `d * (s + t)`):**
`Univ` can simulate any finite-alphabet standard computing medium `M` by prepending a
program `prog` (depending only on `M`), using space `c * s` and time `d * (s + t)`.
Whenever `s ≤ t` (as in Theorems 9.2–9.3), `d * (s + t) ≤ 2 * d * t = O(t)`. -/
def EfficientlyUniversal {U : Type*} [Fintype U] (Univ : ComputingMedium U) : Prop :=
  ∀ (A : Type) [Fintype A] (M : ComputingMedium A),
    ∃ (prog : List StdSym) (c d : ℕ), 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (X : List StdSym) (s t : ℕ) (w : List StdSym),
        2 ≤ s → X.length ≤ s - 1 → (∀ a ∈ X, a ≠ .hash) →
        M.compResult X s t = some w →
        ∃ w', Univ.compResult (prog ++ X) (c * s) (d * (s + t)) = some w' ∧
              w'.take (s - 1) = w

/-- **Definition 9.3:** `prog` computes string function `f` on `Univ` over domain `E`
with space bound `s` and time bound `t` (producing `f(X)` as the prefix of `Output`). -/
def ComputesWithBounds {U : Type*} [Fintype U] (Univ : ComputingMedium U)
    (prog : List StdSym) {E : Set (List StdSym)} (f : List StdSym → List StdSym)
    (s t : List StdSym → ℕ) : Prop :=
  ∀ X ∈ E, ∃ w', Univ.compResult (prog ++ X) (s X) (t X) = some w' ∧
    w'.take (f X).length = f X

/-! ### Generic 1D Linear-Bounded Tape Machine Embedded in a `ComputingMedium` -/

/-- Head movement direction for a 1D tape machine. -/
inductive MoveDir : Type
  | left  : MoveDir
  | stay  : MoveDir
  | right : MoveDir
  deriving DecidableEq, Repr

/-- A 1D linear-bounded Turing / tape machine over finite control states `Q` and finite
working tape alphabet `Γ` with read-only `Input` track (`Σ₀`) and monotonic `Output` track (`Σ₀`).
Embeds with exact 1-to-1 space and time into a radius-1 `ComputingMedium`. -/
structure TapeMachine (Q Γ : Type*) [Fintype Q] [Fintype Γ] [DecidableEq Q] where
  qInit : Q
  blank : Γ
  /-- Local transition `(q, inp, out, sym) ↦ (q', sym', outWrite?, dir)`. -/
  step  : Q → StdSym → StdSym → Γ → Q × Γ × Option StdSym × MoveDir

namespace TapeMachine

variable {Q Γ : Type*} [Fintype Q] [Fintype Γ] [DecidableEq Q] (TM : TapeMachine Q Γ)

/-- Cell state of the 1D `ComputingMedium` simulating `TM`:
`(inp, out, tape, head, started)`. -/
structure Cell (Q Γ : Type*) where
  inp     : StdSym
  out     : StdSym
  tape    : Γ
  head    : Option Q
  started : Bool
  deriving DecidableEq

instance : Fintype (Cell Q Γ) :=
  Fintype.ofEquiv (StdSym × StdSym × Γ × Option Q × Bool)
    { toFun := fun ⟨i, o, t, h, st⟩ => ⟨i, o, t, h, st⟩
      invFun := fun c => ⟨c.inp, c.out, c.tape, c.head, c.started⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- Next monotonic output given current `out` and optional write `w?`. -/
def applyOut (out : StdSym) (w? : Option StdSym) : StdSym :=
  if out = .star then w?.getD .star else out

theorem applyOut_specLe (out : StdSym) (w? : Option StdSym) :
    out.SpecLe (applyOut out w?) := by
  intro h; simp [applyOut, h]

/-- Radius-1 transition function of the `ComputingMedium` embedding `TM`.
At tick 0, cell `1` (adjacent to left `#` wall) spawns `qInit`; thereafter, a single head
moves at most 1 cell per tick, executing 1 TM step per CA step. -/
def toTr : DetTr (Cell Q Γ) := fun (rL, rC, rR) =>
  if rC.inp = .hash then rC
  else if !rC.started ∧ rL.inp = .hash then
    { rC with head := some TM.qInit, started := true }
  else
    -- Compute own tape/out update if head is currently here
    let (newTape, newOut, stayHead) : Γ × StdSym × Option Q :=
      match rC.head with
      | some q =>
        let (q', g', w?, dir) := TM.step q rC.inp rC.out rC.tape
        (g', applyOut rC.out w?, if dir = .stay then some q' else none)
      | none => (rC.tape, rC.out, none)
    -- Check incoming head from left neighbor moving right
    let fromLeft : Option Q :=
      match rL.head with
      | some q =>
        let (q', _, _, dir) := TM.step q rL.inp rL.out rL.tape
        if dir = .right ∧ rL.inp ≠ .hash then some q' else none
      | none => none
    -- Check incoming head from right neighbor moving left
    let fromRight : Option Q :=
      match rR.head with
      | some q =>
        let (q', _, _, dir) := TM.step q rR.inp rR.out rR.tape
        if dir = .left ∧ rR.inp ≠ .hash then some q' else none
      | none => none
    let newHead : Option Q := stayHead.orElse (fun _ => fromLeft.orElse (fun _ => fromRight))
    { rC with tape := newTape, out := newOut, head := newHead }

/-- Exact 1-to-1 embedding of any finite-state 1D `TapeMachine` into a `ComputingMedium`. -/
def toComputingMedium : ComputingMedium (Cell Q Γ) where
  Tr := TM.toTr
  input := Cell.inp
  output := Cell.out
  allStar := ⟨.star, .star, TM.blank, none, false⟩
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨rL, rC, rR⟩ => by
    dsimp only [toTr]; split_ifs <;> rfl
  output_mono := fun ⟨rL, rC, rR⟩ => by
    dsimp only [toTr]; split_ifs
    · exact StdSym.specLe_refl _
    · exact StdSym.specLe_refl _
    · cases rC.head with
      | none => exact StdSym.specLe_refl _
      | some q => exact applyOut_specLe rC.out _
  quiescent_hash := fun ⟨rL, rC, rR⟩ h => by dsimp at h ⊢; simp [toTr, h]
  quiescent_star := by simp [toTr]
  initCell := fun a => ⟨a, .star, TM.blank, none, false⟩
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

/-- Configuration of `TM` on finite tape `[1, s - 1]` (`pos ∈ [1, s - 1]`). -/
structure Config (Q Γ : Type*) (s : ℕ) where
  pos  : ℕ
  q    : Q
  tape : ℕ → Γ
  out  : ℕ → StdSym

/-- One step of `TM` on finite tape `[1, s - 1]` with fixed input `inp : ℕ → StdSym`
(clamping moves that would hit wall `0` or `s` to stay in-bounds). -/
def stepConfig (s : ℕ) (inp : ℕ → StdSym) (cfg : Config Q Γ s) : Config Q Γ s :=
  let (q', g', w?, dir) := TM.step cfg.q (inp cfg.pos) (cfg.out cfg.pos) (cfg.tape cfg.pos)
  let nextPos : ℕ :=
    match dir with
    | .left  => if 1 < cfg.pos then cfg.pos - 1 else cfg.pos
    | .stay  => cfg.pos
    | .right => if cfg.pos + 1 < s then cfg.pos + 1 else cfg.pos
  { pos  := nextPos
    q    := q'
    tape := Function.update cfg.tape cfg.pos g'
    out  := Function.update cfg.out cfg.pos (applyOut (cfg.out cfg.pos) w?) }

/-- A `TM` step is *wall-safe* on `[1, s - 1]` if it never tries to step onto wall `0` or `s`. -/
def WallSafe (s : ℕ) (inp : ℕ → StdSym) (cfg : Config Q Γ s) : Prop :=
  1 ≤ cfg.pos ∧ cfg.pos < s ∧
  let (_, _, _, dir) := TM.step cfg.q (inp cfg.pos) (cfg.out cfg.pos) (cfg.tape cfg.pos)
  (dir = .left → 1 < cfg.pos) ∧ (dir = .right → cfg.pos + 1 < s)

/-- Exact correspondence between a `TM` configuration on `[1, s - 1]` and a `toComputingMedium`
CA configuration (after tick 1, when cell 1 has spawned `qInit`). -/
def Encodes (X : List StdSym) (s : ℕ) (cfg : Config Q Γ s) (ξ : ℤ → Cell Q Γ) : Prop :=
  ξ 0 = TM.toComputingMedium.hashCell ∧
  ξ (s : ℤ) = TM.toComputingMedium.hashCell ∧
  (∀ x : ℕ, 1 ≤ x → x < s →
    (ξ (x : ℤ)).inp = X.getD (x - 1) .star ∧
    (ξ (x : ℤ)).out = cfg.out x ∧
    (ξ (x : ℤ)).tape = cfg.tape x ∧
    (ξ (x : ℤ)).head = (if x = cfg.pos then some cfg.q else none) ∧
    (ξ (x : ℤ)).started = (x == 1))

/-- Tick 1 of `TM.toComputingMedium.compTraj X s` encodes the initial `TM` configuration
at position `1` in state `qInit` (assuming `X` contains no `#`). -/
theorem encodes_tick_one {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) :
    TM.Encodes X s
      ⟨1, TM.qInit, fun _ => TM.blank, fun _ => .star⟩
      (fun x => TM.toComputingMedium.compTraj X s x 1) := by
  have hget_ne : ∀ x : ℕ, 1 ≤ x → x < s → X.getD (x - 1) .star ≠ .hash := by
    intro x hx1 hxs
    rw [List.getD_eq_getElem?_getD]
    cases h : X[x - 1]? with
    | none => decide
    | some a => exact hX a (List.mem_of_getElem? h)
  refine ⟨TM.toComputingMedium.compTraj_wall_left X s 1,
          TM.toComputingMedium.compTraj_wall_right X s 1, ?_⟩
  intro x hx1 hxs
  have hx_int : TM.toComputingMedium.compInit X s (x : ℤ) =
      ⟨X.getD (x - 1) .star, .star, TM.blank, none, false⟩ := by
    rw [ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
    have hidx : (((x : ℤ) - 1).toNat) = x - 1 := by omega
    rw [hidx]; rfl
  have hne : X.getD (x - 1) .star ≠ .hash := hget_ne x hx1 hxs
  simp only [ComputingMedium.compTraj, evolveZ_succ, evolveZ_zero]
  rw [hx_int]
  by_cases hx1' : x = 1
  · subst hx1'
    have hL : TM.toComputingMedium.compInit X s (((1 : ℕ) : ℤ) - 1) =
        TM.toComputingMedium.hashCell := by
      simpa using TM.toComputingMedium.compInit_zero X s
    rw [hL]
    simp only [toComputingMedium, toTr, ComputingMedium.hashCell, hne, ↓reduceIte,
      Bool.not_false, Bool.true_and, beq_self_eq_true, and_self]
  · have hL : TM.toComputingMedium.compInit X s ((x : ℤ) - 1) =
        ⟨X.getD (x - 2) .star, .star, TM.blank, none, false⟩ := by
      rw [ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
      have hidx : (((x : ℤ) - 1 - 1).toNat) = x - 2 := by omega
      rw [hidx]; rfl
    have hLne : X.getD (x - 2) .star ≠ .hash := hget_ne (x - 1) (by omega) (by omega)
    have hRhead : (TM.toComputingMedium.compInit X s ((x : ℤ) + 1)).head = none := by
      unfold ComputingMedium.compInit
      split_ifs <;> rfl
    have hbeq : (x == 1) = false := beq_false_of_ne hx1'
    rw [hL]
    dsimp only [toComputingMedium, toTr]
    have hRhead' : (ComputingMedium.compInit
        { Tr := TM.toTr, input := Cell.inp, output := Cell.out,
          allStar := ⟨.star, .star, TM.blank, none, false⟩,
          allStar_input := rfl, allStar_output := rfl,
          input_preserved := TM.toComputingMedium.input_preserved,
          output_mono := TM.toComputingMedium.output_mono,
          quiescent_hash := TM.toComputingMedium.quiescent_hash,
          quiescent_star := TM.toComputingMedium.quiescent_star,
          initCell := fun a => ⟨a, .star, TM.blank, none, false⟩,
          initCell_input := fun _ => rfl, initCell_output := fun _ => rfl,
          initCell_star := rfl } X s ((x : ℤ) + 1)).head = none := hRhead
    rw [hRhead']
    simp only [List.getD_eq_getElem?_getD] at hne hLne
    simp [hne, hLne, hx1', hbeq]

/-- **One-step exact simulation of `TapeMachine` by `toComputingMedium`:**
If `ξ` encodes `cfg` and `TM` is wall-safe at `cfg`, then `toTr.stepConfig ξ` encodes
`TM.stepConfig s inp cfg`. -/
theorem encodes_step {X : List StdSym} {s : ℕ} {cfg : Config Q Γ s}
    {ξ : ℤ → Cell Q Γ}
    (hX : ∀ a ∈ X, a ≠ .hash)
    (henc : TM.Encodes X s cfg ξ)
    (hsafe : TM.WallSafe s (fun x => X.getD (x - 1) .star) cfg) :
    TM.Encodes X s (TM.stepConfig s (fun x => X.getD (x - 1) .star) cfg)
      (stepZ TM.toComputingMedium.Tr ξ) := by
  have hget_ne : ∀ x : ℕ, 1 ≤ x → x < s → X.getD (x - 1) .star ≠ .hash := by
    intro x hx1 hxs
    rw [List.getD_eq_getElem?_getD]
    cases h : X[x - 1]? with
    | none => decide
    | some a => exact hX a (List.mem_of_getElem? h)
  obtain ⟨h0, hs_wall, hbody⟩ := henc
  obtain ⟨hpos1, hposs, hsafeL, hsafeR⟩ := hsafe
  refine ⟨?_, ?_, ?_⟩
  · change TM.toTr (ξ (-1), ξ 0, ξ 1) = TM.toComputingMedium.hashCell
    rw [h0]; simp [toTr, toComputingMedium, ComputingMedium.hashCell]
  · change TM.toTr (ξ ((s : ℤ) - 1), ξ (s : ℤ), ξ ((s : ℤ) + 1)) = TM.toComputingMedium.hashCell
    rw [hs_wall]; simp [toTr, toComputingMedium, ComputingMedium.hashCell]
  · intro x hx1 hxs
    obtain ⟨hx_inp, hx_out, hx_tape, hx_head, hx_st⟩ := hbody x hx1 hxs
    have hne : (ξ (x : ℤ)).inp ≠ .hash := by rw [hx_inp]; exact hget_ne x hx1 hxs
    have hnot_spawn : !((ξ (x : ℤ)).started) ∧ (ξ ((x : ℤ) - 1)).inp = .hash → False := by
      intro ⟨hst, hLinp⟩
      by_cases hx1' : x = 1
      · subst hx1'
        have hxst' : (ξ ((1 : ℕ) : ℤ)).started = true := by simpa using hx_st
        rw [hxst'] at hst; simp at hst
      · have hxL := hbody (x - 1) (by omega) (by omega)
        have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
        rw [hcast] at hxL
        exact hget_ne (x - 1) (by omega) (by omega) (hxL.1.symm.trans hLinp)
    -- Characterize left and right neighbor heads
    have hL_info : (ξ ((x : ℤ) - 1)).head =
        (if x = cfg.pos + 1 then some cfg.q else none) ∧
        (x = cfg.pos + 1 →
          (ξ ((x : ℤ) - 1)).inp = X.getD (cfg.pos - 1) .star ∧
          (ξ ((x : ℤ) - 1)).out = cfg.out cfg.pos ∧
          (ξ ((x : ℤ) - 1)).tape = cfg.tape cfg.pos) := by
      by_cases hx1' : x = 1
      · subst hx1'
        have h1 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h1, h0]
        refine ⟨?_, fun h => by omega⟩
        have hne0 : cfg.pos ≠ 0 := by omega
        simp [toComputingMedium, ComputingMedium.hashCell, hne0]
      · have hxL := hbody (x - 1) (by omega) (by omega)
        have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
        rw [hcast] at hxL
        refine ⟨?_, fun h => by
          have hp : x - 1 = cfg.pos := by omega
          rw [hp] at hxL
          exact ⟨hxL.1, hxL.2.1, hxL.2.2.1⟩⟩
        rw [hxL.2.2.2.1]
        have : (x - 1 = cfg.pos) ↔ (x = cfg.pos + 1) := by omega
        simp [this]
    have hR_info : (ξ ((x : ℤ) + 1)).head =
        (if x + 1 = cfg.pos then some cfg.q else none) ∧
        (x + 1 = cfg.pos →
          (ξ ((x : ℤ) + 1)).inp = X.getD (cfg.pos - 1) .star ∧
          (ξ ((x : ℤ) + 1)).out = cfg.out cfg.pos ∧
          (ξ ((x : ℤ) + 1)).tape = cfg.tape cfg.pos) := by
      by_cases hxs' : x + 1 = s
      · have h1 : (x : ℤ) + 1 = (s : ℤ) := by omega
        rw [h1, hs_wall]
        refine ⟨?_, fun h => by omega⟩
        have : x + 1 ≠ cfg.pos := by omega
        simp [toComputingMedium, ComputingMedium.hashCell, this]
      · have hxR := hbody (x + 1) (by omega) (by omega)
        have hcast : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by omega
        rw [hcast] at hxR
        refine ⟨?_, fun h => by rw [← h]; simpa using ⟨hxR.1, hxR.2.1, hxR.2.2.1⟩⟩
        rw [hxR.2.2.2.1]
    -- Unfold `stepConfig` and `toTr` cleanly by cases on `TM.step`
    have hpos_ne_hash : X.getD (cfg.pos - 1) .star ≠ .hash := hget_ne cfg.pos hpos1 hposs
    have hcond1 : ¬ ((ξ (x : ℤ)).inp = .hash) := hne
    have hcond2 : ¬ (!((ξ (x : ℤ)).started) ∧ (ξ ((x : ℤ) - 1)).inp = .hash) := hnot_spawn
    simp only [stepZ, toComputingMedium, toTr, stepConfig, hcond1, hcond2, ↓reduceIte]
    cases hst : TM.step cfg.q (X.getD (cfg.pos - 1) .star) (cfg.out cfg.pos) (cfg.tape cfg.pos) with
    | mk q' rest =>
      cases rest with
      | mk g' rest2 =>
        cases rest2 with
        | mk w? dir =>
          simp only [hst] at hsafeL hsafeR ⊢
          by_cases hxp : x = cfg.pos
          · subst hxp
            have hnotL : cfg.pos ≠ cfg.pos + 1 := by omega
            have hnotR : cfg.pos + 1 ≠ cfg.pos := by omega
            have hLhd : (ξ ((cfg.pos : ℤ) - 1)).head = none := by rw [hL_info.1]; simp
            have hRhd : (ξ ((cfg.pos : ℤ) + 1)).head = none := by rw [hR_info.1]; simp
            rw [hx_head, if_pos rfl, hx_inp, hx_out, hx_tape, hLhd, hRhd]
            dsimp only
            simp only [hst]
            cases dir with
            | left =>
              have h1x : 1 < cfg.pos := hsafeL rfl
              have hne_prev : cfg.pos ≠ cfg.pos - 1 := by omega
              refine ⟨trivial, by simp, by simp, by simp [h1x, hne_prev], hx_st⟩
            | stay =>
              refine ⟨trivial, by simp, by simp, by simp, hx_st⟩
            | right =>
              have hxs1 : cfg.pos + 1 < s := hsafeR rfl
              refine ⟨trivial, by simp, by simp, by simp [hxs1], hx_st⟩
          · have hx_hd : (ξ (x : ℤ)).head = none := by rw [hx_head]; simp [hxp]
            rw [hx_hd]
            by_cases hxL : x = cfg.pos + 1
            · have hnotR : x + 1 ≠ cfg.pos := by omega
              have hRhd : (ξ ((x : ℤ) + 1)).head = none := by rw [hR_info.1]; simp [hnotR]
              have hLhd : (ξ ((x : ℤ) - 1)).head = some cfg.q := by rw [hL_info.1]; simp [hxL]
              obtain ⟨hLi, hLo, hLt⟩ := hL_info.2 hxL
              rw [hLhd, hLi, hLo, hLt, hRhd]
              dsimp only
              simp only [hst]
              cases dir with
              | left =>
                have h1p : 1 < cfg.pos := hsafeL rfl
                have hne1 : x ≠ cfg.pos - 1 := by omega
                refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                  by simp [hx_tape, Function.update_of_ne hxp],
                  by simp [h1p, hne1], hx_st⟩
              | stay =>
                refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                  by simp [hx_tape, Function.update_of_ne hxp],
                  by simp [hxp], hx_st⟩
              | right =>
                have hps : cfg.pos + 1 < s := hsafeR rfl
                have hpos' : X[cfg.pos - 1]?.getD .star ≠ .hash := by
                  simpa [List.getD_eq_getElem?_getD] using hpos_ne_hash
                refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                  by simp [hx_tape, Function.update_of_ne hxp],
                  by simp [hxL, hps, hpos'], hx_st⟩
            · by_cases hxR : x + 1 = cfg.pos
              · have hLhd : (ξ ((x : ℤ) - 1)).head = none := by rw [hL_info.1]; simp [hxL]
                have hRhd : (ξ ((x : ℤ) + 1)).head = some cfg.q := by rw [hR_info.1]; simp [hxR]
                obtain ⟨hRi, hRo, hRt⟩ := hR_info.2 hxR
                rw [hLhd, hRhd, hRi, hRo, hRt]
                dsimp only
                simp only [hst]
                cases dir with
                | left =>
                  have h1p : 1 < cfg.pos := hsafeL rfl
                  have heq1 : x = cfg.pos - 1 := by omega
                  have hpos' : X[cfg.pos - 1]?.getD .star ≠ .hash := by
                    simpa [List.getD_eq_getElem?_getD] using hpos_ne_hash
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [h1p, heq1, hpos'], hx_st⟩
                | stay =>
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hxp], hx_st⟩
                | right =>
                  have hps : cfg.pos + 1 < s := hsafeR rfl
                  have hne1 : x ≠ cfg.pos + 1 := by omega
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hps, hne1], hx_st⟩
              · have hLhd : (ξ ((x : ℤ) - 1)).head = none := by rw [hL_info.1]; simp [hxL]
                have hRhd : (ξ ((x : ℤ) + 1)).head = none := by rw [hR_info.1]; simp [hxR]
                rw [hLhd, hRhd]
                cases dir with
                | left =>
                  have h1p : 1 < cfg.pos := hsafeL rfl
                  have hne1 : x ≠ cfg.pos - 1 := by omega
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [h1p, hne1], hx_st⟩
                | stay =>
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hxp], hx_st⟩
                | right =>
                  have hps : cfg.pos + 1 < s := hsafeR rfl
                  refine ⟨hx_inp, by simp [hx_out, Function.update_of_ne hxp],
                    by simp [hx_tape, Function.update_of_ne hxp],
                    by simp [hxL, hps], hx_st⟩

/-- **Multi-step exact simulation of `TapeMachine` by `toComputingMedium`:**
After `t + 1` CA steps, `TM.toComputingMedium.compTraj X s` encodes the `t`-th iterate
of `TM.stepConfig`! -/
theorem encodes_iter {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (t : ℕ)
    (hsafe : ∀ k < t,
      TM.WallSafe s (fun x => X.getD (x - 1) .star)
        ((TM.stepConfig s (fun x => X.getD (x - 1) .star))^[k]
          ⟨1, TM.qInit, fun _ => TM.blank, fun _ => .star⟩)) :
    TM.Encodes X s
      ((TM.stepConfig s (fun x => X.getD (x - 1) .star))^[t]
        ⟨1, TM.qInit, fun _ => TM.blank, fun _ => .star⟩)
      (fun x => TM.toComputingMedium.compTraj X s x (t + 1)) := by
  induction t with
  | zero => simpa using TM.encodes_tick_one hs hX
  | succ n ih =>
    have hprev := ih (fun k hk => hsafe k (by omega))
    have hstep := TM.encodes_step hX hprev (hsafe n (by omega))
    rw [Function.iterate_succ_apply']
    have hfun : (fun x : ℤ => TM.toComputingMedium.compTraj X s x (n + 1 + 1)) =
        stepZ TM.toComputingMedium.Tr
          (fun y : ℤ => TM.toComputingMedium.compTraj X s y (n + 1)) := by
      funext x
      exact evolveZ_succ TM.toComputingMedium.Tr (TM.toComputingMedium.compInit X s) x (n + 1)
    rw [hfun]
    exact hstep

end TapeMachine

/-! ## Section 9.2: The Rule Language, Self-Simulation, and Theorem 9.2 -/

/-! ### Remark 9.4: Self-Simulation / Kleene Fixpoint Theorem -/

/-- **Remark 9.4 (Kleene Fixpoint / Recursion Theorem):**
Given a universal evaluator `u : Prog → Input → Option Out` and an s-m-n / diagonalization
operator `smn : Prog → Prog → Prog` such that for any computable program transformer
`τ : Prog → Prog` there is a code `e_τ` satisfying `u (smn e_τ p) x = u (τ (smn p p)) x`,
there exists a fixed-point program `q` with `∀ x, u q x = u (τ q) x`. -/
theorem kleene_fixpoint {Prog Input Out : Type*}
    (u : Prog → Input → Option Out)
    (smn : Prog → Prog → Prog)
    (τ : Prog → Prog)
    (hdiag : ∃ e : Prog, ∀ (p : Prog) (x : Input), u (smn e p) x = u (τ (smn p p)) x) :
    ∃ q : Prog, ∀ x : Input, u q x = u (τ q) x := by
  obtain ⟨e, he⟩ := hdiag
  exact ⟨smn e e, fun x => he e x⟩

/-- **Remark 9.4 (`MyText()` / `My-rules` form):**
In a language whose evaluator passes the program's own text as `My-rules` (Definition 9.14),
any transformer `τ` has an immediate self-referential fixed point `q_τ` satisfying
`evalWithSelf q_τ x = u (τ q_τ) x`. -/
theorem myText_fixpoint {Prog Input Out : Type*}
    (u : Prog → Input → Option Out)
    (evalWithSelf : (Prog → Input → Option Out) → Prog → Input → Option Out)
    (hself : ∀ f p x, evalWithSelf f p x = f p x)
    (τ : Prog → Prog) (q : Prog) :
    evalWithSelf (fun myText x => u (τ myText) x) q = fun x => u (τ q) x := by
  funext x
  exact hself _ q x

/-! ### Rule Language Syntax and Semantics (Definitions 9.6–9.14) -/

/-- Neighbor offset `j ∈ {-1, 0, 1}` (`ϑ_j(x) = x + jB`, Notation 9.5). -/
inductive NbOffset : Type
  | left  : NbOffset   -- -1
  | self  : NbOffset   --  0
  | right : NbOffset   -- +1
  deriving DecidableEq, Repr

/-- Select the neighbor state `r_j` from `(r_{-1}, r_0, r_1)`. -/
def NbOffset.select {S : Type*} (r : S × S × S) : NbOffset → S
  | .left  => r.1
  | .self  => r.2.1
  | .right => r.2.2

/-- A contiguous bit-slice field `F = [start, start + len)` (eq. (2.7) & Def. 9.6). -/
structure FieldSlice where
  start : ℕ
  len   : ℕ
  deriving DecidableEq, Repr

namespace FieldSlice

/-- Read the natural number encoded in little-endian binary in slice `F` of `s : BitString Cap`. -/
def readNat {Cap : ℕ} (F : FieldSlice) (s : BitString Cap) : ℕ :=
  ∑ i ∈ Finset.range F.len,
    if h : F.start + i < Cap then (if s ⟨F.start + i, h⟩ then 2 ^ i else 0) else 0

/-- Write natural number `v` (mod `2^F.len`) in little-endian binary into slice `F` of `s`. -/
def writeNat {Cap : ℕ} (F : FieldSlice) (v : ℕ) (s : BitString Cap) : BitString Cap :=
  fun j =>
    if F.start ≤ j.1 ∧ j.1 < F.start + F.len then
      Nat.testBit v (j.1 - F.start)
    else
      s j

/-- A `FieldSlice` write leaves all bits outside `[F.start, F.start + F.len)` untouched. -/
theorem writeNat_outside {Cap : ℕ} (F : FieldSlice) (v : ℕ) (s : BitString Cap)
    {j : Fin Cap} (hj : j.1 < F.start ∨ F.start + F.len ≤ j.1) :
    F.writeNat v s j = s j := by
  unfold writeNat
  have : ¬ (F.start ≤ j.1 ∧ j.1 < F.start + F.len) := by omega
  simp [this]

end FieldSlice

/-- **Definition 9.11 (Location):** A track `F` over an address interval `[lo, hi)`. -/
structure Location where
  field : FieldSlice
  lo    : ℕ
  hi    : ℕ
  deriving DecidableEq, Repr

/-- Address set `space(L) = { a : ℕ | L.lo ≤ a ∧ a < L.hi }` (Definition 9.11). -/
def Location.space (L : Location) : Set ℕ := { a | L.lo ≤ a ∧ a < L.hi }

/-- **Definition 9.6 (Linear condition):** `∑ a_i * val(F_i^{j_i}) ≤ b` with integer
coefficients `a_i` and bound `b`. -/
structure LinCond where
  terms : List (ℤ × NbOffset × FieldSlice)
  bound : ℤ
  deriving DecidableEq, Repr

/-- Evaluate a `LinCond` on neighbor triple `(r_{-1}, r_0, r_1)`. -/
def LinCond.eval {Cap : ℕ} (c : LinCond) (r : BitString Cap × BitString Cap × BitString Cap) :
    Bool :=
  decide ((c.terms.map fun (a, j, F) => a * (F.readNat (j.select r) : ℤ)).sum ≤ c.bound)

/-- Linear-time field operations available in elementary rules (Definitions 9.6 & 9.14). -/
inductive LinTimeOp : Type
  | const (v : ℕ) : LinTimeOp
  | copy (j : NbOffset) (F : FieldSlice) : LinTimeOp
  | addConst (j : NbOffset) (F : FieldSlice) (c : ℕ) : LinTimeOp
  | addMod (j : NbOffset) (F : FieldSlice) (c m : ℕ) : LinTimeOp
  | add (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | sub (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | mul (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | div (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | mod (j₁ : NbOffset) (F₁ : FieldSlice) (j₂ : NbOffset) (F₂ : FieldSlice) : LinTimeOp
  | paramAt (paramIdx : ℕ) (addrField : FieldSlice) (offset : ℕ) : LinTimeOp
  | myRulesAt (addrField : FieldSlice) (offset : ℕ) : LinTimeOp
  deriving DecidableEq, Repr

/-- Named parameter environment `Param_1 = s_1, ...` plus `My-rules` (Definition 9.14, eq. (9.2)). -/
structure ParamEnv where
  params  : List (List ℕ)
  myRules : List ℕ
  deriving DecidableEq, Repr

/-- Evaluate a `LinTimeOp` in environment `env` on `(r_{-1}, r_0, r_1)`. -/
def LinTimeOp.eval {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) : LinTimeOp → ℕ
  | .const v => v
  | .copy j F => F.readNat (j.select r)
  | .addConst j F c => F.readNat (j.select r) + c
  | .addMod j F c m => if m = 0 then 0 else (F.readNat (j.select r) + c) % m
  | .add j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) + F₂.readNat (j₂.select r)
  | .sub j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) - F₂.readNat (j₂.select r)
  | .mul j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) * F₂.readNat (j₂.select r)
  | .div j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) / F₂.readNat (j₂.select r)
  | .mod j₁ F₁ j₂ F₂ => F₁.readNat (j₁.select r) % F₂.readNat (j₂.select r)
  | .paramAt idx aF off =>
      let a := aF.readNat r.2.1
      (env.params.getD idx []).getD (a - off) 0
  | .myRulesAt aF off =>
      let a := aF.readNat r.2.1
      env.myRules.getD (a - off) 0

/-- **Definition 9.6 (Elementary rule):** `if C₁ ∧ ... ∧ C_k then F ← f(...)`. -/
structure ElemRule where
  conds  : List LinCond
  target : FieldSlice
  rhs    : LinTimeOp
  deriving DecidableEq, Repr

/-- Apply a single elementary rule to current accumulator `acc`, reading guards/RHS from `r`. -/
def ElemRule.apply {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) (rl : ElemRule) (acc : BitString Cap) :
    BitString Cap :=
  if rl.conds.all (·.eval r) then
    rl.target.writeNat (rl.rhs.eval env r) acc
  else
    acc

/-- Evaluate a priority list of elementary rules (earliest rules = lowest priority / default;
later rules override, matching Definition 9.6). -/
def evalElemRules {Cap : ℕ} (env : ParamEnv) (rules : List ElemRule)
    (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) : BitString Cap :=
  rules.foldl (fun s rl => rl.apply env r s) acc

theorem evalElemRules_append {Cap : ℕ} (env : ParamEnv) (rs₁ rs₂ : List ElemRule)
    (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) :
    evalElemRules env (rs₁ ++ rs₂) r acc = evalElemRules env rs₂ r (evalElemRules env rs₁ r acc) := by
  simp [evalElemRules, List.foldl_append]

/-- **Definitions 9.7–9.14 (Structured Rule Language):**
Includes elementary rules, parallel (`par` / `pfor`), serial (`seqAge` via `Age`),
guarded conditional (`guard`), `Write` (Alg. 9.2), and `Write-param` / `My-rules` (Def. 9.14). -/
inductive RuleStmt : Type
  | skip : RuleStmt
  | elem (rl : ElemRule) : RuleStmt
  | guard (cs : List LinCond) (body : RuleStmt) : RuleStmt
  | par (s₁ s₂ : RuleStmt) : RuleStmt
  | seqAge (ageF : FieldSlice) (t₁ t₂ t₃ : ℕ) (s₁ s₂ : RuleStmt) : RuleStmt
  | pfor (stmts : List RuleStmt) : RuleStmt
  | writeRun (addrF targetF : FieldSlice) (Q a m n v₀ v₁ : ℕ) : RuleStmt
  | writeParam (addrF targetF : FieldSlice) (Q a len paramIdx : ℕ) : RuleStmt
  deriving Repr

/-- Linear condition `lo ≤ F.self` and `F.self < hi` (i.e. `F ≤ hi - 1` and `-F ≤ -lo`). -/
def inRangeConds (F : FieldSlice) (lo hi : ℕ) : List LinCond :=
  if hi = 0 then [{ terms := [], bound := -1 }]
  else
    [ { terms := [(-1, .self, F)], bound := -(lo : ℤ) },
      { terms := [(1, .self, F)],  bound := (hi - 1 : ℤ) } ]

theorem inRangeConds_eval {Cap : ℕ} (F : FieldSlice) (lo hi : ℕ)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    (inRangeConds F lo hi).all (·.eval r) = decide (lo ≤ F.readNat r.2.1 ∧ F.readNat r.2.1 < hi) := by
  unfold inRangeConds
  split_ifs with h0
  · subst h0; simp [LinCond.eval]
  · simp only [List.all_cons, List.all_nil, Bool.and_true, LinCond.eval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, NbOffset.select]
    by_cases h1 : lo ≤ F.readNat r.2.1 <;> by_cases h2 : F.readNat r.2.1 < hi <;>
      simp [h1, h2]

/-- Direct denotational semantics of structured `RuleStmt`. -/
def RuleStmt.eval {Cap : ℕ} (env : ParamEnv)
    (r : BitString Cap × BitString Cap × BitString Cap) :
    RuleStmt → BitString Cap → BitString Cap
  | .skip, acc => acc
  | .elem rl, acc => rl.apply env r acc
  | .guard cs body, acc => if cs.all (·.eval r) then body.eval env r acc else acc
  | .par s₁ s₂, acc => s₂.eval env r (s₁.eval env r acc)
  | .seqAge ageF t₁ t₂ t₃ s₁ s₂, acc =>
      let acc₁ := if (inRangeConds ageF t₁ t₂).all (·.eval r) then s₁.eval env r acc else acc
      if (inRangeConds ageF t₂ t₃).all (·.eval r) then s₂.eval env r acc₁ else acc₁
  | .pfor stmts, acc => stmts.foldl (fun a s => s.eval env r a) acc
  | .writeRun addrF targetF Q a m n v₀ v₁, acc =>
      let acc₁ :=
        if (inRangeConds addrF a (min Q (a + m))).all (·.eval r) then
          targetF.writeNat v₀ acc
        else acc
      if (inRangeConds addrF (a + m) (min Q (a + m + n))).all (·.eval r) then
        targetF.writeNat v₁ acc₁
      else acc₁
  | .writeParam addrF targetF Q a len paramIdx, acc =>
      if (inRangeConds addrF a (min Q (a + len))).all (·.eval r) then
        targetF.writeNat ((LinTimeOp.paramAt paramIdx addrF a).eval env r) acc
      else acc

/-- Translation of any structured `RuleStmt` into a flat list of `ElemRule`s
(Gács, Section 9.2, lines 3911–3912). -/
def RuleStmt.desugar : RuleStmt → List ElemRule
  | .skip => []
  | .elem rl => [rl]
  | .guard cs body => body.desugar.map fun rl => { rl with conds := cs ++ rl.conds }
  | .par s₁ s₂ => s₁.desugar ++ s₂.desugar
  | .seqAge ageF t₁ t₂ t₃ s₁ s₂ =>
      (s₁.desugar.map fun rl => { rl with conds := inRangeConds ageF t₁ t₂ ++ rl.conds }) ++
      (s₂.desugar.map fun rl => { rl with conds := inRangeConds ageF t₂ t₃ ++ rl.conds })
  | .pfor stmts => stmts.flatMap RuleStmt.desugar
  | .writeRun addrF targetF Q a m n v₀ v₁ =>
      [ { conds := inRangeConds addrF a (min Q (a + m)), target := targetF, rhs := .const v₀ },
        { conds := inRangeConds addrF (a + m) (min Q (a + m + n)), target := targetF, rhs := .const v₁ } ]
  | .writeParam addrF targetF Q a len paramIdx =>
      [ { conds := inRangeConds addrF a (min Q (a + len)),
          target := targetF, rhs := .paramAt paramIdx addrF a } ]

private lemma evalElemRules_map_guard {Cap : ℕ} (env : ParamEnv) (cs : List LinCond)
    (rs : List ElemRule) (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap) :
    evalElemRules env (rs.map fun rl => { rl with conds := cs ++ rl.conds }) r acc =
      if cs.all (·.eval r) then evalElemRules env rs r acc else acc := by
  induction rs generalizing acc with
  | nil => simp [evalElemRules]
  | cons rl rest ih =>
    have hstep : evalElemRules env
        ((rl :: rest).map fun rl => { rl with conds := cs ++ rl.conds }) r acc =
        evalElemRules env (rest.map fun rl => { rl with conds := cs ++ rl.conds }) r
          (ElemRule.apply env r { rl with conds := cs ++ rl.conds } acc) := rfl
    rw [hstep]
    by_cases hc : cs.all (·.eval r) = true
    · have happ : ElemRule.apply env r { rl with conds := cs ++ rl.conds } acc =
          ElemRule.apply env r rl acc := by
        simp [ElemRule.apply, List.all_append, hc]
      rw [happ, ih, if_pos hc]
      simp [hc, evalElemRules]
    · have happ : ElemRule.apply env r { rl with conds := cs ++ rl.conds } acc = acc := by
        simp [ElemRule.apply, List.all_append, hc]
      rw [happ, ih, if_neg hc, if_neg hc]

/-- **Desugaring Soundness (Section 9.2, lines 3911–3912):**
Every structured `RuleStmt` is semantically equivalent to its desugared list of elementary rules. -/
theorem RuleStmt.desugar_equiv {Cap : ℕ} (env : ParamEnv) :
    ∀ (s : RuleStmt) (r : BitString Cap × BitString Cap × BitString Cap) (acc : BitString Cap),
      evalElemRules env s.desugar r acc = s.eval env r acc
  | .skip, _, _ => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .elem rl, r, acc => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .guard cs body, r, acc => by
      simp only [desugar, RuleStmt.eval, evalElemRules_map_guard]
      rw [RuleStmt.desugar_equiv env body r acc]
  | .par s₁ s₂, r, acc => by
      simp only [desugar, RuleStmt.eval, evalElemRules_append]
      rw [RuleStmt.desugar_equiv env s₁ r acc, RuleStmt.desugar_equiv env s₂ r _]
  | .seqAge ageF t₁ t₂ t₃ s₁ s₂, r, acc => by
      simp only [desugar, RuleStmt.eval, evalElemRules_append, evalElemRules_map_guard]
      rw [RuleStmt.desugar_equiv env s₁ r acc, RuleStmt.desugar_equiv env s₂ r _]
  | .pfor [], _, _ => by simp [desugar, evalElemRules, RuleStmt.eval]
  | .pfor (st :: rest), r, acc => by
      simp only [desugar, List.flatMap_cons, evalElemRules_append, RuleStmt.eval, List.foldl_cons]
      rw [RuleStmt.desugar_equiv env st r acc]
      simpa [desugar, RuleStmt.eval] using RuleStmt.desugar_equiv env (.pfor rest) r _
  | .writeRun addrF targetF Q a m n v₀ v₁, r, acc => by
      simp [desugar, evalElemRules, RuleStmt.eval, ElemRule.apply, LinTimeOp.eval]
  | .writeParam addrF targetF Q a len paramIdx, r, acc => by
      simp [desugar, evalElemRules, RuleStmt.eval, ElemRule.apply]

/-! ### Example 9.10: Algorithm 9.1 (`March_0`) -/

/-- Cell state for `Algorithm 9.1: rule March_0` (Example 9.10, p. 87). -/
structure MarchCell (S : Type*) (U : ℕ) where
  cur  : S
  prev : S
  age  : Fin U
  deriving DecidableEq

/-- Centered modular difference `a amod U` (Example 9.10): for `U ≥ 3`, distinguishes
`age_j - age ∈ {0, 1}` (ready) from `-1` (behind) modulo `U`. -/
def marchReady {U : ℕ} (a b : Fin U) : Bool :=
  b.1 = a.1 ∨ b.1 = (a.1 + 1) % U

/-- **Algorithm 9.1 (`March_0`, Example 9.10, p. 87):**
A cell advances `(Prev, Cur, Age) ← (Cur, Tr_2(r(-1), r(0), r(1)), Age + 1 mod U)` iff
both neighbors have `Age_j ∈ {Age, Age + 1 mod U}`, reading `Cur_j` when `Age_j = Age`
and `Prev_j` otherwise. -/
def march0Tr {S : Type*} {U : ℕ} (hU : 0 < U) (Tr₂ : DetTr S) : DetTr (MarchCell S U) :=
  fun (rL, rC, rR) =>
    let pick (nb : MarchCell S U) : S := if nb.age = rC.age then nb.cur else nb.prev
    if marchReady rC.age rL.age && marchReady rC.age rR.age then
      { prev := rC.cur
        cur  := Tr₂ (pick rL, rC.cur, pick rR)
        age  := ⟨(rC.age.1 + 1) % U, Nat.mod_lt _ hU⟩ }
    else
      rC

/-- On a synchronized configuration (all cells at the same age `a` with `cur x = ξ x`),
one step of `March_0` advances every cell to `stepZ Tr₂ ξ x` with `prev = ξ x` and
age `(a + 1) mod U`. -/
theorem march0_sync_step {S : Type*} {U : ℕ} (hU : 0 < U) (Tr₂ : DetTr S)
    (ξ prevξ : ℤ → S) (a : Fin U) :
    stepZ (march0Tr hU Tr₂) (fun x => ⟨ξ x, prevξ x, a⟩) =
      fun x => ⟨stepZ Tr₂ ξ x, ξ x, ⟨(a.1 + 1) % U, Nat.mod_lt _ hU⟩⟩ := by
  funext x
  simp [stepZ, march0Tr, marchReady]

/-! ## Section 9.3: Basic Block Simulation (Algorithms 9.3–9.7, Condition 9.20, Theorem 9.3) -/

/-! ### Mail Tracks, Colony Edges, Erratum (9.4), and Exact Mail Delivery (`Copy`) -/

/-- Mail track family index `k ∈ {-1, 0, 1}` (eq. (9.3)). -/
inductive MailDir : Type
  | neg  : MailDir   -- -1 (mail flowing left)
  | zero : MailDir   --  0 (intra-colony mail)
  | pos  : MailDir   -- +1 (mail flowing right)
  deriving DecidableEq, Repr

/-- Mail track sense `d ∈ {-1, 1}` (eq. (9.3)): for `k ≠ 0`, `send (+1)` sends toward the
destination colony and `recv (-1)` receives from the source colony; for `k = 0`, `±1`
indicates left/right direction within the colony. -/
inductive MailSense : Type
  | recv : MailSense   -- -1
  | send : MailSense   -- +1
  deriving DecidableEq, Repr

/-- Mail track index `(k, d) ∈ Mail-ind = {-1, 0, 1} × {-1, 1}` (eq. (9.3)). -/
abbrev MailIdx : Type := MailDir × MailSense

instance : Fintype MailDir where
  elems := {.neg, .zero, .pos}
  complete := fun k => by cases k <;> simp

instance : Fintype MailSense where
  elems := {.recv, .send}
  complete := fun d => by cases d <;> simp

def MailDir.sign : MailDir → ℤ
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def MailSense.sign : MailSense → ℤ
  | .recv => -1
  | .send => 1

def MailSense.flip : MailSense → MailSense
  | .recv => .send
  | .send => .recv

/-- Colony-edge predicate `Edge_j(x) ∈ {0, 1, ∞}` (p. 91). -/
inductive EdgeKind : Type
  | sameCol  : EdgeKind   -- 0: x and x + j are in the same colony
  | adjCol   : EdgeKind   -- 1: x and x + j are endcells of two adjacent colonies
  | abnormal : EdgeKind   -- ∞: inconsistent addresses
  deriving DecidableEq, Repr

/-- Compute `Edge_j(x)` from `(addr(x), addr(x + j))` for colony size `Q` and step `j ∈ {-1, 1}`
(p. 91–92). -/
def edgeKindOf (Q : ℕ) (j : ℤ) (ax ay : ℕ) : EdgeKind :=
  if j = 1 then
    if ax + 1 = ay ∧ ay < Q then .sameCol
    else if ax + 1 = Q ∧ ay = 0 then .adjCol
    else .abnormal
  else if j = -1 then
    if ay + 1 = ax ∧ ax < Q then .sameCol
    else if ax = 0 ∧ ay + 1 = Q then .adjCol
    else .abnormal
  else
    .abnormal

/-- Gács's **literal** eq. (9.4) neighbor-direction & peer-track formula (p. 92, lines 4191–4196):
returns `some (j, peer(k, d))` when defined, else `none`. -/
def peerPaper (edgeL edgeR : EdgeKind) (k : MailDir) (d : MailSense) :
    Option (ℤ × MailIdx) :=
  let edgeAt (j : ℤ) : EdgeKind := if j = -1 then edgeL else edgeR
  match k with
  | .zero =>
      let j := -d.sign
      if edgeAt j = .sameCol then some (j, (.zero, d)) else none
  | .neg | .pos =>
      let kd := k.sign * d.sign
      if edgeAt (-kd) = .sameCol then some (-kd, (k, d))
      else if edgeAt kd ≠ .sameCol then some (kd, (k, d.flip))
      else none

/-- **Machine-Verified Erratum (eq. (9.4), p. 92):**
Under Gács's literal eq. (9.4), for `Q ≥ 3`, consider two adjacent aligned colonies
`A = [0, Q)` and `B = [Q, 2Q)`. On receiving track `(k = +1, d = -1)`:
- Cell `Q` (left endcell of `B`, with `Edge_{-1}(Q) = 1`, `Edge_{+1}(Q) = 0`) reads from
  `j = -1` (cell `Q - 1` of `A`, track `(+1, +1)`) — wait: actually `Edge_{-kd} = Edge_{+1} = 0`
  holds FIRST, so cell `Q` ALREADY reads from `j = +1` (cell `Q + 1`!) instead of `Q - 1`,
  AND cell `Q + 1` ALSO reads from `j = +1` (cell `Q + 2`) instead of `Q`!
Thus incoming mail on `(+1, -1)` moves **leftward** instead of rightward and NEVER propagates
from `A` across `B`. -/
theorem erratum_9_4_mail_trapped {Q : ℕ} (hQ : 3 ≤ Q) :
    let edgeL_Q  := edgeKindOf Q (-1) 0 (Q - 1)   -- adjCol (1)
    let edgeR_Q  := edgeKindOf Q 1    0 1         -- sameCol (0)
    let edgeL_Q1 := edgeKindOf Q (-1) 1 0         -- sameCol (0)
    let edgeR_Q1 := edgeKindOf Q 1    1 2         -- sameCol (0)
    peerPaper edgeL_Q  edgeR_Q  .pos .recv = some (1, (.pos, .recv)) ∧
    peerPaper edgeL_Q1 edgeR_Q1 .pos .recv = some (1, (.pos, .recv)) := by
  have h1 : edgeKindOf Q (-1) 0 (Q - 1) = .adjCol := by unfold edgeKindOf; simp; omega
  have h2 : edgeKindOf Q 1 0 1 = .sameCol := by unfold edgeKindOf; simp; omega
  have h3 : edgeKindOf Q (-1) 1 0 = .sameCol := by unfold edgeKindOf; simp; omega
  have h4 : edgeKindOf Q 1 1 2 = .sameCol := by unfold edgeKindOf; simp; omega
  simp [peerPaper, h1, h2, h3, h4, MailDir.sign, MailSense.sign]

/-- **Repaired eq. (9.4) (`peer(k, d)`):**
For `k = 0`, mail moves in direction `d` (reading from `j = -d`) within the same colony.
For `k ∈ {-1, 1}`, mail ALWAYS flows in direction `+k` (reading from `j = -k`):
- if `Edge_{-k}(x) = 0` (same colony): stay on track `(k, d)`;
- if `Edge_{-k}(x) = 1` (colony boundary) and `d = -1` (receiving track): cross from `(k, +1)`!
- otherwise undefined (stopping mail at colony boundaries so it crosses at most once). -/
def peerRepaired (edgeL edgeR : EdgeKind) (k : MailDir) (d : MailSense) :
    Option (ℤ × MailIdx) :=
  let edgeAt (j : ℤ) : EdgeKind := if j = -1 then edgeL else edgeR
  match k with
  | .zero =>
      let j := -d.sign
      if edgeAt j = .sameCol then some (j, (.zero, d)) else none
  | .neg | .pos =>
      let j := -k.sign
      match edgeAt j, d with
      | .sameCol, d => some (j, (k, d))
      | .adjCol, .recv => some (j, (k, .send))
      | _, _ => none

/-- Mail packet `(Toaddr, Info)` on a single mail track (`none` = empty/Undef). -/
abbrev MailPacket (Info : Type*) : Type _ := Option (ℕ × Info)

/-- One synchronous step of **Algorithm 9.5 (`Move-mail`)** on an aligned `Q`-colony lattice
(`addr(x) = (x % Q).toNat`) for a single track family `k ∈ {-1, 0, 1}` using `peerRepaired`. -/
def moveMailStep {Info : Type*} (Q : ℕ) (mail : ℤ → MailIdx → MailPacket Info) :
    ℤ → MailIdx → MailPacket Info :=
  fun x ⟨k, d⟩ =>
    let ax : ℕ := (x % (Q : ℤ)).toNat
    let aL : ℕ := ((x - 1) % (Q : ℤ)).toNat
    let aR : ℕ := ((x + 1) % (Q : ℤ)).toNat
    match peerRepaired (edgeKindOf Q (-1) ax aL) (edgeKindOf Q 1 ax aR) k d with
    | some (j, idx') => mail (x + j) idx'
    | none => none

private lemma aligned_addr_eq {Q : ℕ} (hQ : 0 < Q) (y : ℤ) {i : ℕ} (hi : i < Q) :
    ((y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ)).toNat = i := by
  have h1 : (y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ) = (i : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]; omega

private lemma aligned_edgeL_interior {Q : ℕ} (hQ : 0 < Q) (y : ℤ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < Q) :
    edgeKindOf Q (-1) ((y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + (i : ℤ) - 1) % (Q : ℤ)).toNat) = .sameCol := by
  rw [aligned_addr_eq hQ y h2]
  have hprev : y * (Q : ℤ) + (i : ℤ) - 1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
  rw [hprev, aligned_addr_eq hQ y (by omega)]
  unfold edgeKindOf; simp; omega

private lemma aligned_edgeL_zero {Q : ℕ} (hQ : 0 < Q) (y : ℤ) :
    edgeKindOf Q (-1) ((y * (Q : ℤ) + (0 : ℕ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + (0 : ℕ) - 1) % (Q : ℤ)).toNat) = .adjCol := by
  rw [aligned_addr_eq hQ y hQ]
  have hprev : y * (Q : ℤ) + ((0 : ℕ) : ℤ) - 1 = (y - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
    have : (1 : ℤ) ≤ (Q : ℤ) := by omega
    zify [show 1 ≤ Q by omega]; ring
  rw [hprev, aligned_addr_eq hQ (y - 1) (by omega)]
  unfold edgeKindOf; simp; omega

private lemma aligned_edgeR_interior {Q : ℕ} (hQ : 0 < Q) (y : ℤ) {i : ℕ} (h2 : i + 1 < Q) :
    edgeKindOf Q 1 ((y * (Q : ℤ) + (i : ℤ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + (i : ℤ) + 1) % (Q : ℤ)).toNat) = .sameCol := by
  rw [aligned_addr_eq hQ y (by omega)]
  have hnext : y * (Q : ℤ) + (i : ℤ) + 1 = y * (Q : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
  rw [hnext, aligned_addr_eq hQ y h2]
  unfold edgeKindOf; simp; omega

private lemma aligned_edgeR_last {Q : ℕ} (hQ : 0 < Q) (y : ℤ) :
    edgeKindOf Q 1 ((y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ)) % (Q : ℤ)).toNat
      (((y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1) % (Q : ℤ)).toNat) = .adjCol := by
  rw [aligned_addr_eq hQ y (by omega)]
  have hnext : y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (y + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
    zify [show 1 ≤ Q by omega]; ring
  rw [hnext, aligned_addr_eq hQ (y + 1) hQ]
  unfold edgeKindOf; simp; omega

/-- **Rightward inter-colony mail transport (`k = pos`):**
After `t` steps of `Move-mail` on an aligned `Q`-colony lattice:
- for `i < Q` and `t ≤ i`: `(pos, send)` at `y * Q + i` holds what started at `y * Q + (i - t)` on `(pos, send)`;
- for `i < Q` and `i < t ≤ i + Q`: `(pos, recv)` at `y * Q + i` holds what started at `(y - 1) * Q + (i + Q - t)` on `(pos, send)`. -/
theorem moveMail_pos_send {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), t ≤ i → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.pos, .send) =
        init (y * (Q : ℤ) + ((i - t : ℕ) : ℤ)) (.pos, .send) := by
  intro t
  induction t with
  | zero => intro y i _ _; simp
  | succ n ih =>
    intro y i hle hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    have heL := aligned_edgeL_interior hQ y (by omega : 1 ≤ i) hi
    dsimp only [moveMailStep]
    simp only [heL, peerRepaired, MailDir.sign, ↓reduceIte]
    have hprev : y * (Q : ℤ) + (i : ℤ) + -1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
    rw [hprev, ih y (i - 1) (by omega) (by omega)]
    congr 2; omega

theorem moveMail_pos_recv {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), i < t → t ≤ i + Q → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.pos, .recv) =
        init ((y - 1) * (Q : ℤ) + ((i + Q - t : ℕ) : ℤ)) (.pos, .send) := by
  intro t
  induction t with
  | zero => intro y i hlt _ _; omega
  | succ n ih =>
    intro y i hlt hle hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    dsimp only [moveMailStep]
    by_cases hi0 : i = 0
    · subst hi0
      have heL := aligned_edgeL_zero hQ y
      simp only [heL, peerRepaired, MailDir.sign, ↓reduceIte]
      have hprev : y * (Q : ℤ) + ((0 : ℕ) : ℤ) + -1 = (y - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ Q by omega]; ring
      rw [hprev]
      dsimp only [prev]
      rw [moveMail_pos_send hQ init n (y - 1) (Q - 1) (by omega) (by omega)]
      congr 2; omega
    · have heL := aligned_edgeL_interior hQ y (by omega : 1 ≤ i) hi
      simp only [heL, peerRepaired, MailDir.sign, ↓reduceIte]
      have hprev : y * (Q : ℤ) + (i : ℤ) + -1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
      rw [hprev, ih y (i - 1) (by omega) (by omega) (by omega)]
      congr 2; omega

/-- **Leftward inter-colony mail transport (`k = neg`):**
Symmetric exact transport from colony `y + 1` into colony `y` on track `(.neg, .send → .recv)`. -/
theorem moveMail_neg_send {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), i + t < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.neg, .send) =
        init (y * (Q : ℤ) + ((i + t : ℕ) : ℤ)) (.neg, .send) := by
  intro t
  induction t with
  | zero => intro y i _; simp
  | succ n ih =>
    intro y i hlt
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    have heR := aligned_edgeR_interior hQ y (by omega : i + 1 < Q)
    dsimp only [moveMailStep]
    simp only [heR, peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
    have hnext : y * (Q : ℤ) + (i : ℤ) + 1 = y * (Q : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
    rw [hnext, ih y (i + 1) (by omega)]
    congr 2; omega

theorem moveMail_neg_recv {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), Q ≤ i + t → i + t < 2 * Q → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.neg, .recv) =
        init ((y + 1) * (Q : ℤ) + ((i + t - Q : ℕ) : ℤ)) (.neg, .send) := by
  intro t
  induction t with
  | zero => intro y i h1 _ h3; omega
  | succ n ih =>
    intro y i h1 h2 hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    dsimp only [moveMailStep]
    by_cases hiLast : i + 1 = Q
    · have hi_eq : i = Q - 1 := by omega
      subst hi_eq
      have heR := aligned_edgeR_last hQ y
      simp only [heR, peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      have hnext : y * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (y + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
        zify [show 1 ≤ Q by omega]; ring
      rw [hnext]
      dsimp only [prev]
      rw [moveMail_neg_send hQ init n (y + 1) 0 (by omega)]
      congr 2; omega
    · have heR := aligned_edgeR_interior hQ y (by omega : i + 1 < Q)
      simp only [heR, peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      have hnext : y * (Q : ℤ) + (i : ℤ) + 1 = y * (Q : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
      rw [hnext, ih y (i + 1) (by omega) (by omega) (by omega)]
      congr 2; omega

/-- **Algorithm 9.6 (`Copy` delivery theorem):**
For any colony `y`, posting `F` from `[a, a + n)` onto `(.pos, .send)` delivers the exact
left-neighbor colony string `F((y - 1) * Q + a + r)` to `y * Q + (b + r)` at tick
`t = Q + b - a < 2 * Q`, and symmetrically `(.neg, .send)` delivers the exact right-neighbor
colony string `F((y + 1) * Q + a + r)` to `y * Q + (b + r)` at tick `t = Q + a - b < 2 * Q`! -/
theorem copy_neighbors_correct {Info : Type*} {Q a b n : ℕ} (hQ : 0 < Q)
    (ha : a + n ≤ Q) (hb : b + n ≤ Q) (F : ℤ → Info) :
    let init : ℤ → MailIdx → MailPacket Info := fun x idx =>
      let i := (x % (Q : ℤ)).toNat
      if a ≤ i ∧ i < a + n then
        match idx with
        | (.pos, .send) | (.neg, .send) => some (b + (i - a), F x)
        | _ => none
      else none
    (∀ (y : ℤ) (r : ℕ), r < n →
      let tL : ℕ := Q + b - a
      tL < 2 * Q ∧
      ((moveMailStep Q)^[tL] init) (y * (Q : ℤ) + ((b + r : ℕ) : ℤ)) (.pos, .recv) =
        some (b + r, F ((y - 1) * (Q : ℤ) + ((a + r : ℕ) : ℤ)))) ∧
    (∀ (y : ℤ) (r : ℕ), r < n →
      let tR : ℕ := Q + a - b
      tR < 2 * Q ∧
      ((moveMailStep Q)^[tR] init) (y * (Q : ℤ) + ((b + r : ℕ) : ℤ)) (.neg, .recv) =
        some (b + r, F ((y + 1) * (Q : ℤ) + ((a + r : ℕ) : ℤ)))) := by
  intro init
  constructor
  · intro y r hr
    refine ⟨by omega, ?_⟩
    rw [moveMail_pos_recv hQ init (Q + b - a) y (b + r) (by omega) (by omega) (by omega)]
    have hidx : b + r + Q - (Q + b - a) = a + r := by omega
    rw [hidx]
    simp only [init, aligned_addr_eq hQ (y - 1) (by omega : a + r < Q)]
    have hcond : a ≤ a + r ∧ a + r < a + n := ⟨by omega, by omega⟩
    simp [hcond]
  · intro y r hr
    refine ⟨by omega, ?_⟩
    rw [moveMail_neg_recv hQ init (Q + a - b) y (b + r) (by omega) (by omega) (by omega)]
    have hidx : b + r + (Q + a - b) - Q = a + r := by omega
    rw [hidx]
    simp only [init, aligned_addr_eq hQ (y + 1) (by omega : a + r < Q)]
    have hcond : a ≤ a + r ∧ a + r < a + n := ⟨by omega, by omega⟩
    simp [hcond]

/-! ### Condition 9.20 and Existence of Self-Simulation Parameters -/

/-- **Condition 9.20 (Parameter Inequalities for Basic Block Simulation, pp. 95–96):**
Given cell capacities `Cap₁, Cap₂`, program length `progLen`, interpreter coefficient
`interprCoe`, universal cell capacity `CapUniv`, and overhead constants `c₁, c₂`:
1. Cell Capacity Lower Bound: `Cap₁ ≥ c₁ * ⌈log₂ U⌉ + CapUniv + c₂`
2. Colony Size Lower Bound: `Q ≥ interprCoe * (Cap₂ + progLen + ⌈log₂ U⌉ + 1)`
3. Work Period Lower Bound: `U ≥ 3 * Q + interprCoe * (progLen + 1)^2 * Cap₂`. -/
structure Cond9_20 (c₁ c₂ CapUniv interprCoe progLen Cap₁ Cap₂ Q U : ℕ) : Prop where
  cap_lb : c₁ * Nat.clog 2 U + CapUniv + c₂ ≤ Cap₁
  col_lb : interprCoe * (Cap₂ + progLen + Nat.clog 2 U + 1) ≤ Q
  per_lb : 3 * Q + interprCoe * (progLen + 1) ^ 2 * Cap₂ ≤ U

private lemma mul_clog_le_of_large (A B : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, A * Nat.clog 2 (B * k + B) + A ≤ k := by
  -- Choose `m` so `2^m ≥ max (B + 1) (4 * A + 4)`, and set `k₀ = 2^(2 * m)`.
  let m : ℕ := max (Nat.clog 2 (B + 1)) (Nat.clog 2 (4 * A + 4)) + 2
  have hm2 : 2 ≤ m := by omega
  have h2m_B : B + 1 ≤ 2 ^ m := by
    have h1 : B + 1 ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.clog 2 (B + 1) ≤ m := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have h2m_A : 4 * A + 4 ≤ 2 ^ m := by
    have h1 : 4 * A + 4 ≤ 2 ^ Nat.clog 2 (4 * A + 4) := Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.clog 2 (4 * A + 4) ≤ m := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  refine ⟨2 ^ (2 * m), Nat.one_le_two_pow, ?_⟩
  intro k hk
  -- Let `r = Nat.clog 2 k`, so `2^(r - 1) < k ≤ 2^r` and `2 * m ≤ r`.
  let r : ℕ := Nat.clog 2 k
  have hr_ge : 2 * m ≤ r := by
    have h1 := Nat.clog_mono_right 2 hk
    rwa [Nat.clog_pow 2 (2 * m) (by norm_num)] at h1
  have hk_le : k ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) k
  have hk_gt : 2 ^ (r - 1) < k := by
    have h1 : 1 < k := lt_of_lt_of_le (by
      have : 2 ≤ 2 ^ (2 * m) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) hk
    have hr1 : 1 ≤ r := by omega
    exact Nat.pow_pred_clog_lt_self (by norm_num) h1
  -- `B * k + B ≤ (B + 1) * k ≤ 2^m * 2^r = 2^(m + r)`, so `clog 2 (B * k + B) ≤ m + r`.
  have hBk : B * k + B ≤ 2 ^ (m + r) := by
    have hBk_le : B ≤ k := by
      have : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc B * k + B ≤ (B + 1) * k := by nlinarith
      _ ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul h2m_B hk_le
      _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
  have hclog_le : Nat.clog 2 (B * k + B) ≤ m + r :=
    le_trans (Nat.clog_mono_right 2 hBk) (by rw [Nat.clog_pow 2 (m + r) (by norm_num)])
  -- Now `A * (m + r) + A ≤ (2^m / 4) * (2 * r) + (2^m / 4) ≤ 2^(r - 1) < k`
  -- since `r ≤ 2^(r - m - 1)` because `r - m - 1 ≥ m - 1` and `2 * r ≤ 2^(r - m)`?
  -- Cleanly: `2^(r - 1) = 2^m * 2^(r - 1 - m)`, and `r + m + 1 ≤ 4 * (r - 1 - m) + 4 ≤ 4 * 2^(r - 1 - m)`!
  have hrm : r - 1 - m + m = r - 1 := by omega
  have hlin : m + r + 1 ≤ 4 * 2 ^ (r - 1 - m) := by
    have hlt : r - 1 - m < 2 ^ (r - 1 - m) := Nat.lt_two_pow_self
    have h1 : m ≤ r - 1 - m + 1 := by omega
    omega
  have hmul : A * (m + r) + A ≤ 2 ^ (r - 1) := by
    calc A * (m + r) + A = A * (m + r + 1) := by ring
      _ ≤ A * (4 * 2 ^ (r - 1 - m)) := Nat.mul_le_mul_left A hlin
      _ = (4 * A) * 2 ^ (r - 1 - m) := by ring
      _ ≤ 2 ^ m * 2 ^ (r - 1 - m) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (m + (r - 1 - m)) := (Nat.pow_add 2 m (r - 1 - m)).symm
      _ = 2 ^ (r - 1) := by congr 1; omega
  have hfinal : A * Nat.clog 2 (B * k + B) + A ≤ A * (m + r) + A :=
    Nat.add_le_add_right (Nat.mul_le_mul_left A hclog_le) A
  omega

/-- **Satisfiability of Condition 9.20 for Self-Simulation (`Cap₁ = Cap₂`):**
For any constants `c₁, c₂, CapUniv, interprCoe, progLen` (`1 ≤ interprCoe`), there exist
`Cap, Q, U` (`1 ≤ Cap, 2 ≤ Q, 1 ≤ U`) satisfying Condition 9.20 with `Cap₁ = Cap₂ = Cap`
(verifying Gács's remark on p. 96: "It is not difficult to find parameters satisfying the
above inequalities since `log Q ≪ Q`"). -/
theorem exists_selfSim_params (c₁ c₂ CapUniv interprCoe progLen : ℕ) (hI : 1 ≤ interprCoe) :
    ∃ Cap Q U : ℕ, 1 ≤ Cap ∧ 2 ≤ Q ∧ 1 ≤ U ∧
      Cond9_20 c₁ c₂ CapUniv interprCoe progLen Cap Cap Q U := by
  let A : ℕ := max c₁ (CapUniv + c₂) + 1
  let B : ℕ := 3 * interprCoe * (progLen + 2) + interprCoe * (progLen + 1) ^ 2 + 6 * interprCoe + 2
  obtain ⟨k₀, hk₀, hbound⟩ := mul_clog_le_of_large A B
  let Cap : ℕ := max k₀ 2
  have hCap_ge : k₀ ≤ Cap := le_max_left _ _
  have hCap1 : 1 ≤ Cap := by omega
  let U : ℕ := B * Cap + B
  let Q : ℕ := interprCoe * (Cap + progLen + Nat.clog 2 U + 1)
  have hclog_bound : A * Nat.clog 2 U + A ≤ Cap := hbound Cap hCap_ge
  have hclog_le_Cap : Nat.clog 2 U ≤ Cap := by
    have : 1 * Nat.clog 2 U ≤ A * Nat.clog 2 U := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨Cap, Q, U, hCap1, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Q]; nlinarith
  · dsimp [U, B]; omega
  · have h1 : c₁ * Nat.clog 2 U ≤ A * Nat.clog 2 U := Nat.mul_le_mul_right _ (by omega)
    have h2 : CapUniv + c₂ ≤ A := by omega
    omega
  · exact le_refl Q
  · have hQ_le : Q ≤ interprCoe * (2 * Cap + progLen + 1) := by
      dsimp [Q]; exact Nat.mul_le_mul_left interprCoe (by omega)
    have h3Q : 3 * Q ≤ 3 * interprCoe * (progLen + 2) * Cap + 6 * interprCoe * Cap := by
      have h1 : 3 * Q ≤ 3 * (interprCoe * (2 * Cap + progLen + 1)) := Nat.mul_le_mul_left 3 hQ_le
      have h2 : interprCoe * (progLen + 1) ≤ interprCoe * (progLen + 2) * Cap :=
        calc interprCoe * (progLen + 1) ≤ interprCoe * (progLen + 2) * 1 := by nlinarith
          _ ≤ interprCoe * (progLen + 2) * Cap := Nat.mul_le_mul_left _ hCap1
      nlinarith
    dsimp [U, B]
    nlinarith

/-! ### Theorem 9.3: Basic Block Simulation (`Sim-prog_1`) and Self-Simulation (`Sim-prog_0`) -/

/-- Cell state of the basic block-simulating CA `M₁ = CA(Tr₁)` (Section 9.3 & Definition 9.19):
holds `Addr ∈ Fin Q`, `Age ∈ Fin U`, `Info : StdSym` (bit of represented state `v`),
the three retrieved neighbor strings `retL, retC, retR : StdSym`, mail tracks
`mail : MailIdx → MailPacket StdSym`, and the universal computing track `cpt : UCell`. -/
structure BasicSimCell (UCell : Type*) (Q U : ℕ) where
  addr : Fin Q
  age  : Fin U
  info : StdSym
  retL : StdSym
  retC : StdSym
  retR : StdSym
  mail : MailIdx → MailPacket StdSym
  cpt  : UCell

/-- **Definition 9.19 (`ϕ_*`):** Encode a cell state `v : Fin Cap₂ → StdSym` of `M₂` into
a colony of `Q` cells of `M₁`: `v` on `Info` over `[0, Cap₂)`, `Age = 0`, `Addr = i`,
and default values on `Mail` and `Cpt`. -/
def basicSimEnc {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ} (hU : 0 < U)
    (v : Fin Cap₂ → StdSym) : Fin Q → BasicSimCell UCell Q U :=
  fun i =>
    { addr := i
      age  := ⟨0, hU⟩
      info := if h : i.1 < Cap₂ then v ⟨i.1, h⟩ else .star
      retL := .star
      retC := .star
      retR := .star
      mail := fun _ => none
      cpt  := defaultCpt }

/-- **Definition 9.19 (`ϕ^*`):** Decode a colony of `Q` cells of `M₁` back to `Fin Cap₂ → StdSym`
by reading the `Info` track over `[0, Cap₂)`. -/
def basicSimDec {UCell : Type*} {Cap₂ Q U : ℕ} (hCQ : Cap₂ ≤ Q)
    (blk : Fin Q → BasicSimCell UCell Q U) : Fin Cap₂ → StdSym :=
  fun i => (blk ⟨i.1, lt_of_lt_of_le i.2 hCQ⟩).info

/-- `basicSimBlockCode` is a valid `BlockCode` (from `Sec04_Codes`) with `dec_enc`. -/
def basicSimBlockCode {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ}
    (hCQ : Cap₂ ≤ Q) (hU : 0 < U) :
    BlockCode (BasicSimCell UCell Q U) (Fin Cap₂ → StdSym) Q where
  enc := basicSimEnc defaultCpt hU
  dec := basicSimDec hCQ
  vacant := {fun _ => .star}
  vac := fun _ => .star
  vac_mem := Set.mem_singleton _
  dec_enc := fun v => by
    funext i
    simp [basicSimDec, basicSimEnc, i.2]

/-- Aligned `Q`-colony encoding of a configuration `ξ : ℤ → (Fin Cap₂ → StdSym)` on `ℤ`:
colony `y` occupies `[y * Q, (y + 1) * Q)`. -/
def encodeAligned {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ} (hQ : 0 < Q) (hU : 0 < U)
    (ξ : ℤ → (Fin Cap₂ → StdSym)) : ℤ → BasicSimCell UCell Q U :=
  fun x =>
    let y : ℤ := x / (Q : ℤ)
    let i : ℕ := (x % (Q : ℤ)).toNat
    have hi : i < Q := by
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have h1 := Int.emod_nonneg x hQp.ne'
      have h2 := Int.emod_lt_of_pos x hQp
      omega
    basicSimEnc defaultCpt hU (ξ y) ⟨i, hi⟩

theorem encodeAligned_at {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ}
    (hQ : 0 < Q) (hU : 0 < U) (ξ : ℤ → (Fin Cap₂ → StdSym)) (y : ℤ) (i : Fin Q) :
    encodeAligned defaultCpt hQ hU ξ (y * (Q : ℤ) + (i.1 : ℤ)) =
      basicSimEnc defaultCpt hU (ξ y) i := by
  unfold encodeAligned
  have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hmod : (y * (Q : ℤ) + (i.1 : ℤ)) % (Q : ℤ) = (i.1 : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)]
  have hdiv : (y * (Q : ℤ) + (i.1 : ℤ)) / (Q : ℤ) = y := by
    have hed := Int.emod_add_mul_ediv (y * (Q : ℤ) + (i.1 : ℤ)) (Q : ℤ)
    rw [hmod] at hed
    nlinarith
  simp only [hdiv, hmod, Int.toNat_natCast, Fin.eta]

/-- **Algorithms 9.3–9.7 (`BasicSim` transition function `Tr₁`):**
Given `Univ : ComputingMedium UCell`, program prefix `progP : List StdSym`, and
parameters `(Cap₂, Q, U)` with `progP.length + 3 * Cap₂ + 2 ≤ Q` and `2 * Q + T_eval + 2 ≤ U`:
- `Age = 0`: post `Info` on `(.pos, .send)` and `(.neg, .send)` (and copy `Info` into `retC`).
- `Age ∈ [1, 2Q)`: step `Move-mail` (repaired `peerRepaired`); when a packet arrives on
  `(.pos, .recv)` (from left colony) or `(.neg, .recv)` (from right colony) with `Toaddr = Addr`,
  deposit into `retL` / `retR`!
- `Age = 2Q`: `Initialize` (eq. (9.6)) — load `#` walls at `Addr = 0` and `Addr = sCpt`, and
  `progP ⊔ retL ⊔ retC ⊔ retR` onto `Cpt.Input` over `[1, sCpt - 1]`!
  (Here `retL`, `retC`, `retR` are already retrieved into addresses `[bL, bL + Cap₂)`,
  `[bC, bC + Cap₂)`, `[bR, bR + Cap₂)` where `bL = progP.length + 1`,
  `bC = bL + Cap₂`, `bR = bC + Cap₂`, `sCpt = bR + Cap₂`!)
- `Age ∈ [2Q + 1, U - 1)`: `Interpret` — step `Univ.Tr` on the `Cpt` track!
- `Age = U - 1`: `Update` — copy `Univ.output cpt` from `[1, Cap₂]` (shifted to `[0, Cap₂)`?
  Wait: place `Info` on `[1, Cap₂]` or read `Cpt.Output` from `Addr + 1` via `rR.cpt`!) into `Info`,
  reset `Age := 0`, and clear `Mail` / `Cpt` to default (Def. 9.19)! -/
def basicSimTr {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U : ℕ} (hU : 0 < U) :
    DetTr (BasicSimCell UCell Q U) :=
  let bL : ℕ := progP.length + 1
  let bC : ℕ := bL + Cap₂
  let bR : ℕ := bC + Cap₂
  let sCpt : ℕ := bR + Cap₂
  fun (rL, rC, rR) =>
    let ax := rC.addr.1
    let aL := rL.addr.1
    let aR := rR.addr.1
    let eL := edgeKindOf Q (-1) ax aL
    let eR := edgeKindOf Q 1 ax aR
    let nextAge : Fin U := ⟨(rC.age.1 + 1) % U, Nat.mod_lt _ hU⟩
    if rC.age.1 = 0 then
      -- Post Info[0..Cap₂) on inter-colony sending tracks + intra-colony rightward track for retC
      let pktL : MailPacket StdSym := if ax < Cap₂ then some (bL + ax, rC.info) else none
      let pktR : MailPacket StdSym := if ax < Cap₂ then some (bR + ax, rC.info) else none
      let pktC : MailPacket StdSym := if ax < Cap₂ then some (bC + ax, rC.info) else none
      let newMail : MailIdx → MailPacket StdSym := fun idx =>
        match idx with
        | (.pos, .send)  => pktL
        | (.neg, .send)  => pktR
        | (.zero, .send) => pktC
        | _ => none
      let newRetC := if bC ≤ ax ∧ ax < bC + Cap₂ ∧ bC = 0 then rC.info else .star
      { rC with age := nextAge, mail := newMail, retL := .star, retC := newRetC, retR := .star }
    else if rC.age.1 < 2 * Q then
      -- Move-mail (Alg. 9.5) + deposit matching packets into retL / retC / retR (Alg. 9.6)
      let newMail : MailIdx → MailPacket StdSym := fun ⟨k, d⟩ =>
        match peerRepaired eL eR k d with
        | some (j, idx') => if j = -1 then rL.mail idx' else rR.mail idx'
        | none => none
      let newRetL :=
        match newMail (.pos, .recv) with
        | some (toA, v) => if toA = ax then v else rC.retL
        | none => rC.retL
      let newRetR :=
        match newMail (.neg, .recv) with
        | some (toA, v) => if toA = ax then v else rC.retR
        | none => rC.retR
      let newRetC :=
        match newMail (.zero, .send) with
        | some (toA, v) => if toA = ax then v else rC.retC
        | none => rC.retC
      { rC with age := nextAge, mail := newMail, retL := newRetL, retC := newRetC, retR := newRetR }
    else if rC.age.1 = 2 * Q then
      -- Initialize (eq. (9.6)): populate Cpt track for Univ(progP ⊔ retL ⊔ retC ⊔ retR; sCpt, T_eval)
      let cptCell : UCell :=
        if ax = 0 ∨ ax = sCpt then Univ.hashCell
        else if 1 ≤ ax ∧ ax < bL then Univ.initCell (progP.getD (ax - 1) .star)
        else if bL ≤ ax ∧ ax < bC then Univ.initCell rC.retL
        else if bC ≤ ax ∧ ax < bR then Univ.initCell rC.retC
        else if bR ≤ ax ∧ ax < sCpt then Univ.initCell rC.retR
        else Univ.allStar
      { rC with age := nextAge, cpt := cptCell }
    else if rC.age.1 + 1 < U then
      -- Interpret (Alg. 9.7): step Univ.Tr on Cpt track
      { rC with age := nextAge, cpt := Univ.Tr (rL.cpt, rC.cpt, rR.cpt) }
    else
      -- Update (Alg. 9.3): copy Cpt.Output[1..Cap₂] (from right neighbor `rR.cpt`) into Info[0..Cap₂)
      let newInfo : StdSym := if ax < Cap₂ then Univ.output rR.cpt else .star
      { addr := rC.addr
        age  := ⟨0, hU⟩
        info := newInfo
        retL := .star
        retC := .star
        retR := .star
        mail := fun _ => none
        cpt  := defaultCpt }

/-- Intra-colony rightward mail transport (`k = zero, d = send`) on an aligned `Q`-colony lattice. -/
theorem moveMail_zero_send {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), t ≤ i → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.zero, .send) =
        init (y * (Q : ℤ) + ((i - t : ℕ) : ℤ)) (.zero, .send) := by
  intro t
  induction t with
  | zero => intro y i _ _; simp
  | succ n ih =>
    intro y i hle hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    have heL := aligned_edgeL_interior hQ y (by omega : 1 ≤ i) hi
    dsimp only [moveMailStep]
    simp only [heL, peerRepaired, MailSense.sign, ↓reduceIte]
    have hprev : y * (Q : ℤ) + (i : ℤ) + -1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
    rw [hprev, ih y (i - 1) (by omega) (by omega)]
    congr 2; omega

/-- Helper: encode a `Fin Cap₂ → StdSym` state as a `List StdSym` of length `Cap₂`. -/
def stateToList {Cap₂ : ℕ} (v : Fin Cap₂ → StdSym) : List StdSym :=
  List.ofFn v

set_option maxHeartbeats 800000 in
/-- **One work-period (`U` ticks) exactness of `BasicSim`:**
Suppose `Univ` computes `Tr₂(rL, rC, rR)` from `progP ++ stateToList rL ++ stateToList rC ++ stateToList rR`
within space `sCpt = progP.length + 3 * Cap₂ + 1` and time `T_eval`, where `sCpt < Q` and
`2 * Q + 1 + T_eval < U`. Then after `U` ticks of `basicSimTr` starting from `encodeAligned ξ`,
the configuration is identically `encodeAligned (stepZ Tr₂ ξ)`! -/
theorem basicSim_one_period {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U T_eval : ℕ}
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hQ : 0 < Q) (hU : 0 < U)
    (hSpace : progP.length + 3 * Cap₂ + 1 < Q)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (hUniv_eval : ∀ (rL rC rR : Fin Cap₂ → StdSym),
      let inp := progP ++ stateToList rL ++ stateToList rC ++ stateToList rR
      let sCpt := progP.length + 3 * Cap₂ + 1
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₂ = stateToList (Tr₂ (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₂ → StdSym)) :
    let Tr₁ := basicSimTr Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) hU
    ∀ (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAligned defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ)) U =
        basicSimEnc defaultCpt hU (stepZ Tr₂ ξ y) i := by
  intro Tr₁
  let bL : ℕ := progP.length + 1
  let bC : ℕ := bL + Cap₂
  let bR : ℕ := bC + Cap₂
  let sCpt : ℕ := bR + Cap₂
  let ξ₀ := encodeAligned defaultCpt hQ hU ξ
  let η : ℤ → ℕ → BasicSimCell UCell Q U := evolveZ Tr₁ ξ₀
  have hη_succ : ∀ z t,
      η z (t + 1) = basicSimTr Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) hU
        (η (z - 1) t, η z t, η (z + 1) t) :=
    fun z t => evolveZ_succ Tr₁ ξ₀ z t
  -- Step 0: invariant that `addr`, `age`, `info` stay clean for all `t < U`
  have haddr_age : ∀ t < U, ∀ (y : ℤ) (i : Fin Q),
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).addr = i ∧
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).age.1 = t ∧
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).info = (if h : i.1 < Cap₂ then ξ y ⟨i.1, h⟩ else .star) := by
    intro t ht
    induction t with
    | zero =>
      intro y i
      dsimp only [η, ξ₀]; rw [evolveZ_zero, encodeAligned_at]
      simp [basicSimEnc]
    | succ n ih =>
      intro y i
      have hih := ih (by omega)
      have hC := hih y i
      rw [hη_succ]
      dsimp only [basicSimTr]
      simp only [hC.2.1]
      split_ifs <;> first | omega | simp [hC.1, hC.2.2, Nat.mod_eq_of_lt ht]
      all_goals simp_all [Nat.mod_eq_of_lt ht]
  -- Step 1: Mail configuration after tick 1 (`t = 1`) and `Move-mail` ticks `1 + k` (`k < 2Q`)
  let mailInit : ℤ → MailIdx → MailPacket StdSym := fun x idx =>
    let j := (x % (Q : ℤ)).toNat
    let y := x / (Q : ℤ)
    if h : j < Cap₂ then
      match idx with
      | (.pos, .send)  => some (bL + j, ξ y ⟨j, h⟩)
      | (.neg, .send)  => some (bR + j, ξ y ⟨j, h⟩)
      | (.zero, .send) => some (bC + j, ξ y ⟨j, h⟩)
      | _ => none
    else none
  have hmail_at : ∀ k < 2 * Q, ∀ x : ℤ,
      (η x (1 + k)).mail = ((moveMailStep Q)^[k] mailInit) x := by
    intro k hk
    induction k with
    | zero =>
      intro x
      have hx_decomp : x = (x / (Q : ℤ)) * (Q : ℤ) + (((x % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have h1 := Int.emod_nonneg x hQp.ne'
        have h2 := Int.emod_add_mul_ediv x (Q : ℤ)
        have h3 : ((x % (Q : ℤ)).toNat : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      have hi_lt : (x % (Q : ℤ)).toNat < Q := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have := Int.emod_nonneg x hQp.ne'
        have := Int.emod_lt_of_pos x hQp
        omega
      let y := x / (Q : ℤ)
      let i : Fin Q := ⟨(x % (Q : ℤ)).toNat, hi_lt⟩
      have h0_eq : η x 0 = basicSimEnc defaultCpt hU (ξ y) i := by
        dsimp only [η, ξ₀]; rw [evolveZ_zero, hx_decomp]; exact encodeAligned_at defaultCpt hQ hU ξ y i
      rw [show 1 + 0 = 0 + 1 by omega, hη_succ]
      dsimp only [basicSimTr]
      rw [h0_eq]
      simp only [basicSimEnc, ↓reduceIte, Function.iterate_zero, id_eq]
      funext idx
      dsimp only [mailInit]
      cases idx with
      | mk k' d' =>
        cases k' <;> cases d' <;> by_cases hc : (x % (Q : ℤ)).toNat < Cap₂ <;>
          simp [hc, i, y, bL, bC, bR]
    | succ m ih =>
      intro x
      have hih := ih (by omega)
      have hx_decomp : x = (x / (Q : ℤ)) * (Q : ℤ) + (((x % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have h1 := Int.emod_nonneg x hQp.ne'
        have h2 := Int.emod_add_mul_ediv x (Q : ℤ)
        have h3 : ((x % (Q : ℤ)).toNat : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      have hi_lt : (x % (Q : ℤ)).toNat < Q := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have := Int.emod_nonneg x hQp.ne'
        have := Int.emod_lt_of_pos x hQp
        omega
      have haddr_any : ∀ z : ℤ, (η z (1 + m)).addr.1 = (z % (Q : ℤ)).toNat := by
        intro z
        have hz_lt : (z % (Q : ℤ)).toNat < Q := by
          have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
          have := Int.emod_nonneg z hQp.ne'
          have := Int.emod_lt_of_pos z hQp
          omega
        have hz_d : z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
          have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
          have h1 := Int.emod_nonneg z hQp.ne'
          have h2 := Int.emod_add_mul_ediv z (Q : ℤ)
          have h3 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
          linarith
        have hza := (haddr_age (1 + m) (by omega) (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hz_lt⟩).1
        rw [← hz_d] at hza
        exact congrArg Fin.val hza
      have hage_x : (η x (1 + m)).age.1 = 1 + m := by
        have h1 := (haddr_age (1 + m) (by omega) (x / (Q : ℤ)) ⟨(x % (Q : ℤ)).toNat, hi_lt⟩).2.1
        rw [← hx_decomp] at h1
        exact h1
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply']
      rw [hη_succ]
      dsimp only [basicSimTr]
      have hne0 : ¬ (1 + m = 0) := by omega
      have hlt2Q : 1 + m < 2 * Q := by omega
      simp only [hage_x, hne0, hlt2Q, ↓reduceIte]
      funext ⟨k', d'⟩
      dsimp only [moveMailStep]
      rw [haddr_any x, haddr_any (x - 1), haddr_any (x + 1)]
      cases hpr : peerRepaired
          (edgeKindOf Q (-1) (x % (Q : ℤ)).toNat ((x - 1) % (Q : ℤ)).toNat)
          (edgeKindOf Q 1 (x % (Q : ℤ)).toNat ((x + 1) % (Q : ℤ)).toNat) k' d' with
      | none => rfl
      | some p =>
        rcases p with ⟨j, idx'⟩
        have hj_cases : j = -1 ∨ j = 1 := by
          cases k' <;> cases d' <;> unfold peerRepaired at hpr <;>
            simp [MailDir.sign, MailSense.sign] at hpr
          all_goals
            first
            | (cases hpr; left; rfl)
            | (cases hpr; right; rfl)
            | (cases he : edgeKindOf Q (-1) (x % (Q : ℤ)).toNat ((x - 1) % (Q : ℤ)).toNat <;>
                simp [he] at hpr <;> try (rcases hpr with ⟨rfl, _⟩; left; rfl))
            | (cases he2 : edgeKindOf Q 1 (x % (Q : ℤ)).toNat ((x + 1) % (Q : ℤ)).toNat <;>
                simp [he2] at hpr <;> try (rcases hpr with ⟨rfl, _⟩; right; rfl))
        rcases hj_cases with rfl | rfl
        · simp only [↓reduceIte, hih (x - 1)]
          rfl
        · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, hih (x + 1)]
  -- Step 2: Check `retL`, `retC`, `retR` at tick `2 * Q`!
  -- Each packet arrives at its exact unique matching tick `t_arr ∈ [1, 2Q - 1]` and no later tick
  -- overwrites it with a different value (in fact, only one packet has `toA = ax` per colony!).
  have hdiv_eq : ∀ (z : ℤ) (j : ℕ), j < Q → (z * (Q : ℤ) + (j : ℤ)) / (Q : ℤ) = z := by
    intro z j hj
    have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    have hmod : (z * (Q : ℤ) + (j : ℤ)) % (Q : ℤ) = (j : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hed := Int.emod_add_mul_ediv (z * (Q : ℤ) + (j : ℤ)) (Q : ℤ)
    rw [hmod] at hed; nlinarith
  have hretL_uniq : ∀ (k : ℕ), 1 ≤ k → k < 2 * Q → ∀ (y : ℤ) (r : Fin Cap₂),
      ∀ toA v, ((moveMailStep Q)^[k] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) =
        some (toA, v) → toA = bL + r.1 → v = ξ (y - 1) r := by
    intro k hk1 hk2 y r toA v hsome hto
    by_cases hlt : bL + r.1 < k
    · by_cases hle : k ≤ bL + r.1 + Q
      · rw [moveMail_pos_recv hQ mailInit k y (bL + r.1) hlt hle (by omega)] at hsome
        dsimp only [mailInit] at hsome
        rw [aligned_addr_eq hQ (y - 1) (by omega : bL + r.1 + Q - k < Q),
            hdiv_eq (y - 1) (bL + r.1 + Q - k) (by omega)] at hsome
        by_cases hcap : bL + r.1 + Q - k < Cap₂
        · rw [dif_pos hcap] at hsome
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          obtain ⟨h1, h2⟩ := hsome
          have hr_eq : bL + r.1 + Q - k = r.1 := by omega
          rw [← h2]
          congr 1; exact Fin.ext hr_eq
        · rw [dif_neg hcap] at hsome; cases hsome
      · exfalso
        have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), j + Q < m → j < Q →
            ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
          intro m
          induction m with
          | zero => intro z j h1 _; omega
          | succ m' ihm =>
            intro z j h1 hj
            rw [Function.iterate_succ_apply']
            set prev := (moveMailStep Q)^[m'] mailInit
            dsimp only [moveMailStep]
            by_cases hj0 : j = 0
            · subst hj0
              rw [aligned_edgeL_zero hQ z]
              simp only [peerRepaired, MailDir.sign, ↓reduceIte]
              have hprev : z * (Q : ℤ) + ((0 : ℕ) : ℤ) + -1 = (z - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
                zify [show 1 ≤ Q by omega]; ring
              rw [hprev]
              have hsend_none : ∀ (p : ℕ) (w : ℤ) (u : ℕ), u < p → u < Q →
                  ((moveMailStep Q)^[p] mailInit) (w * (Q : ℤ) + (u : ℤ)) (.pos, .send) = none := by
                intro p
                induction p with
                | zero => intro _ _ h _; omega
                | succ p' ihp =>
                  intro w u hu huQ
                  rw [Function.iterate_succ_apply']
                  set prev2 := (moveMailStep Q)^[p'] mailInit
                  dsimp only [moveMailStep]
                  by_cases hu0 : u = 0
                  · subst hu0
                    rw [aligned_edgeL_zero hQ w]
                    simp [peerRepaired, MailDir.sign]
                  · rw [aligned_edgeL_interior hQ w (by omega) huQ]
                    simp only [peerRepaired, MailDir.sign, ↓reduceIte]
                    have hp : w * (Q : ℤ) + (u : ℤ) + -1 = w * (Q : ℤ) + ((u - 1 : ℕ) : ℤ) := by omega
                    rw [hp]; exact ihp w (u - 1) (by omega) (by omega)
              exact hsend_none m' (z - 1) (Q - 1) (by omega) (by omega)
            · rw [aligned_edgeL_interior hQ z (by omega) hj]
              simp only [peerRepaired, MailDir.sign, ↓reduceIte]
              have hprev : z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) := by omega
              rw [hprev]; exact ihm z (j - 1) (by omega) (by omega)
        rw [hnone k y (bL + r.1) (by omega) (by omega)] at hsome
        cases hsome
    · exfalso
      have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), m ≤ j → j < Q →
          ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
        intro m
        induction m with
        | zero => intro z j _ _; simp [mailInit]
        | succ m' ihm =>
          intro z j hm hj
          rw [Function.iterate_succ_apply']
          set prev := (moveMailStep Q)^[m'] mailInit
          dsimp only [moveMailStep]
          rw [aligned_edgeL_interior hQ z (by omega) hj]
          simp only [peerRepaired, MailDir.sign, ↓reduceIte]
          have hp : z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) := by omega
          rw [hp]; exact ihm z (j - 1) (by omega) (by omega)
      rw [hnone k y (bL + r.1) (by omega) (by omega)] at hsome
      cases hsome
  have hretL_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (2 * Q)).retL = ξ (y - 1) r := by
    intro y r
    have hretL_step : ∀ (t : ℕ), 1 ≤ t → t ≤ 2 * Q →
        (t ≤ Q + bL → (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) t).retL = .star) ∧
        (Q + bL < t → (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) t).retL = ξ (y - 1) r) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0_eq : η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) 0 =
              basicSimEnc defaultCpt hU (ξ y) ⟨bL + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]; exact encodeAligned_at defaultCpt hQ hU ξ y ⟨bL + r.1, by omega⟩
          rw [hη_succ]; dsimp only [basicSimTr]; rw [h0_eq]; simp [basicSimEnc]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bL + r.1, by omega⟩
          have hmail_next : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).mail =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) := by
            have := hmail_at n (by omega) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ))
            simpa [Nat.add_comm] using this
          have hstep_retL : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).retL =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | some (toA, v) => if toA = bL + r.1 then v else (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) n).retL
              | none => (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) n).retL := by
            have heq_m : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).mail (.pos, .recv) =
                ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) :=
              congrFun hmail_next (.pos, .recv)
            rw [← heq_m]
            rw [hη_succ]
            dsimp only [basicSimTr]
            have hlt2Q : n < 2 * Q := by omega
            simp only [hCn.1, hCn.2.1, hn0, hlt2Q, ↓reduceIte]
          rw [hstep_retL]
          by_cases hneq : n = Q + bL
          · subst hneq
            have harr : ((moveMailStep Q)^[Q + bL] mailInit)
                (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) =
                some (bL + r.1, ξ (y - 1) r) := by
              rw [moveMail_pos_recv hQ mailInit (Q + bL) y (bL + r.1) (by omega) (by omega) (by omega)]
              have hidx : bL + r.1 + Q - (Q + bL) = r.1 := by omega
              rw [hidx]
              dsimp only [mailInit]
              rw [aligned_addr_eq hQ (y - 1) (by omega : r.1 < Q),
                  hdiv_eq (y - 1) r.1 (by omega), dif_pos r.2]
            rw [harr]
            exact ⟨fun h => by omega, fun _ => by simp⟩
          · constructor
            · intro hle
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | none => exact hih.1 (by omega)
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bL + r.1
                · exfalso
                  by_cases hlt' : bL + r.1 < n
                  · rw [moveMail_pos_recv hQ mailInit n y (bL + r.1) hlt' (by omega) (by omega)] at hm
                    dsimp only [mailInit] at hm
                    rw [aligned_addr_eq hQ (y - 1) (by omega : bL + r.1 + Q - n < Q)] at hm
                    by_cases hc : bL + r.1 + Q - n < Cap₂
                    · rw [dif_pos hc] at hm
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      obtain ⟨h1, _⟩ := hm; omega
                    · rw [dif_neg hc] at hm; cases hm
                  · have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), m ≤ j → j < Q →
                        ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
                      intro m; induction m with
                      | zero => intro z j _ _; simp [mailInit]
                      | succ m' ihm =>
                        intro z j h1 h2; rw [Function.iterate_succ_apply']
                        set prev := (moveMailStep Q)^[m'] mailInit; dsimp only [moveMailStep]
                        rw [aligned_edgeL_interior hQ z (by omega) h2]
                        simp only [peerRepaired, MailDir.sign, ↓reduceIte]
                        rw [show z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) by omega]
                        exact ihm z (j - 1) (by omega) (by omega)
                    rw [hnone n y (bL + r.1) (by omega) (by omega)] at hm; cases hm
                · simp only [hto, ↓reduceIte]; exact hih.1 (by omega)
            · intro hgt
              have hprev_eq := hih.2 (by omega)
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | none => exact hprev_eq
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bL + r.1
                · simp only [hto, ↓reduceIte]
                  exact hretL_uniq n (by omega) (by omega) y r toA v hm hto
                · simp only [hto, ↓reduceIte]; exact hprev_eq
    exact (hretL_step (2 * Q) (by omega) (le_refl _)).2 (by omega)
  -- Analogously, `retC` at tick `2 * Q` (arrives at `k = bC`, `< Q < 2 * Q`!)
  have hretC_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (2 * Q)).retC = ξ y r := by
    intro y r
    have hretC_step : ∀ (t : ℕ), 1 ≤ t → t ≤ 2 * Q →
        (Q ≤ t → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = ξ y r) ∧
        (t ≤ bC → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = .star) ∧
        (bC < t → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = ξ y r) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          have hbC0 : ¬ (progP.length + 1 + Cap₂ = 0) := by omega
          have h1 : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) 1).retC = .star := by
            have h0_eq : η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) 0 =
                basicSimEnc defaultCpt hU (ξ y) ⟨bC + r.1, by omega⟩ := by
              dsimp only [η, ξ₀]; rw [evolveZ_zero]; exact encodeAligned_at defaultCpt hQ hU ξ y ⟨bC + r.1, by omega⟩
            rw [hη_succ]; dsimp only [basicSimTr]; rw [h0_eq]; simp [basicSimEnc, hbC0]
          exact ⟨fun h => by omega, fun _ => h1, fun h => by omega⟩
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bC + r.1, by omega⟩
          have hmail_next : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (n + 1)).mail (.zero, .send) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ))) (.zero, .send)
            simpa [Nat.add_comm] using this
          have hstep_retC : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (n + 1)).retC =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
              | some (toA, v) => if toA = bC + r.1 then v else (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC
              | none => (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC := by
            rw [← hmail_next]
            rw [hη_succ]
            dsimp only [basicSimTr]
            have hlt2Q : n < 2 * Q := by omega
            simp only [hCn.1, hCn.2.1, hn0, hlt2Q, ↓reduceIte]
          rw [hstep_retC]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) =
                some (toA, v) → toA = bC + r.1 → n = bC ∧ v = ξ y r := by
            intro toA v hm hto
            by_cases hle : n ≤ bC + r.1
            · rw [moveMail_zero_send hQ mailInit n y (bC + r.1) hle (by omega)] at hm
              dsimp only [mailInit] at hm
              rw [aligned_addr_eq hQ y (by omega : bC + r.1 - n < Q),
                  hdiv_eq y (bC + r.1 - n) (by omega)] at hm
              by_cases hc : bC + r.1 - n < Cap₂
              · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                obtain ⟨h1, h2⟩ := hm
                refine ⟨by omega, ?_⟩
                rw [← h2]; congr 1; apply Fin.ext; dsimp only; omega
              · simp only [hc, ↓reduceDIte] at hm; cases hm
            · exfalso
              have hnone : ∀ (p : ℕ) (w : ℤ) (u : ℕ), u < p → u < Q →
                  ((moveMailStep Q)^[p] mailInit) (w * (Q : ℤ) + (u : ℤ)) (.zero, .send) = none := by
                intro p; induction p with
                | zero => intro _ _ h _; omega
                | succ p' ihp =>
                  intro w u hu huQ; rw [Function.iterate_succ_apply']
                  set prev := (moveMailStep Q)^[p'] mailInit; dsimp only [moveMailStep]
                  by_cases hu0 : u = 0
                  · subst hu0; rw [aligned_edgeL_zero hQ w]; simp [peerRepaired, MailSense.sign]
                  · rw [aligned_edgeL_interior hQ w (by omega) huQ]
                    simp only [peerRepaired, MailSense.sign, ↓reduceIte]
                    rw [show w * (Q : ℤ) + (u : ℤ) + -1 = w * (Q : ℤ) + ((u - 1 : ℕ) : ℤ) by omega]
                    exact ihp w (u - 1) (by omega) (by omega)
              rw [hnone n y (bC + r.1) (by omega) (by omega)] at hm; cases hm
          by_cases hnbC : n = bC
          · subst hnbC
            have harr : ((moveMailStep Q)^[bC] mailInit)
                (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) = some (bC + r.1, ξ y r) := by
              rw [moveMail_zero_send hQ mailInit bC y (bC + r.1) (by omega) (by omega)]
              have hidx : bC + r.1 - bC = r.1 := by omega
              rw [hidx]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ y (by omega : r.1 < Q), hdiv_eq y r.1 (by omega), dif_pos r.2]
            rw [harr]
            exact ⟨fun _ => by simp, fun h => by omega, fun _ => by simp⟩
          · have hpres : (match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
                | some (toA, v) => if toA = bC + r.1 then v else (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC
                | none => (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC) =
                (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC := by
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
              | none => rfl
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bC + r.1
                · exact absurd (hval toA v hm hto).1 hnbC
                · simp [hto]
            rw [hpres]
            exact ⟨fun h => hih.2.2 (by omega), fun h => hih.2.1 (by omega), fun h => hih.2.2 (by omega)⟩
    exact (hretC_step (2 * Q) (by omega) (le_refl _)).1 (by omega)
  -- Analogously, `retR` at tick `2 * Q` (arrives at `k = Q - bR`! Notice `bR < Q`, so `1 ≤ Q - bR < Q < 2 * Q`!)
  have hretR_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (2 * Q)).retR = ξ (y + 1) r := by
    intro y r
    have hretR_step : ∀ (t : ℕ), 1 ≤ t → t ≤ 2 * Q →
        (t ≤ Q - bR → (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) t).retR = .star) ∧
        (Q - bR < t → (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) t).retR = ξ (y + 1) r) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0_eq : η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) 0 =
              basicSimEnc defaultCpt hU (ξ y) ⟨bR + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]; exact encodeAligned_at defaultCpt hQ hU ξ y ⟨bR + r.1, by omega⟩
          rw [hη_succ]; dsimp only [basicSimTr]; rw [h0_eq]; simp [basicSimEnc]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bR + r.1, by omega⟩
          have hmail_next : (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (n + 1)).mail (.neg, .recv) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ))) (.neg, .recv)
            simpa [Nat.add_comm] using this
          have hstep_retR : (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (n + 1)).retR =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
              | some (toA, v) => if toA = bR + r.1 then v else (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR
              | none => (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR := by
            rw [← hmail_next]
            rw [hη_succ]
            dsimp only [basicSimTr]
            have hlt2Q : n < 2 * Q := by omega
            simp only [hCn.1, hCn.2.1, hn0, hlt2Q, ↓reduceIte]
          rw [hstep_retR]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) =
                some (toA, v) → toA = bR + r.1 → n = Q - bR ∧ v = ξ (y + 1) r := by
            intro toA v hm hto
            by_cases h1 : Q ≤ bR + r.1 + n
            · by_cases h2 : bR + r.1 + n < 2 * Q
              · rw [moveMail_neg_recv hQ mailInit n y (bR + r.1) h1 h2 (by omega)] at hm
                dsimp only [mailInit] at hm
                rw [aligned_addr_eq hQ (y + 1) (by omega : bR + r.1 + n - Q < Q),
                    hdiv_eq (y + 1) (bR + r.1 + n - Q) (by omega)] at hm
                by_cases hc : bR + r.1 + n - Q < Cap₂
                · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨h1', h2'⟩ := hm
                  refine ⟨by omega, ?_⟩
                  rw [← h2']; congr 1; apply Fin.ext; dsimp only; omega
                · simp only [hc, ↓reduceDIte] at hm; cases hm
              · exfalso
                have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), 2 * Q ≤ j + m → j < Q →
                    ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.neg, .recv) = none := by
                  intro m; induction m with
                  | zero => intro z j h1 h2; omega
                  | succ m' ihm =>
                    intro z j h1 hj; rw [Function.iterate_succ_apply']
                    set prev := (moveMailStep Q)^[m'] mailInit; dsimp only [moveMailStep]
                    by_cases hjL : j + 1 = Q
                    · have hje : j = Q - 1 := by omega
                      subst hje; rw [aligned_edgeR_last hQ z]
                      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                      have hn : z * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (z + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
                        zify [show 1 ≤ Q by omega]; ring
                      rw [hn]
                      have hsnone : ∀ (p : ℕ) (w : ℤ) (u : ℕ), Q ≤ u + p → u < Q →
                          ((moveMailStep Q)^[p] mailInit) (w * (Q : ℤ) + (u : ℤ)) (.neg, .send) = none := by
                        intro p; induction p with
                        | zero => intro _ _ h1 h2; omega
                        | succ p' ihp =>
                          intro w u h1 h2; rw [Function.iterate_succ_apply']
                          set prev2 := (moveMailStep Q)^[p'] mailInit; dsimp only [moveMailStep]
                          by_cases huL : u + 1 = Q
                          · have hue : u = Q - 1 := by omega
                            subst hue; rw [aligned_edgeR_last hQ w]
                            simp [peerRepaired, MailDir.sign]
                          · rw [aligned_edgeR_interior hQ w (by omega)]
                            simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                            rw [show w * (Q : ℤ) + (u : ℤ) + 1 = w * (Q : ℤ) + ((u + 1 : ℕ) : ℤ) by omega]
                            exact ihp w (u + 1) (by omega) (by omega)
                      exact hsnone m' (z + 1) 0 (by omega) hQ
                    · rw [aligned_edgeR_interior hQ z (by omega)]
                      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                      rw [show z * (Q : ℤ) + (j : ℤ) + 1 = z * (Q : ℤ) + ((j + 1 : ℕ) : ℤ) by omega]
                      exact ihm z (j + 1) (by omega) (by omega)
                rw [hnone n y (bR + r.1) (by omega) (by omega)] at hm; cases hm
            · exfalso
              have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), j + m < Q →
                  ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.neg, .recv) = none := by
                intro m; induction m with
                | zero => intro z j _; simp [mailInit]
                | succ m' ihm =>
                  intro z j h1; rw [Function.iterate_succ_apply']
                  set prev := (moveMailStep Q)^[m'] mailInit; dsimp only [moveMailStep]
                  rw [aligned_edgeR_interior hQ z (by omega)]
                  simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                  rw [show z * (Q : ℤ) + (j : ℤ) + 1 = z * (Q : ℤ) + ((j + 1 : ℕ) : ℤ) by omega]
                  exact ihm z (j + 1) (by omega)
              rw [hnone n y (bR + r.1) (by omega)] at hm; cases hm
          by_cases hnbR : n = Q - bR
          · subst hnbR
            have harr : ((moveMailStep Q)^[Q - bR] mailInit)
                (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) = some (bR + r.1, ξ (y + 1) r) := by
              rw [moveMail_neg_recv hQ mailInit (Q - bR) y (bR + r.1) (by omega) (by omega) (by omega)]
              have hidx : bR + r.1 + (Q - bR) - Q = r.1 := by omega
              rw [hidx]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ (y + 1) (by omega : r.1 < Q),
                  hdiv_eq (y + 1) r.1 (by omega), dif_pos r.2]
            rw [harr]
            exact ⟨fun h => by omega, fun _ => by simp⟩
          · have hpres : (match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
                | some (toA, v) => if toA = bR + r.1 then v else (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR
                | none => (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR) =
                (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR := by
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
              | none => rfl
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bR + r.1
                · exact absurd (hval toA v hm hto).1 hnbR
                · simp [hto]
            rw [hpres]
            exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
    exact (hretR_step (2 * Q) (by omega) (le_refl _)).2 (by omega)
  -- Step 3: At tick `2 * Q + 1`, `Cpt` on `[y * Q, y * Q + sCpt]` equals `Univ.compInit inp sCpt`!
  let inpOf (y : ℤ) : List StdSym :=
    progP ++ stateToList (ξ (y - 1)) ++ stateToList (ξ y) ++ stateToList (ξ (y + 1))
  have hcpt_init : ∀ (y : ℤ) (a : ℕ), a ≤ sCpt →
      (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1)).cpt = Univ.compInit (inpOf y) sCpt (a : ℤ) := by
    intro y a ha
    have haQ : a < Q := by omega
    have hC := haddr_age (2 * Q) (by omega) y ⟨a, haQ⟩
    dsimp only at hC
    rw [hη_succ]
    dsimp only [basicSimTr]
    have hne0 : ¬ (2 * Q = 0) := by omega
    have hnotlt : ¬ (2 * Q < 2 * Q) := by omega
    simp only [hC.1, hC.2.1, hne0, hnotlt, ↓reduceIte]
    unfold ComputingMedium.compInit
    by_cases hwall : a = 0 ∨ a = sCpt
    · have hwall' : a = 0 ∨ a = progP.length + 1 + Cap₂ + Cap₂ + Cap₂ := hwall
      have hwallZ : (a : ℤ) = 0 ∨ (a : ℤ) = (sCpt : ℤ) := by omega
      simp only [hwall', hwallZ, ↓reduceIte]
    · have hwall' : ¬ (a = 0 ∨ a = progP.length + 1 + Cap₂ + Cap₂ + Cap₂) := hwall
      have hwallZ : ¬ ((a : ℤ) = 0 ∨ (a : ℤ) = (sCpt : ℤ)) := by omega
      have h1 : 1 ≤ (a : ℤ) ∧ (a : ℤ) < (sCpt : ℤ) := by omega
      simp only [hwall', hwallZ, h1, and_self, ↓reduceIte]
      have hidx : ((a : ℤ) - 1).toNat = a - 1 := by omega
      rw [hidx]
      by_cases hP : a < bL
      · have h1a : 1 ≤ a := by omega
        have h1a' : 1 ≤ a ∧ a < progP.length + 1 := ⟨h1a, hP⟩
        simp only [h1a', and_self, ↓reduceIte]
        congr 1
        simp only [inpOf, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_left (by omega : a - 1 < progP.length)]
      · by_cases hL : a < bC
        · have hbLa : progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂ := ⟨by omega, hL⟩
          have hnotP : ¬ (1 ≤ a ∧ a < progP.length + 1) := by omega
          simp only [hnotP, hbLa, ↓reduceIte]
          have heq : a = bL + (a - bL) := by omega
          have hret := hretL_2Q y ⟨a - bL, by omega⟩
          rw [← heq] at hret
          rw [hret]
          congr 1
          simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
          rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
              List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
          simp [show a - 1 - progP.length < Cap₂ by omega]
          congr 1; congr 1; apply Fin.ext; dsimp only; omega
        · by_cases hC' : a < bR
          · have hbCa : progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ := ⟨by omega, hC'⟩
            have hnotP : ¬ (1 ≤ a ∧ a < progP.length + 1) := by omega
            have hnotL : ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) := by omega
            simp only [hnotP, hnotL, hbCa, ↓reduceIte]
            have heq : a = bC + (a - bC) := by omega
            have hret := hretC_2Q y ⟨a - bC, by omega⟩
            rw [← heq] at hret
            rw [hret]
            congr 1
            simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
            simp [show a - 1 - progP.length - Cap₂ < Cap₂ by omega]
            congr 1; congr 1; apply Fin.ext; dsimp only; omega
          · have hbRa : progP.length + 1 + Cap₂ + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ + Cap₂ := by omega
            have hnotP : ¬ (1 ≤ a ∧ a < progP.length + 1) := by omega
            have hnotL : ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) := by omega
            have hnotC : ¬ (progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂) := by omega
            simp only [hnotP, hnotL, hnotC, hbRa, ↓reduceIte]
            have heq : a = bR + (a - bR) := by omega
            have hret := hretR_2Q y ⟨a - bR, by omega⟩
            rw [← heq] at hret
            rw [hret]
            congr 1
            simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_append_right (by simp; omega), List.getElem?_ofFn]
            simp [show a - 1 - progP.length - Cap₂ - Cap₂ < Cap₂ by omega]
            congr 1; congr 1; apply Fin.ext; dsimp only; omega
  -- Step 4: During `Interpret` (`t ∈ [0, U - 1 - (2Q + 1)]`), `Cpt` evolves exactly as `Univ.compTraj`!
  have hcpt_evolve : ∀ (k : ℕ), 2 * Q + 1 + k < U → ∀ (y : ℤ) (a : ℕ), a ≤ sCpt →
      (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1 + k)).cpt = Univ.compTraj (inpOf y) sCpt (a : ℤ) k := by
    intro k hk
    induction k with
    | zero => intro y a ha; simpa [ComputingMedium.compTraj] using hcpt_init y a ha
    | succ m ih =>
      intro y a ha
      have hih := ih (by omega)
      have hCa := haddr_age (2 * Q + 1 + m) (by omega) y ⟨a, by omega⟩
      rw [show 2 * Q + 1 + (m + 1) = (2 * Q + 1 + m) + 1 by omega]
      rw [hη_succ]
      dsimp only [basicSimTr]
      have hne0 : ¬ (2 * Q + 1 + m = 0) := by omega
      have hnotlt : ¬ (2 * Q + 1 + m < 2 * Q) := by omega
      have hne2Q : ¬ (2 * Q + 1 + m = 2 * Q) := by omega
      have hltU : 2 * Q + 1 + m + 1 < U := by omega
      simp only [hCa.2.1, hne0, hnotlt, hne2Q, hltU, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        rw [hih y 0 (by omega)]
        simp only [Nat.cast_zero]
        have hwall : Univ.compTraj (inpOf y) sCpt 0 m = Univ.hashCell :=
          Univ.compTraj_wall_left (inpOf y) sCpt m
        rw [hwall, Univ.quiescent_hash _ (by simp)]
        exact (Univ.compTraj_wall_left (inpOf y) sCpt (m + 1)).symm
      · by_cases haS : a = sCpt
        · subst haS
          rw [hih y sCpt (le_refl _)]
          have hwall : Univ.compTraj (inpOf y) sCpt (sCpt : ℤ) m = Univ.hashCell :=
            Univ.compTraj_wall_right (inpOf y) sCpt m
          rw [hwall, Univ.quiescent_hash _ (by simp)]
          exact (Univ.compTraj_wall_right (inpOf y) sCpt (m + 1)).symm
        · have hL : (η (y * (Q : ℤ) + (a : ℤ) - 1) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt ((a : ℤ) - 1) m := by
            have hp : y * (Q : ℤ) + (a : ℤ) - 1 = y * (Q : ℤ) + ((a - 1 : ℕ) : ℤ) := by omega
            have hp' : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
            rw [hp, hp']; exact hih y (a - 1) (by omega)
          have hC' : (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt (a : ℤ) m := hih y a ha
          have hR : (η (y * (Q : ℤ) + (a : ℤ) + 1) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt ((a : ℤ) + 1) m := by
            have hn : y * (Q : ℤ) + (a : ℤ) + 1 = y * (Q : ℤ) + ((a + 1 : ℕ) : ℤ) := by omega
            have hn' : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
            rw [hn, hn']; exact hih y (a + 1) (by omega)
          rw [hL, hC', hR]
          exact (evolveZ_succ Univ.Tr (Univ.compInit (inpOf y) sCpt) (a : ℤ) m).symm
  -- Step 5: At tick `U` (`Update` from `U - 1`), `Info[0..Cap₂)` becomes `Tr₂(ξ(y-1), ξ(y), ξ(y+1))`!
  intro y i
  have hC_last := haddr_age (U - 1) (by omega) y i
  have hUeq : U = (U - 1) + 1 := by omega
  change η (y * (Q : ℤ) + (i.1 : ℤ)) U = basicSimEnc defaultCpt hU (stepZ Tr₂ ξ y) i
  conv_lhs => rw [hUeq]
  rw [hη_succ]
  dsimp only [basicSimTr]
  have hne0 : ¬ (U - 1 = 0) := by omega
  have hnotlt : ¬ (U - 1 < 2 * Q) := by omega
  have hne2Q : ¬ (U - 1 = 2 * Q) := by omega
  have hnotltU : ¬ (U - 1 + 1 < U) := by omega
  simp only [hC_last.1, hC_last.2.1, hne0, hnotlt, hne2Q, hnotltU, ↓reduceIte]
  unfold basicSimEnc
  congr 1
  by_cases hi : i.1 < Cap₂
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hR_cpt : (η (y * (Q : ℤ) + (i.1 : ℤ) + 1) (U - 1)).cpt =
        Univ.compTraj (inpOf y) sCpt (((i.1 + 1 : ℕ) : ℤ)) (U - 1 - (2 * Q + 1)) := by
      have hn : y * (Q : ℤ) + (i.1 : ℤ) + 1 = y * (Q : ℤ) + ((i.1 + 1 : ℕ) : ℤ) := by omega
      have ht : U - 1 = 2 * Q + 1 + (U - 1 - (2 * Q + 1)) := by omega
      conv_lhs => rw [hn, ht]
      exact hcpt_evolve (U - 1 - (2 * Q + 1)) (by omega) y (i.1 + 1) (by omega)
    rw [hR_cpt]
    obtain ⟨w', hw'_res, hw'_take⟩ := hUniv_eval (ξ (y - 1)) (ξ y) (ξ (y + 1))
    have hst := Univ.compResult_stable hw'_res (show T_eval ≤ U - 1 - (2 * Q + 1) by omega)
    rw [ComputingMedium.compResult_eq_some_iff] at hst
    have h1 : (w'.take Cap₂)[i.1]? = w'[i.1]? := List.getElem?_take_of_lt hi
    rw [hw'_take, stateToList, List.getElem?_ofFn, hst.2, List.getElem?_ofFn] at h1
    have hi_s : i.1 < progP.length + 3 * Cap₂ + 1 - 1 := by omega
    simp only [hi, hi_s, ↓reduceDIte, Option.some.injEq] at h1
    have hcast : ((i.1 : ℤ) + 1) = ((i.1 + 1 : ℕ) : ℤ) := by omega
    have hsCpt : sCpt = progP.length + 3 * Cap₂ + 1 := by omega
    rw [← hcast, hsCpt]
    exact h1.symm
  · simp [hi]

/-- **Theorem 9.3, Part 1 (`Sim-prog_1` — Basic Block Simulation of `CA(Tr₂, Q, U)`):**
Iterating `basicSim_one_period` over `n : ℕ` steps shows that `CA(Tr₁)` is an exact
`(Q, U)`-block simulation of `CA(Tr₂)`: for every initial configuration `ξ : ℤ → (Fin Cap₂ → StdSym)`,
every colony `y : ℤ`, every address `i : Fin Q`, and every simulated time step `n : ℕ`,
`evolveZ Tr₁ (encodeAligned ξ) (y * Q + i) (n * U) = ϕ_*(evolveZ Tr₂ ξ y n)(i)`. -/
theorem theorem_9_3_sim {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U T_eval : ℕ}
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hQ : 0 < Q) (hU : 0 < U)
    (hSpace : progP.length + 3 * Cap₂ + 1 < Q)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (hUniv_eval : ∀ (rL rC rR : Fin Cap₂ → StdSym),
      let inp := progP ++ stateToList rL ++ stateToList rC ++ stateToList rR
      let sCpt := progP.length + 3 * Cap₂ + 1
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₂ = stateToList (Tr₂ (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₂ → StdSym)) :
    let Tr₁ := basicSimTr Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) hU
    ∀ (n : ℕ) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAligned defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        basicSimEnc defaultCpt hU (evolveZ Tr₂ ξ y n) i := by
  intro Tr₁ n
  induction n with
  | zero =>
    intro y i
    simp [encodeAligned_at]
  | succ m ih =>
    intro y i
    have hsplit : (m + 1) * U = m * U + U := by ring
    have hev_add : ∀ (η₀ : ℤ → BasicSimCell UCell Q U) (x : ℤ) (a b : ℕ),
        evolveZ Tr₁ η₀ x (a + b) = evolveZ Tr₁ (fun z => evolveZ Tr₁ η₀ z a) x b := by
      intro η₀ x a b
      unfold evolveZ
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hsplit, hev_add]
    have hmid : (fun z => evolveZ Tr₁ (encodeAligned defaultCpt hQ hU ξ) z (m * U)) =
        encodeAligned defaultCpt hQ hU (fun w => evolveZ Tr₂ ξ w m) := by
      funext z
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have hzi : (z % (Q : ℤ)).toNat < Q := by
        have := Int.emod_nonneg z hQp.ne'
        have := Int.emod_lt_of_pos z hQp
        omega
      have hzd : z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have h1 := Int.emod_nonneg z hQp.ne'
        have h2 := Int.emod_add_mul_ediv z (Q : ℤ)
        have h3 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      conv_lhs => rw [hzd]
      rw [ih (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hzi⟩]
      conv_rhs => rw [hzd]
      exact (encodeAligned_at defaultCpt hQ hU (fun w => evolveZ Tr₂ ξ w m) (z / (Q : ℤ))
        ⟨(z % (Q : ℤ)).toNat, hzi⟩).symm
    rw [hmid]
    have hone := basicSim_one_period Univ defaultCpt progP Tr₂ hQ hU hSpace hTime hUniv_eval
      (fun w => evolveZ Tr₂ ξ w m) y i
    have hstep2 : stepZ Tr₂ (fun w => evolveZ Tr₂ ξ w m) y = evolveZ Tr₂ ξ y (m + 1) :=
      (evolveZ_succ Tr₂ ξ y m).symm
    rw [hstep2] at hone
    exact hone

/-- **Theorem 9.3, Part 2 (`Sim-prog_0` — Self-Simulation):**
When `BasicSimCell UCell Q U` is encoded in `Cap₁` symbols (`e : BasicSimCell UCell Q U ≃ (Fin Cap₁ → StdSym)`)
and `progP₀` (`Interpr ⊔ Sim-prog_0`, using `My-rules` per Remark 9.4 & Def. 9.14) computes
the conjugated transition function `Tr₁'` on `Univ` within space `sCpt < Q` and time
`T_eval` with `2 * Q + T_eval + 2 ≤ U`, the resulting CA `CA(Tr₁')` has an exact `(Q, U)`-block
simulation of `CA(Tr₁')` **itself**! -/
theorem theorem_9_3_self_sim {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP₀ : List StdSym) {Cap₁ Q U T_eval : ℕ}
    (hQ : 0 < Q) (hU : 0 < U)
    (hSpace : progP₀.length + 3 * Cap₁ + 1 < Q)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (e : BasicSimCell UCell Q U ≃ (Fin Cap₁ → StdSym))
    (hMyRules : ∀ (rL rC rR : Fin Cap₁ → StdSym),
      let Tr₁ := basicSimTr Univ defaultCpt progP₀ (Cap₂ := Cap₁) (Q := Q) hU
      let Tr₁' : DetTr (Fin Cap₁ → StdSym) := fun (a, b, c) => e (Tr₁ (e.symm a, e.symm b, e.symm c))
      let inp := progP₀ ++ stateToList rL ++ stateToList rC ++ stateToList rR
      let sCpt := progP₀.length + 3 * Cap₁ + 1
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₁ = stateToList (Tr₁' (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₁ → StdSym)) :
    let Tr₁ := basicSimTr Univ defaultCpt progP₀ (Cap₂ := Cap₁) (Q := Q) hU
    let Tr₁' : DetTr (Fin Cap₁ → StdSym) := fun (a, b, c) => e (Tr₁ (e.symm a, e.symm b, e.symm c))
    let encSelf (ζ : ℤ → (Fin Cap₁ → StdSym)) : ℤ → (Fin Cap₁ → StdSym) :=
      fun x => e (encodeAligned defaultCpt hQ hU ζ x)
    ∀ (n : ℕ) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁' (encSelf ξ) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        e (basicSimEnc defaultCpt hU (evolveZ Tr₁' ξ y n) i) := by
  intro Tr₁ Tr₁' encSelf n y i
  have hconj : ∀ (t : ℕ) (ζ : ℤ → BasicSimCell UCell Q U) (x : ℤ),
      evolveZ Tr₁' (fun z => e (ζ z)) x t = e (evolveZ Tr₁ ζ x t) := by
    intro t
    induction t with
    | zero => intro ζ x; rfl
    | succ k ih =>
      intro ζ x
      rw [evolveZ_succ, evolveZ_succ, ih ζ (x - 1), ih ζ x, ih ζ (x + 1)]
      simp [Tr₁']
  rw [hconj (n * U) (encodeAligned defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ))]
  congr 1
  exact theorem_9_3_sim Univ defaultCpt progP₀ Tr₁' hQ hU hSpace hTime hMyRules ξ n y i

/-! ## Concrete Fixed-Alphabet Efficiently Universal 1D Computing Medium (Theorem 9.1)

We construct a concrete finite-alphabet 1D `ComputingMedium UnivCell` (`univMedium`) and prove
`theorem_9_1 : EfficientlyUniversal univMedium` with repaired time `d * (s + t)`.

The architecture has four decoupled, one-way dataflow stages over `[0, L * s]` (colony width `L`,
`s - 1` complete colonies `[(k - 1) * L + 1, k * L]` plus an `(L - 1)`-cell right stub):
1. **Stage 1 (`S1State`):** Single-head copier scans `prog` on `[1, L]` (labeling `ProgMeta`:
   `progBit`, `isStart`, `isEnd`, `isEven`, `isSlotStart`, `slotKind`), copies `ProgMeta`
   periodically into `[1, L * s - 1]`, and marks `isFirstCol`, `isLastCol`, `isStub`.
2. **Stage 2 (`S2State`):** Collision-free 2-lane U-turn conveyor (`wakeX`, `lane1`, `lane2`)
   delivers `X[k - 1]` to colony `k`'s `isEnd` cell `k * L`, then `goSimL` carries `X[k - 1]`
   to colony `k`'s `isStart` cell and triggers Stage 3 at cell `1`.
3. **Stage 3 (`S3State`):** Wavefront-skewed simulation (`T(k, r) = T_sim0 + 2L + (k - 1)L + 6Lr`):
   each step of `M` takes `6 * L` ticks via speed-1 `(base, val)` + speed-`1/3` `probe` matching
   (`u_0 + 4q + 2j = u_0 + 6j ↔ j = q`), `evalW` table scan, and speed-1 `(tokBaseL/R, tokValL)`
   collision landing `curState` at offset `2 * d` in `hdr0` while delivering `M.output(b_k)` to `isEnd`.
4. **Stage 4 (`S4State`):** Monotonic left-to-right output compaction (`relR` + speed-1 `outPkt`
   stopping at cell `k`) followed by speed-`1/2` `padL` bounce filling `[s, L * s - 1]` with `.zero`.
-/

namespace Univ

/-- Bijective 2-bit encoding of `StdSym`. -/
def symToBits : StdSym → Bool × Bool
  | .star => (false, false)
  | .zero => (false, true)
  | .one  => (true,  false)
  | .hash => (true,  true)

def bitsToSym : Bool × Bool → StdSym
  | (false, false) => .star
  | (false, true)  => .zero
  | (true,  false) => .one
  | (true,  true)  => .hash

@[simp] theorem bitsToSym_symToBits (a : StdSym) : bitsToSym (symToBits a) = a := by
  cases a <;> rfl

/-- Slot kinds inside a width-`L` colony of `univMedium`. -/
inductive USlotKind : Type
  | hdr0 | hdr1 | hdr2 | hdr3 | hdr4 | hdr5
  | tblA | tblB | tblC | tblD | colEnd
  deriving DecidableEq, Repr

def USlotKind.next : USlotKind → USlotKind
  | .hdr0   => .hdr1
  | .hdr1   => .hdr2
  | .hdr2   => .hdr3
  | .hdr3   => .hdr4
  | .hdr4   => .hdr5
  | .hdr5   => .tblA
  | .tblA   => .tblB
  | .tblB   => .tblC
  | .tblC   => .tblD
  | .tblD   => .tblA
  | .colEnd => .colEnd

def USlotKind.toFin : USlotKind → Fin 11
  | .hdr0 => 0 | .hdr1 => 1 | .hdr2 => 2 | .hdr3 => 3 | .hdr4 => 4 | .hdr5 => 5
  | .tblA => 6 | .tblB => 7 | .tblC => 8 | .tblD => 9 | .colEnd => 10

def USlotKind.ofFin : Fin 11 → USlotKind
  | ⟨0, _⟩ => .hdr0 | ⟨1, _⟩ => .hdr1 | ⟨2, _⟩ => .hdr2 | ⟨3, _⟩ => .hdr3
  | ⟨4, _⟩ => .hdr4 | ⟨5, _⟩ => .hdr5 | ⟨6, _⟩ => .tblA | ⟨7, _⟩ => .tblB
  | ⟨8, _⟩ => .tblC | ⟨9, _⟩ => .tblD | ⟨10, _⟩ => .colEnd

instance : Fintype USlotKind :=
  Fintype.ofEquiv (Fin 11)
    { toFun := USlotKind.ofFin, invFun := USlotKind.toFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Which header slot encodes `M.initCell sym` (`sym ∈ {.zero, .one, .star}`). -/
def targetHdr : StdSym → USlotKind
  | .zero => .hdr0
  | .one  => .hdr1
  | _     => .hdr2

/-- Static per-cell metadata tiled periodically by Stage 1. -/
structure ProgMeta where
  progBit     : Bool
  isStart     : Bool
  isEnd       : Bool
  isEven      : Bool
  isSlotStart : Bool
  slotKind    : USlotKind
  deriving DecidableEq, Repr

def defaultMeta : ProgMeta :=
  ⟨false, false, false, false, false, .colEnd⟩

instance : Fintype ProgMeta :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × USlotKind)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun m => ⟨m.progBit, m.isStart, m.isEnd, m.isEven, m.isSlotStart, m.slotKind⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Encode a `Fin N → Bool` slot into `2 * N` symbols in `{.zero, .one}`:
even indices hold `f j`, odd indices hold `1` iff `j = N - 1` (slot-end marker). -/
def encodeSlot (N : ℕ) (f : Fin N → Bool) : List StdSym :=
  List.ofFn fun i : Fin (2 * N) =>
    if h : i.1 % 2 = 0 then
      if f ⟨i.1 / 2, by omega⟩ then .one else .zero
    else
      if i.1 / 2 + 1 = N then .one else .zero

def encodeOneHot (N : ℕ) (k : Fin N) : List StdSym :=
  encodeSlot N (fun j => j == k)

theorem encodeSlot_length (N : ℕ) (f : Fin N → Bool) :
    (encodeSlot N f).length = 2 * N := by
  simp [encodeSlot]

theorem encodeSlot_getElem (N : ℕ) (f : Fin N → Bool) (i : ℕ) (hi : i < 2 * N) :
    (encodeSlot N f)[i]'(by rw [encodeSlot_length]; exact hi) =
      if h : i % 2 = 0 then
        if f ⟨i / 2, by omega⟩ then .one else .zero
      else
        if i / 2 + 1 = N then .one else .zero := by
  simp [encodeSlot]

theorem encodeSlot_no_star_hash (N : ℕ) (f : Fin N → Bool) (a : StdSym)
    (ha : a ∈ encodeSlot N f) : a = .zero ∨ a = .one := by
  simp only [encodeSlot, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  split_ifs <;> simp

/-- Slot kind at slot index `s` (`0..5` = `hdr0..hdr5`, `6 + 4m + r` = `tblA/B/C/D`). -/
def slotKindOf : ℕ → USlotKind
  | 0 => .hdr0 | 1 => .hdr1 | 2 => .hdr2 | 3 => .hdr3 | 4 => .hdr4 | 5 => .hdr5
  | s + 6 =>
    match s % 4 with
    | 0 => .tblA | 1 => .tblB | 2 => .tblC | _ => .tblD

theorem slotKindOf_succ (s : ℕ) : (slotKindOf s).next = slotKindOf (s + 1) := by
  match s with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | k + 6 =>
    simp only [slotKindOf]
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, USlotKind.next, show (k + 1) % 4 = (k % 4 + 1) % 4 by omega]

/-- The `s`-th `Fin N → Bool` vector in `encodeProg` (`0..5`: header; `6 + 4m + r`: table entry `m`). -/
def slotFun {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N) (e : A ≃ Fin N)
    (s : ℕ) : Fin N → Bool :=
  match s with
  | 0 => fun j => j == e (M.initCell .zero)
  | 1 => fun j => j == e (M.initCell .one)
  | 2 => fun j => j == e (M.initCell .star)
  | 3 => fun j => j == e M.hashCell
  | 4 => fun j => (symToBits (M.output (e.symm j))).1
  | 5 => fun j => (symToBits (M.output (e.symm j))).2
  | s' + 6 =>
    let m := s' / 4
    let a : Fin N := ⟨(m / (N * N)) % N, Nat.mod_lt _ hN⟩
    let b : Fin N := ⟨(m / N) % N, Nat.mod_lt _ hN⟩
    let c : Fin N := ⟨m % N, Nat.mod_lt _ hN⟩
    match s' % 4 with
    | 0 => fun j => j == a
    | 1 => fun j => j == b
    | 2 => fun j => j == c
    | _ => fun j => j == e (M.Tr (e.symm a, e.symm b, e.symm c))

/-- Canonical triple index `m(a, b, c) = a * N^2 + b * N + c < N^3`. -/
def tripleIdx {N : ℕ} (a b c : Fin N) : ℕ := a.1 * (N * N) + b.1 * N + c.1

theorem tripleIdx_lt {N : ℕ} (a b c : Fin N) : tripleIdx a b c < N ^ 3 := by
  unfold tripleIdx
  have h1 : a.1 + 1 ≤ N := a.2
  have h2 : b.1 + 1 ≤ N := b.2
  have h3 : c.1 + 1 ≤ N := c.2
  have hN2 : (a.1 + 1) * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right _ h1
  have hN1 : (b.1 + 1) * N ≤ N * N := Nat.mul_le_mul_right _ h2
  have hpow : N ^ 3 = N * (N * N) := by ring
  nlinarith

theorem slotFun_table {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) (a b c : Fin N) :
    let m := tripleIdx a b c
    slotFun M hN e (6 + 4 * m)     = (fun j => j == a) ∧
    slotFun M hN e (6 + 4 * m + 1) = (fun j => j == b) ∧
    slotFun M hN e (6 + 4 * m + 2) = (fun j => j == c) ∧
    slotFun M hN e (6 + 4 * m + 3) = (fun j => j == e (M.Tr (e.symm a, e.symm b, e.symm c))) := by
  intro m
  have ha : (m / (N * N)) % N = a.1 := by
    have hbc : b.1 * N + c.1 < N * N := by nlinarith [b.2, c.2]
    have hdiv : m / (N * N) = a.1 := by
      dsimp only [m, tripleIdx]
      rw [add_assoc, show a.1 * (N * N) + (b.1 * N + c.1) = (b.1 * N + c.1) + (N * N) * a.1 by ring,
          Nat.add_mul_div_left _ _ (Nat.mul_pos hN hN), Nat.div_eq_of_lt hbc, zero_add]
    rw [hdiv, Nat.mod_eq_of_lt a.2]
  have hb : (m / N) % N = b.1 := by
    have hdiv : m / N = a.1 * N + b.1 := by
      dsimp only [m, tripleIdx]
      rw [show a.1 * (N * N) + b.1 * N + c.1 = c.1 + N * (a.1 * N + b.1) by ring,
          Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add]
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
  have hc : m % N = c.1 := by
    dsimp only [m, tripleIdx]
    rw [show a.1 * (N * N) + b.1 * N + c.1 = c.1 + N * (a.1 * N + b.1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
  have hfa : (⟨(m / (N * N)) % N, Nat.mod_lt _ hN⟩ : Fin N) = a := Fin.ext ha
  have hfb : (⟨(m / N) % N, Nat.mod_lt _ hN⟩ : Fin N) = b := Fin.ext hb
  have hfc : (⟨m % N, Nat.mod_lt _ hN⟩ : Fin N) = c := Fin.ext hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 6 + 4 * m = 4 * m + 6 by omega]
    simp only [slotFun, show (4 * m) / 4 = m by omega, show (4 * m) % 4 = 0 by omega, hfa]
  · rw [show 6 + 4 * m + 1 = (4 * m + 1) + 6 by omega]
    simp only [slotFun, show (4 * m + 1) / 4 = m by omega, show (4 * m + 1) % 4 = 1 by omega, hfb]
  · rw [show 6 + 4 * m + 2 = (4 * m + 2) + 6 by omega]
    simp only [slotFun, show (4 * m + 2) / 4 = m by omega, show (4 * m + 2) % 4 = 2 by omega, hfc]
  · rw [show 6 + 4 * m + 3 = (4 * m + 3) + 6 by omega]
    simp only [slotFun, show (4 * m + 3) / 4 = m by omega, show (4 * m + 3) % 4 = 3 by omega,
      hfa, hfb, hfc]

/-- Encode a finite-alphabet `ComputingMedium A` (with `e : A ≃ Fin N`) as a self-delimiting
program `prog : List StdSym` of length `L = 12 * N + 8 * N^4 + 1` with `prog[0..L-2] ∈ {.zero, .one}`
and `prog[L - 1] = .star` (zero `.hash` symbols). -/
def encodeProg {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N) (e : A ≃ Fin N) :
    List StdSym :=
  (List.range (6 + 4 * N ^ 3)).flatMap (fun s => encodeSlot N (slotFun M hN e s)) ++ [.star]

/-- Colony width `L(N) = 12 * N + 8 * N^4 + 1`. -/
def progLen (N : ℕ) : ℕ := 12 * N + 8 * N ^ 4 + 1

private theorem flatMap_range_constLen_length {α : Type*} (K W : ℕ) (f : ℕ → List α)
    (hW : ∀ s, (f s).length = W) :
    ((List.range K).flatMap f).length = K * W := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih, hW k]
    ring

private theorem flatMap_range_constLen_getElem {α : Type*} (K W : ℕ) (hWpos : 0 < W)
    (f : ℕ → List α) (hW : ∀ s, (f s).length = W) (i : ℕ) (hi : i < K * W) :
    ((List.range K).flatMap f)[i]'(by rw [flatMap_range_constLen_length K W f hW]; exact hi) =
      (f (i / W))[i % W]'(by rw [hW]; exact Nat.mod_lt _ hWpos) := by
  induction K with
  | zero => omega
  | succ k ih =>
    have hlen : ((List.range k).flatMap f).length = k * W := flatMap_range_constLen_length k W f hW
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : i < k * W
    · rw [List.getElem_append_left (by omega)]
      exact ih hlt
    · rw [List.getElem_append_right (by omega)]
      have hdiv : i / W = k := by
        have h1 : k * W ≤ i := by omega
        have h2 : i < (k + 1) * W := hi
        exact Nat.div_eq_of_lt_le h1 (by linarith)
      have hmod : i - k * W = i % W := by
        have hdm := Nat.div_add_mod i W
        rw [hdiv, mul_comm] at hdm; omega
      simp [hlen, hdiv, hmod]

theorem encodeProg_length {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) :
    (encodeProg M hN e).length = progLen N := by
  unfold encodeProg progLen
  rw [List.length_append, flatMap_range_constLen_length _ (2 * N) _ (fun _ => encodeSlot_length N _),
      List.length_singleton]
  ring

theorem encodeProg_getElem_lt {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) (i : ℕ) (hi : i < progLen N - 1) :
    (encodeProg M hN e)[i]'(by rw [encodeProg_length]; unfold progLen at hi ⊢; omega) =
      (encodeSlot N (slotFun M hN e (i / (2 * N))))[i % (2 * N)]'(by
        rw [encodeSlot_length]; exact Nat.mod_lt _ (by omega)) := by
  have hlen : ((List.range (6 + 4 * N ^ 3)).flatMap
      (fun s => encodeSlot N (slotFun M hN e s))).length = progLen N - 1 := by
    rw [flatMap_range_constLen_length _ (2 * N) _ (fun _ => encodeSlot_length N _)]
    unfold progLen; ring_nf; omega
  unfold encodeProg
  rw [List.getElem_append_left (by omega)]
  have hi' : i < (6 + 4 * N ^ 3) * (2 * N) := by
    have : (6 + 4 * N ^ 3) * (2 * N) = progLen N - 1 := by unfold progLen; ring_nf; omega
    omega
  exact flatMap_range_constLen_getElem (6 + 4 * N ^ 3) (2 * N) (by omega) _
    (fun _ => encodeSlot_length N _) i hi'

theorem encodeProg_last {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) :
    (encodeProg M hN e)[progLen N - 1]'(by rw [encodeProg_length]; unfold progLen; omega) = .star := by
  have hlen : ((List.range (6 + 4 * N ^ 3)).flatMap
      (fun s => encodeSlot N (slotFun M hN e s))).length = progLen N - 1 := by
    rw [flatMap_range_constLen_length _ (2 * N) _ (fun _ => encodeSlot_length N _)]
    unfold progLen; ring_nf; omega
  unfold encodeProg
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem encodeProg_lt_zero_or_one {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ}
    (hN : 0 < N) (e : A ≃ Fin N) (i : ℕ) (hi : i < progLen N - 1) :
    let a := (encodeProg M hN e)[i]'(by rw [encodeProg_length]; unfold progLen at hi ⊢; omega)
    a = .zero ∨ a = .one := by
  dsimp only
  rw [encodeProg_getElem_lt M hN e i hi]
  exact encodeSlot_no_star_hash N _ _ (List.getElem_mem _)

/-- Expected static `ProgMeta` at colony offset `u < progLen N`. -/
def expectedMeta {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 0 < N)
    (e : A ≃ Fin N) (u : ℕ) : ProgMeta :=
  if h : u < progLen N - 1 then
    let b := ((encodeProg M hN e)[u]'(by rw [encodeProg_length]; unfold progLen at h ⊢; omega) == .one)
    ⟨b, u == 0, false, u % 2 == 0, u % (2 * N) == 0, slotKindOf (u / (2 * N))⟩
  else
    ⟨false, false, true, false, false, .colEnd⟩

/-- Stage 1 head states (single-head periodic copier + boundary labeler). -/
inductive S1Head : Type
  | init      (isEven slotStart : Bool) (sk : USlotKind)
  | seekL
  | pick
  | carryR    (m : ProgMeta)
  | markStub
  | markLast
  | goHomeL
  | goCol1End
  deriving DecidableEq, Repr

instance : Fintype S1Head :=
  let T := (Bool × Bool × USlotKind) ⊕ ProgMeta ⊕ Fin 6
  Fintype.ofEquiv T
    { toFun := fun
        | .inl (a, b, c) => .init a b c
        | .inr (.inl m)  => .carryR m
        | .inr (.inr ⟨0, _⟩) => .seekL
        | .inr (.inr ⟨1, _⟩) => .pick
        | .inr (.inr ⟨2, _⟩) => .markStub
        | .inr (.inr ⟨3, _⟩) => .markLast
        | .inr (.inr ⟨4, _⟩) => .goHomeL
        | .inr (.inr ⟨5, _⟩) => .goCol1End
      invFun := fun
        | .init a b c => .inl (a, b, c)
        | .carryR m   => .inr (.inl m)
        | .seekL      => .inr (.inr 0)
        | .pick       => .inr (.inr 1)
        | .markStub   => .inr (.inr 2)
        | .markLast   => .inr (.inr 3)
        | .goHomeL    => .inr (.inr 4)
        | .goCol1End  => .inr (.inr 5)
      left_inv := fun x => by
        rcases x with ⟨a, b, c⟩ | m | i
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun h => by cases h <;> rfl }

/-- Stage 1 per-cell state. -/
structure S1State where
  isLeftEdge  : Bool
  isRightEdge : Bool
  head        : Option S1Head
  pmeta       : Option ProgMeta
  copied      : Bool
  isFirstCol  : Bool
  isLastCol   : Bool
  isStub      : Bool
  deriving DecidableEq

def s1Blank : S1State := ⟨false, false, none, none, false, false, false, false⟩

instance : Fintype S1State :=
  Fintype.ofEquiv (Bool × Bool × Option S1Head × Option ProgMeta × Bool × Bool × Bool × Bool)
    { toFun := fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩
      invFun := fun s => ⟨s.isLeftEdge, s.isRightEdge, s.head, s.pmeta, s.copied, s.isFirstCol, s.isLastCol, s.isStub⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }

/-- Stage 2 per-cell state (2-lane U-turn `X`-distributor + `goSimL`). -/
structure S2State where
  wakeX    : Bool
  lane1    : Option StdSym
  lane2    : Option StdSym
  cellX    : Option StdSym
  goSimL   : Option StdSym
  colInitX : Option StdSym
  deriving DecidableEq

def s2Blank : S2State := ⟨false, none, none, none, none, none⟩

instance : Fintype S2State :=
  Fintype.ofEquiv (Bool × Option StdSym × Option StdSym × Option StdSym × Option StdSym × Option StdSym)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun s => ⟨s.wakeX, s.lane1, s.lane2, s.cellX, s.goSimL, s.colInitX⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Stage 3 bouncing colony clock tokens (`2 * L` ticks per round, `6 * L` ticks per step). -/
inductive ClkTok : Type
  | initR | initPE | initL
  | r1R   | r1PE   | r1L
  | r2R   | r2PE   | r2L
  | r3R   | r3PE   | r3L
  deriving DecidableEq, Repr

instance : Fintype ClkTok :=
  Fintype.ofEquiv (Fin 12)
    { toFun := fun
        | ⟨0, _⟩ => .initR | ⟨1, _⟩ => .initPE | ⟨2, _⟩ => .initL
        | ⟨3, _⟩ => .r1R   | ⟨4, _⟩ => .r1PE   | ⟨5, _⟩ => .r1L
        | ⟨6, _⟩ => .r2R   | ⟨7, _⟩ => .r2PE   | ⟨8, _⟩ => .r2L
        | ⟨9, _⟩ => .r3R   | ⟨10, _⟩ => .r3PE  | ⟨11, _⟩ => .r3L
      invFun := fun
        | .initR => 0 | .initPE => 1 | .initL => 2
        | .r1R => 3   | .r1PE => 4   | .r1L => 5
        | .r2R => 6   | .r2PE => 7   | .r2L => 8
        | .r3R => 9   | .r3PE => 10  | .r3L => 11
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun c => by cases c <;> rfl }

/-- Two-bit output accumulator carried by `valB` from `hdr4`/`hdr5` to `isEnd`. -/
structure OutCarry where
  b0 : Bool
  b1 : Bool
  deriving DecidableEq, Repr

instance : Fintype OutCarry :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun ⟨a, b⟩ => ⟨a, b⟩, invFun := fun c => ⟨c.b0, c.b1⟩
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }

/-- Stage 3 table/header evaluation sweep token. -/
inductive EvalTok : Type
  | init (sym : StdSym)
  | step (mA mB mC : Bool)
  deriving DecidableEq, Repr

instance : Fintype EvalTok :=
  Fintype.ofEquiv (StdSym ⊕ (Bool × Bool × Bool))
    { toFun := fun | .inl s => .init s | .inr (a, b, c) => .step a b c
      invFun := fun | .init s => .inl s | .step a b c => .inr (a, b, c)
      left_inv := fun x => by rcases x with _ | ⟨_, _, _⟩ <;> rfl
      right_inv := fun e => by cases e <;> rfl }

/-- Stage 3 per-cell state (wavefront-skewed universal table simulation). -/
structure S3State where
  goInitR   : Bool
  clk       : Option ClkTok
  curState  : Bool
  hashMark  : Bool
  ping      : Bool
  echo      : Bool
  pingH     : Option Bool
  echoH     : Option Bool
  baseA     : Bool
  valA      : Bool
  probeA    : Option (Fin 3)
  baseB     : Bool
  valB      : Option OutCarry
  probeB    : Option (Fin 3)
  baseC     : Bool
  valC      : Bool
  probeC    : Option (Fin 3)
  txBaseR   : Bool
  txValR    : Bool
  txBaseL   : Bool
  txValL    : Bool
  hitA      : Bool
  hitB      : Bool
  hitC      : Bool
  evalW     : Option EvalTok
  tokBaseL  : Bool
  tokBaseR  : Bool
  tokValL   : Bool
  tokHBaseL : Bool
  tokHBaseR : Bool
  tokHValL  : Bool
  deriving DecidableEq

def s3Blank : S3State :=
  ⟨false, none, false, false, false, false, none, none,
   false, false, none, false, none, none, false, false, none,
   false, false, false, false, false, false, false, none,
   false, false, false, false, false, false⟩

instance : Fintype S3State :=
  let B6 := Bool × Bool × Bool × Bool × Bool × Option Bool × Option Bool
  let M1 := Bool × Bool × Option (Fin 3) × Bool × Option OutCarry × Option (Fin 3)
  let M2 := Bool × Bool × Option (Fin 3) × Bool × Bool × Bool × Bool
  let M3 := Bool × Bool × Bool × Option EvalTok × Bool × Bool × Bool × Bool × Bool × Bool
  Fintype.ofEquiv (Option ClkTok × B6 × M1 × M2 × M3)
    { toFun := fun ⟨clk, ⟨g, cs, hm, p, e, ph, eh⟩,
                    ⟨bA, vA, pA, bB, vB, pB⟩, ⟨bC, vC, pC, tBR, tVR, tBL, tVL⟩,
                    ⟨hA, hB, hC, ew, t1, t2, t3, t4, t5, t6⟩⟩ =>
        ⟨g, clk, cs, hm, p, e, ph, eh, bA, vA, pA, bB, vB, pB, bC, vC, pC,
         tBR, tVR, tBL, tVL, hA, hB, hC, ew, t1, t2, t3, t4, t5, t6⟩
      invFun := fun s =>
        ⟨s.clk, ⟨s.goInitR, s.curState, s.hashMark, s.ping, s.echo, s.pingH, s.echoH⟩,
         ⟨s.baseA, s.valA, s.probeA, s.baseB, s.valB, s.probeB⟩,
         ⟨s.baseC, s.valC, s.probeC, s.txBaseR, s.txValR, s.txBaseL, s.txValL⟩,
         ⟨s.hitA, s.hitB, s.hitC, s.evalW, s.tokBaseL, s.tokBaseR, s.tokValL,
          s.tokHBaseL, s.tokHBaseR, s.tokHValL⟩⟩
      left_inv := fun ⟨_, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩,
                       ⟨_, _, _, _, _, _, _, _, _, _⟩⟩ => rfl
      right_inv := fun s => by cases s; rfl }

/-- Stage 4 per-cell state (monotonic left-to-right output compaction + padding bounce). -/
@[ext] structure S4State where
  colOut  : StdSym
  relPrev : Bool
  relSent : Bool
  relR    : Bool
  outPkt  : Option StdSym
  padR    : Bool
  padL    : Option (Fin 2)
  deriving DecidableEq

def s4Blank : S4State := ⟨.star, false, false, false, none, false, none⟩

instance : Fintype S4State :=
  Fintype.ofEquiv (StdSym × Bool × Bool × Bool × Option StdSym × Bool × Option (Fin 2))
    { toFun := fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩
      invFun := fun s => ⟨s.colOut, s.relPrev, s.relSent, s.relR, s.outPkt, s.padR, s.padL⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

/-- Complete cell state of the concrete fixed-alphabet universal computing medium `univMedium`. -/
structure UnivCell where
  inp : StdSym
  out : StdSym
  s1  : S1State
  s2  : S2State
  s3  : S3State
  s4  : S4State
  deriving DecidableEq

instance : Fintype UnivCell :=
  Fintype.ofEquiv (StdSym × StdSym × S1State × S2State × S3State × S4State)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun u => ⟨u.inp, u.out, u.s1, u.s2, u.s3, u.s4⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Purely local Stage 1 head action depending ONLY on `(cInp, cS1)` (strictly radius-1!).
Returns `(updatedS1_without_head, nextHeadAndDir?, fireWakeX)`. -/
def s1Action (cInp : StdSym) (cS1 : S1State) (h : S1Head) :
    S1State × Option (S1Head × MoveDir) × Bool :=
  match h with
  | .init isEven slotStart sk =>
    if cInp = .star then
      let m : ProgMeta := ⟨false, false, true, false, false, .colEnd⟩
      ({ cS1 with pmeta := some m, isFirstCol := true, head := none },
       some (.seekL, .left), false)
    else
      let b := (cInp == .one)
      let m : ProgMeta := ⟨b, cS1.isLeftEdge, false, isEven, slotStart, sk⟩
      let endSlot := (!isEven) && b
      let sk' := if endSlot then sk.next else sk
      ({ cS1 with pmeta := some m, isFirstCol := true, head := none },
       some (.init (!isEven) endSlot sk', .right), false)
  | .seekL =>
    if cS1.copied then
      ({ cS1 with head := none }, some (.pick, .right), false)
    else if cS1.isLeftEdge then
      let m := cS1.pmeta.getD defaultMeta
      ({ cS1 with copied := true, head := none }, some (.carryR m, .right), false)
    else
      ({ cS1 with head := none }, some (.seekL, .left), false)
  | .pick =>
    let m := cS1.pmeta.getD defaultMeta
    ({ cS1 with copied := true, head := none }, some (.carryR m, .right), false)
  | .carryR m =>
    if cS1.pmeta.isSome then
      ({ cS1 with head := none }, some (.carryR m, .right), false)
    else if cS1.isRightEdge then
      ({ cS1 with pmeta := some m, isStub := true, head := none },
       some (.markStub, .left), false)
    else
      ({ cS1 with pmeta := some m, head := none }, some (.seekL, .left), false)
  | .markStub =>
    if cS1.pmeta.any (·.isEnd) then
      ({ cS1 with isLastCol := true, head := none }, some (.markLast, .left), false)
    else
      ({ cS1 with isStub := true, head := none }, some (.markStub, .left), false)
  | .markLast =>
    let c' := { cS1 with isLastCol := true, head := none }
    if cS1.pmeta.any (·.isStart) then
      if cS1.isLeftEdge then (c', some (.goCol1End, .right), false)
      else (c', some (.goHomeL, .left), false)
    else
      (c', some (.markLast, .left), false)
  | .goHomeL =>
    if cS1.isLeftEdge then
      ({ cS1 with head := none }, some (.goCol1End, .right), false)
    else
      ({ cS1 with head := none }, some (.goHomeL, .left), false)
  | .goCol1End =>
    if cS1.pmeta.any (·.isEnd) then
      ({ cS1 with head := none }, none, true)
    else
      ({ cS1 with head := none }, some (.goCol1End, .right), false)

/-- Local Stage 1 update (depends ONLY on `inp` and `s1` of `(rL, rC, rR)`).
Returns `(newS1, fireWakeX)`. -/
def stepS1 (rL rC rR : UnivCell) : S1State × Bool :=
  let s1Edge : S1State :=
    { rC.s1 with
      isLeftEdge  := rC.s1.isLeftEdge  || (rL.inp == .hash)
      isRightEdge := rC.s1.isRightEdge || (rR.inp == .hash) }
  if !rC.s1.isLeftEdge ∧ rL.inp = .hash then
    ({ s1Edge with head := some (.init true true .hdr0) }, false)
  else
    let (ownS1, fireWake) :=
      match rC.s1.head with
      | some h =>
        let (s', _, fw) := s1Action rC.inp s1Edge h
        (s', fw)
      | none => (s1Edge, false)
    let fromL : Option S1Head :=
      if rL.inp = .hash then none
      else match rL.s1.head with
      | some h =>
        match (s1Action rL.inp rL.s1 h).2.1 with
        | some (h', .right) => some h'
        | _ => none
      | none => none
    let fromR : Option S1Head :=
      if rR.inp = .hash then none
      else match rR.s1.head with
      | some h =>
        match (s1Action rR.inp rR.s1 h).2.1 with
        | some (h', .left) => some h'
        | _ => none
      | none => none
    ({ ownS1 with head := fromL.orElse (fun _ => fromR) }, fireWake)

/-- Local Stage 2 update (depends ONLY on `inp`, `s1`, `s2`, and `fireWakeX`). -/
def stepS2 (rL rC rR : UnivCell) (fireWakeX : Bool) : S2State :=
  let isCol1End := rC.s1.isFirstCol && rC.s1.pmeta.any (·.isEnd)
  let isColEnd  := rC.s1.pmeta.any (·.isEnd) && !rC.s1.isStub
  let isColStart := rC.s1.pmeta.any (·.isStart) && !rC.s1.isStub
  let wakeX' := fireWakeX || (rL.inp != .hash && rL.s2.wakeX)
  let lane1' : Option StdSym :=
    if rL.inp != .hash && rL.s2.wakeX then some rC.inp
    else if isCol1End || !rC.s1.isFirstCol then
      if rR.inp != .hash then rR.s2.lane1 else none
    else none
  let cellX' : Option StdSym :=
    if rC.s2.cellX.isSome then rC.s2.cellX
    else if isCol1End then rC.s2.lane1
    else if isColEnd && rL.inp != .hash then rL.s2.lane2
    else none
  let lane2' : Option StdSym :=
    if isCol1End then
      if rC.s2.cellX.isSome then rC.s2.lane1 else none
    else if !rC.s1.isFirstCol && rL.inp != .hash then
      if isColEnd && rC.s2.cellX.isNone then none else rL.s2.lane2
    else none
  let justLatchedLast := rC.s1.isLastCol && isColEnd && rC.s2.cellX.isNone && cellX'.isSome
  let goSimL' : Option StdSym :=
    if justLatchedLast then cellX'
    else if rR.inp != .hash && rR.s2.goSimL.isSome then
      if isColEnd then rC.s2.cellX else rR.s2.goSimL
    else none
  let colInitX' : Option StdSym :=
    if rC.s2.colInitX.isSome then rC.s2.colInitX
    else if isColStart && rR.inp != .hash then rR.s2.goSimL
    else none
  ⟨wakeX', lane1', lane2', cellX', goSimL', colInitX'⟩

/-- Helper for speed-`1/3` slot probe in Stage 3. -/
def stepProbe (inColC inColL isSC : Bool) (mC : ProgMeta) (wantSlot : USlotKind → Bool)
    (rLbase : Bool) (rLprobe rCprobe : Option (Fin 3)) : Option (Fin 3) :=
  if !inColC || !wantSlot mC.slotKind then none
  else if mC.isSlotStart then
    if !isSC && inColL && rLbase then some 0
    else match rCprobe with
      | some ⟨0, _⟩ => some 1
      | some ⟨1, _⟩ => some 2
      | _ => none
  else
    match rCprobe with
    | some ⟨0, _⟩ => some 1
    | some ⟨1, _⟩ => some 2
    | _ => if inColL && rLprobe == some 2 then some 0 else none

/-- Helper: does `evalW` trigger a `curState` bounce on slot `sk`? -/
def wantCurBounce : Option EvalTok → USlotKind → Bool
  | some (.init sym), sk => sk == targetHdr sym && sk != .hdr0
  | some (.step true true true), .tblD => true
  | _, _ => false

/-- Helper: does `evalW` trigger a `hashMark` bounce on slot `sk`? -/
def wantHashBounce : Option EvalTok → USlotKind → Bool
  | some (.init _), .hdr3 => true
  | _, _ => false

/-- Local Stage 3 update (depends ONLY on `s1`, `s2`, `s3`).
Returns `(newS3, outAtEnd?)`. -/
def stepS3 (rL rC rR : UnivCell) : S3State × Option StdSym :=
  let inColC := rC.s1.pmeta.isSome && !rC.s1.isStub
  let inColL := rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub
  let inColR := rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub
  let mC := rC.s1.pmeta.getD defaultMeta
  let mL := rL.s1.pmeta.getD defaultMeta
  let mR := rR.s1.pmeta.getD defaultMeta
  let isS := inColC && mC.isStart
  let isE := inColC && mC.isEnd
  let sameColR := inColR && !mR.isStart
  let fireInit := isS && ((rC.s1.isFirstCol && rC.s2.goSimL.isSome) || (inColL && rL.s3.goInitR))
  let fireR1   := isS && (rC.s3.clk == some .initL || rC.s3.clk == some .r3L)
  let fireR2   := isS && (rC.s3.clk == some .r1L)
  let fireR3   := isS && (rC.s3.clk == some .r2L)
  let goInitR' := inColC && (fireInit || (!isS && inColL && rL.s3.goInitR))
  let clk' : Option ClkTok :=
    if !inColC then none
    else if fireInit then some .initR
    else if fireR1 then some .r1R
    else if fireR2 then some .r2R
    else if fireR3 then some .r3R
    else if isE then
      match rC.s3.clk with
      | some .initR => some .initPE
      | some .r1R   => some .r1PE
      | some .r2R   => some .r2PE
      | some .r3R   => some .r3PE
      | _ =>
        if !isS && inColL then
          match rL.s3.clk with
          | some .initR => some .initR | some .r1R => some .r1R
          | some .r2R => some .r2R | some .r3R => some .r3R | _ => none
        else none
    else
      let fromL : Option ClkTok :=
        if !isS && inColL then
          match rL.s3.clk with
          | some .initR => some .initR | some .r1R => some .r1R
          | some .r2R => some .r2R | some .r3R => some .r3R | _ => none
        else none
      let fromR : Option ClkTok :=
        if sameColR then
          match rR.s3.clk with
          | some .initPE | some .initL => some .initL
          | some .r1PE   | some .r1L   => some .r1L
          | some .r2PE   | some .r2L   => some .r2L
          | some .r3PE   | some .r3L   => some .r3L
          | _ => none
        else none
      fromL.orElse (fun _ => fromR)
  let fireValB  := isS && ((fireR1 && rC.s3.curState) || (sameColR && rR.s3.echo))
  let fireValHA := isS && ((rC.s1.isFirstCol && fireR1 && rC.s3.hashMark) ||
                           (sameColR && rR.s3.echoH == some true))
  let fireValHC := isS && ((rC.s1.isLastCol && fireR2 && rC.s3.hashMark) ||
                           (sameColR && rR.s3.echoH == some false))
  let ping'  := inColC && ((fireR1 && !rC.s3.curState) ||
                           (!isS && inColL && rL.s3.ping && mC.slotKind == .hdr0))
  let echo'  := inColC && !isS && sameColR && (rR.s3.echo || (rR.s3.ping && rR.s3.curState))
  let pingH' : Option Bool :=
    if !inColC then none
    else if rC.s1.isFirstCol && fireR1 && !rC.s3.hashMark then some true
    else if rC.s1.isLastCol  && fireR2 && !rC.s3.hashMark then some false
    else if !isS && inColL && mC.slotKind == .hdr0 then rL.s3.pingH
    else none
  let echoH' : Option Bool :=
    if !inColC || isS || !sameColR then none
    else rR.s3.echoH.orElse (fun _ => if rR.s3.hashMark then rR.s3.pingH else none)
  let txBaseR' := inColC && !rC.s1.isLastCol  && (fireR1   || (!isS && inColL && rL.s3.txBaseR))
  let txValR'  := inColC && !rC.s1.isLastCol  && (fireValB || (!isS && inColL && rL.s3.txValR))
  let txBaseL' := inColC && ((fireR1   && !rC.s1.isFirstCol) || (!isS && inColR && rR.s3.txBaseL))
  let txValL'  := inColC && ((fireValB && !rC.s1.isFirstCol) || (!isS && inColR && rR.s3.txValL))
  let baseA' := inColC && ((isS && ((rC.s1.isFirstCol && fireR1) ||
                                    (!rC.s1.isFirstCol && inColL && rL.s3.txBaseR))) ||
                           (!isS && inColL && rL.s3.baseA))
  let valA'  := inColC && ((isS && (fireValHA || (!rC.s1.isFirstCol && inColL && rL.s3.txValR))) ||
                           (!isS && inColL && rL.s3.valA))
  let probeA' := stepProbe inColC inColL isS mC (· == .tblA) rL.s3.baseA rL.s3.probeA rC.s3.probeA
  let baseB' := inColC && (fireR1 || (!isS && inColL && rL.s3.baseB))
  let valB' : Option OutCarry :=
    if !inColC then none
    else if fireValB then some ⟨false, false⟩
    else if !isS && inColL then
      rL.s3.valB.map fun oc =>
        let oc1 := if mL.slotKind == .hdr4 && mL.isEven && rL.s3.probeB == some 0
                   then { oc with b0 := mL.progBit } else oc
        if mL.slotKind == .hdr5 && mL.isEven && rL.s3.probeB == some 0
        then { oc1 with b1 := mL.progBit } else oc1
    else none
  let probeB' := stepProbe inColC inColL isS mC
    (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) rL.s3.baseB rL.s3.probeB rC.s3.probeB
  let baseC' := inColC && ((isS && ((rC.s1.isLastCol && fireR2) ||
                                    (!rC.s1.isLastCol && sameColR && rR.s3.txBaseL))) ||
                           (!isS && inColL && rL.s3.baseC))
  let valC'  := inColC && ((isS && (fireValHC || (!rC.s1.isLastCol && sameColR && rR.s3.txValL))) ||
                           (!isS && inColL && rL.s3.valC))
  let probeC' := stepProbe inColC inColL isS mC (· == .tblC) rL.s3.baseC rL.s3.probeC rC.s3.probeC
  let hitA' :=
    if rC.s3.evalW.isSome then false
    else if inColC && mC.slotKind == .tblA && mC.isEven && mC.progBit &&
            rC.s3.valA && rC.s3.probeA == some 0 then true
    else rC.s3.hitA
  let hitB' :=
    if rC.s3.evalW.isSome then false
    else if inColC && mC.slotKind == .tblB && mC.isEven && mC.progBit &&
            rC.s3.valB.isSome && rC.s3.probeB == some 0 then true
    else rC.s3.hitB
  let hitC' :=
    if rC.s3.evalW.isSome then false
    else if inColC && mC.slotKind == .tblC && mC.isEven && mC.progBit &&
            rC.s3.valC && rC.s3.probeC == some 0 then true
    else rC.s3.hitC
  let evalW' : Option EvalTok :=
    if !inColC then none
    else if fireInit then some (.init (rC.s2.colInitX.getD .star))
    else if fireR3 then some (.step false false false)
    else if !isS && inColL then
      match rL.s3.evalW with
      | none => none
      | some (.init sym) => some (.init sym)
      | some (.step mA mB mC) =>
        match mL.slotKind with
        | .tblA =>
          let a0 := if mL.isSlotStart then false else mA
          let b0 := if mL.isSlotStart then false else mB
          let c0 := if mL.isSlotStart then false else mC
          some (.step (a0 || rL.s3.hitA) b0 c0)
        | .tblB => some (.step mA (mB || rL.s3.hitB) mC)
        | .tblC => some (.step mA mB (mC || rL.s3.hitC))
        | _     => some (.step mA mB mC)
    else none
  let tokBaseL' := inColC && sameColR &&
    (rR.s3.tokBaseL || (mR.isSlotStart && wantCurBounce rR.s3.evalW mR.slotKind))
  let tokBaseR' := inColC && !isS && mC.slotKind == .hdr0 && inColL &&
    ((mL.isStart && rL.s3.tokBaseL) || rL.s3.tokBaseR)
  let tokValL'  := inColC && sameColR &&
    (rR.s3.tokValL || (mR.isEven && mR.progBit && wantCurBounce rR.s3.evalW mR.slotKind))
  let curState' :=
    if !inColC || mC.slotKind != .hdr0 then false
    else if rC.s3.evalW == some (.init .zero) && mC.isEven && mC.progBit then true
    else if (match rC.s3.evalW with | some (.step _ _ _) => true | _ => false) then false
    else if (isS && rC.s3.tokBaseL && rC.s3.tokValL) ||
            (!isS && rC.s3.tokBaseR && rC.s3.tokValL) then true
    else rC.s3.curState
  let tokHBaseL' := inColC && sameColR &&
    (rR.s3.tokHBaseL || (mR.isSlotStart && wantHashBounce rR.s3.evalW mR.slotKind))
  let tokHBaseR' := inColC && !isS && mC.slotKind == .hdr0 && inColL &&
    ((mL.isStart && rL.s3.tokHBaseL) || rL.s3.tokHBaseR)
  let tokHValL'  := inColC && sameColR &&
    (rR.s3.tokHValL || (mR.isEven && mR.progBit && wantHashBounce rR.s3.evalW mR.slotKind))
  let hashMark' :=
    if !inColC || mC.slotKind != .hdr0 then false
    else if (isS && rC.s3.tokHBaseL && rC.s3.tokHValL) ||
            (!isS && rC.s3.tokHBaseR && rC.s3.tokHValL) then true
    else rC.s3.hashMark
  let outAtEnd? : Option StdSym :=
    if isE then rC.s3.valB.map (fun oc => bitsToSym (oc.b0, oc.b1)) else none
  (⟨goInitR', clk', curState', hashMark', ping', echo', pingH', echoH',
    baseA', valA', probeA', baseB', valB', probeB', baseC', valC', probeC',
    txBaseR', txValR', txBaseL', txValL', hitA', hitB', hitC', evalW',
    tokBaseL', tokBaseR', tokValL', tokHBaseL', tokHBaseR', tokHValL'⟩, outAtEnd?)

/-- Local Stage 4 update (monotonic output compaction + speed-`1/2` padding bounce).
Returns `(newS4, outWrite?)`. -/
def stepS4 (rL rC rR : UnivCell) (outAtEnd? : Option StdSym) : S4State × Option StdSym :=
  let inColC := rC.s1.pmeta.isSome && !rC.s1.isStub
  let inColL := rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub
  let isE := inColC && rC.s1.pmeta.any (·.isEnd)
  let colOut' := if rC.s4.colOut != .star then rC.s4.colOut else outAtEnd?.getD .star
  let relPrev' := rC.s4.relPrev || (isE && (rC.s1.isFirstCol || (inColL && rL.s4.relR)))
  let canRelease := isE && !rC.s4.relSent && (rC.s4.colOut != .star) && rC.s4.relPrev
  let relSent' := rC.s4.relSent || canRelease
  let relR' := inColC && ((canRelease && !rC.s1.isLastCol) || (!isE && inColL && rL.s4.relR))
  let leftBlocked := rL.inp == .hash || rL.out != .star
  let outWrite? : Option StdSym :=
    if rC.out != .star then none
    else if rC.s4.outPkt.isSome && leftBlocked then rC.s4.outPkt
    else if rC.s4.padL == some 0 then some .zero
    else none
  let outPkt' : Option StdSym :=
    if canRelease then some rC.s4.colOut
    else if rR.inp != .hash && rC.out == .star then rR.s4.outPkt
    else none
  let padR' := (canRelease && rC.s1.isLastCol) || (rL.inp != .hash && rL.s4.padR)
  let padL' : Option (Fin 2) :=
    if rC.out != .star then none
    else if rC.s1.isRightEdge && rC.s4.padR then some 0
    else match rC.s4.padL with
      | some ⟨0, _⟩ => some 1
      | _ => if rR.inp != .hash && rR.s4.padL == some 1 then some 0 else none
  (⟨colOut', relPrev', relSent', relR', outPkt', padR', padL'⟩, outWrite?)

/-- Radius-1 transition function of the concrete fixed-alphabet universal computing medium. -/
def univTr : DetTr UnivCell := fun (rL, rC, rR) =>
  if rC.inp = .hash then rC
  else
    let (s1', fireWakeX) := stepS1 rL rC rR
    let s2' := stepS2 rL rC rR fireWakeX
    let (s3', outAtEnd?) := stepS3 rL rC rR
    let (s4', outWrite?) := stepS4 rL rC rR outAtEnd?
    { inp := rC.inp
      out := TapeMachine.applyOut rC.out outWrite?
      s1  := s1'
      s2  := s2'
      s3  := s3'
      s4  := s4' }

/-- **Concrete Fixed-Alphabet Universal 1D Standard Computing Medium (`Univ`, Theorem 9.1).** -/
def univMedium : ComputingMedium UnivCell where
  Tr := univTr
  input := UnivCell.inp
  output := UnivCell.out
  allStar := ⟨.star, .star, s1Blank, s2Blank, s3Blank, s4Blank⟩
  allStar_input := rfl
  allStar_output := rfl
  input_preserved := fun ⟨rL, rC, rR⟩ => by
    dsimp only [univTr]; split_ifs <;> rfl
  output_mono := fun ⟨rL, rC, rR⟩ => by
    dsimp only [univTr]; split_ifs
    · exact StdSym.specLe_refl _
    · exact TapeMachine.applyOut_specLe _ _
  quiescent_hash := fun ⟨rL, rC, rR⟩ h => by dsimp at h ⊢; simp [univTr, h]
  quiescent_star := by
    simp [univTr, stepS1, stepS2, stepS3, stepS4, s1Blank, s2Blank, s3Blank, s4Blank,
          stepProbe, TapeMachine.applyOut]
  initCell := fun a => ⟨a, .star, s1Blank, s2Blank, s3Blank, s4Blank⟩
  initCell_input := fun _ => rfl
  initCell_output := fun _ => rfl
  initCell_star := rfl

/-! ### Stage 1 & Stage 2 Verification of `univMedium` -/

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

private lemma progLen_ge (hN : 2 ≤ N) : 153 ≤ progLen N := by
  unfold progLen
  have : 16 ≤ N ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
  omega

/-- Auxiliary: `inp` at interior `x ∈ [1, L * s - 1]` for `prog ++ X`. -/
private lemma univ_inp_at {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) (x : ℕ) (hx1 : 1 ≤ x) (hxW : x < progLen N * s) (t : ℕ) :
    let prog := encodeProg M (by omega) e
    let η := univMedium.compTraj (prog ++ X) (progLen N * s)
    (η (x : ℤ) t).inp = (prog ++ X).getD (x - 1) .star ∧ (η (x : ℤ) t).inp ≠ .hash := by
  intro prog η
  have hpres : (η (x : ℤ) t).inp = (univMedium.compInit (prog ++ X) (progLen N * s) (x : ℤ)).inp :=
    univMedium.evolve_input_preserved _ _ t
  rw [hpres, ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
  have hidx : ((x : ℤ) - 1).toNat = x - 1 := by omega
  rw [hidx]
  refine ⟨rfl, ?_⟩
  change (prog ++ X).getD (x - 1) .star ≠ .hash
  rw [List.getD_eq_getElem?_getD]
  cases h : (prog ++ X)[x - 1]? with
  | none => decide
  | some a =>
    have hmem := List.mem_of_getElem? h
    rw [List.mem_append] at hmem
    rcases hmem with hp | hXmem
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hlen : prog.length = progLen N := encodeProg_length M (by omega) e
      by_cases hlt : i < progLen N - 1
      · rcases encodeProg_lt_zero_or_one M (by omega) e i hlt with h0 | h1 <;>
          simp [prog, h0, h1]
      · have heq : i = progLen N - 1 := by omega
        subst heq
        have hlast := encodeProg_last M (by omega) e
        simp [prog, hlast]
    · exact hX a hXmem

/-- Once `s1.head = none` everywhere on `[1, W - 1]` and edge flags are set, `s1` is
permanently frozen and `fireWakeX = false` forever. -/
private theorem univ_s1_frozen {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) (T : ℕ)
    (hEdge : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T
      c.s1.isLeftEdge = (x == 1) ∧ c.s1.isRightEdge = (x == progLen N * s - 1) ∧ c.s1.head = none) :
    ∀ (k : ℕ) (x : ℕ), 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T + k)).s1 =
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T).s1 := by
  set prog := encodeProg M (by omega) e
  set W := progLen N * s
  set η := univMedium.compTraj (prog ++ X) W
  intro k
  induction k with
  | zero => intro x _ _; rfl
  | succ m ih =>
    intro x hx1 hxW
    have hLge := progLen_ge (N := N) hN
    have hW2 : 2 ≤ W := by change 2 ≤ progLen N * s; nlinarith
    have hprev := ih x hx1 hxW
    have hxe := hEdge x hx1 hxW
    have hxin : (η (x : ℤ) (T + m)).inp ≠ .hash := (univ_inp_at M hN e hs hX x hx1 hxW (T + m)).2
    have hL_info : (η ((x : ℤ) - 1) (T + m)).inp = .hash ∨
        ((η ((x : ℤ) - 1) (T + m)).inp ≠ .hash ∧ (η ((x : ℤ) - 1) (T + m)).s1.head = none) := by
      by_cases hx1' : x = 1
      · left; subst hx1'
        have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0]; exact congrArg UnivCell.inp (univMedium.compTraj_wall_left (prog ++ X) W (T + m))
      · right
        have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        refine ⟨(univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T + m)).2, ?_⟩
        rw [ih (x - 1) (by omega) (by omega)]
        exact (hEdge (x - 1) (by omega) (by omega)).2.2
    have hR_info : (η ((x : ℤ) + 1) (T + m)).inp = .hash ∨
        ((η ((x : ℤ) + 1) (T + m)).inp ≠ .hash ∧ (η ((x : ℤ) + 1) (T + m)).s1.head = none) := by
      by_cases hxr : x + 1 = W
      · left
        have hW' : (x : ℤ) + 1 = (W : ℤ) := by omega
        rw [hW']; exact congrArg UnivCell.inp (univMedium.compTraj_wall_right (prog ++ X) W (T + m))
      · right
        have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        refine ⟨(univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T + m)).2, ?_⟩
        rw [ih (x + 1) (by omega) (by omega)]
        exact (hEdge (x + 1) (by omega) (by omega)).2.2
    have hLeq : ((η ((x : ℤ) - 1) (T + m)).inp == .hash) = (x == 1) := by
      by_cases hx1' : x = 1
      · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0, show η 0 (T + m) = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hne : (η ((x - 1 : ℕ) : ℤ) (T + m)).inp ≠ .hash :=
          (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T + m)).2
        simp [hx1', hne]
    have hReq : ((η ((x : ℤ) + 1) (T + m)).inp == .hash) = (x == W - 1) := by
      by_cases hxr : x = W - 1
      · subst hxr; have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
        rw [hW', show η (W : ℤ) (T + m) = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        have hne : (η ((x : ℤ) + 1) (T + m)).inp ≠ .hash := by
          rw [hcast]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T + m)).2
        simp [hxr, hne]
    rw [show T + (m + 1) = (T + m) + 1 by omega]
    have hstep : η (x : ℤ) ((T + m) + 1) = univTr (η ((x : ℤ) - 1) (T + m), η (x : ℤ) (T + m), η ((x : ℤ) + 1) (T + m)) :=
      evolveZ_succ univMedium.Tr _ (x : ℤ) (T + m)
    rw [hstep]
    dsimp only [univTr]
    simp only [hxin, ↓reduceIte]
    dsimp only [stepS1]
    rw [hprev, hLeq, hReq, hxe.1, hxe.2.1, hxe.2.2]
    have hcond : ¬ ((!(x == 1)) = true ∧ (η ((x : ℤ) - 1) (T + m)).inp = .hash) := by
      intro ⟨h1, h2⟩
      have : (x == 1) = true := by rw [← hLeq]; simp [h2]
      simp [this] at h1
    simp only [hcond, ↓reduceIte]
    have hfL : (if (η ((x : ℤ) - 1) (T + m)).inp = .hash then none
        else match (η ((x : ℤ) - 1) (T + m)).s1.head with
        | some h => match (s1Action (η ((x : ℤ) - 1) (T + m)).inp (η ((x : ℤ) - 1) (T + m)).s1 h).2.1 with
          | some (h', .right) => some h' | _ => none
        | none => none) = none := by
      rcases hL_info with h | ⟨hne, hhd⟩
      · simp [h]
      · simp [hne, hhd]
    have hfR : (if (η ((x : ℤ) + 1) (T + m)).inp = .hash then none
        else match (η ((x : ℤ) + 1) (T + m)).s1.head with
        | some h => match (s1Action (η ((x : ℤ) + 1) (T + m)).inp (η ((x : ℤ) + 1) (T + m)).s1 h).2.1 with
          | some (h', .left) => some h' | _ => none
        | none => none) = none := by
      rcases hR_info with h | ⟨hne, hhd⟩
      · simp [h]
      · simp [hne, hhd]
    rw [hfL, hfR]
    cases hs1 : (η (x : ℤ) T).s1 with
    | mk il ir hd pm cp ifc ilc ist =>
      simp only [hs1] at hxe
      simp [hxe.1, hxe.2.1, hxe.2.2]

/-- Single-head Stage 1 invariant on `[1, W - 1]` (while Stage 2/3/4 remain completely quiescent). -/
private def S1Inv (X : List StdSym) (s t pos : ℕ) (h : S1Head)
    (pm : ℕ → Option ProgMeta) (cp fc lc st : ℕ → Bool) : Prop :=
  let prog := encodeProg M (by omega) e
  let L := progLen N
  let W := L * s
  let η := univMedium.compTraj (prog ++ X) W
  1 ≤ pos ∧ pos < W ∧
  ∀ x, 1 ≤ x → x < W →
    let c := η (x : ℤ) t
    c.out = .star ∧
    c.s1 = ⟨x == 1, x == W - 1, if x = pos then some h else none, pm x, cp x, fc x, lc x, st x⟩ ∧
    c.s2 = s2Blank ∧
    c.s3 = s3Blank ∧
    c.s4.colOut = .star ∧ c.s4.relSent = false ∧ c.s4.relR = false ∧
    c.s4.outPkt = none ∧ c.s4.padR = false ∧ c.s4.padL = none ∧
    (x ≠ L → c.s4.relPrev = false)

/-- Tick 1 satisfies `S1Inv` with head `.init true true .hdr0` at position `1`. -/
private theorem s1_tick_one {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) :
    S1Inv M hN e X s 1 1 (.init true true .hdr0)
      (fun _ => none) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) := by
  set prog := encodeProg M (by omega) e
  set W := progLen N * s
  have hLge := progLen_ge (N := N) hN
  have hW2 : 2 ≤ W := by change 2 ≤ progLen N * s; nlinarith
  refine ⟨by omega, by omega, ?_⟩
  intro x hx1 hxW
  have hxin := (univ_inp_at M hN e hs hX x hx1 hxW 0).2
  have h0L : (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp = .hash ↔ x = 1 := by
    constructor
    · intro h
      by_contra hne
      have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [hcast] at h
      exact (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) 0).2 h
    · intro h; subst h
      have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
      rw [h0, univMedium.compTraj_wall_left]; rfl
  have h0R : (univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0).inp = .hash ↔ x = W - 1 := by
    constructor
    · intro h
      by_contra hne
      have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
      rw [hcast] at h
      exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) 0).2 h
    · intro h; subst h
      have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      rw [hW', univMedium.compTraj_wall_right]; rfl
  have h0L_s : ∀ z : ℤ, (univMedium.compTraj (prog ++ X) W z 0).s1 = s1Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).s2 = s2Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).s3 = s3Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).s4 = s4Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).out = .star := by
    intro z
    unfold ComputingMedium.compTraj ComputingMedium.compInit
    simp only [evolveZ_zero]
    split_ifs <;> simp [univMedium, ComputingMedium.hashCell]
  have hLeq : ((univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp == .hash) = (x == 1) := by
    by_cases h : x = 1
    · rw [h0L.mpr h]; simp [h]
    · have hLh : (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp ≠ .hash := mt h0L.mp h
      simp [h, hLh]
  have hReq : ((univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0).inp == .hash) = (x == W - 1) := by
    by_cases h : x = W - 1
    · rw [h0R.mpr h]; simp [h]
    · have hRh : (univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0).inp ≠ .hash := mt h0R.mp h
      simp [h, hRh]
  have hstep : univMedium.compTraj (prog ++ X) W (x : ℤ) 1 =
      univTr (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0,
              univMedium.compTraj (prog ++ X) W (x : ℤ) 0,
              univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) 0
  dsimp only [S1Inv]
  rw [hstep]
  dsimp only [univTr]
  have hxin' : (univMedium.compTraj (prog ++ X) W (x : ℤ) 0).inp ≠ .hash := hxin
  simp only [hxin', ↓reduceIte]
  have hL0 := h0L_s ((x : ℤ) - 1)
  have hC0 := h0L_s (x : ℤ)
  have hR0 := h0L_s ((x : ℤ) + 1)
  have hs1eq : stepS1 (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0)
      (univMedium.compTraj (prog ++ X) W (x : ℤ) 0)
      (univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0) =
      (⟨x == 1, x == W - 1, if x = 1 then some (.init true true .hdr0) else none,
        none, false, false, false, false⟩, false) := by
    dsimp only [stepS1]
    rw [hL0.1, hC0.1, hR0.1, hLeq, hReq]
    by_cases hx1' : x = 1
    · rw [h0L.mpr hx1']; simp [s1Blank, hx1']
    · have hLh : (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp ≠ .hash := mt h0L.mp hx1'
      simp [s1Blank, hx1', hLh]
  rw [hs1eq]
  simp [stepS2, stepS3, stepS4, hL0.1, hL0.2.1, hL0.2.2.1, hL0.2.2.2.1, hL0.2.2.2.2,
    hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1, hC0.2.2.2.2,
    hR0.1, hR0.2.1, hR0.2.2.1, hR0.2.2.2.1,
    s1Blank, s2Blank, s3Blank, s4Blank, stepProbe, TapeMachine.applyOut, W]

/-- One-step generic move lemma for Stage 1: when `s1Action` at `pos` moves the head in
direction `dir ∈ {.left, .right}` staying inside `[1, W - 1]` with `fireWakeX = false`,
`S1Inv` advances by 1 tick cleanly! -/
private theorem s1_step_move {X : List StdSym} {s t pos : ℕ} {h h' : S1Head} {dir : MoveDir}
    {pm : ℕ → Option ProgMeta} {cp fc lc st : ℕ → Bool}
    {pm' : Option ProgMeta} {cp' fc' lc' st' : Bool}
    (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hinv : S1Inv M hN e X s t pos h pm cp fc lc st)
    (hdir : dir = .left ∨ dir = .right)
    (hnext : let nextPos := if dir = .left then pos - 1 else pos + 1
             1 ≤ nextPos ∧ nextPos < progLen N * s ∧
             (dir = .left → 1 < pos) ∧ (dir = .right → pos + 1 < progLen N * s))
    (hact : s1Action ((encodeProg M (by omega) e ++ X).getD (pos - 1) .star)
        ⟨pos == 1, pos == progLen N * s - 1, some h, pm pos, cp pos, fc pos, lc pos, st pos⟩ h =
        (⟨pos == 1, pos == progLen N * s - 1, none, pm', cp', fc', lc', st'⟩,
         some (h', dir), false))
    (hfc_only_L : ∀ x, 1 ≤ x → x < progLen N * s → x ≠ progLen N →
      (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) :
    S1Inv M hN e X s (t + 1) (if dir = .left then pos - 1 else pos + 1) h'
      (Function.update pm pos pm') (Function.update cp pos cp')
      (Function.update fc pos fc') (Function.update lc pos lc')
      (Function.update st pos st') := by
  set prog := encodeProg M (by omega) e
  set W := progLen N * s
  set η := univMedium.compTraj (prog ++ X) W
  obtain ⟨hpos1, hposW, hbody⟩ := hinv
  obtain ⟨hn1, hnW, hsafeL, hsafeR⟩ := hnext
  refine ⟨hn1, hnW, ?_⟩
  intro x hx1 hxW
  have hxin := (univ_inp_at M hN e hs hX x hx1 hxW t)
  have hC := hbody x hx1 hxW
  have hLeq : ((η ((x : ℤ) - 1) t).inp == .hash) = (x == 1) := by
    by_cases hx1' : x = 1
    · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
      rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      have hne : (η ((x - 1 : ℕ) : ℤ) t).inp ≠ .hash :=
        (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t).2
      simp [hx1', hne]
  have hReq : ((η ((x : ℤ) + 1) t).inp == .hash) = (x == W - 1) := by
    by_cases hxr : x = W - 1
    · subst hxr; have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
      have hne : (η ((x : ℤ) + 1) t).inp ≠ .hash := by
        rw [hcast]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t).2
      simp [hxr, hne]
  -- Neighbors' s2, s3, s4, out are blank/star
  have hnb_blank : ∀ z : ℤ, 0 ≤ z → z ≤ (W : ℤ) →
      (η z t).out = .star ∧ (η z t).s2 = s2Blank ∧ (η z t).s3 = s3Blank ∧
      (η z t).s4.colOut = .star ∧ (η z t).s4.relSent = false ∧ (η z t).s4.relR = false ∧
      (η z t).s4.outPkt = none ∧ (η z t).s4.padR = false ∧ (η z t).s4.padL = none := by
    intro z hz0 hzW
    by_cases hz : z = 0
    · subst hz; rw [show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell, s4Blank]
    · by_cases hzw : z = (W : ℤ)
      · subst hzw; rw [show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell, s4Blank]
      · have hcast : z = (z.toNat : ℤ) := by omega
        rw [hcast]
        have hb := hbody z.toNat (by omega) (by omega)
        exact ⟨hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
               hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
  have hLb := hnb_blank ((x : ℤ) - 1) (by omega) (by omega)
  have hCb := hnb_blank (x : ℤ) (by omega) (by omega)
  have hRb := hnb_blank ((x : ℤ) + 1) (by omega) (by omega)
  -- Compute `stepS1` cleanly
  have hs1 : stepS1 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) =
      (⟨x == 1, x == W - 1,
        if x = (if dir = .left then pos - 1 else pos + 1) then some h' else none,
        Function.update pm pos pm' x, Function.update cp pos cp' x,
        Function.update fc pos fc' x, Function.update lc pos lc' x,
        Function.update st pos st' x⟩, false) := by
    dsimp only [stepS1]
    rw [hLeq, hReq]
    have hnot_spawn : ¬ ((!(η (x : ℤ) t).s1.isLeftEdge) = true ∧ (η ((x : ℤ) - 1) t).inp = .hash) := by
      intro ⟨h1, h2⟩
      have hx1' : (x == 1) = true := by rw [← hLeq]; simp [h2]
      rw [hC.2.1] at h1; simp [hx1'] at h1
    simp only [hnot_spawn, ↓reduceIte]
    -- Compute `fromL`
    have hfromL : (if (η ((x : ℤ) - 1) t).inp = .hash then none
        else match (η ((x : ℤ) - 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) - 1) t).inp (η ((x : ℤ) - 1) t).s1 hd).2.1 with
          | some (h'', .right) => some h'' | _ => none
        | none => none) =
        if dir = .right ∧ x = pos + 1 then some h' else none := by
      by_cases hx1' : x = 1
      · subst hx1'
        have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        have hne0 : pos ≠ 0 := by omega
        rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
        simp [univMedium, ComputingMedium.hashCell, hne0]
      · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hLinp := univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t
        have hLs1 := (hbody (x - 1) (by omega) (by omega)).2.1
        rw [if_neg hLinp.2, hLs1]
        by_cases hxp : x = pos + 1
        · have heq : x - 1 = pos := by omega
          rw [hLinp.1, heq, if_pos rfl]
          have hact' : s1Action ((prog ++ X).getD (pos - 1) .star)
              ⟨pos == 1, pos == W - 1, some h, pm pos, cp pos, fc pos, lc pos, st pos⟩ h =
              (⟨pos == 1, pos == W - 1, none, pm', cp', fc', lc', st'⟩, some (h', dir), false) := hact
          dsimp only; rw [hact']
          rcases hdir with rfl | rfl <;> simp [hxp]
        · have hne : x - 1 ≠ pos := by omega
          simp [hne, hxp]
    -- Compute `fromR`
    have hfromR : (if (η ((x : ℤ) + 1) t).inp = .hash then none
        else match (η ((x : ℤ) + 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) + 1) t).inp (η ((x : ℤ) + 1) t).s1 hd).2.1 with
          | some (h'', .left) => some h'' | _ => none
        | none => none) =
        if dir = .left ∧ x + 1 = pos then some h' else none := by
      by_cases hxr : x + 1 = W
      · have hW' : (x : ℤ) + 1 = (W : ℤ) := by omega
        have hneW : ¬ (x + 1 = pos) := by omega
        rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell, hneW]
      · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hRinp := univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t
        have hRs1 := (hbody (x + 1) (by omega) (by omega)).2.1
        rw [if_neg hRinp.2, hRs1]
        by_cases hxp : x + 1 = pos
        · rw [hRinp.1, hxp, if_pos rfl]
          have hact' : s1Action ((prog ++ X).getD (pos - 1) .star)
              ⟨pos == 1, pos == W - 1, some h, pm pos, cp pos, fc pos, lc pos, st pos⟩ h =
              (⟨pos == 1, pos == W - 1, none, pm', cp', fc', lc', st'⟩, some (h', dir), false) := hact
          dsimp only; rw [hact']
          rcases hdir with rfl | rfl <;> simp
        · simp [hxp]
    rw [hfromL, hfromR]
    -- Compute `ownS1` and combine heads
    have hhd_comb : (if dir = .right ∧ x = pos + 1 then some h' else none).orElse
        (fun _ => if dir = .left ∧ x + 1 = pos then some h' else none) =
        if x = (if dir = .left then pos - 1 else pos + 1) then some h' else none := by
      rcases hdir with rfl | rfl
      · have h1p := hsafeL rfl
        by_cases h : x = pos - 1
        · simp [h, Option.orElse]; omega
        · simp [h, show x + 1 ≠ pos by omega, Option.orElse]
      · by_cases h : x = pos + 1 <;> simp [h]
    rw [hhd_comb]
    by_cases hxp : x = pos
    · subst hxp
      rw [hC.2.1, if_pos rfl]
      dsimp only
      have hs1_id : S1State.mk ((x == 1) || (x == 1)) ((x == progLen N * s - 1) || (x == W - 1))
          (some h) (pm x) (cp x) (fc x) (lc x) (st x) =
          ⟨x == 1, x == W - 1, some h, pm x, cp x, fc x, lc x, st x⟩ := by
        simp [Bool.or_self, W]
      rw [hs1_id, hxin.1]
      have hact' : s1Action ((prog ++ X).getD (x - 1) .star)
          ⟨x == 1, x == W - 1, some h, pm x, cp x, fc x, lc x, st x⟩ h =
          (⟨x == 1, x == W - 1, none, pm', cp', fc', lc', st'⟩, some (h', dir), false) := hact
      rw [hact']
      simp [Function.update_self]
    · rw [hC.2.1, if_neg hxp]
      dsimp only
      simp [Function.update_of_ne hxp, Bool.or_self, W]
  have hstep : η (x : ℤ) (t + 1) = univTr (η ((x : ℤ) - 1) t, η (x : ℤ) t, η ((x : ℤ) + 1) t) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) t
  have hs2 : stepS2 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) false = s2Blank := by
    simp [stepS2, hLb.2.1, hCb.2.1, hRb.2.1, s2Blank]
  have hs3 : stepS3 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) = (s3Blank, none) := by
    simp [stepS3, hLb.2.2.1, hCb.2.1, hCb.2.2.1, hRb.2.1, hRb.2.2.1,
          s2Blank, s3Blank, stepProbe, wantCurBounce, wantHashBounce]
  have hη_eq : η (x : ℤ) (t + 1) =
      let (s4', out') := stepS4 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) none
      ⟨(η (x : ℤ) t).inp, TapeMachine.applyOut (η (x : ℤ) t).out out',
       ⟨x == 1, x == W - 1,
        if x = (if dir = .left then pos - 1 else pos + 1) then some h' else none,
        Function.update pm pos pm' x, Function.update cp pos cp' x,
        Function.update fc pos fc' x, Function.update lc pos lc' x,
        Function.update st pos st' x⟩,
       s2Blank, s3Blank, s4'⟩ := by
    rw [hstep]
    dsimp only [univTr]
    have hxin' : (η (x : ℤ) t).inp ≠ .hash := hxin.2
    simp only [hxin', ↓reduceIte, hs1, hs2, hs3]
  change (η (x : ℤ) (t + 1)).out = _ ∧
    (η (x : ℤ) (t + 1)).s1 = _ ∧
    (η (x : ℤ) (t + 1)).s2 = _ ∧
    (η (x : ℤ) (t + 1)).s3 = _ ∧
    (η (x : ℤ) (t + 1)).s4.colOut = _ ∧
    (η (x : ℤ) (t + 1)).s4.relSent = _ ∧
    (η (x : ℤ) (t + 1)).s4.relR = _ ∧
    (η (x : ℤ) (t + 1)).s4.outPkt = _ ∧
    (η (x : ℤ) (t + 1)).s4.padR = _ ∧
    (η (x : ℤ) (t + 1)).s4.padL = _ ∧
    (x ≠ progLen N → (η (x : ℤ) (t + 1)).s4.relPrev = _)
  rw [hη_eq]
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stepS4, hCb.1, hCb.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2, TapeMachine.applyOut]
  · simp [stepS4, hCb.2.2.2.1]
  · simp [stepS4, hCb.2.2.2.1, hCb.2.2.2.2.1]
  · simp [stepS4, hLb.2.2.2.2.2.1, hCb.2.2.2.1, hCb.2.2.2.2.1]
  · simp [stepS4, hCb.2.2.2.1, hRb.2.2.2.2.2.2.1]
  · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.1]
  · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2,
          hRb.2.2.2.2.2.2.2.2]
  · intro hneL
    have hprev : (η (x : ℤ) t).s4.relPrev = false := hC.2.2.2.2.2.2.2.2.2.2 hneL
    have hCs1 : (η (x : ℤ) t).s1 = ⟨x == 1, x == W - 1, if x = pos then some h else none, pm x, cp x, fc x, lc x, st x⟩ := hC.2.1
    have hnot : ¬ (fc x = true ∧ (pm x).any (·.isEnd) = true) := hfc_only_L x hx1 hxW hneL
    dsimp only [stepS4]
    rw [hCs1, hprev, hLb.2.2.2.2.2.1]
    simp only [Bool.false_or, Bool.and_false, Bool.or_false]
    by_cases h1 : (pm x).isSome = true ∧ st x = false ∧ (pm x).any (·.isEnd) = true ∧ fc x = true
    · exact absurd ⟨h1.2.2.2, h1.2.2.1⟩ hnot
    · cases hpm : pm x <;> cases hst : st x <;> cases hfc : fc x <;> simp_all

/-- Final step of Stage 1: `.goCol1End` at `pos = L` vanishes and fires `s2.wakeX := true` at `L`. -/
private theorem s1_step_finish {X : List StdSym} {s t : ℕ}
    {pm : ℕ → Option ProgMeta} {cp fc lc st : ℕ → Bool}
    (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hinv : S1Inv M hN e X s t (progLen N) .goCol1End pm cp fc lc st)
    (hpmL : pm (progLen N) = some (expectedMeta M (by omega) e (progLen N - 1)))
    (hfcL : fc (progLen N) = true) (hstL : st (progLen N) = false)
    (hfc_only_L : ∀ x, 1 ≤ x → x < progLen N * s → x ≠ progLen N →
      (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) :
    let prog := encodeProg M (by omega) e
    let W := progLen N * s
    let η := univMedium.compTraj (prog ++ X) W
    ∀ x, 1 ≤ x → x < W →
      let c := η (x : ℤ) (t + 1)
      c.out = .star ∧
      c.s1 = ⟨x == 1, x == W - 1, none, pm x, cp x, fc x, lc x, st x⟩ ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩ := by
  intro prog W η x hx1 hxW
  set L := progLen N
  obtain ⟨_, _, hbody⟩ := hinv
  have hLge := progLen_ge (N := N) hN
  have hxin := univ_inp_at M hN e hs hX x hx1 hxW t
  have hC := hbody x hx1 hxW
  have hLeq : ((η ((x : ℤ) - 1) t).inp == .hash) = (x == 1) := by
    by_cases hx1' : x = 1
    · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
      rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      have hne : (η ((x : ℤ) - 1) t).inp ≠ .hash := by
        rw [hcast]; exact (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t).2
      simp [hx1', hne]
  have hReq : ((η ((x : ℤ) + 1) t).inp == .hash) = (x == W - 1) := by
    by_cases hxr : x = W - 1
    · subst hxr; have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
      have hne : (η ((x : ℤ) + 1) t).inp ≠ .hash := by
        rw [hcast]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t).2
      simp [hxr, hne]
  have hnb_blank : ∀ z : ℤ, 0 ≤ z → z ≤ (W : ℤ) →
      (η z t).out = .star ∧ (η z t).s2 = s2Blank ∧ (η z t).s3 = s3Blank ∧
      (η z t).s4.colOut = .star ∧ (η z t).s4.relSent = false ∧ (η z t).s4.relR = false ∧
      (η z t).s4.outPkt = none ∧ (η z t).s4.padR = false ∧ (η z t).s4.padL = none := by
    intro z hz0 hzW
    by_cases hz : z = 0
    · subst hz; rw [show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell, s4Blank]
    · by_cases hzw : z = (W : ℤ)
      · subst hzw; rw [show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell, s4Blank]
      · have hcast : z = (z.toNat : ℤ) := by omega
        rw [hcast]
        have hb := hbody z.toNat (by omega) (by omega)
        exact ⟨hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
               hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
  have hLb := hnb_blank ((x : ℤ) - 1) (by omega) (by omega)
  have hCb := hnb_blank (x : ℤ) (by omega) (by omega)
  have hRb := hnb_blank ((x : ℤ) + 1) (by omega) (by omega)
  have hpmL_end : (pm L).any (·.isEnd) = true := by
    rw [hpmL]; unfold expectedMeta; simp [L]
  have hs1 : stepS1 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) =
      (⟨x == 1, x == W - 1, none, pm x, cp x, fc x, lc x, st x⟩, x == L) := by
    dsimp only [stepS1]
    rw [hLeq, hReq]
    have hnot_spawn : ¬ ((!(η (x : ℤ) t).s1.isLeftEdge) = true ∧ (η ((x : ℤ) - 1) t).inp = .hash) := by
      intro ⟨h1, h2⟩
      have hx1' : (x == 1) = true := by rw [← hLeq]; simp [h2]
      rw [hC.2.1] at h1; simp [hx1'] at h1
    simp only [hnot_spawn, ↓reduceIte]
    have hfromL : (if (η ((x : ℤ) - 1) t).inp = .hash then none
        else match (η ((x : ℤ) - 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) - 1) t).inp (η ((x : ℤ) - 1) t).s1 hd).2.1 with
          | some (h'', .right) => some h'' | _ => none
        | none => none) = none := by
      by_cases hx1' : x = 1
      · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hLinp := univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t
        have hLs1 := (hbody (x - 1) (by omega) (by omega)).2.1
        rw [if_neg hLinp.2, hLs1]
        by_cases hxp : x - 1 = L
        · rw [hxp, if_pos rfl]; simp [s1Action, hpmL_end]
        · simp [hxp]
    have hfromR : (if (η ((x : ℤ) + 1) t).inp = .hash then none
        else match (η ((x : ℤ) + 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) + 1) t).inp (η ((x : ℤ) + 1) t).s1 hd).2.1 with
          | some (h'', .left) => some h'' | _ => none
        | none => none) = none := by
      by_cases hxr : x + 1 = W
      · have hW' : (x : ℤ) + 1 = (W : ℤ) := by omega
        rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hRinp := univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t
        have hRs1 := (hbody (x + 1) (by omega) (by omega)).2.1
        rw [if_neg hRinp.2, hRs1]
        by_cases hxp : x + 1 = L
        · rw [hxp, if_pos rfl]; simp [s1Action, hpmL_end]
        · simp [hxp]
    rw [hfromL, hfromR]
    by_cases hxp : x = L
    · subst hxp; rw [hC.2.1, if_pos rfl]; simp [s1Action, hpmL_end, Bool.or_self, W]
    · rw [hC.2.1, if_neg hxp]; simp [hxp, Bool.or_self, W]
  have hstep : η (x : ℤ) (t + 1) = univTr (η ((x : ℤ) - 1) t, η (x : ℤ) t, η ((x : ℤ) + 1) t) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) t
  have hs2 : stepS2 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) (x == L) =
      ⟨x == L, none, none, none, none, none⟩ := by
    simp [stepS2, hLb.2.1, hCb.2.1, hRb.2.1, s2Blank]
  have hs3 : stepS3 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) = (s3Blank, none) := by
    simp [stepS3, hLb.2.2.1, hCb.2.1, hCb.2.2.1, hRb.2.1, hRb.2.2.1,
          s2Blank, s3Blank, stepProbe, wantCurBounce, wantHashBounce]
  have hη_eq : η (x : ℤ) (t + 1) =
      let (s4', out') := stepS4 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) none
      ⟨(η (x : ℤ) t).inp, TapeMachine.applyOut (η (x : ℤ) t).out out',
       ⟨x == 1, x == W - 1, none, pm x, cp x, fc x, lc x, st x⟩,
       ⟨x == L, none, none, none, none, none⟩, s3Blank, s4'⟩ := by
    rw [hstep]
    dsimp only [univTr]
    have hxin' : (η (x : ℤ) t).inp ≠ .hash := hxin.2
    simp only [hxin', ↓reduceIte, hs1, hs2, hs3]
  change (η (x : ℤ) (t + 1)).out = _ ∧
    (η (x : ℤ) (t + 1)).s1 = _ ∧
    (η (x : ℤ) (t + 1)).s2 = _ ∧
    (η (x : ℤ) (t + 1)).s3 = _ ∧
    (η (x : ℤ) (t + 1)).s4 = _
  rw [hη_eq]
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp [stepS4, hCb.1, hCb.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2, TapeMachine.applyOut]
  · ext
    · simp [stepS4, hCb.2.2.2.1]
    · dsimp only [stepS4]
      have hCs1 : (η (x : ℤ) t).s1 = ⟨x == 1, x == W - 1, if x = L then some .goCol1End else none, pm x, cp x, fc x, lc x, st x⟩ := hC.2.1
      rw [hCs1, hLb.2.2.2.2.2.1]
      simp only [Bool.and_false, Bool.or_false]
      by_cases hxp : x = L
      · subst hxp; simp [hpmL, hfcL, hstL, expectedMeta, L]
      · have hprev : (η (x : ℤ) t).s4.relPrev = false := hC.2.2.2.2.2.2.2.2.2.2 hxp
        have hnot := hfc_only_L x hx1 hxW hxp
        rw [hprev]
        simp only [Bool.false_or]
        have hbeq : (x == L) = false := beq_false_of_ne hxp
        rw [hbeq]
        cases hpm : pm x <;> cases hst : st x <;> cases hfc : fc x <;> simp_all
    · simp [stepS4, hCb.2.2.2.1, hCb.2.2.2.2.1]
    · simp [stepS4, hLb.2.2.2.2.2.1, hCb.2.2.2.1, hCb.2.2.2.2.1]
    · simp [stepS4, hCb.2.2.2.1, hRb.2.2.2.2.2.2.1]
    · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.1]
    · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2,
            hRb.2.2.2.2.2.2.2.2]

set_option maxHeartbeats 800000 in
/-- **Stage 1 Completion Theorem:** There exists `T₁ ≤ (2 * L^2 + 6 * L) * s` such that at tick `T₁`,
every cell `x ∈ [1, L * s - 1]` holds its exact periodic `expectedMeta ((x - 1) % L)` and
colony-boundary flags (`isFirstCol`, `isLastCol`, `isStub`), `s1.head = none` everywhere
(so `s1` is permanently frozen), `s2.wakeX x = (x == L)` (triggering Stage 2), `s3 = s3Blank`,
`s4.relPrev x = (x == L)`, and `out = .star`. -/
private theorem univ_stage1_done {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    ∃ T₁ : ℕ, T₁ ≤ (2 * L ^ 2 + 6 * L) * s ∧
      ∀ x, 1 ≤ x → x < W →
        let c := η (x : ℤ) T₁
        c.out = .star ∧
        c.s1 = ⟨x == 1, x == W - 1, none,
                some (expectedMeta M (by omega) e ((x - 1) % L)),
                decide (x ≤ W - 1 - L),
                decide (x ≤ L),
                decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L),
                decide ((s - 1) * L < x)⟩ ∧
        c.s2 = ⟨x == L, none, none, none, none, none⟩ ∧
        c.s3 = s3Blank ∧
        c.s4 = ⟨.star, x == L, false, false, none, false, none⟩ := by
  intro prog L W η
  have hL_def : L = progLen N := rfl
  have hW_def : W = L * s := rfl
  have hLge : 153 ≤ L := progLen_ge (N := N) hN
  have hW_gt_2L : 2 * L ≤ W := by rw [hW_def]; nlinarith
  have hW_split : W = (s - 1) * L + L := by
    rw [hW_def, mul_comm L s, Nat.sub_mul, one_mul]
    have : L ≤ s * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hW_split2 : (s - 1) * L = (s - 2) * L + L := by
    rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
  have hprog_len : prog.length = L := encodeProg_length M (by omega) e
  have hget_prog : ∀ u (hu : u < L), (prog ++ X).getD u .star = prog[u]'(by rw [hprog_len]; omega) := by
    intro u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hprog_len]; omega),
        List.getElem?_eq_getElem (by rw [hprog_len]; omega)]
    rfl
  -- Reusable left-walk helper for `.seekL` over `copied = false` interior cells (`pos - d ≥ 1`)
  have hseekL_walk : ∀ (d t pos : ℕ) (pm : ℕ → Option ProgMeta) (cp fc lc st : ℕ → Bool),
      1 ≤ pos - d → d < pos → pos < W →
      (∀ z, pos - d < z → z ≤ pos → cp z = false) →
      (∀ x, 1 ≤ x → x < W → x ≠ L → (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) →
      S1Inv M hN e X s t pos .seekL pm cp fc lc st →
      S1Inv M hN e X s (t + d) (pos - d) .seekL pm cp fc lc st := by
    intro d
    induction d with
    | zero => intro t pos pm cp fc lc st _ _ _ _ _ hinv; simpa using hinv
    | succ d' ih =>
      intro t pos pm cp fc lc st h1 h2 h3 hcp hfc hinv
      have hmid := ih t pos pm cp fc lc st (by omega) (by omega) h3
        (fun z hz1 hz2 => hcp z (by omega) hz2) hfc hinv
      have hpos' : 1 < pos - d' := by omega
      have hcp' : cp (pos - d') = false := hcp (pos - d') (by omega) (by omega)
      have hne1 : (pos - d' == 1) = false := beq_false_of_ne (by omega)
      have hstep := s1_step_move M hN e hs hX hmid (Or.inl rfl)
        ⟨by simp; omega, by simp; change pos - d' - 1 < W; omega,
         fun _ => hpos', fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have h1' : cp (pos - d') ≠ true := by simp [hcp']
          have h2' : (pos - d' == 1) ≠ true := by simp [hne1]
          simp only [h1', h2']
          rfl) hfc
      have hcp_upd : Function.update cp (pos - d') false = cp := by
        funext z; by_cases h : z = pos - d' <;> simp [h, hcp']
      simp only [Function.update_eq_self, hcp_upd] at hstep
      simpa [show t + (d' + 1) = t + d' + 1 by omega, show pos - (d' + 1) = pos - d' - 1 by omega] using hstep
  -- Reusable right-walk helper for `.carryR m` over `pmeta ≠ none` cells
  have hcarryR_walk : ∀ (d t pos : ℕ) (m : ProgMeta) (pm : ℕ → Option ProgMeta) (cp fc lc st : ℕ → Bool),
      1 ≤ pos → pos + d < W →
      (∀ z, pos ≤ z → z < pos + d → (pm z).isSome = true) →
      (∀ x, 1 ≤ x → x < W → x ≠ L → (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) →
      S1Inv M hN e X s t pos (.carryR m) pm cp fc lc st →
      S1Inv M hN e X s (t + d) (pos + d) (.carryR m) pm cp fc lc st := by
    intro d
    induction d with
    | zero => intro t pos m pm cp fc lc st _ _ _ _ hinv; simpa using hinv
    | succ d' ih =>
      intro t pos m pm cp fc lc st h1 h2 hpm hfc hinv
      have hmid := ih t pos m pm cp fc lc st h1 (by omega) (fun z hz1 hz2 => hpm z hz1 (by omega)) hfc hinv
      have hpm' : (pm (pos + d')).isSome = true := hpm (pos + d') (by omega) (by omega)
      have hstep := s1_step_move M hN e hs hX hmid (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change pos + d' + 1 < W; omega,
         fun h => by simp at h, fun _ => by change pos + d' + 1 < W; omega⟩
        (by dsimp only [s1Action]; rw [hpm']; simp only [↓reduceIte]; rfl) hfc
      simpa [show t + (d' + 1) = t + d' + 1 by omega, show pos + (d' + 1) = pos + d' + 1 by omega,
             Function.update_eq_self] using hstep
  -- Pass 1A: `.init` walks `1 → L`
  have hpass1A : ∀ u ≤ L - 1,
      S1Inv M hN e X s (1 + u) (1 + u)
        (.init (u % 2 == 0) (u % (2 * N) == 0) (slotKindOf (u / (2 * N))))
        (fun x => if x ≤ u then some (expectedMeta M (by omega) e (x - 1)) else none)
        (fun _ => false) (fun x => decide (x ≤ u)) (fun _ => false) (fun _ => false) := by
    intro u
    induction u with
    | zero =>
      intro _
      have h1 := s1_tick_one M hN e hs hX
      refine ⟨h1.1, h1.2.1, ?_⟩
      intro x hx1 hxW
      have hx := h1.2.2 x hx1 hxW
      have hne0 : ¬ (x ≤ 0) := by omega
      simpa [hne0, slotKindOf] using hx
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : k < L - 1 := by omega
      have hkl : k < prog.length := by rw [hprog_len]; omega
      have hget : (prog ++ X).getD ((1 + k) - 1) .star = prog[k]'hkl := by
        simpa using hget_prog k (by omega)
      have hzo := encodeProg_lt_zero_or_one M (by omega) e k hlt
      have hne_star : prog[k]'hkl ≠ .star := by rcases hzo with h0 | h1 <;> simp [prog, h0, h1]
      have hend_iff : ((!(k % 2 == 0)) && (prog[k]'hkl == .one)) = ((k + 1) % (2 * N) == 0) := by
        have hslot := encodeProg_getElem_lt M (by omega) e k hlt
        change ((!(k % 2 == 0)) && ((encodeProg M (by omega) e)[k]'hkl == .one)) = _
        rw [hslot, encodeSlot_getElem N _ (k % (2 * N)) (Nat.mod_lt _ (by omega))]
        have hmod2 : (k % (2 * N)) % 2 = k % 2 := Nat.mod_mod_of_dvd k ⟨N, rfl⟩
        by_cases hev : k % 2 = 0
        · have hnot0 : ¬ ((k + 1) % (2 * N) = 0) := by
            intro h0
            have : (k + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans ⟨N, rfl⟩ (Nat.dvd_iff_mod_eq_zero.mpr h0))
            omega
          simp [hev, hnot0]
        · have hmod_ne : ¬ ((k % (2 * N)) % 2 = 0) := by omega
          simp only [hmod_ne, ↓reduceDIte]
          have hdiv_iff : ((k % (2 * N)) / 2 + 1 = N) ↔ ((k + 1) % (2 * N) = 0) := by
            have hrem_odd : k % (2 * N) % 2 = 1 := by omega
            have hrem_lt : k % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
            have hnext : (k + 1) % (2 * N) = (k % (2 * N) + 1) % (2 * N) := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * N by omega)]
            rw [hnext]
            constructor
            · intro h; have : k % (2 * N) + 1 = 2 * N := by omega
              rw [this, Nat.mod_self]
            · intro h
              by_cases hlt' : k % (2 * N) + 1 < 2 * N
              · rw [Nat.mod_eq_of_lt hlt'] at h; omega
              · omega
          by_cases hlast : (k % (2 * N)) / 2 + 1 = N
          · have h0 := hdiv_iff.mp hlast; simp [hev, hlast, h0]
          · have h0 : ¬ ((k + 1) % (2 * N) = 0) := mt hdiv_iff.mpr hlast
            have hz : (StdSym.zero == StdSym.one) = false := rfl
            simp only [hlast, ↓reduceIte, hz, Bool.and_false, beq_false_of_ne h0]
      have hsk_next : (if ((!(k % 2 == 0)) && (prog[k]'hkl == .one)) then
          (slotKindOf (k / (2 * N))).next else slotKindOf (k / (2 * N))) =
          slotKindOf ((k + 1) / (2 * N)) := by
        rw [hend_iff]
        by_cases h0 : (k + 1) % (2 * N) = 0
        · have hdiv : (k + 1) / (2 * N) = k / (2 * N) + 1 := by
            have hdm := Nat.div_add_mod (k + 1) (2 * N)
            have hdm0 := Nat.div_add_mod k (2 * N)
            have hlt0 := Nat.mod_lt k (show 0 < 2 * N by omega)
            have hlt1 : k / (2 * N) < (k + 1) / (2 * N) := by
              by_contra hle; push_neg at hle
              have : (2 * N) * ((k + 1) / (2 * N)) ≤ (2 * N) * (k / (2 * N)) := Nat.mul_le_mul_left _ hle
              omega
            have hle1 : (k + 1) / (2 * N) ≤ k / (2 * N) + 1 := by
              by_contra hgt; push_neg at hgt
              have : (2 * N) * (k / (2 * N) + 2) ≤ (2 * N) * ((k + 1) / (2 * N)) := Nat.mul_le_mul_left _ (by omega)
              nlinarith
            omega
          rw [hdiv, ← slotKindOf_succ]; simp [h0]
        · have hdiv : (k + 1) / (2 * N) = k / (2 * N) := by
            have hdm := Nat.div_add_mod (k + 1) (2 * N)
            have hdm0 := Nat.div_add_mod k (2 * N)
            have hlt0 := Nat.mod_lt k (show 0 < 2 * N by omega)
            have hlt1 := Nat.mod_lt (k + 1) (show 0 < 2 * N by omega)
            have hle1 : (k + 1) / (2 * N) ≤ k / (2 * N) := by
              by_contra hgt
              have : (2 * N) * (k / (2 * N) + 1) ≤ (2 * N) * ((k + 1) / (2 * N)) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [Nat.mul_succ] at this; omega
            have hle2 : k / (2 * N) ≤ (k + 1) / (2 * N) := Nat.div_le_div_right (by omega)
            omega
          simp [h0, hdiv]
      have hev_next : (!(k % 2 == 0)) = ((k + 1) % 2 == 0) := by
        by_cases h : k % 2 = 0
        · simp [h, show (k + 1) % 2 = 1 by omega]
        · simp [h, show (k + 1) % 2 = 0 by omega]
      have hfc_ok : ∀ x, 1 ≤ x → x < W → x ≠ L →
          (decide (x ≤ k) = true ∧ (if x ≤ k then some (expectedMeta M (by omega) e (x - 1)) else none).any (·.isEnd) = true) →
          False := by
        intro x hx1 hxW _ ⟨h1, h2⟩
        have hxk : x ≤ k := of_decide_eq_true h1
        simp only [hxk, ↓reduceIte, Option.any_some] at h2
        unfold expectedMeta at h2
        simp [show x - 1 < progLen N - 1 by omega] at h2
      have hstep := s1_step_move M hN e hs hX hprev (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change 1 + k + 1 < W; omega,
         fun h => by simp at h, fun _ => by change 1 + k + 1 < W; omega⟩
        (by
          rw [hget]
          dsimp only [s1Action]
          simp only [hne_star, ↓reduceIte]
          rw [hsk_next, hend_iff, hev_next])
        hfc_ok
      -- Rewrite updated functions to match induction target
      have hpm_eq : Function.update (fun x => if x ≤ k then some (expectedMeta M (by omega) e (x - 1)) else none)
          (1 + k) (some ⟨(prog[k]'hkl == .one), (1 + k == 1), false, (k % 2 == 0), (k % (2 * N) == 0),
            slotKindOf (k / (2 * N))⟩) =
          (fun x => if x ≤ k + 1 then some (expectedMeta M (by omega) e (x - 1)) else none) := by
        funext x
        by_cases hxk : x = 1 + k
        · subst hxk
          simp only [Function.update_self, show 1 + k ≤ k + 1 by omega, ↓reduceIte, expectedMeta,
            show 1 + k - 1 = k by omega, show k < progLen N - 1 by omega, ↓reduceDIte]
          congr 1; congr 1
          by_cases h0 : k = 0 <;> simp [h0]
        · rw [Function.update_of_ne hxk]
          by_cases hle : x ≤ k
          · simp [hle, show x ≤ k + 1 by omega]
          · simp [hle, show ¬ (x ≤ k + 1) by omega]
      have hfc_eq : Function.update (fun x => decide (x ≤ k)) (1 + k) true =
          (fun x => decide (x ≤ k + 1)) := by
        funext x; by_cases hxk : x = 1 + k <;> simp [hxk] <;> omega
      rw [hpm_eq, hfc_eq] at hstep
      simpa [show 1 + (k + 1) = 1 + k + 1 by omega, Function.update_eq_self] using hstep
  -- Step at `pos = L` (`inp = .star`) finishes Pass 1A
  have h1A_end := hpass1A (L - 1) (le_refl _)
  have h1A_done : S1Inv M hN e X s (1 + L) (L - 1) .seekL
      (fun x => if x ≤ L then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
      (fun _ => false) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
    have hgetL : (prog ++ X).getD ((1 + (L - 1)) - 1) .star = .star := by
      have h1 := hget_prog (L - 1) (by omega)
      rw [show (1 + (L - 1)) - 1 = L - 1 by omega, h1]
      exact encodeProg_last M (by omega) e
    have hfc_ok : ∀ x, 1 ≤ x → x < W → x ≠ L →
        (decide (x ≤ L - 1) = true ∧
          (if x ≤ L - 1 then some (expectedMeta M (by omega) e (x - 1)) else none).any (·.isEnd) = true) →
        False := by
      intro x hx1 hxW _ ⟨h1, h2⟩
      have hxk : x ≤ L - 1 := of_decide_eq_true h1
      simp only [hxk, ↓reduceIte, Option.any_some] at h2
      unfold expectedMeta at h2; simp [show x - 1 < progLen N - 1 by omega] at h2
    have hstep := s1_step_move M hN e hs hX h1A_end (Or.inl rfl)
      ⟨by simp; omega, by simp; change L - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by rw [hgetL]; simp only [s1Action, ↓reduceIte]; rfl) hfc_ok
    have hpm_eq : Function.update (fun x => if x ≤ L - 1 then some (expectedMeta M (by omega) e (x - 1)) else none)
        (1 + (L - 1)) (some ⟨false, false, true, false, false, .colEnd⟩) =
        (fun x => if x ≤ L then some (expectedMeta M (by omega) e ((x - 1) % L)) else none) := by
      funext x
      by_cases hxl : x = L
      · subst hxl
        have h1L : 1 + (L - 1) = L := by omega
        rw [h1L, Function.update_self]
        simp [expectedMeta, Nat.mod_eq_of_lt (show L - 1 < L by omega), hL_def]
      · rw [Function.update_of_ne (by omega)]
        by_cases hle : x ≤ L - 1
        · simp [hle, show x ≤ L by omega, Nat.mod_eq_of_lt (show x - 1 < L by omega)]
        · simp [hle, show ¬ (x ≤ L) by omega]
    have hfc_eq : Function.update (fun x => decide (x ≤ L - 1)) (1 + (L - 1)) true =
        (fun x => decide (x ≤ L)) := by
      funext x; by_cases hxl : x = L <;> simp [show 1 + (L - 1) = L by omega, hxl] <;> omega
    rw [hpm_eq, hfc_eq] at hstep
    simpa [show 1 + L = 1 + (L - 1) + 1 by omega, show 1 + (L - 1) - 1 = L - 1 by omega,
           Function.update_eq_self] using hstep
  -- Helper: `fc x = decide (x ≤ L)` only has `isEnd = true` at `x = L`!
  have hfc_only_L : ∀ (k : ℕ) (x : ℕ), 1 ≤ x → x < W → x ≠ L →
      (decide (x ≤ L) = true ∧
        (if x ≤ L + k then some (expectedMeta M (by omega) e ((x - 1) % L)) else none).any (·.isEnd) = true) →
      False := by
    intro k x hx1 hxW hneL ⟨h1, h2⟩
    have hxl : x ≤ L := of_decide_eq_true h1
    have hle : x ≤ L + k := by omega
    simp only [hle, ↓reduceIte, Option.any_some] at h2
    rw [Nat.mod_eq_of_lt (by omega : x - 1 < L)] at h2
    unfold expectedMeta at h2
    simp [show x - 1 < progLen N - 1 by omega] at h2
  -- Pass 1B: periodic copy loop (`k` cells copied, `1 ≤ k ≤ W - 1 - L - 1`)
  -- Round 0 (`k = 0 → k = 1`)
  have hcopy1 : S1Inv M hN e X s (1 + L + (2 * L - 1)) L .seekL
      (fun x => if x ≤ L + 1 then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
      (fun x => decide (x ≤ 1)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
    have hw1 := hseekL_walk (L - 2) (1 + L) (L - 1) _ _ _ _ _
      (by omega) (by omega) (by omega) (fun _ _ _ => rfl) (hfc_only_L 0) h1A_done
    rw [show L - 1 - (L - 2) = 1 by omega] at hw1
    have hpick1 := s1_step_move M hN e hs hX hw1 (Or.inr rfl)
      ⟨by simp, by simp; change 2 < W; omega, fun h => by simp at h, fun _ => by change 2 < W; omega⟩
      (by dsimp only [s1Action]; simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl) (hfc_only_L 0)
    have hpick1' : S1Inv M hN e X s (1 + L + (L - 2) + 1) 2
        (.carryR (expectedMeta M (by omega) e 0))
        (fun x => if x ≤ L then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (fun x => decide (x = 1)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
      have hcp_eq : Function.update (fun _ : ℕ => false) 1 true = fun x => decide (x = 1) := by
        funext x; by_cases h : x = 1 <;> simp [h]
      simp only [Function.update_eq_self] at hpick1
      rw [hcp_eq] at hpick1
      have hhd_eq : ((if 1 ≤ L + 0 then some (expectedMeta M (by omega) e ((1 - 1) % L)) else none).getD defaultMeta) =
          expectedMeta M (by omega) e 0 := by simp [show (1 : ℕ) ≤ L by omega]
      rw [hhd_eq] at hpick1
      simpa [show MoveDir.right ≠ .left by decide] using hpick1
    have hw2 := hcarryR_walk (L - 1) (1 + L + (L - 2) + 1) 2 (expectedMeta M (by omega) e 0) _ _ _ _ _
      (by omega) (by omega) (fun z hz1 hz2 => by simp [show z ≤ L by omega]) (hfc_only_L 0) hpick1'
    rw [show 2 + (L - 1) = L + 1 by omega] at hw2
    have hneR : (L + 1 == progLen N * s - 1) = false := beq_false_of_ne (by change L + 1 ≠ W - 1; omega)
    have hpm_none0 : (if L + 1 ≤ L + 0 then some (expectedMeta M (by omega) e ((L + 1 - 1) % L)) else none) = none := by
      simp
    have hwr := s1_step_move M hN e hs hX hw2 (Or.inl rfl)
      ⟨by simp; omega, by simp; change L + 1 - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by dsimp only [s1Action]; rw [hpm_none0, Option.isSome_none, hneR]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) (hfc_only_L 0)
    have hpm_eq : Function.update (fun x => if x ≤ L + 0 then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (L + 1) (some (expectedMeta M (by omega) e 0)) =
        (fun x => if x ≤ L + 1 then some (expectedMeta M (by omega) e ((x - 1) % L)) else none) := by
      funext x; by_cases hx : x = L + 1
      · subst hx; simp [Function.update_self]
      · rw [Function.update_of_ne hx]
        by_cases h : x ≤ L <;> simp [h, show x ≤ L + 1 ↔ x ≤ L by omega]
    simp only [Function.update_eq_self, ↓reduceIte] at hwr
    rw [hpm_eq] at hwr
    refine ⟨by omega, by change L < W; omega, ?_⟩
    intro x hx1 hxW
    have hx := hwr.2.2 x hx1 hxW
    have hcp_x : decide (x = 1) = decide (x ≤ 1) := by by_cases h : x = 1 <;> simp [h] <;> omega
    dsimp only at hx
    rw [hcp_x] at hx
    simpa [show 1 + L + (2 * L - 1) = 1 + L + (L - 2) + 1 + (L - 1) + 1 by omega,
           show L + 1 - 1 = L by omega] using hx
  -- Rounds `1 ≤ k ≤ W - 2 - L` (`L + k < W - 1`)
  have hcopy_loop : ∀ k, 1 ≤ k → k ≤ W - 2 - L →
      S1Inv M hN e X s (1 + L + (2 * L - 1) + (k - 1) * (2 * L + 1)) (L + k - 1) .seekL
        (fun x => if x ≤ L + k then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (fun x => decide (x ≤ k)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
    intro k hk1 hkW
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk0 : k' = 0
      · subst hk0; simpa using hcopy1
      · have hprev := ih (by omega) (by omega)
        have hw1 := hseekL_walk (L - 1) _ (L + k' - 1) _ _ _ _ _
          (by omega) (by omega) (by omega)
          (fun z hz1 hz2 => by simp [show ¬ (z ≤ k') by omega]) (hfc_only_L k') hprev
        rw [show L + k' - 1 - (L - 1) = k' by omega] at hw1
        have hstep_p := s1_step_move M hN e hs hX hw1 (Or.inr rfl)
          ⟨by dsimp; omega, by simp; change k' + 1 < W; omega,
           fun h => by simp at h, fun _ => by change k' + 1 < W; omega⟩
          (by simp only [s1Action, show k' ≤ k' from le_refl _, decide_true, ↓reduceIte]; rfl) (hfc_only_L k')
        simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_p
        have hstep_c := s1_step_move M hN e hs hX hstep_p (Or.inr rfl)
          ⟨by dsimp; omega, by simp; change k' + 1 + 1 < W; omega,
           fun h => by simp at h, fun _ => by change k' + 1 + 1 < W; omega⟩
          (by dsimp only [s1Action]) (hfc_only_L k')
        simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_c
        have hhd_c : ((if k' + 1 ≤ L + k' then some (expectedMeta M (by omega) e ((k' + 1 - 1) % L)) else none).getD defaultMeta) =
            expectedMeta M (by omega) e (k' % L) := by simp [show k' + 1 ≤ L + k' by omega]
        rw [hhd_c] at hstep_c
        have hcp_upd : ∀ x, 1 ≤ x → x < W →
            Function.update (Function.update (fun y => decide (y ≤ k')) k' true) (k' + 1) true x = decide (x ≤ k' + 1) := by
          intro x _ _; by_cases h : x = k' + 1 <;> by_cases h' : x = k' <;> simp [h, h'] <;> omega
        have hstep_c' : S1Inv M hN e X s
            (1 + L + (2 * L - 1) + (k' - 1) * (2 * L + 1) + (L - 1) + 1 + 1) (k' + 2)
            (.carryR (expectedMeta M (by omega) e (k' % L)))
            (fun x => if x ≤ L + k' then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
            (fun x => decide (x ≤ k' + 1)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
          refine ⟨by omega, by change k' + 2 < W; omega, ?_⟩
          intro x hx1 hxW
          have hx := hstep_c.2.2 x hx1 hxW
          dsimp only at hx
          rw [hcp_upd x hx1 hxW] at hx
          simpa [show k' + 1 + 1 = k' + 2 by omega] using hx
        have hw2 := hcarryR_walk (L - 1) _ (k' + 2) (expectedMeta M (by omega) e (k' % L)) _ _ _ _ _
          (by omega) (by omega) (fun z hz1 hz2 => by simp [show z ≤ L + k' by omega]) (hfc_only_L k') hstep_c'
        rw [show k' + 2 + (L - 1) = L + k' + 1 by omega] at hw2
        have hneR : (L + k' + 1 == progLen N * s - 1) = false :=
          beq_false_of_ne (by change L + k' + 1 ≠ W - 1; omega)
        have hpm_none_k : (if L + k' + 1 ≤ L + k' then some (expectedMeta M (by omega) e ((L + k' + 1 - 1) % L)) else none) = none := by
          simp
        have hwr := s1_step_move M hN e hs hX hw2 (Or.inl rfl)
          ⟨by simp; omega, by simp; change L + k' + 1 - 1 < W; omega,
           fun _ => by omega, fun h => by simp at h⟩
          (by dsimp only [s1Action]; rw [hpm_none_k, Option.isSome_none, hneR]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) (hfc_only_L k')
        simp only [Function.update_eq_self, ↓reduceIte] at hwr
        have hpm_eq : Function.update
            (fun x => if x ≤ L + k' then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
            (L + k' + 1) (some (expectedMeta M (by omega) e (k' % L))) =
            (fun x => if x ≤ L + (k' + 1) then some (expectedMeta M (by omega) e ((x - 1) % L)) else none) := by
          funext x; by_cases hx : x = L + k' + 1
          · subst hx
            have hmod : (L + k' + 1 - 1) % L = k' % L := by
              rw [show L + k' + 1 - 1 = k' + L by omega, Nat.add_mod_right]
            simp [Function.update_self, hmod]
          · rw [Function.update_of_ne hx]
            by_cases h : x ≤ L + k' <;> simp [h, show x ≤ L + (k' + 1) ↔ x ≤ L + k' by omega]
        rw [hpm_eq] at hwr
        have ht_eq : 1 + L + (2 * L - 1) + (k' + 1 - 1) * (2 * L + 1) =
            1 + L + (2 * L - 1) + (k' - 1) * (2 * L + 1) + (L - 1) + 1 + 1 + (L - 1) + 1 := by
          rw [show k' + 1 - 1 = (k' - 1) + 1 by omega, Nat.add_mul, one_mul]; omega
        rw [ht_eq, show L + (k' + 1) - 1 = L + k' + 1 - 1 by omega]
        exact hwr
  -- Final copy round `k = W - 2 - L` writes cell `W - 1` (`isRightEdge = true`), enters `.markStub` at `W - 2`!
  let kLast := W - 2 - L
  have hcopy_pre := hcopy_loop kLast (by omega) (le_refl _)
  let tCopyPre := 1 + L + (2 * L - 1) + (kLast - 1) * (2 * L + 1)
  have hcopy_done : S1Inv M hN e X s (tCopyPre + (2 * L + 1)) (W - 2) .markStub
      (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
      (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
      (fun _ => false) (fun x => decide (x = W - 1)) := by
    have hw1 := hseekL_walk (L - 1) tCopyPre (L + kLast - 1) _ _ _ _ _
      (by omega) (by omega) (by omega)
      (fun z hz1 hz2 => by simp [show ¬ (z ≤ kLast) by omega]) (hfc_only_L kLast) hcopy_pre
    rw [show L + kLast - 1 - (L - 1) = kLast by omega] at hw1
    have hstep_p := s1_step_move M hN e hs hX hw1 (Or.inr rfl)
      ⟨by dsimp; omega, by simp; change kLast + 1 < W; omega,
       fun h => by simp at h, fun _ => by change kLast + 1 < W; omega⟩
      (by simp only [s1Action, show kLast ≤ kLast from le_refl _, decide_true, ↓reduceIte]; rfl) (hfc_only_L kLast)
    simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_p
    have hstep_c := s1_step_move M hN e hs hX hstep_p (Or.inr rfl)
      ⟨by dsimp; omega, by simp; change kLast + 1 + 1 < W; omega,
       fun h => by simp at h, fun _ => by change kLast + 1 + 1 < W; omega⟩
      (by dsimp only [s1Action]) (hfc_only_L kLast)
    simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_c
    have hhd_c : ((if kLast + 1 ≤ L + kLast then some (expectedMeta M (by omega) e ((kLast + 1 - 1) % L)) else none).getD defaultMeta) =
        expectedMeta M (by omega) e (kLast % L) := by simp [show kLast + 1 ≤ L + kLast by omega]
    rw [hhd_c] at hstep_c
    have hcp_upd : ∀ x, 1 ≤ x → x < W →
        Function.update (Function.update (fun y => decide (y ≤ kLast)) kLast true) (kLast + 1) true x = decide (x ≤ W - 1 - L) := by
      intro x _ _; by_cases h : x = kLast + 1 <;> by_cases h' : x = kLast <;> simp [h, h', kLast] <;> omega
    have hstep_c' : S1Inv M hN e X s (tCopyPre + (L - 1) + 1 + 1) (kLast + 2)
        (.carryR (expectedMeta M (by omega) e (kLast % L)))
        (fun x => if x ≤ L + kLast then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
      refine ⟨by omega, by change kLast + 2 < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep_c.2.2 x hx1 hxW
      dsimp only at hx
      rw [hcp_upd x hx1 hxW] at hx
      simpa [show kLast + 1 + 1 = kLast + 2 by omega] using hx
    have hw2 := hcarryR_walk (L - 1) _ (kLast + 2) (expectedMeta M (by omega) e (kLast % L)) _ _ _ _ _
      (by omega) (by omega) (fun z hz1 hz2 => by simp [show z ≤ L + kLast by omega]) (hfc_only_L kLast) hstep_c'
    rw [show kLast + 2 + (L - 1) = W - 1 by omega] at hw2
    have hpm_none_last : (if W - 1 ≤ L + kLast then some (expectedMeta M (by omega) e ((W - 1 - 1) % L)) else none) = none := by
      simp [show ¬ (W - 1 ≤ L + kLast) by omega]
    have hwr := s1_step_move M hN e hs hX hw2 (Or.inl rfl)
      ⟨by simp; omega, by simp; change W - 1 - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by dsimp only [s1Action]; rw [hpm_none_last, Option.isSome_none, show (W - 1 == progLen N * s - 1) = true by dsimp [W]; exact beq_self_eq_true _]; rfl) (hfc_only_L kLast)
    simp only [Function.update_eq_self, ↓reduceIte] at hwr
    refine ⟨by omega, by change W - 2 < W; omega, ?_⟩
    intro x hx1 hxW
    have hx := hwr.2.2 x hx1 hxW
    have hpm_x : Function.update
        (fun y => if y ≤ L + kLast then some (expectedMeta M (by omega) e ((y - 1) % L)) else none)
        (W - 1) (some (expectedMeta M (by omega) e (kLast % L))) x =
        some (expectedMeta M (by omega) e ((x - 1) % L)) := by
      by_cases h : x = W - 1
      · subst h
        have hmod : (W - 1 - 1) % L = kLast % L := by
          rw [show W - 1 - 1 = kLast + L by omega, Nat.add_mod_right]
        simp [Function.update_self, hmod]
      · rw [Function.update_of_ne h]
        have hxle : x ≤ L + kLast := by change x < W at hxW; omega
        simp [hxle]
    have hst_x : Function.update (fun _ : ℕ => false) (W - 1) true x = decide (x = W - 1) := by
      by_cases h : x = W - 1 <;> simp [h]
    have ht_eq : tCopyPre + (2 * L + 1) = tCopyPre + (L - 1) + 1 + 1 + (L - 1) + 1 := by omega
    simpa [ht_eq, show W - 1 - 1 = W - 2 by omega, hpm_x, hst_x] using hx
  -- Helper: `fc` invariant with full `pmeta`
  have hfc_full : ∀ x, 1 ≤ x → x < W → x ≠ L →
      (decide (x ≤ L) = true ∧ (some (expectedMeta M (by omega) e ((x - 1) % L))).any (·.isEnd) = true) →
      False := by
    intro x hx1 hxW hneL ⟨h1, h2⟩
    have hxl : x ≤ L := of_decide_eq_true h1
    simp only [Option.any_some] at h2
    rw [Nat.mod_eq_of_lt (by omega : x - 1 < L)] at h2
    unfold expectedMeta at h2; simp [show x - 1 < progLen N - 1 by omega] at h2
  -- Helper: `isEnd` of `expectedMeta ((x - 1) % L)` holds iff `L ∣ x` (for `1 ≤ x < W`)
  have hisEnd_iff : ∀ x, 1 ≤ x → x < W →
      (expectedMeta M (by omega) e ((x - 1) % L)).isEnd = decide (x % L = 0) := by
    intro x hx1 _
    unfold expectedMeta
    have hlt : (x - 1) % L < L := Nat.mod_lt _ (by omega)
    have hiff : ((x - 1) % L = L - 1) ↔ (x % L = 0) := by
      have hx1' : x = (x - 1) + 1 := by omega
      constructor
      · intro h
        rw [hx1', Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < L by omega),
            show L - 1 + 1 = L by omega, Nat.mod_self]
      · intro h
        have h0 := Nat.div_add_mod x L
        rw [h, add_zero] at h0
        have hq : 1 ≤ x / L := by nlinarith
        have hx' : x - 1 = L * (x / L - 1) + (L - 1) := by
          have : L * (x / L) = L * (x / L - 1) + L := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hx', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases h : (x - 1) % L < progLen N - 1
    · have hne : x % L ≠ 0 := by intro h0; have := hiff.mpr h0; omega
      simp [h, hne]
    · have heq : (x - 1) % L = L - 1 := by omega
      simp [h, hiff.mp heq]
  -- Helper: `isStart` of `expectedMeta ((x - 1) % L)` holds iff `(x - 1) % L = 0`
  have hisStart_iff : ∀ x, 1 ≤ x → x < W →
      (expectedMeta M (by omega) e ((x - 1) % L)).isStart = decide ((x - 1) % L = 0) := by
    intro x _ _
    unfold expectedMeta
    have hlt : (x - 1) % L < L := Nat.mod_lt _ (by omega)
    by_cases h : (x - 1) % L < progLen N - 1
    · simp only [h, ↓reduceDIte]
      by_cases h0 : (x - 1) % L = 0 <;> simp [h0]
    · have hne : (x - 1) % L ≠ 0 := by omega
      simp [h, hne]
  -- Pass 1C-1: `.markStub` walks left `L - 2` steps from `W - 2` down to `(s - 1) * L`
  let tStub0 := tCopyPre + (2 * L + 1)
  have hstub_loop : ∀ d ≤ L - 2,
      S1Inv M hN e X s (tStub0 + d) (W - 2 - d) .markStub
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun _ => false) (fun x => decide (W - 1 - d ≤ x)) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by omega, by change W - 2 - 0 < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hcopy_done.2.2 x hx1 hxW
      change x < W at hxW
      have heq : decide (x = W - 1) = decide (W - 1 - 0 ≤ x) := by
        by_cases h : x = W - 1
        · simp [h]
        · simp [h, show ¬ (W - 1 ≤ x) by omega]
      simpa [heq] using hx
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hnot_end : (expectedMeta M (by omega) e ((W - 2 - d' - 1) % L)).isEnd = false := by
        rw [hisEnd_iff (W - 2 - d') (by omega) (by omega)]
        have hrem : (W - 2 - d') % L ≠ 0 := by
          have hW_eq : W - 2 - d' = L * (s - 1) + (L - 2 - d') := by
            have : (s - 1) * L = L * (s - 1) := mul_comm _ _
            omega
          rw [hW_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hrem]
      have hstep := s1_step_move M hN e hs hX hprev (Or.inl rfl)
        ⟨by simp; omega, by simp; change W - 2 - d' - 1 < W; omega,
         fun _ => by omega, fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isEnd) (some (expectedMeta M (by omega) e ((W - 2 - d' - 1) % L))) = false := by
            rw [Option.any_some, hnot_end]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, ↓reduceIte] at hstep
      refine ⟨by omega, by change W - 2 - (d' + 1) < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep.2.2 x hx1 hxW
      have hst_x : Function.update (fun y => decide (W - 1 - d' ≤ y)) (W - 2 - d') true x =
          decide (W - 1 - (d' + 1) ≤ x) := by
        by_cases h : x = W - 2 - d' <;> simp [h] <;> omega
      rw [hst_x] at hx
      simpa [show tStub0 + (d' + 1) = tStub0 + d' + 1 by omega,
             show W - 2 - (d' + 1) = W - 2 - d' - 1 by omega] using hx
  -- Step at `(s - 1) * L` (`isEnd = true`) switches to `.markLast`!
  have hstub_end := hstub_loop (L - 2) (le_refl _)
  have hW_sub : W - 2 - (L - 2) = (s - 1) * L := by omega
  have hW_sub1 : W - 1 - (L - 2) = (s - 1) * L + 1 := by omega
  have hlast_start : S1Inv M hN e X s (tStub0 + (L - 2) + 1) ((s - 1) * L - 1) .markLast
      (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
      (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
      (fun x => decide ((s - 1) * L ≤ x ∧ x ≤ (s - 1) * L))
      (fun x => decide ((s - 1) * L < x)) := by
    rw [hW_sub] at hstub_end
    have hisE : (expectedMeta M (by omega) e (((s - 1) * L - 1) % L)).isEnd = true := by
      rw [hisEnd_iff ((s - 1) * L) (by omega) (by omega)]
      simp [Nat.mul_mod_left]
    have hstep := s1_step_move M hN e hs hX hstub_end (Or.inl rfl)
      ⟨by simp; omega, by simp; change (s - 1) * L - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by
        dsimp only [s1Action]
        have hcond : Option.any (fun x => x.isEnd) (some (expectedMeta M (by omega) e (((s - 1) * L - 1) % L))) = true := by
          rw [Option.any_some, hisE]
        rw [hcond]; simp only [↓reduceIte]; rfl) hfc_full
    simp only [Function.update_eq_self, ↓reduceIte] at hstep
    refine ⟨by omega, by change (s - 1) * L - 1 < W; omega, ?_⟩
    intro x hx1 hxW
    have hx := hstep.2.2 x hx1 hxW
    have hlc_x : Function.update (fun _ : ℕ => false) ((s - 1) * L) true x =
        decide ((s - 1) * L ≤ x ∧ x ≤ (s - 1) * L) := by
      by_cases h : x = (s - 1) * L <;> simp [h] <;> omega
    have hst_x : decide (W - 1 - (L - 2) ≤ x) = decide ((s - 1) * L < x) := by
      rw [hW_sub1]; by_cases h : (s - 1) * L < x <;> simp [h] <;> omega
    dsimp only at hx
    rw [hlc_x, hst_x] at hx
    exact hx
  -- Pass 1C-2: `.markLast` walks left `L - 2` steps from `(s - 1) * L - 1` down to `(s - 2) * L + 1`
  let tLast0 := tStub0 + (L - 2) + 1
  have hlast_loop : ∀ d ≤ L - 2,
      S1Inv M hN e X s (tLast0 + d) ((s - 1) * L - 1 - d) .markLast
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun x => decide ((s - 1) * L - d ≤ x ∧ x ≤ (s - 1) * L))
        (fun x => decide ((s - 1) * L < x)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hlast_start
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hnotS : (expectedMeta M (by omega) e (((s - 1) * L - 1 - d' - 1) % L)).isStart = false := by
        rw [hisStart_iff ((s - 1) * L - 1 - d') (by omega) (by omega)]
        have hrem : ((s - 1) * L - 1 - d' - 1) % L ≠ 0 := by
          rw [show (s - 1) * L - 1 - d' - 1 = (s - 2) * L + (L - 2 - d') by omega,
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [hrem]
      have hstep := s1_step_move M hN e hs hX hprev (Or.inl rfl)
        ⟨by simp; omega, by simp; change (s - 1) * L - 1 - d' - 1 < W; omega,
         fun _ => by omega, fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isStart) (some (expectedMeta M (by omega) e (((s - 1) * L - 1 - d' - 1) % L))) = false := by
            rw [Option.any_some, hnotS]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, ↓reduceIte] at hstep
      refine ⟨by omega, by change (s - 1) * L - 1 - (d' + 1) < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep.2.2 x hx1 hxW
      have hlc_x : Function.update (fun y => decide ((s - 1) * L - d' ≤ y ∧ y ≤ (s - 1) * L))
          ((s - 1) * L - 1 - d') true x =
          decide ((s - 1) * L - (d' + 1) ≤ x ∧ x ≤ (s - 1) * L) := by
        by_cases h : x = (s - 1) * L - 1 - d'
        · subst h; simp only [Function.update_self, true_eq_decide_iff]; omega
        · rw [Function.update_of_ne h]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      rw [hlc_x] at hx
      simpa [show tLast0 + (d' + 1) = tLast0 + d' + 1 by omega,
             show (s - 1) * L - 1 - (d' + 1) = (s - 1) * L - 1 - d' - 1 by omega] using hx
  -- Step at `(s - 2) * L + 1` (`isStart = true`) leads to `.goCol1End` at cell `2`!
  have hlast_end := hlast_loop (L - 2) (le_refl _)
  have hpos_s2 : (s - 1) * L - 1 - (L - 2) = (s - 2) * L + 1 := by omega
  have hlc_s2 : ∀ x, Function.update
      (fun y => decide ((s - 1) * L - (L - 2) ≤ y ∧ y ≤ (s - 1) * L))
      ((s - 2) * L + 1) true x = decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L) := by
    have hLsub : (s - 1) * L - (L - 2) = (s - 2) * L + 2 := by rw [hW_split2]; omega
    intro x; rw [hLsub]
    by_cases h : x = (s - 2) * L + 1
    · subst h; simp only [Function.update_self, true_eq_decide_iff]; omega
    · rw [Function.update_of_ne h]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  have hreach_goCol1 : ∃ tG : ℕ, tG ≤ tLast0 + (L - 2) + 1 + (s - 2) * L ∧
      S1Inv M hN e X s tG 2 .goCol1End
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
        (fun x => decide ((s - 1) * L < x)) := by
    rw [hpos_s2] at hlast_end
    have hisS : (expectedMeta M (by omega) e (((s - 2) * L + 1 - 1) % L)).isStart = true := by
      rw [hisStart_iff ((s - 2) * L + 1) (by omega) (by omega)]
      simp [Nat.mul_mod_left]
    by_cases hs2 : s = 2
    · have hpos1 : (s - 2) * L + 1 = 1 := by simp [hs2]
      have hstep := s1_step_move M hN e hs hX hlast_end (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change (s - 2) * L + 1 + 1 < W; omega,
         fun h => by simp at h, fun _ => by change (s - 2) * L + 1 + 1 < W; omega⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isStart) (some (expectedMeta M (by omega) e (((s - 2) * L + 1 - 1) % L))) = true := by
            rw [Option.any_some, hisS]
          have hleft1 : (((s - 2) * L + 1) == 1) = true := by rw [hpos1]; rfl
          rw [hcond, hleft1]; simp only [↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep
      refine ⟨tLast0 + (L - 2) + 1, by omega, by omega, by change 2 < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep.2.2 x hx1 hxW
      rw [hlc_s2 x, hpos1] at hx
      exact hx
    · have hs3 : 1 ≤ s - 2 := by omega
      have hs2L_ge : L ≤ (s - 2) * L := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ (s - 2) * L := Nat.mul_le_mul_right L hs3
      have hne1 : ((s - 2) * L + 1 == 1) = false := beq_false_of_ne (by omega)
      have hstep := s1_step_move M hN e hs hX hlast_end (Or.inl rfl)
        ⟨by simp; omega, by simp; change (s - 2) * L + 1 - 1 < W; omega,
         fun _ => by omega, fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isStart) (some (expectedMeta M (by omega) e (((s - 2) * L + 1 - 1) % L))) = true := by
            rw [Option.any_some, hisS]
          rw [hcond, hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, ↓reduceIte] at hstep
      have hgoH0 : S1Inv M hN e X s (tLast0 + (L - 2) + 1) ((s - 2) * L) .goHomeL
          (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
          (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
          (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
          (fun x => decide ((s - 1) * L < x)) := by
        refine ⟨by omega, by change (s - 2) * L < W; omega, ?_⟩
        intro x hx1 hxW
        have hx := hstep.2.2 x hx1 hxW
        rw [hlc_s2 x] at hx
        exact hx
      have hhome_walk : ∀ d ≤ (s - 2) * L - 1,
          S1Inv M hN e X s (tLast0 + (L - 2) + 1 + d) ((s - 2) * L - d) .goHomeL
            (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
            (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
            (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
            (fun x => decide ((s - 1) * L < x)) := by
        intro d
        induction d with
        | zero => intro _; simpa using hgoH0
        | succ d' ih =>
          intro hd
          have hprev := ih (by omega)
          have hne1' : ((s - 2) * L - d' == 1) = false := beq_false_of_ne (by omega)
          have hst' := s1_step_move M hN e hs hX hprev (Or.inl rfl)
            ⟨by simp; omega, by simp; change (s - 2) * L - d' - 1 < W; omega,
             fun _ => by omega, fun h => by simp at h⟩
            (by dsimp only [s1Action]; rw [hne1']; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
          simp only [Function.update_eq_self, ↓reduceIte] at hst'
          simpa [show tLast0 + (L - 2) + 1 + (d' + 1) = tLast0 + (L - 2) + 1 + d' + 1 by omega,
                 show (s - 2) * L - (d' + 1) = (s - 2) * L - d' - 1 by omega] using hst'
      have hat1 := hhome_walk ((s - 2) * L - 1) (le_refl _)
      rw [show (s - 2) * L - ((s - 2) * L - 1) = 1 by omega] at hat1
      have hturn := s1_step_move M hN e hs hX hat1 (Or.inr rfl)
        ⟨by simp, by simp; change 2 < W; omega, fun h => by simp at h, fun _ => by change 2 < W; omega⟩
        (by dsimp only [s1Action]; simp only [beq_self_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hturn
      refine ⟨tLast0 + (L - 2) + 1 + ((s - 2) * L - 1) + 1, by omega, ?_⟩
      simpa using hturn
  -- Pass 1C-3: `.goCol1End` walks right `L - 2` steps from `2` to `L`, then `s1_step_finish`!
  obtain ⟨tG, htG_le, hgoG⟩ := hreach_goCol1
  have hcol1_walk : ∀ d ≤ L - 2,
      S1Inv M hN e X s (tG + d) (2 + d) .goCol1End
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
        (fun x => decide ((s - 1) * L < x)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hgoG
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hnotE : (expectedMeta M (by omega) e ((2 + d' - 1) % L)).isEnd = false := by
        rw [hisEnd_iff (2 + d') (by omega) (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]; simp
      have hst' := s1_step_move M hN e hs hX hprev (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change 2 + d' + 1 < W; omega,
         fun h => by simp at h, fun _ => by change 2 + d' + 1 < W; omega⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isEnd) (some (expectedMeta M (by omega) e ((2 + d' - 1) % L))) = false := by
            rw [Option.any_some, hnotE]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hst'
      simpa [show tG + (d' + 1) = tG + d' + 1 by omega,
             show 2 + (d' + 1) = 2 + d' + 1 by omega] using hst'
  have hatL := hcol1_walk (L - 2) (le_refl _)
  rw [show 2 + (L - 2) = L by omega] at hatL
  have hfin := s1_step_finish M hN e hs hX hatL
    (by simp [hL_def])
    (by simp [hL_def])
    (by
      have hnot : ¬ ((s - 1) * L < L) := by
        have : L ≤ (s - 1) * L := by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (s - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
      simp only [decide_eq_false_iff_not]; rw [← hL_def]; exact hnot) hfc_full
  refine ⟨tG + (L - 2) + 1, ?_, hfin⟩
  have h1 : kLast ≤ L * s := by dsimp [kLast]; omega
  have h2 : (kLast - 1) * (2 * L + 1) ≤ (L * s) * (2 * L + 1) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (s - 2) * L ≤ L * s := by omega
  have h5 : 8 * L ≤ 4 * L * s := by nlinarith
  have h7 : (L * s) * (2 * L + 1) + L * s + 4 * L * s = (2 * L ^ 2 + 6 * L) * s := by ring
  dsimp [tLast0, tStub0, tCopyPre] at htG_le
  omega

/-! ### Stage 2 Verification of `univMedium` (`X`-Distribution & `goSimL`) -/

/-- Frozen Stage 1 cell state on `[1, L * s - 1]` for all ticks `t ≥ T₁`. -/
private def s1Fixed (s x : ℕ) : S1State :=
  let L := progLen N
  let W := L * s
  ⟨x == 1, x == W - 1, none,
   some (expectedMeta M (by omega) e ((x - 1) % L)),
   decide (x ≤ W - 1 - L),
   decide (x ≤ L),
   decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L),
   decide ((s - 1) * L < x)⟩

private lemma expectedMeta_isEnd_iff {x : ℕ} (hx1 : 1 ≤ x) :
    (expectedMeta M (by omega) e ((x - 1) % progLen N)).isEnd = decide (x % progLen N = 0) := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  unfold expectedMeta
  have hlt : (x - 1) % progLen N < progLen N := Nat.mod_lt _ (by omega)
  have hiff : ((x - 1) % progLen N = progLen N - 1) ↔ (x % progLen N = 0) := by
    have hx1' : x = (x - 1) + 1 := by omega
    constructor
    · intro h
      rw [hx1', Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < progLen N by omega),
          show progLen N - 1 + 1 = progLen N by omega, Nat.mod_self]
    · intro h
      have h0 := Nat.div_add_mod x (progLen N)
      rw [h, add_zero] at h0
      have hq : 1 ≤ x / progLen N := by nlinarith
      have hx' : x - 1 = progLen N * (x / progLen N - 1) + (progLen N - 1) := by
        have : progLen N * (x / progLen N) = progLen N * (x / progLen N - 1) + progLen N := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [hx', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases h : (x - 1) % progLen N < progLen N - 1
  · have hne : x % progLen N ≠ 0 := by intro h0; have := hiff.mpr h0; omega
    simp only [h, ↓reduceDIte]; exact (decide_eq_false hne).symm
  · have heq : (x - 1) % progLen N = progLen N - 1 := by omega
    simp only [h, ↓reduceDIte]; exact (decide_eq_true (hiff.mp heq)).symm

private lemma expectedMeta_isStart_iff {x : ℕ} :
    (expectedMeta M (by omega) e ((x - 1) % progLen N)).isStart = decide ((x - 1) % progLen N = 0) := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  unfold expectedMeta
  have hlt : (x - 1) % progLen N < progLen N := Nat.mod_lt _ (by omega)
  by_cases h : (x - 1) % progLen N < progLen N - 1
  · simp only [h, ↓reduceDIte]
    by_cases h0 : (x - 1) % progLen N = 0 <;> simp [h0]
  · have hne : (x - 1) % progLen N ≠ 0 := by omega
    simp only [h, ↓reduceDIte]; exact (decide_eq_false hne).symm

/-- Once `s1` is frozen to `s1Fixed`, `stepS1` always returns `(s1Fixed s x, false)`. -/
private lemma stepS1_frozen {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x)
    (τ x : ℕ) (hx1 : 1 ≤ x) (hxW : x < progLen N * s) :
    let prog := encodeProg M (by omega) e
    let W := progLen N * s
    let η := univMedium.compTraj (prog ++ X) W
    (η (x : ℤ) (T₁ + τ)).s1 = s1Fixed M hN e s x ∧
    stepS1 (η ((x : ℤ) - 1) (T₁ + τ)) (η (x : ℤ) (T₁ + τ)) (η ((x : ℤ) + 1) (T₁ + τ)) =
      (s1Fixed M hN e s x, false) := by
  intro prog W η
  have hfrz : ∀ τ' y, 1 ≤ y → y < W → (η (y : ℤ) (T₁ + τ')).s1 = s1Fixed M hN e s y := by
    intro τ' y hy1 hyW
    have h := univ_s1_frozen M hN e hs hX T₁ (fun z hz1 hzW => by
      dsimp only; rw [hS1 z hz1 hzW]; exact ⟨rfl, rfl, rfl⟩) τ' y hy1 hyW
    rw [h, hS1 y hy1 hyW]
  have hCx := hfrz τ x hx1 hxW
  refine ⟨hCx, ?_⟩
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hW2 : 2 ≤ W := by change 2 ≤ progLen N * s; nlinarith
  have hLeq : ((η ((x : ℤ) - 1) (T₁ + τ)).inp == .hash) = (x == 1) := by
    by_cases h1 : x = 1
    · subst h1; rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega,
        show η 0 (T₁ + τ) = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hne : (η ((x : ℤ) - 1) (T₁ + τ)).inp ≠ .hash := by
        rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]
        exact (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T₁ + τ)).2
      simp [h1, hne]
  have hReq : ((η ((x : ℤ) + 1) (T₁ + τ)).inp == .hash) = (x == progLen N * s - 1) := by
    by_cases hr : x = progLen N * s - 1
    · subst hr; rw [show ((progLen N * s - 1 : ℕ) : ℤ) + 1 = ((progLen N * s : ℕ) : ℤ) by omega,
        show η ((progLen N * s : ℕ) : ℤ) (T₁ + τ) = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hne : (η ((x : ℤ) + 1) (T₁ + τ)).inp ≠ .hash := by
        rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by omega]
        exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T₁ + τ)).2
      simp [hr, hne]
  have hLhd : (η ((x : ℤ) - 1) (T₁ + τ)).inp = .hash ∨ (η ((x : ℤ) - 1) (T₁ + τ)).s1.head = none := by
    by_cases h1 : x = 1
    · left; subst h1; rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega,
        show η 0 (T₁ + τ) = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]; rfl
    · right; rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega, hfrz τ (x - 1) (by omega) (by omega)]; rfl
  have hRhd : (η ((x : ℤ) + 1) (T₁ + τ)).inp = .hash ∨ (η ((x : ℤ) + 1) (T₁ + τ)).s1.head = none := by
    by_cases hr : x + 1 = W
    · left; rw [show (x : ℤ) + 1 = (W : ℤ) by omega,
        show η (W : ℤ) (T₁ + τ) = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]; rfl
    · right; rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by omega, hfrz τ (x + 1) (by omega) (by omega)]; rfl
  dsimp only [stepS1]
  rw [hCx, hLeq, hReq]
  have hnot_sp : ¬ ((!(s1Fixed M hN e s x).isLeftEdge) = true ∧ (η ((x : ℤ) - 1) (T₁ + τ)).inp = .hash) := by
    intro ⟨h1, h2⟩
    have : (x == 1) = true := by rw [← hLeq]; simp [h2]
    simp [s1Fixed, this] at h1
  simp only [hnot_sp, ↓reduceIte]
  have hfL : (if (η ((x : ℤ) - 1) (T₁ + τ)).inp = .hash then none
      else match (η ((x : ℤ) - 1) (T₁ + τ)).s1.head with
      | some h => match (s1Action (η ((x : ℤ) - 1) (T₁ + τ)).inp (η ((x : ℤ) - 1) (T₁ + τ)).s1 h).2.1 with
        | some (h', .right) => some h' | _ => none
      | none => none) = none := by rcases hLhd with h | h <;> simp [h]
  have hfR : (if (η ((x : ℤ) + 1) (T₁ + τ)).inp = .hash then none
      else match (η ((x : ℤ) + 1) (T₁ + τ)).s1.head with
      | some h => match (s1Action (η ((x : ℤ) + 1) (T₁ + τ)).inp (η ((x : ℤ) + 1) (T₁ + τ)).s1 h).2.1 with
        | some (h', .left) => some h' | _ => none
      | none => none) = none := by rcases hRhd with h | h <;> simp [h]
  rw [hfL, hfR]
  simp [s1Fixed, Bool.or_self]

/-- Helper: `s2` recurrence step for `x ∈ [1, W - 1]` after Stage 1 (`T₁ + τ → T₁ + τ + 1`). -/
private lemma univ_s2_step {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x)
    (τ x : ℕ) (hx1 : 1 ≤ x) (hxW : x < progLen N * s) :
    let prog := encodeProg M (by omega) e
    let W := progLen N * s
    let η := univMedium.compTraj (prog ++ X) W
    (η (x : ℤ) (T₁ + (τ + 1))).s2 =
      stepS2 (η ((x : ℤ) - 1) (T₁ + τ)) (η (x : ℤ) (T₁ + τ)) (η ((x : ℤ) + 1) (T₁ + τ)) false := by
  intro prog W η
  have hstep : η (x : ℤ) ((T₁ + τ) + 1) =
      univTr (η ((x : ℤ) - 1) (T₁ + τ), η (x : ℤ) (T₁ + τ), η ((x : ℤ) + 1) (T₁ + τ)) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) (T₁ + τ)
  rw [show T₁ + (τ + 1) = (T₁ + τ) + 1 by omega, hstep]
  have hxin : (η (x : ℤ) (T₁ + τ)).inp ≠ .hash := (univ_inp_at M hN e hs hX x hx1 hxW (T₁ + τ)).2
  have hs1 : stepS1 (η ((x : ℤ) - 1) (T₁ + τ)) (η (x : ℤ) (T₁ + τ)) (η ((x : ℤ) + 1) (T₁ + τ)) =
      (s1Fixed M hN e s x, false) := (stepS1_frozen M hN e hs hX hS1 τ x hx1 hxW).2
  dsimp only [univTr]
  simp only [hxin, ↓reduceIte, hs1]

/-- Stage 2A: exact closed-form trajectory of `wakeX` for all `τ : ℕ`. -/
private theorem univ_s2_wakeX {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x)
    (hW0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2.wakeX = (x == progLen N)) :
    ∀ τ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ)).s2.wakeX =
        decide (x = progLen N + τ) := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  intro τ
  induction τ with
  | zero =>
    intro x hx1 hxW
    rw [add_zero, add_zero, hW0 x hx1 hxW]
    apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
  | succ τ' ih =>
    intro x hx1 hxW
    have hstep := univ_s2_step M hN e hs hX hS1 τ' x hx1 hxW
    dsimp only at hstep
    rw [hstep]
    dsimp only [stepS2]
    simp only [Bool.false_or]
    by_cases h1 : x = 1
    · subst h1
      rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega,
          univMedium.compTraj_wall_left]
      simp [univMedium, ComputingMedium.hashCell, show 1 ≠ progLen N + (τ' + 1) by omega]
    · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      have hne := (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T₁ + τ')).2
      have hne' : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x - 1 : ℕ) : ℤ) (T₁ + τ')).inp != .hash) = true := by
        simp [hne]
      have hprev := ih (x - 1) (by omega) (by omega)
      rw [hne', Bool.true_and, hprev]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

/-- Stage 2B: exact closed-form trajectory of `lane1` for all `τ : ℕ`. -/
private theorem univ_s2_lane1 {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x)
    (hW0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2.wakeX = (x == progLen N))
    (hL1_0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2.lane1 = none) :
    ∀ τ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ)).s2.lane1 =
        if progLen N ≤ x ∧ x ≤ progLen N + τ ∧ progLen N + 2 ≤ x + τ ∧
           (x + τ - progLen N) % 2 = 0 ∧ (x + τ - progLen N) / 2 < progLen N * s - progLen N
        then some ((encodeProg M (by omega) e ++ X).getD (progLen N + (x + τ - progLen N) / 2 - 1) .star)
        else none := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hW_ge : 2 * progLen N ≤ progLen N * s := by nlinarith
  intro τ
  induction τ with
  | zero =>
    intro x hx1 hxW
    rw [add_zero, hL1_0 x hx1 hxW]
    have hnot : ¬ (progLen N ≤ x ∧ x ≤ progLen N + 0 ∧ progLen N + 2 ≤ x + 0 ∧
        (x + 0 - progLen N) % 2 = 0 ∧ (x + 0 - progLen N) / 2 < progLen N * s - progLen N) := by omega
    simp only [hnot, ↓reduceIte]
  | succ τ' ih =>
    intro x hx1 hxW
    have hstep := univ_s2_step M hN e hs hX hS1 τ' x hx1 hxW
    dsimp only at hstep
    rw [hstep]
    dsimp only [stepS2]
    have hwakeL : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ')).inp != .hash &&
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ')).s2.wakeX) =
        decide (x = progLen N + τ' + 1) := by
      by_cases h1 : x = 1
      · subst h1
        rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega, univMedium.compTraj_wall_left]
        simp only [univMedium, ComputingMedium.hashCell, bne_self_eq_false, Bool.false_and]
        exact (decide_eq_false (show 1 ≠ progLen N + τ' + 1 by omega)).symm
      · rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]
        have hne := (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T₁ + τ')).2
        have hne' : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x - 1 : ℕ) : ℤ) (T₁ + τ')).inp != .hash) = true := by
          simp [hne]
        have hw := univ_s2_wakeX M hN e hs hX hS1 hW0 τ' (x - 1) (by omega) (by omega)
        rw [hne', Bool.true_and, hw]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    rw [hwakeL]
    by_cases hxeq : x = progLen N + τ' + 1
    · subst hxeq
      simp only [decide_true, ↓reduceIte]
      have hxin := (univ_inp_at M hN e hs hX (progLen N + τ' + 1) (by omega) (by omega) (T₁ + τ')).1
      have hcond : progLen N ≤ progLen N + τ' + 1 ∧ progLen N + τ' + 1 ≤ progLen N + (τ' + 1) ∧
          progLen N + 2 ≤ progLen N + τ' + 1 + (τ' + 1) ∧
          (progLen N + τ' + 1 + (τ' + 1) - progLen N) % 2 = 0 ∧
          (progLen N + τ' + 1 + (τ' + 1) - progLen N) / 2 < progLen N * s - progLen N := by
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [show progLen N + τ' + 1 + (τ' + 1) - progLen N = 2 * (τ' + 1) by omega]; simp
        · rw [show progLen N + τ' + 1 + (τ' + 1) - progLen N = 2 * (τ' + 1) by omega]; omega
      simp only [hcond, and_self, ↓reduceIte]
      rw [hxin, show progLen N + τ' + 1 + (τ' + 1) - progLen N = 2 * (τ' + 1) by omega,
          show progLen N + (2 * (τ' + 1)) / 2 - 1 = progLen N + τ' + 1 - 1 by omega]
    · simp only [hxeq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hs1x := (stepS1_frozen M hN e hs hX hS1 τ' x hx1 hxW).1
      rw [hs1x]
      have hcol_cond : ((s1Fixed M hN e s x).isFirstCol && (s1Fixed M hN e s x).pmeta.any (·.isEnd) ||
          !(s1Fixed M hN e s x).isFirstCol) = decide (progLen N ≤ x) := by
        dsimp only [s1Fixed]
        rw [Option.any_some, expectedMeta_isEnd_iff M hN e hx1]
        by_cases hxl : x ≤ progLen N
        · by_cases hxe : x = progLen N
          · subst hxe; simp
          · have hmod : x % progLen N ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hxl, hmod, show ¬ (progLen N ≤ x) by omega]
        · simp [hxl, show progLen N ≤ x by omega]
      rw [hcol_cond]
      by_cases hLx : progLen N ≤ x
      · simp only [hLx, decide_true, ↓reduceIte]
        by_cases hxr : x + 1 = progLen N * s
        · rw [show (x : ℤ) + 1 = ((progLen N * s : ℕ) : ℤ) by omega, univMedium.compTraj_wall_right]
          simp only [univMedium, ComputingMedium.hashCell, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ (x ≤ progLen N + (τ' + 1) ∧ progLen N + 2 ≤ x + (τ' + 1) ∧
              (x + (τ' + 1) - progLen N) % 2 = 0 ∧ (x + (τ' + 1) - progLen N) / 2 < progLen N * s - progLen N) := by
            intro ⟨_, _, _, _⟩; omega
          simp only [true_and, hnot, ↓reduceIte]
        · rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by omega]
          have hneR := (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T₁ + τ')).2
          simp only [bne_iff_ne, ne_eq, hneR, not_false_eq_true, decide_true, ↓reduceIte]
          rw [ih (x + 1) (by omega) (by omega)]
          have hsum : x + 1 + τ' = x + (τ' + 1) := by omega
          have hiff : (progLen N ≤ x + 1 ∧ x + 1 ≤ progLen N + τ' ∧ progLen N + 2 ≤ x + 1 + τ' ∧
              (x + 1 + τ' - progLen N) % 2 = 0 ∧ (x + 1 + τ' - progLen N) / 2 < progLen N * s - progLen N) ↔
              (x ≤ progLen N + (τ' + 1) ∧ progLen N + 2 ≤ x + (τ' + 1) ∧
              (x + (τ' + 1) - progLen N) % 2 = 0 ∧ (x + (τ' + 1) - progLen N) / 2 < progLen N * s - progLen N) := by
            constructor
            · intro ⟨_, b, c, d, f⟩; exact ⟨by omega, by omega, by omega, by omega⟩
            · intro ⟨b, c, d, f⟩; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
          by_cases hc : x ≤ progLen N + (τ' + 1) ∧ progLen N + 2 ≤ x + (τ' + 1) ∧
              (x + (τ' + 1) - progLen N) % 2 = 0 ∧ (x + (τ' + 1) - progLen N) / 2 < progLen N * s - progLen N
          · have hc' := hiff.mpr hc
            simp only [true_and, hc, hc', and_self, ↓reduceIte, hsum]
          · have hc' := mt hiff.mp hc
            simp only [true_and, hc, hc', ↓reduceIte]
      · simp only [hLx, decide_false, Bool.false_eq_true, false_and, ↓reduceIte]

set_option maxHeartbeats 600000 in
/-- Stage 2C: exact closed-form trajectory of `cellX` and `lane2` for all `τ : ℕ`. -/
private theorem univ_s2_lane2_cellX {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x)
    (hS2_0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2 =
        ⟨x == progLen N, none, none, none, none, none⟩) :
    ∀ τ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ)
      c.s2.cellX =
        (if x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧ 2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ
         then some (X.getD (x / progLen N - 1) .star) else none) ∧
      c.s2.lane2 =
        (if progLen N ≤ x ∧ x + 5 ≤ progLen N + τ ∧ (τ + progLen N - x - 1) % 2 = 0 ∧
            (τ + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
            x < ((τ + progLen N - x - 1) / 2) * progLen N
         then some ((encodeProg M (by omega) e ++ X).getD (progLen N + (τ + progLen N - x - 1) / 2 - 1) .star)
         else none) := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hprog_len : (encodeProg M (by omega) e).length = progLen N := encodeProg_length M (by omega) e
  have hget_X : ∀ k, 1 ≤ k →
      (encodeProg M (by omega) e ++ X).getD (progLen N + k - 1) .star = X.getD (k - 1) .star := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hprog_len, show progLen N + k - 1 - progLen N = k - 1 by omega]
  have hW0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2.wakeX = (x == progLen N) :=
    fun x hx1 hxW => by rw [hS2_0 x hx1 hxW]
  have hL1_0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2.lane1 = none :=
    fun x hx1 hxW => by rw [hS2_0 x hx1 hxW]
  have hW_sub : 1 < progLen N * s - progLen N := by
    have : 2 * progLen N ≤ progLen N * s := by nlinarith
    omega
  have hsm1_lt : s - 1 < progLen N * s - progLen N := by
    have h1 : progLen N * s - progLen N = (s - 1) * progLen N := by
      rw [mul_comm (progLen N) s, Nat.sub_mul, one_mul]
    rw [h1]
    have : (s - 1) * 1 < (s - 1) * progLen N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  intro τ
  induction τ with
  | zero =>
    intro x hx1 hxW
    dsimp only
    rw [add_zero, hS2_0 x hx1 hxW]
    have h1 : ¬ (x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
        2 * (x / progLen N) + 1 + (x - progLen N) ≤ 0) := by omega
    have h2 : ¬ (progLen N ≤ x ∧ x + 5 ≤ progLen N + 0 ∧ (0 + progLen N - x - 1) % 2 = 0 ∧
        (0 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
        x < ((0 + progLen N - x - 1) / 2) * progLen N) := by omega
    simp only [h1, h2, ↓reduceIte, and_self]
  | succ τ' ih =>
    intro x hx1 hxW
    dsimp only
    have hstep := univ_s2_step M hN e hs hX hS1 τ' x hx1 hxW
    dsimp only at hstep
    rw [hstep]
    have hs1x := (stepS1_frozen M hN e hs hX hS1 τ' x hx1 hxW).1
    have hCx := ih x hx1 hxW
    dsimp only at hCx
    have hL1x := univ_s2_lane1 M hN e hs hX hS1 hW0 hL1_0 τ' x hx1 hxW
    have hisEnd : (s1Fixed M hN e s x).pmeta.any (·.isEnd) = decide (x % progLen N = 0) := by
      dsimp only [s1Fixed]; rw [Option.any_some]; exact expectedMeta_isEnd_iff M hN e hx1
    have hisCol1End : ((s1Fixed M hN e s x).isFirstCol && (s1Fixed M hN e s x).pmeta.any (·.isEnd)) =
        decide (x = progLen N) := by
      rw [hisEnd]; dsimp only [s1Fixed]
      by_cases hxL : x = progLen N
      · subst hxL; simp
      · by_cases hle : x ≤ progLen N
        · have hmod : x % progLen N ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [hle, hmod, hxL]
        · simp [hle, hxL]
    have hisColEnd : ((s1Fixed M hN e s x).pmeta.any (·.isEnd) && !(s1Fixed M hN e s x).isStub) =
        decide (x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N) := by
      rw [hisEnd]; dsimp only [s1Fixed]
      by_cases h1 : x % progLen N = 0 <;> by_cases h2 : x ≤ (s - 1) * progLen N <;>
        simp [h1, h2, show (s - 1) * progLen N < x ↔ ¬ (x ≤ (s - 1) * progLen N) by omega]
    -- Part 1: `cellX'`
    constructor
    · dsimp only [stepS2]
      rw [hs1x, hisCol1End, hisColEnd]
      by_cases hprev_some : x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
          2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ'
      · have hCeq : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.cellX =
            some (X.getD (x / progLen N - 1) .star) := by
          rw [hCx.1]; simp only [hprev_some, and_self, ↓reduceIte]
        rw [hCeq]
        have hnow : x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
            2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ' + 1 :=
          ⟨hprev_some.1, hprev_some.2.1, by omega⟩
        simp only [Option.isSome_some, hnow, and_self, ↓reduceIte]
      · have hCeq : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.cellX = none := by
          rw [hCx.1]; simp only [hprev_some, ↓reduceIte]
        rw [hCeq]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        by_cases hxL : x = progLen N
        · subst hxL
          simp only [decide_true, ↓reduceIte, hL1x]
          by_cases htau : τ' = 2
          · subst htau
            have hcondL1 : progLen N ≤ progLen N ∧ progLen N ≤ progLen N + 2 ∧
                progLen N + 2 ≤ progLen N + 2 ∧ (progLen N + 2 - progLen N) % 2 = 0 ∧
                (progLen N + 2 - progLen N) / 2 < progLen N * s - progLen N := by
              refine ⟨le_refl _, by omega, by omega, ?_, ?_⟩
              · rw [show progLen N + 2 - progLen N = 2 by omega]
              · rw [show progLen N + 2 - progLen N = 2 by omega]; omega
            have hcondCX : progLen N % progLen N = 0 ∧ progLen N ≤ (s - 1) * progLen N ∧
                2 * (progLen N / progLen N) + 1 + (progLen N - progLen N) ≤ 2 + 1 := by
              refine ⟨Nat.mod_self _, ?_, by simp [Nat.div_self (show 0 < progLen N by omega)]⟩
              calc progLen N = 1 * progLen N := (one_mul _).symm
                _ ≤ (s - 1) * progLen N := Nat.mul_le_mul_right _ (by omega)
            simp only [hcondL1, hcondCX, and_self, ↓reduceIte]
            rw [show progLen N + 2 - progLen N = 2 by omega, show (2 : ℕ) / 2 = 1 by rfl,
                show progLen N / progLen N = 1 by exact Nat.div_self (by omega), hget_X 1 (le_refl _)]
          · have htau_lt : τ' < 2 := by
              by_contra hge
              have : progLen N % progLen N = 0 ∧ progLen N ≤ (s - 1) * progLen N ∧
                  2 * (progLen N / progLen N) + 1 + (progLen N - progLen N) ≤ τ' := by
                refine ⟨Nat.mod_self _, ?_, ?_⟩
                · calc progLen N = 1 * progLen N := (one_mul _).symm
                    _ ≤ (s - 1) * progLen N := Nat.mul_le_mul_right _ (by omega)
                · rw [Nat.div_self (by omega)]; omega
              exact hprev_some this
            have hnotL1 : ¬ (progLen N ≤ progLen N ∧ progLen N ≤ progLen N + τ' ∧
                progLen N + 2 ≤ progLen N + τ' ∧ (progLen N + τ' - progLen N) % 2 = 0 ∧
                (progLen N + τ' - progLen N) / 2 < progLen N * s - progLen N) := by omega
            have hnotCX : ¬ (progLen N % progLen N = 0 ∧ progLen N ≤ (s - 1) * progLen N ∧
                2 * (progLen N / progLen N) + 1 + (progLen N - progLen N) ≤ τ' + 1) := by
              rw [Nat.div_self (by omega)]; omega
            simp only [hnotL1, hnotCX, ↓reduceIte]
        · simp only [hxL, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hmod : x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N
          · have hx_ge_2L : 2 * progLen N ≤ x := by
              have hdm := Nat.div_add_mod x (progLen N); rw [hmod.1, add_zero] at hdm
              have hq : 2 ≤ x / progLen N := by
                by_contra hlt; have : x / progLen N = 0 ∨ x / progLen N = 1 := by omega
                rcases this with h0 | h1
                · rw [h0] at hdm; omega
                · rw [h1] at hdm; omega
              nlinarith
            have hq_le : x / progLen N ≤ s - 1 := by
              have hdm := Nat.div_add_mod x (progLen N); rw [hmod.1, add_zero] at hdm
              by_contra hgt; push Not at hgt
              have hq1 : s ≤ x / progLen N := by omega
              have h1 : s * progLen N ≤ progLen N * (x / progLen N) := by
                rw [mul_comm (progLen N)]; exact Nat.mul_le_mul_right _ hq1
              have h2 : (s - 1) * progLen N < s * progLen N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
            rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]
            have hneL : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x - 1 : ℕ) : ℤ) (T₁ + τ')).inp != .hash) = true := by
              simp [(univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T₁ + τ')).2]
            simp only [hmod, and_self, decide_true, hneL, Bool.and_self, ↓reduceIte]
            have hL2prev := (ih (x - 1) (by omega) (by omega)).2
            rw [hL2prev]
            have hq_mul : (x / progLen N) * progLen N = x := by
              have := Nat.div_add_mod x (progLen N); rw [hmod.1, add_zero] at this; linarith
            have hq2 : 2 ≤ x / progLen N := by nlinarith
            by_cases hhit : τ' + 1 = 2 * (x / progLen N) + 1 + (x - progLen N)
            · have hdiff : τ' + progLen N - (x - 1) - 1 = 2 * (x / progLen N) := by omega
              have hcond2 : progLen N ≤ x - 1 ∧ x - 1 + 5 ≤ progLen N + τ' ∧
                  (τ' + progLen N - (x - 1) - 1) % 2 = 0 ∧
                  (τ' + progLen N - (x - 1) - 1) / 2 < progLen N * s - progLen N ∧
                  x - 1 < ((τ' + progLen N - (x - 1) - 1) / 2) * progLen N := by
                rw [hdiff]
                refine ⟨by omega, by omega, by simp, ?_, ?_⟩
                · rw [show (2 * (x / progLen N)) / 2 = x / progLen N by omega]
                  have hWsub : progLen N * s - progLen N = (s - 1) * progLen N := by
                    rw [mul_comm (progLen N) s, Nat.sub_mul, one_mul]
                  have : s - 1 < (s - 1) * progLen N := by nlinarith
                  omega
                · rw [show (2 * (x / progLen N)) / 2 = x / progLen N by omega, hq_mul]; omega
              have hcondC : 2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ' + 1 := by omega
              simp only [hcond2, hcondC, and_true, true_and, ↓reduceIte]
              rw [hdiff, show (2 * (x / progLen N)) / 2 = x / progLen N by omega, hget_X (x / progLen N) (by nlinarith)]
            · have htau_lt : τ' + 1 < 2 * (x / progLen N) + 1 + (x - progLen N) := by omega
              have hnot2 : ¬ (progLen N ≤ x - 1 ∧ x - 1 + 5 ≤ progLen N + τ' ∧
                  (τ' + progLen N - (x - 1) - 1) % 2 = 0 ∧
                  (τ' + progLen N - (x - 1) - 1) / 2 < progLen N * s - progLen N ∧
                  x - 1 < ((τ' + progLen N - (x - 1) - 1) / 2) * progLen N) := by
                intro ⟨_, _, _, _, hlt⟩
                have hk_lt : (τ' + progLen N - (x - 1) - 1) / 2 < x / progLen N := by omega
                have hk_mul : ((τ' + progLen N - (x - 1) - 1) / 2) * progLen N + progLen N ≤ (x / progLen N) * progLen N := by
                  have : (τ' + progLen N - (x - 1) - 1) / 2 + 1 ≤ x / progLen N := hk_lt
                  have := Nat.mul_le_mul_right (progLen N) this
                  linarith
                omega
              have hnotC : ¬ (2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ' + 1) := by omega
              simp only [hnot2, hnotC, true_and, ↓reduceIte]
          · have hnotC : ¬ (x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
                2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ' + 1) :=
              fun h => hmod ⟨h.1, h.2.1⟩
            simp only [hmod, hnotC, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    -- Part 2: `lane2'`
    · dsimp only [stepS2]
      rw [hs1x, hisCol1End, hisColEnd]
      by_cases hxL : x = progLen N
      · subst hxL
        simp only [decide_true, ↓reduceIte, hCx.1, hL1x]
        by_cases hcx : progLen N % progLen N = 0 ∧ progLen N ≤ (s - 1) * progLen N ∧
            2 * (progLen N / progLen N) + 1 + (progLen N - progLen N) ≤ τ'
        · have htau3 : 3 ≤ τ' := by rw [Nat.div_self (by omega)] at hcx; omega
          simp only [hcx, and_self, ↓reduceIte, Option.isSome_some]
          have hiff : (progLen N ≤ progLen N ∧ progLen N ≤ progLen N + τ' ∧ progLen N + 2 ≤ progLen N + τ' ∧
              (progLen N + τ' - progLen N) % 2 = 0 ∧ (progLen N + τ' - progLen N) / 2 < progLen N * s - progLen N) ↔
              (progLen N ≤ progLen N ∧ progLen N + 5 ≤ progLen N + (τ' + 1) ∧
               (τ' + 1 + progLen N - progLen N - 1) % 2 = 0 ∧
               (τ' + 1 + progLen N - progLen N - 1) / 2 < progLen N * s - progLen N ∧
               progLen N < ((τ' + 1 + progLen N - progLen N - 1) / 2) * progLen N) := by
            have h1 : progLen N + τ' - progLen N = τ' := by omega
            have h2 : τ' + 1 + progLen N - progLen N - 1 = τ' := by omega
            rw [h1, h2]
            constructor
            · intro ⟨_, _, _, hev, hlt⟩
              have hk2 : 2 ≤ τ' / 2 := by omega
              refine ⟨le_refl _, by omega, hev, hlt, ?_⟩
              calc progLen N = 1 * progLen N := (one_mul _).symm
                _ < (τ' / 2) * progLen N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            · intro ⟨_, _, hev, hlt, _⟩
              exact ⟨le_refl _, by omega, by omega, hev, hlt⟩
          by_cases hc : progLen N ≤ progLen N ∧ progLen N ≤ progLen N + τ' ∧ progLen N + 2 ≤ progLen N + τ' ∧
              (progLen N + τ' - progLen N) % 2 = 0 ∧ (progLen N + τ' - progLen N) / 2 < progLen N * s - progLen N
          · have hc2 := hiff.mp hc
            simp only [hc, hc2, and_true, true_and, ↓reduceIte]
            rw [show progLen N + τ' - progLen N = τ' by omega,
                show τ' + 1 + progLen N - progLen N - 1 = τ' by omega]
          · have hc2 := mt hiff.mpr hc
            simp only [hc, hc2, ↓reduceIte]
        · have htau_lt : τ' < 3 := by
            by_contra hge
            have : progLen N % progLen N = 0 ∧ progLen N ≤ (s - 1) * progLen N ∧
                2 * (progLen N / progLen N) + 1 + (progLen N - progLen N) ≤ τ' := by
              refine ⟨Nat.mod_self _, ?_, ?_⟩
              · calc progLen N = 1 * progLen N := (one_mul _).symm
                  _ ≤ (s - 1) * progLen N := Nat.mul_le_mul_right _ (by omega)
              · rw [Nat.div_self (by omega)]; omega
            exact hcx this
          have hnot2 : ¬ (progLen N ≤ progLen N ∧ progLen N + 5 ≤ progLen N + (τ' + 1) ∧
              (τ' + 1 + progLen N - progLen N - 1) % 2 = 0 ∧
              (τ' + 1 + progLen N - progLen N - 1) / 2 < progLen N * s - progLen N ∧
              progLen N < ((τ' + 1 + progLen N - progLen N - 1) / 2) * progLen N) := by omega
          simp only [hcx, hnot2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      · simp only [hxL, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hLx : progLen N < x
        · have hnotfc : (s1Fixed M hN e s x).isFirstCol = false := by
            dsimp only [s1Fixed]; simp [show ¬ (x ≤ progLen N) by omega]
          rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]
          have hneL : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x - 1 : ℕ) : ℤ) (T₁ + τ')).inp != .hash) = true := by
            simp [(univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T₁ + τ')).2]
          simp only [hnotfc, Bool.not_false, hneL, Bool.and_self, ↓reduceIte]
          have hL2prev := (ih (x - 1) (by omega) (by omega)).2
          rw [hL2prev, hCx.1]
          have hdiff_eq : τ' + progLen N - (x - 1) - 1 = τ' + 1 + progLen N - x - 1 := by omega
          by_cases hmod : x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N
          · have hq_mul : (x / progLen N) * progLen N = x := by
              have := Nat.div_add_mod x (progLen N); rw [hmod.1, add_zero] at this; linarith
            by_cases hlatched : 2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ'
            · simp only [hmod, hlatched, and_true, true_and, ↓reduceIte, Option.isNone_some, Bool.and_false,
                         Bool.false_eq_true, hdiff_eq]
              have hiff : (progLen N ≤ x - 1 ∧ x - 1 + 5 ≤ progLen N + τ' ∧
                  (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                  (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                  x - 1 < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N) ↔
                  (progLen N ≤ x ∧ x + 5 ≤ progLen N + (τ' + 1) ∧
                  (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                  (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                  x < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N) := by
                constructor
                · intro ⟨_, b, hev, hlt, hmul⟩
                  refine ⟨by omega, by omega, hev, hlt, ?_⟩
                  have hk_gt : x / progLen N < (τ' + 1 + progLen N - x - 1) / 2 := by omega
                  have : (x / progLen N) * progLen N < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N :=
                    Nat.mul_lt_mul_of_pos_right hk_gt (by omega)
                  omega
                · intro ⟨_, b, hev, hlt, hmul⟩
                  exact ⟨by omega, by omega, hev, hlt, by omega⟩
              by_cases hc : progLen N ≤ x ∧ x + 5 ≤ progLen N + (τ' + 1) ∧
                  (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                  (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                  x < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N
              · have hc2 := hiff.mpr hc
                simp only [hc, hc2, and_true, true_and, ↓reduceIte]
              · have hc2 := mt hiff.mp hc
                simp only [hc, hc2, ↓reduceIte]
            · simp only [hmod, hlatched, and_false, and_true, true_and, ↓reduceIte, Option.isNone_none,
                         decide_true, Bool.and_self]
              have hnot2 : ¬ (progLen N ≤ x ∧ x + 5 ≤ progLen N + (τ' + 1) ∧
                  (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                  (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                  x < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N) := by
                intro ⟨_, _, _, _, hmul⟩
                have hk_le : (τ' + 1 + progLen N - x - 1) / 2 ≤ x / progLen N := by omega
                have : ((τ' + 1 + progLen N - x - 1) / 2) * progLen N ≤ (x / progLen N) * progLen N :=
                  Nat.mul_le_mul_right _ hk_le
                omega
              simp only [hnot2, ↓reduceIte]
          · simp only [hmod, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hdiff_eq]
            have hiff : (progLen N ≤ x - 1 ∧ x - 1 + 5 ≤ progLen N + τ' ∧
                (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                x - 1 < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N) ↔
                (progLen N ≤ x ∧ x + 5 ≤ progLen N + (τ' + 1) ∧
                (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                x < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N) := by
              constructor
              · intro ⟨_, b, hev, hlt, hmul⟩
                refine ⟨by omega, by omega, hev, hlt, ?_⟩
                by_contra hge; push Not at hge
                have hxeq : x = ((τ' + 1 + progLen N - x - 1) / 2) * progLen N := by omega
                have hxm : x % progLen N = 0 := by rw [hxeq, Nat.mul_mod_left]
                have hxle : x ≤ (s - 1) * progLen N := by
                  have h2 : (x / progLen N) * progLen N = x := by
                    have := Nat.div_add_mod x (progLen N); rw [hxm, add_zero] at this; linarith
                  by_contra hgt; push Not at hgt
                  have hq : s ≤ x / progLen N := by
                    by_contra hq'; push Not at hq'
                    have : (x / progLen N) * progLen N ≤ (s - 1) * progLen N :=
                      Nat.mul_le_mul_right _ (by omega)
                    omega
                  have : s * progLen N ≤ x := by
                    calc s * progLen N ≤ (x / progLen N) * progLen N := Nat.mul_le_mul_right _ hq
                      _ = x := h2
                  have : progLen N * s ≤ x := by linarith
                  omega
                exact hmod ⟨hxm, hxle⟩
              · intro ⟨_, b, hev, hlt, hmul⟩
                exact ⟨by omega, by omega, hev, hlt, by omega⟩
            by_cases hc : progLen N ≤ x ∧ x + 5 ≤ progLen N + (τ' + 1) ∧
                (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
                (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
                x < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N
            · have hc2 := hiff.mpr hc
              simp only [hc, hc2, and_true, true_and, ↓reduceIte]
            · have hc2 := mt hiff.mp hc
              simp only [hc, hc2, ↓reduceIte]
        · have hfc : (s1Fixed M hN e s x).isFirstCol = true := by
            dsimp only [s1Fixed]; simp [show x ≤ progLen N by omega]
          have hnot2 : ¬ (progLen N ≤ x ∧ x + 5 ≤ progLen N + (τ' + 1) ∧
              (τ' + 1 + progLen N - x - 1) % 2 = 0 ∧
              (τ' + 1 + progLen N - x - 1) / 2 < progLen N * s - progLen N ∧
              x < ((τ' + 1 + progLen N - x - 1) / 2) * progLen N) := by omega
          simp only [hfc, Bool.not_true, Bool.false_and, Bool.false_eq_true, hnot2, ↓reduceIte]

set_option maxHeartbeats 600000 in
/-- **Stage 2 Completion Theorem:** For `τ_last = 2 * (s - 1) + 1 + (s - 2) * L` and
`T_sim0 = T₁ + τ_last + (s - 1) * L - 1`:
1. `goSimL(x, T₁ + τ)` is a single left-moving pulse carrying `X.getD ((x - 1) / L) .star`
   along `x + (τ - τ_last) = (s - 1) * L`, hitting cell `1` at the UNIQUE tick `T_sim0`!
2. `colInitX((k - 1) * L + 1, t) = some (X.getD (k - 1) .star)` for all `1 ≤ k ≤ s - 1`
   and all `t ≥ T_sim0`!
3. Up to and including tick `T_sim0`, `s3 = s3Blank`, `s4 = ⟨.star, x == L, false, false, none, false, none⟩`,
   and `out = .star` on `[1, W - 1]`! -/
private theorem univ_stage2_done {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hT1 : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁
      c.out = .star ∧
      c.s1 = s1Fixed M hN e s x ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    let τ_last := 2 * (s - 1) + 1 + (s - 2) * L
    let τ_sim0 := τ_last + (s - 1) * L - 1
    (∀ τ x, 1 ≤ x → x < W →
      (η (x : ℤ) (T₁ + τ)).s2.goSimL =
        (if τ_last ≤ τ ∧ x + (τ - τ_last) = (s - 1) * L
         then some (X.getD ((x - 1) / L) .star) else none) ∧
      (η (x : ℤ) (T₁ + τ)).s2.colInitX =
        (if (x - 1) % L = 0 ∧ x ≤ (s - 1) * L ∧ τ_last + (s - 1) * L - x ≤ τ
         then some (X.getD ((x - 1) / L) .star) else none)) ∧
    (∀ τ ≤ τ_sim0, ∀ x, 1 ≤ x → x < W →
      (η (x : ℤ) (T₁ + τ)).out = .star ∧
      (η (x : ℤ) (T₁ + τ)).s3 = s3Blank ∧
      (η (x : ℤ) (T₁ + τ)).s4 = ⟨.star, x == L, false, false, none, false, none⟩) := by
  dsimp only
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x :=
    fun x hx1 hxW => (hT1 x hx1 hxW).2.1
  have hS2_0 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s2 =
        ⟨x == progLen N, none, none, none, none, none⟩ :=
    fun x hx1 hxW => (hT1 x hx1 hxW).2.2.1
  have hcellX := fun τ x hx1 hxW => (univ_s2_lane2_cellX M hN e hs hX hS1 hS2_0 τ x hx1 hxW).1
  have hW_sp : progLen N * s = (s - 1) * progLen N + progLen N := by
    rw [mul_comm (progLen N) s, Nat.sub_mul, one_mul]
    have : progLen N ≤ s * progLen N := Nat.le_mul_of_pos_left _ (by omega); omega
  have hW_sp2 : (s - 1) * progLen N = (s - 2) * progLen N + progLen N := by
    rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
  let τ_last := 2 * (s - 1) + 1 + (s - 2) * progLen N
  -- Part 1: exact formulas for `goSimL` and `colInitX` for ALL `τ : ℕ`
  have hpart1 : ∀ τ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ)).s2.goSimL =
        (if τ_last ≤ τ ∧ x + (τ - τ_last) = (s - 1) * progLen N
         then some (X.getD ((x - 1) / progLen N) .star) else none) ∧
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ)).s2.colInitX =
        (if (x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧ τ_last + (s - 1) * progLen N - x ≤ τ
         then some (X.getD ((x - 1) / progLen N) .star) else none) := by
    intro τ
    induction τ with
    | zero =>
      intro x hx1 hxW
      rw [add_zero, hS2_0 x hx1 hxW]
      have h1 : ¬ (τ_last ≤ 0 ∧ x + (0 - τ_last) = (s - 1) * progLen N) := by dsimp [τ_last]; omega
      have h2 : ¬ ((x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
          τ_last + (s - 1) * progLen N - x ≤ 0) := by dsimp [τ_last]; omega
      simp only [h1, h2, ↓reduceIte, and_self]
    | succ τ' ih =>
      intro x hx1 hxW
      have hstep := univ_s2_step M hN e hs hX hS1 τ' x hx1 hxW
      dsimp only at hstep
      rw [hstep]
      have hs1x := (stepS1_frozen M hN e hs hX hS1 τ' x hx1 hxW).1
      have hcx_prev := hcellX τ' x hx1 hxW
      have hcx_next : (stepS2
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'))
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'))
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) false).cellX =
          (if x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧ 2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ' + 1
           then some (X.getD (x / progLen N - 1) .star) else none) := by
        rw [← hstep]; exact hcellX (τ' + 1) x hx1 hxW
      have hisEnd : (s1Fixed M hN e s x).pmeta.any (·.isEnd) = decide (x % progLen N = 0) := by
        dsimp only [s1Fixed]; rw [Option.any_some]; exact expectedMeta_isEnd_iff M hN e hx1
      have hisStart : (s1Fixed M hN e s x).pmeta.any (·.isStart) = decide ((x - 1) % progLen N = 0) := by
        dsimp only [s1Fixed]; rw [Option.any_some]; exact expectedMeta_isStart_iff M hN e
      have hisColEnd : ((s1Fixed M hN e s x).pmeta.any (·.isEnd) && !(s1Fixed M hN e s x).isStub) =
          decide (x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N) := by
        rw [hisEnd]; dsimp only [s1Fixed]
        by_cases h1 : x % progLen N = 0 <;> by_cases h2 : x ≤ (s - 1) * progLen N <;>
          simp [h1, h2, show (s - 1) * progLen N < x ↔ ¬ (x ≤ (s - 1) * progLen N) by omega]
      have hisColStart : ((s1Fixed M hN e s x).pmeta.any (·.isStart) && !(s1Fixed M hN e s x).isStub) =
          decide ((x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N) := by
        rw [hisStart]; dsimp only [s1Fixed]
        by_cases h1 : (x - 1) % progLen N = 0 <;> by_cases h2 : x ≤ (s - 1) * progLen N <;>
          simp [h1, h2, show (s - 1) * progLen N < x ↔ ¬ (x ≤ (s - 1) * progLen N) by omega]
      have hisLastEnd : ((s1Fixed M hN e s x).isLastCol && decide (x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N)) =
          decide (x = (s - 1) * progLen N) := by
        dsimp only [s1Fixed]
        by_cases hx : x = (s - 1) * progLen N
        · subst hx; simp [Nat.mul_mod_left, show (s - 2) * progLen N < (s - 1) * progLen N by omega]
        · by_cases h1 : x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N
          · have hlt : x ≤ (s - 2) * progLen N := by
              have hdm := Nat.div_add_mod x (progLen N); rw [h1.1, add_zero] at hdm
              have hq : x / progLen N ≤ s - 2 := by
                by_contra hgt; push Not at hgt
                have hq1 : x / progLen N ≥ s - 1 := by omega
                have : (s - 1) * progLen N ≤ progLen N * (x / progLen N) := by
                  rw [mul_comm (progLen N)]; exact Nat.mul_le_mul_right _ hq1
                omega
              calc x = (x / progLen N) * progLen N := by linarith
                _ ≤ (s - 2) * progLen N := Nat.mul_le_mul_right _ hq
            simp [hx, h1, show ¬ ((s - 2) * progLen N < x) by omega]
          · simp [hx, h1]
      have hdiv_end : ∀ y, 1 ≤ y → y % progLen N = 0 → (y - 1) / progLen N = y / progLen N - 1 := by
        intro y hy1 hym
        have hdm := Nat.div_add_mod y (progLen N); rw [hym, add_zero] at hdm
        have hq : 1 ≤ y / progLen N := by nlinarith
        have hy' : y - 1 = (progLen N - 1) + progLen N * (y / progLen N - 1) := by
          have : progLen N * (y / progLen N) = progLen N * (y / progLen N - 1) + progLen N := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hy', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      -- Check `justLatchedLast` iff `x = (s - 1) * progLen N ∧ τ' + 1 = τ_last`
      have hJLL : ((s1Fixed M hN e s x).isLastCol &&
          ((s1Fixed M hN e s x).pmeta.any (·.isEnd) && !(s1Fixed M hN e s x).isStub) &&
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.cellX.isNone &&
          (stepS2
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'))
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'))
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) false).cellX.isSome) =
          decide (x = (s - 1) * progLen N ∧ τ' + 1 = τ_last) := by
        rw [hisColEnd, hisLastEnd, hcx_prev, hcx_next]
        by_cases hx : x = (s - 1) * progLen N
        · subst hx
          have hdiv : ((s - 1) * progLen N) / progLen N = s - 1 := Nat.mul_div_left _ (by omega)
          have hmod : ((s - 1) * progLen N) % progLen N = 0 := Nat.mul_mod_left _ _
          have hsub : (s - 1) * progLen N - progLen N = (s - 2) * progLen N := by omega
          have hthr : 2 * (((s - 1) * progLen N) / progLen N) + 1 + ((s - 1) * progLen N - progLen N) = τ_last := by
            rw [hdiv, hsub]
          simp only [decide_true, Bool.true_and, hmod, le_refl, hthr, true_and]
          by_cases ht : τ' + 1 = τ_last
          · have h1 : ¬ (τ_last ≤ τ') := by omega
            have h2 : τ_last ≤ τ' + 1 := by omega
            simp [ht, h1, h2]
          · by_cases hlt : τ' + 1 < τ_last
            · have h1 : ¬ (τ_last ≤ τ') := by omega
              have h2 : ¬ (τ_last ≤ τ' + 1) := by omega
              simp [ht, h1, h2]
            · have h1 : τ_last ≤ τ' := by omega
              have h2 : τ_last ≤ τ' + 1 := by omega
              simp [ht, h1, h2]
        · simp [hx]
      constructor
      · -- `goSimL'`
        change (if ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isLastCol &&
            ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.any (·.isEnd) &&
             !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isStub) &&
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.cellX.isNone &&
            (stepS2
              (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'))
              (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'))
              (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) false).cellX.isSome) = true
            then (stepS2
              (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'))
              (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'))
              (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) false).cellX
            else if ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')).inp != .hash &&
                     (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')).s2.goSimL.isSome) = true
            then if ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.any (·.isEnd) &&
                     !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isStub) = true
                 then (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.cellX
                 else (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')).s2.goSimL
            else none) = _
        rw [hs1x, hJLL]
        by_cases hj : x = (s - 1) * progLen N ∧ τ' + 1 = τ_last
        · rcases hj with ⟨rfl, ht⟩
          simp only [ht, and_self, decide_true, ↓reduceIte, hcx_next]
          have hdiv : ((s - 1) * progLen N) / progLen N = s - 1 := Nat.mul_div_left _ (by omega)
          have hmod : ((s - 1) * progLen N) % progLen N = 0 := Nat.mul_mod_left _ _
          have hsub : (s - 1) * progLen N - progLen N = (s - 2) * progLen N := by omega
          have hthr : 2 * (((s - 1) * progLen N) / progLen N) + 1 + ((s - 1) * progLen N - progLen N) = τ_last := by
            rw [hdiv, hsub]
          have hde := hdiv_end ((s - 1) * progLen N) (by omega) hmod
          simp only [hmod, le_refl, hthr, and_self, ↓reduceIte, hde, Nat.sub_self, add_zero]
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hxr : x + 1 = progLen N * s
          · rw [show (x : ℤ) + 1 = ((progLen N * s : ℕ) : ℤ) by omega, univMedium.compTraj_wall_right]
            simp only [univMedium, ComputingMedium.hashCell, bne_self_eq_false, Bool.false_and,
                       Bool.false_eq_true, ↓reduceIte]
            have hnot : ¬ (τ_last ≤ τ' + 1 ∧ x + (τ' + 1 - τ_last) = (s - 1) * progLen N) := by omega
            simp only [hnot, ↓reduceIte]
          · rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by omega]
            have hneR : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x + 1 : ℕ) : ℤ) (T₁ + τ')).inp != .hash) = true := by
              rw [bne_iff_ne]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T₁ + τ')).2
            have hR := (ih (x + 1) (by omega) (by omega)).1
            rw [hR, hneR, Bool.true_and]
            by_cases hhit : τ_last ≤ τ' ∧ (x + 1) + (τ' - τ_last) = (s - 1) * progLen N
            · have hnow : τ_last ≤ τ' + 1 ∧ x + (τ' + 1 - τ_last) = (s - 1) * progLen N :=
                ⟨by omega, by omega⟩
              simp only [hhit, and_self, ↓reduceIte, Option.isSome_some, hisColEnd, hnow]
              by_cases hmod : x % progLen N = 0 ∧ x ≤ (s - 1) * progLen N
              · simp only [hmod, and_self, decide_true, ↓reduceIte, hcx_prev]
                have hx_lt : x < (s - 1) * progLen N := by omega
                have hq_lt : x / progLen N ≤ s - 2 := by
                  have hdm := Nat.div_add_mod x (progLen N); rw [hmod.1, add_zero] at hdm
                  by_contra hgt; push Not at hgt
                  have : (s - 1) * progLen N ≤ progLen N * (x / progLen N) := by
                    rw [mul_comm (progLen N)]; exact Nat.mul_le_mul_right _ (by omega)
                  omega
                have hlat : 2 * (x / progLen N) + 1 + (x - progLen N) ≤ τ' := by
                  have h1 : x ≤ (s - 2) * progLen N := by
                    have hdm := Nat.div_add_mod x (progLen N); rw [hmod.1, add_zero] at hdm
                    calc x = (x / progLen N) * progLen N := by linarith
                      _ ≤ (s - 2) * progLen N := Nat.mul_le_mul_right _ hq_lt
                  dsimp [τ_last] at hhit; omega
                simp only [hmod, hlat, and_self, ↓reduceIte]
                rw [hdiv_end x hx1 hmod.1]
              · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hx_mod : x % progLen N ≠ 0 := by intro hm; exact hmod ⟨hm, by omega⟩
                have hdiv_eq : (x + 1 - 1) / progLen N = (x - 1) / progLen N := by
                  rw [show x + 1 - 1 = x by omega]
                  have hdm := Nat.div_add_mod x (progLen N)
                  have hrem : 1 ≤ x % progLen N := by omega
                  have hx' : x - 1 = (x % progLen N - 1) + progLen N * (x / progLen N) := by omega
                  have hlt_mod : x % progLen N - 1 < progLen N := by
                    have := Nat.mod_lt x (show 0 < progLen N by omega); omega
                  rw [hx', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt_mod, zero_add]
                rw [hdiv_eq]
            · have hnot : ¬ (τ_last ≤ τ' + 1 ∧ x + (τ' + 1 - τ_last) = (s - 1) * progLen N) := by
                intro ⟨h1, h2⟩
                by_cases heq : τ' + 1 = τ_last
                · exact hj ⟨by omega, heq⟩
                · exact hhit ⟨by omega, by omega⟩
              simp only [hhit, hnot, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      · -- `colInitX'`
        dsimp only [stepS2]
        rw [hs1x, hisColStart]
        have hCx := (ih x hx1 hxW).2
        rw [hCx]
        by_cases hprev : (x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
            τ_last + (s - 1) * progLen N - x ≤ τ'
        · have hnow : (x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
              τ_last + (s - 1) * progLen N - x ≤ τ' + 1 := ⟨hprev.1, hprev.2.1, by omega⟩
          simp only [hprev, hnow, and_true, true_and, ↓reduceIte, Option.isSome_some]
        · simp only [hprev, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
          by_cases hst : (x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N
          · have hxr : x + 1 < progLen N * s := by omega
            rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by omega]
            have hneR : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x + 1 : ℕ) : ℤ) (T₁ + τ')).inp != .hash) = true := by
              rw [bne_iff_ne]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) hxr (T₁ + τ')).2
            simp only [hst, and_self, decide_true, Bool.true_and, hneR, ↓reduceIte]
            rw [(ih (x + 1) (by omega) hxr).1]
            have hdiv_eq : (x + 1 - 1) / progLen N = (x - 1) / progLen N := by
              rw [show x + 1 - 1 = x by omega]
              have hdm := Nat.div_add_mod (x - 1) (progLen N); rw [hst.1, add_zero] at hdm
              have hx' : x = 1 + progLen N * ((x - 1) / progLen N) := by omega
              conv_lhs => rw [hx']
              rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            by_cases hhit : τ_last ≤ τ' ∧ (x + 1) + (τ' - τ_last) = (s - 1) * progLen N
            · have hnow : (x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
                  τ_last + (s - 1) * progLen N - x ≤ τ' + 1 := ⟨hst.1, hst.2, by omega⟩
              simp only [hhit, hnow, and_true, true_and, ↓reduceIte, hdiv_eq]
            · have hnot : ¬ (τ_last + (s - 1) * progLen N - x ≤ τ' + 1) := by
                intro hle
                have heq : τ' + 1 = τ_last + (s - 1) * progLen N - x := by omega
                have hgt : x < (s - 1) * progLen N := by
                  by_contra hge; have hx' : x = (s - 1) * progLen N := by omega
                  have h1 : ((s - 1) * progLen N - 1) % progLen N = progLen N - 1 := by
                    have h2 : (s - 1) * progLen N - 1 = (progLen N - 1) + progLen N * (s - 2) := by
                      rw [hW_sp2, mul_comm (progLen N) (s - 2)]; omega
                    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hx', h1] at hst; omega
                exact hhit ⟨by omega, by omega⟩
              simp only [hhit, hnot, true_and, ↓reduceIte]
          · have hnot : ¬ ((x - 1) % progLen N = 0 ∧ x ≤ (s - 1) * progLen N ∧
                τ_last + (s - 1) * progLen N - x ≤ τ' + 1) := fun h => hst ⟨h.1, h.2.1⟩
            simp only [hst, hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Part 2: `out = .star`, `s3 = s3Blank`, `s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩` for all `τ ≤ τ_sim0`
  refine ⟨hpart1, ?_⟩
  intro τ hτ
  induction τ with
  | zero =>
    intro x hx1 hxW
    have h := hT1 x hx1 hxW
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  | succ τ' ih =>
    intro x hx1 hxW
    have hprev := ih (by omega)
    have hstep : univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + (τ' + 1)) =
        univTr (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'),
                univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'),
                univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) := by
      rw [show T₁ + (τ' + 1) = (T₁ + τ') + 1 by omega]
      exact evolveZ_succ univMedium.Tr _ (x : ℤ) (T₁ + τ')
    have hnb : ∀ z : ℤ, 0 ≤ z → z ≤ ((progLen N * s : ℕ) : ℤ) →
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).out = .star ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s3 = s3Blank ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s4.colOut = .star ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s4.relSent = false ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s4.relR = false ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s4.outPkt = none ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s4.padR = false ∧
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) z (T₁ + τ')).s4.padL = none := by
      intro z hz0 hzW
      by_cases h0 : z = 0
      · subst h0; rw [univMedium.compTraj_wall_left]
        simp [univMedium, ComputingMedium.hashCell, s4Blank]
      · by_cases hw : z = ((progLen N * s : ℕ) : ℤ)
        · subst hw; rw [univMedium.compTraj_wall_right]
          simp [univMedium, ComputingMedium.hashCell, s4Blank]
        · rw [show z = (z.toNat : ℤ) by omega]
          have hb := hprev z.toNat (by omega) (by omega)
          exact ⟨hb.1, hb.2.1, by rw [hb.2.2], by rw [hb.2.2], by rw [hb.2.2],
                 by rw [hb.2.2], by rw [hb.2.2], by rw [hb.2.2]⟩
    have hLb := hnb ((x : ℤ) - 1) (by omega) (by omega)
    have hCb := hnb (x : ℤ) (by omega) (by omega)
    have hRb := hnb ((x : ℤ) + 1) (by omega) (by omega)
    have hCs1 := (stepS1_frozen M hN e hs hX hS1 τ' x hx1 hxW).1
    have hCgo : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isFirstCol = true →
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.any (·.isStart) = true →
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.goSimL = none := by
      intro hfc hst
      rw [hCs1] at hfc hst
      dsimp only [s1Fixed] at hfc hst
      rw [Option.any_some, expectedMeta_isStart_iff M hN e] at hst
      have hxl : x ≤ progLen N := of_decide_eq_true hfc
      have hx0 : (x - 1) % progLen N = 0 := of_decide_eq_true hst
      have hx1' : x = 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hx0; omega
      rw [(hpart1 τ' x hx1 hxW).1]
      have hnot : ¬ (τ_last ≤ τ' ∧ x + (τ' - τ_last) = (s - 1) * progLen N) := by omega
      simp only [hnot, ↓reduceIte]
    have hs1 := (stepS1_frozen M hN e hs hX hS1 τ' x hx1 hxW).2
    have hs3 : stepS3
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) =
        (s3Blank, none) := by
      have hfireInit : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.isSome &&
          !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isStub &&
          ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.getD defaultMeta).isStart &&
          ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isFirstCol &&
           (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s2.goSimL.isSome)) = false := by
        by_cases h1 : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isFirstCol = true ∧
            ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.getD defaultMeta).isStart = true
        · have hst' : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.any (·.isStart) = true := by
            rw [hCs1] at h1 ⊢; exact h1.2
          rw [hCgo h1.1 hst']; simp
        · cases hfc : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.isFirstCol <;>
            cases hst : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ')).s1.pmeta.getD defaultMeta).isStart <;> simp_all
      dsimp only [stepS3]
      simp only [hLb.2.1, hCb.2.1, hRb.2.1, s3Blank, Bool.and_false, Bool.or_false,
                 stepProbe, wantCurBounce, wantHashBounce, hfireInit]
      simp
    have hs4 : stepS4
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ')) none =
        (⟨.star, x == progLen N, false, false, none, false, none⟩, none) := by
      have hC4 := (hprev x hx1 hxW).2.2
      dsimp only [stepS4]
      rw [hCs1, hC4, hLb.2.2.2.2.1, hLb.2.2.2.2.2.2.1, hCb.1, hRb.2.2.2.2.2.1, hRb.2.2.2.2.2.2.2]
      have hrel : ((x == progLen N) || (((s1Fixed M hN e s x).pmeta.isSome && !(s1Fixed M hN e s x).isStub &&
          (s1Fixed M hN e s x).pmeta.any (·.isEnd)) && ((s1Fixed M hN e s x).isFirstCol ||
          ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ')).inp != .hash &&
           (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ')).s1.pmeta.isSome &&
           !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ')).s1.isStub && false)))) =
          (x == progLen N) := by
        simp only [Bool.and_false, Bool.or_false]
        dsimp only [s1Fixed]
        rw [Option.any_some, expectedMeta_isEnd_iff M hN e hx1]
        by_cases hxL : x = progLen N
        · subst hxL; simp
        · by_cases hle : x ≤ progLen N
          · have hm : x % progLen N ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hm]
          · simp [hle]
      rw [hrel]; simp
    have hxin := (univ_inp_at M hN e hs hX x hx1 hxW (T₁ + τ')).2
    rw [hstep]
    dsimp only [univTr]
    simp only [hxin, ↓reduceIte, hs1, hs3, hs4, hCb.1, TapeMachine.applyOut, Option.getD_none, and_self]

/-! ### Stage 3 Verification: Wavefront-Skewed Universal Table Simulation -/

/-- Exact metadata at slot `sIdx` (`< 6 + 4 * N^3`) and in-slot offset `d < 2 * N`. -/
private theorem expectedMeta_slot (sIdx d : ℕ) (hsIdx : sIdx < 6 + 4 * N ^ 3) (hd : d < 2 * N) :
    let u := sIdx * (2 * N) + d
    have hu : u < progLen N - 1 := by
      have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
      have h1 : (sIdx + 1) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_le_mul_right _ hsIdx
      have h2 : (sIdx + 1) * (2 * N) = sIdx * (2 * N) + 2 * N := by rw [Nat.add_mul, one_mul]
      dsimp only [u]; omega
    (expectedMeta M (by omega) e u).isStart = decide (sIdx = 0 ∧ d = 0) ∧
    (expectedMeta M (by omega) e u).isEnd = false ∧
    (expectedMeta M (by omega) e u).isEven = decide (d % 2 = 0) ∧
    (expectedMeta M (by omega) e u).isSlotStart = decide (d = 0) ∧
    (expectedMeta M (by omega) e u).slotKind = slotKindOf sIdx ∧
    (∀ (j : Fin N), d = 2 * j.1 →
      (expectedMeta M (by omega) e u).progBit = slotFun M (by omega) e sIdx j) := by
  intro u hu
  have hdiv : u / (2 * N) = sIdx := by
    dsimp only [u]; rw [add_comm, mul_comm sIdx, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hd, zero_add]
  have hmod : u % (2 * N) = d := by
    dsimp only [u]; rw [add_comm, mul_comm sIdx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have hev : u % 2 = d % 2 := by
    dsimp only [u]; rw [show sIdx * (2 * N) = 2 * (sIdx * N) by ring, Nat.mul_add_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold expectedMeta; simp only [hu, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h0
      dsimp only [u] at h0
      have hd0 : d = 0 := by omega
      have hs0 : sIdx = 0 := by nlinarith
      exact ⟨hs0, hd0⟩
    · rintro ⟨rfl, rfl⟩; simp [u]
  · unfold expectedMeta; simp only [hu, ↓reduceDIte]
  · unfold expectedMeta; simp only [hu, ↓reduceDIte, hev]; rfl
  · unfold expectedMeta; simp only [hu, ↓reduceDIte, hmod]; rfl
  · unfold expectedMeta; simp only [hu, ↓reduceDIte, hdiv]
  · intro j hdj
    have hj2 := j.2
    unfold expectedMeta
    simp only [hu, ↓reduceDIte, encodeProg_getElem_lt M (by omega) e u hu, hdiv, hmod,
               encodeSlot_getElem N _ d hd]
    have hmod2 : d % 2 = 0 := by omega
    have hdiv2 : (⟨d / 2, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    simp only [hmod2, ↓reduceDIte]
    rw [show (⟨d / 2, by omega⟩ : Fin N) = j from hdiv2]
    cases slotFun M (by omega) e sIdx j <;> rfl

/-- Helper: colony-relative indexing `x = (k - 1) * L + 1 + u` (`1 ≤ k ≤ s - 1`, `u < L`). -/
private theorem colPos_props {s k u : ℕ} (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1)
    (hu : u < progLen N) :
    let x := (k - 1) * progLen N + 1 + u
    1 ≤ x ∧ x ≤ (s - 1) * progLen N ∧ x < progLen N * s ∧
    (x - 1) % progLen N = u ∧ (x - 1) / progLen N = k - 1 ∧
    s1Fixed M hN e s x =
      ⟨x == 1, x == progLen N * s - 1, none, some (expectedMeta M (by omega) e u),
       decide (x ≤ progLen N * s - 1 - progLen N), decide (k = 1), decide (k = s - 1), false⟩ := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hW_sp : progLen N * s = (s - 1) * progLen N + progLen N := by
    rw [mul_comm (progLen N) s, Nat.sub_mul, one_mul]
    have : progLen N ≤ s * progLen N := Nat.le_mul_of_pos_left _ (by omega); omega
  have hkmul_step : (k - 1) * progLen N + progLen N = k * progLen N := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
  have hle_col : (k - 1) * progLen N + 1 + u ≤ (s - 1) * progLen N := by
    have hk_mul : k * progLen N ≤ (s - 1) * progLen N := Nat.mul_le_mul_right _ hks
    omega
  have hmod : ((k - 1) * progLen N + 1 + u - 1) % progLen N = u := by
    rw [show (k - 1) * progLen N + 1 + u - 1 = u + progLen N * (k - 1) by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hdiv : ((k - 1) * progLen N + 1 + u - 1) / progLen N = k - 1 := by
    rw [show (k - 1) * progLen N + 1 + u - 1 = u + progLen N * (k - 1) by ring_nf; omega,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, zero_add]
  refine ⟨by omega, hle_col, by omega, hmod, hdiv, ?_⟩
  dsimp only [s1Fixed]
  rw [hmod]
  have hfc : decide ((k - 1) * progLen N + 1 + u ≤ progLen N) = decide (k = 1) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro hle
      by_contra hne
      have : 2 ≤ k := by omega
      have : 1 * progLen N ≤ (k - 1) * progLen N := Nat.mul_le_mul_right _ (by omega)
      omega
    · rintro rfl; simp; omega
  have hlc : decide ((s - 2) * progLen N < (k - 1) * progLen N + 1 + u ∧
      (k - 1) * progLen N + 1 + u ≤ (s - 1) * progLen N) = decide (k = s - 1) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro ⟨hgt, _⟩
      by_contra hne
      have hk_le : k ≤ s - 2 := by omega
      have hk_mul : k * progLen N ≤ (s - 2) * progLen N := Nat.mul_le_mul_right _ hk_le
      omega
    · rintro rfl
      refine ⟨?_, hle_col⟩
      have : s - 1 - 1 = s - 2 := by omega
      rw [this]; omega
  have hst : decide ((s - 1) * progLen N < (k - 1) * progLen N + 1 + u) = false :=
    decide_eq_false (by omega)
  rw [hfc, hlc, hst]

/-- One-tick Stage 3 recurrence and permanent blankness on the stub after `T_sim0`. -/
private theorem univ_s3_step_and_stub {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hT1 : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁
      c.out = .star ∧
      c.s1 = s1Fixed M hN e s x ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
    (∀ τ x, 1 ≤ x → x < W →
      (η (x : ℤ) (T_sim0 + τ)).s1 = s1Fixed M hN e s x ∧
      (η (x : ℤ) (T_sim0 + τ)).s2.goSimL.isSome = decide (x = 1 ∧ τ = 0) ∧
      (η (x : ℤ) (T_sim0 + (τ + 1))).s3 =
        (stepS3 (η ((x : ℤ) - 1) (T_sim0 + τ)) (η (x : ℤ) (T_sim0 + τ)) (η ((x : ℤ) + 1) (T_sim0 + τ))).1 ∧
      (η (x : ℤ) (T_sim0 + (τ + 1))).s4 =
        (stepS4 (η ((x : ℤ) - 1) (T_sim0 + τ)) (η (x : ℤ) (T_sim0 + τ)) (η ((x : ℤ) + 1) (T_sim0 + τ))
          (stepS3 (η ((x : ℤ) - 1) (T_sim0 + τ)) (η (x : ℤ) (T_sim0 + τ)) (η ((x : ℤ) + 1) (T_sim0 + τ))).2).1 ∧
      (η (x : ℤ) (T_sim0 + (τ + 1))).out =
        TapeMachine.applyOut (η (x : ℤ) (T_sim0 + τ)).out
          (stepS4 (η ((x : ℤ) - 1) (T_sim0 + τ)) (η (x : ℤ) (T_sim0 + τ)) (η ((x : ℤ) + 1) (T_sim0 + τ))
            (stepS3 (η ((x : ℤ) - 1) (T_sim0 + τ)) (η (x : ℤ) (T_sim0 + τ)) (η ((x : ℤ) + 1) (T_sim0 + τ))).2).2) ∧
    (∀ τ k, 1 ≤ k → k ≤ s - 1 →
      (η ((((k - 1) * L + 1 : ℕ) : ℤ)) (T_sim0 + τ)).s2.colInitX = some (X.getD (k - 1) .star)) ∧
    (∀ τ x, (s - 1) * L < x → x < W →
      (η (x : ℤ) (T_sim0 + τ)).s3 = s3Blank) := by
  dsimp only
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hS1 : ∀ x, 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁).s1 = s1Fixed M hN e s x :=
    fun x hx1 hxW => (hT1 x hx1 hxW).2.1
  have hst2 := univ_stage2_done M hN e hs hX hT1
  dsimp only at hst2
  let τ_last := 2 * (s - 1) + 1 + (s - 2) * progLen N
  let τ_sim0 := τ_last + (s - 1) * progLen N - 1
  have hs1 : 1 ≤ s - 1 := by omega
  have hmul_pos : 1 ≤ (s - 1) * progLen N := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro τ x hx1 hxW
    have hs1x : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + τ)).s1 =
        s1Fixed M hN e s x := by
      rw [show T₁ + τ_sim0 + τ = T₁ + (τ_sim0 + τ) by omega]
      exact (stepS1_frozen M hN e hs hX hS1 (τ_sim0 + τ) x hx1 hxW).1
    have hgo : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + τ)).s2.goSimL.isSome =
        decide (x = 1 ∧ τ = 0) := by
      rw [show T₁ + τ_sim0 + τ = T₁ + (τ_sim0 + τ) by omega, (hst2.1 (τ_sim0 + τ) x hx1 hxW).1]
      have hiff : (2 * (s - 1) + 1 + (s - 2) * progLen N ≤ τ_sim0 + τ ∧
          x + (τ_sim0 + τ - (2 * (s - 1) + 1 + (s - 2) * progLen N)) = (s - 1) * progLen N) ↔ (x = 1 ∧ τ = 0) := by
        dsimp [τ_sim0, τ_last]; omega
      by_cases h : x = 1 ∧ τ = 0
      · rcases h with ⟨rfl, rfl⟩
        have h' := hiff.mpr ⟨rfl, rfl⟩
        rw [add_zero] at h' ⊢
        simp [h'.1, h'.2]
      · have h' := mt hiff.mp h; simp only [h', ↓reduceIte, h, decide_false, Option.isSome_none]
    have hxin := (univ_inp_at M hN e hs hX x hx1 hxW (T₁ + τ_sim0 + τ)).2
    have hev : univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + (τ + 1)) =
        univTr (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ_sim0 + τ),
                univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + τ),
                univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ_sim0 + τ)) := by
      rw [show T₁ + τ_sim0 + (τ + 1) = (T₁ + τ_sim0 + τ) + 1 by omega]
      exact evolveZ_succ univMedium.Tr _ (x : ℤ) (T₁ + τ_sim0 + τ)
    dsimp only [τ_sim0, τ_last] at hev hxin
    refine ⟨hs1x, hgo, ?_, ?_, ?_⟩
    · rw [hev]; dsimp only [univTr]; simp [hxin]
    · rw [hev]; dsimp only [univTr]; simp [hxin]
    · rw [hev]; dsimp only [univTr]; simp [hxin]
  · intro τ k hk1 hks
    have hp := colPos_props M hN e hs hk1 hks (u := 0) (by omega)
    dsimp only at hp
    rw [add_zero] at hp
    rw [show T₁ + τ_sim0 + τ = T₁ + (τ_sim0 + τ) by omega,
        (hst2.1 (τ_sim0 + τ) ((k - 1) * progLen N + 1) hp.1 hp.2.2.1).2]
    have hcond : ((k - 1) * progLen N + 1 - 1) % progLen N = 0 ∧
        (k - 1) * progLen N + 1 ≤ (s - 1) * progLen N ∧
        2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - ((k - 1) * progLen N + 1) ≤ τ_sim0 + τ := by
      refine ⟨hp.2.2.2.1, hp.2.1, ?_⟩
      dsimp [τ_sim0, τ_last]; omega
    simp only [hcond, and_true, true_and, ↓reduceIte, hp.2.2.2.2.1]
  · intro τ
    induction τ with
    | zero =>
      intro x hx1 hxW
      rw [add_zero]
      exact (hst2.2 τ_sim0 (le_refl _) x (by nlinarith) hxW).2.1
    | succ τ' ih =>
      intro x hx1 hxW
      have hx1' : 1 ≤ x := by nlinarith
      have hxin := (univ_inp_at M hN e hs hX x hx1' hxW (T₁ + τ_sim0 + τ')).2
      have hev : univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + (τ' + 1)) =
          univTr (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T₁ + τ_sim0 + τ'),
                  univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + τ'),
                  univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T₁ + τ_sim0 + τ')) := by
        rw [show T₁ + τ_sim0 + (τ' + 1) = (T₁ + τ_sim0 + τ') + 1 by omega]
        exact evolveZ_succ univMedium.Tr _ (x : ℤ) (T₁ + τ_sim0 + τ')
      have hs1x : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + τ')).s1 =
          s1Fixed M hN e s x := by
        rw [show T₁ + τ_sim0 + τ' = T₁ + (τ_sim0 + τ') by omega]
        exact (stepS1_frozen M hN e hs hX hS1 (τ_sim0 + τ') x hx1' hxW).1
      have hstub : (s1Fixed M hN e s x).isStub = true := by
        dsimp only [s1Fixed]; simp [hx1]
      have hC3 : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T₁ + τ_sim0 + τ')).s3 = s3Blank :=
        ih x hx1 hxW
      rw [hev]; dsimp only [univTr]; simp only [hxin, ↓reduceIte]
      dsimp only [stepS3]
      rw [hs1x, hstub, hC3]
      simp [s3Blank, stepProbe]

/-- Clock token triple `(R, PE, L)` for round index `round` (`0` = Init, `1+3r+j` = Round `j+1` of step `r`). -/
private def clkTokFamily (round : ℕ) : ClkTok × ClkTok × ClkTok :=
  if round = 0 then (.initR, .initPE, .initL)
  else match (round - 1) % 3 with
    | 0 => (.r1R, .r1PE, .r1L)
    | 1 => (.r2R, .r2PE, .r2L)
    | _ => (.r3R, .r3PE, .r3L)

/-- Expected colony clock token at local tick `Δ` and colony offset `u < L`. -/
private def expectedClk (L Δ u : ℕ) : Option ClkTok :=
  let fam := clkTokFamily (Δ / (2 * L))
  let ph := Δ % (2 * L)
  if ph < L then if u = ph then some fam.1 else none
  else if ph = L then if u = L - 1 then some fam.2.1 else none
  else if u = 2 * L - 1 - ph then some fam.2.2 else none

/-- Stage 3A: Exact closed-form trajectory of `goInitR` and `clk` for ALL ticks `τ : ℕ`
and all colonies `1 ≤ k ≤ s - 1` and offsets `u < L`. -/
private theorem univ_s3_goInitR_clk {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash)
    (hT1 : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁
      c.out = .star ∧
      c.s1 = s1Fixed M hN e s x ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
    ∀ τ k u, 1 ≤ k → k ≤ s - 1 → u < L →
      let x := (k - 1) * L + 1 + u
      (η (x : ℤ) (T_sim0 + τ)).s3.goInitR = decide (x = τ) ∧
      (η (x : ℤ) (T_sim0 + τ)).s3.clk =
        if (k - 1) * L < τ then expectedClk L (τ - (k - 1) * L - 1) u else none := by
  dsimp only
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hstep_all := univ_s3_step_and_stub M hN e hs hX hT1
  dsimp only at hstep_all
  have hst2 := univ_stage2_done M hN e hs hX hT1
  dsimp only at hst2
  let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1)
  change ∀ τ k u, 1 ≤ k → k ≤ s - 1 → u < progLen N →
    (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ)) (T_sim0 + τ)).s3.goInitR =
      decide ((k - 1) * progLen N + 1 + u = τ) ∧
    (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ)) (T_sim0 + τ)).s3.clk =
      if (k - 1) * progLen N < τ then expectedClk (progLen N) (τ - (k - 1) * progLen N - 1) u else none
  intro τ
  induction τ with
  | zero =>
    intro k u hk1 hks hu
    have hp := colPos_props M hN e hs hk1 hks hu
    dsimp only at hp
    have h0 := (hst2.2 _ (le_refl _) ((k - 1) * progLen N + 1 + u) hp.1 hp.2.2.1).2.1
    rw [add_zero, h0]
    simp [s3Blank, show ¬ ((k - 1) * progLen N + 1 + u = 0) by omega]
  | succ τ' ih =>
    intro k u hk1 hks hu
    have hp := colPos_props M hN e hs hk1 hks hu
    dsimp only at hp
    let x := (k - 1) * progLen N + 1 + u
    have hst := hstep_all.1 τ' x hp.1 hp.2.2.1
    rw [hst.2.2.1]
    have hs1C := hst.1
    have hgoC := hst.2.1
    have hpmC : (s1Fixed M hN e s x).pmeta = some (expectedMeta M (by omega) e u) := by
      rw [hp.2.2.2.2.2]
    have hstC : (s1Fixed M hN e s x).isStub = false := by rw [hp.2.2.2.2.2]
    have hfcC : (s1Fixed M hN e s x).isFirstCol = decide (k = 1) := by rw [hp.2.2.2.2.2]
    have hisS : (expectedMeta M (by omega) e u).isStart = decide (u = 0) := by
      have := expectedMeta_isStart_iff M hN e (x := u + 1)
      simpa [Nat.mod_eq_of_lt hu] using this
    have hisE : (expectedMeta M (by omega) e u).isEnd = decide (u = progLen N - 1) := by
      have := expectedMeta_isEnd_iff M hN e (x := u + 1) (by omega)
      have hmod : (u + 1) % progLen N = 0 ↔ u = progLen N - 1 := by
        by_cases h : u = progLen N - 1
        · subst h; rw [show progLen N - 1 + 1 = progLen N by omega, Nat.mod_self]; simp
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      simpa [Nat.mod_eq_of_lt hu, hmod] using this
    -- Neighbor `L` (`x - 1`) properties
    have hL_go : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).inp != .hash &&
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.pmeta.isSome &&
        !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.isStub &&
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s3.goInitR) =
        decide (1 < x ∧ x - 1 = τ') := by
      by_cases hx1 : x = 1
      · rw [hx1, show ((1 : ℕ) : ℤ) - 1 = 0 by omega, univMedium.compTraj_wall_left]
        simp [univMedium, ComputingMedium.hashCell]
      · rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]
        have hneL : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x - 1 : ℕ) : ℤ) (T_sim0 + τ')).inp != .hash) = true := by
          rw [bne_iff_ne]; exact (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T_sim0 + τ')).2
        have hs1L := (hstep_all.1 τ' (x - 1) (by omega) (by omega)).1
        have hgoL : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x - 1 : ℕ) : ℤ) (T_sim0 + τ')).s3.goInitR =
            decide (x - 1 = τ') := by
          by_cases hu0 : u = 0
          · have hk2 : 2 ≤ k := by
              by_contra hlt; have hk1' : k = 1 := by omega
              exact hx1 (by dsimp [x]; rw [hk1', hu0]; simp)
            have hxm : x - 1 = (k - 1 - 1) * progLen N + 1 + (progLen N - 1) := by
              have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
                conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
              dsimp [x]; omega
            rw [hxm]; exact (ih (k - 1) (progLen N - 1) (by omega) (by omega) (by omega)).1
          · have hxm : x - 1 = (k - 1) * progLen N + 1 + (u - 1) := by dsimp [x]; omega
            rw [hxm]; exact (ih k (u - 1) hk1 hks (by omega)).1
        have hpmL : (s1Fixed M hN e s (x - 1)).pmeta.isSome = true := by dsimp [s1Fixed]
        have hstL : (s1Fixed M hN e s (x - 1)).isStub = false := by
          dsimp [s1Fixed]; exact decide_eq_false (by omega)
        rw [hneL, hs1L, hpmL, hstL, hgoL]
        simp [show 1 < x by omega]
    dsimp only [T_sim0] at hL_go
    -- `fireInit` characterization
    have hfireInit : (decide (u = 0) &&
        ((decide (k = 1) && decide (x = 1 ∧ τ' = 0)) || decide (1 < x ∧ x - 1 = τ'))) =
        decide (u = 0 ∧ (k - 1) * progLen N = τ') := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, ⟨rfl, hx1, rfl⟩ | ⟨_, hxm⟩⟩
        · simp
        · dsimp [x] at hxm; omega
      · rintro ⟨rfl, htau⟩
        refine ⟨rfl, ?_⟩
        by_cases hk : k = 1
        · subst hk; left; refine ⟨rfl, by simp [x], by simpa using htau.symm⟩
        · right
          have : 1 * progLen N ≤ (k - 1) * progLen N := Nat.mul_le_mul_right _ (by omega)
          exact ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
    constructor
    · -- `goInitR'`
      dsimp only [stepS3]
      rw [hs1C, hpmC, hstC, hfcC, hgoC]
      simp only [Option.isSome_some, Bool.not_false, Bool.and_true, Bool.true_and, Option.getD_some,
                 hisS]
      have hL_go2 : (!decide (u = 0) &&
          ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
            (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).inp != .hash &&
           (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
            (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).s1.pmeta.isSome &&
           !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
            (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).s1.isStub) &&
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
            (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).s3.goInitR) =
          (!decide (u = 0) && decide (1 < x ∧ x - 1 = τ')) := by
        rw [← hL_go, Bool.and_assoc]
      rw [hL_go, hL_go2, hfireInit]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨_, _, h⟩) <;> dsimp [x] at * <;> omega
      · intro h
        by_cases hu0 : u = 0
        · left; exact ⟨hu0, by omega⟩
        · right; exact ⟨hu0, by omega, by omega⟩
    · -- `clk'`
      -- Helper for `clk` at `x` (center), `x - 1` (same colony if `u > 0`), `x + 1` (same colony if `u + 1 < L`)
      have hclkC := (ih k u hk1 hks hu).2
      have hL_clk : u ≠ 0 →
          ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).inp != .hash &&
           (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.pmeta.isSome &&
           !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.isStub) = true ∧
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s3.clk =
            if (k - 1) * progLen N < τ' then expectedClk (progLen N) (τ' - (k - 1) * progLen N - 1) (u - 1) else none := by
        intro hu0
        have hxm : (x : ℤ) - 1 = (((k - 1) * progLen N + 1 + (u - 1) : ℕ) : ℤ) := by dsimp [x]; omega
        rw [hxm]
        have hpL := colPos_props M hN e hs hk1 hks (u := u - 1) (by omega)
        dsimp only at hpL
        have hneL : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (((k - 1) * progLen N + 1 + (u - 1) : ℕ) : ℤ) (T_sim0 + τ')).inp != .hash) = true := by
          rw [bne_iff_ne]; exact (univ_inp_at M hN e hs hX _ hpL.1 hpL.2.2.1 (T_sim0 + τ')).2
        have hs1L := (hstep_all.1 τ' _ hpL.1 hpL.2.2.1).1
        refine ⟨?_, (ih k (u - 1) hk1 hks (by omega)).2⟩
        rw [hneL, hs1L, hpL.2.2.2.2.2]; rfl
      have hR_same : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).inp != .hash &&
          (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s1.pmeta.isSome &&
          !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s1.isStub &&
          !((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s1.pmeta.getD defaultMeta).isStart) =
          decide (u + 1 < progLen N) := by
        by_cases hur : u + 1 < progLen N
        · have hxp : (x : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) := by dsimp [x]; omega
          rw [hxp]
          have hpR := colPos_props M hN e hs hk1 hks hur
          dsimp only at hpR
          have hneR : ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) (T_sim0 + τ')).inp != .hash) = true := by
            rw [bne_iff_ne]; exact (univ_inp_at M hN e hs hX _ hpR.1 hpR.2.2.1 (T_sim0 + τ')).2
          have hs1R := (hstep_all.1 τ' _ hpR.1 hpR.2.2.1).1
          have hisSR : (expectedMeta M (by omega) e (u + 1)).isStart = false := by
            have := expectedMeta_isStart_iff M hN e (x := u + 2)
            rw [show u + 2 - 1 = u + 1 by omega, Nat.mod_eq_of_lt hur] at this
            simp [this]
          rw [hneR, hs1R, hpR.2.2.2.2.2]; simp [hisSR, hur]
        · have hue : u = progLen N - 1 := by omega
          have hxp : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
          rw [hxp]
          have hneR : x + 1 < progLen N * s := by
            have hW_sp : progLen N * s = (s - 1) * progLen N + progLen N := by
              rw [mul_comm (progLen N) s, Nat.sub_mul, one_mul]
              have : progLen N ≤ s * progLen N := Nat.le_mul_of_pos_left _ (by omega); omega
            omega
          have hs1R := (hstep_all.1 τ' (x + 1) (by omega) hneR).1
          rw [hs1R]; dsimp only [s1Fixed]
          by_cases hlast : k = s - 1
          · have hstubR : (s - 1) * progLen N < x + 1 := by
              have hmul : (k - 1) * progLen N + progLen N = (s - 1) * progLen N := by
                rw [hlast]
                conv_rhs => rw [show s - 1 = (s - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
              dsimp [x]; omega
            simp [hstubR, hur]
          · have hmodR : (x + 1 - 1) % progLen N = 0 := by
              have : x + 1 - 1 = k * progLen N := by
                have hmul : (k - 1) * progLen N + progLen N = k * progLen N := by
                  conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
                dsimp [x]; omega
              rw [this, Nat.mul_mod_left]
            have hisSR : (expectedMeta M (by omega) e ((x + 1 - 1) % progLen N)).isStart = true := by
              rw [hmodR]; have := expectedMeta_isStart_iff M hN e (x := 1); simpa using this
            simp only [Option.isSome_some, Option.getD_some, hisSR, Bool.not_true, Bool.and_false,
                       hur, decide_false]
      dsimp only [T_sim0] at hclkC hL_clk hR_same
      dsimp only [stepS3]
      rw [hs1C, hpmC, hstC, hfcC, hgoC]
      simp only [Option.isSome_some, Bool.not_false, Bool.and_true, Bool.true_and, Option.getD_some,
                 hisS, hisE, hL_go]
      rw [hfireInit]
      -- Case split on `τ'` relative to `(k - 1) * L`
      by_cases hlt : τ' < (k - 1) * progLen N
      · have hnot_init : ¬ (u = 0 ∧ (k - 1) * progLen N = τ') := by omega
        have hnot_after : ¬ ((k - 1) * progLen N < τ' + 1) := by omega
        have hclkC_none : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T_sim0 + τ')).s3.clk = none := by
          rw [hclkC]; simp [show ¬ ((k - 1) * progLen N < τ') by omega]
        dsimp only [T_sim0] at hclkC_none
        simp only [hnot_init, hnot_after, decide_false, Bool.false_eq_true, ↓reduceIte, hclkC_none,
                   Option.beq_none, Bool.and_false, Bool.or_false]
        by_cases huE : u = progLen N - 1
        · simp only [huE, decide_true, ↓reduceIte, show progLen N - 1 ≠ 0 by omega, decide_false,
                     Bool.not_false, Bool.true_and]
          have hL := hL_clk (by omega)
          rw [hL.1, hL.2]; simp [show ¬ ((k - 1) * progLen N < τ') by omega]
        · simp only [huE, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfromL : (if (!(decide (u = 0)) &&
              ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).inp != .hash &&
               (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.pmeta.isSome &&
               !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.isStub)) = true
              then match (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s3.clk with
                | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none
              else none) = none := by
            by_cases hu0 : u = 0
            · simp [hu0]
            · have hL := hL_clk hu0; dsimp only [T_sim0]; rw [hL.1, hL.2]; simp [hu0, show ¬ ((k - 1) * progLen N < τ') by omega]
          have hR_clk : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s3.clk = none := by
            rw [show (x : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) by dsimp [x]; omega,
                (ih k (u + 1) hk1 hks (by omega)).2]
            simp [show ¬ ((k - 1) * progLen N < τ') by omega]
          dsimp only [T_sim0] at hfromL hR_clk
          rw [hfromL, hR_clk]; simp
      · by_cases heq : τ' = (k - 1) * progLen N
        · have hnot_prev : ¬ ((k - 1) * progLen N < τ') := by omega
          have hafter : (k - 1) * progLen N < τ' + 1 := by omega
          have hclkC_none : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T_sim0 + τ')).s3.clk = none := by
            rw [hclkC]; simp [hnot_prev]
          dsimp only [T_sim0] at hclkC_none
          have hΔ0 : τ' + 1 - (k - 1) * progLen N - 1 = 0 := by omega
          simp only [hafter, hΔ0, ↓reduceIte, hclkC_none, Option.beq_none, Bool.and_false, Bool.or_false]
          by_cases hu0 : u = 0
          · subst hu0
            simp [heq.symm, expectedClk, clkTokFamily, show 0 < progLen N by omega]
          · simp only [hu0, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hL := hL_clk hu0
            by_cases huE : u = progLen N - 1
            · simp only [huE, decide_true, ↓reduceIte, Bool.not_false, Bool.true_and, hL.1, hL.2, hnot_prev]
              simp [expectedClk, clkTokFamily, show 0 < progLen N by omega, show progLen N - 1 ≠ 0 by omega]
            · simp only [huE, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
                         hL.1, hL.2, hnot_prev]
              have hR_clk : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s3.clk = none := by
                rw [show (x : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) by dsimp [x]; omega,
                    (ih k (u + 1) hk1 hks (by omega)).2]
                simp [hnot_prev]
              dsimp only [T_sim0] at hR_clk
              rw [hR_clk]; simp [expectedClk, clkTokFamily, show 0 < progLen N by omega, hu0]
        · -- Main active case: `(k - 1) * L < τ'`!
          have hprev : (k - 1) * progLen N < τ' := by omega
          have hafter : (k - 1) * progLen N < τ' + 1 := by omega
          have hnot_init : ¬ (u = 0 ∧ (k - 1) * progLen N = τ') := by omega
          let Δ := τ' - (k - 1) * progLen N - 1
          have hΔ_succ : τ' + 1 - (k - 1) * progLen N - 1 = Δ + 1 := by dsimp [Δ]; omega
          rw [hclkC]; simp only [hprev, hafter, hnot_init, hΔ_succ, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- Compute `round` and `ph` of `Δ`
          let round := Δ / (2 * progLen N)
          let ph := Δ % (2 * progLen N)
          have hph_lt : ph < 2 * progLen N := Nat.mod_lt _ (by omega)
          have hfam_next : ∀ r,
              let f := clkTokFamily r
              let f' := clkTokFamily (r + 1)
              (f.2.2 = .initL → f'.1 = .r1R) ∧
              (f.2.2 = .r3L → f'.1 = .r1R) ∧
              (f.2.2 = .r1L → f'.1 = .r2R) ∧
              (f.2.2 = .r2L → f'.1 = .r3R) ∧
              (f.2.2 = .initL ∨ f.2.2 = .r1L ∨ f.2.2 = .r2L ∨ f.2.2 = .r3L) ∧
              (f.1 = .initR ∨ f.1 = .r1R ∨ f.1 = .r2R ∨ f.1 = .r3R) ∧
              (f.2.1 = .initPE ∨ f.2.1 = .r1PE ∨ f.2.1 = .r2PE ∨ f.2.1 = .r3PE) ∧
              (match f.1 with | .initR => some .initPE | .r1R => some .r1PE | .r2R => some .r2PE | .r3R => some .r3PE | _ => none) = some f.2.1 ∧
              (match f.1 with | .initR => some .initR | .r1R => some .r1R | .r2R => some .r2R | .r3R => some .r3R | _ => none) = some f.1 ∧
              (match f.2.1 with | .initPE => some .initL | .r1PE => some .r1L | .r2PE => some .r2L | .r3PE => some .r3L | _ => none) = some f.2.2 ∧
              (match f.2.2 with | .initL => some .initL | .r1L => some .r1L | .r2L => some .r2L | .r3L => some .r3L | _ => none) = some f.2.2 := by
            intro r
            cases r with
            | zero => simp [clkTokFamily]
            | succ r' =>
              have h3 : r' % 3 = 0 ∨ r' % 3 = 1 ∨ r' % 3 = 2 := by omega
              rcases h3 with h | h | h <;>
                simp [clkTokFamily, h, show (r' + 1) % 3 = (r' % 3 + 1) % 3 by omega]
          have hfn := hfam_next round
          dsimp only at hfn
          -- Split on `ph`
          by_cases hph_end : ph = 2 * progLen N - 1
          · -- Round wraps: `Δ + 1` has `round + 1`, `ph = 0`!
            have hΔ1 : Δ + 1 = (round + 1) * (2 * progLen N) := by
              have hdm := Nat.div_add_mod Δ (2 * progLen N)
              have hmul : (round + 1) * (2 * progLen N) = 2 * progLen N * round + 2 * progLen N := by ring
              dsimp [round, ph] at hph_end hmul ⊢; omega
            have hdiv1 : (Δ + 1) / (2 * progLen N) = round + 1 := by
              rw [hΔ1, Nat.mul_div_left _ (by omega)]
            have hmod1 : (Δ + 1) % (2 * progLen N) = 0 := by
              rw [hΔ1, Nat.mul_mod_left]
            by_cases hu0 : u = 0
            · subst hu0
              have hex0 : expectedClk (progLen N) Δ 0 = some (clkTokFamily round).2.2 := by
                unfold expectedClk; dsimp only [round, ph] at hph_end ⊢
                rw [hph_end]; simp [show ¬ (2 * progLen N - 1 < progLen N) by omega,
                  show ¬ (2 * progLen N - 1 = progLen N) by omega]
              rw [hex0]
              unfold expectedClk; rw [hdiv1, hmod1]; simp only [show 0 < progLen N by omega, ↓reduceIte]
              rcases hfn.2.2.2.2.1 with h | h | h | h <;> rw [h]
              · simp [hfn.1 h]
              · simp [hfn.2.2.1 h]
              · simp [hfn.2.2.2.1 h]
              · simp [hfn.2.1 h]
            · have hL := hL_clk hu0
              have hexL : expectedClk (progLen N) Δ (u - 1) =
                  if u - 1 = 0 then some (clkTokFamily round).2.2 else none := by
                unfold expectedClk; dsimp only [round, ph] at hph_end ⊢
                rw [hph_end]; simp [show ¬ (2 * progLen N - 1 < progLen N) by omega,
                  show ¬ (2 * progLen N - 1 = progLen N) by omega]
              have hexC : expectedClk (progLen N) Δ u = none := by
                unfold expectedClk; dsimp only [round, ph] at hph_end ⊢
                rw [hph_end]; simp [show ¬ (2 * progLen N - 1 < progLen N) by omega,
                  show ¬ (2 * progLen N - 1 = progLen N) by omega, hu0]
              have hexN : expectedClk (progLen N) (Δ + 1) u = none := by
                unfold expectedClk; rw [hdiv1, hmod1]; simp [show 0 < progLen N by omega, hu0]
              dsimp only [Δ] at hexL hexC
              rw [hexC, hexN]
              simp only [hu0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                         Bool.not_false, Bool.true_and, hL.1, hL.2, hprev, hexL]
              have hmatchL : (match (if u - 1 = 0 then some (clkTokFamily round).2.2 else none) with
                  | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                  | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none) = none := by
                split_ifs
                · rcases hfn.2.2.2.2.1 with h | h | h | h <;> simp [h]
                · rfl
              rw [hmatchL]
              by_cases huE : u = progLen N - 1
              · simp [huE]
              · have hR_clk : (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s3.clk = none := by
                  rw [show (x : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) by dsimp [x]; omega,
                      (ih k (u + 1) hk1 hks (by omega)).2]
                  simp only [hprev, ↓reduceIte]
                  unfold expectedClk; dsimp only [round, ph] at hph_end ⊢
                  rw [hph_end]; simp [show ¬ (2 * progLen N - 1 < progLen N) by omega,
                    show ¬ (2 * progLen N - 1 = progLen N) by omega]
                dsimp only [T_sim0] at hR_clk
                simp [huE, hR_clk]
          · -- Same round: `(Δ + 1) / (2 * L) = round`, `(Δ + 1) % (2 * L) = ph + 1`!
            have hdiv1 : (Δ + 1) / (2 * progLen N) = round := by
              have hdm := Nat.div_add_mod Δ (2 * progLen N)
              have hΔ1 : Δ + 1 = (ph + 1) + (2 * progLen N) * round := by dsimp [round, ph]; linarith
              rw [hΔ1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            have hmod1 : (Δ + 1) % (2 * progLen N) = ph + 1 := by
              have hdm := Nat.div_add_mod Δ (2 * progLen N)
              have hΔ1 : Δ + 1 = (ph + 1) + (2 * progLen N) * round := by dsimp [round, ph]; linarith
              rw [hΔ1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have hph_eq : Δ % (2 * progLen N) = ph := rfl
            have hrd_eq : Δ / (2 * progLen N) = round := rfl
            -- First show `fireR1/R2/R3` are all false since `ph < 2 * L - 1`
            have hno_fire : expectedClk (progLen N) Δ 0 ≠ some .initL ∧
                expectedClk (progLen N) Δ 0 ≠ some .r1L ∧
                expectedClk (progLen N) Δ 0 ≠ some .r2L ∧
                expectedClk (progLen N) Δ 0 ≠ some .r3L := by
              unfold expectedClk; simp only [hph_eq, hrd_eq]
              by_cases h1 : ph < progLen N
              · simp only [h1, ↓reduceIte]
                by_cases h0 : 0 = ph
                · rcases hfn.2.2.2.2.2.1 with h | h | h | h <;> simp [h0, h]
                · simp [h0]
              · by_cases h2 : ph = progLen N
                · simp [h1, h2, show ¬ (0 = progLen N - 1) by omega]
                · simp [h1, h2, show ¬ (0 = 2 * progLen N - 1 - ph) by omega]
            have hfR1 : (decide (u = 0) && (expectedClk (progLen N) Δ u == some .initL ||
                expectedClk (progLen N) Δ u == some .r3L)) = false := by
              by_cases hu0 : u = 0
              · subst hu0; simp [hno_fire.1, hno_fire.2.2.2]
              · simp [hu0]
            have hfR2 : (decide (u = 0) && (expectedClk (progLen N) Δ u == some .r1L)) = false := by
              by_cases hu0 : u = 0
              · subst hu0; simp [hno_fire.2.1]
              · simp [hu0]
            have hfR3 : (decide (u = 0) && (expectedClk (progLen N) Δ u == some .r2L)) = false := by
              by_cases hu0 : u = 0
              · subst hu0; simp [hno_fire.2.2.1]
              · simp [hu0]
            dsimp only [Δ] at hfR1 hfR2 hfR3
            simp only [hfR1, hfR2, hfR3, Bool.false_eq_true, ↓reduceIte]
            by_cases hph1 : ph < progLen N - 1
            · -- `tokR` moves right from `ph` to `ph + 1`!
              have hexN : expectedClk (progLen N) (Δ + 1) u = if u = ph + 1 then some (clkTokFamily round).1 else none := by
                unfold expectedClk; rw [hdiv1, hmod1]; simp [show ph + 1 < progLen N by omega]
              rw [hexN]
              by_cases huE : u = progLen N - 1
              · have hL := hL_clk (by omega)
                have hexC : expectedClk (progLen N) Δ u = none := by
                  unfold expectedClk; simp only [hph_eq, hrd_eq]; simp [show ph < progLen N by omega, show u ≠ ph by omega]
                have hexL : expectedClk (progLen N) Δ (u - 1) = if u - 1 = ph then some (clkTokFamily round).1 else none := by
                  unfold expectedClk; simp only [hph_eq, hrd_eq]; simp [show ph < progLen N by omega]
                dsimp only [Δ] at hexC hexL
                rw [hexC, hL.1, hL.2]
                simp only [huE, decide_true, ↓reduceIte, show progLen N - 1 ≠ 0 by omega,
                           decide_false, Bool.not_false, Bool.true_and, hprev]
                rw [← huE, hexL, huE]
                by_cases hhit : progLen N - 1 - 1 = ph
                · simp only [hhit, ↓reduceIte, show progLen N - 1 = ph + 1 by omega]
                  rcases hfn.2.2.2.2.2.1 with h | h | h | h <;> simp [h]
                · simp [hhit, show progLen N - 1 ≠ ph + 1 by omega]
              · simp only [huE, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hfromR_none : (if ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).inp != .hash &&
                    (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s1.pmeta.isSome &&
                    !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s1.isStub &&
                    !((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s1.pmeta.getD defaultMeta).isStart) = true
                    then match (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) + 1) (T_sim0 + τ')).s3.clk with
                      | some ClkTok.initPE | some ClkTok.initL => some ClkTok.initL
                      | some ClkTok.r1PE | some ClkTok.r1L => some ClkTok.r1L
                      | some ClkTok.r2PE | some ClkTok.r2L => some ClkTok.r2L
                      | some ClkTok.r3PE | some ClkTok.r3L => some ClkTok.r3L | _ => none
                    else none) = none := by
                  dsimp only [T_sim0]
                  simp only [hR_same, show u + 1 < progLen N by omega, decide_true, ↓reduceIte]
                  rw [show (x : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) by dsimp [x]; omega,
                      (ih k (u + 1) hk1 hks (by omega)).2]
                  simp only [hprev, ↓reduceIte]
                  unfold expectedClk; simp only [show τ' - (k - 1) * progLen N - 1 = Δ from rfl, hph_eq, hrd_eq]
                  simp only [show ph < progLen N by omega, ↓reduceIte]
                  split_ifs
                  · rcases hfn.2.2.2.2.2.1 with h | h | h | h <;> simp [h]
                  · rfl
                dsimp only [T_sim0, x] at hfromR_none
                by_cases hu0 : u = 0
                · subst hu0; dsimp only [x]; rw [hfromR_none]; simp
                · have hL := hL_clk hu0
                  have hexL : expectedClk (progLen N) Δ (u - 1) = if u - 1 = ph then some (clkTokFamily round).1 else none := by
                    unfold expectedClk; simp only [hph_eq, hrd_eq]; simp [show ph < progLen N by omega]
                  dsimp only [Δ] at hexL
                  dsimp only [T_sim0, x] at hL ⊢
                  rw [hfromR_none]
                  simp only [hu0, decide_false, Bool.not_false, Bool.true_and, hL.1, hL.2, hprev, hexL, ↓reduceIte]
                  by_cases hhit : u - 1 = ph
                  · simp only [hhit, ↓reduceIte, show u = ph + 1 by omega]
                    rcases hfn.2.2.2.2.2.1 with h | h | h | h <;> simp [h]
                  · simp [hhit, show u ≠ ph + 1 by omega]
            · by_cases hph2 : ph = progLen N - 1
              · -- `tokR` at `isE` transitions to `tokPE` at `isE`!
                have hexN : expectedClk (progLen N) (Δ + 1) u = if u = progLen N - 1 then some (clkTokFamily round).2.1 else none := by
                  unfold expectedClk; rw [hdiv1, hmod1]
                  simp [show ¬ (ph + 1 < progLen N) by omega, show ph + 1 = progLen N by omega]
                rw [hexN]
                by_cases huE : u = progLen N - 1
                · have hexC : expectedClk (progLen N) Δ u = some (clkTokFamily round).1 := by
                    unfold expectedClk; simp only [hph_eq, hrd_eq]
                    simp [huE, hph2, show progLen N - 1 < progLen N by omega]
                  dsimp only [Δ] at hexC
                  rw [hexC]
                  simp only [huE, decide_true, ↓reduceIte]
                  have hpe := hfn.2.2.2.2.2.2.2.1
                  rcases hfn.2.2.2.2.2.1 with h | h | h | h <;> (rw [h] at hpe ⊢; exact hpe)
                · simp only [huE, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hfromL : (if (!(decide (u = 0)) &&
                      ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).inp != .hash &&
                       (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.pmeta.isSome &&
                       !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.isStub)) = true
                      then match (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s3.clk with
                        | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                        | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none
                      else none) = none := by
                    dsimp only [T_sim0]
                    by_cases hu0 : u = 0
                    · simp [hu0]
                    · have hL := hL_clk hu0; rw [hL.1, hL.2]
                      simp only [hu0, decide_false, Bool.not_false, Bool.true_and, hprev, ↓reduceIte]
                      unfold expectedClk; simp only [show τ' - (k - 1) * progLen N - 1 = Δ from rfl, hph_eq, hrd_eq]
                      simp [hph2, show u - 1 ≠ progLen N - 1 by omega, show 0 < progLen N by omega]
                  dsimp only [T_sim0, x] at hfromL
                  dsimp only [x]
                  rw [hfromL]
                  have hRs := hR_same; dsimp only [T_sim0, x] at hRs
                  simp only [hRs, show u + 1 < progLen N by omega, decide_true, ↓reduceIte]
                  rw [show (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) by omega,
                      (ih k (u + 1) hk1 hks (by omega)).2]
                  simp only [hprev, ↓reduceIte, Option.orElse_none]
                  unfold expectedClk; simp only [show τ' - (k - 1) * progLen N - 1 = Δ from rfl, hph_eq, hrd_eq]
                  simp only [hph2, show progLen N - 1 < progLen N by omega, ↓reduceIte]
                  by_cases hhit : u + 1 = progLen N - 1
                  · simp only [hhit, ↓reduceIte]
                    rcases hfn.2.2.2.2.2.1 with h | h | h | h <;> simp [h]
                  · simp [hhit]
              · -- `ph ≥ L` and `ph < 2 * L - 1`: `tokPE` (when `ph = L`) or `tokL` (when `ph > L`) moves left to `2 * L - 2 - ph`!
                have hph_ge : progLen N ≤ ph := by omega
                have hexN : expectedClk (progLen N) (Δ + 1) u =
                    if u = 2 * progLen N - 1 - (ph + 1) then some (clkTokFamily round).2.2 else none := by
                  unfold expectedClk; rw [hdiv1, hmod1]
                  simp [show ¬ (ph + 1 < progLen N) by omega, show ¬ (ph + 1 = progLen N) by omega]
                rw [hexN]
                have hexC_notR : ∀ v, v < progLen N →
                    (match expectedClk (progLen N) Δ v with
                      | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                      | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none) = none := by
                  intro v _
                  unfold expectedClk; simp only [hph_eq, hrd_eq]
                  simp only [show ¬ (ph < progLen N) by omega, ↓reduceIte]
                  by_cases hpe : ph = progLen N
                  · simp only [hpe, ↓reduceIte]
                    split_ifs
                    · rcases hfn.2.2.2.2.2.2.1 with h | h | h | h <;> simp [h]
                    · rfl
                  · simp only [hpe, ↓reduceIte]
                    split_ifs
                    · rcases hfn.2.2.2.2.1 with h | h | h | h <;> simp [h]
                    · rfl
                by_cases huE : u = progLen N - 1
                · have hL := hL_clk (by omega)
                  have hC_notR : (match expectedClk (progLen N) Δ u with
                      | some ClkTok.initR => some ClkTok.initPE | some ClkTok.r1R => some ClkTok.r1PE
                      | some ClkTok.r2R => some ClkTok.r2PE | some ClkTok.r3R => some ClkTok.r3PE
                      | _ => if (!(decide (u = 0)) &&
                          ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).inp != .hash &&
                           (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.pmeta.isSome &&
                           !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.isStub)) = true
                        then match (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s3.clk with
                          | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                          | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none
                        else none) = none := by
                    dsimp only [T_sim0]
                    have hrest : (if (!(decide (u = 0)) &&
                        ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
                          (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).inp != .hash &&
                         (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
                          (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).s1.pmeta.isSome &&
                         !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
                          (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).s1.isStub)) = true
                      then match (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1)
                          (T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) + τ')).s3.clk with
                        | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                        | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none
                      else none) = none := by
                      rw [hL.1, hL.2]; simp [show u ≠ 0 by omega, hprev, show τ' - (k - 1) * progLen N - 1 = Δ from rfl,
                        hexC_notR (u - 1) (by omega)]
                    unfold expectedClk; simp only [hph_eq, hrd_eq]
                    simp only [show ¬ (ph < progLen N) by omega, ↓reduceIte]
                    by_cases hpe : ph = progLen N
                    · simp only [hpe, ↓reduceIte]
                      by_cases hhu : u = progLen N - 1
                      · have hif : (if u = progLen N - 1 then some (clkTokFamily round).2.1 else none) = some (clkTokFamily round).2.1 := by simp [hhu]
                        rw [hif]
                        rcases hfn.2.2.2.2.2.2.1 with h | h | h | h <;> (rw [h]; exact hrest)
                      · have hif : (if u = progLen N - 1 then some (clkTokFamily round).2.1 else none) = none := by simp [hhu]
                        rw [hif]; exact hrest
                    · simp only [hpe, ↓reduceIte]
                      by_cases hhu : u = 2 * progLen N - 1 - ph
                      · have hif : (if u = 2 * progLen N - 1 - ph then some (clkTokFamily round).2.2 else none) = some (clkTokFamily round).2.2 := by simp [hhu]
                        rw [hif]
                        rcases hfn.2.2.2.2.1 with h | h | h | h <;> (rw [h]; exact hrest)
                      · have hif : (if u = 2 * progLen N - 1 - ph then some (clkTokFamily round).2.2 else none) = none := by simp [hhu]
                        rw [hif]; exact hrest
                  dsimp only [T_sim0, Δ] at hC_notR
                  simp only [huE, decide_true, ↓reduceIte, show ¬ (progLen N - 1 = 2 * progLen N - 1 - (ph + 1)) by omega]
                  rw [← huE]; exact hC_notR
                · simp only [huE, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hfromL : (if (!(decide (u = 0)) &&
                      ((univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).inp != .hash &&
                       (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.pmeta.isSome &&
                       !(univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s1.isStub)) = true
                      then match (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((x : ℤ) - 1) (T_sim0 + τ')).s3.clk with
                        | some ClkTok.initR => some ClkTok.initR | some ClkTok.r1R => some ClkTok.r1R
                        | some ClkTok.r2R => some ClkTok.r2R | some ClkTok.r3R => some ClkTok.r3R | _ => none
                      else none) = none := by
                    dsimp only [T_sim0]
                    by_cases hu0 : u = 0
                    · simp [hu0]
                    · have hL := hL_clk hu0; rw [hL.1, hL.2]
                      simp [hu0, hprev, show τ' - (k - 1) * progLen N - 1 = Δ from rfl, hexC_notR (u - 1) (by omega)]
                  dsimp only [T_sim0, x] at hfromL
                  dsimp only [x]
                  rw [hfromL]
                  have hRs := hR_same; dsimp only [T_sim0, x] at hRs
                  simp only [Option.orElse_none, hRs, show u + 1 < progLen N by omega, decide_true, ↓reduceIte]
                  rw [show (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) by omega,
                      (ih k (u + 1) hk1 hks (by omega)).2]
                  simp only [hprev, ↓reduceIte]
                  unfold expectedClk; simp only [show τ' - (k - 1) * progLen N - 1 = Δ from rfl, hph_eq, hrd_eq]
                  simp only [show ¬ (ph < progLen N) by omega, ↓reduceIte]
                  by_cases hpe : ph = progLen N
                  · simp only [hpe, ↓reduceIte]
                    by_cases hhit : u + 1 = progLen N - 1
                    · have hif1 : (if u + 1 = progLen N - 1 then some (clkTokFamily round).2.1 else none) = some (clkTokFamily round).2.1 := by simp [hhit]
                      have hif2 : (if u = 2 * progLen N - 1 - (progLen N + 1) then some (clkTokFamily round).2.2 else none) = some (clkTokFamily round).2.2 := by
                        simp [show u = 2 * progLen N - 1 - (progLen N + 1) by omega]
                      rw [hif1, hif2]
                      have hpe' := hfn.2.2.2.2.2.2.2.2.2.1
                      rcases hfn.2.2.2.2.2.2.1 with h | h | h | h <;> (rw [h] at hpe' ⊢; exact hpe')
                    · simp [hhit, show u ≠ 2 * progLen N - 1 - (progLen N + 1) by omega]
                  · simp only [hpe, ↓reduceIte]
                    by_cases hhit : u + 1 = 2 * progLen N - 1 - ph
                    · have hif1 : (if u + 1 = 2 * progLen N - 1 - ph then some (clkTokFamily round).2.2 else none) = some (clkTokFamily round).2.2 := by simp [hhit]
                      have hif2 : (if u = 2 * progLen N - 1 - (ph + 1) then some (clkTokFamily round).2.2 else none) = some (clkTokFamily round).2.2 := by
                        simp [show u = 2 * progLen N - 1 - (ph + 1) by omega]
                      rw [hif1, hif2]
                      have hl' := hfn.2.2.2.2.2.2.2.2.2.2
                      rcases hfn.2.2.2.2.1 with h | h | h | h <;> (rw [h] at hl' ⊢; exact hl')
                    · simp [hhit, show u ≠ 2 * progLen N - 1 - (ph + 1) by omega]

/-! ### Stage 3B: Complete Closed-Form Stage 3 Simulation Invariant -/

/-- Header slot index (`0, 1, 2`) for initial cell symbol (`≠ .hash`). -/
private def targetHdrIdx : StdSym → ℕ
  | .zero => 0 | .one => 1 | _ => 2

/-- Simulated state index `q(k, r) = e(M.compTraj X s k r) ∈ Fin N` (`k = 0, s` give `e M.hashCell`). -/
private def simQ (X : List StdSym) (s k r : ℕ) : Fin N :=
  e (M.compTraj X s (k : ℤ) r)

private theorem simQ_zero (X : List StdSym) (s r : ℕ) :
    simQ M e X s 0 r = e M.hashCell := by
  unfold simQ; rw [Nat.cast_zero, M.compTraj_wall_left]

private theorem simQ_right (X : List StdSym) (s r : ℕ) :
    simQ M e X s s r = e M.hashCell := by
  unfold simQ; rw [M.compTraj_wall_right]

private theorem simQ_init (X : List StdSym) {s k : ℕ} (hk1 : 1 ≤ k) (hks : k < s) :
    simQ M e X s k 0 = e (M.initCell (X.getD (k - 1) .star)) := by
  unfold simQ
  simp only [ComputingMedium.compTraj, evolveZ_zero]
  rw [M.compInit_interior X (s := s) (by omega) (by omega)]
  have : ((k : ℤ) - 1).toNat = k - 1 := by omega
  rw [this]

private theorem simQ_succ (X : List StdSym) (s k r : ℕ) (hk1 : 1 ≤ k) :
    simQ M e X s k (r + 1) =
      e (M.Tr (e.symm (simQ M e X s (k - 1) r),
               e.symm (simQ M e X s k r),
               e.symm (simQ M e X s (k + 1) r))) := by
  unfold simQ
  simp only [ComputingMedium.compTraj, evolveZ_succ, Equiv.symm_apply_apply]
  rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]

/-- Reusable speed-`1/3` probe closed-form formula across all slots matching `want`. -/
private def probeFormula (want : USlotKind → Bool) (u tOff : ℕ) : Option (Fin 3) :=
  if u < progLen N - 1 ∧ want (slotKindOf (u / (2 * N))) then
    let u0 := (u / (2 * N)) * (2 * N)
    let d := u % (2 * N)
    if h : u0 + 3 * d ≤ tOff ∧ tOff < u0 + 3 * d + 3 then
      some ⟨tOff - (u0 + 3 * d), by omega⟩
    else none
  else none

private theorem probeFormula_zero (hN : 2 ≤ N) (want : USlotKind → Bool) (hw0 : want .hdr0 = false) (u : ℕ) :
    probeFormula (N := N) want u 0 = none := by
  unfold probeFormula
  by_cases h1 : u < progLen N - 1 ∧ want (slotKindOf (u / (2 * N))) = true
  · simp only [h1, and_self, ↓reduceIte]
    have hq : 1 ≤ u / (2 * N) := by
      have hne : u / (2 * N) ≠ 0 := by intro h0; rw [h0] at h1; simp [slotKindOf, hw0] at h1
      exact Nat.pos_of_ne_zero hne
    have hmul : 1 * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hq
    have hnot : ¬ ((u / (2 * N)) * (2 * N) + 3 * (u % (2 * N)) ≤ 0 ∧
        0 < (u / (2 * N)) * (2 * N) + 3 * (u % (2 * N)) + 3) := by omega
    simp only [hnot, ↓reduceDIte]
  · simp only [h1, ↓reduceIte]

private theorem probeFormula_hi (hN : 2 ≤ N) (want : USlotKind → Bool) (u tOff : ℕ)
    (ht : progLen N + 4 * N ≤ tOff) :
    probeFormula (N := N) want u tOff = none := by
  unfold probeFormula
  by_cases h1 : u < progLen N - 1 ∧ want (slotKindOf (u / (2 * N))) = true
  · simp only [h1, and_self, ↓reduceIte]
    have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
    have hq_lt : u / (2 * N) < 6 + 4 * N ^ 3 := by
      by_contra hge; push Not at hge
      have h1' : (6 + 4 * N ^ 3) * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hge
      have hdm := Nat.div_add_mod u (2 * N)
      rw [mul_comm (u / (2 * N))] at h1'; omega
    have hu0 : (u / (2 * N)) * (2 * N) + 2 * N ≤ progLen N - 1 := by
      have : (u / (2 * N) + 1) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_le_mul_right _ hq_lt
      rw [Nat.add_mul, one_mul] at this; omega
    have h2N : 0 < 2 * N := by omega
    have hd : u % (2 * N) < 2 * N := Nat.mod_lt u h2N
    have hnot : ¬ ((u / (2 * N)) * (2 * N) + 3 * (u % (2 * N)) ≤ tOff ∧
        tOff < (u / (2 * N)) * (2 * N) + 3 * (u % (2 * N)) + 3) := by omega
    simp only [hnot, ↓reduceDIte]
  · simp only [h1, ↓reduceIte]

/-- Exact 1-tick recurrence for `stepProbe` against `probeFormula` (discharges `probeA`, `probeB`, `probeC`). -/
private theorem stepProbe_probeFormula (want : USlotKind → Bool)
    (hw0 : want .hdr0 = false) (hwE : want .colEnd = false)
    (u tOff : ℕ) (hu : u < progLen N) :
    let mC := expectedMeta M (by omega) e u
    stepProbe true (decide (0 < u)) mC.isStart mC want
      (decide (0 < u ∧ tOff + 1 = u))
      (if 0 < u then probeFormula (N := N) want (u - 1) tOff else none)
      (probeFormula (N := N) want u tOff) =
      probeFormula (N := N) want u (tOff + 1) := by
  dsimp only
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  by_cases huE : u = progLen N - 1
  · subst huE
    have hm : (expectedMeta M (by omega) e (progLen N - 1)).slotKind = .colEnd := by
      unfold expectedMeta; simp
    simp [stepProbe, probeFormula, hm, hwE]
  · have hult : u < progLen N - 1 := by omega
    have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
    have hq_lt : u / (2 * N) < 6 + 4 * N ^ 3 := by
      by_contra hge; push Not at hge
      have h1 : (6 + 4 * N ^ 3) * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hge
      have hdm := Nat.div_add_mod u (2 * N); rw [mul_comm (u / (2 * N))] at h1; omega
    have hd_lt : u % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
    have hu_eq : (u / (2 * N)) * (2 * N) + u % (2 * N) = u := by
      have := Nat.div_add_mod u (2 * N); linarith
    have hms := expectedMeta_slot M hN e (u / (2 * N)) (u % (2 * N)) hq_lt hd_lt
    dsimp only at hms; rw [hu_eq] at hms
    unfold stepProbe
    simp only [Bool.not_true, Bool.false_or, hms.2.2.2.2.1]
    by_cases hwant : want (slotKindOf (u / (2 * N))) = true
    · have hq_pos : 1 ≤ u / (2 * N) := by
        have hne : u / (2 * N) ≠ 0 := by intro h0; rw [h0] at hwant; simp [slotKindOf, hw0] at hwant
        exact Nat.pos_of_ne_zero hne
      have hu_pos : 0 < u := by
        have : 1 * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hq_pos
        omega
      have hisS : (expectedMeta M (by omega) e u).isStart = false := by
        rw [hms.1]; exact decide_eq_false (by omega)
      simp only [hwant, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hms.2.2.2.1, hisS,
                 Bool.not_false, Bool.true_and, hu_pos, decide_true]
      by_cases hd0 : u % (2 * N) = 0
      · have hu0_eq : (u / (2 * N)) * (2 * N) = u := by omega
        simp only [hd0, decide_true, ↓reduceIte]
        by_cases hhit : tOff + 1 = u
        · simp only [hhit, decide_true, ↓reduceIte]
          unfold probeFormula; simp [hult, hwant, hu0_eq, hd0, hhit]
        · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
          unfold probeFormula; simp only [hult, hwant, and_self, ↓reduceIte, hu0_eq, hd0, mul_zero, add_zero]
          by_cases h0 : tOff = u
          · subst h0; simp only [le_refl, show tOff < tOff + 3 by omega, show tOff ≤ tOff + 1 by omega,
              show tOff + 1 < tOff + 3 by omega, and_self, ↓reduceDIte, Nat.sub_self]
            exact congrArg some (Fin.ext (by dsimp; omega))
          · by_cases h1 : tOff = u + 1
            · subst h1
              simp only [show u ≤ u + 1 by omega, show u + 1 < u + 3 by omega,
                         show u ≤ u + 1 + 1 by omega, show u + 1 + 1 < u + 3 by omega, and_self, ↓reduceDIte]
              have hs1 : u + 1 - u = 1 := by omega
              simp only [hs1]; exact congrArg some (Fin.ext (by dsimp; omega))
            · by_cases h2 : tOff = u + 2
              · subst h2
                simp only [show u ≤ u + 2 by omega, show u + 2 < u + 3 by omega,
                           show ¬ (u ≤ u + 2 + 1 ∧ u + 2 + 1 < u + 3) by omega, and_self, ↓reduceDIte]
                have hs2 : u + 2 - u = 2 := by omega
                simp only [hs2]; rfl
              · have ha : ¬ (u ≤ tOff ∧ tOff < u + 3) := by omega
                have hb : ¬ (u ≤ tOff + 1 ∧ tOff + 1 < u + 3) := by omega
                simp only [ha, hb, ↓reduceDIte]; rfl
      · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hd_ge1 : 1 ≤ u % (2 * N) := by omega
        have h2N : 0 < 2 * N := by omega
        have hum_div : (u - 1) / (2 * N) = u / (2 * N) := by
          have : u - 1 = (u % (2 * N) - 1) + (2 * N) * (u / (2 * N)) := by
            rw [mul_comm (2 * N)]; omega
          rw [this, Nat.add_mul_div_left _ _ h2N, Nat.div_eq_of_lt (by omega), zero_add]
        have hum_mod : (u - 1) % (2 * N) = u % (2 * N) - 1 := by
          have : u - 1 = (u % (2 * N) - 1) + (2 * N) * (u / (2 * N)) := by
            rw [mul_comm (2 * N)]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        let a := (u / (2 * N)) * (2 * N) + 3 * (u % (2 * N))
        have hC_eq : probeFormula (N := N) want u tOff =
            if h : a ≤ tOff ∧ tOff < a + 3 then some ⟨tOff - a, by omega⟩ else none := by
          unfold probeFormula; simp [hult, hwant, a]
        have hN_eq : probeFormula (N := N) want u (tOff + 1) =
            if h : a ≤ tOff + 1 ∧ tOff + 1 < a + 3 then some ⟨tOff + 1 - a, by omega⟩ else none := by
          unfold probeFormula; simp [hult, hwant, a]
        have hL_eq : probeFormula (N := N) want (u - 1) tOff =
            if h : a - 3 ≤ tOff ∧ tOff < a then some ⟨tOff - (a - 3), by omega⟩ else none := by
          unfold probeFormula
          dsimp only
          have h1 : u - 1 < progLen N - 1 := by omega
          have h2 : u / (2 * N) * (2 * N) + 3 * ((u - 1) % (2 * N)) = a - 3 := by
            rw [hum_mod]; dsimp [a]; omega
          have h3 : a - 3 + 3 = a := by dsimp [a]; omega
          simp only [h1, hum_div, hwant, and_self, ↓reduceIte, h2, h3]
        rw [hC_eq, hN_eq, hL_eq]
        by_cases h0 : tOff = a
        · subst h0
          simp only [le_refl, show a < a + 3 by omega, show a ≤ a + 1 by omega,
                     show a + 1 < a + 3 by omega, and_self, ↓reduceDIte, Nat.sub_self]
          exact congrArg some (Fin.ext (by dsimp; omega))
        · by_cases h1 : tOff = a + 1
          · subst h1
            simp only [show a ≤ a + 1 by omega, show a + 1 < a + 3 by omega,
                       show a ≤ a + 1 + 1 by omega, show a + 1 + 1 < a + 3 by omega, and_self, ↓reduceDIte]
            have hs1 : a + 1 - a = 1 := by omega
            simp only [hs1]; exact congrArg some (Fin.ext (by dsimp; omega))
          · by_cases h2 : tOff = a + 2
            · subst h2
              simp only [show a ≤ a + 2 by omega, show a + 2 < a + 3 by omega,
                         show ¬ (a ≤ a + 2 + 1 ∧ a + 2 + 1 < a + 3) by omega,
                         show ¬ (a - 3 ≤ a + 2 ∧ a + 2 < a) by omega, and_self, ↓reduceDIte]
              have hs2 : a + 2 - a = 2 := by omega
              simp only [hs2]; simp
            · by_cases hm1 : tOff + 1 = a
              · have ha_ge3 : 3 ≤ a := by dsimp [a]; omega
                have hna : ¬ (a ≤ tOff ∧ tOff < a + 3) := by omega
                have hl : a - 3 ≤ tOff ∧ tOff < a := by omega
                have hsub : tOff - (a - 3) = 2 := by omega
                simp [hna, hl, hsub, hm1]
              · have hna : ¬ (a ≤ tOff ∧ tOff < a + 3) := by omega
                have hnb : ¬ (a ≤ tOff + 1 ∧ tOff + 1 < a + 3) := by omega
                simp only [hna, hnb, ↓reduceDIte]
                by_cases hl : a - 3 ≤ tOff ∧ tOff < a
                · have hne2 : tOff - (a - 3) ≠ 2 := by dsimp [a] at *; omega
                  simp [hl, Fin.ext_iff, hne2]
                · simp only [hl, ↓reduceDIte]; rfl
    · simp only [hwant, Bool.not_false, ↓reduceIte]
      unfold probeFormula; simp [hult, hwant]

/-- Exact `EvalTok` carried by `evalW` at offset `u < L` during Round 3 of step `r`. -/
private def evalStepTok (a b c : Fin N) (u : ℕ) : EvalTok :=
  if u < 12 * N then .step false false false
  else if u < progLen N - 1 then
    let sIdx := u / (2 * N)
    let rem := u % (2 * N)
    let m := (sIdx - 6) / 4
    let sub := (sIdx - 6) % 4
    let am : Fin N := ⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩
    let bm : Fin N := ⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩
    let cm : Fin N := ⟨m % N, Nat.mod_lt _ (by omega)⟩
    match sub with
    | 0 =>
      if rem = 0 then
        if m = 0 then .step false false false
        else
          let m' := m - 1
          let am' : Fin N := ⟨(m' / (N * N)) % N, Nat.mod_lt _ (by omega)⟩
          let bm' : Fin N := ⟨(m' / N) % N, Nat.mod_lt _ (by omega)⟩
          let cm' : Fin N := ⟨m' % N, Nat.mod_lt _ (by omega)⟩
          .step (am' == a) (bm' == b) (cm' == c)
      else .step (am == a && decide (2 * am.1 < rem)) false false
    | 1 => .step (am == a) (bm == b && decide (2 * bm.1 < rem)) false
    | 2 => .step (am == a) (bm == b) (cm == c && decide (2 * cm.1 < rem))
    | _ => .step (am == a) (bm == b) (cm == c)
  else
    let m' := N ^ 3 - 1
    let am' : Fin N := ⟨(m' / (N * N)) % N, Nat.mod_lt _ (by omega)⟩
    let bm' : Fin N := ⟨(m' / N) % N, Nat.mod_lt _ (by omega)⟩
    let cm' : Fin N := ⟨m' % N, Nat.mod_lt _ (by omega)⟩
    .step (am' == a) (bm' == b) (cm' == c)

/-- Uniqueness of the matching `tblD` slot in `evalStepTok`: `wantCurBounce` fires on
`evalStepTok a b c u` iff `u` lies in `[uD, uD + 2*N)` where `uD = (6 + 4 * tripleIdx a b c + 3) * (2 * N)`. -/
private theorem wantCurBounce_evalStepTok (a b c : Fin N) (u : ℕ) (hu : u < progLen N) :
    let uD := (6 + 4 * tripleIdx a b c + 3) * (2 * N)
    wantCurBounce (some (evalStepTok hN a b c u)) (expectedMeta M (by omega) e u).slotKind =
      decide (uD ≤ u ∧ u < uD + 2 * N) := by
  intro uD
  have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
  have huD_lt : uD + 2 * N ≤ progLen N - 1 := by
    have htr := tripleIdx_lt a b c
    have h1 : (6 + 4 * tripleIdx a b c + 4) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (6 + 4 * tripleIdx a b c + 3) * (2 * N) + 2 * N = (6 + 4 * tripleIdx a b c + 4) * (2 * N) := by
      have := Nat.add_mul (6 + 4 * tripleIdx a b c + 3) 1 (2 * N)
      rw [one_mul] at this; exact this.symm
    dsimp [uD]; omega
  by_cases huE : u = progLen N - 1
  · subst huE
    have hm : (expectedMeta M (by omega) e (progLen N - 1)).slotKind = .colEnd := by
      unfold expectedMeta; simp
    rw [hm]
    have hnot : ¬ (uD ≤ progLen N - 1 ∧ progLen N - 1 < uD + 2 * N) := by omega
    have hw_col : ∀ t, wantCurBounce (some t) .colEnd = false := fun t => by
      cases t with
      | init s => cases s <;> rfl
      | step a b c => cases a <;> cases b <;> cases c <;> rfl
    simp [hw_col, hnot]
  · have hult : u < progLen N - 1 := by omega
    have hq_lt : u / (2 * N) < 6 + 4 * N ^ 3 := by
      by_contra hge; push Not at hge
      have h1 : (6 + 4 * N ^ 3) * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hge
      have hdm := Nat.div_add_mod u (2 * N); rw [mul_comm (u / (2 * N))] at h1; omega
    have hd_lt : u % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
    have hu_eq : (u / (2 * N)) * (2 * N) + u % (2 * N) = u := by
      have := Nat.div_add_mod u (2 * N); linarith
    have hsk : (expectedMeta M (by omega) e u).slotKind = slotKindOf (u / (2 * N)) := by
      have := (expectedMeta_slot M hN e (u / (2 * N)) (u % (2 * N)) hq_lt hd_lt).2.2.2.2.1
      rwa [hu_eq] at this
    rw [hsk]
    by_cases h12 : u < 12 * N
    · have hq6 : u / (2 * N) < 6 := by
        by_contra hge; push Not at hge
        have : 6 * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hge
        omega
      have hnot : ¬ (uD ≤ u ∧ u < uD + 2 * N) := by
        have : 12 * N ≤ uD := by dsimp [uD]; nlinarith
        omega
      simp [evalStepTok, h12, wantCurBounce, hnot]
    · have hq6 : 6 ≤ u / (2 * N) := by
        by_contra hlt; push Not at hlt
        have : (u / (2 * N) + 1) * (2 * N) ≤ 6 * (2 * N) := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, one_mul] at this; omega
      have hs_eq : u / (2 * N) = (u / (2 * N) - 6) + 6 := by omega
      have hsk' : slotKindOf (u / (2 * N)) =
          match (u / (2 * N) - 6) % 4 with
          | 0 => .tblA | 1 => .tblB | 2 => .tblC | _ => .tblD := by
        rw [hs_eq]; rfl
      have h4 : (u / (2 * N) - 6) % 4 = 0 ∨ (u / (2 * N) - 6) % 4 = 1 ∨
                (u / (2 * N) - 6) % 4 = 2 ∨ (u / (2 * N) - 6) % 4 = 3 := by omega
      have hdiv_iff : (uD ≤ u ∧ u < uD + 2 * N) ↔ u / (2 * N) = 6 + 4 * tripleIdx a b c + 3 := by
        dsimp [uD]
        constructor
        · intro ⟨hlo, hhi⟩
          have h1 : (6 + 4 * tripleIdx a b c + 3) * (2 * N) ≤ u := hlo
          have h2 : u < (6 + 4 * tripleIdx a b c + 3 + 1) * (2 * N) := by rw [Nat.add_mul, one_mul]; exact hhi
          exact Nat.div_eq_of_lt_le h1 (by linarith)
        · intro hdiv; rw [← hdiv]; omega
      have hw_nonD : ∀ t sk, sk = .tblA ∨ sk = .tblB ∨ sk = .tblC → wantCurBounce (some t) sk = false := by
        intro t sk hsk'
        cases t with
        | init s => cases s <;> rcases hsk' with rfl | rfl | rfl <;> rfl
        | step x y z => cases x <;> cases y <;> cases z <;> rcases hsk' with rfl | rfl | rfl <;> rfl
      rcases h4 with hsub | hsub | hsub | hsub
      · have hnot : ¬ (uD ≤ u ∧ u < uD + 2 * N) := by rw [hdiv_iff]; omega
        rw [hsk']; simp only [hsub, hw_nonD _ .tblA (Or.inl rfl), hnot, decide_false]
      · have hnot : ¬ (uD ≤ u ∧ u < uD + 2 * N) := by rw [hdiv_iff]; omega
        rw [hsk']; simp only [hsub, hw_nonD _ .tblB (Or.inr (Or.inl rfl)), hnot, decide_false]
      · have hnot : ¬ (uD ≤ u ∧ u < uD + 2 * N) := by rw [hdiv_iff]; omega
        rw [hsk']; simp only [hsub, hw_nonD _ .tblC (Or.inr (Or.inr rfl)), hnot, decide_false]
      · simp only [evalStepTok, h12, hult, hsk', hsub, ↓reduceIte, wantCurBounce]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        rw [hdiv_iff]
        let m := (u / (2 * N) - 6) / 4
        have hm_lt : m < N ^ 3 := by dsimp [m]; omega
        have hdm4 : u / (2 * N) = 6 + 4 * m + 3 := by dsimp [m]; omega
        have hm_eq : m = tripleIdx a b c ↔
            (⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = a ∧
            (⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = b ∧
            (⟨m % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = c := by
          constructor
          · intro hm; rw [hm]
            have hbc : b.1 * N + c.1 < N * N := by nlinarith [b.2, c.2]
            have h1 : tripleIdx a b c / (N * N) = a.1 := by
              unfold tripleIdx
              rw [add_assoc, show a.1 * (N * N) + (b.1 * N + c.1) = (b.1 * N + c.1) + (N * N) * a.1 by ring,
                  Nat.add_mul_div_left _ _ (by nlinarith), Nat.div_eq_of_lt hbc, zero_add]
            have h2 : tripleIdx a b c / N = a.1 * N + b.1 := by
              unfold tripleIdx
              rw [show a.1 * (N * N) + b.1 * N + c.1 = c.1 + N * (a.1 * N + b.1) by ring,
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt c.2, zero_add]
            have h3 : tripleIdx a b c % N = c.1 := by
              unfold tripleIdx
              rw [show a.1 * (N * N) + b.1 * N + c.1 = c.1 + N * (a.1 * N + b.1) by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
            refine ⟨Fin.ext (by simp [h1, Nat.mod_eq_of_lt a.2]),
                    Fin.ext (by simp [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]),
                    Fin.ext (by simp [h3])⟩
          · rintro ⟨ha, hb, hc⟩
            have ha' : (m / (N * N)) % N = a.1 := congrArg Fin.val ha
            have hb' : (m / N) % N = b.1 := congrArg Fin.val hb
            have hc' : m % N = c.1 := congrArg Fin.val hc
            have hq2 : m / (N * N) < N := by
              by_contra hge; push Not at hge
              have h1 : N * (N * N) ≤ (m / (N * N)) * (N * N) := Nat.mul_le_mul_right _ hge
              have hdm := Nat.div_add_mod m (N * N)
              have hpow : N ^ 3 = N * (N * N) := by ring
              rw [mul_comm (m / (N * N))] at h1; omega
            have ha'' : m / (N * N) = a.1 := by rwa [Nat.mod_eq_of_lt hq2] at ha'
            have hdm1 := Nat.div_add_mod m N
            have hdm2 := Nat.div_add_mod (m / N) N
            have hdiv2 : (m / N) / N = m / (N * N) := by rw [Nat.div_div_eq_div_mul]
            unfold tripleIdx; rw [← ha'', ← hb', ← hc', ← hdiv2]; nlinarith
        have hdm4' : (u / (2 * N) = 6 + 4 * tripleIdx a b c + 3) ↔ m = tripleIdx a b c := by omega
        rw [hdm4', hm_eq]
        cases hA : ((⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == a) <;>
        cases hB : ((⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == b) <;>
        cases hC : ((⟨m % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == c)
        all_goals
          simp only [beq_iff_eq, beq_eq_false_iff_ne] at hA hB hC
          simp [hA, hB, hC]

/-- Complete closed-form `S3State` of colony `k` (`1 ≤ k ≤ s - 1`), offset `u < L`, at Stage-3
tick `τ : ℕ` (time `T_sim0 + τ`). -/
private def s3Exact (X : List StdSym) (s k u τ : ℕ) : S3State :=
  let L := progLen N
  let x := (k - 1) * L + 1 + u
  let goInitR := decide (x = τ)
  if τ ≤ (k - 1) * L then
    { s3Blank with goInitR := goInitR }
  else
    let Δ := τ - (k - 1) * L - 1
    let clk := expectedClk L Δ u
    let qH := e M.hashCell
    if Δ < 2 * L then
      -- Init round (`0 ≤ Δ < 2 * L`)
      let sym := X.getD (k - 1) .star
      let q0 := simQ M e X s k 0
      let u0 := targetHdrIdx sym * (2 * N)
      let curState :=
        if targetHdrIdx sym = 0 then decide (u = 2 * q0.1 ∧ 2 * q0.1 < Δ)
        else decide (u = 2 * q0.1 ∧ 2 * u0 + 2 * q0.1 < Δ)
      let tokBaseL := decide (0 < targetHdrIdx sym ∧ u < u0 ∧ Δ = 2 * u0 - u)
      let tokBaseR := decide (0 < targetHdrIdx sym ∧ 1 ≤ u ∧ u < 2 * N ∧ Δ = 2 * u0 + u)
      let tokValL  := decide (0 < targetHdrIdx sym ∧ u < u0 + 2 * q0.1 ∧ Δ = 2 * u0 + 4 * q0.1 - u)
      let tokHBaseL := decide (u < 6 * N ∧ Δ = 12 * N - u)
      let tokHBaseR := decide (1 ≤ u ∧ u < 2 * N ∧ Δ = 12 * N + u)
      let tokHValL  := decide (u < 6 * N + 2 * qH.1 ∧ Δ = 12 * N + 4 * qH.1 - u)
      let hashMark  := decide (u = 2 * qH.1 ∧ 12 * N + 2 * qH.1 < Δ)
      let evalW     := if u = Δ then some (.init sym) else none
      { s3Blank with
        goInitR := goInitR, clk := clk, curState := curState, hashMark := hashMark,
        evalW := evalW, tokBaseL := tokBaseL, tokBaseR := tokBaseR, tokValL := tokValL,
        tokHBaseL := tokHBaseL, tokHBaseR := tokHBaseR, tokHValL := tokHValL }
    else
      -- Simulated step `r` (`Δ = 2 * L + r * (6 * L) + δ`, `0 ≤ δ < 6 * L`)
      let r := (Δ - 2 * L) / (6 * L)
      let δ := (Δ - 2 * L) % (6 * L)
      let a := simQ M e X s (k - 1) r
      let b := simQ M e X s k r
      let c := simQ M e X s (k + 1) r
      let d := simQ M e X s k (r + 1)
      let uD := (6 + 4 * tripleIdx a b c + 3) * (2 * N)
      let ob := symToBits (M.output (e.symm b))
      let ping := decide (0 < b.1 ∧ u < 2 * N ∧ δ = u)
      let echo := decide (0 < b.1 ∧ 1 ≤ u ∧ u < 2 * b.1 ∧ δ = 4 * b.1 - u)
      let pingH : Option Bool :=
        if k = 1 ∧ 0 < qH.1 ∧ u < 2 * N ∧ δ = u then some true
        else if k = s - 1 ∧ 0 < qH.1 ∧ u < 2 * N ∧ δ = 2 * L + u then some false
        else none
      let echoH : Option Bool :=
        if k = 1 ∧ 0 < qH.1 ∧ 1 ≤ u ∧ u < 2 * qH.1 ∧ δ = 4 * qH.1 - u then some true
        else if k = s - 1 ∧ 0 < qH.1 ∧ 1 ≤ u ∧ u < 2 * qH.1 ∧ δ = 2 * L + 4 * qH.1 - u then some false
        else none
      let txBaseR := decide (k < s - 1 ∧ δ = u)
      let txValR  := decide (k < s - 1 ∧ δ = 4 * b.1 + u)
      let txBaseL := if u = 0 then decide (1 < k ∧ δ = 0) else decide (k < s - 1 ∧ δ = 2 * L - u)
      let txValL  := if u = 0 then decide (1 < k ∧ δ = 4 * b.1) else decide (k < s - 1 ∧ δ = 2 * L + 4 * c.1 - u)
      let baseA := decide (δ = u)
      let valA  := decide (δ = 4 * a.1 + u)
      let probeA := probeFormula (N := N) (· == .tblA) u δ
      let baseB := decide (δ = u)
      let valB : Option OutCarry :=
        if δ = 4 * b.1 + u then
          some ⟨decide (8 * N + 2 * b.1 < u) && ob.1, decide (10 * N + 2 * b.1 < u) && ob.2⟩
        else none
      let probeB := probeFormula (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) u δ
      let baseC := decide (δ = 2 * L + u)
      let valC  := decide (δ = 2 * L + 4 * c.1 + u)
      let probeC := if 2 * L ≤ δ then probeFormula (N := N) (· == .tblC) u (δ - 2 * L) else none
      let hitA := decide (u < L - 1 ∧ slotKindOf (u / (2 * N)) = .tblA ∧ u % 2 = 0 ∧
        (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * a.1 ∧
        4 * a.1 + u < δ ∧ δ ≤ 4 * L + u)
      let hitB := decide (u < L - 1 ∧ slotKindOf (u / (2 * N)) = .tblB ∧ u % 2 = 0 ∧
        (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * b.1 ∧
        4 * b.1 + u < δ ∧ δ ≤ 4 * L + u)
      let hitC := decide (u < L - 1 ∧ slotKindOf (u / (2 * N)) = .tblC ∧ u % 2 = 0 ∧
        (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * c.1 ∧
        2 * L + 4 * c.1 + u < δ ∧ δ ≤ 4 * L + u)
      let evalW := if δ = 4 * L + u then some (evalStepTok hN a b c u) else none
      let tokBaseL := decide (u < uD ∧ δ = 4 * L + 2 * uD - u)
      let tokBaseR := decide (1 ≤ u ∧ u < 2 * N ∧ δ = 4 * L + 2 * uD + u)
      let tokValL  := decide (u < uD + 2 * d.1 ∧ δ = 4 * L + 2 * uD + 4 * d.1 - u)
      let curState :=
        if δ ≤ 4 * L + u then decide (u = 2 * b.1)
        else decide (u = 2 * d.1 ∧ 4 * L + 2 * uD + 2 * d.1 < δ)
      let hashMark := decide (u = 2 * qH.1)
      ⟨goInitR, clk, curState, hashMark, ping, echo, pingH, echoH,
       baseA, valA, probeA, baseB, valB, probeB, baseC, valC, probeC,
       txBaseR, txValR, txBaseL, txValL, hitA, hitB, hitC, evalW,
       tokBaseL, tokBaseR, tokValL, false, false, false⟩

/-- Header/slot-kind characterizations of `expectedMeta` on `[0, L)`. -/
private theorem expectedMeta_slotKind_eq (u : ℕ) (hu : u < progLen N) :
    (expectedMeta M (by omega) e u).slotKind =
      if u < progLen N - 1 then slotKindOf (u / (2 * N)) else .colEnd := by
  unfold expectedMeta; split_ifs <;> rfl

private theorem expectedMeta_hdr0_iff (u : ℕ) (hu : u < progLen N) :
    (expectedMeta M (by omega) e u).slotKind = .hdr0 ↔ u < 2 * N := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  rw [expectedMeta_slotKind_eq M hN e u hu]
  by_cases hlt : u < progLen N - 1
  · simp only [hlt, ↓reduceIte]
    have h2N : 0 < 2 * N := by omega
    constructor
    · intro hsk
      by_contra hge; push Not at hge
      have hq : 1 ≤ u / (2 * N) := (Nat.le_div_iff_mul_le h2N).mpr (by omega)
      cases hq' : u / (2 * N) with
      | zero => omega
      | succ k =>
        rw [hq'] at hsk
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp [slotKindOf] at hsk
        | k' + 5 =>
          simp only [slotKindOf] at hsk
          have h4 : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
          rcases h4 with h | h | h | h <;> simp [h] at hsk
    · intro hlt2
      rw [Nat.div_eq_of_lt hlt2]; rfl
  · simp only [hlt, ↓reduceIte]
    have hL : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
    constructor
    · intro h; cases h
    · intro h; omega

private theorem expectedMeta_slot_match (sIdx : ℕ) (hsIdx : sIdx < 6) (u : ℕ) (hu : u < progLen N) :
    (expectedMeta M (by omega) e u).slotKind = slotKindOf sIdx ↔
      sIdx * (2 * N) ≤ u ∧ u < sIdx * (2 * N) + 2 * N := by
  have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
  have hs_lt : (sIdx + 1) * (2 * N) ≤ progLen N - 1 := by
    have : (sIdx + 1) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [expectedMeta_slotKind_eq M hN e u hu]
  have h2N : 0 < 2 * N := by omega
  have hiff_div : sIdx * (2 * N) ≤ u ∧ u < sIdx * (2 * N) + 2 * N ↔ u / (2 * N) = sIdx := by
    constructor
    · intro ⟨hlo, hhi⟩
      exact Nat.div_eq_of_lt_le hlo (by linarith [Nat.add_mul sIdx 1 (2 * N)])
    · intro hdiv
      have hdm := Nat.div_add_mod u (2 * N)
      have hmod := Nat.mod_lt u h2N
      rw [hdiv, mul_comm] at hdm; omega
  rw [hiff_div]
  by_cases hlt : u < progLen N - 1
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro hsk
      have hcases : u / (2 * N) < 6 ∨ 6 ≤ u / (2 * N) := by omega
      rcases hcases with hq6 | hq6
      · interval_cases hq : u / (2 * N) <;> interval_cases sIdx <;> simp [slotKindOf] at hsk ⊢
      · have h6 : u / (2 * N) = (u / (2 * N) - 6) + 6 := by omega
        rw [h6] at hsk; simp only [slotKindOf] at hsk
        have h4 : (u / (2 * N) - 6) % 4 = 0 ∨ (u / (2 * N) - 6) % 4 = 1 ∨
                  (u / (2 * N) - 6) % 4 = 2 ∨ (u / (2 * N) - 6) % 4 = 3 := by omega
        rcases h4 with h | h | h | h <;> (rw [h] at hsk; interval_cases sIdx <;> simp [slotKindOf] at hsk)
    · intro h; rw [h]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; interval_cases sIdx <;> simp [slotKindOf] at h
    · intro hdiv
      have hdm := Nat.div_add_mod u (2 * N)
      have hmod := Nat.mod_lt u h2N
      rw [hdiv, mul_comm] at hdm
      have : (sIdx + 1) * (2 * N) = sIdx * (2 * N) + 2 * N := by rw [Nat.add_mul, one_mul]
      omega

private theorem expectedMeta_oneHot_iff (sIdx : ℕ) (hsIdx : sIdx < 6 + 4 * N ^ 3) (q : Fin N)
    (hfun : slotFun M (by omega) e sIdx = fun j => j == q)
    (u : ℕ) (hlo : sIdx * (2 * N) ≤ u) (hhi : u < sIdx * (2 * N) + 2 * N) :
    let m := expectedMeta M (by omega) e u
    m.isSlotStart = decide (u = sIdx * (2 * N)) ∧
    (m.isEven && m.progBit) = decide (u = sIdx * (2 * N) + 2 * q.1) := by
  have hd_lt : u - sIdx * (2 * N) < 2 * N := by omega
  have hu_eq : sIdx * (2 * N) + (u - sIdx * (2 * N)) = u := by omega
  have hms := expectedMeta_slot M hN e sIdx (u - sIdx * (2 * N)) hsIdx hd_lt
  dsimp only at hms; rw [hu_eq] at hms
  refine ⟨by rw [hms.2.2.2.1]; apply Bool.eq_iff_iff.mpr; simp; omega, ?_⟩
  apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hms.2.2.1, decide_eq_true_eq]
  constructor
  · rintro ⟨hev, hpb⟩
    have hj_lt : (u - sIdx * (2 * N)) / 2 < N := by omega
    have hpb' := hms.2.2.2.2.2 ⟨(u - sIdx * (2 * N)) / 2, hj_lt⟩ (by dsimp; omega)
    rw [hpb', hfun] at hpb
    have hq_eq : (⟨(u - sIdx * (2 * N)) / 2, hj_lt⟩ : Fin N) = q := beq_iff_eq.mp hpb
    have := congrArg Fin.val hq_eq; dsimp at this; omega
  · intro huq
    have hq := q.2
    have hev : (u - sIdx * (2 * N)) % 2 = 0 := by omega
    have hpb' := hms.2.2.2.2.2 q (by omega)
    rw [hpb', hfun]; exact ⟨hev, by simp⟩

/-- Neighborhood context of `stepS3` at colony `k` (`1 ≤ k ≤ s - 1`), offset `u < L`, tick `τ`. -/
private structure S3Nb (X : List StdSym) (s k u τ : ℕ) (rL rC rR : UnivCell) : Prop where
  s1C     : rC.s1 = s1Fixed M hN e s ((k - 1) * progLen N + 1 + u)
  goC     : rC.s2.goSimL.isSome = decide ((k - 1) * progLen N + 1 + u = 1 ∧ τ = 0)
  initC   : u = 0 → rC.s2.colInitX = some (X.getD (k - 1) .star)
  s3C     : rC.s3 = s3Exact M hN e X s k u τ
  nbL_in  : 0 < u → rL.inp ≠ .hash ∧ rL.s1 = s1Fixed M hN e s ((k - 1) * progLen N + 1 + (u - 1)) ∧
              rL.s3 = s3Exact M hN e X s k (u - 1) τ
  nbL_w   : u = 0 → k = 1 → rL.inp = .hash
  nbL_col : u = 0 → 1 < k → rL.inp ≠ .hash ∧ rL.s1 = s1Fixed M hN e s ((k - 2) * progLen N + 1 + (progLen N - 1)) ∧
              rL.s3 = s3Exact M hN e X s (k - 1) (progLen N - 1) τ
  nbR_in  : u + 1 < progLen N → rR.inp ≠ .hash ∧ rR.s1 = s1Fixed M hN e s ((k - 1) * progLen N + 1 + (u + 1)) ∧
              rR.s3 = s3Exact M hN e X s k (u + 1) τ
  nbR_st  : u + 1 = progLen N → k = s - 1 → rR.s1.isStub = true ∧ rR.s3 = s3Blank
  nbR_col : u + 1 = progLen N → k < s - 1 → rR.inp ≠ .hash ∧ rR.s1 = s1Fixed M hN e s (k * progLen N + 1 + 0) ∧
              rR.s3 = s3Exact M hN e X s (k + 1) 0 τ

/-- Precomputed boolean flags of `stepS3` from `S3Nb`. -/
private theorem S3Nb.flags {X : List StdSym} {s k u τ : ℕ} {rL rC rR : UnivCell}
    (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (hu : u < progLen N)
    (hnb : S3Nb M hN e X s k u τ rL rC rR) :
    (rC.s1.pmeta.isSome && !rC.s1.isStub) = true ∧
    rC.s1.pmeta.getD defaultMeta = expectedMeta M (by omega) e u ∧
    rC.s1.isFirstCol = decide (k = 1) ∧
    rC.s1.isLastCol = decide (k = s - 1) ∧
    (expectedMeta M (by omega) e u).isStart = decide (u = 0) ∧
    (expectedMeta M (by omega) e u).isEnd = decide (u = progLen N - 1) ∧
    (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub) = decide (0 < u ∨ 1 < k) ∧
    (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = decide (u + 1 < progLen N ∨ k < s - 1) ∧
    (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
      !(rR.s1.pmeta.getD defaultMeta).isStart) = decide (u + 1 < progLen N) ∧
    (0 < u → rL.s1.pmeta.getD defaultMeta = expectedMeta M (by omega) e (u - 1)) ∧
    (u + 1 < progLen N → rR.s1.pmeta.getD defaultMeta = expectedMeta M (by omega) e (u + 1)) := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hpC := colPos_props M hN e hs hk1 hks hu
  dsimp only at hpC
  have hs1C : rC.s1 = s1Fixed M hN e s ((k - 1) * progLen N + 1 + u) := hnb.s1C
  have hisS : (expectedMeta M (by omega) e u).isStart = decide (u = 0) := by
    have := expectedMeta_isStart_iff M hN e (x := u + 1)
    simpa [Nat.mod_eq_of_lt hu] using this
  have hisE : (expectedMeta M (by omega) e u).isEnd = decide (u = progLen N - 1) := by
    have := expectedMeta_isEnd_iff M hN e (x := u + 1) (by omega)
    have hmod : (u + 1) % progLen N = 0 ↔ u = progLen N - 1 := by
      by_cases h : u = progLen N - 1
      · subst h; rw [show progLen N - 1 + 1 = progLen N by omega, Nat.mod_self]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [Nat.mod_eq_of_lt hu, hmod] using this
  refine ⟨by rw [hs1C, hpC.2.2.2.2.2]; rfl, by rw [hs1C, hpC.2.2.2.2.2]; rfl,
          by rw [hs1C, hpC.2.2.2.2.2], by rw [hs1C, hpC.2.2.2.2.2], hisS, hisE, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hu0 : 0 < u
    · obtain ⟨hne, hs1, _⟩ := hnb.nbL_in hu0
      have hpL := colPos_props M hN e hs hk1 hks (u := u - 1) (by omega)
      dsimp only at hpL
      rw [hs1, hpL.2.2.2.2.2]; simp [hne, hu0]
    · have hu' : u = 0 := by omega
      by_cases hk : k = 1
      · rw [hnb.nbL_w hu' hk]; simp [hu', hk]
      · obtain ⟨hne, hs1, _⟩ := hnb.nbL_col hu' (by omega)
        have hpL := colPos_props M hN e hs (k := k - 1) (u := progLen N - 1) (by omega) (by omega) (by omega)
        dsimp only at hpL
        rw [show k - 1 - 1 = k - 2 by omega] at hpL
        rw [hs1, hpL.2.2.2.2.2]; simp [hne, show 1 < k by omega]
  · by_cases hur : u + 1 < progLen N
    · obtain ⟨hne, hs1, _⟩ := hnb.nbR_in hur
      have hpR := colPos_props M hN e hs hk1 hks hur
      dsimp only at hpR
      rw [hs1, hpR.2.2.2.2.2]; simp [hne, hur]
    · have hu' : u + 1 = progLen N := by omega
      by_cases hk : k = s - 1
      · obtain ⟨hst, _⟩ := hnb.nbR_st hu' hk
        simp [hst, hur, hk]
      · obtain ⟨hne, hs1, _⟩ := hnb.nbR_col hu' (by omega)
        have hpR := colPos_props M hN e hs (k := k + 1) (u := 0) (by omega) (by omega) (by omega)
        dsimp only at hpR
        rw [show k + 1 - 1 = k by omega] at hpR
        rw [hs1, hpR.2.2.2.2.2]; simp [hne, show k < s - 1 by omega]
  · by_cases hur : u + 1 < progLen N
    · obtain ⟨hne, hs1, _⟩ := hnb.nbR_in hur
      have hpR := colPos_props M hN e hs hk1 hks hur
      dsimp only at hpR
      have hisSR : (expectedMeta M (by omega) e (u + 1)).isStart = false := by
        have := expectedMeta_isStart_iff M hN e (x := u + 2)
        rw [show u + 2 - 1 = u + 1 by omega, Nat.mod_eq_of_lt hur] at this; simp [this]
      rw [hs1, hpR.2.2.2.2.2]; simp [hne, hisSR, hur]
    · have hu' : u + 1 = progLen N := by omega
      by_cases hk : k = s - 1
      · obtain ⟨hst, _⟩ := hnb.nbR_st hu' hk
        simp [hst, hur]
      · obtain ⟨hne, hs1, _⟩ := hnb.nbR_col hu' (by omega)
        have hpR := colPos_props M hN e hs (k := k + 1) (u := 0) (by omega) (by omega) (by omega)
        dsimp only at hpR
        rw [show k + 1 - 1 = k by omega] at hpR
        have hisSR : (expectedMeta M (by omega) e 0).isStart = true := by
          have := expectedMeta_isStart_iff M hN e (x := 1); simpa using this
        rw [hs1, hpR.2.2.2.2.2]; simp [hisSR, hur]
  · intro hu0
    obtain ⟨_, hs1, _⟩ := hnb.nbL_in hu0
    have hpL := colPos_props M hN e hs hk1 hks (u := u - 1) (by omega)
    dsimp only at hpL
    rw [hs1, hpL.2.2.2.2.2]; rfl
  · intro hur
    obtain ⟨_, hs1, _⟩ := hnb.nbR_in hur
    have hpR := colPos_props M hN e hs hk1 hks hur
    dsimp only at hpR
    rw [hs1, hpR.2.2.2.2.2]; rfl

/-- Helper: `s3Exact` at `τ = (k - 1) * L + 2 * L` (end of Init round, `rNext = 0`) OR at
`δ = 6 * L - 1` (end of Step `r`, `rNext = r + 1`) has ONLY `goInitR, clk, curState, hashMark` nonzero! -/
private theorem s3Exact_roundEnd {X : List StdSym} {s k u τ rNext : ℕ}
    (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (hu : u < progLen N)
    (htau : τ = (k - 1) * progLen N + 2 * progLen N + rNext * (6 * progLen N)) :
    s3Exact M hN e X s k u τ =
      { s3Blank with
        goInitR  := decide ((k - 1) * progLen N + 1 + u = τ)
        clk      := if u = 0 then some (if rNext = 0 then .initL else .r3L) else none
        curState := decide (u = 2 * (simQ M e X s k rNext).1)
        hashMark := decide (u = 2 * (e M.hashCell).1) } := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL16 : 16 * N < 2 * progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  have hgt : ¬ (τ ≤ (k - 1) * progLen N) := by omega
  unfold s3Exact
  simp only [hgt, ↓reduceIte]
  cases rNext with
  | zero =>
    have hΔ : τ - (k - 1) * progLen N - 1 = 2 * progLen N - 1 := by omega
    simp only [hΔ, show 2 * progLen N - 1 < 2 * progLen N by omega, ↓reduceIte]
    have hclk : expectedClk (progLen N) (2 * progLen N - 1) u = if u = 0 then some .initL else none := by
      unfold expectedClk
      rw [Nat.div_eq_of_lt (show 2 * progLen N - 1 < 2 * progLen N by omega),
          Nat.mod_eq_of_lt (show 2 * progLen N - 1 < 2 * progLen N by omega)]
      simp [clkTokFamily, show ¬ (2 * progLen N - 1 < progLen N) by omega,
            show ¬ (2 * progLen N - 1 = progLen N) by omega]
    have hq0 := (simQ M e X s k 0).2
    have hqH := (e M.hashCell).2
    have hu0_le : targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ≤ 4 * N := by
      cases X.getD (k - 1) .star <;> simp [targetHdrIdx] <;> omega
    have hcur : (if targetHdrIdx (X.getD (k - 1) .star) = 0 then
          decide (u = 2 * (simQ M e X s k 0).1 ∧ 2 * (simQ M e X s k 0).1 < 2 * progLen N - 1)
        else decide (u = 2 * (simQ M e X s k 0).1 ∧
          2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 2 * (simQ M e X s k 0).1 < 2 * progLen N - 1)) =
        decide (u = 2 * (simQ M e X s k 0).1) := by
      split_ifs <;> (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
    have hhm : decide (u = 2 * (e M.hashCell).1 ∧ 12 * N + 2 * (e M.hashCell).1 < 2 * progLen N - 1) =
        decide (u = 2 * (e M.hashCell).1) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    have hew : (if u = 2 * progLen N - 1 then some (EvalTok.init (X.getD (k - 1) .star)) else none) = none := by
      simp [show u ≠ 2 * progLen N - 1 by omega]
    have htbL : decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ∧
        2 * progLen N - 1 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) - u) = false :=
      decide_eq_false (by omega)
    have htbR : decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ 1 ≤ u ∧ u < 2 * N ∧
        2 * progLen N - 1 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + u) = false :=
      decide_eq_false (by omega)
    have htvL : decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 ∧
        2 * progLen N - 1 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 4 * (simQ M e X s k 0).1 - u) = false :=
      decide_eq_false (by omega)
    have hhbL : decide (u < 6 * N ∧ 2 * progLen N - 1 = 12 * N - u) = false := decide_eq_false (by omega)
    have hhbR : decide (1 ≤ u ∧ u < 2 * N ∧ 2 * progLen N - 1 = 12 * N + u) = false := decide_eq_false (by omega)
    have hhvL : decide (u < 6 * N + 2 * (e M.hashCell).1 ∧ 2 * progLen N - 1 = 12 * N + 4 * (e M.hashCell).1 - u) = false :=
      decide_eq_false (by omega)
    simp only [hclk, hcur, hhm, hew, htbL, htbR, htvL, hhbL, hhbR, hhvL, ↓reduceIte, s3Blank]
  | succ r =>
    have hΔ : τ - (k - 1) * progLen N - 1 = 2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1) := by
      have : (r + 1) * (6 * progLen N) = r * (6 * progLen N) + 6 * progLen N := by rw [Nat.add_mul, one_mul]
      omega
    simp only [hΔ, show ¬ (2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1) < 2 * progLen N) by omega, ↓reduceIte]
    have hsub : 2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1) - 2 * progLen N =
        (6 * progLen N - 1) + (6 * progLen N) * r := by ring_nf; omega
    have hdiv : (2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1) - 2 * progLen N) / (6 * progLen N) = r := by
      rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : (2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1) - 2 * progLen N) % (6 * progLen N) = 6 * progLen N - 1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hclk : expectedClk (progLen N) (2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1)) u =
        if u = 0 then some .r3L else none := by
      unfold expectedClk
      have hΔ2 : 2 * progLen N + r * (6 * progLen N) + (6 * progLen N - 1) =
          (2 * progLen N - 1) + (2 * progLen N) * (3 * r + 3) := by ring_nf; omega
      rw [hΔ2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [clkTokFamily, show 3 * r + 3 ≠ 0 by omega, ↓reduceIte,
                 show (3 * r + 3 - 1) % 3 = 2 by omega,
                 show ¬ (2 * progLen N - 1 < progLen N) by omega,
                 show ¬ (2 * progLen N - 1 = progLen N) by omega,
                 show 2 * progLen N - 1 - (2 * progLen N - 1) = 0 by omega]
    rw [hdiv, hmod, hclk]
    have hL4N : 4 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
    have ha := (simQ M e X s (k - 1) r).2
    have hb := (simQ M e X s k r).2
    have hc := (simQ M e X s (k + 1) r).2
    have hd := (simQ M e X s k (r + 1)).2
    have hqH := (e M.hashCell).2
    let uD := (6 + 4 * tripleIdx (simQ M e X s (k - 1) r) (simQ M e X s k r) (simQ M e X s (k + 1) r) + 3) * (2 * N)
    have huD_le : uD + 2 * N ≤ progLen N - 1 := by
      have hL' : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
      have htr := tripleIdx_lt (simQ M e X s (k - 1) r) (simQ M e X s k r) (simQ M e X s (k + 1) r)
      have h1 : (6 + 4 * tripleIdx (simQ M e X s (k - 1) r) (simQ M e X s k r) (simQ M e X s (k + 1) r) + 4) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.add_mul (6 + 4 * tripleIdx (simQ M e X s (k - 1) r) (simQ M e X s k r) (simQ M e X s (k + 1) r) + 3) 1 (2 * N)
      rw [one_mul, show 6 + 4 * tripleIdx (simQ M e X s (k - 1) r) (simQ M e X s k r) (simQ M e X s (k + 1) r) + 3 + 1 =
        6 + 4 * tripleIdx (simQ M e X s (k - 1) r) (simQ M e X s k r) (simQ M e X s (k + 1) r) + 4 by omega] at h2
      dsimp [uD]; omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, s3Blank]
    congr 1
    · simp only [show ¬ (6 * progLen N - 1 ≤ 4 * progLen N + u) by omega, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; dsimp [uD] at huD_le; omega
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · simp [show ¬ (6 * progLen N - 1 = 4 * (e M.hashCell).1 - u) by omega,
            show ¬ (6 * progLen N - 1 = u) by omega,
            show ¬ (6 * progLen N - 1 = 2 * progLen N + u) by omega]
    · simp [show ¬ (6 * progLen N - 1 = 4 * (e M.hashCell).1 - u) by omega,
            show ¬ (6 * progLen N - 1 = 2 * progLen N + 4 * (e M.hashCell).1 - u) by omega]
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · exact probeFormula_hi hN _ u _ (by omega)
    · exact decide_eq_false (by omega)
    · simp [show ¬ (6 * progLen N - 1 = 4 * (simQ M e X s k r).1 + u) by omega]
    · exact probeFormula_hi hN _ u _ (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · simp only [show 2 * progLen N ≤ 6 * progLen N - 1 by omega, ↓reduceIte]
      exact probeFormula_hi hN _ u _ (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · split_ifs <;> exact decide_eq_false (by omega)
    · split_ifs <;> exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
    · simp [show ¬ (6 * progLen N - 1 = 4 * progLen N + u) by omega]
    · exact decide_eq_false (by dsimp [uD] at huD_le; omega)
    · exact decide_eq_false (by dsimp [uD] at huD_le; omega)
    · exact decide_eq_false (by dsimp [uD] at huD_le; omega)

/-- Helper: `s3Exact` has `txBaseR = false` and `txValR = false` at `u = L - 1` whenever
`τ < (k - 1) * L + 3 * L` (i.e. before colony `k`'s `txBaseR` reaches `u = L - 1` at `δ = L - 1`). -/
private theorem s3Exact_txR_false_early {X : List StdSym} {s k τ : ℕ}
    (htau : τ < (k - 1) * progLen N + 3 * progLen N) :
    (s3Exact M hN e X s k (progLen N - 1) τ).txBaseR = false ∧
    (s3Exact M hN e X s k (progLen N - 1) τ).txValR = false := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  unfold s3Exact
  by_cases h1 : τ ≤ (k - 1) * progLen N
  · simp [h1, s3Blank]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : τ - (k - 1) * progLen N - 1 < 2 * progLen N
    · simp [h2, s3Blank]
    · simp only [h2, ↓reduceIte]
      have hδ : (τ - (k - 1) * progLen N - 1 - 2 * progLen N) % (6 * progLen N) =
          τ - (k - 1) * progLen N - 1 - 2 * progLen N :=
        Nat.mod_eq_of_lt (by omega)
      rw [hδ]
      exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩

/-- Helper: `s3Exact` has `txBaseL = false` and `txValL = false` at `u = 0` whenever
`τ ≤ (k - 1) * L + 2 * L`. -/
private theorem s3Exact_txL_false_early {X : List StdSym} {s k τ : ℕ}
    (htau : τ ≤ (k - 1) * progLen N + 2 * progLen N) :
    (s3Exact M hN e X s k 0 τ).txBaseL = false ∧
    (s3Exact M hN e X s k 0 τ).txValL = false := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  unfold s3Exact
  by_cases h1 : τ ≤ (k - 1) * progLen N
  · simp [h1, s3Blank]
  · simp only [h1, ↓reduceIte]
    have h2 : τ - (k - 1) * progLen N - 1 < 2 * progLen N := by omega
    simp [h2, s3Blank]

/-- Helper: `clk` of `s3Exact` is never `.initL/.r1L/.r2L/.r3L` at `u = 0` during `0 ≤ Δ < 2 * L - 1`. -/
private theorem expectedClk_init_noFire (hN : 2 ≤ N) {Δ : ℕ} (hΔ : Δ < 2 * progLen N - 1) :
    expectedClk (progLen N) Δ 0 ≠ some .initL ∧
    expectedClk (progLen N) Δ 0 ≠ some .r1L ∧
    expectedClk (progLen N) Δ 0 ≠ some .r2L ∧
    expectedClk (progLen N) Δ 0 ≠ some .r3L := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  unfold expectedClk
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [clkTokFamily, ↓reduceIte]
  by_cases h1 : Δ < progLen N
  · by_cases h0 : 0 = Δ <;> simp [h1, h0]
  · by_cases h2 : Δ = progLen N
    · simp [h1, h2, show ¬ (0 = progLen N - 1) by omega]
    · simp [h1, h2, show ¬ (0 = 2 * progLen N - 1 - Δ) by omega]

private lemma S3State.ext_nonClk {a b : S3State}
    (h1 : a.curState = b.curState) (h2 : a.hashMark = b.hashMark)
    (h3 : a.ping = b.ping) (h4 : a.echo = b.echo) (h5 : a.pingH = b.pingH) (h6 : a.echoH = b.echoH)
    (h7 : a.baseA = b.baseA) (h8 : a.valA = b.valA) (h9 : a.probeA = b.probeA)
    (h10 : a.baseB = b.baseB) (h11 : a.valB = b.valB) (h12 : a.probeB = b.probeB)
    (h13 : a.baseC = b.baseC) (h14 : a.valC = b.valC) (h15 : a.probeC = b.probeC)
    (h16 : a.txBaseR = b.txBaseR) (h17 : a.txValR = b.txValR)
    (h18 : a.txBaseL = b.txBaseL) (h19 : a.txValL = b.txValL)
    (h20 : a.hitA = b.hitA) (h21 : a.hitB = b.hitB) (h22 : a.hitC = b.hitC)
    (h23 : a.evalW = b.evalW)
    (h24 : a.tokBaseL = b.tokBaseL) (h25 : a.tokBaseR = b.tokBaseR) (h26 : a.tokValL = b.tokValL)
    (h27 : a.tokHBaseL = b.tokHBaseL) (h28 : a.tokHBaseR = b.tokHBaseR) (h29 : a.tokHValL = b.tokHValL) :
    a = { b with goInitR := a.goInitR, clk := a.clk } := by
  cases a; cases b; dsimp at *; subst_vars; rfl

set_option maxHeartbeats 800000 in
/-- Stage 3B (Regimes 0–2): 1-tick preservation of `s3Exact` (all 29 non-`goInitR`/`clk` fields)
for `τ < (k - 1) * L + 2 * L` (idle + Init round). -/
private theorem s3Exact_step_idle_init {X : List StdSym} {s k u τ : ℕ} {rL rC rR : UnivCell}
    (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (hu : u < progLen N)
    (htau : τ < (k - 1) * progLen N + 2 * progLen N)
    (hnb : S3Nb M hN e X s k u τ rL rC rR) :
    (stepS3 rL rC rR).1 =
      { s3Exact M hN e X s k u (τ + 1) with
        goInitR := (stepS3 rL rC rR).1.goInitR
        clk     := (stepS3 rL rC rR).1.clk } := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL12 : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  have hfl := hnb.flags M hN e hs hk1 hks hu
  -- Left neighbor `txBaseR`/`txValR` are false (if `u = 0, 1 < k`, `(k - 1)` has `τ < (k - 2) * L + 3 * L`!)
  have hL_tx : (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub) = true →
      u = 0 → rL.s3.txBaseR = false ∧ rL.s3.txValR = false := by
    intro hL hu0
    have hk2 : 1 < k := by rw [hfl.2.2.2.2.2.2.1] at hL; simp [hu0] at hL; exact hL
    have hLs3 := (hnb.nbL_col hu0 hk2).2.2
    rw [hLs3]
    have hmul : (k - 1 - 1) * progLen N + 3 * progLen N = (k - 1) * progLen N + 2 * progLen N := by
      have : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
        conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact s3Exact_txR_false_early M hN e (by omega)
  -- Right neighbor `txBaseL`/`txValL` are false at `u = L - 1, k < s - 1`
  have hR_tx : u + 1 = progLen N → k < s - 1 → rR.s3.txBaseL = false ∧ rR.s3.txValL = false := by
    intro huE hklt
    rw [(hnb.nbR_col huE hklt).2.2]
    have hmul : (k + 1 - 1) * progLen N + 2 * progLen N = (k - 1) * progLen N + 3 * progLen N := by
      have : k * progLen N = (k - 1) * progLen N + progLen N := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
      simp only [Nat.add_sub_cancel]; omega
    exact s3Exact_txL_false_early M hN e (by omega)
  -- Helper: `rC.s3`, `rL.s3` (`u > 0`), `rR.s3` (`u + 1 < L`) all have the 20 sim-only fields blank!
  have hblank_sim : ∀ v, v < progLen N →
      let z := s3Exact M hN e X s k v τ
      z.ping = false ∧ z.echo = false ∧ z.pingH = none ∧ z.echoH = none ∧
      z.baseA = false ∧ z.valA = false ∧ z.probeA = none ∧
      z.baseB = false ∧ z.valB = none ∧ z.probeB = none ∧
      z.baseC = false ∧ z.valC = false ∧ z.probeC = none ∧
      z.txBaseR = false ∧ z.txValR = false ∧ z.txBaseL = false ∧ z.txValL = false ∧
      z.hitA = false ∧ z.hitB = false ∧ z.hitC = false := by
    intro v _; unfold s3Exact
    by_cases h1 : τ ≤ (k - 1) * progLen N
    · simp [h1, s3Blank]
    · simp [h1, show τ - (k - 1) * progLen N - 1 < 2 * progLen N by omega, s3Blank]
  have hCsim := hblank_sim u hu; dsimp only at hCsim; rw [← hnb.s3C] at hCsim
  -- `fireR1`, `fireR2`, `fireR3` are all false!
  have hfireR :
      (decide (u = 0) && (rC.s3.clk == some .initL || rC.s3.clk == some .r3L)) = false ∧
      (decide (u = 0) && (rC.s3.clk == some .r1L)) = false ∧
      (decide (u = 0) && (rC.s3.clk == some .r2L)) = false := by
    by_cases hu0 : u = 0
    · subst hu0
      have hnf : rC.s3.clk ≠ some .initL ∧ rC.s3.clk ≠ some .r1L ∧
          rC.s3.clk ≠ some .r2L ∧ rC.s3.clk ≠ some .r3L := by
        rw [hnb.s3C]; unfold s3Exact
        by_cases h1 : τ ≤ (k - 1) * progLen N
        · simp [h1, s3Blank]
        · simp only [h1, show τ - (k - 1) * progLen N - 1 < 2 * progLen N by omega, ↓reduceIte]
          exact expectedClk_init_noFire hN (by omega)
      simp [hnf.1, hnf.2.1, hnf.2.2.1, hnf.2.2.2]
    · simp [hu0]
  -- `rR.s3.echo = false`, `rR.s3.echoH = none`, `rR.s3.txBaseL = false`, `rR.s3.txValL = false` whenever `sameColR`
  have hR_in_blank : u + 1 < progLen N →
      rR.s3.echo = false ∧ rR.s3.echoH = none ∧ rR.s3.txBaseL = false ∧ rR.s3.txValL = false ∧
      rR.s3.ping = false ∧ rR.s3.pingH = none := by
    intro hur
    have h := hblank_sim (u + 1) hur; dsimp only at h; rw [← (hnb.nbR_in hur).2.2] at h
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.1, h.2.2.1⟩
  have hR_all_txL : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = true →
      rR.s3.txBaseL = false ∧ rR.s3.txValL = false := by
    intro hR
    by_cases hur : u + 1 < progLen N
    · exact ⟨(hR_in_blank hur).2.2.1, (hR_in_blank hur).2.2.2.1⟩
    · have huE : u + 1 = progLen N := by omega
      have hklt : k < s - 1 := by rw [hfl.2.2.2.2.2.2.2.1] at hR; simp [hur] at hR; exact hR
      exact hR_tx huE hklt
  -- `rL.s3` sim-fields are false whenever `0 < u`
  have hL_in_blank : 0 < u →
      rL.s3.ping = false ∧ rL.s3.pingH = none ∧ rL.s3.baseA = false ∧ rL.s3.valA = false ∧
      rL.s3.probeA = none ∧ rL.s3.baseB = false ∧ rL.s3.valB = none ∧ rL.s3.probeB = none ∧
      rL.s3.baseC = false ∧ rL.s3.valC = false ∧ rL.s3.probeC = none ∧
      rL.s3.txBaseR = false ∧ rL.s3.txValR = false := by
    intro hu0
    have h := hblank_sim (u - 1) (by omega); dsimp only at h; rw [← (hnb.nbL_in hu0).2.2] at h
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- `fireInit` characterization
  have hfireInit_eq : (decide (u = 0) && ((decide (k = 1) && rC.s2.goSimL.isSome) ||
      (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub && rL.s3.goInitR))) =
      decide (u = 0 ∧ τ = (k - 1) * progLen N) := by
    rw [hnb.goC, hfl.2.2.2.2.2.2.1]
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, ⟨rfl, _, rfl⟩ | ⟨hk2, hgo⟩⟩
      · simp
      · have hk2' : 1 < k := by omega
        have hLs3 := (hnb.nbL_col rfl hk2').2.2
        rw [hLs3] at hgo
        have hgo_eq : (s3Exact M hN e X s (k - 1) (progLen N - 1) τ).goInitR =
            decide ((k - 1 - 1) * progLen N + 1 + (progLen N - 1) = τ) := by
          unfold s3Exact; dsimp only; split_ifs <;> rfl
        rw [hgo_eq, decide_eq_true_eq] at hgo
        have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
          conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
        exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      by_cases hk : k = 1
      · subst hk; left; simp
      · right
        have hk2 : 1 < k := by omega
        refine ⟨Or.inr hk2, ?_⟩
        rw [(hnb.nbL_col rfl hk2).2.2]
        have hgo_eq : (s3Exact M hN e X s (k - 1) (progLen N - 1) ((k - 1) * progLen N)).goInitR =
            decide ((k - 1 - 1) * progLen N + 1 + (progLen N - 1) = (k - 1) * progLen N) := by
          unfold s3Exact; dsimp only; split_ifs <;> rfl
        rw [hgo_eq, decide_eq_true_eq]
        have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
          conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
        omega
  -- Common zeroing of all 20 sim-only fields in `stepS3`!
  have hsim_zero :
      let s' := (stepS3 rL rC rR).1
      s'.ping = false ∧ s'.echo = false ∧ s'.pingH = none ∧ s'.echoH = none ∧
      s'.baseA = false ∧ s'.valA = false ∧ s'.probeA = none ∧
      s'.baseB = false ∧ s'.valB = none ∧ s'.probeB = none ∧
      s'.baseC = false ∧ s'.valC = false ∧ s'.probeC = none ∧
      s'.txBaseR = false ∧ s'.txValR = false ∧ s'.txBaseL = false ∧ s'.txValL = false ∧
      s'.hitA = false ∧ s'.hitB = false ∧ s'.hitC = false := by
    dsimp only [stepS3]
    rw [hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1]
    simp only [Bool.true_and, hfireR.1, hfireR.2.1, Bool.false_and, Bool.false_or,
               Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfb : (decide (u = 0) && (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && rR.s3.echo)) = false := by
      by_cases hur : u + 1 < progLen N
      · rw [(hR_in_blank hur).1]; simp
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    have hfha : (decide (u = 0) && (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some true))) = false := by
      by_cases hur : u + 1 < progLen N
      · rw [(hR_in_blank hur).2.1]; simp
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    have hfhc : (decide (u = 0) && (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some false))) = false := by
      by_cases hur : u + 1 < progLen N
      · rw [(hR_in_blank hur).2.1]; simp
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    have hhdr0_0 : (expectedMeta M (by omega) e 0).slotKind = .hdr0 :=
      (expectedMeta_hdr0_iff M hN e 0 (by omega)).mpr (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hL_in_blank (by omega)).1]
    · by_cases hur : u + 1 < progLen N
      · simp [(hR_in_blank hur).1, (hR_in_blank hur).2.2.2.2.1]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    · by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hL_in_blank (by omega)).2.1]
    · by_cases hur : u + 1 < progLen N
      · simp [(hR_in_blank hur).2.1, (hR_in_blank hur).2.2.2.2.2]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    · by_cases hu0 : u = 0
      · by_cases hL : (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub) = true
        · simp [hu0, hL, (hL_tx hL hu0).1]
        · simp [hu0, hL]
      · simp [hu0, (hL_in_blank (by omega)).2.2.1]
    · rw [hfha]; by_cases hu0 : u = 0
      · by_cases hL : (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub) = true
        · simp [hu0, hL, (hL_tx hL hu0).2]
        · simp [hu0, hL]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.1]
    · unfold stepProbe; rw [hCsim.2.2.2.2.2.2.1]
      by_cases hu0 : u = 0
      · subst hu0; simp [hhdr0_0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.1, (hL_in_blank (by omega)).2.2.2.2.1]
    · by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.1]
    · rw [hfb]; by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.2.1]
    · unfold stepProbe; rw [hCsim.2.2.2.2.2.2.2.2.2.1]
      by_cases hu0 : u = 0
      · subst hu0; simp [hhdr0_0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.1, (hL_in_blank (by omega)).2.2.2.2.2.2.2.1]
    · by_cases hu0 : u = 0
      · subst hu0; have hur : 0 + 1 < progLen N := by omega
        simp [(hR_in_blank hur).2.2.1]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.2.2.2.1]
    · rw [hfhc]; by_cases hu0 : u = 0
      · subst hu0; have hur : 0 + 1 < progLen N := by omega
        simp [(hR_in_blank hur).2.2.2.1]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.2.2.2.2.1]
    · unfold stepProbe; rw [hCsim.2.2.2.2.2.2.2.2.2.2.2.2.1]
      by_cases hu0 : u = 0
      · subst hu0; simp [hhdr0_0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.2.2.2.1, (hL_in_blank (by omega)).2.2.2.2.2.2.2.2.2.2.1]
    · by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hfb]; by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hL_in_blank (by omega)).2.2.2.2.2.2.2.2.2.2.2.2]
    · by_cases hR : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = true
      · simp [hR, (hR_all_txL hR).1]
      · simp [hR]
    · rw [hfb]; by_cases hR : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = true
      · simp [hR, (hR_all_txL hR).2]
      · simp [hR]
    · rw [hCsim.2.2.2.2.2.1, hCsim.2.2.2.2.2.2.1, hCsim.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
    · rw [hCsim.2.2.2.2.2.2.2.2.1, hCsim.2.2.2.2.2.2.2.2.2.1, hCsim.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
    · rw [hCsim.2.2.2.2.2.2.2.2.2.2.2.1, hCsim.2.2.2.2.2.2.2.2.2.2.2.2.1, hCsim.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp
  -- Now prove the remaining 9 fields (`curState, hashMark, evalW, tokBaseL/R, tokValL, tokHBaseL/R, tokHValL`)!
  have hsym_ne : X.getD (k - 1) .star ≠ .hash := by
    rw [List.getD_eq_getElem?_getD]
    cases h : X[k - 1]? with
    | none => decide
    | some a => exact hX a (List.mem_of_getElem? h)
  have hq0_eq : simQ M e X s k 0 = e (M.initCell (X.getD (k - 1) .star)) :=
    simQ_init M e X hk1 (by omega)
  have hhdr_sym : ∀ v, v < progLen N →
      let sym := X.getD (k - 1) .star
      let u0 := targetHdrIdx sym * (2 * N)
      ((expectedMeta M (by omega) e v).slotKind == targetHdr sym &&
       (expectedMeta M (by omega) e v).slotKind != .hdr0) =
        decide (0 < targetHdrIdx sym ∧ u0 ≤ v ∧ v < u0 + 2 * N) := by
    intro v hv
    have hs_eq : slotKindOf (targetHdrIdx (X.getD (k - 1) .star)) = targetHdr (X.getD (k - 1) .star) := by
      cases X.getD (k - 1) .star <;> rfl
    have hidx_lt : targetHdrIdx (X.getD (k - 1) .star) < 6 := by
      cases X.getD (k - 1) .star <;> simp [targetHdrIdx]
    have hmatch := expectedMeta_slot_match M hN e (targetHdrIdx (X.getD (k - 1) .star)) hidx_lt v hv
    rw [hs_eq] at hmatch
    have hne0 : targetHdr (X.getD (k - 1) .star) ≠ .hdr0 ↔ 0 < targetHdrIdx (X.getD (k - 1) .star) := by
      cases X.getD (k - 1) .star <;> simp [targetHdr, targetHdrIdx]
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨hne0.mp h2, hmatch.mp h1⟩
    · rintro ⟨hpos, hlo, hhi⟩; have h1 := hmatch.mpr ⟨hlo, hhi⟩; exact ⟨h1, by rw [h1]; exact hne0.mpr hpos⟩
  have hslot_sym : slotFun M (by omega) e (targetHdrIdx (X.getD (k - 1) .star)) =
      fun j => j == simQ M e X s k 0 := by
    rw [hq0_eq]
    cases hsym : X.getD (k - 1) .star with
    | zero => rfl
    | one => rfl
    | star => rfl
    | hash => exact absurd hsym hsym_ne
  -- Helper: target `s3Exact ... (τ + 1)` has all 20 sim-only fields blank!
  have hTsim :
      let z := s3Exact M hN e X s k u (τ + 1)
      z.ping = false ∧ z.echo = false ∧ z.pingH = none ∧ z.echoH = none ∧
      z.baseA = false ∧ z.valA = false ∧ z.probeA = none ∧
      z.baseB = false ∧ z.valB = none ∧ z.probeB = none ∧
      z.baseC = false ∧ z.valC = false ∧ z.probeC = none ∧
      z.txBaseR = false ∧ z.txValR = false ∧ z.txBaseL = false ∧ z.txValL = false ∧
      z.hitA = false ∧ z.hitB = false ∧ z.hitC = false := by
    unfold s3Exact
    by_cases h1 : τ + 1 ≤ (k - 1) * progLen N
    · simp [h1, s3Blank]
    · simp [h1, show τ + 1 - (k - 1) * progLen N - 1 < 2 * progLen N by omega, s3Blank]
  -- Case split on `τ < (k - 1) * L` vs `τ = (k - 1) * L` vs `(k - 1) * L < τ < (k - 1) * L + 2 * L`
  have h9 :
      let s' := (stepS3 rL rC rR).1
      let t' := s3Exact M hN e X s k u (τ + 1)
      s'.curState = t'.curState ∧ s'.hashMark = t'.hashMark ∧ s'.evalW = t'.evalW ∧
      s'.tokBaseL = t'.tokBaseL ∧ s'.tokBaseR = t'.tokBaseR ∧ s'.tokValL = t'.tokValL ∧
      s'.tokHBaseL = t'.tokHBaseL ∧ s'.tokHBaseR = t'.tokHBaseR ∧ s'.tokHValL = t'.tokHValL := by
    dsimp only [stepS3]
    rw [hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.2.1]
    simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
               hfireR.2.2, hfireInit_eq]
    by_cases hlt : τ < (k - 1) * progLen N
    · -- Regime 0: still idle (`τ + 1 ≤ (k - 1) * L`)
      have hC0 : rC.s3 = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + u = τ) } := by
        rw [hnb.s3C]; unfold s3Exact; simp [show τ ≤ (k - 1) * progLen N by omega]
      have hL0 : 0 < u → rL.s3 = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + (u - 1) = τ) } := by
        intro hu0; rw [(hnb.nbL_in hu0).2.2]; unfold s3Exact; simp [show τ ≤ (k - 1) * progLen N by omega]
      have hR0 : u + 1 < progLen N → rR.s3 = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + (u + 1) = τ) } := by
        intro hur; rw [(hnb.nbR_in hur).2.2]; unfold s3Exact; simp [show τ ≤ (k - 1) * progLen N by omega]
      have hT0 : s3Exact M hN e X s k u (τ + 1) = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + u = τ + 1) } := by
        unfold s3Exact; simp [show τ + 1 ≤ (k - 1) * progLen N by omega]
      rw [hC0, hT0]; dsimp only [s3Blank]
      have hnf : ¬ (u = 0 ∧ τ = (k - 1) * progLen N) := by omega
      refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hnf, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hu0 : u = 0
        · simp [hu0]
        · simp [hu0, hL0 (by omega), s3Blank]
      · by_cases hur : u + 1 < progLen N
        · rw [hR0 hur]; simp [s3Blank, wantCurBounce]
        · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
      · by_cases hu0 : u = 0
        · simp [hu0]
        · rw [hL0 (by omega)]; simp [hu0, s3Blank]
      · by_cases hur : u + 1 < progLen N
        · rw [hR0 hur]; simp [s3Blank, wantCurBounce]
        · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
      · by_cases hur : u + 1 < progLen N
        · rw [hR0 hur]; simp [s3Blank, wantHashBounce]
        · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
      · by_cases hu0 : u = 0
        · simp [hu0]
        · rw [hL0 (by omega)]; simp [hu0, s3Blank]
      · by_cases hur : u + 1 < progLen N
        · rw [hR0 hur]; simp [s3Blank, wantHashBounce]
        · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    · by_cases heq : τ = (k - 1) * progLen N
      · -- Regime 1: `fireInit` at `u = 0`, entering Init round (`Δ = 0`)!
        have hC0 : rC.s3 = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + u = τ) } := by
          rw [hnb.s3C]; unfold s3Exact; simp [show τ ≤ (k - 1) * progLen N by omega]
        have hL0 : 0 < u → rL.s3 = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + (u - 1) = τ) } := by
          intro hu0; rw [(hnb.nbL_in hu0).2.2]; unfold s3Exact; simp [show τ ≤ (k - 1) * progLen N by omega]
        have hR0 : u + 1 < progLen N → rR.s3 = { s3Blank with goInitR := decide ((k - 1) * progLen N + 1 + (u + 1) = τ) } := by
          intro hur; rw [(hnb.nbR_in hur).2.2]; unfold s3Exact; simp [show τ ≤ (k - 1) * progLen N by omega]
        have hΔ0 : τ + 1 - (k - 1) * progLen N - 1 = 0 := by omega
        have hT0 : s3Exact M hN e X s k u (τ + 1) =
            { s3Blank with
              goInitR := decide ((k - 1) * progLen N + 1 + u = τ + 1)
              clk     := expectedClk (progLen N) 0 u
              evalW   := if u = 0 then some (.init (X.getD (k - 1) .star)) else none } := by
          unfold s3Exact
          simp only [show ¬ (τ + 1 ≤ (k - 1) * progLen N) by omega, hΔ0,
                     show 0 < 2 * progLen N by omega, ↓reduceIte]
          have hu0_pos : 0 < targetHdrIdx (X.getD (k - 1) .star) → 0 < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) := by
            intro hp; have : 1 * (2 * N) ≤ targetHdrIdx (X.getD (k - 1) .star) * (2 * N) := Nat.mul_le_mul_right _ hp; omega
          have h1 : (if targetHdrIdx (X.getD (k - 1) .star) = 0 then
              decide (u = 2 * (simQ M e X s k 0).1 ∧ 2 * (simQ M e X s k 0).1 < 0)
            else decide (u = 2 * (simQ M e X s k 0).1 ∧
              2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 2 * (simQ M e X s k 0).1 < 0)) = false := by
            split_ifs <;> simp
          have h2 : decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ∧
              0 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) - u) = false :=
            decide_eq_false (fun ⟨hp, hlu, he⟩ => by have := hu0_pos hp; omega)
          have h3 : decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ 1 ≤ u ∧ u < 2 * N ∧
              0 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + u) = false :=
            decide_eq_false (by omega)
          have h4 : decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧
              u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 ∧
              0 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 4 * (simQ M e X s k 0).1 - u) = false :=
            decide_eq_false (fun ⟨hp, hlu, he⟩ => by have := hu0_pos hp; omega)
          have h5 : decide (u < 6 * N ∧ 0 = 12 * N - u) = false := decide_eq_false (by omega)
          have h6 : decide (1 ≤ u ∧ u < 2 * N ∧ 0 = 12 * N + u) = false := decide_eq_false (by omega)
          have h7 : decide (u < 6 * N + 2 * (e M.hashCell).1 ∧ 0 = 12 * N + 4 * (e M.hashCell).1 - u) = false :=
            decide_eq_false (by omega)
          have h8 : decide (u = 2 * (e M.hashCell).1 ∧ 12 * N + 2 * (e M.hashCell).1 < 0) = false := by simp
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, s3Blank]
        rw [hC0, hT0]; dsimp only [s3Blank]
        refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases hu0 : u = 0
          · subst hu0; simp [heq, hnb.initC rfl]
          · simp [hu0, hL0 (by omega), s3Blank]
        · by_cases hur : u + 1 < progLen N
          · rw [hR0 hur]; simp [s3Blank, wantCurBounce]
          · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
        · by_cases hu0 : u = 0
          · simp [hu0]
          · rw [hL0 (by omega)]; simp [hu0, s3Blank]
        · by_cases hur : u + 1 < progLen N
          · rw [hR0 hur]; simp [s3Blank, wantCurBounce]
          · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
        · by_cases hur : u + 1 < progLen N
          · rw [hR0 hur]; simp [s3Blank, wantHashBounce]
          · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
        · by_cases hu0 : u = 0
          · simp [hu0]
          · rw [hL0 (by omega)]; simp [hu0, s3Blank]
        · by_cases hur : u + 1 < progLen N
          · rw [hR0 hur]; simp [s3Blank, wantHashBounce]
          · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
      · -- Regime 2: active Init round (`(k - 1) * L < τ < (k - 1) * L + 2 * L`)
        let Δ := τ - (k - 1) * progLen N - 1
        have hΔ_lt : Δ + 1 < 2 * progLen N := by dsimp [Δ]; omega
        have hΔ_eq : τ + 1 - (k - 1) * progLen N - 1 = Δ + 1 := by dsimp [Δ]; omega
        have hnf : ¬ (u = 0 ∧ τ = (k - 1) * progLen N) := by omega
        have hC_unfold : ∀ v, v < progLen N →
            s3Exact M hN e X s k v τ =
              { s3Blank with
                goInitR := decide ((k - 1) * progLen N + 1 + v = τ)
                clk := expectedClk (progLen N) Δ v
                curState := if targetHdrIdx (X.getD (k - 1) .star) = 0 then
                    decide (v = 2 * (simQ M e X s k 0).1 ∧ 2 * (simQ M e X s k 0).1 < Δ)
                  else decide (v = 2 * (simQ M e X s k 0).1 ∧
                    2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 2 * (simQ M e X s k 0).1 < Δ)
                hashMark := decide (v = 2 * (e M.hashCell).1 ∧ 12 * N + 2 * (e M.hashCell).1 < Δ)
                evalW := if v = Δ then some (.init (X.getD (k - 1) .star)) else none
                tokBaseL := decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ v < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ∧
                  Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) - v)
                tokBaseR := decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ 1 ≤ v ∧ v < 2 * N ∧
                  Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + v)
                tokValL := decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧
                  v < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 ∧
                  Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 4 * (simQ M e X s k 0).1 - v)
                tokHBaseL := decide (v < 6 * N ∧ Δ = 12 * N - v)
                tokHBaseR := decide (1 ≤ v ∧ v < 2 * N ∧ Δ = 12 * N + v)
                tokHValL := decide (v < 6 * N + 2 * (e M.hashCell).1 ∧ Δ = 12 * N + 4 * (e M.hashCell).1 - v) } := by
          intro v _; unfold s3Exact
          simp only [show ¬ (τ ≤ (k - 1) * progLen N) by omega, show τ - (k - 1) * progLen N - 1 = Δ from rfl,
                     show Δ < 2 * progLen N by omega, ↓reduceIte]
        have hT_unfold : s3Exact M hN e X s k u (τ + 1) =
            { s3Blank with
              goInitR := decide ((k - 1) * progLen N + 1 + u = τ + 1)
              clk := expectedClk (progLen N) (Δ + 1) u
              curState := if targetHdrIdx (X.getD (k - 1) .star) = 0 then
                  decide (u = 2 * (simQ M e X s k 0).1 ∧ 2 * (simQ M e X s k 0).1 < Δ + 1)
                else decide (u = 2 * (simQ M e X s k 0).1 ∧
                  2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 2 * (simQ M e X s k 0).1 < Δ + 1)
              hashMark := decide (u = 2 * (e M.hashCell).1 ∧ 12 * N + 2 * (e M.hashCell).1 < Δ + 1)
              evalW := if u = Δ + 1 then some (.init (X.getD (k - 1) .star)) else none
              tokBaseL := decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ∧
                Δ + 1 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) - u)
              tokBaseR := decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ 1 ≤ u ∧ u < 2 * N ∧
                Δ + 1 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + u)
              tokValL := decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧
                u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 ∧
                Δ + 1 = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 4 * (simQ M e X s k 0).1 - u)
              tokHBaseL := decide (u < 6 * N ∧ Δ + 1 = 12 * N - u)
              tokHBaseR := decide (1 ≤ u ∧ u < 2 * N ∧ Δ + 1 = 12 * N + u)
              tokHValL := decide (u < 6 * N + 2 * (e M.hashCell).1 ∧ Δ + 1 = 12 * N + 4 * (e M.hashCell).1 - u) } := by
          unfold s3Exact
          simp only [show ¬ (τ + 1 ≤ (k - 1) * progLen N) by omega, hΔ_eq, hΔ_lt, ↓reduceIte]
        rw [hnb.s3C, hC_unfold u hu, hT_unfold]
        have hq0_lt := (simQ M e X s k 0).2
        have hqH_lt := (e M.hashCell).2
        have hhdr0 := expectedMeta_hdr0_iff M hN e u hu
        have hu0_le : targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ≤ 4 * N := by
          cases X.getD (k - 1) .star <;> simp [targetHdrIdx] <;> omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- `curState'`
          by_cases hu2N : u < 2 * N
          · have hsk0 : (expectedMeta M (by omega) e u).slotKind = .hdr0 := hhdr0.mpr hu2N
            simp only [hsk0, bne_self_eq_false, ↓reduceIte]
            have hnotstep : (match (if u = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none) with
                | some (.step _ _ _) => true | _ => false) = false := by split_ifs <;> rfl
            rw [hnotstep]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hsym0 : X.getD (k - 1) .star = .zero
            · have hidx0 : targetHdrIdx (X.getD (k - 1) .star) = 0 := by rw [hsym0]; rfl
              have hslot0 : slotFun M (by omega) e 0 = fun j => j == simQ M e X s k 0 := by
                rw [hq0_eq, hsym0]; rfl
              have hoh := expectedMeta_oneHot_iff M hN e 0 (by omega) (simQ M e X s k 0)
                hslot0 u (by omega) (by omega)
              simp only [zero_mul, zero_add] at hoh
              simp only [hsym0, hidx0, ↓reduceIte, show ¬ (0 < 0) by omega, false_and, decide_false,
                         Bool.and_false, Bool.or_false, Bool.false_eq_true]
              by_cases huΔ : u = Δ
              · have hif : (if u = Δ then some (EvalTok.init .zero) else none) = some (EvalTok.init .zero) := by simp [huΔ]
                rw [hif]; simp only [beq_self_eq_true, Bool.true_and, hoh.2, targetHdrIdx, ↓reduceIte]
                by_cases h2q : u = 2 * (simQ M e X s k 0).1
                · simp [h2q, show 2 * (simQ M e X s k 0).1 < Δ + 1 by omega]
                · simp [h2q]
              · have hif : (if u = Δ then some (EvalTok.init .zero) else none) = none := by simp [huΔ]
                rw [hif]; simp only [show (none == some (EvalTok.init .zero)) = false by rfl,
                  Bool.false_and, Bool.false_eq_true, targetHdrIdx, ↓reduceIte]
                by_cases h2q : u = 2 * (simQ M e X s k 0).1
                · have hneΔ : 2 * (simQ M e X s k 0).1 ≠ Δ := by omega
                  simp only [h2q, true_and]
                  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
                  dsimp only [Δ] at hneΔ ⊢; omega
                · simp [h2q]
            · have hidx_pos : 0 < targetHdrIdx (X.getD (k - 1) .star) := by
                cases h : X.getD (k - 1) .star <;> simp_all [targetHdrIdx]
              have hidx_ne0 : targetHdrIdx (X.getD (k - 1) .star) ≠ 0 := by omega
              have hne_z : ((if u = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none) ==
                  some (EvalTok.init .zero)) = false := by
                by_cases h : u = Δ
                · simp only [h, ↓reduceIte]
                  cases h2 : X.getD (k - 1) .star with
                  | zero => exact absurd h2 hsym0
                  | one => rfl
                  | star => rfl
                  | hash => rfl
                · simp [h]
              simp only [hne_z, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hidx_ne0]
              have hu0_pos : 0 < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) := by
                have : 1 * (2 * N) ≤ targetHdrIdx (X.getD (k - 1) .star) * (2 * N) := Nat.mul_le_mul_right _ hidx_pos
                omega
              have hcoll : ((decide (u = 0) &&
                  decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ∧
                    Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) - u) &&
                  decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 ∧
                    Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 4 * (simQ M e X s k 0).1 - u)) ||
                  (!decide (u = 0) &&
                  decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ 1 ≤ u ∧ u < 2 * N ∧
                    Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + u) &&
                  decide (0 < targetHdrIdx (X.getD (k - 1) .star) ∧ u < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 ∧
                    Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 4 * (simQ M e X s k 0).1 - u))) =
                  decide (u = 2 * (simQ M e X s k 0).1 ∧ Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 2 * (simQ M e X s k 0).1) := by
                apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not, decide_eq_true_eq]
                constructor
                · rintro (⟨⟨rfl, _, _, h1⟩, _, _, h2⟩ | ⟨⟨hu0, _, _, _, h1⟩, _, _, h2⟩) <;> omega
                · rintro ⟨huq, hΔe⟩
                  by_cases hu0 : u = 0
                  · left; exact ⟨⟨hu0, hidx_pos, by omega, by omega⟩, hidx_pos, by omega, by omega⟩
                  · right; exact ⟨⟨hu0, hidx_pos, by omega, hu2N, by omega⟩, hidx_pos, by omega, by omega⟩
              rw [hcoll]
              by_cases hc : u = 2 * (simQ M e X s k 0).1 ∧ Δ = 2 * (targetHdrIdx (X.getD (k - 1) .star) * (2 * N)) + 2 * (simQ M e X s k 0).1
              · simp [hc]
              · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
                apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          · have hskne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
            simp only [bne_iff_ne, ne_eq, hskne, not_false_eq_true, ↓reduceIte]
            split_ifs <;> exact (decide_eq_false (by omega)).symm
        · -- `hashMark'`
          by_cases hu2N : u < 2 * N
          · have hsk0 : (expectedMeta M (by omega) e u).slotKind = .hdr0 := hhdr0.mpr hu2N
            simp only [hsk0, bne_self_eq_false, ↓reduceIte]
            have hcoll : ((decide (u = 0) && decide (u < 6 * N ∧ Δ = 12 * N - u) &&
                decide (u < 6 * N + 2 * (e M.hashCell).1 ∧ Δ = 12 * N + 4 * (e M.hashCell).1 - u)) ||
                (!decide (u = 0) && decide (1 ≤ u ∧ u < 2 * N ∧ Δ = 12 * N + u) &&
                decide (u < 6 * N + 2 * (e M.hashCell).1 ∧ Δ = 12 * N + 4 * (e M.hashCell).1 - u))) =
                decide (u = 2 * (e M.hashCell).1 ∧ Δ = 12 * N + 2 * (e M.hashCell).1) := by
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, decide_eq_true_eq]
              constructor
              · rintro (⟨⟨rfl, _, h1⟩, _, h2⟩ | ⟨⟨hu0, _, _, h1⟩, _, h2⟩) <;> omega
              · rintro ⟨huq, hΔe⟩
                by_cases hu0 : u = 0
                · left; exact ⟨⟨hu0, by omega, by omega⟩, by omega, by omega⟩
                · right; exact ⟨⟨hu0, by omega, hu2N, by omega⟩, by omega, by omega⟩
            rw [hcoll]
            by_cases hc : u = 2 * (e M.hashCell).1 ∧ Δ = 12 * N + 2 * (e M.hashCell).1
            · simp [hc]
            · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          · have hskne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
            simp only [bne_iff_ne, ne_eq, hskne, not_false_eq_true, ↓reduceIte]
            exact (decide_eq_false (by omega)).symm
        · -- `evalW'`
          simp only [hnf, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hu0 : u = 0
          · subst hu0; simp
          · have hL := hnb.nbL_in (by omega)
            rw [hfl.2.2.2.2.2.2.1, hL.2.2, hC_unfold (u - 1) (by omega)]
            simp only [hu0, decide_false, Bool.not_false, show 0 < u ∨ 1 < k from Or.inl (by omega),
                       decide_true, Bool.and_self, ↓reduceIte]
            by_cases hhit : u - 1 = Δ
            · simp [hhit, show u = Δ + 1 by omega]
            · simp [hhit, show u ≠ Δ + 1 by omega]
        · -- `tokBaseL'`
          rw [hfl.2.2.2.2.2.2.2.2.1]
          by_cases hur : u + 1 < progLen N
          · rw [(hnb.nbR_in hur).2.2, hC_unfold (u + 1) hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
            simp only [hur, decide_true, Bool.true_and]
            have hwant : wantCurBounce (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none)
                (expectedMeta M (by omega) e (u + 1)).slotKind =
                decide (u + 1 = Δ ∧ 0 < targetHdrIdx (X.getD (k - 1) .star) ∧
                  targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ≤ u + 1 ∧
                  u + 1 < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * N) := by
              by_cases h1 : u + 1 = Δ
              · have hh := hhdr_sym (u + 1) hur; dsimp only at hh
                have hif : (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none) =
                    some (EvalTok.init (X.getD (k - 1) .star)) := by simp [h1]
                rw [hif]; simp only [wantCurBounce]; rw [hh]; simp [h1]
              · simp [h1, wantCurBounce]
            rw [hwant]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨hpos, hlt, heq⟩ | ⟨hst, h1, hpos, hlo, hhi⟩)
              · exact ⟨hpos, by omega, by omega⟩
              · have hoh := expectedMeta_oneHot_iff M hN e (targetHdrIdx (X.getD (k - 1) .star))
                  (by cases X.getD (k - 1) .star <;> simp [targetHdrIdx] <;> omega)
                  (simQ M e X s k 0) hslot_sym (u + 1) hlo hhi
                rw [hoh.1, decide_eq_true_eq] at hst
                exact ⟨hpos, by omega, by omega⟩
            · rintro ⟨hpos, hlt, heq⟩
              by_cases hlast : u + 1 = targetHdrIdx (X.getD (k - 1) .star) * (2 * N)
              · right
                have hoh := expectedMeta_oneHot_iff M hN e (targetHdrIdx (X.getD (k - 1) .star))
                  (by cases X.getD (k - 1) .star <;> simp [targetHdrIdx] <;> omega)
                  (simQ M e X s k 0) hslot_sym (u + 1) (by omega) (by omega)
                exact ⟨by rw [hoh.1]; simp [hlast], by omega, hpos, by omega, by omega⟩
              · left; exact ⟨hpos, by omega, by omega⟩
          · simp only [hur, decide_false, Bool.false_and]
            exact (decide_eq_false (by omega)).symm
        · -- `tokBaseR'`
          by_cases hu0 : u = 0
          · subst hu0; simp
          · have hL := hnb.nbL_in (by omega)
            rw [hfl.2.2.2.2.2.2.1, hL.2.2, hC_unfold (u - 1) (by omega), hfl.2.2.2.2.2.2.2.2.2.1 (by omega)]
            have hmL_isS : (expectedMeta M (by omega) e (u - 1)).isStart = decide (u - 1 = 0) := by
              have := expectedMeta_isStart_iff M hN e (x := u)
              simpa [Nat.mod_eq_of_lt (show u - 1 < progLen N by omega)] using this
            rw [hmL_isS]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq, hhdr0]
            constructor
            · rintro ⟨⟨⟨_, hu2N⟩, _⟩, ⟨_, hpos, _, heq⟩ | ⟨hpos, _, _, heq⟩⟩
              · exact ⟨hpos, by omega, hu2N, by omega⟩
              · exact ⟨hpos, by omega, hu2N, by omega⟩
            · rintro ⟨hpos, _, hu2N, heq⟩
              refine ⟨⟨⟨hu0, hu2N⟩, Or.inl (by omega)⟩, ?_⟩
              by_cases hu1 : u = 1
              · left
                have hu0_pos : 0 < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) := by
                  have : 1 * (2 * N) ≤ targetHdrIdx (X.getD (k - 1) .star) * (2 * N) := Nat.mul_le_mul_right _ hpos
                  omega
                exact ⟨by omega, hpos, by omega, by omega⟩
              · right; exact ⟨hpos, by omega, by omega, by omega⟩
        · -- `tokValL'`
          rw [hfl.2.2.2.2.2.2.2.2.1]
          by_cases hur : u + 1 < progLen N
          · rw [(hnb.nbR_in hur).2.2, hC_unfold (u + 1) hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
            simp only [hur, decide_true, Bool.true_and]
            have hwant : wantCurBounce (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none)
                (expectedMeta M (by omega) e (u + 1)).slotKind =
                decide (u + 1 = Δ ∧ 0 < targetHdrIdx (X.getD (k - 1) .star) ∧
                  targetHdrIdx (X.getD (k - 1) .star) * (2 * N) ≤ u + 1 ∧
                  u + 1 < targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * N) := by
              by_cases h1 : u + 1 = Δ
              · have hh := hhdr_sym (u + 1) hur; dsimp only at hh
                have hif : (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none) =
                    some (EvalTok.init (X.getD (k - 1) .star)) := by simp [h1]
                rw [hif]; simp only [wantCurBounce]; rw [hh]; simp [h1]
              · simp [h1, wantCurBounce]
            rw [hwant]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨hpos, hlt, heq⟩ | ⟨⟨hev, hpb⟩, h1, hpos, hlo, hhi⟩)
              · exact ⟨hpos, by omega, by omega⟩
              · have hoh := expectedMeta_oneHot_iff M hN e (targetHdrIdx (X.getD (k - 1) .star))
                  (by cases X.getD (k - 1) .star <;> simp [targetHdrIdx] <;> omega)
                  (simQ M e X s k 0) hslot_sym (u + 1) hlo hhi
                have heq_u : u + 1 = targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1 := by
                  have h' : ((expectedMeta M (by omega) e (u + 1)).isEven && (expectedMeta M (by omega) e (u + 1)).progBit) = true := by
                    simp [hev, hpb]
                  rw [hoh.2, decide_eq_true_eq] at h'; exact h'
                exact ⟨hpos, by omega, by omega⟩
            · rintro ⟨hpos, hlt, heq⟩
              by_cases hlast : u + 1 = targetHdrIdx (X.getD (k - 1) .star) * (2 * N) + 2 * (simQ M e X s k 0).1
              · right
                have hoh := expectedMeta_oneHot_iff M hN e (targetHdrIdx (X.getD (k - 1) .star))
                  (by cases X.getD (k - 1) .star <;> simp [targetHdrIdx] <;> omega)
                  (simQ M e X s k 0) hslot_sym (u + 1) (by omega) (by omega)
                have h' : ((expectedMeta M (by omega) e (u + 1)).isEven && (expectedMeta M (by omega) e (u + 1)).progBit) = true := by
                  rw [hoh.2]; simp [hlast]
                rw [Bool.and_eq_true] at h'
                exact ⟨h', by omega, hpos, by omega, by omega⟩
              · left; exact ⟨hpos, by omega, by omega⟩
          · simp only [hur, decide_false, Bool.false_and]
            exact (decide_eq_false (by omega)).symm
        · -- `tokHBaseL'`
          rw [hfl.2.2.2.2.2.2.2.2.1]
          by_cases hur : u + 1 < progLen N
          · rw [(hnb.nbR_in hur).2.2, hC_unfold (u + 1) hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
            simp only [hur, decide_true, Bool.true_and]
            have hmatch3 := expectedMeta_slot_match M hN e 3 (by omega) (u + 1) hur
            have hsk3 : (expectedMeta M (by omega) e (u + 1)).slotKind = .hdr3 ↔ 6 * N ≤ u + 1 ∧ u + 1 < 8 * N := by
              rw [show 3 * (2 * N) + 2 * N = 8 * N by ring, show 3 * (2 * N) = 6 * N by ring] at hmatch3
              exact hmatch3
            have hwant : wantHashBounce (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none)
                (expectedMeta M (by omega) e (u + 1)).slotKind =
                decide (u + 1 = Δ ∧ 6 * N ≤ u + 1 ∧ u + 1 < 8 * N) := by
              by_cases h1 : u + 1 = Δ
              · have hif : (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none) =
                    some (EvalTok.init (X.getD (k - 1) .star)) := by simp [h1]
                rw [hif]; simp only [wantHashBounce]
                apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, h1, true_and]
                rw [← h1, ← hsk3]
                cases (expectedMeta M (by omega) e (u + 1)).slotKind <;> simp
              · simp [h1, wantHashBounce]
            rw [hwant]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨hlt, heq⟩ | ⟨hst, h1, hlo, hhi⟩)
              · exact ⟨by omega, by omega⟩
              · have hoh := expectedMeta_oneHot_iff M hN e 3 (by omega) (e M.hashCell) rfl (u + 1) (by omega) (by omega)
                rw [hoh.1, decide_eq_true_eq] at hst; omega
            · rintro ⟨hlt, heq⟩
              by_cases hlast : u + 1 = 6 * N
              · right
                have hoh := expectedMeta_oneHot_iff M hN e 3 (by omega) (e M.hashCell) rfl (u + 1) (by omega) (by omega)
                exact ⟨by rw [hoh.1]; simp; omega, by omega, by omega, by omega⟩
              · left; exact ⟨by omega, by omega⟩
          · simp only [hur, decide_false, Bool.false_and]
            exact (decide_eq_false (by omega)).symm
        · -- `tokHBaseR'`
          by_cases hu0 : u = 0
          · subst hu0; simp
          · have hL := hnb.nbL_in (by omega)
            rw [hfl.2.2.2.2.2.2.1, hL.2.2, hC_unfold (u - 1) (by omega), hfl.2.2.2.2.2.2.2.2.2.1 (by omega)]
            have hmL_isS : (expectedMeta M (by omega) e (u - 1)).isStart = decide (u - 1 = 0) := by
              have := expectedMeta_isStart_iff M hN e (x := u)
              simpa [Nat.mod_eq_of_lt (show u - 1 < progLen N by omega)] using this
            rw [hmL_isS]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq, hhdr0]
            constructor
            · rintro ⟨⟨⟨_, hu2N⟩, _⟩, ⟨_, _, heq⟩ | ⟨_, _, heq⟩⟩ <;> exact ⟨by omega, hu2N, by omega⟩
            · rintro ⟨_, hu2N, heq⟩
              refine ⟨⟨⟨hu0, hu2N⟩, Or.inl (by omega)⟩, ?_⟩
              by_cases hu1 : u = 1
              · left; exact ⟨by omega, by omega, by omega⟩
              · right; exact ⟨by omega, by omega, by omega⟩
        · -- `tokHValL'`
          rw [hfl.2.2.2.2.2.2.2.2.1]
          by_cases hur : u + 1 < progLen N
          · rw [(hnb.nbR_in hur).2.2, hC_unfold (u + 1) hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
            simp only [hur, decide_true, Bool.true_and]
            have hmatch3 := expectedMeta_slot_match M hN e 3 (by omega) (u + 1) hur
            have hsk3 : (expectedMeta M (by omega) e (u + 1)).slotKind = .hdr3 ↔ 6 * N ≤ u + 1 ∧ u + 1 < 8 * N := by
              rw [show 3 * (2 * N) + 2 * N = 8 * N by ring, show 3 * (2 * N) = 6 * N by ring] at hmatch3
              exact hmatch3
            have hwant : wantHashBounce (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none)
                (expectedMeta M (by omega) e (u + 1)).slotKind =
                decide (u + 1 = Δ ∧ 6 * N ≤ u + 1 ∧ u + 1 < 8 * N) := by
              by_cases h1 : u + 1 = Δ
              · have hif : (if u + 1 = Δ then some (EvalTok.init (X.getD (k - 1) .star)) else none) =
                    some (EvalTok.init (X.getD (k - 1) .star)) := by simp [h1]
                rw [hif]; simp only [wantHashBounce]
                apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, h1, true_and]
                rw [← h1, ← hsk3]
                cases (expectedMeta M (by omega) e (u + 1)).slotKind <;> simp
              · simp [h1, wantHashBounce]
            rw [hwant]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨hlt, heq⟩ | ⟨⟨hev, hpb⟩, h1, hlo, hhi⟩)
              · exact ⟨by omega, by omega⟩
              · have hoh := expectedMeta_oneHot_iff M hN e 3 (by omega) (e M.hashCell) rfl (u + 1) (by omega) (by omega)
                have h' : ((expectedMeta M (by omega) e (u + 1)).isEven && (expectedMeta M (by omega) e (u + 1)).progBit) = true := by
                  simp [hev, hpb]
                rw [hoh.2, decide_eq_true_eq] at h'; omega
            · rintro ⟨hlt, heq⟩
              by_cases hlast : u + 1 = 6 * N + 2 * (e M.hashCell).1
              · right
                have hoh := expectedMeta_oneHot_iff M hN e 3 (by omega) (e M.hashCell) rfl (u + 1) (by omega) (by omega)
                have h' : ((expectedMeta M (by omega) e (u + 1)).isEven && (expectedMeta M (by omega) e (u + 1)).progBit) = true := by
                  rw [hoh.2]; simp; omega
                rw [Bool.and_eq_true] at h'
                exact ⟨h', by omega, by omega, by omega⟩
              · left; exact ⟨by omega, by omega⟩
          · simp only [hur, decide_false, Bool.false_and]
            exact (decide_eq_false (by omega)).symm
  -- Assemble all 29 fields!
  rcases hsim_zero with ⟨hp, he, hpH, heH, hbA, hvA, hprA, hbB, hvB, hprB, hbC, hvC, hprC,
    htbR, htvR, htbL, htvL, hhA, hhB, hhC⟩
  rcases hTsim with ⟨Tp, Te, TpH, TeH, TbA, TvA, TprA, TbB, TvB, TprB, TbC, TvC, TprC,
    TtbR, TtvR, TtbL, TtvL, ThA, ThB, ThC⟩
  rcases h9 with ⟨hcur, hhm, hew, htbL', htbR', htvL', hhbL', hhbR', hhvL'⟩
  exact S3State.ext_nonClk hcur hhm (hp.trans Tp.symm) (he.trans Te.symm) (hpH.trans TpH.symm)
    (heH.trans TeH.symm) (hbA.trans TbA.symm) (hvA.trans TvA.symm) (hprA.trans TprA.symm)
    (hbB.trans TbB.symm) (hvB.trans TvB.symm) (hprB.trans TprB.symm)
    (hbC.trans TbC.symm) (hvC.trans TvC.symm) (hprC.trans TprC.symm)
    (htbR.trans TtbR.symm) (htvR.trans TtvR.symm) (htbL.trans TtbL.symm) (htvL.trans TtvL.symm)
    (hhA.trans ThA.symm) (hhB.trans ThB.symm) (hhC.trans ThC.symm)
    hew htbL' htbR' htvL' hhbL' hhbR' hhvL'

/-- Helper unfolding of `s3Exact` in an active simulated step `r`, offset `δ < 6 * L`. -/
private theorem s3Exact_active_eq {X : List StdSym} {s k v τ r δ : ℕ}
    (hδ : δ < 6 * progLen N)
    (htau : τ = (k - 1) * progLen N + 2 * progLen N + r * (6 * progLen N) + δ + 1) :
    s3Exact M hN e X s k v τ =
      let L := progLen N
      let a := simQ M e X s (k - 1) r
      let b := simQ M e X s k r
      let c := simQ M e X s (k + 1) r
      let d := simQ M e X s k (r + 1)
      let qH := e M.hashCell
      let uD := (6 + 4 * tripleIdx a b c + 3) * (2 * N)
      let ob := symToBits (M.output (e.symm b))
      ⟨decide ((k - 1) * L + 1 + v = τ),
       expectedClk L (2 * L + r * (6 * L) + δ) v,
       if δ ≤ 4 * L + v then decide (v = 2 * b.1) else decide (v = 2 * d.1 ∧ 4 * L + 2 * uD + 2 * d.1 < δ),
       decide (v = 2 * qH.1),
       decide (0 < b.1 ∧ v < 2 * N ∧ δ = v),
       decide (0 < b.1 ∧ 1 ≤ v ∧ v < 2 * b.1 ∧ δ = 4 * b.1 - v),
       if k = 1 ∧ 0 < qH.1 ∧ v < 2 * N ∧ δ = v then some true
         else if k = s - 1 ∧ 0 < qH.1 ∧ v < 2 * N ∧ δ = 2 * L + v then some false else none,
       if k = 1 ∧ 0 < qH.1 ∧ 1 ≤ v ∧ v < 2 * qH.1 ∧ δ = 4 * qH.1 - v then some true
         else if k = s - 1 ∧ 0 < qH.1 ∧ 1 ≤ v ∧ v < 2 * qH.1 ∧ δ = 2 * L + 4 * qH.1 - v then some false else none,
       decide (δ = v), decide (δ = 4 * a.1 + v), probeFormula (N := N) (· == .tblA) v δ,
       decide (δ = v),
       if δ = 4 * b.1 + v then some ⟨decide (8 * N + 2 * b.1 < v) && ob.1, decide (10 * N + 2 * b.1 < v) && ob.2⟩ else none,
       probeFormula (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) v δ,
       decide (δ = 2 * L + v), decide (δ = 2 * L + 4 * c.1 + v),
       if 2 * L ≤ δ then probeFormula (N := N) (· == .tblC) v (δ - 2 * L) else none,
       decide (k < s - 1 ∧ δ = v), decide (k < s - 1 ∧ δ = 4 * b.1 + v),
       if v = 0 then decide (1 < k ∧ δ = 0) else decide (k < s - 1 ∧ δ = 2 * L - v),
       if v = 0 then decide (1 < k ∧ δ = 4 * b.1) else decide (k < s - 1 ∧ δ = 2 * L + 4 * c.1 - v),
       decide (v < L - 1 ∧ slotKindOf (v / (2 * N)) = .tblA ∧ v % 2 = 0 ∧
         (expectedMeta M (by omega) e v).progBit = true ∧ v % (2 * N) = 2 * a.1 ∧
         4 * a.1 + v < δ ∧ δ ≤ 4 * L + v),
       decide (v < L - 1 ∧ slotKindOf (v / (2 * N)) = .tblB ∧ v % 2 = 0 ∧
         (expectedMeta M (by omega) e v).progBit = true ∧ v % (2 * N) = 2 * b.1 ∧
         4 * b.1 + v < δ ∧ δ ≤ 4 * L + v),
       decide (v < L - 1 ∧ slotKindOf (v / (2 * N)) = .tblC ∧ v % 2 = 0 ∧
         (expectedMeta M (by omega) e v).progBit = true ∧ v % (2 * N) = 2 * c.1 ∧
         2 * L + 4 * c.1 + v < δ ∧ δ ≤ 4 * L + v),
       if δ = 4 * L + v then some (evalStepTok hN a b c v) else none,
       decide (v < uD ∧ δ = 4 * L + 2 * uD - v),
       decide (1 ≤ v ∧ v < 2 * N ∧ δ = 4 * L + 2 * uD + v),
       decide (v < uD + 2 * d.1 ∧ δ = 4 * L + 2 * uD + 4 * d.1 - v),
       false, false, false⟩ := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hΔ : τ - (k - 1) * progLen N - 1 = 2 * progLen N + r * (6 * progLen N) + δ := by omega
  have hsub : 2 * progLen N + r * (6 * progLen N) + δ - 2 * progLen N = δ + (6 * progLen N) * r := by ring_nf; omega
  have hdiv : (2 * progLen N + r * (6 * progLen N) + δ - 2 * progLen N) / (6 * progLen N) = r := by
    rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hδ, zero_add]
  have hmod : (2 * progLen N + r * (6 * progLen N) + δ - 2 * progLen N) % (6 * progLen N) = δ := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hδ]
  unfold s3Exact
  simp only [show ¬ (τ ≤ (k - 1) * progLen N) by omega, hΔ,
             show ¬ (2 * progLen N + r * (6 * progLen N) + δ < 2 * progLen N) by omega,
             hdiv, hmod, ↓reduceIte]

set_option maxHeartbeats 800000 in
/-- Stage 3B (Regimes 3 & 4b): 1-tick preservation of `s3Exact` when entering simulated step `rNext`
(`τ = (k - 1) * L + 2 * L + rNext * (6 * L)` → `r = rNext, δ = 0`). -/
private theorem s3Exact_step_enter_step {X : List StdSym} {s k u τ rNext : ℕ} {rL rC rR : UnivCell}
    (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (hu : u < progLen N)
    (htau : τ = (k - 1) * progLen N + 2 * progLen N + rNext * (6 * progLen N))
    (hnb : S3Nb M hN e X s k u τ rL rC rR) :
    (stepS3 rL rC rR).1 =
      { s3Exact M hN e X s k u (τ + 1) with
        goInitR := (stepS3 rL rC rR).1.goInitR
        clk     := (stepS3 rL rC rR).1.clk } := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL12 : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  have hfl := hnb.flags M hN e hs hk1 hks hu
  have hCend := s3Exact_roundEnd M hN e (X := X) hs hk1 hks hu htau
  rw [← hnb.s3C] at hCend
  have hL_in_end : 0 < u → rL.s3 =
      { s3Blank with
        goInitR  := decide ((k - 1) * progLen N + 1 + (u - 1) = τ)
        clk      := if u - 1 = 0 then some (if rNext = 0 then .initL else .r3L) else none
        curState := decide (u - 1 = 2 * (simQ M e X s k rNext).1)
        hashMark := decide (u - 1 = 2 * (e M.hashCell).1) } := by
    intro hu0; rw [(hnb.nbL_in hu0).2.2]; exact s3Exact_roundEnd M hN e hs hk1 hks (by omega) htau
  have hR_in_end : u + 1 < progLen N → rR.s3 =
      { s3Blank with
        goInitR  := decide ((k - 1) * progLen N + 1 + (u + 1) = τ)
        clk      := if u + 1 = 0 then some (if rNext = 0 then .initL else .r3L) else none
        curState := decide (u + 1 = 2 * (simQ M e X s k rNext).1)
        hashMark := decide (u + 1 = 2 * (e M.hashCell).1) } := by
    intro hur; rw [(hnb.nbR_in hur).2.2]; exact s3Exact_roundEnd M hN e hs hk1 hks hur htau
  -- Cross-colony `rL.s3.txBaseR`/`txValR` at `u = 0, 1 < k`: colony `k - 1` is at `r = rNext, δ = L - 1`!
  have hL_col_tx : u = 0 → 1 < k →
      rL.s3.txBaseR = true ∧ rL.s3.txValR = decide ((simQ M e X s (k - 1) rNext).1 = 0) := by
    intro hu0 hk2
    rw [(hnb.nbL_col hu0 hk2).2.2]
    have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
      conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
    rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k - 1) (v := progLen N - 1) (r := rNext)
          (δ := progLen N - 1) (by omega) (by omega)]
    refine ⟨decide_eq_true ⟨by omega, rfl⟩, ?_⟩
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  -- Cross-colony `rR.s3.txBaseL`/`txValL` at `u = L - 1, k < s - 1`: false!
  have hR_col_tx : u + 1 = progLen N → k < s - 1 → rR.s3.txBaseL = false ∧ rR.s3.txValL = false := by
    intro huE hklt
    rw [(hnb.nbR_col huE hklt).2.2]
    have hmul : (k + 1 - 1) * progLen N = (k - 1) * progLen N + progLen N := by
      simp only [Nat.add_sub_cancel]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
    cases rNext with
    | zero => exact s3Exact_txL_false_early M hN e (by omega)
    | succ r =>
      have h6 : (r + 1) * (6 * progLen N) = r * (6 * progLen N) + 6 * progLen N := by rw [Nat.add_mul, one_mul]
      rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k + 1) (v := 0) (r := r)
            (δ := 5 * progLen N - 1) (by omega) (by omega)]
      have hb := (simQ M e X s (k + 1) r).2
      simp only [↓reduceIte]
      exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  -- Unfold target `s3Exact k u (τ + 1)` (has `r = rNext, δ = 0`)!
  have hT_unfold : s3Exact M hN e X s k u (τ + 1) =
      let a := simQ M e X s (k - 1) rNext
      let b := simQ M e X s k rNext
      let qH := e M.hashCell
      { s3Blank with
        goInitR  := decide ((k - 1) * progLen N + 1 + u = τ + 1)
        clk      := expectedClk (progLen N) (2 * progLen N + rNext * (6 * progLen N)) u
        curState := decide (u = 2 * b.1)
        hashMark := decide (u = 2 * qH.1)
        ping     := decide (0 < b.1 ∧ u = 0)
        pingH    := if k = 1 ∧ 0 < qH.1 ∧ u = 0 then some true else none
        baseA    := decide (u = 0)
        valA     := decide (a.1 = 0 ∧ u = 0)
        baseB    := decide (u = 0)
        valB     := if b.1 = 0 ∧ u = 0 then some ⟨false, false⟩ else none
        txBaseR  := decide (k < s - 1 ∧ u = 0)
        txValR   := decide (k < s - 1 ∧ b.1 = 0 ∧ u = 0)
        txBaseL  := decide (u = 0 ∧ 1 < k)
        txValL   := decide (u = 0 ∧ 1 < k ∧ b.1 = 0) } := by
    rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u) (r := rNext) (δ := 0) (by omega) (by omega)]
    have ha := (simQ M e X s (k - 1) rNext).2
    have hb := (simQ M e X s k rNext).2
    have hc := (simQ M e X s (k + 1) rNext).2
    have hd := (simQ M e X s k (rNext + 1)).2
    have hqH := (e M.hashCell).2
    dsimp only [s3Blank]
    have h_clk : expectedClk (progLen N) (2 * progLen N + rNext * (6 * progLen N) + 0) u =
        expectedClk (progLen N) (2 * progLen N + rNext * (6 * progLen N)) u := by simp
    have h_ping : decide (0 < (simQ M e X s k rNext).1 ∧ u < 2 * N ∧ 0 = u) =
        decide (0 < (simQ M e X s k rNext).1 ∧ u = 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    have h_echo : decide (0 < (simQ M e X s k rNext).1 ∧ 1 ≤ u ∧ u < 2 * (simQ M e X s k rNext).1 ∧
        0 = 4 * (simQ M e X s k rNext).1 - u) = false := decide_eq_false (by omega)
    have h_pingH : (if k = 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ 0 = u then some true
        else if k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ 0 = 2 * progLen N + u then some false else none) =
        (if k = 1 ∧ 0 < (e M.hashCell).1 ∧ u = 0 then some true else none) := by
      have h2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ 0 = 2 * progLen N + u) := by omega
      by_cases h1 : k = 1 ∧ 0 < (e M.hashCell).1 ∧ u = 0
      · simp [h1, show 0 < 2 * N by omega]
      · simp [h1, h2, show ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ 0 = u) by omega]
    have h_echoH : (if k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ 0 = 4 * (e M.hashCell).1 - u then some true
        else if k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ 0 = 2 * progLen N + 4 * (e M.hashCell).1 - u then some false else none) = none := by
      have h1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ 0 = 4 * (e M.hashCell).1 - u) := by omega
      have h2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ 0 = 2 * progLen N + 4 * (e M.hashCell).1 - u) := by omega
      simp [h1, h2]
    have h_baseA : decide (0 = u) = decide (u = 0) := by apply Bool.eq_iff_iff.mpr; simp; omega
    have h_valA : decide (0 = 4 * (simQ M e X s (k - 1) rNext).1 + u) =
        decide ((simQ M e X s (k - 1) rNext).1 = 0 ∧ u = 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    have h_valB : (if 0 = 4 * (simQ M e X s k rNext).1 + u then
          some (⟨decide (8 * N + 2 * (simQ M e X s k rNext).1 < u) && (symToBits (M.output (e.symm (simQ M e X s k rNext)))).1,
                decide (10 * N + 2 * (simQ M e X s k rNext).1 < u) && (symToBits (M.output (e.symm (simQ M e X s k rNext)))).2⟩ : OutCarry)
        else none) = if (simQ M e X s k rNext).1 = 0 ∧ u = 0 then some (⟨false, false⟩ : OutCarry) else none := by
      by_cases h : (simQ M e X s k rNext).1 = 0 ∧ u = 0
      · simp [h]
      · simp [h, show ¬ (0 = 4 * (simQ M e X s k rNext).1 + u) by omega]
    have h_txBaseR : decide (k < s - 1 ∧ 0 = u) = decide (k < s - 1 ∧ u = 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    have h_txValR : decide (k < s - 1 ∧ 0 = 4 * (simQ M e X s k rNext).1 + u) =
        decide (k < s - 1 ∧ (simQ M e X s k rNext).1 = 0 ∧ u = 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    have h_txBaseL : (if u = 0 then decide (1 < k ∧ 0 = 0) else decide (k < s - 1 ∧ 0 = 2 * progLen N - u)) =
        decide (u = 0 ∧ 1 < k) := by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · simp [hu0, show ¬ (0 = 2 * progLen N - u) by omega]
    have h_txValL : (if u = 0 then decide (1 < k ∧ 0 = 4 * (simQ M e X s k rNext).1)
        else decide (k < s - 1 ∧ 0 = 2 * progLen N + 4 * (simQ M e X s (k + 1) rNext).1 - u)) =
        decide (u = 0 ∧ 1 < k ∧ (simQ M e X s k rNext).1 = 0) := by
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, true_and]
        constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
      · simp [hu0, show ¬ (0 = 2 * progLen N + 4 * (simQ M e X s (k + 1) rNext).1 - u) by omega]
    have h_probeA := probeFormula_zero hN (· == .tblA) rfl u
    have h_probeB := probeFormula_zero hN (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) rfl u
    have h_baseC : decide (0 = 2 * progLen N + u) = false := decide_eq_false (by omega)
    have h_valC : decide (0 = 2 * progLen N + 4 * (simQ M e X s (k + 1) rNext).1 + u) = false := decide_eq_false (by omega)
    have h_probeC : (if 2 * progLen N ≤ 0 then probeFormula (N := N) (· == .tblC) u (0 - 2 * progLen N) else none) = none := by
      simp [show ¬ (2 * progLen N ≤ 0) by omega]
    have h_hitA : decide (u < progLen N - 1 ∧ slotKindOf (u / (2 * N)) = .tblA ∧ u % 2 = 0 ∧
        (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * (simQ M e X s (k - 1) rNext).1 ∧
        4 * (simQ M e X s (k - 1) rNext).1 + u < 0 ∧ 0 ≤ 4 * progLen N + u) = false := decide_eq_false (by omega)
    have h_hitB : decide (u < progLen N - 1 ∧ slotKindOf (u / (2 * N)) = .tblB ∧ u % 2 = 0 ∧
        (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * (simQ M e X s k rNext).1 ∧
        4 * (simQ M e X s k rNext).1 + u < 0 ∧ 0 ≤ 4 * progLen N + u) = false := decide_eq_false (by omega)
    have h_hitC : decide (u < progLen N - 1 ∧ slotKindOf (u / (2 * N)) = .tblC ∧ u % 2 = 0 ∧
        (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * (simQ M e X s (k + 1) rNext).1 ∧
        2 * progLen N + 4 * (simQ M e X s (k + 1) rNext).1 + u < 0 ∧ 0 ≤ 4 * progLen N + u) = false := decide_eq_false (by omega)
    have h_evalW : (if 0 = 4 * progLen N + u then some (evalStepTok hN (simQ M e X s (k - 1) rNext)
        (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) u) else none) = none := by
      simp [show ¬ (0 = 4 * progLen N + u) by omega]
    have h_tokBL : decide (u < (6 + 4 * tripleIdx (simQ M e X s (k - 1) rNext) (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) + 3) * (2 * N) ∧
        0 = 4 * progLen N + 2 * ((6 + 4 * tripleIdx (simQ M e X s (k - 1) rNext) (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) + 3) * (2 * N)) - u) = false :=
      decide_eq_false (by omega)
    have h_tokBR : decide (1 ≤ u ∧ u < 2 * N ∧
        0 = 4 * progLen N + 2 * ((6 + 4 * tripleIdx (simQ M e X s (k - 1) rNext) (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) + 3) * (2 * N)) + u) = false :=
      decide_eq_false (by omega)
    have h_tokVL : decide (u < (6 + 4 * tripleIdx (simQ M e X s (k - 1) rNext) (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) + 3) * (2 * N) + 2 * (simQ M e X s k (rNext + 1)).1 ∧
        0 = 4 * progLen N + 2 * ((6 + 4 * tripleIdx (simQ M e X s (k - 1) rNext) (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) + 3) * (2 * N)) + 4 * (simQ M e X s k (rNext + 1)).1 - u) = false := by
      set uD := (6 + 4 * tripleIdx (simQ M e X s (k - 1) rNext) (simQ M e X s k rNext) (simQ M e X s (k + 1) rNext) + 3) * (2 * N)
      exact decide_eq_false (by omega)
    simp only [h_clk, h_ping, h_echo, h_pingH, h_echoH, h_baseA, h_valA, h_probeA, h_valB, h_probeB,
               h_baseC, h_valC, h_probeC, h_txBaseR, h_txValR, h_txBaseL, h_txValL,
               h_hitA, h_hitB, h_hitC, h_evalW, h_tokBL, h_tokBR, h_tokVL,
               show 0 ≤ 4 * progLen N + u by omega, ↓reduceIte]
  -- Check `fireInit = false`, `fireR1 = decide (u = 0)`, `fireR2 = false`, `fireR3 = false`!
  have hfireInit_f : (decide (u = 0) && ((decide (k = 1) && rC.s2.goSimL.isSome) ||
      (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub && rL.s3.goInitR))) = false := by
    rw [hnb.goC, hfl.2.2.2.2.2.2.1]
    by_cases hu0 : u = 0
    · subst hu0
      have hne0 : τ ≠ 0 := by omega
      simp only [decide_true, Bool.true_and, hne0, and_false, decide_false, Bool.and_false, Bool.false_or]
      by_cases hk2 : 1 < k
      · simp only [hk2, or_true, decide_true, Bool.true_and]
        rw [(hnb.nbL_col rfl hk2).2.2]
        have hgo_eq : (s3Exact M hN e X s (k - 1) (progLen N - 1) τ).goInitR =
            decide ((k - 1 - 1) * progLen N + 1 + (progLen N - 1) = τ) := by
          unfold s3Exact; dsimp only; split_ifs <;> rfl
        rw [hgo_eq]
        have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
          conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
        exact decide_eq_false (by omega)
      · simp [hk2]
    · simp [hu0]
  have hfireR1_eq : (decide (u = 0) && (rC.s3.clk == some .initL || rC.s3.clk == some .r3L)) = decide (u = 0) := by
    rw [hCend]; by_cases hu0 : u = 0
    · subst hu0; cases rNext <;> simp
    · simp [hu0]
  have hfireR2_f : (decide (u = 0) && (rC.s3.clk == some .r1L)) = false := by
    rw [hCend]; by_cases hu0 : u = 0
    · subst hu0; cases rNext <;> simp
    · simp [hu0]
  have hfireR3_f : (decide (u = 0) && (rC.s3.clk == some .r2L)) = false := by
    rw [hCend]; by_cases hu0 : u = 0
    · subst hu0; cases rNext <;> simp
    · simp [hu0]
  have hhdr0 := expectedMeta_hdr0_iff M hN e u hu
  have hb_lt := (simQ M e X s k rNext).2
  have hqH_lt := (e M.hashCell).2
  -- Prove all 29 non-`goInitR`/`clk` fields!
  have hstep_fields :
      let s' := (stepS3 rL rC rR).1
      let t' := s3Exact M hN e X s k u (τ + 1)
      s'.curState = t'.curState ∧ s'.hashMark = t'.hashMark ∧
      s'.ping = t'.ping ∧ s'.echo = t'.echo ∧ s'.pingH = t'.pingH ∧ s'.echoH = t'.echoH ∧
      s'.baseA = t'.baseA ∧ s'.valA = t'.valA ∧ s'.probeA = t'.probeA ∧
      s'.baseB = t'.baseB ∧ s'.valB = t'.valB ∧ s'.probeB = t'.probeB ∧
      s'.baseC = t'.baseC ∧ s'.valC = t'.valC ∧ s'.probeC = t'.probeC ∧
      s'.txBaseR = t'.txBaseR ∧ s'.txValR = t'.txValR ∧ s'.txBaseL = t'.txBaseL ∧ s'.txValL = t'.txValL ∧
      s'.hitA = t'.hitA ∧ s'.hitB = t'.hitB ∧ s'.hitC = t'.hitC ∧
      s'.evalW = t'.evalW ∧
      s'.tokBaseL = t'.tokBaseL ∧ s'.tokBaseR = t'.tokBaseR ∧ s'.tokValL = t'.tokValL ∧
      s'.tokHBaseL = t'.tokHBaseL ∧ s'.tokHBaseR = t'.tokHBaseR ∧ s'.tokHValL = t'.tokHValL := by
    dsimp only [stepS3]
    rw [hT_unfold, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1]
    simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
               hfireInit_f, hfireR1_eq, hfireR2_f, hfireR3_f, Bool.false_and, Bool.and_false, Bool.or_false]
    have hR_echo : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && rR.s3.echo) = false := by
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    have hR_echoH_t : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some true)) = false := by
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    have hR_echoH_f : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some false)) = false := by
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur]
    have hfireValB_eq : (decide (u = 0) && (decide (u = 0) && rC.s3.curState ||
        (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
         !(rR.s1.pmeta.getD defaultMeta).isStart && rR.s3.echo))) =
        decide ((simQ M e X s k rNext).1 = 0 ∧ u = 0) := by
      rw [hR_echo, hCend]; simp only [Bool.or_false]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hfireValHA_eq : (decide (u = 0) && (decide (k = 1) && decide (u = 0) && rC.s3.hashMark ||
        (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
         !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some true)))) =
        decide (k = 1 ∧ (e M.hashCell).1 = 0 ∧ u = 0) := by
      rw [hR_echoH_t, hCend]; simp only [Bool.or_false]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hfireValHC_f : (decide (u = 0) && (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
        !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some false))) = false := by
      rw [hR_echoH_f]; simp
    have hR_txL_f : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = true →
        rR.s3.txBaseL = false ∧ rR.s3.txValL = false := by
      intro hR
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank]
      · have huE : u + 1 = progLen N := by omega
        have hklt : k < s - 1 := by rw [hfl.2.2.2.2.2.2.2.1] at hR; simp [hur] at hR; exact hR
        exact hR_col_tx huE hklt
    have hhdr0_0 : (expectedMeta M (by omega) e 0).slotKind = .hdr0 :=
      (expectedMeta_hdr0_iff M hN e 0 (by omega)).mpr (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- curState
      rw [hCend]; by_cases hu2N : u < 2 * N
      · simp [hhdr0.mpr hu2N, s3Blank]
      · have hne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
        simp [hne, show u ≠ 2 * (simQ M e X s k rNext).1 by omega]
    · -- hashMark
      rw [hCend]; by_cases hu2N : u < 2 * N
      · simp [hhdr0.mpr hu2N, s3Blank]
      · have hne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
        simp [hne, show u ≠ 2 * (e M.hashCell).1 by omega]
    · -- ping
      rw [hCend]; by_cases hu0 : u = 0
      · subst hu0
        simp only [s3Blank, decide_true, Bool.and_true, Bool.or_false]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, and_true]
        omega
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- echo
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur, s3Blank]
    · -- pingH
      rw [hCend]; by_cases hu0 : u = 0
      · subst hu0
        by_cases h : k = 1 ∧ 0 < (e M.hashCell).1
        · simp [h, show 0 ≠ 2 * (e M.hashCell).1 by omega]
        · have hnot : (decide (k = 1) && !decide (0 = 2 * (e M.hashCell).1)) = false := by
            apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, iff_false]; omega
          simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_and, hnot, Bool.false_eq_true, ↓reduceIte, and_true, h, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- echoH
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur, s3Blank]
    · -- baseA
      by_cases hu0 : u = 0
      · subst hu0; by_cases hk1' : k = 1
        · simp [hk1']
        · have hk2 : 1 < k := by omega
          rw [hfl.2.2.2.2.2.2.1, (hL_col_tx rfl hk2).1]; simp [hk1', hk2]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- valA
      rw [hfireValHA_eq]
      by_cases hu0 : u = 0
      · subst hu0; by_cases hk1' : k = 1
        · subst hk1'; rw [show 1 - 1 = 0 by omega, simQ_zero]; simp
        · have hk2 : 1 < k := by omega
          rw [hfl.2.2.2.2.2.2.1, (hL_col_tx rfl hk2).2]; simp [hk1', hk2]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- probeA
      rw [hCend]; unfold stepProbe; by_cases hu0 : u = 0
      · subst hu0; simp [hhdr0_0, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- baseB
      by_cases hu0 : u = 0
      · simp [hu0]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- valB
      rw [hfireValB_eq]
      by_cases hu0 : u = 0
      · subst hu0; simp
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- probeB
      rw [hCend]; unfold stepProbe; by_cases hu0 : u = 0
      · subst hu0; simp [hhdr0_0, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- baseC
      by_cases hu0 : u = 0
      · subst hu0; rw [hR_in_end (by omega)]; simp [s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- valC
      rw [hfireValHC_f]
      by_cases hu0 : u = 0
      · subst hu0; rw [hR_in_end (by omega)]; simp [s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- probeC
      rw [hCend]; unfold stepProbe; by_cases hu0 : u = 0
      · subst hu0; simp [hhdr0_0, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- txBaseR
      by_cases hu0 : u = 0
      · subst hu0; apply Bool.eq_iff_iff.mpr; simp; omega
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- txValR
      rw [hfireValB_eq]; by_cases hu0 : u = 0
      · subst hu0; apply Bool.eq_iff_iff.mpr; simp; omega
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- txBaseL
      by_cases hu0 : u = 0
      · subst hu0; apply Bool.eq_iff_iff.mpr; simp; omega
      · by_cases hR : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = true
        · simp [hu0, hR, (hR_txL_f hR).1]
        · simp [hu0, hR]
    · -- txValL
      rw [hfireValB_eq]; by_cases hu0 : u = 0
      · subst hu0; apply Bool.eq_iff_iff.mpr; simp; omega
      · by_cases hR : (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub) = true
        · simp [hu0, hR, (hR_txL_f hR).2]
        · simp [hu0, hR]
    · rw [hCend]; simp [s3Blank]
    · rw [hCend]; simp [s3Blank]
    · rw [hCend]; simp [s3Blank]
    · -- evalW
      by_cases hu0 : u = 0
      · simp [hu0, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- tokBaseL
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank, wantCurBounce]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur, s3Blank]
    · -- tokBaseR
      by_cases hu0 : u = 0
      · simp [hu0, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- tokValL
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank, wantCurBounce]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur, s3Blank]
    · -- tokHBaseL
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank, wantHashBounce]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur, s3Blank]
    · -- tokHBaseR
      by_cases hu0 : u = 0
      · simp [hu0, s3Blank]
      · rw [hL_in_end (by omega)]; simp [hu0, s3Blank]
    · -- tokHValL
      by_cases hur : u + 1 < progLen N
      · rw [hR_in_end hur]; simp [s3Blank, wantHashBounce]
      · rw [hfl.2.2.2.2.2.2.2.2.1]; simp [hur, s3Blank]
  rcases hstep_fields with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
    f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29⟩
  exact S3State.ext_nonClk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
    f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29

/-- Reusable probe-alignment identity: on any wanted slot (`u < L - 1`), `probeFormula` at
`t = 4 * q + u` equals `some 0` iff `u % (2 * N) = 2 * q`. -/
private theorem probeFormula_eq_some0_iff (wantSlot : USlotKind → Bool) (u : ℕ) (q : Fin N)
    (hu : u < progLen N - 1) (hw : wantSlot (slotKindOf (u / (2 * N))) = true) :
    probeFormula (N := N) wantSlot u (4 * q.1 + u) = some 0 ↔ u % (2 * N) = 2 * q.1 := by
  unfold probeFormula
  have hdm := Nat.div_add_mod u (2 * N)
  rw [mul_comm] at hdm
  simp only [hu, hw, and_self, ↓reduceIte]
  by_cases h : (u / (2 * N)) * (2 * N) + 3 * (u % (2 * N)) ≤ 4 * q.1 + u ∧
      4 * q.1 + u < (u / (2 * N)) * (2 * N) + 3 * (u % (2 * N)) + 3
  · simp only [h, and_self, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
    change 4 * q.1 + u - ((u / (2 * N)) * (2 * N) + 3 * (u % (2 * N))) = 0 ↔ u % (2 * N) = 2 * q.1
    omega
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    omega

/-- Exact `clk` firing characterization at `u = 0` during active step `r` (`δ < 6 * L - 1`). -/
private theorem expectedClk_step_fires (hN : 2 ≤ N) {r δ : ℕ} (hδ : δ < 6 * progLen N - 1) :
    let Δ := 2 * progLen N + r * (6 * progLen N) + δ
    (expectedClk (progLen N) Δ 0 == some .initL || expectedClk (progLen N) Δ 0 == some .r3L) = false ∧
    (expectedClk (progLen N) Δ 0 == some .r1L) = decide (δ = 2 * progLen N - 1) ∧
    (expectedClk (progLen N) Δ 0 == some .r2L) = decide (δ = 4 * progLen N - 1) := by
  intro Δ
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hsub_help : ∀ (a ph : ℕ), ph < 2 * progLen N →
      Δ = ph + (2 * progLen N) * a →
      expectedClk (progLen N) Δ 0 =
        if ph < progLen N then (if 0 = ph then some (clkTokFamily a).1 else none)
        else if ph = progLen N then (if 0 = progLen N - 1 then some (clkTokFamily a).2.1 else none)
        else (if 0 = 2 * progLen N - 1 - ph then some (clkTokFamily a).2.2 else none) := by
    intro a ph hph hΔ
    unfold expectedClk
    rw [hΔ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hph, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hph]
  by_cases h1 : δ < 2 * progLen N
  · have hΔ : Δ = δ + (2 * progLen N) * (3 * r + 1) := by dsimp [Δ]; ring
    rw [hsub_help (3 * r + 1) δ h1 hΔ]
    have hfam : clkTokFamily (3 * r + 1) = (.r1R, .r1PE, .r1L) := by
      unfold clkTokFamily
      simp only [show 3 * r + 1 ≠ 0 by omega, show (3 * r + 1 - 1) % 3 = 0 by omega, ↓reduceIte]
    rw [hfam]
    by_cases ha : δ < progLen N
    · by_cases h0 : 0 = δ <;> simp [ha, h0, show δ ≠ 2 * progLen N - 1 by omega,
        show δ ≠ 4 * progLen N - 1 by omega]
    · by_cases hb : δ = progLen N
      · simp [ha, hb, show ¬ (0 = progLen N - 1) by omega, show progLen N ≠ 2 * progLen N - 1 by omega,
          show progLen N ≠ 4 * progLen N - 1 by omega]
      · by_cases hc : δ = 2 * progLen N - 1
        · subst hc; simp [show ¬ (2 * progLen N - 1 < progLen N) by omega,
            show ¬ (2 * progLen N - 1 = progLen N) by omega,
            show 2 * progLen N - 1 ≠ 4 * progLen N - 1 by omega]
        · simp [ha, hb, hc, show ¬ (0 = 2 * progLen N - 1 - δ) by omega,
            show δ ≠ 4 * progLen N - 1 by omega]
  · by_cases h2 : δ < 4 * progLen N
    · have hΔ : Δ = (δ - 2 * progLen N) + (2 * progLen N) * (3 * r + 2) := by dsimp [Δ]; ring_nf; omega
      rw [hsub_help (3 * r + 2) (δ - 2 * progLen N) (by omega) hΔ]
      have hfam : clkTokFamily (3 * r + 2) = (.r2R, .r2PE, .r2L) := by
        unfold clkTokFamily
        simp only [show 3 * r + 2 ≠ 0 by omega, show (3 * r + 2 - 1) % 3 = 1 by omega, ↓reduceIte]
      rw [hfam]
      by_cases ha : δ - 2 * progLen N < progLen N
      · by_cases h0 : 0 = δ - 2 * progLen N <;> simp [ha, h0, show δ ≠ 2 * progLen N - 1 by omega,
          show δ ≠ 4 * progLen N - 1 by omega]
      · by_cases hb : δ - 2 * progLen N = progLen N
        · simp [ha, hb, show ¬ (0 = progLen N - 1) by omega, show δ ≠ 2 * progLen N - 1 by omega,
            show δ ≠ 4 * progLen N - 1 by omega]
        · by_cases hc : δ = 4 * progLen N - 1
          · subst hc; simp [show ¬ (4 * progLen N - 1 - 2 * progLen N < progLen N) by omega,
              show ¬ (4 * progLen N - 1 - 2 * progLen N = progLen N) by omega,
              show 2 * progLen N - 1 - (4 * progLen N - 1 - 2 * progLen N) = 0 by omega,
              show 4 * progLen N - 1 ≠ 2 * progLen N - 1 by omega]
          · simp [ha, hb, hc, show ¬ (0 = 2 * progLen N - 1 - (δ - 2 * progLen N)) by omega,
              show δ ≠ 2 * progLen N - 1 by omega]
    · have hΔ : Δ = (δ - 4 * progLen N) + (2 * progLen N) * (3 * r + 3) := by dsimp [Δ]; ring_nf; omega
      rw [hsub_help (3 * r + 3) (δ - 4 * progLen N) (by omega) hΔ]
      have hfam : clkTokFamily (3 * r + 3) = (.r3R, .r3PE, .r3L) := by
        unfold clkTokFamily
        simp only [show 3 * r + 3 ≠ 0 by omega, show (3 * r + 3 - 1) % 3 = 2 by omega, ↓reduceIte]
      rw [hfam]
      by_cases ha : δ - 4 * progLen N < progLen N
      · by_cases h0 : 0 = δ - 4 * progLen N <;> simp [ha, h0, show δ ≠ 2 * progLen N - 1 by omega,
          show δ ≠ 4 * progLen N - 1 by omega]
      · by_cases hb : δ - 4 * progLen N = progLen N
        · simp [ha, hb, show ¬ (0 = progLen N - 1) by omega, show δ ≠ 2 * progLen N - 1 by omega,
            show δ ≠ 4 * progLen N - 1 by omega]
        · simp [ha, hb, show ¬ (0 = 2 * progLen N - 1 - (δ - 4 * progLen N)) by omega,
            show δ ≠ 2 * progLen N - 1 by omega, show δ ≠ 4 * progLen N - 1 by omega]

/-- Exact 1-cell transition of `evalStepTok` across `u - 1 → u` (`0 < u < L`). -/
private theorem evalStepTok_succ (a b c : Fin N) (u : ℕ) (hu0 : 0 < u) (hu : u < progLen N) :
    let mL := expectedMeta M (by omega) e (u - 1)
    let hitA_L := decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblA ∧
      (u - 1) % 2 = 0 ∧ mL.progBit = true ∧ (u - 1) % (2 * N) = 2 * a.1)
    let hitB_L := decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblB ∧
      (u - 1) % 2 = 0 ∧ mL.progBit = true ∧ (u - 1) % (2 * N) = 2 * b.1)
    let hitC_L := decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblC ∧
      (u - 1) % 2 = 0 ∧ mL.progBit = true ∧ (u - 1) % (2 * N) = 2 * c.1)
    (match evalStepTok hN a b c (u - 1) with
     | .init sym => some (.init sym)
     | .step mA mB mC =>
       match mL.slotKind with
       | .tblA =>
         let a0 := if mL.isSlotStart then false else mA
         let b0 := if mL.isSlotStart then false else mB
         let c0 := if mL.isSlotStart then false else mC
         some (.step (a0 || hitA_L) b0 c0)
       | .tblB => some (.step mA (mB || hitB_L) mC)
       | .tblC => some (.step mA mB (mC || hitC_L))
       | _     => some (.step mA mB mC)) = some (evalStepTok hN a b c u) := by
  intro mL hitA_L hitB_L hitC_L
  have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
  have huL_lt : u - 1 < progLen N - 1 := by omega
  let sL := (u - 1) / (2 * N)
  let rL := (u - 1) % (2 * N)
  have hsL_lt : sL < 6 + 4 * N ^ 3 := by
    by_contra hge; push Not at hge
    have h1 : (6 + 4 * N ^ 3) * (2 * N) ≤ sL * (2 * N) := Nat.mul_le_mul_right _ hge
    have hdm := Nat.div_add_mod (u - 1) (2 * N); rw [mul_comm sL] at h1; dsimp [sL] at h1; omega
  have hrL_lt : rL < 2 * N := Nat.mod_lt _ (by omega)
  have huL_eq : sL * (2 * N) + rL = u - 1 := by
    have := Nat.div_add_mod (u - 1) (2 * N); dsimp [sL, rL]; linarith
  have hms := expectedMeta_slot M hN e sL rL hsL_lt hrL_lt
  dsimp only at hms; rw [huL_eq] at hms
  have hmL_sk : mL.slotKind = slotKindOf sL := hms.2.2.2.2.1
  have hmL_ss : mL.isSlotStart = decide (rL = 0) := hms.2.2.2.1
  by_cases h12L : u - 1 < 12 * N
  · have hsL6 : sL < 6 := by
      by_contra hge; push Not at hge
      have : 6 * (2 * N) ≤ sL * (2 * N) := Nat.mul_le_mul_right _ hge
      omega
    have hsk_not_tbl : mL.slotKind ≠ .tblA ∧ mL.slotKind ≠ .tblB ∧ mL.slotKind ≠ .tblC := by
      rw [hmL_sk]; interval_cases sL <;> simp [slotKindOf]
    have hevL : evalStepTok hN a b c (u - 1) = .step false false false := by
      unfold evalStepTok; simp [h12L]
    rw [hevL]
    have hmatch_eq : (match mL.slotKind with
        | .tblA => some (EvalTok.step ((if mL.isSlotStart then false else false) || hitA_L)
            (if mL.isSlotStart then false else false) (if mL.isSlotStart then false else false))
        | .tblB => some (EvalTok.step false (false || hitB_L) false)
        | .tblC => some (EvalTok.step false false (false || hitC_L))
        | _     => some (EvalTok.step false false false)) = some (EvalTok.step false false false) := by
      cases h : mL.slotKind <;> simp_all
    change (match mL.slotKind with
        | .tblA => some (EvalTok.step ((if mL.isSlotStart then false else false) || hitA_L)
            (if mL.isSlotStart then false else false) (if mL.isSlotStart then false else false))
        | .tblB => some (EvalTok.step false (false || hitB_L) false)
        | .tblC => some (EvalTok.step false false (false || hitC_L))
        | _     => some (EvalTok.step false false false)) = some (evalStepTok hN a b c u)
    rw [hmatch_eq]
    congr 1; unfold evalStepTok
    by_cases h12u : u < 12 * N
    · simp [h12u]
    · have hu12 : u = 12 * N := by omega
      have hu_lt : u < progLen N - 1 := by
        have : 0 < 4 * N ^ 3 := by positivity
        have : 12 * N < (6 + 4 * N ^ 3) * (2 * N) := by nlinarith
        omega
      have hdiv : u / (2 * N) = 6 := by
        rw [hu12, show 12 * N = (2 * N) * 6 by ring, Nat.mul_div_right _ (by omega)]
      have hmod : u % (2 * N) = 0 := by
        rw [hu12, show 12 * N = (2 * N) * 6 by ring, Nat.mul_mod_right]
      simp [h12u, hu_lt, hdiv, hmod]
  · have hsL6 : 6 ≤ sL := by
      by_contra hlt; push Not at hlt
      have : (sL + 1) * (2 * N) ≤ 6 * (2 * N) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    have h12u : ¬ (u < 12 * N) := by omega
    let m := (sL - 6) / 4
    let sub := (sL - 6) % 4
    let am : Fin N := ⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩
    let bm : Fin N := ⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩
    let cm : Fin N := ⟨m % N, Nat.mod_lt _ (by omega)⟩
    have hm_lt : m < N ^ 3 := by dsimp [m]; omega
    have hsk_sL : slotKindOf sL = match (sL - 6) % 4 with | 0 => .tblA | 1 => .tblB | 2 => .tblC | _ => .tblD := by
      conv_lhs => rw [show sL = (sL - 6) + 6 by omega]
      rfl
    have hslot_tbl : ∀ j : Fin N,
        slotFun M (by omega) e sL j =
          match (sL - 6) % 4 with
          | 0 => j == am | 1 => j == bm | 2 => j == cm
          | _ => j == e (M.Tr (e.symm am, e.symm bm, e.symm cm)) := by
      intro j; conv_lhs => rw [show sL = (sL - 6) + 6 by omega]
      have h4' : (sL - 6) % 4 = 0 ∨ (sL - 6) % 4 = 1 ∨ (sL - 6) % 4 = 2 ∨ (sL - 6) % 4 = 3 := by omega
      rcases h4' with h | h | h | h <;> simp [slotFun, h, am, bm, cm, m]
    have h4 : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 := by omega
    -- Helper for `u`'s div/mod in terms of `sL, rL`
    have hu_divmod_same : rL + 1 < 2 * N → u / (2 * N) = sL ∧ u % (2 * N) = rL + 1 := by
      intro hlt
      have hu_eq : u = (rL + 1) + (2 * N) * sL := by rw [mul_comm]; omega
      exact ⟨by rw [hu_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add],
             by rw [hu_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]⟩
    have hu_divmod_next : rL + 1 = 2 * N → u / (2 * N) = sL + 1 ∧ u % (2 * N) = 0 := by
      intro heq
      have hu_eq : u = 0 + (2 * N) * (sL + 1) := by rw [zero_add, mul_add, mul_one, mul_comm]; omega
      exact ⟨by rw [hu_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add],
             by rw [hu_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩
    have h2N_even : 2 * N * sL = 2 * (N * sL) := by ring
    have huL_mod2 : (u - 1) % 2 = rL % 2 := by
      have hdm := Nat.div_add_mod (u - 1) (2 * N)
      change 2 * N * sL + rL = u - 1 at hdm
      omega
    rcases h4 with hsub | hsub | hsub | hsub
    · -- `sub = 0` (`.tblA`)
      have hsL1_lt : sL + 1 < 6 + 4 * N ^ 3 := by dsimp [sub] at hsub; omega
      have hu_lt : u < progLen N - 1 := by
        have h1 : (sL + 1) * (2 * N) < (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_lt_mul_of_pos_right hsL1_lt (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have hhitA_eq : hitA_L = (am == a && decide (rL = 2 * am.1)) := by
        dsimp only [hitA_L]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        rw [show (u - 1) / (2 * N) = sL from rfl, show (u - 1) % (2 * N) = rL from rfl, hsk_sL, show (sL - 6) % 4 = 0 from hsub]
        constructor
        · rintro ⟨_, _, _, hpb, hr⟩
          have hpb' := hms.2.2.2.2.2 a hr
          rw [hpb', hslot_tbl a, show (sL - 6) % 4 = 0 from hsub] at hpb
          simp only [beq_iff_eq] at hpb
          exact ⟨hpb.symm, by rw [← hpb]; exact hr⟩
        · rintro ⟨rfl, hr⟩
          have hpb' := hms.2.2.2.2.2 am hr
          rw [hpb', hslot_tbl am, show (sL - 6) % 4 = 0 from hsub]
          exact ⟨huL_lt, rfl, by omega, by simp, hr⟩
      have hL_ev : evalStepTok hN a b c (u - 1) =
          if rL = 0 then (if m = 0 then .step false false false else
            let m' := m - 1
            .step ((⟨(m' / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == a)
                  ((⟨(m' / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == b)
                  ((⟨m' % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == c))
          else .step (am == a && decide (2 * am.1 < rL)) false false := by
        unfold evalStepTok; simp only [h12L, huL_lt, ↓reduceIte, show (u - 1) / (2 * N) = sL from rfl,
          show (u - 1) % (2 * N) = rL from rfl, show (sL - 6) % 4 = 0 from hsub, show (sL - 6) / 4 = m from rfl]
        rfl
      rw [hL_ev, hmL_sk, hsk_sL, show (sL - 6) % 4 = 0 from hsub, hmL_ss, hhitA_eq]
      by_cases hr0 : rL = 0
      · have hdm := hu_divmod_same (by omega)
        have h01 : decide (0 = 2 * am.1) = decide (2 * am.1 < 1) := by
          apply Bool.eq_iff_iff.mpr; simp
        simp only [hr0, decide_true, ↓reduceIte, Bool.false_or]
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte, h01]
          congr 1; unfold evalStepTok
          simp only [h12u, hu_lt, hdm.1, hdm.2, hr0, zero_add, show (sL - 6) % 4 = 0 from hsub,
            show (sL - 6) / 4 = m from rfl, ↓reduceIte, one_ne_zero]
          dsimp only [am]
        · simp only [hm0, ↓reduceIte, h01]
          congr 1; unfold evalStepTok
          simp only [h12u, hu_lt, hdm.1, hdm.2, hr0, zero_add, show (sL - 6) % 4 = 0 from hsub,
            show (sL - 6) / 4 = m from rfl, ↓reduceIte, one_ne_zero]
          dsimp only [am]
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : rL + 1 < 2 * N
        · have hdm := hu_divmod_same hlt
          congr 1; unfold evalStepTok
          simp only [h12u, hu_lt, hdm.1, hdm.2, show (sL - 6) % 4 = 0 from hsub,
            show (sL - 6) / 4 = m from rfl, ↓reduceIte, show rL + 1 ≠ 0 by omega]
          dsimp only [am]
          have hA : (((⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == a && decide (2 * ((m / (N * N)) % N) < rL)) ||
              ((⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == a && decide (rL = 2 * ((m / (N * N)) % N)))) =
              ((⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == a && decide (2 * ((m / (N * N)) % N) < rL + 1)) := by
            cases ((⟨(m / (N * N)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == a)
            · simp
            · simp only [Bool.true_and]; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          rw [hA]
        · have heq : rL + 1 = 2 * N := by omega
          have hdm := hu_divmod_next heq
          have ham := am.2
          have hsub_u : (sL + 1 - 6) % 4 = 1 := by dsimp [sub] at hsub; omega
          have hm_u : (sL + 1 - 6) / 4 = m := by dsimp [m, sub] at hsub ⊢; omega
          congr 1; unfold evalStepTok
          simp only [h12u, hu_lt, hdm.1, hdm.2, hsub_u, hm_u, ↓reduceIte]
          have h1 : decide (2 * am.1 < rL) = true := decide_eq_true (by omega)
          have h2 : decide (rL = 2 * am.1) = false := decide_eq_false (by omega)
          have h3 : decide (2 * bm.1 < 0) = false := decide_eq_false (by omega)
          simp only [h1, h2, h3, Bool.and_true, Bool.and_false, Bool.or_false]
          dsimp only [am, bm]; simp
    · -- `sub = 1` (`.tblB`)
      have hsL1_lt : sL + 1 < 6 + 4 * N ^ 3 := by dsimp [sub] at hsub; omega
      have hu_lt : u < progLen N - 1 := by
        have h1 : (sL + 1) * (2 * N) < (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_lt_mul_of_pos_right hsL1_lt (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have hhitB_eq : hitB_L = (bm == b && decide (rL = 2 * bm.1)) := by
        dsimp only [hitB_L]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        rw [show (u - 1) / (2 * N) = sL from rfl, show (u - 1) % (2 * N) = rL from rfl, hsk_sL, show (sL - 6) % 4 = 1 from hsub]
        constructor
        · rintro ⟨_, _, _, hpb, hr⟩
          have hpb' := hms.2.2.2.2.2 b hr
          rw [hpb', hslot_tbl b, show (sL - 6) % 4 = 1 from hsub] at hpb
          simp only [beq_iff_eq] at hpb
          exact ⟨hpb.symm, by rw [← hpb]; exact hr⟩
        · rintro ⟨rfl, hr⟩
          have hpb' := hms.2.2.2.2.2 bm hr
          rw [hpb', hslot_tbl bm, show (sL - 6) % 4 = 1 from hsub]
          exact ⟨huL_lt, rfl, by omega, by simp, hr⟩
      have hL_ev : evalStepTok hN a b c (u - 1) = .step (am == a) (bm == b && decide (2 * bm.1 < rL)) false := by
        unfold evalStepTok; simp only [h12L, huL_lt, ↓reduceIte, show (u - 1) / (2 * N) = sL from rfl,
          show (u - 1) % (2 * N) = rL from rfl, show (sL - 6) % 4 = 1 from hsub, show (sL - 6) / 4 = m from rfl]
        rfl
      rw [hL_ev, hmL_sk, hsk_sL, show (sL - 6) % 4 = 1 from hsub, hhitB_eq]
      by_cases hlt : rL + 1 < 2 * N
      · have hdm := hu_divmod_same hlt
        congr 1; unfold evalStepTok
        simp only [h12u, hu_lt, hdm.1, hdm.2, show (sL - 6) % 4 = 1 from hsub,
          show (sL - 6) / 4 = m from rfl, ↓reduceIte]
        dsimp only [am, bm]
        have hB : (((⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == b && decide (2 * ((m / N) % N) < rL)) ||
            ((⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == b && decide (rL = 2 * ((m / N) % N)))) =
            ((⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == b && decide (2 * ((m / N) % N) < rL + 1)) := by
          cases ((⟨(m / N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == b)
          · simp
          · simp only [Bool.true_and]; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [hB]
      · have heq : rL + 1 = 2 * N := by omega
        have hdm := hu_divmod_next heq
        have hbm := bm.2
        have hsub_u : (sL + 1 - 6) % 4 = 2 := by dsimp [sub] at hsub; omega
        have hm_u : (sL + 1 - 6) / 4 = m := by dsimp [m, sub] at hsub ⊢; omega
        congr 1; unfold evalStepTok
        simp only [h12u, hu_lt, hdm.1, hdm.2, hsub_u, hm_u, ↓reduceIte]
        have h1 : decide (2 * bm.1 < rL) = true := decide_eq_true (by omega)
        have h2 : decide (rL = 2 * bm.1) = false := decide_eq_false (by omega)
        have h3 : decide (2 * cm.1 < 0) = false := decide_eq_false (by omega)
        simp only [h1, h2, h3, Bool.and_true, Bool.and_false, Bool.or_false]
        dsimp only [am, bm, cm]; simp
    · -- `sub = 2` (`.tblC`)
      have hsL1_lt : sL + 1 < 6 + 4 * N ^ 3 := by dsimp [sub] at hsub; omega
      have hu_lt : u < progLen N - 1 := by
        have h1 : (sL + 1) * (2 * N) < (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_lt_mul_of_pos_right hsL1_lt (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have hhitC_eq : hitC_L = (cm == c && decide (rL = 2 * cm.1)) := by
        dsimp only [hitC_L]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        rw [show (u - 1) / (2 * N) = sL from rfl, show (u - 1) % (2 * N) = rL from rfl, hsk_sL, show (sL - 6) % 4 = 2 from hsub]
        constructor
        · rintro ⟨_, _, _, hpb, hr⟩
          have hpb' := hms.2.2.2.2.2 c hr
          rw [hpb', hslot_tbl c, show (sL - 6) % 4 = 2 from hsub] at hpb
          simp only [beq_iff_eq] at hpb
          exact ⟨hpb.symm, by rw [← hpb]; exact hr⟩
        · rintro ⟨rfl, hr⟩
          have hpb' := hms.2.2.2.2.2 cm hr
          rw [hpb', hslot_tbl cm, show (sL - 6) % 4 = 2 from hsub]
          exact ⟨huL_lt, rfl, by omega, by simp, hr⟩
      have hL_ev : evalStepTok hN a b c (u - 1) = .step (am == a) (bm == b) (cm == c && decide (2 * cm.1 < rL)) := by
        unfold evalStepTok; simp only [h12L, huL_lt, ↓reduceIte, show (u - 1) / (2 * N) = sL from rfl,
          show (u - 1) % (2 * N) = rL from rfl, show (sL - 6) % 4 = 2 from hsub, show (sL - 6) / 4 = m from rfl]
        rfl
      rw [hL_ev, hmL_sk, hsk_sL, show (sL - 6) % 4 = 2 from hsub, hhitC_eq]
      by_cases hlt : rL + 1 < 2 * N
      · have hdm := hu_divmod_same hlt
        congr 1; unfold evalStepTok
        simp only [h12u, hu_lt, hdm.1, hdm.2, show (sL - 6) % 4 = 2 from hsub,
          show (sL - 6) / 4 = m from rfl, ↓reduceIte]
        dsimp only [am, bm, cm]
        have hC' : (((⟨m % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == c && decide (2 * (m % N) < rL)) ||
            ((⟨m % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == c && decide (rL = 2 * (m % N)))) =
            ((⟨m % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == c && decide (2 * (m % N) < rL + 1)) := by
          cases ((⟨m % N, Nat.mod_lt _ (by omega)⟩ : Fin N) == c)
          · simp
          · simp only [Bool.true_and]; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [hC']
      · have heq : rL + 1 = 2 * N := by omega
        have hdm := hu_divmod_next heq
        have hcm := cm.2
        have hsub_u : (sL + 1 - 6) % 4 = 3 := by dsimp [sub] at hsub; omega
        have hm_u : (sL + 1 - 6) / 4 = m := by dsimp [m, sub] at hsub ⊢; omega
        congr 1; unfold evalStepTok
        simp only [h12u, hu_lt, hdm.1, hdm.2, hsub_u, hm_u, ↓reduceIte]
        have h1 : decide (2 * cm.1 < rL) = true := decide_eq_true (by omega)
        have h2 : decide (rL = 2 * cm.1) = false := decide_eq_false (by omega)
        simp only [h1, h2, Bool.and_true, Bool.and_false, Bool.or_false]
        dsimp only [am, bm, cm]
    · -- `sub = 3` (`.tblD`)
      have hL_ev : evalStepTok hN a b c (u - 1) = .step (am == a) (bm == b) (cm == c) := by
        unfold evalStepTok; simp only [h12L, huL_lt, ↓reduceIte, show (u - 1) / (2 * N) = sL from rfl,
          show (u - 1) % (2 * N) = rL from rfl, show (sL - 6) % 4 = 3 from hsub, show (sL - 6) / 4 = m from rfl]
        rfl
      rw [hL_ev, hmL_sk, hsk_sL, show (sL - 6) % 4 = 3 from hsub]
      by_cases hlt : rL + 1 < 2 * N
      · have hu_lt : u < progLen N - 1 := by
          have h1 : (sL + 1) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega
        have hdm := hu_divmod_same hlt
        congr 1; unfold evalStepTok
        simp only [h12u, hu_lt, hdm.1, hdm.2, show (sL - 6) % 4 = 3 from hsub,
          show (sL - 6) / 4 = m from rfl, ↓reduceIte]
        dsimp only [am, bm, cm]
      · have heq : rL + 1 = 2 * N := by omega
        have hdm := hu_divmod_next heq
        by_cases hlast : m + 1 = N ^ 3
        · have huE : ¬ (u < progLen N - 1) := by
            have hs_eq : sL + 1 = 6 + 4 * N ^ 3 := by dsimp [m, sub] at hlast hsub; omega
            have hu_eq : u = (sL + 1) * (2 * N) := by rw [Nat.add_mul, one_mul]; omega
            rw [hs_eq] at hu_eq; omega
          have hm_eq : N ^ 3 - 1 = m := by omega
          congr 1; unfold evalStepTok
          simp only [h12u, huE, ↓reduceIte, hm_eq]
          dsimp only [am, bm, cm]
        · have hu_lt : u < progLen N - 1 := by
            have hs_lt : sL + 1 < 6 + 4 * N ^ 3 := by dsimp [m, sub] at hlast hsub; omega
            have h1 : (sL + 1) * (2 * N) < (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_lt_mul_of_pos_right hs_lt (by omega)
            have : u = (sL + 1) * (2 * N) := by rw [Nat.add_mul, one_mul]; omega
            omega
          have hsub_u : (sL + 1 - 6) % 4 = 0 := by dsimp [sub] at hsub; omega
          have hm_u : (sL + 1 - 6) / 4 = m + 1 := by dsimp [m, sub] at hsub ⊢; omega
          congr 1; unfold evalStepTok
          simp only [h12u, hu_lt, hdm.1, hdm.2, hsub_u, hm_u, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          dsimp only [am, bm, cm]

private lemma evalStepTok_isStep (a b c : Fin N) (u : ℕ) :
    ∃ x y z, evalStepTok hN a b c u = .step x y z := by
  unfold evalStepTok
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · dsimp only
    match (u / (2 * N) - 6) % 4 with
    | 0 => split_ifs <;> exact ⟨_, _, _, rfl⟩
    | 1 => exact ⟨_, _, _, rfl⟩
    | 2 => exact ⟨_, _, _, rfl⟩
    | _ + 3 => exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

set_option maxHeartbeats 800000 in
/-- Stage 3B (Regime 4a, Part 1): preservation of the 17 ping/echo/broadcast/probe/tx fields
during active simulated step `r` (`δ < 6 * L - 1`, `δ → δ + 1`). -/
private theorem s3Exact_step_active_p1 {X : List StdSym} {s k u τ r δ : ℕ} {rL rC rR : UnivCell}
    (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (hu : u < progLen N)
    (hδ : δ < 6 * progLen N - 1)
    (htau : τ = (k - 1) * progLen N + 2 * progLen N + r * (6 * progLen N) + δ + 1)
    (hnb : S3Nb M hN e X s k u τ rL rC rR) :
    let s' := (stepS3 rL rC rR).1
    let t' := s3Exact M hN e X s k u (τ + 1)
    s'.ping = t'.ping ∧ s'.echo = t'.echo ∧ s'.pingH = t'.pingH ∧ s'.echoH = t'.echoH ∧
    s'.baseA = t'.baseA ∧ s'.valA = t'.valA ∧ s'.probeA = t'.probeA ∧
    s'.baseB = t'.baseB ∧ s'.valB = t'.valB ∧ s'.probeB = t'.probeB ∧
    s'.baseC = t'.baseC ∧ s'.valC = t'.valC ∧ s'.probeC = t'.probeC ∧
    s'.txBaseR = t'.txBaseR ∧ s'.txValR = t'.txValR ∧ s'.txBaseL = t'.txBaseL ∧ s'.txValL = t'.txValL := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL12 : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  have hfl := hnb.flags M hN e hs hk1 hks hu
  have hC := s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u) (by omega) htau
  have hT := s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u) (τ := τ + 1) (r := r) (δ := δ + 1) (by omega) (by omega)
  have hL_in : 0 < u → rL.s3 = _ := fun hu0 =>
    (hnb.nbL_in hu0).2.2.trans (s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u - 1) (by omega) htau)
  have hR_in : u + 1 < progLen N → rR.s3 = _ := fun hur =>
    (hnb.nbR_in hur).2.2.trans (s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u + 1) (by omega) htau)
  -- Cross-colony `rL.s3` at `u = 0, 1 < k`
  have hL_col : u = 0 → 1 < k →
      rL.s3.txBaseR = false ∧ rL.s3.txValR = decide (δ + 1 = 4 * (simQ M e X s (k - 1) r).1) := by
    intro hu0 hk2
    rw [(hnb.nbL_col hu0 hk2).2.2]
    have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
      conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
    have ha := (simQ M e X s (k - 1) r).2
    by_cases h5 : δ < 5 * progLen N
    · rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k - 1) (v := progLen N - 1) (r := r) (δ := δ + progLen N)
            (by omega) (by omega)]
      refine ⟨decide_eq_false (by omega), ?_⟩
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    · have h6 : (r + 1) * (6 * progLen N) = r * (6 * progLen N) + 6 * progLen N := by rw [Nat.add_mul, one_mul]
      rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k - 1) (v := progLen N - 1) (r := r + 1) (δ := δ - 5 * progLen N)
            (by omega) (by omega)]
      refine ⟨decide_eq_false (by omega), ?_⟩
      exact (decide_eq_false (by omega)).trans (decide_eq_false (by omega)).symm
  -- Cross-colony `rR.s3` at `u + 1 = L, k < s - 1`
  have hR_col : u + 1 = progLen N → k < s - 1 →
      rR.s3.txBaseL = decide (δ = progLen N) ∧ rR.s3.txValL = decide (δ = progLen N + 4 * (simQ M e X s (k + 1) r).1) := by
    intro huE hklt
    rw [(hnb.nbR_col huE hklt).2.2]
    have hmul : (k + 1 - 1) * progLen N = (k - 1) * progLen N + progLen N := by
      simp only [Nat.add_sub_cancel]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
    have hc := (simQ M e X s (k + 1) r).2
    by_cases hL : progLen N ≤ δ
    · rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k + 1) (v := 0) (r := r) (δ := δ - progLen N)
            (by omega) (by omega)]
      simp only [↓reduceIte]
      refine ⟨by apply Bool.eq_iff_iff.mpr; simp; omega, by apply Bool.eq_iff_iff.mpr; simp; omega⟩
    · cases r with
      | zero =>
        have hte := s3Exact_txL_false_early M hN e (X := X) (s := s) (k := k + 1) (τ := τ) (by omega)
        exact ⟨hte.1.trans (decide_eq_false (by omega)).symm, hte.2.trans (decide_eq_false (by omega)).symm⟩
      | succ r' =>
        have h6 : (r' + 1) * (6 * progLen N) = r' * (6 * progLen N) + 6 * progLen N := by rw [Nat.add_mul, one_mul]
        rw [s3Exact_active_eq M hN e (X := X) (s := s) (k := k + 1) (v := 0) (r := r') (δ := δ + 5 * progLen N)
              (by omega) (by omega)]
        have hb' := (simQ M e X s (k + 1) r').2
        simp only [↓reduceIte]
        exact ⟨(decide_eq_false (by omega)).trans (decide_eq_false (by omega)).symm,
               (decide_eq_false (by omega)).trans (decide_eq_false (by omega)).symm⟩
  -- Clock fires
  have hclk := expectedClk_step_fires hN (r := r) hδ
  have hfireR1_f : (decide (u = 0) && (rC.s3.clk == some .initL || rC.s3.clk == some .r3L)) = false := by
    by_cases hu0 : u = 0
    · subst hu0; rw [hnb.s3C, hC]; simpa using hclk.1
    · simp [hu0]
  have hfireR2_eq : (decide (u = 0) && (rC.s3.clk == some .r1L)) = decide (u = 0 ∧ δ = 2 * progLen N - 1) := by
    by_cases hu0 : u = 0
    · subst hu0; rw [hnb.s3C, hC]; simpa using hclk.2.1
    · simp [hu0]
  -- `fireValB`, `fireValHA`, `fireValHC`
  have ha := (simQ M e X s (k - 1) r).2
  have hb := (simQ M e X s k r).2
  have hc := (simQ M e X s (k + 1) r).2
  have hqH := (e M.hashCell).2
  have hfireValB : (decide (u = 0) && (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
      !(rR.s1.pmeta.getD defaultMeta).isStart && rR.s3.echo)) =
      decide (u = 0 ∧ 0 < (simQ M e X s k r).1 ∧ δ + 1 = 4 * (simQ M e X s k r).1) := by
    by_cases hu0 : u = 0
    · subst hu0
      have hur : 0 + 1 < progLen N := by omega
      rw [hfl.2.2.2.2.2.2.2.2.1, hR_in hur]; dsimp only
      simp only [hur, decide_true, Bool.true_and, true_and]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    · simp [hu0]
  have hfireValHA : (decide (u = 0) && (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
      !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some true))) =
      decide (u = 0 ∧ k = 1 ∧ 0 < (e M.hashCell).1 ∧ δ + 1 = 4 * (e M.hashCell).1) := by
    by_cases hu0 : u = 0
    · subst hu0
      have hur : 0 + 1 < progLen N := by omega
      rw [hfl.2.2.2.2.2.2.2.2.1, hR_in hur]; dsimp only
      simp only [hur, decide_true, Bool.true_and, true_and]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      split_ifs with h1 h2
      · simp; omega
      · simp; omega
      · simp; omega
    · simp [hu0]
  have hfireValHC : (decide (u = 0) && (decide (k = s - 1) && decide (u = 0 ∧ δ = 2 * progLen N - 1) && rC.s3.hashMark ||
      (rR.inp != .hash && rR.s1.pmeta.isSome && !rR.s1.isStub &&
       !(rR.s1.pmeta.getD defaultMeta).isStart && (rR.s3.echoH == some false)))) =
      decide (u = 0 ∧ k = s - 1 ∧ δ + 1 = 2 * progLen N + 4 * (e M.hashCell).1) := by
    by_cases hu0 : u = 0
    · subst hu0
      have hur : 0 + 1 < progLen N := by omega
      rw [hfl.2.2.2.2.2.2.2.2.1, hnb.s3C, hC, hR_in hur]; dsimp only
      simp only [hur, decide_true, Bool.true_and, true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      split_ifs with h1 h2
      · simp; omega
      · simp; omega
      · simp; omega
    · simp [hu0]
  have hhdr0 := expectedMeta_hdr0_iff M hN e u hu
  dsimp only [stepS3]
  rw [hT, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1]
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
             hfireR1_f, hfireR2_eq, Bool.false_and, Bool.and_false, Bool.or_false,
             hfireValB, hfireValHA, hfireValHC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ping
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, beq_iff_eq, decide_eq_true_eq, hhdr0]
      omega
  · -- echo
    rw [hfl.2.2.2.2.2.2.2.2.1]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases hur : u + 1 < progLen N
      · rw [hR_in hur]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨hpos, _, _, h1⟩ | ⟨⟨hpos, _, h1⟩, h2⟩⟩
          · exact ⟨hpos, by omega, by omega, by omega⟩
          · split_ifs at h2 with hle
            · simp only [decide_eq_true_eq] at h2; exact ⟨hpos, by omega, by omega, by omega⟩
            · omega
        · rintro ⟨hpos, _, hlt, heq⟩
          refine ⟨⟨hu0, hur⟩, ?_⟩
          by_cases hlast : u + 1 = 2 * (simQ M e X s k r).1
          · right
            refine ⟨⟨hpos, by omega, by omega⟩, ?_⟩
            simp only [show δ ≤ 4 * progLen N + (u + 1) by omega, ↓reduceIte, decide_eq_true_eq]; omega
          · left; exact ⟨hpos, by omega, by omega, by omega⟩
      · simp [hur, show ¬ (0 < (simQ M e X s k r).1 ∧ 1 ≤ u ∧ u < 2 * (simQ M e X s k r).1 ∧ δ + 1 = 4 * (simQ M e X s k r).1 - u) by omega]
  · -- pingH
    by_cases hu0 : u = 0
    · subst hu0
      rw [hnb.s3C, hC]; dsimp only
      by_cases h : k = s - 1 ∧ δ = 2 * progLen N - 1 ∧ 0 < (e M.hashCell).1
      · have hne : decide (0 = 2 * (e M.hashCell).1) = false := decide_eq_false (by omega)
        simp [h, hne, show 0 < N by omega, show (e M.hashCell).1 ≠ 0 by omega,
              show progLen N ≠ 0 by omega,
              show 2 * progLen N - 1 + 1 = 2 * progLen N by omega,
              show ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 0 < 2 * N ∧ δ + 1 = 0) by omega]
      · have hnot1 : (decide (k = s - 1) && decide (δ = 2 * progLen N - 1) && !decide (0 = 2 * (e M.hashCell).1)) = false := by
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, iff_false]; omega
        simp only [true_and, hnot1, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              show ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 0 < 2 * N ∧ δ + 1 = 0) by omega,
              show ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 0 < 2 * N ∧ δ + 1 = 2 * progLen N + 0) by omega]
    · simp only [hu0, decide_false, false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                 Bool.not_false, Bool.true_and]
      rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]; dsimp only
      by_cases hu2N : u < 2 * N
      · have hsk0 : (expectedMeta M (by omega) e u).slotKind = .hdr0 := hhdr0.mpr hu2N
        simp only [show 0 < u ∨ 1 < k from Or.inl (by omega), decide_true, hsk0, beq_self_eq_true,
                   Bool.true_and, ↓reduceIte]
        by_cases h1 : k = 1 ∧ 0 < (e M.hashCell).1 ∧ u - 1 < 2 * N ∧ δ = u - 1
        · simp [h1, show u < 2 * N by omega, show δ + 1 = u by omega, show u - 1 + 1 = u by omega]
        · have h1' : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ δ + 1 = u) := by omega
          by_cases h2 : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u - 1 < 2 * N ∧ δ = 2 * progLen N + (u - 1)
          · have h2' : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ δ + 1 = 2 * progLen N + u := by omega
            simp only [h1, h1', h2, h2', ↓reduceIte]
          · simp [h1, h1', h2, show ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u < 2 * N ∧ δ + 1 = 2 * progLen N + u) by omega]
      · have hne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
        simp [hne, hu2N]
  · -- echoH
    rw [hfl.2.2.2.2.2.2.2.2.1]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases hur : u + 1 < progLen N
      · rw [hR_in hur]; dsimp only
        simp only [hu0, decide_false, hur, decide_true, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        by_cases hA : k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ δ + 1 = 4 * (e M.hashCell).1 - u
        · simp only [hA, ↓reduceIte]
          by_cases hlast : u + 1 = 2 * (e M.hashCell).1
          · have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
            have he2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1)) := by omega
            have hp1 : k = 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = u + 1 := by omega
            simp only [he1, he2, ↓reduceIte, Option.orElse_none]
            simp only [hlast, decide_true, ↓reduceIte, hp1]
          · have he1 : k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1) := by omega
            simp only [he1, ↓reduceIte, Option.orElse_some]
        · simp only [hA, ↓reduceIte]
          by_cases hB : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ δ + 1 = 2 * progLen N + 4 * (e M.hashCell).1 - u
          · simp only [hB, ↓reduceIte]
            by_cases hlast : u + 1 = 2 * (e M.hashCell).1
            · have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
              have he2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1)) := by omega
              have hp1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = u + 1) := by omega
              have hp2 : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = 2 * progLen N + (u + 1) := by omega
              simp only [he1, he2, ↓reduceIte, Option.orElse_none]
              simp only [hp1, hp2, hlast, decide_true, ↓reduceIte]
            · have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
              have he2 : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1) := by omega
              simp only [he1, he2, ↓reduceIte, Option.orElse_some]
          · simp only [hB, ↓reduceIte]
            have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
            have he2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1)) := by omega
            simp only [he1, he2, ↓reduceIte, Option.orElse_none]
            by_cases hhm : u + 1 = 2 * (e M.hashCell).1
            · have hp1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = u + 1) := by omega
              have hp2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = 2 * progLen N + (u + 1)) := by omega
              simp only [hp1, hp2, ↓reduceIte]
              simp only [hhm, decide_true, ↓reduceIte]
            · simp [hhm]
      · simp only [hu0, decide_false, hur, Bool.not_false, Bool.false_or, ↓reduceIte]
        have h1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ δ + 1 = 4 * (e M.hashCell).1 - u) := by omega
        have h2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ δ + 1 = 2 * progLen N + 4 * (e M.hashCell).1 - u) := by omega
        simp [h1, h2]
  · -- baseA
    by_cases hu0 : u = 0
    · subst hu0; by_cases hk : k = 1
      · simp [hk]
      · rw [hfl.2.2.2.2.2.2.1, (hL_col rfl (by omega)).1]; simp [hk]
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- valA
    by_cases hu0 : u = 0
    · subst hu0; by_cases hk : k = 1
      · subst hk; rw [show 1 - 1 = 0 by omega, simQ_zero]
        apply Bool.eq_iff_iff.mpr; simp; omega
      · rw [hfl.2.2.2.2.2.2.1, (hL_col rfl (by omega)).2]
        apply Bool.eq_iff_iff.mpr; simp [hk, show 1 < k by omega]
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- probeA
    rw [hnb.s3C, hC]
    by_cases hu0 : u = 0
    · subst hu0
      have hhdr0_0 : (expectedMeta M (by omega) e 0).slotKind = .hdr0 := (expectedMeta_hdr0_iff M hN e 0 (by omega)).mpr (by omega)
      unfold stepProbe probeFormula; simp [hhdr0_0, slotKindOf]
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      have hst : (expectedMeta M (by omega) e u).isStart = false := by rw [hfl.2.2.2.2.1]; simp [hu0]
      have hbu : decide (δ + 1 = u) = decide (δ = u - 1) := by
        apply Bool.eq_iff_iff.mpr; simp; omega
      simpa [hu0, show 0 < u by omega, show 0 < u ∨ 1 < k from Or.inl (by omega), hst, hbu] using
        stepProbe_probeFormula M hN e (· == .tblA) rfl rfl u δ hu
  · -- baseB
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- valB
    by_cases hu0 : u = 0
    · subst hu0
      by_cases h : δ + 1 = 4 * (simQ M e X s k r).1
      · simp [h, show 0 < (simQ M e X s k r).1 by omega]
      · simp [h, show ¬ (0 < (simQ M e X s k r).1 ∧ δ + 1 = 4 * (simQ M e X s k r).1) by omega]
    · simp only [hu0, decide_false, false_and, ↓reduceIte, Bool.not_false, Bool.true_and]
      rw [hfl.2.2.2.2.2.2.1, hL_in (by omega), hfl.2.2.2.2.2.2.2.2.2.1 (by omega)]; dsimp only
      simp only [show 0 < u ∨ 1 < k from Or.inl (by omega), decide_true, ↓reduceIte]
      by_cases h : δ = 4 * (simQ M e X s k r).1 + (u - 1)
      · have h' : δ + 1 = 4 * (simQ M e X s k r).1 + u := by omega
        have hif1 : (if δ = 4 * (simQ M e X s k r).1 + (u - 1) then
            some (⟨decide (8 * N + 2 * (simQ M e X s k r).1 < u - 1) && (symToBits (M.output (e.symm (simQ M e X s k r)))).1,
                  decide (10 * N + 2 * (simQ M e X s k r).1 < u - 1) && (symToBits (M.output (e.symm (simQ M e X s k r)))).2⟩ : OutCarry)
            else none) =
            some ⟨decide (8 * N + 2 * (simQ M e X s k r).1 < u - 1) && (symToBits (M.output (e.symm (simQ M e X s k r)))).1,
                  decide (10 * N + 2 * (simQ M e X s k r).1 < u - 1) && (symToBits (M.output (e.symm (simQ M e X s k r)))).2⟩ := by
          simp [h]
        have hif2 : (if δ + 1 = 4 * (simQ M e X s k r).1 + u then
            some (⟨decide (8 * N + 2 * (simQ M e X s k r).1 < u) && (symToBits (M.output (e.symm (simQ M e X s k r)))).1,
                  decide (10 * N + 2 * (simQ M e X s k r).1 < u) && (symToBits (M.output (e.symm (simQ M e X s k r)))).2⟩ : OutCarry)
            else none) =
            some ⟨decide (8 * N + 2 * (simQ M e X s k r).1 < u) && (symToBits (M.output (e.symm (simQ M e X s k r)))).1,
                  decide (10 * N + 2 * (simQ M e X s k r).1 < u) && (symToBits (M.output (e.symm (simQ M e X s k r)))).2⟩ := by
          simp [h']
        rw [hif1, hif2, h]; simp only [Option.map_some, Option.some.injEq]
        have huL_lt : u - 1 < progLen N - 1 := by omega
        have hmatch4 := expectedMeta_slot_match M hN e 4 (by omega) (u - 1) (by omega)
        have hmatch5 := expectedMeta_slot_match M hN e 5 (by omega) (u - 1) (by omega)
        rw [show 4 * (2 * N) + 2 * N = 10 * N by ring, show 4 * (2 * N) = 8 * N by ring] at hmatch4
        rw [show 5 * (2 * N) + 2 * N = 12 * N by ring, show 5 * (2 * N) = 10 * N by ring] at hmatch5
        have hcond4 : ((expectedMeta M (by omega) e (u - 1)).slotKind == .hdr4 &&
            (expectedMeta M (by omega) e (u - 1)).isEven &&
            probeFormula (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (u - 1) (4 * (simQ M e X s k r).1 + (u - 1)) == some 0) =
            decide (u - 1 = 8 * N + 2 * (simQ M e X s k r).1) := by
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hsk4, _⟩, hpr⟩
            have hrange := hmatch4.mp hsk4
            have hdiv : (u - 1) / (2 * N) = 4 := by
              have h1 : 4 * (2 * N) ≤ u - 1 := by omega
              have h2 : u - 1 < 5 * (2 * N) := by omega
              exact Nat.div_eq_of_lt_le h1 (by linarith)
            have hw : (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (slotKindOf ((u - 1) / (2 * N))) = true := by
              rw [hdiv]; rfl
            have hmod := (probeFormula_eq_some0_iff (N := N) _ (u - 1) (simQ M e X s k r) huL_lt hw).mp hpr
            have hdm := Nat.div_add_mod (u - 1) (2 * N); rw [hdiv, hmod] at hdm; omega
          · intro heq
            have hsk4 : (expectedMeta M (by omega) e (u - 1)).slotKind = .hdr4 := hmatch4.mpr (by omega)
            have hdiv : (u - 1) / (2 * N) = 4 := by
              rw [heq, show 8 * N + 2 * (simQ M e X s k r).1 = 2 * (simQ M e X s k r).1 + (2 * N) * 4 by ring,
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            have hmod : (u - 1) % (2 * N) = 2 * (simQ M e X s k r).1 := by
              rw [heq, show 8 * N + 2 * (simQ M e X s k r).1 = 2 * (simQ M e X s k r).1 + (2 * N) * 4 by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have hw : (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (slotKindOf ((u - 1) / (2 * N))) = true := by
              rw [hdiv]; rfl
            have hpr := (probeFormula_eq_some0_iff (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (u - 1) (simQ M e X s k r) huL_lt hw).mpr hmod
            have hms := expectedMeta_slot M hN e 4 (2 * (simQ M e X s k r).1) (by omega) (by omega)
            dsimp only at hms; rw [show 4 * (2 * N) + 2 * (simQ M e X s k r).1 = u - 1 by omega] at hms
            exact ⟨⟨hsk4, by rw [hms.2.2.1]; simp⟩, hpr⟩
        have hcond5 : ((expectedMeta M (by omega) e (u - 1)).slotKind == .hdr5 &&
            (expectedMeta M (by omega) e (u - 1)).isEven &&
            probeFormula (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (u - 1) (4 * (simQ M e X s k r).1 + (u - 1)) == some 0) =
            decide (u - 1 = 10 * N + 2 * (simQ M e X s k r).1) := by
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hsk5, _⟩, hpr⟩
            have hrange := hmatch5.mp hsk5
            have hdiv : (u - 1) / (2 * N) = 5 := by
              have h1 : 5 * (2 * N) ≤ u - 1 := by omega
              have h2 : u - 1 < 6 * (2 * N) := by omega
              exact Nat.div_eq_of_lt_le h1 (by linarith)
            have hw : (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (slotKindOf ((u - 1) / (2 * N))) = true := by
              rw [hdiv]; rfl
            have hmod := (probeFormula_eq_some0_iff (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (u - 1) (simQ M e X s k r) huL_lt hw).mp hpr
            have hdm := Nat.div_add_mod (u - 1) (2 * N); rw [hdiv, hmod] at hdm; omega
          · intro heq
            have hsk5 : (expectedMeta M (by omega) e (u - 1)).slotKind = .hdr5 := hmatch5.mpr (by omega)
            have hdiv : (u - 1) / (2 * N) = 5 := by
              rw [heq, show 10 * N + 2 * (simQ M e X s k r).1 = 2 * (simQ M e X s k r).1 + (2 * N) * 5 by ring,
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            have hmod : (u - 1) % (2 * N) = 2 * (simQ M e X s k r).1 := by
              rw [heq, show 10 * N + 2 * (simQ M e X s k r).1 = 2 * (simQ M e X s k r).1 + (2 * N) * 5 by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have hw : (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (slotKindOf ((u - 1) / (2 * N))) = true := by
              rw [hdiv]; rfl
            have hpr := (probeFormula_eq_some0_iff (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (u - 1) (simQ M e X s k r) huL_lt hw).mpr hmod
            have hms := expectedMeta_slot M hN e 5 (2 * (simQ M e X s k r).1) (by omega) (by omega)
            dsimp only at hms; rw [show 5 * (2 * N) + 2 * (simQ M e X s k r).1 = u - 1 by omega] at hms
            exact ⟨⟨hsk5, by rw [hms.2.2.1]; simp⟩, hpr⟩
        rw [hcond4, hcond5]
        by_cases h4 : u - 1 = 8 * N + 2 * (simQ M e X s k r).1
        · have hms := expectedMeta_slot M hN e 4 (2 * (simQ M e X s k r).1) (by omega) (by omega)
          dsimp only at hms; rw [show 4 * (2 * N) + 2 * (simQ M e X s k r).1 = u - 1 by omega] at hms
          have hpb := hms.2.2.2.2.2 (simQ M e X s k r) rfl
          rw [hpb]
          simp only [h4, decide_true, ↓reduceIte,
            show 8 * N + 2 * (simQ M e X s k r).1 ≠ 10 * N + 2 * (simQ M e X s k r).1 by omega,
            show 8 * N + 2 * (simQ M e X s k r).1 < u by omega,
            show ¬ (10 * N + 2 * (simQ M e X s k r).1 < u) by omega,
            show ¬ (10 * N + 2 * (simQ M e X s k r).1 < 8 * N + 2 * (simQ M e X s k r).1) by omega,
            decide_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, slotFun]
          rfl
        · by_cases h5 : u - 1 = 10 * N + 2 * (simQ M e X s k r).1
          · have hms := expectedMeta_slot M hN e 5 (2 * (simQ M e X s k r).1) (by omega) (by omega)
            dsimp only at hms; rw [show 5 * (2 * N) + 2 * (simQ M e X s k r).1 = u - 1 by omega] at hms
            have hpb := hms.2.2.2.2.2 (simQ M e X s k r) rfl
            rw [hpb]
            simp only [h4, h5, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              show 10 * N + 2 * (simQ M e X s k r).1 ≠ 8 * N + 2 * (simQ M e X s k r).1 by omega,
              show 8 * N + 2 * (simQ M e X s k r).1 < 10 * N + 2 * (simQ M e X s k r).1 by omega,
              show 8 * N + 2 * (simQ M e X s k r).1 < u by omega,
              show 10 * N + 2 * (simQ M e X s k r).1 < u by omega,
              Bool.true_and, slotFun]
            rfl
          · simp only [h4, h5, decide_false, Bool.false_eq_true, ↓reduceIte]
            congr 1; congr 1
            · rw [show decide (8 * N + 2 * (simQ M e X s k r).1 < u - 1) =
                decide (8 * N + 2 * (simQ M e X s k r).1 < u) by apply Bool.eq_iff_iff.mpr; simp; omega]
            · rw [show decide (10 * N + 2 * (simQ M e X s k r).1 < u - 1) =
                decide (10 * N + 2 * (simQ M e X s k r).1 < u) by apply Bool.eq_iff_iff.mpr; simp; omega]
      · simp [h, show ¬ (δ + 1 = 4 * (simQ M e X s k r).1 + u) by omega]
  · -- probeB
    rw [hnb.s3C, hC]
    by_cases hu0 : u = 0
    · subst hu0
      have hhdr0_0 : (expectedMeta M (by omega) e 0).slotKind = .hdr0 := (expectedMeta_hdr0_iff M hN e 0 (by omega)).mpr (by omega)
      unfold stepProbe probeFormula; simp [hhdr0_0, slotKindOf]
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      have hst : (expectedMeta M (by omega) e u).isStart = false := by rw [hfl.2.2.2.2.1]; simp [hu0]
      have hbu : decide (δ + 1 = u) = decide (δ = u - 1) := by
        apply Bool.eq_iff_iff.mpr; simp; omega
      simpa [hu0, show 0 < u by omega, show 0 < u ∨ 1 < k from Or.inl (by omega), hst, hbu] using
        stepProbe_probeFormula M hN e (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) rfl rfl u δ hu
  · -- baseC
    by_cases hu0 : u = 0
    · subst hu0
      have hur : 0 + 1 < progLen N := by omega
      rw [hfl.2.2.2.2.2.2.2.2.1, hR_in hur]; dsimp only
      simp only [hur, decide_true, Bool.true_and, add_zero, true_and]
      by_cases hk : k = s - 1
      · simp [hk]; omega
      · simp [hk, show k < s - 1 by omega]; omega
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- valC
    by_cases hu0 : u = 0
    · subst hu0
      have hur : 0 + 1 < progLen N := by omega
      rw [hfl.2.2.2.2.2.2.2.2.1, hR_in hur]; dsimp only
      simp only [hur, decide_true, Bool.true_and, add_zero, true_and]
      by_cases hk : k = s - 1
      · subst hk; rw [show s - 1 + 1 = s by omega, simQ_right]; simp
      · simp [hk, show k < s - 1 by omega]; omega
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- probeC
    rw [hnb.s3C, hC]
    by_cases hu0 : u = 0
    · subst hu0
      have hhdr0_0 : (expectedMeta M (by omega) e 0).slotKind = .hdr0 := (expectedMeta_hdr0_iff M hN e 0 (by omega)).mpr (by omega)
      unfold stepProbe probeFormula; by_cases h2L : 2 * progLen N ≤ δ <;> simp [h2L, hhdr0_0, slotKindOf]
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      by_cases h2L : 2 * progLen N ≤ δ
      · have h2L' : 2 * progLen N ≤ δ + 1 := by omega
        have hsub : δ + 1 - 2 * progLen N = (δ - 2 * progLen N) + 1 := by omega
        simp only [h2L, h2L', hsub, ↓reduceIte]
        have hbase_eq : decide (δ = 2 * progLen N + (u - 1)) = decide (δ - 2 * progLen N = u - 1) := by
          apply Bool.eq_iff_iff.mpr; simp; omega
        rw [hbase_eq]
        have hst : (expectedMeta M (by omega) e u).isStart = false := by rw [hfl.2.2.2.2.1]; simp [hu0]
        have hbu : decide ((δ - 2 * progLen N) + 1 = u) = decide (δ - 2 * progLen N = u - 1) := by
          apply Bool.eq_iff_iff.mpr; simp; omega
        simpa [hu0, show 0 < u by omega, show 0 < u ∨ 1 < k from Or.inl (by omega), hst, hbu] using
          stepProbe_probeFormula M hN e (· == .tblC) rfl rfl u (δ - 2 * progLen N) hu
      · by_cases h2Le : δ + 1 = 2 * progLen N
        · simp only [h2L, show 2 * progLen N ≤ δ + 1 by omega, show δ + 1 - 2 * progLen N = 0 by omega, ↓reduceIte]
          rw [probeFormula_zero hN _ rfl u]
          unfold stepProbe
          have hbase_f : decide (δ = 2 * progLen N + (u - 1)) = false := decide_eq_false (by omega)
          simp [hbase_f]
        · simp only [h2L, show ¬ (2 * progLen N ≤ δ + 1) by omega, ↓reduceIte]
          unfold stepProbe
          have hbase_f : decide (δ = 2 * progLen N + (u - 1)) = false := decide_eq_false (by omega)
          simp [hbase_f]
  · -- txBaseR
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- txValR
    by_cases hu0 : u = 0
    · subst hu0; apply Bool.eq_iff_iff.mpr; simp; omega
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega)]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · -- txBaseL
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [hfl.2.2.2.2.2.2.2.1]
      simp only [hu0, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
      by_cases hur : u + 1 < progLen N
      · rw [hR_in hur]; simp only [hur, true_or, decide_true, Bool.true_and, show u + 1 ≠ 0 by omega, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp; omega
      · have huE : u + 1 = progLen N := by omega
        by_cases hk : k < s - 1
        · rw [(hR_col huE hk).1]; simp only [hk, or_true, decide_true, Bool.true_and]
          apply Bool.eq_iff_iff.mpr; simp; omega
        · simp [hur, hk]
  · -- txValL
    by_cases hu0 : u = 0
    · subst hu0; apply Bool.eq_iff_iff.mpr; simp; omega
    · rw [hfl.2.2.2.2.2.2.2.1]
      simp only [hu0, decide_false, false_and, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte]
      by_cases hur : u + 1 < progLen N
      · rw [hR_in hur]; simp only [hur, true_or, decide_true, Bool.true_and, show u + 1 ≠ 0 by omega, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp; omega
      · have huE : u + 1 = progLen N := by omega
        by_cases hk : k < s - 1
        · rw [(hR_col huE hk).2]; simp only [hk, or_true, decide_true, Bool.true_and]
          apply Bool.eq_iff_iff.mpr; simp; omega
        · simp [hur, hk]

set_option maxHeartbeats 800000 in
/-- Stage 3B (Regime 4a, Part 2): preservation of the 12 hit/evalW/bounce/curState/hashMark fields
during active simulated step `r` (`δ < 6 * L - 1`, `δ → δ + 1`). -/
private theorem s3Exact_step_active_p2 {X : List StdSym} {s k u τ r δ : ℕ} {rL rC rR : UnivCell}
    (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (hu : u < progLen N)
    (hδ : δ < 6 * progLen N - 1)
    (htau : τ = (k - 1) * progLen N + 2 * progLen N + r * (6 * progLen N) + δ + 1)
    (hnb : S3Nb M hN e X s k u τ rL rC rR) :
    let s' := (stepS3 rL rC rR).1
    let t' := s3Exact M hN e X s k u (τ + 1)
    s'.curState = t'.curState ∧ s'.hashMark = t'.hashMark ∧
    s'.hitA = t'.hitA ∧ s'.hitB = t'.hitB ∧ s'.hitC = t'.hitC ∧
    s'.evalW = t'.evalW ∧
    s'.tokBaseL = t'.tokBaseL ∧ s'.tokBaseR = t'.tokBaseR ∧ s'.tokValL = t'.tokValL ∧
    s'.tokHBaseL = t'.tokHBaseL ∧ s'.tokHBaseR = t'.tokHBaseR ∧ s'.tokHValL = t'.tokHValL := by
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL12 : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  have hfl := hnb.flags M hN e hs hk1 hks hu
  have hC := s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u) (by omega) htau
  have hT := s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u) (τ := τ + 1) (r := r) (δ := δ + 1) (by omega) (by omega)
  have hL_in : 0 < u → rL.s3 = _ := fun hu0 =>
    (hnb.nbL_in hu0).2.2.trans (s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u - 1) (by omega) htau)
  have hR_in : u + 1 < progLen N → rR.s3 = _ := fun hur =>
    (hnb.nbR_in hur).2.2.trans (s3Exact_active_eq M hN e (X := X) (s := s) (k := k) (v := u + 1) (by omega) htau)
  dsimp only at hC hT hL_in hR_in
  -- `fireInit = false`, `fireR3 = decide (u = 0 ∧ δ = 4 * L - 1)`
  have hfireInit_f : (decide (u = 0) && ((decide (k = 1) && rC.s2.goSimL.isSome) ||
      (rL.inp != .hash && rL.s1.pmeta.isSome && !rL.s1.isStub && rL.s3.goInitR))) = false := by
    rw [hnb.goC, hfl.2.2.2.2.2.2.1]
    by_cases hu0 : u = 0
    · subst hu0
      have hne0 : τ ≠ 0 := by omega
      simp only [decide_true, Bool.true_and, hne0, and_false, decide_false, Bool.and_false, Bool.false_or]
      by_cases hk2 : 1 < k
      · simp only [hk2, or_true, decide_true, Bool.true_and]
        rw [(hnb.nbL_col rfl hk2).2.2]
        have hgo_eq : (s3Exact M hN e X s (k - 1) (progLen N - 1) τ).goInitR =
            decide ((k - 1 - 1) * progLen N + 1 + (progLen N - 1) = τ) := by
          unfold s3Exact; dsimp only; split_ifs <;> rfl
        rw [hgo_eq]
        have hmul : (k - 1) * progLen N = (k - 1 - 1) * progLen N + progLen N := by
          conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, Nat.add_mul, one_mul]
        exact decide_eq_false (by omega)
      · simp [hk2]
    · simp [hu0]
  have hclk := expectedClk_step_fires hN (r := r) hδ
  have hfireR3_eq : (decide (u = 0) && (rC.s3.clk == some .r2L)) = decide (u = 0 ∧ δ = 4 * progLen N - 1) := by
    by_cases hu0 : u = 0
    · subst hu0; rw [hnb.s3C, hC]; simpa using hclk.2.2
    · simp [hu0]
  set a := simQ M e X s (k - 1) r
  set b := simQ M e X s k r
  set c := simQ M e X s (k + 1) r
  set d := simQ M e X s k (r + 1)
  set sD := 6 + 4 * tripleIdx a b c + 3
  set uD := sD * (2 * N)
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  have hqH := (e M.hashCell).2
  have hhdr0 := expectedMeta_hdr0_iff M hN e u hu
  have hsD_lt : sD < 6 + 4 * N ^ 3 := by
    have := tripleIdx_lt a b c; dsimp [sD]; omega
  have huD_pos : 12 * N ≤ uD := by dsimp [uD, sD]; nlinarith
  have huD_le : uD + 2 * N ≤ progLen N - 1 := by
    have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
    have h1 : (sD + 1) * (2 * N) ≤ (6 + 4 * N ^ 3) * (2 * N) := Nat.mul_le_mul_right _ hsD_lt
    rw [Nat.add_mul, one_mul] at h1; dsimp [uD]; omega
  have hd_eq : d = e (M.Tr (e.symm a, e.symm b, e.symm c)) := by
    simpa [a, b, c, d] using simQ_succ M e X s k r hk1
  have hslotD : slotFun M (by omega) e sD = fun j => j == d := by
    rw [hd_eq]
    exact (slotFun_table M (by omega) e a b c).2.2.2
  -- Helper: metadata `slotKind` and `isEven` for `hitA/hitB/hitC`
  have hsk_u : (expectedMeta M (by omega) e u).slotKind =
      if u < progLen N - 1 then slotKindOf (u / (2 * N)) else .colEnd :=
    expectedMeta_slotKind_eq M hN e u hu
  have hev_u : u < progLen N - 1 → (expectedMeta M (by omega) e u).isEven = decide (u % 2 = 0) := by
    intro hult
    have hL : progLen N - 1 = (6 + 4 * N ^ 3) * (2 * N) := by unfold progLen; ring_nf; omega
    have hq_lt : u / (2 * N) < 6 + 4 * N ^ 3 := by
      by_contra hge; push Not at hge
      have h1 : (6 + 4 * N ^ 3) * (2 * N) ≤ (u / (2 * N)) * (2 * N) := Nat.mul_le_mul_right _ hge
      have hdm := Nat.div_add_mod u (2 * N); rw [mul_comm (u / (2 * N))] at h1; omega
    have hms := expectedMeta_slot M hN e (u / (2 * N)) (u % (2 * N)) hq_lt (Nat.mod_lt _ (by omega))
    dsimp only at hms
    have hu_eq : (u / (2 * N)) * (2 * N) + u % (2 * N) = u := by have := Nat.div_add_mod u (2 * N); linarith
    rw [hu_eq] at hms
    rw [hms.2.2.1]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    have hdm := Nat.div_add_mod u (2 * N)
    have h2 : 2 * N * (u / (2 * N)) = 2 * (N * (u / (2 * N))) := by ring
    omega
  dsimp only [stepS3]
  rw [hT, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.2.1]
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
             hfireInit_f, hfireR3_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- curState
    rw [hnb.s3C, hC]
    by_cases hu2N : u < 2 * N
    · have hsk0 : (expectedMeta M (by omega) e u).slotKind = .hdr0 := hhdr0.mpr hu2N
      simp only [hsk0, bne_self_eq_false, ↓reduceIte]
      obtain ⟨xS, yS, zS, hst⟩ := evalStepTok_isStep hN a b c u
      have hnot_init0 : ((if δ = 4 * progLen N + u then some (evalStepTok hN a b c u) else none) ==
          some (EvalTok.init .zero)) = false := by
        by_cases h : δ = 4 * progLen N + u
        · simp [h, hst]
        · simp [h]
      have his_step : (match (if δ = 4 * progLen N + u then some (evalStepTok hN a b c u) else none) with
          | some (.step _ _ _) => true | _ => false) = decide (δ = 4 * progLen N + u) := by
        by_cases h : δ = 4 * progLen N + u
        · simp [h, hst]
        · simp [h]
      rw [hnot_init0, his_step]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hhit : δ = 4 * progLen N + u
      · simp only [hhit, decide_true, ↓reduceIte, show ¬ (4 * progLen N + u + 1 ≤ 4 * progLen N + u) by omega]
        exact (decide_eq_false (by omega)).symm
      · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : δ ≤ 4 * progLen N + u
        · have hle' : δ + 1 ≤ 4 * progLen N + u := by omega
          have hcoll_f : ((decide (u = 0) && decide (u < uD ∧ δ = 4 * progLen N + 2 * uD - u) &&
              decide (u < uD + 2 * d.1 ∧ δ = 4 * progLen N + 2 * uD + 4 * d.1 - u)) ||
              (!decide (u = 0) && decide (1 ≤ u ∧ u < 2 * N ∧ δ = 4 * progLen N + 2 * uD + u) &&
              decide (u < uD + 2 * d.1 ∧ δ = 4 * progLen N + 2 * uD + 4 * d.1 - u))) = false := by
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, iff_false]
            rintro (⟨⟨rfl, _, h1⟩, _, h2⟩ | ⟨⟨_, _, _, h1⟩, _, h2⟩) <;> omega
          rw [hcoll_f]; simp [hle, hle']
        · have hle' : ¬ (δ + 1 ≤ 4 * progLen N + u) := by omega
          have hcoll : ((decide (u = 0) && decide (u < uD ∧ δ = 4 * progLen N + 2 * uD - u) &&
              decide (u < uD + 2 * d.1 ∧ δ = 4 * progLen N + 2 * uD + 4 * d.1 - u)) ||
              (!decide (u = 0) && decide (1 ≤ u ∧ u < 2 * N ∧ δ = 4 * progLen N + 2 * uD + u) &&
              decide (u < uD + 2 * d.1 ∧ δ = 4 * progLen N + 2 * uD + 4 * d.1 - u))) =
              decide (u = 2 * d.1 ∧ δ = 4 * progLen N + 2 * uD + 2 * d.1) := by
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq]
            constructor
            · rintro (⟨⟨rfl, _, h1⟩, _, h2⟩ | ⟨⟨hu0, _, _, h1⟩, _, h2⟩) <;> omega
            · rintro ⟨huq, hδe⟩
              by_cases hu0 : u = 0
              · left; exact ⟨⟨hu0, by omega, by omega⟩, by omega, by omega⟩
              · right; exact ⟨⟨hu0, by omega, hu2N, by omega⟩, by omega, by omega⟩
          simp only [hle, hle', ↓reduceIte, hcoll]
          by_cases hc' : u = 2 * d.1 ∧ δ = 4 * progLen N + 2 * uD + 2 * d.1
          · simp [hc']
          · simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    · have hskne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
      simp only [bne_iff_ne, ne_eq, hskne, not_false_eq_true, ↓reduceIte]
      split_ifs <;> exact (decide_eq_false (by omega)).symm
  · -- hashMark
    rw [hnb.s3C, hC]
    by_cases hu2N : u < 2 * N
    · simp [hhdr0.mpr hu2N]
    · have hskne : (expectedMeta M (by omega) e u).slotKind ≠ .hdr0 := fun h => hu2N (hhdr0.mp h)
      simp [hskne, show u ≠ 2 * (e M.hashCell).1 by omega]
  · -- hitA
    rw [hnb.s3C, hC]
    by_cases hev : δ = 4 * progLen N + u
    · simp [hev, show ¬ (δ + 1 ≤ 4 * progLen N + u) by omega]
    · simp only [hev, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      by_cases hult : u < progLen N - 1
      · by_cases hsk : slotKindOf (u / (2 * N)) = .tblA
        · have hsk' : (expectedMeta M (by omega) e u).slotKind = .tblA := by rw [hsk_u]; simp [hult, hsk]
          have hhw : (· == USlotKind.tblA) (slotKindOf (u / (2 * N))) = true := by rw [hsk]; rfl
          by_cases hval : δ = 4 * a.1 + u
          · have hpr := probeFormula_eq_some0_iff (N := N) (· == .tblA) u a hult hhw
            simp only [hsk', beq_self_eq_true, hev_u hult, hval, decide_true, Bool.true_and, Bool.and_true]
            by_cases hset : u % 2 = 0 ∧ (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * a.1
            · have hpr' : probeFormula (N := N) (· == .tblA) u (4 * a.1 + u) = some 0 := hpr.mpr hset.2.2
              simp [hset.1, hset.2.1, hpr', hult, hsk, hset.2.2, show 4 * a.1 + u < 4 * a.1 + u + 1 by omega,
                    show 4 * a.1 + u + 1 ≤ 4 * progLen N + u by omega]
            · have hcond_f : (decide (u % 2 = 0) && (expectedMeta M (by omega) e u).progBit &&
                  (probeFormula (N := N) (· == .tblA) u (4 * a.1 + u) == some 0)) = false := by
                apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                  hpr, Bool.false_eq_true, iff_false]; exact fun ⟨⟨h1, h2⟩, h3⟩ => hset ⟨h1, h2, h3⟩
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              constructor <;> (rintro ⟨_, _, h3, h4, h5, _, _⟩; exact absurd ⟨h3, h4, h5⟩ hset)
          · simp only [hval, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor <;> (rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, h4, h5, by omega, by omega⟩)
        · have hsk' : (expectedMeta M (by omega) e u).slotKind ≠ .tblA := by rw [hsk_u]; simp [hult, hsk]
          simp [hsk', hsk]
      · have hsk' : (expectedMeta M (by omega) e u).slotKind ≠ .tblA := by rw [hsk_u]; simp [hult]
        simp [hsk', hult]
  · -- hitB
    rw [hnb.s3C, hC]
    by_cases hev : δ = 4 * progLen N + u
    · simp [hev, show ¬ (δ + 1 ≤ 4 * progLen N + u) by omega]
    · simp only [hev, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      by_cases hult : u < progLen N - 1
      · by_cases hsk : slotKindOf (u / (2 * N)) = .tblB
        · have hsk' : (expectedMeta M (by omega) e u).slotKind = .tblB := by rw [hsk_u]; simp [hult, hsk]
          have hhw : (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) (slotKindOf (u / (2 * N))) = true := by
            rw [hsk]; rfl
          by_cases hval : δ = 4 * b.1 + u
          · have hpr := probeFormula_eq_some0_iff (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) u b hult hhw
            simp only [hsk', beq_self_eq_true, hev_u hult, hval, ↓reduceIte, Option.isSome_some,
                       Bool.true_and, Bool.and_true]
            by_cases hset : u % 2 = 0 ∧ (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * b.1
            · have hpr' : probeFormula (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) u (4 * b.1 + u) = some 0 :=
                hpr.mpr hset.2.2
              simp [hset.1, hset.2.1, hpr', hult, hsk, hset.2.2, show 4 * b.1 + u < 4 * b.1 + u + 1 by omega,
                    show 4 * b.1 + u + 1 ≤ 4 * progLen N + u by omega]
            · have hcond_f : (decide (u % 2 = 0) && (expectedMeta M (by omega) e u).progBit &&
                  (probeFormula (N := N) (fun sk => sk == .hdr4 || sk == .hdr5 || sk == .tblB) u (4 * b.1 + u) == some 0)) = false := by
                apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                  hpr, Bool.false_eq_true, iff_false]; exact fun ⟨⟨h1, h2⟩, h3⟩ => hset ⟨h1, h2, h3⟩
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              constructor <;> (rintro ⟨_, _, h3, h4, h5, _, _⟩; exact absurd ⟨h3, h4, h5⟩ hset)
          · simp only [hval, ↓reduceIte, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor <;> (rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, h4, h5, by omega, by omega⟩)
        · have hsk' : (expectedMeta M (by omega) e u).slotKind ≠ .tblB := by rw [hsk_u]; simp [hult, hsk]
          simp [hsk', hsk]
      · have hsk' : (expectedMeta M (by omega) e u).slotKind ≠ .tblB := by rw [hsk_u]; simp [hult]
        simp [hsk', hult]
  · -- hitC
    rw [hnb.s3C, hC]
    by_cases hev : δ = 4 * progLen N + u
    · simp [hev, show ¬ (δ + 1 ≤ 4 * progLen N + u) by omega]
    · simp only [hev, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      by_cases hult : u < progLen N - 1
      · by_cases hsk : slotKindOf (u / (2 * N)) = .tblC
        · have hsk' : (expectedMeta M (by omega) e u).slotKind = .tblC := by rw [hsk_u]; simp [hult, hsk]
          have hhw : (· == USlotKind.tblC) (slotKindOf (u / (2 * N))) = true := by rw [hsk]; rfl
          by_cases hval : δ = 2 * progLen N + 4 * c.1 + u
          · have hpr := probeFormula_eq_some0_iff (N := N) (· == .tblC) u c hult hhw
            have h2L : 2 * progLen N ≤ 2 * progLen N + 4 * c.1 + u := by omega
            have hsub : 2 * progLen N + 4 * c.1 + u - 2 * progLen N = 4 * c.1 + u := by omega
            simp only [hsk', beq_self_eq_true, hev_u hult, hval, h2L, hsub, decide_true, ↓reduceIte,
                       Bool.true_and, Bool.and_true]
            by_cases hset : u % 2 = 0 ∧ (expectedMeta M (by omega) e u).progBit = true ∧ u % (2 * N) = 2 * c.1
            · have hpr' : probeFormula (N := N) (· == .tblC) u (4 * c.1 + u) = some 0 := hpr.mpr hset.2.2
              simp [hset.1, hset.2.1, hpr', hult, hsk, hset.2.2,
                    show 2 * progLen N + 4 * c.1 + u < 2 * progLen N + 4 * c.1 + u + 1 by omega,
                    show 2 * progLen N + 4 * c.1 + u + 1 ≤ 4 * progLen N + u by omega]
            · have hcond_f : (decide (u % 2 = 0) && (expectedMeta M (by omega) e u).progBit &&
                  (probeFormula (N := N) (· == .tblC) u (4 * c.1 + u) == some 0)) = false := by
                apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                  hpr, Bool.false_eq_true, iff_false]; exact fun ⟨⟨h1, h2⟩, h3⟩ => hset ⟨h1, h2, h3⟩
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              constructor <;> (rintro ⟨_, _, h3, h4, h5, _, _⟩; exact absurd ⟨h3, h4, h5⟩ hset)
          · simp only [hval, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor <;> (rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, h4, h5, by omega, by omega⟩)
        · have hsk' : (expectedMeta M (by omega) e u).slotKind ≠ .tblC := by rw [hsk_u]; simp [hult, hsk]
          simp [hsk', hsk]
      · have hsk' : (expectedMeta M (by omega) e u).slotKind ≠ .tblC := by rw [hsk_u]; simp [hult]
        simp [hsk', hult]
  · -- evalW
    by_cases hu0 : u = 0
    · subst hu0
      by_cases h4L : δ = 4 * progLen N - 1
      · simp only [h4L, true_and, decide_true, ↓reduceIte, show 4 * progLen N - 1 + 1 = 4 * progLen N + 0 by omega]
        congr 1; unfold evalStepTok; simp [show 0 < 12 * N by omega]
      · simp [h4L, show δ + 1 ≠ 4 * progLen N by omega]
    · simp only [hu0, decide_false, false_and, ↓reduceIte, Bool.not_false, Bool.true_and]
      rw [hfl.2.2.2.2.2.2.1, hL_in (by omega), hfl.2.2.2.2.2.2.2.2.2.1 (by omega)]
      simp only [show 0 < u ∨ 1 < k from Or.inl (by omega), decide_true, ↓reduceIte]
      by_cases hhit : δ = 4 * progLen N + (u - 1)
      · have hhit' : 4 * progLen N + (u - 1) + 1 = 4 * progLen N + u := by omega
        simp only [hhit, hhit', ↓reduceIte]
        have hhA : decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblA ∧ (u - 1) % 2 = 0 ∧
            (expectedMeta M (by omega) e (u - 1)).progBit = true ∧ (u - 1) % (2 * N) = 2 * a.1 ∧
            4 * a.1 + (u - 1) < 4 * progLen N + (u - 1) ∧ 4 * progLen N + (u - 1) ≤ 4 * progLen N + (u - 1)) =
            decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblA ∧ (u - 1) % 2 = 0 ∧
            (expectedMeta M (by omega) e (u - 1)).progBit = true ∧ (u - 1) % (2 * N) = 2 * a.1) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, _, _⟩; exact ⟨h1, h2, h3, h4, h5⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5, by omega, by omega⟩
        have hhB : decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblB ∧ (u - 1) % 2 = 0 ∧
            (expectedMeta M (by omega) e (u - 1)).progBit = true ∧ (u - 1) % (2 * N) = 2 * b.1 ∧
            4 * b.1 + (u - 1) < 4 * progLen N + (u - 1) ∧ 4 * progLen N + (u - 1) ≤ 4 * progLen N + (u - 1)) =
            decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblB ∧ (u - 1) % 2 = 0 ∧
            (expectedMeta M (by omega) e (u - 1)).progBit = true ∧ (u - 1) % (2 * N) = 2 * b.1) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, _, _⟩; exact ⟨h1, h2, h3, h4, h5⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5, by omega, by omega⟩
        have hhC : decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblC ∧ (u - 1) % 2 = 0 ∧
            (expectedMeta M (by omega) e (u - 1)).progBit = true ∧ (u - 1) % (2 * N) = 2 * c.1 ∧
            2 * progLen N + 4 * c.1 + (u - 1) < 4 * progLen N + (u - 1) ∧ 4 * progLen N + (u - 1) ≤ 4 * progLen N + (u - 1)) =
            decide (u - 1 < progLen N - 1 ∧ slotKindOf ((u - 1) / (2 * N)) = .tblC ∧ (u - 1) % 2 = 0 ∧
            (expectedMeta M (by omega) e (u - 1)).progBit = true ∧ (u - 1) % (2 * N) = 2 * c.1) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, _, _⟩; exact ⟨h1, h2, h3, h4, h5⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5, by omega, by omega⟩
        rw [hhA, hhB, hhC]
        congr 1
        exact evalStepTok_succ M hN e a b c u (by omega) hu
      · simp [hhit, show ¬ (δ + 1 = 4 * progLen N + u) by omega]
  · -- tokBaseL
    rw [hfl.2.2.2.2.2.2.2.2.1]
    by_cases hur : u + 1 < progLen N
    · rw [hR_in hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
      simp only [hur, decide_true, Bool.true_and]
      have hwant : wantCurBounce (if δ = 4 * progLen N + (u + 1) then some (evalStepTok hN a b c (u + 1)) else none)
          (expectedMeta M (by omega) e (u + 1)).slotKind =
          decide (δ = 4 * progLen N + (u + 1) ∧ uD ≤ u + 1 ∧ u + 1 < uD + 2 * N) := by
        by_cases h1 : δ = 4 * progLen N + (u + 1)
        · have hw := wantCurBounce_evalStepTok M hN e a b c (u + 1) hur
          dsimp only at hw; simp only [h1, ↓reduceIte, hw, true_and]; rfl
        · simp [h1, wantCurBounce]
      rw [hwant]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hlt, heq⟩ | ⟨hst, h1, hlo, hhi⟩)
        · exact ⟨by omega, by omega⟩
        · have hoh := expectedMeta_oneHot_iff M hN e sD hsD_lt d hslotD (u + 1) hlo hhi
          rw [hoh.1, decide_eq_true_eq] at hst; exact ⟨by omega, by omega⟩
      · rintro ⟨hlt, heq⟩
        by_cases hlast : u + 1 = uD
        · right
          have hoh := expectedMeta_oneHot_iff M hN e sD hsD_lt d hslotD (u + 1) (by omega) (by omega)
          exact ⟨by rw [hoh.1]; simp [hlast]; rfl, by omega, by omega, by omega⟩
        · left; exact ⟨by omega, by omega⟩
    · simp only [hur, decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm
  · -- tokBaseR
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [hfl.2.2.2.2.2.2.1, hL_in (by omega), hfl.2.2.2.2.2.2.2.2.2.1 (by omega)]
      have hmL_isS : (expectedMeta M (by omega) e (u - 1)).isStart = decide (u - 1 = 0) := by
        have := expectedMeta_isStart_iff M hN e (x := u)
        simpa [Nat.mod_eq_of_lt (show u - 1 < progLen N by omega)] using this
      rw [hmL_isS]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq, hhdr0]
      constructor
      · rintro ⟨⟨⟨_, hu2N⟩, _⟩, ⟨_, _, heq⟩ | ⟨_, _, heq⟩⟩ <;> exact ⟨by omega, hu2N, by omega⟩
      · rintro ⟨_, hu2N, heq⟩
        refine ⟨⟨⟨hu0, hu2N⟩, Or.inl (by omega)⟩, ?_⟩
        by_cases hu1 : u = 1
        · left; exact ⟨by omega, by omega, by omega⟩
        · right; exact ⟨by omega, by omega, by omega⟩
  · -- tokValL
    rw [hfl.2.2.2.2.2.2.2.2.1]
    by_cases hur : u + 1 < progLen N
    · rw [hR_in hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
      simp only [hur, decide_true, Bool.true_and]
      have hwant : wantCurBounce (if δ = 4 * progLen N + (u + 1) then some (evalStepTok hN a b c (u + 1)) else none)
          (expectedMeta M (by omega) e (u + 1)).slotKind =
          decide (δ = 4 * progLen N + (u + 1) ∧ uD ≤ u + 1 ∧ u + 1 < uD + 2 * N) := by
        by_cases h1 : δ = 4 * progLen N + (u + 1)
        · have hw := wantCurBounce_evalStepTok M hN e a b c (u + 1) hur
          dsimp only at hw; simp only [h1, ↓reduceIte, hw, true_and]; rfl
        · simp [h1, wantCurBounce]
      rw [hwant]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hlt, heq⟩ | ⟨⟨hev, hpb⟩, h1, hlo, hhi⟩)
        · exact ⟨by omega, by omega⟩
        · have hoh := expectedMeta_oneHot_iff M hN e sD hsD_lt d hslotD (u + 1) hlo hhi
          have h' : ((expectedMeta M (by omega) e (u + 1)).isEven && (expectedMeta M (by omega) e (u + 1)).progBit) = true := by
            simp [hev, hpb]
          rw [hoh.2, decide_eq_true_eq] at h'; exact ⟨by omega, by omega⟩
      · rintro ⟨hlt, heq⟩
        by_cases hlast : u + 1 = uD + 2 * d.1
        · right
          have hoh := expectedMeta_oneHot_iff M hN e sD hsD_lt d hslotD (u + 1) (by omega) (by omega)
          have h' : ((expectedMeta M (by omega) e (u + 1)).isEven && (expectedMeta M (by omega) e (u + 1)).progBit) = true := by
            rw [hoh.2]; simp [hlast]; rfl
          rw [Bool.and_eq_true] at h'
          exact ⟨h', by omega, by omega, by omega⟩
        · left; exact ⟨by omega, by omega⟩
    · simp only [hur, decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm
  · -- tokHBaseL
    rw [hfl.2.2.2.2.2.2.2.2.1]
    by_cases hur : u + 1 < progLen N
    · rw [hR_in hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
      simp only [hur, decide_true, Bool.true_and, Bool.false_or]
      obtain ⟨xS, yS, zS, hst⟩ := evalStepTok_isStep hN a b c (u + 1)
      have hw : wantHashBounce (if δ = 4 * progLen N + (u + 1) then some (evalStepTok hN a b c (u + 1)) else none)
          (expectedMeta M (by omega) e (u + 1)).slotKind = false := by
        by_cases h : δ = 4 * progLen N + (u + 1)
        · simp [h, hst, wantHashBounce]
        · simp [h, wantHashBounce]
      simp [hw]
    · simp [hur]
  · -- tokHBaseR
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [hL_in (by omega)]; simp [hu0]
  · -- tokHValL
    rw [hfl.2.2.2.2.2.2.2.2.1]
    by_cases hur : u + 1 < progLen N
    · rw [hR_in hur, hfl.2.2.2.2.2.2.2.2.2.2 hur]
      simp only [hur, decide_true, Bool.true_and, Bool.false_or]
      obtain ⟨xS, yS, zS, hst⟩ := evalStepTok_isStep hN a b c (u + 1)
      have hw : wantHashBounce (if δ = 4 * progLen N + (u + 1) then some (evalStepTok hN a b c (u + 1)) else none)
          (expectedMeta M (by omega) e (u + 1)).slotKind = false := by
        by_cases h : δ = 4 * progLen N + (u + 1)
        · simp [h, hst, wantHashBounce]
        · simp [h, wantHashBounce]
      simp [hw]
    · simp [hur]

set_option maxHeartbeats 800000 in
/-- **Stage 3 Exact Trajectory Theorem:** For every Stage-3 tick `τ : ℕ`, every colony
`k ∈ [1, s - 1]`, and every offset `u < L`, the `s3` state of `univMedium` at
`((k - 1) * L + 1 + u, T_sim0 + τ)` equals `s3Exact M hN e X s k u τ`. -/
private theorem univ_s3_exact {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hT1 : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁
      c.out = .star ∧
      c.s1 = s1Fixed M hN e s x ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
    ∀ (τ k u : ℕ), 1 ≤ k → k ≤ s - 1 → u < L →
      (η (((k - 1) * L + 1 + u : ℕ) : ℤ) (T_sim0 + τ)).s3 = s3Exact M hN e X s k u τ := by
  dsimp only
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hW_split : progLen N * s = (s - 1) * progLen N + progLen N := by
    rw [mul_comm (progLen N) s, Nat.sub_mul, one_mul]
    have : progLen N ≤ s * progLen N := Nat.le_mul_of_pos_left (progLen N) (by omega)
    omega
  have hs2 := univ_stage2_done M hN e hs hX hT1
  dsimp only at hs2
  have hs3_step := univ_s3_step_and_stub M hN e hs hX hT1
  dsimp only at hs3_step
  have hs3_clk := univ_s3_goInitR_clk M hN e hs hX hT1
  dsimp only at hs3_clk
  let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1)
  intro τ
  induction τ with
  | zero =>
    intro k u hk1 hks hu
    have hp := colPos_props M hN e hs hk1 hks hu
    dsimp only at hp
    have h0 := (hs2.2 (2 * (s - 1) + 1 + (s - 2) * progLen N + (s - 1) * progLen N - 1) (le_refl _)
      ((k - 1) * progLen N + 1 + u) hp.1 hp.2.2.1).2.1
    rw [add_zero, h0]
    unfold s3Exact
    have hle : 0 ≤ (k - 1) * progLen N := Nat.zero_le _
    have hne : ¬ ((k - 1) * progLen N + 1 + u = 0) := by omega
    simp [hle, hne, s3Blank]
  | succ τ' ih =>
    intro k u hk1 hks hu
    have hp := colPos_props M hN e hs hk1 hks hu
    dsimp only at hp
    have hclk_next := hs3_clk (τ' + 1) k u hk1 hks hu
    have hstep := (hs3_step.1 τ' ((k - 1) * progLen N + 1 + u) hp.1 hp.2.2.1).2.2.1
    rw [hstep]
    -- Build `S3Nb` at `(k, u, τ')`
    have hnb : S3Nb M hN e X s k u τ'
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) - 1) (T_sim0 + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) (T_sim0 + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1) (T_sim0 + τ')) := by
      constructor
      · exact (hs3_step.1 τ' _ hp.1 hp.2.2.1).1
      · exact (hs3_step.1 τ' _ hp.1 hp.2.2.1).2.1
      · intro hu0; subst hu0; rw [add_zero]; exact hs3_step.2.1 τ' k hk1 hks
      · exact ih k u hk1 hks hu
      · intro hu0
        have hcast : (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) - 1 = (((k - 1) * progLen N + 1 + (u - 1) : ℕ) : ℤ) := by omega
        rw [hcast]
        have hpL := colPos_props M hN e hs hk1 hks (u := u - 1) (by omega); dsimp only at hpL
        exact ⟨(univ_inp_at M hN e hs hX _ hpL.1 hpL.2.2.1 _).2,
               (hs3_step.1 τ' _ hpL.1 hpL.2.2.1).1,
               ih k (u - 1) hk1 hks (by omega)⟩
      · intro hu0 hk1'
        subst hu0 hk1'
        have h0 : ((((1 - 1) * progLen N + 1 + 0 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0]
        exact congrArg UnivCell.inp (univMedium.compTraj_wall_left (encodeProg M (by omega) e ++ X) (progLen N * s) (T_sim0 + τ'))
      · intro hu0 hk2
        have hmul : (k - 1) * progLen N = (k - 2) * progLen N + progLen N := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, Nat.add_mul, one_mul]
        have hcast : (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) - 1 = (((k - 2) * progLen N + 1 + (progLen N - 1) : ℕ) : ℤ) := by omega
        rw [hcast]
        have hpL := colPos_props M hN e hs (k := k - 1) (u := progLen N - 1) (by omega) (by omega) (by omega)
        dsimp only at hpL; rw [show k - 1 - 1 = k - 2 by omega] at hpL
        exact ⟨(univ_inp_at M hN e hs hX _ hpL.1 hpL.2.2.1 _).2,
               (hs3_step.1 τ' _ hpL.1 hpL.2.2.1).1,
               by simpa [show k - 1 - 1 = k - 2 by omega] using ih (k - 1) (progLen N - 1) (by omega) (by omega) (by omega)⟩
      · intro hur
        have hcast : (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1 = (((k - 1) * progLen N + 1 + (u + 1) : ℕ) : ℤ) := by omega
        rw [hcast]
        have hpR := colPos_props M hN e hs hk1 hks hur; dsimp only at hpR
        exact ⟨(univ_inp_at M hN e hs hX _ hpR.1 hpR.2.2.1 _).2,
               (hs3_step.1 τ' _ hpR.1 hpR.2.2.1).1,
               ih k (u + 1) hk1 hks hur⟩
      · intro huE hklast
        have hmul : (s - 1) * progLen N = (k - 1) * progLen N + progLen N := by
          conv_lhs => rw [show s - 1 = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
        have hcast : (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1 = (((s - 1) * progLen N + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hst1 := (hs3_step.1 τ' ((s - 1) * progLen N + 1) (by omega) (by omega)).1
        exact ⟨by rw [hst1]; dsimp [s1Fixed]; simp,
               hs3_step.2.2 τ' ((s - 1) * progLen N + 1) (by omega) (by omega)⟩
      · intro huE hklt
        have hmul : k * progLen N = (k - 1) * progLen N + progLen N := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
        have hcast : (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1 = ((k * progLen N + 1 + 0 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hpR := colPos_props M hN e hs (k := k + 1) (u := 0) (by omega) (by omega) (by omega)
        dsimp only at hpR; rw [show k + 1 - 1 = k by omega] at hpR
        exact ⟨(univ_inp_at M hN e hs hX _ hpR.1 hpR.2.2.1 _).2,
               (hs3_step.1 τ' _ hpR.1 hpR.2.2.1).1,
               by simpa [show k + 1 - 1 = k by omega] using ih (k + 1) 0 (by omega) (by omega) (by omega)⟩
    -- Obtain `nonClk` equality by cases on `τ'`
    have hnonClk : (stepS3
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) - 1) (T_sim0 + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) (T_sim0 + τ'))
        (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1) (T_sim0 + τ'))).1 =
        { s3Exact M hN e X s k u (τ' + 1) with
          goInitR := (stepS3
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) - 1) (T_sim0 + τ'))
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) (T_sim0 + τ'))
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1) (T_sim0 + τ'))).1.goInitR
          clk := (stepS3
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) - 1) (T_sim0 + τ'))
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (((k - 1) * progLen N + 1 + u : ℕ) : ℤ) (T_sim0 + τ'))
            (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) ((((k - 1) * progLen N + 1 + u : ℕ) : ℤ) + 1) (T_sim0 + τ'))).1.clk } := by
      by_cases hlt : τ' < (k - 1) * progLen N + 2 * progLen N
      · exact s3Exact_step_idle_init M hN e hs hX hk1 hks hu hlt hnb
      · by_cases heq : τ' = (k - 1) * progLen N + 2 * progLen N
        · exact s3Exact_step_enter_step M hN e hs hk1 hks hu (rNext := 0) (by omega) hnb
        · let Δ := τ' - (k - 1) * progLen N - 1
          let r := (Δ - 2 * progLen N) / (6 * progLen N)
          let δ := (Δ - 2 * progLen N) % (6 * progLen N)
          have hdm := Nat.div_add_mod (Δ - 2 * progLen N) (6 * progLen N)
          have hδ_lt : δ < 6 * progLen N := Nat.mod_lt _ (by omega)
          have htau_eq : τ' = (k - 1) * progLen N + 2 * progLen N + r * (6 * progLen N) + δ + 1 := by
            dsimp [Δ, r, δ] at hdm ⊢; rw [mul_comm] at hdm; omega
          by_cases hlast : δ = 6 * progLen N - 1
          · have h6 : (r + 1) * (6 * progLen N) = r * (6 * progLen N) + 6 * progLen N := by rw [Nat.add_mul, one_mul]
            exact s3Exact_step_enter_step M hN e hs hk1 hks hu (rNext := r + 1) (by omega) hnb
          · have hp1 := s3Exact_step_active_p1 M hN e hs hk1 hks hu (by omega) htau_eq hnb
            have hp2 := s3Exact_step_active_p2 M hN e hs hk1 hks hu (by omega) htau_eq hnb
            rcases hp1 with ⟨f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19⟩
            rcases hp2 with ⟨f1, f2, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29⟩
            exact S3State.ext_nonClk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
              f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
    -- Combine `hnonClk` with `hclk_next` (`goInitR` and `clk`!)
    have hgo_t : (s3Exact M hN e X s k u (τ' + 1)).goInitR =
        decide ((k - 1) * progLen N + 1 + u = τ' + 1) := by
      unfold s3Exact; dsimp only; split_ifs <;> rfl
    have hclk_t : (s3Exact M hN e X s k u (τ' + 1)).clk =
        if (k - 1) * progLen N < τ' + 1 then expectedClk (progLen N) (τ' + 1 - (k - 1) * progLen N - 1) u else none := by
      unfold s3Exact; dsimp only
      by_cases h1 : τ' + 1 ≤ (k - 1) * progLen N
      · simp only [h1, show ¬ ((k - 1) * progLen N < τ' + 1) by omega, ↓reduceIte, s3Blank]
      · simp only [h1, show (k - 1) * progLen N < τ' + 1 by omega, ↓reduceIte]; split_ifs <;> rfl
    dsimp only [T_sim0] at hnonClk
    rw [hstep] at hclk_next
    rw [hnonClk, hclk_next.1, hclk_next.2, ← hgo_t, ← hclk_t]

/-- **Stage 3 Output Signal Theorem (`outAtEnd?`):**
At every interior cell `x ∈ [1, L * s - 1]` and Stage-3 tick `τ : ℕ` (`T_sim0 + τ`):
- At non-colony-end cells (`x` not of the form `k * L` for `1 ≤ k ≤ s - 1`), `outAtEnd? = none`.
- At colony `k`'s end cell `x = k * L` (`1 ≤ k ≤ s - 1`):
  - Before step `0` (`τ ≤ (k - 1) * L + 2 * L`), `outAtEnd? = none`.
  - During step `r` (`τ = (k - 1) * L + 2 * L + r * (6 * L) + δ + 1`, `δ < 6 * L`),
    `outAtEnd? = some (M.output (M.compTraj X s k r))` if `δ = 4 * (simQ M e X s k r).1 + (L - 1)`,
    and `none` otherwise! -/
private theorem univ_s3_outAtEnd {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hT1 : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁
      c.out = .star ∧
      c.s1 = s1Fixed M hN e s x ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
    ∀ (τ x : ℕ), 1 ≤ x → x < W →
      (stepS3 (η ((x : ℤ) - 1) (T_sim0 + τ)) (η (x : ℤ) (T_sim0 + τ)) (η ((x : ℤ) + 1) (T_sim0 + τ))).2 =
      if hEnd : x ≤ (s - 1) * L ∧ x % L = 0 then
        let k := x / L
        if τ ≤ (k - 1) * L + 2 * L then none
        else
          let Δ := τ - (k - 1) * L - 1
          let r := (Δ - 2 * L) / (6 * L)
          let δ := (Δ - 2 * L) % (6 * L)
          if δ = 4 * (simQ M e X s k r).1 + (L - 1) then
            some (M.output (M.compTraj X s (k : ℤ) r))
          else none
      else none := by
  dsimp only
  intro τ x hx1 hxW
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL12 : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  have hs3_step := univ_s3_step_and_stub M hN e hs hX hT1
  dsimp only at hs3_step
  have hs1 := (hs3_step.1 τ x hx1 hxW).1
  dsimp only [stepS3]
  rw [hs1]
  simp only [s1Fixed, Option.isSome_some, Option.getD_some, Bool.true_and, expectedMeta_isEnd_iff M hN e hx1]
  by_cases hEnd : x ≤ (s - 1) * progLen N ∧ x % progLen N = 0
  · simp only [hEnd, ↓reduceDIte, hEnd.1, hEnd.2, decide_true, Bool.true_and,
               show ¬ ((s - 1) * progLen N < x) by omega, decide_false, Bool.not_false]
    set k := x / progLen N
    have hk1 : 1 ≤ k := by
      have hdm := Nat.div_add_mod x (progLen N); rw [hEnd.2, add_zero] at hdm
      by_contra h0; have hz : k = 0 := by omega
      rw [hz, mul_zero] at hdm; omega
    have hks : k ≤ s - 1 := by
      have hdm := Nat.div_add_mod x (progLen N); rw [hEnd.2, add_zero] at hdm
      by_contra hgt; push Not at hgt
      have hsk : s ≤ k := by omega
      have h1 : s * progLen N ≤ k * progLen N := Nat.mul_le_mul_right _ hsk
      rw [mul_comm (progLen N) k] at hdm
      have h2 : (s - 1) * progLen N + progLen N = s * progLen N := by
        conv_rhs => rw [show s = (s - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hx_eq : x = (k - 1) * progLen N + 1 + (progLen N - 1) := by
      have hdm := Nat.div_add_mod x (progLen N); rw [hEnd.2, add_zero, mul_comm] at hdm
      have h1 : k * progLen N = (k - 1) * progLen N + progLen N := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hs3 := univ_s3_exact M hN e hs hX hT1 τ k (progLen N - 1) hk1 hks (by omega)
    rw [← hx_eq] at hs3
    rw [hs3]; unfold s3Exact
    by_cases hle : τ ≤ (k - 1) * progLen N + 2 * progLen N
    · simp only [hle, ↓reduceIte]
      by_cases hle1 : τ ≤ (k - 1) * progLen N
      · simp [hle1, s3Blank]
      · simp [hle1, show τ - (k - 1) * progLen N - 1 < 2 * progLen N by omega, s3Blank]
    · simp only [hle, show ¬ (τ ≤ (k - 1) * progLen N) by omega,
                 show ¬ (τ - (k - 1) * progLen N - 1 < 2 * progLen N) by omega, ↓reduceIte]
      let Δ := τ - (k - 1) * progLen N - 1
      let r := (Δ - 2 * progLen N) / (6 * progLen N)
      let δ := (Δ - 2 * progLen N) % (6 * progLen N)
      by_cases hhit : δ = 4 * (simQ M e X s k r).1 + (progLen N - 1)
      · simp only [hhit, ↓reduceIte, Option.map_some]
        have hb := (simQ M e X s k r).2
        have h1 : 8 * N + 2 * (simQ M e X s k r).1 < progLen N - 1 := by omega
        have h2 : 10 * N + 2 * (simQ M e X s k r).1 < progLen N - 1 := by omega
        simp only [h1, h2, decide_true, Bool.true_and, bitsToSym_symToBits, simQ, Equiv.symm_apply_apply]
      · simp [hhit]
  · simp only [hEnd, ↓reduceDIte]
    have hcond_f : (!decide ((s - 1) * progLen N < x) && decide (x % progLen N = 0)) = false := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, iff_false]; omega
    simp [hcond_f]

/-! ### Stage 4 Verification: Monotonic Output Compaction, Padding Bounce, and Theorem 9.1 -/

/-- Recursive release times `(τ_rp k, τ_rel k)` for Stage 4 compaction, given latch times `lat : ℕ → ℕ`. -/
private def s4RelTime (L : ℕ) (lat : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, lat 1)
  | k + 2 =>
    let prevRel := (s4RelTime L lat (k + 1)).2
    let rp := prevRel + L + 1
    (rp, max (lat (k + 2)) rp)

private lemma s4RelTime_one (L : ℕ) (lat : ℕ → ℕ) :
    s4RelTime L lat 1 = (0, lat 1) := rfl

private lemma s4RelTime_succ (L : ℕ) (lat : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    s4RelTime L lat (k + 1) = ((s4RelTime L lat k).2 + L + 1, max (lat (k + 1)) ((s4RelTime L lat k).2 + L + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

private lemma s4RelTime_le_rel (L : ℕ) (lat : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    lat k ≤ (s4RelTime L lat k).2 ∧ (s4RelTime L lat k).1 ≤ (s4RelTime L lat k).2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases m with
  | zero => simp [s4RelTime]
  | succ m' => simp [s4RelTime]

private lemma s4RelTime_mono (L : ℕ) (lat : ℕ → ℕ) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    (s4RelTime L lat k₁).2 + (k₂ - k₁) * (L + 1) ≤ (s4RelTime L lat k₂).2 := by
  induction hle with
  | refl => simp
  | @step m hm ih =>
    have hm' : k₁ ≤ m := hm
    have hstep := s4RelTime_succ L lat m (by omega)
    have hge : (s4RelTime L lat m).2 + L + 1 ≤ (s4RelTime L lat (m + 1)).2 := by
      rw [hstep]; exact le_max_right _ _
    have hmul : (m + 1 - k₁) * (L + 1) = (m - k₁) * (L + 1) + (L + 1) := by
      conv_lhs => rw [show m + 1 - k₁ = (m - k₁) + 1 by omega, Nat.add_mul, one_mul]
    omega

private lemma s4RelTime_upper (L B : ℕ) (lat : ℕ → ℕ) (s : ℕ)
    (hlat : ∀ k, 1 ≤ k → k ≤ s - 1 → lat k ≤ (k - 1) * L + B) :
    ∀ k, 1 ≤ k → k ≤ s - 1 → (s4RelTime L lat k).2 ≤ (k - 1) * (L + 1) + B := by
  intro k hk1 hks
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [s4RelTime] using hlat 1 (by omega) hks
    | succ m' =>
      rw [s4RelTime_succ L lat (m' + 1) (by omega)]
      dsimp only
      have ih' := ih (by omega) (by omega)
      have hl' := hlat (m' + 1 + 1) (by omega) hks
      have h1 : (m' + 1) * L ≤ (m' + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : m' * (L + 1) + (L + 1) = (m' + 1) * (L + 1) := by
        rw [Nat.add_mul, one_mul]
      have hs1 : m' + 1 - 1 = m' := rfl
      have hs2 : m' + 1 + 1 - 1 = m' + 1 := rfl
      rw [hs1] at ih'; rw [hs2] at hl' ⊢
      exact max_le (by omega) (by omega)

set_option maxHeartbeats 800000 in
/-- **Stage 4 Compaction & Padding Theorem:** If `M.compResult X s t = some w`, then at tick
`T_sim0 + τ_pad_done ≤ T₁ + (6 * L + 6) * s + 6 * L * t + 6 * L`, `univMedium` holds
`w[k - 1]` on cells `k ∈ [1, s - 1]` and `.zero` on cells `[s, L * s - 1]`. -/
private theorem univ_s4_correct {X : List StdSym} {s t T₁ : ℕ} {w : List StdSym}
    (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hres : M.compResult X s t = some w)
    (hT1 : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T₁
      c.out = .star ∧
      c.s1 = s1Fixed M hN e s x ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
    ∃ τ_done : ℕ,
      T_sim0 + τ_done ≤ T₁ + 6 * L * s + 5 * L + 6 * L * t ∧
      (∀ k : Fin (s - 1), (η ((k.1 : ℤ) + 1) (T_sim0 + τ_done)).out = w[k.1]'(by
        rw [(ComputingMedium.compResult_eq_some_iff M X s t w).mp hres |>.2, List.length_ofFn]; exact k.2)) ∧
      (∀ x : ℕ, s ≤ x → x < W → (η (x : ℤ) (T_sim0 + τ_done)).out = .zero) := by
  dsimp only
  have hLge : 153 ≤ progLen N := progLen_ge (N := N) hN
  have hL12 : 12 * N < progLen N := by unfold progLen; nlinarith [Nat.pow_le_pow_left hN 4]
  let prog := encodeProg M (by omega) e
  let L := progLen N
  let W := L * s
  let η := univMedium.compTraj (prog ++ X) W
  let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
  have hW_split : W = (s - 1) * L + L := by
    change L * s = (s - 1) * L + L
    rw [mul_comm L s, Nat.sub_mul, one_mul]
    have : L ≤ s * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hW_ge : 2 * L ≤ W := by change 2 * L ≤ L * s; nlinarith
  have hs2 := univ_stage2_done M hN e hs hX hT1
  dsimp only at hs2
  have hs3_step := univ_s3_step_and_stub M hN e hs hX hT1
  dsimp only at hs3_step
  have hout3 := univ_s3_outAtEnd M hN e hs hX hT1
  dsimp only at hout3
  -- Extract pointwise output `v k = M.output (M.compTraj X s k t) ≠ .star` and monotonicity!
  rw [ComputingMedium.compResult_eq_some_iff] at hres
  obtain ⟨hv_ne, hw_eq⟩ := hres
  let v : ℕ → StdSym := fun k => M.output (M.compTraj X s (k : ℤ) t)
  have hv_ne' : ∀ k, 1 ≤ k → k ≤ s - 1 → v k ≠ .star := fun k hk1 hks => by
    have h := hv_ne ⟨k - 1, by omega⟩
    simpa [v, show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega] using h
  have hv_agree : ∀ k r, 1 ≤ k → k ≤ s - 1 →
      M.output (M.compTraj X s (k : ℤ) r) ≠ .star →
      M.output (M.compTraj X s (k : ℤ) r) = v k := by
    intro k r hk1 hks hne
    by_cases hle : r ≤ t
    · exact (M.evolve_output_mono (M.compInit X s) (k : ℤ) hle hne).symm
    · exact M.evolve_output_mono (M.compInit X s) (k : ℤ) (by omega) (hv_ne' k hk1 hks)
  -- Initial `s4` and `out` at `τ = 0` (`T_sim0`)
  have hinit0 : ∀ x, 1 ≤ x → x < W →
      (η (x : ℤ) T_sim0).out = .star ∧
      (η (x : ℤ) T_sim0).s4 = ⟨.star, x == L, false, false, none, false, none⟩ := by
    intro x hx1 hxW
    have h := hs2.2 (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1) (le_refl _) x hx1 hxW
    exact ⟨h.1, h.2.2⟩
  -- Step A: `colOut` at every `(x, τ)` — always `.star` at non-end cells, sticky `v k` at `k * L`!
  have hcolOut_nonEnd : ∀ τ x, 1 ≤ x → x < W → ¬ (x ≤ (s - 1) * L ∧ x % L = 0) →
      (η (x : ℤ) (T_sim0 + τ)).s4.colOut = .star := by
    intro τ
    induction τ with
    | zero => intro x hx1 hxW _; rw [add_zero, (hinit0 x hx1 hxW).2]
    | succ τ' ih =>
      intro x hx1 hxW hne
      rw [(hs3_step.1 τ' x hx1 hxW).2.2.2.1]
      dsimp only [stepS4]
      rw [ih x hx1 hxW hne, hout3 τ' x hx1 hxW]
      dsimp only [L] at hne
      simp [hne]
  have hcolOut_val : ∀ τ k, 1 ≤ k → k ≤ s - 1 →
      (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut = .star ∨
      (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut = v k := by
    intro τ
    induction τ with
    | zero =>
      intro k hk1 hks
      have hx1 : 1 ≤ k * L := by nlinarith
      have hxW : k * L < W := by have : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks; omega
      left; rw [add_zero, (hinit0 (k * L) hx1 hxW).2]
    | succ τ' ih =>
      intro k hk1 hks
      have hx1 : 1 ≤ k * L := by nlinarith
      have hxle : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks
      have hxW : k * L < W := by omega
      rw [(hs3_step.1 τ' (k * L) hx1 hxW).2.2.2.1]
      dsimp only [stepS4]
      rcases ih k hk1 hks with hstar | hv
      · rw [hstar, hout3 τ' (k * L) hx1 hxW]
        have hEnd : k * progLen N ≤ (s - 1) * progLen N ∧ (k * progLen N) % progLen N = 0 :=
          ⟨hxle, Nat.mul_mod_left k (progLen N)⟩
        have hdiv : (k * progLen N) / progLen N = k := Nat.mul_div_left k (by omega)
        simp only [L, hEnd, ↓reduceDIte, hdiv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · left; rfl
        · by_cases hne : M.output (M.compTraj X s (k : ℤ)
              ((τ' - (k - 1) * progLen N - 1 - 2 * progLen N) / (6 * progLen N))) = .star
          · left; simp [hne]
          · right; simp [hv_agree k _ hk1 hks hne]
        · left; rfl
        · left; rfl
      · right; rw [hv]; simp [hv_ne' k hk1 hks]
  have hcolOut_sticky : ∀ τ k, 1 ≤ k → k ≤ s - 1 →
      (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star →
      ∀ τ', τ ≤ τ' → (η ((k * L : ℕ) : ℤ) (T_sim0 + τ')).s4.colOut =
        (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut := by
    intro τ k hk1 hks hne τ' hle
    induction hle with
    | refl => rfl
    | @step m _ ih =>
      have hx1 : 1 ≤ k * L := by nlinarith
      have hxW : k * L < W := by have : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks; omega
      rw [(hs3_step.1 m (k * L) hx1 hxW).2.2.2.1]
      dsimp only [stepS4]
      rw [ih]; simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  -- Existence of latch time `τ_lat k ≤ (k - 1) * L + 4 * L + 6 * L * t`
  have hlat_ex : ∀ k, 1 ≤ k → k ≤ s - 1 →
      ∃ τ ≤ (k - 1) * L + 4 * L + 6 * L * t, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star := by
    intro k hk1 hks
    have hx1 : 1 ≤ k * L := by nlinarith
    have hxle : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks
    have hxW : k * L < W := by omega
    let q := simQ M e X s k t
    have hq : q.1 < N := q.2
    let τ0 := (k - 1) * L + 2 * L + t * (6 * L) + (4 * q.1 + (L - 1)) + 1
    refine ⟨τ0 + 1, ?_, ?_⟩
    · have : t * (6 * L) = 6 * L * t := by ring
      omega
    · rw [(hs3_step.1 τ0 (k * L) hx1 hxW).2.2.2.1]
      dsimp only [stepS4]
      by_cases hcur : (η ((k * L : ℕ) : ℤ) (T_sim0 + τ0)).s4.colOut = .star
      · rw [hcur, hout3 τ0 (k * L) hx1 hxW]
        have hEnd : k * progLen N ≤ (s - 1) * progLen N ∧ (k * progLen N) % progLen N = 0 :=
          ⟨hxle, Nat.mul_mod_left k (progLen N)⟩
        have hdiv : (k * progLen N) / progLen N = k := Nat.mul_div_left k (by omega)
        have hsub : τ0 - (k - 1) * progLen N - 1 - 2 * progLen N = (4 * q.1 + (progLen N - 1)) + (6 * progLen N) * t := by
          dsimp [τ0, L]; ring_nf; omega
        have hdiv6 : (τ0 - (k - 1) * progLen N - 1 - 2 * progLen N) / (6 * progLen N) = t := by
          rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod6 : (τ0 - (k - 1) * progLen N - 1 - 2 * progLen N) % (6 * progLen N) = 4 * q.1 + (progLen N - 1) := by
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp only [L, hEnd, ↓reduceDIte, hdiv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                   show ¬ (τ0 ≤ (k - 1) * progLen N + 2 * progLen N) by dsimp [τ0, L]; omega,
                   hdiv6, hmod6, q, Option.getD_some]
        exact hv_ne' k hk1 hks
      · simp only [bne_iff_ne, ne_eq, hcur, not_false_eq_true, ↓reduceIte]
        exact hcur
  -- Define `lat k` as the least tick where `colOut ≠ .star` at `k * L`!
  classical
  let lat : ℕ → ℕ := fun k =>
    if h : 1 ≤ k ∧ k ≤ s - 1 then
      Nat.find (⟨(hlat_ex k h.1 h.2).choose, (hlat_ex k h.1 h.2).choose_spec.2⟩ :
        ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star)
    else 0
  have hlat_pos : ∀ k, 1 ≤ k → k ≤ s - 1 → 1 ≤ lat k := by
    intro k hk1 hks
    have hspec := Nat.find_spec (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
      ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star)
    have hlat_eq : lat k = Nat.find (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
      ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star) := by simp [lat, hk1, hks]
    by_contra h0
    have hz : lat k = 0 := by omega
    rw [← hlat_eq, hz, add_zero] at hspec
    have hx1 : 1 ≤ k * L := by nlinarith
    have hxW : k * L < W := by have : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks; omega
    rw [(hinit0 (k * L) hx1 hxW).2] at hspec; exact hspec rfl
  have hlat_le : ∀ k, 1 ≤ k → k ≤ s - 1 → lat k ≤ (k - 1) * L + 4 * L + 6 * L * t := by
    intro k hk1 hks
    have hmin := Nat.find_min' (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
      ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star) (hlat_ex k hk1 hks).choose_spec.2
    have hlat_eq : lat k = Nat.find (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
      ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star) := by simp [lat, hk1, hks]
    rw [hlat_eq]; exact le_trans hmin (hlat_ex k hk1 hks).choose_spec.1
  have hcolOut_exact : ∀ τ k, 1 ≤ k → k ≤ s - 1 →
      (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut = if lat k ≤ τ then v k else .star := by
    intro τ k hk1 hks
    have hlat_eq : lat k = Nat.find (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
      ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star) := by simp [lat, hk1, hks]
    by_cases hle : lat k ≤ τ
    · simp only [hle, ↓reduceIte]
      have hspec := Nat.find_spec (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
        ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star)
      rw [← hlat_eq] at hspec
      have hne : (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star := by
        rw [hcolOut_sticky (lat k) k hk1 hks hspec τ hle]; exact hspec
      rcases hcolOut_val τ k hk1 hks with hstar | hv
      · exact absurd hstar hne
      · exact hv
    · simp only [hle, ↓reduceIte]
      have hmin := Nat.find_min (⟨(hlat_ex k hk1 hks).choose, (hlat_ex k hk1 hks).choose_spec.2⟩ :
        ∃ τ, (η ((k * L : ℕ) : ℤ) (T_sim0 + τ)).s4.colOut ≠ .star) (by rw [← hlat_eq]; omega : τ < _)
      exact Classical.not_not.mp hmin
  -- Step B: Define `τ_rp`, `τ_rel`, `τ_pad0`, `τ_pad_done` and prove ALL 8 Stage-4 fields jointly by induction on `τ`!
  let τ_rp : ℕ → ℕ := fun k => (s4RelTime L lat k).1
  let τ_rel : ℕ → ℕ := fun k => (s4RelTime L lat k).2
  let τ_pad0 : ℕ := τ_rel (s - 1) + L + 1
  let τ_pad_done : ℕ := τ_pad0 + 2 * (W - 1 - s) + 1
  have hrel_ge : ∀ k, 1 ≤ k → k ≤ s - 1 → lat k ≤ τ_rel k ∧ τ_rp k ≤ τ_rel k := fun k hk1 _ =>
    s4RelTime_le_rel L lat k hk1
  have hrel_pos : ∀ k, 1 ≤ k → k ≤ s - 1 → 1 ≤ τ_rel k := fun k hk1 hks =>
    le_trans (hlat_pos k hk1 hks) (hrel_ge k hk1 hks).1
  have hrel_mono : ∀ k₁ k₂, 1 ≤ k₁ → k₁ ≤ k₂ → τ_rel k₁ + (k₂ - k₁) * (L + 1) ≤ τ_rel k₂ :=
    fun k₁ k₂ hk1 hle => s4RelTime_mono L lat hk1 hle
  -- Key separation: `τ_write(k) = τ_rel k + 2 + k * L - k` is strictly increasing AND `< τ_pad(x)`!
  have hwrite_lt_arr : ∀ k₁ k₂, 1 ≤ k₁ → k₁ < k₂ → k₂ ≤ s - 1 →
      τ_rel k₁ + 2 + k₁ * L - k₁ < τ_rel k₂ + 1 + k₂ * L - k₂ := by
    intro k₁ k₂ hk1 hlt hks
    have hm := hrel_mono k₁ k₂ hk1 (by omega)
    have hLmul : k₁ * L + (k₂ - k₁) * L = k₂ * L := by
      rw [← Nat.add_mul, show k₁ + (k₂ - k₁) = k₂ by omega]
    have h1 : 1 * (L + 1) ≤ (k₂ - k₁) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (k₂ - k₁) * L ≥ (k₂ - k₁) * 2 := Nat.mul_le_mul_left _ (by omega)
    have h3 : (k₂ - k₁) * (L + 1) = (k₂ - k₁) * L + (k₂ - k₁) := by ring
    have h4 : k₁ * 1 ≤ k₁ * L := Nat.mul_le_mul_left _ (by omega)
    have h5 : k₂ * 1 ≤ k₂ * L := Nat.mul_le_mul_left _ (by omega)
    omega
  have houtPkt_before_pad : ∀ k x, 1 ≤ k → k ≤ s - 1 → s ≤ x → x ≤ k * L →
      τ_rel k + 1 + (k * L - x) < τ_pad0 + 2 * (W - 1 - x) := by
    intro k x hk1 hks hsx hxkL
    have hm := hrel_mono k (s - 1) hk1 hks
    have h1 : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks
    dsimp [τ_pad0]; omega
  -- Clean divisibility helper for colony endpoints `x = k * L`
  have hdiv_bounds : ∀ x, 1 ≤ x → x ≤ (s - 1) * L → x % L = 0 →
      1 ≤ x / L ∧ x / L ≤ s - 1 ∧ (x / L) * L = x := by
    intro x hx1 hxle hmod
    have hdm := Nat.div_add_mod x L; rw [hmod, add_zero, mul_comm] at hdm
    have hk1 : 1 ≤ x / L := by
      by_contra h0; have hz : x / L = 0 := by omega
      rw [hz, zero_mul] at hdm; omega
    have hks : x / L ≤ s - 1 := by
      by_contra hgt; push Not at hgt
      have h1 : s * L ≤ (x / L) * L := Nat.mul_le_mul_right _ (by omega)
      have h2 : (s - 1) * L + L = s * L := by
        conv_rhs => rw [show s = (s - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact ⟨hk1, hks, hdm⟩
  -- Main Stage 4 induction for ALL `τ ≤ τ_pad_done` and ALL `x ∈ [1, W - 1]`!
  have hs4_inv : ∀ τ, τ ≤ τ_pad_done → ∀ x, 1 ≤ x → x < W →
      (η (x : ℤ) (T_sim0 + τ)).s4.relPrev = decide (x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ_rp (x / L) ≤ τ) ∧
      (η (x : ℤ) (T_sim0 + τ)).s4.relSent = decide (x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ_rel (x / L) < τ) ∧
      (η (x : ℤ) (T_sim0 + τ)).s4.relR = decide (L ≤ x ∧ x < (s - 1) * L ∧ τ = τ_rel (x / L) + 1 + x % L) ∧
      (∀ a, (η (x : ℤ) (T_sim0 + τ)).s4.outPkt = some a ↔
        ∃ k, 1 ≤ k ∧ k ≤ s - 1 ∧ k ≤ x ∧ x ≤ k * L ∧ τ = τ_rel k + 1 + (k * L - x) ∧ a = v k) ∧
      (η (x : ℤ) (T_sim0 + τ)).s4.padR = decide ((s - 1) * L ≤ x ∧ τ = τ_rel (s - 1) + 1 + (x - (s - 1) * L)) ∧
      (η (x : ℤ) (T_sim0 + τ)).s4.padL = (if s ≤ x then
          if τ = τ_pad0 + 2 * (W - 1 - x) then some 0
          else if τ = τ_pad0 + 2 * (W - 1 - x) + 1 then some 1
          else none
        else none) ∧
      (η (x : ℤ) (T_sim0 + τ)).out = (if x ≤ s - 1 then
          if τ_rel x + 2 + x * L - x ≤ τ then v x else .star
        else
          if τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ then .zero else .star) := by
    intro τ
    induction τ with
    | zero =>
      intro _ x hx1 hxW
      have h0 := hinit0 x hx1 hxW
      rw [add_zero, h0.1, h0.2]
      have hpad0_pos : 1 ≤ τ_pad0 := by dsimp [τ_pad0]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro rfl; refine ⟨by have : 1 * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ (by omega); omega,
            Nat.mod_self L, by rw [Nat.div_self (by omega)]; rfl⟩
        · rintro ⟨hle, hmod, hrp⟩
          obtain ⟨hk1, _, hdm⟩ := hdiv_bounds x hx1 hle hmod
          by_cases hk : x / L = 1
          · rw [hk, one_mul] at hdm; omega
          · have h2 : 2 ≤ x / L := by omega
            have hstep := s4RelTime_succ L lat (x / L - 1) (by omega)
            have hrp_pos : 0 < τ_rp (x / L) := by
              dsimp [τ_rp]; rw [show x / L = (x / L - 1) + 1 by omega, hstep]; omega
            omega
      · exact (decide_eq_false (by omega)).symm
      · exact (decide_eq_false (by omega)).symm
      · intro a; simp only [reduceCtorEq, false_iff]; rintro ⟨k, _, _, _, _, h0', _⟩; omega
      · exact (decide_eq_false (by omega)).symm
      · split_ifs <;> try rfl
        all_goals omega
      · split_ifs with h1 h2 h3
        · exfalso; have := hrel_pos x hx1 h1
          have : x * 1 ≤ x * L := Nat.mul_le_mul_left _ (by omega); omega
        · rfl
        · omega
        · rfl
    | succ τ' ih =>
      intro hle_done x hx1 hxW
      have ih' := ih (by omega)
      have hs4_step := (hs3_step.1 τ' x hx1 hxW).2.2.2.1
      have hout_step := (hs3_step.1 τ' x hx1 hxW).2.2.2.2
      have hs1C := (hs3_step.1 τ' x hx1 hxW).1
      -- Helper flags for `s1` at `x`
      have hisE_eq : ((η (x : ℤ) (T_sim0 + τ')).s1.pmeta.isSome && !(η (x : ℤ) (T_sim0 + τ')).s1.isStub &&
          (η (x : ℤ) (T_sim0 + τ')).s1.pmeta.any (·.isEnd)) = decide (x ≤ (s - 1) * L ∧ x % L = 0) := by
        rw [hs1C]; simp only [s1Fixed, Option.isSome_some, Option.any_some, Bool.true_and,
          expectedMeta_isEnd_iff M hN e hx1]
        dsimp only [L]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]; omega
      -- Characterize `canRelease` at `(x, τ')`!
      have hcanRel :
          (((η (x : ℤ) (T_sim0 + τ')).s1.pmeta.isSome && !(η (x : ℤ) (T_sim0 + τ')).s1.isStub &&
            (η (x : ℤ) (T_sim0 + τ')).s1.pmeta.any (·.isEnd)) &&
           !(η (x : ℤ) (T_sim0 + τ')).s4.relSent &&
           ((η (x : ℤ) (T_sim0 + τ')).s4.colOut != .star) &&
           (η (x : ℤ) (T_sim0 + τ')).s4.relPrev) =
          decide (x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ' = τ_rel (x / L)) := by
        rw [hisE_eq, (ih' x hx1 hxW).1, (ih' x hx1 hxW).2.1]
        by_cases hEnd : x ≤ (s - 1) * L ∧ x % L = 0
        · obtain ⟨hk1, hks, hdm⟩ := hdiv_bounds x hx1 hEnd.1 hEnd.2
          set k := x / L
          have hcol : (η (x : ℤ) (T_sim0 + τ')).s4.colOut = if lat k ≤ τ' then v k else .star := by
            rw [← hdm]; exact hcolOut_exact τ' k hk1 hks
          rw [hcol]
          have hrel_def : τ_rel k = max (lat k) (τ_rp k) := by
            cases hk : k with
            | zero => omega
            | succ m =>
              cases m with
              | zero => simp [τ_rel, τ_rp, s4RelTime]
              | succ m' => rfl
          have hvk : v k ≠ .star := hv_ne' k hk1 hks
          apply Bool.eq_iff_iff.mpr
          simp only [hEnd, true_and, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
            decide_eq_false_iff_not, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hnotlt, hne⟩, hrp⟩
            have hlat' : lat k ≤ τ' := by by_contra h; simp [h] at hne
            have : τ_rel k ≤ τ' := by rw [hrel_def]; exact max_le hlat' hrp
            omega
          · intro heq
            have hge := hrel_ge k hk1 hks
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            simp [show lat k ≤ τ' by omega, hvk]
        · have hEnd' : ¬ (x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ' = τ_rel (x / L)) := fun h => hEnd ⟨h.1, h.2.1⟩
          simp [hEnd, hEnd']
      -- Left neighbor info (`x = 1` wall vs `1 < x` interior)
      have hL_wall : x = 1 → (η ((x : ℤ) - 1) (T_sim0 + τ')).inp = .hash := by
        intro hx1'; subst hx1'
        rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega]
        exact congrArg UnivCell.inp (univMedium.compTraj_wall_left (prog ++ X) W (T_sim0 + τ'))
      have hL_int : 1 < x →
          (η ((x : ℤ) - 1) (T_sim0 + τ')).inp ≠ .hash ∧
          (η ((x : ℤ) - 1) (T_sim0 + τ')).s1 = s1Fixed M hN e s (x - 1) ∧
          (η ((x : ℤ) - 1) (T_sim0 + τ')) = η (((x - 1 : ℕ) : ℤ)) (T_sim0 + τ') := by
        intro hx2
        have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        have hxW' : x < progLen N * s := hxW
        rw [hcast]
        exact ⟨(univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) _).2,
               (hs3_step.1 τ' (x - 1) (by omega) (by omega)).1, rfl⟩
      -- Right neighbor info (`x + 1 = W` wall vs `x + 1 < W` interior)
      have hR_wall : x + 1 = W → (η ((x : ℤ) + 1) (T_sim0 + τ')).inp = .hash := by
        intro hxw
        rw [show (x : ℤ) + 1 = (W : ℤ) by omega]
        exact congrArg UnivCell.inp (univMedium.compTraj_wall_right (prog ++ X) W (T_sim0 + τ'))
      have hR_int : x + 1 < W →
          (η ((x : ℤ) + 1) (T_sim0 + τ')).inp ≠ .hash ∧
          (η ((x : ℤ) + 1) (T_sim0 + τ')) = η (((x + 1 : ℕ) : ℤ)) (T_sim0 + τ') := by
        intro hxw
        have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        exact ⟨(univ_inp_at M hN e hs hX (x + 1) (by omega) hxw _).2, rfl⟩
      -- Now prove all 7 conjuncts at `τ' + 1`!
      rw [hs4_step, hout_step]
      dsimp only [stepS4]
      rw [hisE_eq]
      -- Simplify `canRelease` occurrences cleanly
      have hcanRel' : (decide (x ≤ (s - 1) * L ∧ x % L = 0) && !(η (x : ℤ) (T_sim0 + τ')).s4.relSent &&
          ((η (x : ℤ) (T_sim0 + τ')).s4.colOut != .star) && (η (x : ℤ) (T_sim0 + τ')).s4.relPrev) =
          decide (x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ' = τ_rel (x / L)) := by
        rwa [hisE_eq] at hcanRel
      rw [hcanRel']
      have hC := ih' x hx1 hxW
      have hL_eq : progLen N = L := rfl
      have hW_eq : progLen N * s = W := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. `relPrev'`
        rw [hC.1, hs1C]; dsimp only [s1Fixed]; rw [hL_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, hfc | ⟨⟨⟨hne, hpm⟩, hst⟩, hrelR⟩⟩)
          · exact ⟨h1, h2, by omega⟩
          · obtain ⟨hk1_ge, _, hdm⟩ := hdiv_bounds x hx1 h1 h2
            have hk1 : x / L = 1 := by
              have : x / L ≤ 1 := by
                by_contra hgt; push Not at hgt
                have : 2 * L ≤ (x / L) * L := Nat.mul_le_mul_right _ (by omega)
                omega
              omega
            exact ⟨h1, h2, by rw [hk1]; simp [τ_rp, s4RelTime]⟩
          · have hx2 : 1 < x := by
              by_contra h; have hx1' : x = 1 := by omega
              rw [hL_wall hx1'] at hne; simp at hne
            obtain ⟨_, _, hLeq⟩ := hL_int hx2
            rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.1, decide_eq_true_eq] at hrelR
            obtain ⟨_, _, hdm⟩ := hdiv_bounds x hx1 h1 h2
            have hk2 : 2 ≤ x / L := by
              by_contra hlt; push Not at hlt
              have : x / L ≤ 1 := by omega
              have : (x / L) * L ≤ 1 * L := Nat.mul_le_mul_right _ this
              omega
            have h1' : x - 1 = (L - 1) + L * (x / L - 1) := by
              have : (x / L) * L = (x / L - 1) * L + L := by
                conv_lhs => rw [show x / L = (x / L - 1) + 1 by omega, Nat.add_mul, one_mul]
              rw [mul_comm L (x / L - 1)]; omega
            have hLdiv : (x - 1) / L = x / L - 1 := by
              rw [h1', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            have hLmod : (x - 1) % L = L - 1 := by
              rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hLdiv, hLmod] at hrelR
            have hrp_eq : τ_rp (x / L) = τ_rel (x / L - 1) + L + 1 := by
              dsimp only [τ_rp, τ_rel]
              conv_lhs => rw [show x / L = (x / L - 1) + 1 by omega, s4RelTime_succ L lat _ (by omega)]
            exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hle' : τ_rp (x / L) ≤ τ'
          · left; exact ⟨h1, h2, hle'⟩
          · right
            have heq : τ_rp (x / L) = τ' + 1 := by omega
            refine ⟨⟨h1, h2⟩, ?_⟩
            by_cases hxL : x ≤ L
            · left; exact hxL
            · right
              have hx2 : 1 < x := by omega
              obtain ⟨hLne, hLs1, hLeq⟩ := hL_int hx2
              obtain ⟨_, _, hdm⟩ := hdiv_bounds x hx1 h1 h2
              have hk2 : 2 ≤ x / L := by
                by_contra hlt; push Not at hlt
                have : x / L ≤ 1 := by omega
                have : (x / L) * L ≤ 1 * L := Nat.mul_le_mul_right _ this
                omega
              have h1' : x - 1 = (L - 1) + L * (x / L - 1) := by
                have : (x / L) * L = (x / L - 1) * L + L := by
                  conv_lhs => rw [show x / L = (x / L - 1) + 1 by omega, Nat.add_mul, one_mul]
                rw [mul_comm L (x / L - 1)]; omega
              have hLdiv : (x - 1) / L = x / L - 1 := by
                rw [h1', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
              have hLmod : (x - 1) % L = L - 1 := by
                rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              have hrp_eq : τ_rp (x / L) = τ_rel (x / L - 1) + L + 1 := by
                dsimp only [τ_rp, τ_rel]
                conv_lhs => rw [show x / L = (x / L - 1) + 1 by omega, s4RelTime_succ L lat _ (by omega)]
              refine ⟨⟨⟨by simp [hLne], by rw [hLs1]; rfl⟩, by rw [hLs1]; simp [s1Fixed, hL_eq, show ¬ ((s - 1) * L < x - 1) by omega]⟩, ?_⟩
              rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.1, decide_eq_true_eq, hLdiv, hLmod]
              exact ⟨by omega, by omega, by omega⟩
      · -- 2. `relSent'`
        rw [hC.2.1]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      · -- 3. `relR'`
        rw [hs1C]; dsimp only [s1Fixed]; rw [hL_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq, Option.isSome_some, true_and]
        constructor
        · rintro ⟨hnotSt, ⟨⟨h1, h2, h3⟩, hnotLast⟩ | ⟨⟨hnotEnd, ⟨hLne, hLpm⟩, hLst⟩, hLrelR⟩⟩
          · have hlt : x < (s - 1) * L := by
              have hsub : (s - 1) * L = (s - 2) * L + L := by
                conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
              omega
            obtain ⟨hk1_ge, _, hdm⟩ := hdiv_bounds x hx1 h1 h2
            have hgeL : L ≤ x := by
              have : 1 * L ≤ (x / L) * L := Nat.mul_le_mul_right _ hk1_ge
              omega
            exact ⟨hgeL, hlt, by omega⟩
          · have hx2 : 1 < x := by
              by_contra h; have hx1' : x = 1 := by omega
              rw [hL_wall hx1'] at hLne; simp at hLne
            obtain ⟨_, _, hLeq⟩ := hL_int hx2
            rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.1, decide_eq_true_eq] at hLrelR
            have hmod_pos : 0 < x % L := by
              by_contra h0; have : x % L = 0 := by omega
              exact hnotEnd ⟨by omega, this⟩
            have hLdiv : (x - 1) / L = x / L := by
              have hdm := Nat.div_add_mod x L
              have h1' : x - 1 = (x % L - 1) + L * (x / L) := by omega
              rw [h1', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by have := Nat.mod_lt x (by omega : 0 < L); omega), zero_add]
            have hLmod : (x - 1) % L = x % L - 1 := by
              have hdm := Nat.div_add_mod x L
              have h1' : x - 1 = (x % L - 1) + L * (x / L) := by omega
              rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (by omega : 0 < L); omega)]
            rw [hLdiv, hLmod] at hLrelR
            exact ⟨by omega, by omega, by omega⟩
        · rintro ⟨hgeL, hlt, heq⟩
          refine ⟨by omega, ?_⟩
          by_cases hmod0 : x % L = 0
          · left
            have hsub : (s - 1) * L = (s - 2) * L + L := by
              conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
            obtain ⟨_, _, hdm⟩ := hdiv_bounds x hx1 (by omega) hmod0
            have hle2 : x ≤ (s - 2) * L := by
              have : x / L ≤ s - 2 := by
                by_contra hgt; push Not at hgt
                have : (s - 1) * L ≤ (x / L) * L := Nat.mul_le_mul_right _ (by omega)
                omega
              have := Nat.mul_le_mul_right L this; omega
            exact ⟨⟨by omega, hmod0, by omega⟩, by omega⟩
          · right
            have hx2 : 1 < x := by omega
            obtain ⟨hLne, hLs1, hLeq⟩ := hL_int hx2
            have hLdiv : (x - 1) / L = x / L := by
              have hdm := Nat.div_add_mod x L
              have h1' : x - 1 = (x % L - 1) + L * (x / L) := by omega
              rw [h1', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by have := Nat.mod_lt x (by omega : 0 < L); omega), zero_add]
            have hLmod : (x - 1) % L = x % L - 1 := by
              have hdm := Nat.div_add_mod x L
              have h1' : x - 1 = (x % L - 1) + L * (x / L) := by omega
              rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (by omega : 0 < L); omega)]
            refine ⟨⟨fun ⟨_, hm⟩ => hmod0 hm,
              ⟨by simp [hLne], by rw [hLs1]; rfl⟩,
              by rw [hLs1]; simp [s1Fixed, hL_eq, show ¬ ((s - 1) * L < x - 1) by omega]⟩, ?_⟩
            rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.1, decide_eq_true_eq, hLdiv, hLmod]
            have hxL : L ≤ x - 1 := by
              have hdm := Nat.div_add_mod x L; omega
            exact ⟨hxL, by omega, by omega⟩
      · -- 4. `outPkt'`
        intro a
        by_cases hcr : x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ' = τ_rel (x / L)
        · simp only [hcr, and_self, decide_true, ↓reduceIte, Option.some.injEq]
          obtain ⟨hk0_1, hk0_s, hdm⟩ := hdiv_bounds x hx1 hcr.1 hcr.2.1
          set k0 := x / L
          have hcol : (η (x : ℤ) (T_sim0 + τ')).s4.colOut = v k0 := by
            rw [← hdm, hcolOut_exact τ' k0 hk0_1 hk0_s]
            have hge0 := (hrel_ge k0 hk0_1 hk0_s).1
            have hτk0 : τ' = τ_rel k0 := hcr.2.2
            simp [show lat k0 ≤ τ' by omega]
          rw [hcol]
          constructor
          · intro ha; exact ⟨k0, hk0_1, hk0_s, by nlinarith, by omega, by omega, ha.symm⟩
          · rintro ⟨k, hk1, hks, hkx, hxkL, heq, rfl⟩
            have hkk0 : k = k0 := by
              by_contra hne
              by_cases hlt : k < k0
              · have : k * L < k0 * L := Nat.mul_lt_mul_of_pos_right hlt (by omega)
                omega
              · have hm := hrel_mono k0 k hk0_1 (by omega)
                have : 1 * (L + 1) ≤ (k - k0) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
                omega
            rw [hkk0]
        · simp only [hcr, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hxw : x + 1 < W
          · obtain ⟨hRne, hReq⟩ := hR_int hxw
            simp only [hRne, bne_iff_ne, ne_eq, not_false_eq_true, Bool.true_and, beq_iff_eq]
            by_cases houtS : (η (x : ℤ) (T_sim0 + τ')).out = .star
            · simp only [houtS, decide_true, ↓reduceIte, hReq, (ih' (x + 1) (by omega) hxw).2.2.2.1]
              constructor
              · rintro ⟨k, hk1, hks, hkx1, hxkL, heq, ha⟩
                by_cases hkx : k ≤ x
                · exact ⟨k, hk1, hks, hkx, by omega, by omega, ha⟩
                · -- Impossible! If `x = k - 1`, cell `x` already wrote `v x ≠ .star`!
                  exfalso
                  have hxk : x = k - 1 := by omega
                  have hlt := hwrite_lt_arr x k hx1 (by omega) hks
                  rw [hC.2.2.2.2.2.2] at houtS
                  simp only [show x ≤ s - 1 by omega, ↓reduceIte] at houtS
                  have hle_w : τ_rel x + 2 + x * L - x ≤ τ' := by omega
                  simp only [hle_w, ↓reduceIte] at houtS
                  exact hv_ne' x hx1 (by omega) houtS
              · rintro ⟨k, hk1, hks, hkx, hxkL, heq, ha⟩
                by_cases hxe : x = k * L
                · exfalso; apply hcr
                  refine ⟨by have := Nat.mul_le_mul_right L hks; omega, by rw [hxe]; exact Nat.mul_mod_left k L, ?_⟩
                  rw [hxe, Nat.mul_div_left k (by omega)]; omega
                · exact ⟨k, hk1, hks, by omega, by omega, by omega, ha⟩
            · simp only [houtS, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
              rintro ⟨k, hk1, hks, hkx, hxkL, heq, _⟩
              rw [hC.2.2.2.2.2.2] at houtS
              by_cases hxs : x ≤ s - 1
              · simp only [hxs, ↓reduceIte] at houtS
                have hle_w : τ_rel x + 2 + x * L - x ≤ τ' := by by_contra h; simp [h] at houtS
                have hm := hrel_mono k x hk1 hkx
                have hLmul : k * L + (x - k) * L = x * L := by
                  rw [← Nat.add_mul, show k + (x - k) = x by omega]
                omega
              · simp only [hxs, ↓reduceIte] at houtS
                have hle_p : τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ' := by by_contra h; simp [h] at houtS
                have hlt := houtPkt_before_pad k x hk1 hks (by omega) hxkL
                omega
          · have hRhash := hR_wall (by omega)
            simp only [hRhash, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                       reduceCtorEq, false_iff]
            rintro ⟨k, hk1, hks, _, hxkL, _, _⟩
            have : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks
            omega
      · -- 5. `padR'`
        rw [hs1C]; dsimp only [s1Fixed]; rw [hL_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        constructor
        · rintro (⟨⟨h1, h2, h3⟩, hlo, hhi⟩ | ⟨hLne, hLpadR⟩)
          · have hx_eq : x = (s - 1) * L := by
              obtain ⟨_, hk_le, hdm⟩ := hdiv_bounds x hx1 h1 h2
              have hsub : (s - 1) * L = (s - 2) * L + L := by
                conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
              have hk_ge : s - 1 ≤ x / L := by
                by_contra hlt; push Not at hlt
                have : (x / L) * L ≤ (s - 2) * L := Nat.mul_le_mul_right _ (by omega)
                omega
              have : x / L = s - 1 := by omega
              rw [this] at hdm; exact hdm.symm
            rw [hx_eq, Nat.mul_div_left (s - 1) (by omega)] at h3
            exact ⟨by omega, by omega⟩
          · have hx2 : 1 < x := by
              by_contra h; have hx1' : x = 1 := by omega
              exact hLne (hL_wall hx1')
            obtain ⟨_, _, hLeq⟩ := hL_int hx2
            rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.2.2.1, decide_eq_true_eq] at hLpadR
            exact ⟨by omega, by omega⟩
        · rintro ⟨hge, heq⟩
          by_cases hxeq : x = (s - 1) * L
          · left
            have hsub : (s - 1) * L = (s - 2) * L + L := by
              conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
            refine ⟨⟨by omega, by rw [hxeq]; exact Nat.mul_mod_left _ _, ?_⟩, by omega, by omega⟩
            rw [hxeq, Nat.mul_div_left (s - 1) (by omega)]; omega
          · right
            have hx2 : 1 < x := by
              have : 1 * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ (by omega); omega
            obtain ⟨hLne, _, hLeq⟩ := hL_int hx2
            refine ⟨hLne, ?_⟩
            rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.2.2.1, decide_eq_true_eq]
            exact ⟨by omega, by omega⟩
      · -- 6. `padL'`
        rw [hC.2.2.2.2.2.2, hs1C]; dsimp only [s1Fixed]; rw [hW_eq]
        by_cases hxs : s ≤ x
        · simp only [show ¬ (x ≤ s - 1) by omega, hxs, ↓reduceIte]
          by_cases hout_done : τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ'
          · simp only [hout_done, ↓reduceIte, show (StdSym.zero != StdSym.star) = true by rfl,
                       show ¬ (τ' + 1 = τ_pad0 + 2 * (W - 1 - x)) by omega,
                       show ¬ (τ' + 1 = τ_pad0 + 2 * (W - 1 - x) + 1) by omega]
          · simp only [hout_done, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
            by_cases hxW1 : x = W - 1
            · subst hxW1
              simp only [Nat.sub_self, mul_zero, add_zero] at hout_done
              rw [hC.2.2.2.2.1, hC.2.2.2.2.2.1]
              have hW1_ge : (s - 1) * L ≤ W - 1 := by omega
              simp only [beq_self_eq_true, hW1_ge, true_and, hxs, ↓reduceIte, Nat.sub_self, mul_zero, add_zero]
              by_cases h0 : τ' = τ_rel (s - 1) + 1 + (W - 1 - (s - 1) * L)
              · have h0' : τ' + 1 = τ_pad0 := by dsimp [τ_pad0]; omega
                simp [h0, h0']
              · simp only [h0, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                by_cases h1 : τ' = τ_pad0
                · simp only [h1, show τ_pad0 + 1 ≠ τ_pad0 by omega, ↓reduceIte]; rfl
                · simp only [h1, show ¬ (τ' = τ_pad0 + 1) by omega, ↓reduceIte]
                  rw [hR_wall (by omega)]
                  simp [show τ' + 1 ≠ τ_pad0 by dsimp [τ_pad0] at h0 ⊢; omega,
                        show τ' + 1 ≠ τ_pad0 + 1 by omega]
            · have hxw : x + 1 < W := by omega
              obtain ⟨hRne, hReq⟩ := hR_int hxw
              rw [hC.2.2.2.2.2.1, hReq, (ih' (x + 1) (by omega) hxw).2.2.2.2.2.1]
              simp only [show (x == W - 1) = false by exact beq_false_of_ne hxW1,
                         Bool.false_and, Bool.false_eq_true, ↓reduceIte, hxs, show s ≤ x + 1 by omega,
                         hRne, bne_iff_ne, ne_eq, not_false_eq_true, Bool.true_and]
              by_cases h0 : τ' = τ_pad0 + 2 * (W - 1 - x)
              · simp [h0, show ¬ (τ_pad0 + 2 * (W - 1 - x) + 1 = τ_pad0 + 2 * (W - 1 - x)) by omega]
              · simp only [h0, show ¬ (τ' = τ_pad0 + 2 * (W - 1 - x) + 1) by omega, ↓reduceIte]
                by_cases hR0 : τ' = τ_pad0 + 2 * (W - 1 - (x + 1))
                · simp [hR0, show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) by omega,
                        show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) + 1 by omega]
                · by_cases hR1 : τ' = τ_pad0 + 2 * (W - 1 - (x + 1)) + 1
                  · simp [hR0, hR1, show τ' + 1 = τ_pad0 + 2 * (W - 1 - x) by omega]
                  · simp [hR0, hR1, show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) by omega,
                          show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) + 1 by omega]
        · -- `x < s`: `padL' = none` (since `τ' + 1 ≤ τ_pad_done`!)
          have hxle : x ≤ s - 1 := by omega
          have hsW : s ≤ W := by
            have : 1 * s ≤ L * s := Nat.mul_le_mul_right _ (by omega)
            change s ≤ L * s; omega
          have hxw : x + 1 < W := by omega
          obtain ⟨hRne, hReq⟩ := hR_int hxw
          simp only [hxle, hxs, ↓reduceIte, show (x == W - 1) = false by exact beq_false_of_ne (by omega),
                     Bool.false_and, Bool.false_eq_true]
          by_cases hw : τ_rel x + 2 + x * L - x ≤ τ'
          · simp [hw, hv_ne' x hx1 hxle]
          · simp only [hw, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
            rw [hC.2.2.2.2.2.1, hReq, (ih' (x + 1) (by omega) hxw).2.2.2.2.2.1]
            simp only [hxs, ↓reduceIte]
            by_cases hxs1 : s ≤ x + 1
            · simp only [hxs1, ↓reduceIte]
              have hne1 : τ' ≠ τ_pad0 + 2 * (W - 1 - (x + 1)) + 1 := by
                have hx_eq : x + 1 = s := by omega
                dsimp [τ_pad_done] at hle_done; omega
              split_ifs <;> simp [hne1]
            · simp [hxs1]
      · -- 7. `out'`
        rw [hC.2.2.2.2.2.2]
        by_cases hxs : x ≤ s - 1
        · simp only [hxs, ↓reduceIte]
          by_cases hw : τ_rel x + 2 + x * L - x ≤ τ'
          · simp only [hw, show τ_rel x + 2 + x * L - x ≤ τ' + 1 by omega, ↓reduceIte,
                       TapeMachine.applyOut, hv_ne' x hx1 hxs]
          · simp only [hw, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
                       TapeMachine.applyOut]
            -- Check `outPkt` at `(x, τ')` and `padL = none`
            have hpadL_none : (η (x : ℤ) (T_sim0 + τ')).s4.padL = none := by
              rw [hC.2.2.2.2.2.1]; simp [show ¬ (s ≤ x) by omega]
            rw [hpadL_none]
            have hxL1 : x * 1 ≤ x * L := Nat.mul_le_mul_left _ (by omega)
            by_cases harr : τ_rel x + 2 + x * L - x = τ' + 1
            · -- `outPkt_x` arrives at `x` with `leftBlocked = true` and writes `v x`!
              have hpkt : (η (x : ℤ) (T_sim0 + τ')).s4.outPkt = some (v x) :=
                (hC.2.2.2.1 (v x)).mpr ⟨x, hx1, hxs, le_refl _, by nlinarith, by omega, rfl⟩
              have hlb : ((η ((x : ℤ) - 1) (T_sim0 + τ')).inp == .hash ||
                  (η ((x : ℤ) - 1) (T_sim0 + τ')).out != .star) = true := by
                by_cases hx1' : x = 1
                · rw [hL_wall hx1']; simp
                · obtain ⟨_, _, hLeq⟩ := hL_int (by omega)
                  rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.2.2.2.2]
                  have hlt := hwrite_lt_arr (x - 1) x (by omega) (by omega) hxs
                  simp [show x - 1 ≤ s - 1 by omega, show τ_rel (x - 1) + 2 + (x - 1) * L - (x - 1) ≤ τ' by omega,
                        hv_ne' (x - 1) (by omega) (by omega)]
              simp [hpkt, hlb, show τ_rel x + 2 + x * L - x ≤ τ' + 1 by omega]
            · -- Not arriving at `x`: either `outPkt = none` or `k < x` so `leftBlocked = false`!
              simp only [show ¬ (τ_rel x + 2 + x * L - x ≤ τ' + 1) by omega, ↓reduceIte]
              cases hpkt : (η (x : ℤ) (T_sim0 + τ')).s4.outPkt with
              | none => simp
              | some a =>
                obtain ⟨k, hk1, hks, hkx, hxkL, heq, _⟩ := (hC.2.2.2.1 a).mp hpkt
                have hk_lt : k < x := by
                  by_contra hge; have : k = x := by omega
                  subst this; omega
                have hx2 : 1 < x := by omega
                obtain ⟨hLne, _, hLeq⟩ := hL_int hx2
                have hLstar : (η ((x : ℤ) - 1) (T_sim0 + τ')).out = .star := by
                  rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.2.2.2.2]
                  have hm := hrel_mono k (x - 1) hk1 (by omega)
                  have h1 : k * L ≤ (x - 1) * L := Nat.mul_le_mul_right _ (by omega)
                  have h2 : (x - 1) * 1 ≤ (x - 1) * L := Nat.mul_le_mul_left _ (by omega)
                  simp [show x - 1 ≤ s - 1 by omega,
                        show ¬ (τ_rel (x - 1) + 2 + (x - 1) * L - (x - 1) ≤ τ') by omega]
                simp [hLne, hLstar]
        · -- `s ≤ x`: `outPkt` never writes here (`leftBlocked = false`), only `padL == some 0` writes `.zero`!
          have hsx : s ≤ x := by omega
          simp only [hxs, ↓reduceIte]
          by_cases hp : τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ'
          · simp [hp, show τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ' + 1 by omega, TapeMachine.applyOut]
          · simp only [hp, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, TapeMachine.applyOut]
            -- First show `outPkt.isSome && leftBlocked = false` at `(x, τ')`!
            have hnot_pkt : ((η (x : ℤ) (T_sim0 + τ')).s4.outPkt.isSome &&
                ((η ((x : ℤ) - 1) (T_sim0 + τ')).inp == .hash ||
                 (η ((x : ℤ) - 1) (T_sim0 + τ')).out != .star)) = false := by
              cases hpkt : (η (x : ℤ) (T_sim0 + τ')).s4.outPkt with
              | none => rfl
              | some a =>
                obtain ⟨k, hk1, hks, hkx, hxkL, heq, _⟩ := (hC.2.2.2.1 a).mp hpkt
                -- `x - 1 ≥ s - 1`: wait! If `x = s`, `x - 1 = s - 1` COULD have `out ≠ .star`!
                -- Wait: can `outPkt_k` be at `x = s` AFTER `x - 1 = s - 1` wrote `v (s - 1)`?!
                -- Check! `τ_write(s - 1) = τ_rel(s - 1) + 2 + (s - 1)*L - (s - 1)`.
                -- `outPkt_k` is at `x = s` at `τ' = τ_rel k + 1 + (k * L - s) ≤ τ_rel (s - 1) + 1 + (s - 1)*L - s < τ_write(s - 1)`!
                -- SO `x - 1` HAS NOT WRITTEN YET (`out = .star`)!!
                have hx2 : 1 < x := by omega
                obtain ⟨hLne, _, hLeq⟩ := hL_int hx2
                rw [hLeq, (ih' (x - 1) (by omega) (by omega)).2.2.2.2.2.2]
                have hLstar : (if x - 1 ≤ s - 1 then if τ_rel (x - 1) + 2 + (x - 1) * L - (x - 1) ≤ τ' then v (x - 1) else .star
                    else if τ_pad0 + 2 * (W - 1 - (x - 1)) + 1 ≤ τ' then .zero else .star) = .star := by
                  by_cases hxs1 : x - 1 ≤ s - 1
                  · have hx_eq : x - 1 = s - 1 := by omega
                    have hm := hrel_mono k (s - 1) hk1 hks
                    have h1 : k * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hks
                    simp [hxs1, hx_eq, show ¬ (τ_rel (s - 1) + 2 + (s - 1) * L - (s - 1) ≤ τ') by omega]
                  · have hlt := houtPkt_before_pad k x hk1 hks hsx hxkL
                    simp [hxs1, show ¬ (τ_pad0 + 2 * (W - 1 - (x - 1)) + 1 ≤ τ') by omega]
                rw [hLstar]; simp [hLne]
            rw [hnot_pkt, hC.2.2.2.2.2.1]
            simp only [Bool.false_eq_true, ↓reduceIte, hsx]
            by_cases h0 : τ' = τ_pad0 + 2 * (W - 1 - x)
            · simp [h0, show τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ_pad0 + 2 * (W - 1 - x) + 1 by omega]
            · simp [h0, show ¬ (τ' = τ_pad0 + 2 * (W - 1 - x) + 1) by omega,
                    show ¬ (τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ' + 1) by omega]
  -- Conclude at `τ_done := τ_pad_done`!
  refine ⟨τ_pad_done, ?_, ?_, ?_⟩
  · -- Time bound: `T_sim0 + τ_pad_done ≤ T₁ + 6 * L * s + 5 * L + 6 * L * t`
    have hrel_up : τ_rel (s - 1) ≤ (s - 2) * (L + 1) + (4 * L + 6 * L * t) :=
      s4RelTime_upper L (4 * L + 6 * L * t) lat s
        (fun k hk1 hks => by have := hlat_le k hk1 hks; omega) (s - 1) (by omega) (le_refl _)
    have hTsim0_le : T_sim0 ≤ T₁ + 2 * L * s + 2 * s := by
      dsimp [T_sim0]
      have h1 : (s - 2) * L + (s - 1) * L + 3 * L = 2 * L * s := by
        have hsum : (s - 2) + (s - 1) + 3 = 2 * s := by omega
        calc (s - 2) * L + (s - 1) * L + 3 * L = ((s - 2) + (s - 1) + 3) * L := by ring
          _ = (2 * s) * L := by rw [hsum]
          _ = 2 * L * s := by ring
      omega
    have hpad_le : τ_pad_done ≤ 3 * L * s + 5 * L + 6 * L * t := by
      dsimp only [τ_pad_done, τ_pad0, W]
      have h1 : (s - 2) * (L + 1) + 2 * L + 2 = L * s + s := by
        have hsum : (s - 2) + 2 = s := by omega
        calc (s - 2) * (L + 1) + 2 * L + 2 = ((s - 2) + 2) * (L + 1) := by ring
          _ = s * (L + 1) := by rw [hsum]
          _ = L * s + s := by ring
      have hsW : s + 1 ≤ L * s := by
        have : 153 * s ≤ L * s := Nat.mul_le_mul_right _ hLge
        omega
      have hLs3 : 3 * L * s = 3 * (L * s) := by ring
      omega
    have h2s : 2 * s ≤ L * s := Nat.mul_le_mul_right _ (by omega)
    have hLs6 : 6 * L * s = 2 * L * s + 3 * L * s + L * s := by ring
    omega
  · intro k
    have hx1 : 1 ≤ k.1 + 1 := by omega
    have hxs : k.1 + 1 ≤ s - 1 := by omega
    have hsW : s ≤ W := by
      have : 1 * s ≤ L * s := Nat.mul_le_mul_right _ (by omega)
      change s ≤ L * s; omega
    have hxW : k.1 + 1 < W := by omega
    have h := (hs4_inv τ_pad_done (le_refl _) (k.1 + 1) hx1 hxW).2.2.2.2.2.2
    have hcast : ((k.1 : ℤ) + 1) = ((k.1 + 1 : ℕ) : ℤ) := by omega
    rw [hcast, h]
    simp only [hxs, ↓reduceIte]
    have hle : τ_rel (k.1 + 1) + 2 + (k.1 + 1) * L - (k.1 + 1) ≤ τ_pad_done := by
      have hm := hrel_mono (k.1 + 1) (s - 1) hx1 hxs
      have h1 : (k.1 + 1) * L ≤ (s - 1) * L := Nat.mul_le_mul_right _ hxs
      have hW_big : (s - 1) * L ≤ 2 * (W - 1 - s) := by
        have h2s : 2 * (s + 1) ≤ L * s := by
          have : 153 * s ≤ L * s := Nat.mul_le_mul_right _ hLge
          omega
        change (s - 1) * L ≤ 2 * (L * s - 1 - s)
        have hLs : (s - 1) * L + L = L * s := by rw [← hW_split]
        omega
      dsimp [τ_pad_done, τ_pad0]; omega
    simp only [hle, ↓reduceIte]
    have hw_get : w[k.1]'(by rw [hw_eq, List.length_ofFn]; exact k.2) = v (k.1 + 1) := by
      simp [hw_eq, v]
    exact hw_get.symm
  · intro x hsx hxW
    have h := (hs4_inv τ_pad_done (le_refl _) x (by omega) hxW).2.2.2.2.2.2
    simp only [show ¬ (x ≤ s - 1) by omega, ↓reduceIte] at h
    have hle : τ_pad0 + 2 * (W - 1 - x) + 1 ≤ τ_pad_done := by dsimp [τ_pad_done]; omega
    simpa [hle] using h

end UnivProof

end Univ

/-- **Theorem 9.1 (Efficient Universality, Gács Section 9.1, p. 80):**
There exists a concrete finite-alphabet 1D standard computing medium (`Univ.univMedium`) that is
efficiently universal (repaired Definition 9.2 with time `d * (s + t)`): for every finite-alphabet
standard computing medium `M`, there exist a program `prog` and constants `c, d ≥ 1` such that
whenever `M.compResult X s t = some w` (`2 ≤ s`, `|X| ≤ s - 1`, `X` hash-free),
`Univ.univMedium.compResult (prog ++ X) (c * s) (d * (s + t)) = some w'` with `w'.take (s - 1) = w`. -/
theorem theorem_9_1 : EfficientlyUniversal Univ.univMedium := by
  intro A _ M
  let N := Fintype.card A
  have hN : 2 ≤ N := by
    have hne : M.initCell .zero ≠ M.initCell .one := fun h => by
      have := congrArg M.input h
      rw [M.initCell_input, M.initCell_input] at this
      cases this
    have hcard := Fintype.one_lt_card_iff.mpr ⟨M.initCell .zero, M.initCell .one, hne⟩
    omega
  let e : A ≃ Fin N := Fintype.equivFin A
  let L := Univ.progLen N
  have hLge : 153 ≤ L := by
    unfold L Univ.progLen
    have : 16 ≤ N ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    omega
  refine ⟨Univ.encodeProg M (by omega) e, L, 2 * L ^ 2 + 16 * L, by omega, by nlinarith, ?_⟩
  intro X s t w hs _hXlen hX hres
  obtain ⟨T₁, hT₁_le, hT₁⟩ := Univ.univ_stage1_done M hN e hs hX
  obtain ⟨τ_done, htime, hpref, hpad⟩ := Univ.univ_s4_correct M hN e hs hX hres hT₁
  let prog := Univ.encodeProg M (by omega) e
  let W := L * s
  let T_sim0 := T₁ + (2 * (s - 1) + 1 + (s - 2) * L + (s - 1) * L - 1)
  have hT_bound : T_sim0 + τ_done ≤ (2 * L ^ 2 + 16 * L) * (s + t) := by
    have h5L : 5 * L ≤ 4 * L * s := by nlinarith
    have h6Lt : 6 * L * t ≤ (2 * L ^ 2 + 16 * L) * t := by nlinarith
    have h1 : (2 * L ^ 2 + 6 * L) * s + 6 * L * s + 4 * L * s = (2 * L ^ 2 + 16 * L) * s := by ring
    have h2 : (2 * L ^ 2 + 16 * L) * (s + t) = (2 * L ^ 2 + 16 * L) * s + (2 * L ^ 2 + 16 * L) * t := by ring
    have hT₁_le' : T₁ ≤ (2 * L ^ 2 + 6 * L) * s := hT₁_le
    have htime' : T_sim0 + τ_done ≤ T₁ + 6 * L * s + 5 * L + 6 * L * t := htime
    omega
  have hsW : s ≤ W := by
    have : 1 * s ≤ L * s := Nat.mul_le_mul_right _ (by omega)
    change s ≤ L * s; omega
  have hres_eq := (ComputingMedium.compResult_eq_some_iff M X s t w).mp hres
  have hw_len : w.length = s - 1 := by rw [hres_eq.2, List.length_ofFn]
  have hw_ne : ∀ i : Fin (s - 1), w[i.1]'(by omega) ≠ .star := by
    intro i; simp only [hres_eq.2, List.getElem_ofFn]; exact hres_eq.1 i
  -- At `T_sim0 + τ_done`, every cell in `[1, W - 1]` has non-`*` output!
  have hall_ne : ∀ i : Fin (W - 1),
      Univ.univMedium.output (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done)) ≠ .star := by
    intro i
    have hiW : i.1 + 1 < W := by have := i.2; omega
    by_cases hlt : i.1 < s - 1
    · have hp := hpref ⟨i.1, hlt⟩
      change (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done)).out ≠ .star
      rw [hp]; exact hw_ne ⟨i.1, hlt⟩
    · have hp := hpad (i.1 + 1) (by omega) hiW
      change (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done)).out ≠ .star
      rw [show ((i.1 : ℤ) + 1) = ((i.1 + 1 : ℕ) : ℤ) by omega, hp]; decide
  let w' := List.ofFn fun i : Fin (W - 1) =>
    Univ.univMedium.output (Univ.univMedium.compTraj (prog ++ X) W ((i.1 : ℤ) + 1) (T_sim0 + τ_done))
  have hres_at : Univ.univMedium.compResult (prog ++ X) W (T_sim0 + τ_done) = some w' :=
    (ComputingMedium.compResult_eq_some_iff _ _ _ _ _).mpr ⟨hall_ne, rfl⟩
  refine ⟨w', Univ.univMedium.compResult_stable hres_at hT_bound, ?_⟩
  apply List.ext_getElem
  · have hW_ge : s - 1 ≤ W - 1 := by omega
    simp [w', hw_len, hW_ge]
  · intro i hi1 hi2
    have hlt : i < s - 1 := by omega
    have hWlt : i < W - 1 := by omega
    simp only [List.getElem_take, w', List.getElem_ofFn]
    exact hpref ⟨i, hlt⟩

end Gacs.Sec09
