import Gacs.Sec02_Automata
import Gacs.Sec03_Results
import Gacs.Sec04_Codes
import Mathlib.Tactic

/-!
# Section 9.1: Standard computing media and the computation result

Gács, *Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2), §9.1, pp. 80–82.

* `ComputingMedium`, `compInit`, `compTraj`, and the computation result `Tr(X; s, t)`
  (`compResult`, Definition 9.1), with boundary quiescence, exterior isolation, output
  monotonicity/stability, and the radius-1 light-cone lemma `evolve_light_cone`.
* Machine-verified erratum `erratum_9_1_light_cone`: literal Definition 9.2 (time bound `d * t`)
  is impossible for any finite-alphabet radius-1 medium.
* Repaired `EfficientlyUniversal` (time `d * (s + t)`, Definition 9.2) and `ComputesWithBounds`
  (Definition 9.3).

This module is shared by both the `Univ` (Theorem 9.1) and `Interp` (Theorem 9.2) halves.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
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

end Gacs.Sec09
