import Gacs.Sec09.Univ.Stage4

/-!
# Theorem 9.1 (efficient universality)

`theorem_9_1 : EfficientlyUniversal Univ.univMedium`, with the repaired time bound `d * (s + t)`
(see `erratum_9_1_light_cone` in `Gacs.Sec09.ComputingMedium`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04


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
