import Gacs.Sec09.Univ.Stage3

/-!
# Theorem 9.1, part 5: Stage 3B closed-form invariant (definitions)

The closed-form Stage 3 state `s3Exact`, the simulated states `simQ`, probe formulas, the
neighbor predicate `S3Nb`, and the supporting lemmas used by the step cases.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

/-! ### Stage 3B: Complete Closed-Form Stage 3 Simulation Invariant -/

/-- Header slot index (`0, 1, 2`) for initial cell symbol (`≠ .hash`). -/
def targetHdrIdx : StdSym → ℕ
  | .zero => 0 | .one => 1 | _ => 2

/-- Simulated state index `q(k, r) = e(M.compTraj X s k r) ∈ Fin N` (`k = 0, s` give `e M.hashCell`). -/
def simQ (X : List StdSym) (s k r : ℕ) : Fin N :=
  e (M.compTraj X s (k : ℤ) r)

theorem simQ_zero (X : List StdSym) (s r : ℕ) :
    simQ M e X s 0 r = e M.hashCell := by
  unfold simQ; rw [Nat.cast_zero, M.compTraj_wall_left]

theorem simQ_right (X : List StdSym) (s r : ℕ) :
    simQ M e X s s r = e M.hashCell := by
  unfold simQ; rw [M.compTraj_wall_right]

theorem simQ_init (X : List StdSym) {s k : ℕ} (hk1 : 1 ≤ k) (hks : k < s) :
    simQ M e X s k 0 = e (M.initCell (X.getD (k - 1) .star)) := by
  unfold simQ
  simp only [ComputingMedium.compTraj, evolveZ_zero]
  rw [M.compInit_interior X (s := s) (by omega) (by omega)]
  have : ((k : ℤ) - 1).toNat = k - 1 := by omega
  rw [this]

theorem simQ_succ (X : List StdSym) (s k r : ℕ) (hk1 : 1 ≤ k) :
    simQ M e X s k (r + 1) =
      e (M.Tr (e.symm (simQ M e X s (k - 1) r),
               e.symm (simQ M e X s k r),
               e.symm (simQ M e X s (k + 1) r))) := by
  unfold simQ
  simp only [ComputingMedium.compTraj, evolveZ_succ, Equiv.symm_apply_apply]
  rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]

/-- Reusable speed-`1/3` probe closed-form formula across all slots matching `want`. -/
def probeFormula (want : USlotKind → Bool) (u tOff : ℕ) : Option (Fin 3) :=
  if u < progLen N - 1 ∧ want (slotKindOf (u / (2 * N))) then
    let u0 := (u / (2 * N)) * (2 * N)
    let d := u % (2 * N)
    if h : u0 + 3 * d ≤ tOff ∧ tOff < u0 + 3 * d + 3 then
      some ⟨tOff - (u0 + 3 * d), by omega⟩
    else none
  else none

theorem probeFormula_zero (hN : 2 ≤ N) (want : USlotKind → Bool) (hw0 : want .hdr0 = false) (u : ℕ) :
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
theorem stepProbe_probeFormula (want : USlotKind → Bool)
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
def evalStepTok (a b c : Fin N) (u : ℕ) : EvalTok :=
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
theorem wantCurBounce_evalStepTok (a b c : Fin N) (u : ℕ) (hu : u < progLen N) :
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
def s3Exact (X : List StdSym) (s k u τ : ℕ) : S3State :=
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
theorem expectedMeta_slotKind_eq (u : ℕ) (hu : u < progLen N) :
    (expectedMeta M (by omega) e u).slotKind =
      if u < progLen N - 1 then slotKindOf (u / (2 * N)) else .colEnd := by
  unfold expectedMeta; split_ifs <;> rfl

theorem expectedMeta_hdr0_iff (u : ℕ) (hu : u < progLen N) :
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

theorem expectedMeta_slot_match (sIdx : ℕ) (hsIdx : sIdx < 6) (u : ℕ) (hu : u < progLen N) :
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

theorem expectedMeta_oneHot_iff (sIdx : ℕ) (hsIdx : sIdx < 6 + 4 * N ^ 3) (q : Fin N)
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
structure S3Nb (X : List StdSym) (s k u τ : ℕ) (rL rC rR : UnivCell) : Prop where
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
theorem S3Nb.flags {X : List StdSym} {s k u τ : ℕ} {rL rC rR : UnivCell}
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
theorem s3Exact_roundEnd {X : List StdSym} {s k u τ rNext : ℕ}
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
theorem s3Exact_txR_false_early {X : List StdSym} {s k τ : ℕ}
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
theorem s3Exact_txL_false_early {X : List StdSym} {s k τ : ℕ}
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
theorem expectedClk_init_noFire (hN : 2 ≤ N) {Δ : ℕ} (hΔ : Δ < 2 * progLen N - 1) :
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

lemma S3State.ext_nonClk {a b : S3State}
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

end UnivProof

end Univ

end Gacs.Sec09
