import Gacs.Sec09.Univ.Stage3B_IdleEnter

/-!
# Theorem 9.1, part 7: Stage 3B step cases (active, part 1)

Evaluation-token lemmas (`evalStepTok_succ`, `expectedClk_step_fires`) and
`s3Exact_step_active_p1`.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

/-- Reusable probe-alignment identity: on any wanted slot (`u < L - 1`), `probeFormula` at
`t = 4 * q + u` equals `some 0` iff `u % (2 * N) = 2 * q`. -/
theorem probeFormula_eq_some0_iff (wantSlot : USlotKind → Bool) (u : ℕ) (q : Fin N)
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
theorem expectedClk_step_fires (hN : 2 ≤ N) {r δ : ℕ} (hδ : δ < 6 * progLen N - 1) :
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
theorem evalStepTok_succ (a b c : Fin N) (u : ℕ) (hu0 : 0 < u) (hu : u < progLen N) :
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

lemma evalStepTok_isStep (a b c : Fin N) (u : ℕ) :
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
theorem s3Exact_step_active_p1 {X : List StdSym} {s k u τ r δ : ℕ} {rL rC rR : UnivCell}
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
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                ite_eq_left_iff.mpr (fun h => absurd h2 h),
                ite_eq_right_iff.mpr (fun h => absurd h h1'),
                ite_eq_left_iff.mpr (fun h => absurd h2' h)]
            simp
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
        · rw [ite_eq_left_iff.mpr (fun h => absurd hA h)]
          by_cases hlast : u + 1 = 2 * (e M.hashCell).1
          · have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
            have he2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1)) := by omega
            have hp1 : k = 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = u + 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h he1),
                ite_eq_right_iff.mpr (fun h => absurd h he2)]
            simp only [Option.orElse_none]
            rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hlast) h),
                ite_eq_left_iff.mpr (fun h => absurd hp1 h)]
          · have he1 : k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1) := by omega
            rw [ite_eq_left_iff.mpr (fun h => absurd he1 h)]; rfl
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hA)]
          by_cases hB : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u ∧ u < 2 * (e M.hashCell).1 ∧ δ + 1 = 2 * progLen N + 4 * (e M.hashCell).1 - u
          · rw [ite_eq_left_iff.mpr (fun h => absurd hB h)]
            by_cases hlast : u + 1 = 2 * (e M.hashCell).1
            · have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
              have he2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1)) := by omega
              have hp1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = u + 1) := by omega
              have hp2 : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = 2 * progLen N + (u + 1) := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h he1),
                  ite_eq_right_iff.mpr (fun h => absurd h he2)]
              simp only [Option.orElse_none]
              rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hlast) h),
                  ite_eq_right_iff.mpr (fun h => absurd h hp1),
                  ite_eq_left_iff.mpr (fun h => absurd hp2 h)]
            · have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
              have he2 : k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1) := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h he1),
                  ite_eq_left_iff.mpr (fun h => absurd he2 h)]; rfl
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hB)]
            have he1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 4 * (e M.hashCell).1 - (u + 1)) := by omega
            have he2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ 1 ≤ u + 1 ∧ u + 1 < 2 * (e M.hashCell).1 ∧ δ = 2 * progLen N + 4 * (e M.hashCell).1 - (u + 1)) := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h he1),
                ite_eq_right_iff.mpr (fun h => absurd h he2)]
            simp only [Option.orElse_none]
            by_cases hhm : u + 1 = 2 * (e M.hashCell).1
            · have hp1 : ¬ (k = 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = u + 1) := by omega
              have hp2 : ¬ (k = s - 1 ∧ 0 < (e M.hashCell).1 ∧ u + 1 < 2 * N ∧ δ = 2 * progLen N + (u + 1)) := by omega
              rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hhm) h),
                  ite_eq_right_iff.mpr (fun h => absurd h hp1),
                  ite_eq_right_iff.mpr (fun h => absurd h hp2)]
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

end UnivProof

end Univ

end Gacs.Sec09
