import Gacs.Sec09.Univ.Stage3B_ActiveP1

/-!
# Theorem 9.1, part 8: Stage 3B step cases (active, part 2) and the Stage 3 invariant

`s3Exact_step_active_p2`, the full Stage 3 invariant `univ_s3_exact`, and `univ_s3_outAtEnd`.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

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
      rw [hnot_init0, evalW_isStep_cast _ _ his_step]  -- cross-module matcher (see Gacs/Sec09.lean)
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
        simp only [hhit, hhit', Bool.false_eq_true, ↓reduceIte]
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
        have hsucc := evalStepTok_succ M hN e a b c u (by omega) hu
        obtain ⟨mA, mB, mC, hst⟩ := evalStepTok_isStep hN a b c (u - 1)
        rw [hst] at hsucc ⊢
        exact hsucc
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
theorem univ_s3_outAtEnd {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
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
  · simp only [hEnd, and_self, ↓reduceDIte, hEnd.1, hEnd.2, decide_true, Bool.true_and,
               show ¬ ((s - 1) * progLen N < x) by omega, decide_false, Bool.not_false]
    set k := x / progLen N with hk_def
    have hk1 : 1 ≤ k := by
      have hdm := Nat.div_add_mod x (progLen N); rw [← hk_def, hEnd.2, add_zero] at hdm
      by_contra h0; have hz : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, mul_zero] at hdm; omega
    have hks : k ≤ s - 1 := by
      have hdm := Nat.div_add_mod x (progLen N); rw [← hk_def, hEnd.2, add_zero] at hdm
      by_contra hgt; push Not at hgt
      have hsk : s ≤ k := by omega
      have h1 : s * progLen N ≤ k * progLen N := Nat.mul_le_mul_right _ hsk
      rw [mul_comm (progLen N) k] at hdm
      have h2 : (s - 1) * progLen N + progLen N = s * progLen N := by
        conv_rhs => rw [show s = (s - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hx_eq : x = (k - 1) * progLen N + 1 + (progLen N - 1) := by
      have hdm := Nat.div_add_mod x (progLen N); rw [← hk_def, hEnd.2, add_zero, mul_comm] at hdm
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
      set Δ := τ - (k - 1) * progLen N - 1
      set r := (Δ - 2 * progLen N) / (6 * progLen N)
      set δ := (Δ - 2 * progLen N) % (6 * progLen N)
      by_cases hhit : δ = 4 * (simQ M e X s k r).1 + (progLen N - 1)
      · simp only [hhit, ↓reduceIte, Option.map_some]
        have hb := (simQ M e X s k r).2
        have h1 : 8 * N + 2 * (simQ M e X s k r).1 < progLen N - 1 := by omega
        have h2 : 10 * N + 2 * (simQ M e X s k r).1 < progLen N - 1 := by omega
        simp only [h1, h2, decide_true, Bool.true_and, Prod.mk.eta, bitsToSym_symToBits]
        simp only [simQ, Equiv.symm_apply_apply]
      · simp [hhit]
  · simp only [hEnd, ↓reduceDIte]
    have hcond_f : (!decide ((s - 1) * progLen N < x) && decide (x % progLen N = 0)) = false := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, iff_false]; omega
    simp [hcond_f]

end UnivProof

end Univ

end Gacs.Sec09
