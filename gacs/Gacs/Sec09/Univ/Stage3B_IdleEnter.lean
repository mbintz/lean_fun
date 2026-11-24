import Gacs.Sec09.Univ.Stage3B_Invariant

/-!
# Theorem 9.1, part 6: Stage 3B step cases (idle and entering a step)

`s3Exact_step_idle_init` and `s3Exact_step_enter_step`.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

set_option maxHeartbeats 800000 in
/-- Stage 3B (Regimes 0–2): 1-tick preservation of `s3Exact` (all 29 non-`goInitR`/`clk` fields)
for `τ < (k - 1) * L + 2 * L` (idle + Init round). -/
theorem s3Exact_step_idle_init {X : List StdSym} {s k u τ : ℕ} {rL rC rR : UnivCell}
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
            rw [evalW_isStep_cast _ _ hnotstep]; simp only [Bool.false_eq_true, ↓reduceIte]  -- cross-module matcher (see Gacs/Sec09.lean)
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
                · by_cases hlt : 2 * (simQ M e X s k 0).1 < Δ
                  · simp [h2q, hlt, show 2 * (simQ M e X s k 0).1 < Δ + 1 by omega]
                  · simp [h2q, hlt, show ¬ (2 * (simQ M e X s k 0).1 < Δ + 1) by omega]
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
theorem s3Exact_active_eq {X : List StdSym} {s k v τ r δ : ℕ}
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
theorem s3Exact_step_enter_step {X : List StdSym} {s k u τ rNext : ℕ} {rL rC rR : UnivCell}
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
    have h_txBaseL : (if u = 0 then decide (1 < k ∧ True) else decide (k < s - 1 ∧ 0 = 2 * progLen N - u)) =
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
               h_hitA, h_hitB, h_hitC, h_evalW, h_tokBL, h_tokBR, h_tokVL]
    simp only [show 0 ≤ 4 * progLen N + u by omega, ↓reduceIte]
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
        simp only [s3Blank, decide_true, Bool.not_true, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false]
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

end UnivProof

end Univ

end Gacs.Sec09
