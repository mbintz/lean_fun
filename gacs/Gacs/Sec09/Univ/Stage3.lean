import Gacs.Sec09.Univ.Stage2

/-!
# Theorem 9.1, part 4: Stage 3 setup (wavefront-skewed table simulation)

Colony-position facts and the Stage 3 start-up (`univ_s3_step_and_stub`, `univ_s3_goInitR_clk`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

/-! ### Stage 3 Verification: Wavefront-Skewed Universal Table Simulation -/

/-- Exact metadata at slot `sIdx` (`< 6 + 4 * N^3`) and in-slot offset `d < 2 * N`. -/
theorem expectedMeta_slot (sIdx d : ℕ) (hsIdx : sIdx < 6 + 4 * N ^ 3) (hd : d < 2 * N) :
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
theorem colPos_props {s k u : ℕ} (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1)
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
theorem univ_s3_step_and_stub {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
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
def clkTokFamily (round : ℕ) : ClkTok × ClkTok × ClkTok :=
  if round = 0 then (.initR, .initPE, .initL)
  else match (round - 1) % 3 with
    | 0 => (.r1R, .r1PE, .r1L)
    | 1 => (.r2R, .r2PE, .r2L)
    | _ => (.r3R, .r3PE, .r3L)

/-- Expected colony clock token at local tick `Δ` and colony offset `u < L`. -/
def expectedClk (L Δ u : ℕ) : Option ClkTok :=
  let fam := clkTokFamily (Δ / (2 * L))
  let ph := Δ % (2 * L)
  if ph < L then if u = ph then some fam.1 else none
  else if ph = L then if u = L - 1 then some fam.2.1 else none
  else if u = 2 * L - 1 - ph then some fam.2.2 else none

/-- Stage 3A: Exact closed-form trajectory of `goInitR` and `clk` for ALL ticks `τ : ℕ`
and all colonies `1 ≤ k ≤ s - 1` and offsets `u < L`. -/
theorem univ_s3_goInitR_clk {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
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
          erw [hfromL, hR_clk]; simp  -- erw: cross-module matcher (see Gacs/Sec09.lean)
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
              -- cross-module matcher (see Gacs/Sec09.lean): the `match` is restated via
              -- `clkRFilter_eq_none` in `Univ/Defs`, which shares `stepS3`'s matcher.
              have hmatchL := clkRFilter_eq_none
                (if u - 1 = 0 then some (clkTokFamily round).2.2 else none) (by
                  split_ifs
                  · rcases hfn.2.2.2.2.1 with h | h | h | h <;> simp [h]
                  · simp)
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
                · subst hu0; dsimp only [x]; erw [hfromR_none]; simp  -- erw: cross-module matcher (see Gacs/Sec09.lean)
                · have hL := hL_clk hu0
                  have hexL : expectedClk (progLen N) Δ (u - 1) = if u - 1 = ph then some (clkTokFamily round).1 else none := by
                    unfold expectedClk; simp only [hph_eq, hrd_eq]; simp [show ph < progLen N by omega]
                  dsimp only [Δ] at hexL
                  dsimp only [T_sim0, x] at hL ⊢
                  erw [hfromR_none]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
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
                  erw [hfromL]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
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
                  erw [hfromL]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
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

end UnivProof

end Univ

end Gacs.Sec09
