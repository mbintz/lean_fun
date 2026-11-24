import Gacs.Sec09.Univ.Stage1

/-!
# Theorem 9.1, part 3: Stage 2 (input distribution)

Stage 2 verification for `Univ.univMedium`: the two-lane conveyor delivers `X[k - 1]` to colony `k`
and `goSimL` triggers Stage 3 (`univ_stage2_done`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

/-! ### Stage 2 Verification of `univMedium` (`X`-Distribution & `goSimL`) -/

/-- Frozen Stage 1 cell state on `[1, L * s - 1]` for all ticks `t ≥ T₁`. -/
def s1Fixed (s x : ℕ) : S1State :=
  let L := progLen N
  let W := L * s
  ⟨x == 1, x == W - 1, none,
   some (expectedMeta M (by omega) e ((x - 1) % L)),
   decide (x ≤ W - 1 - L),
   decide (x ≤ L),
   decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L),
   decide ((s - 1) * L < x)⟩

lemma expectedMeta_isEnd_iff {x : ℕ} (hx1 : 1 ≤ x) :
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

lemma expectedMeta_isStart_iff {x : ℕ} :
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
lemma stepS1_frozen {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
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
  erw [hfL, hfR]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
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
theorem univ_stage2_done {X : List StdSym} {s T₁ : ℕ} (hs : 2 ≤ s)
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

end UnivProof

end Univ

end Gacs.Sec09
