import Gacs.Sec09.Univ.Stage3B_ActiveP2

/-!
# Theorem 9.1, part 9: Stage 4 (output compaction and padding)

Monotonic output compaction and the padding bounce (`univ_s4_correct`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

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
    calc (s4RelTime L lat k₁).2 + (m + 1 - k₁) * (L + 1)
        = (s4RelTime L lat k₁).2 + (m - k₁) * (L + 1) + (L + 1) := by rw [hmul]; omega
      _ ≤ (s4RelTime L lat m).2 + (L + 1) := by omega
      _ ≤ (s4RelTime L lat (m + 1)).2 := by omega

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
theorem univ_s4_correct {X : List StdSym} {s t T₁ : ℕ} {w : List StdSym}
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
        simp only [L, hEnd, hdiv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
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
        simp only [L, hEnd, hdiv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                   show ¬ (τ0 ≤ (k - 1) * progLen N + 2 * progLen N) by dsimp [τ0, L]; omega,
                   hdiv6, hmod6, q]
        exact hv_ne' k hk1 hks
      · dsimp only [η, T_sim0, W, prog, L] at hcur ⊢
        simp only [bne_iff_ne, ne_eq, hcur, not_false_eq_true, ↓reduceIte]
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
      by_contra h0; have hz : x / L = 0 := Nat.eq_zero_of_not_pos h0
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
      have hs4_step : (η (x : ℤ) (T_sim0 + (τ' + 1))).s4 =
          (stepS4 (η ((x : ℤ) - 1) (T_sim0 + τ')) (η (x : ℤ) (T_sim0 + τ')) (η ((x : ℤ) + 1) (T_sim0 + τ'))
            (stepS3 (η ((x : ℤ) - 1) (T_sim0 + τ')) (η (x : ℤ) (T_sim0 + τ')) (η ((x : ℤ) + 1) (T_sim0 + τ'))).2).1 :=
        (hs3_step.1 τ' x hx1 hxW).2.2.2.1
      have hout_step : (η (x : ℤ) (T_sim0 + (τ' + 1))).out =
          TapeMachine.applyOut (η (x : ℤ) (T_sim0 + τ')).out
            (stepS4 (η ((x : ℤ) - 1) (T_sim0 + τ')) (η (x : ℤ) (T_sim0 + τ')) (η ((x : ℤ) + 1) (T_sim0 + τ'))
              (stepS3 (η ((x : ℤ) - 1) (T_sim0 + τ')) (η (x : ℤ) (T_sim0 + τ')) (η ((x : ℤ) + 1) (T_sim0 + τ'))).2).2 :=
        (hs3_step.1 τ' x hx1 hxW).2.2.2.2
      have hs1C : (η (x : ℤ) (T_sim0 + τ')).s1 = s1Fixed M hN e s x :=
        (hs3_step.1 τ' x hx1 hxW).1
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
            have hx_lt : x < (s - 1) * L := by
              by_contra hge
              have hxeq : x = (s - 1) * L := by omega
              rw [hxeq, Nat.mul_mod_left] at hmod_pos; omega
            exact ⟨by omega, hx_lt, by omega⟩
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
              by_contra hlt
              have hxeq : x = L := by omega
              rw [hxeq, Nat.mod_self] at hmod0; exact hmod0 rfl
            exact ⟨hxL, by omega, by omega⟩
      · -- 4. `outPkt'`
        intro a
        by_cases hcr : x ≤ (s - 1) * L ∧ x % L = 0 ∧ τ' = τ_rel (x / L)
        · simp only [hcr, and_self, decide_true, ↓reduceIte, Option.some.injEq]
          obtain ⟨hk0_1, hk0_s, hdm⟩ := hdiv_bounds x hx1 hcr.1 hcr.2.1
          set k0 := x / L
          have hcol : (η (x : ℤ) (T_sim0 + τ_rel k0)).s4.colOut = v k0 := by
            rw [← hdm, hcolOut_exact (τ_rel k0) k0 hk0_1 hk0_s]
            have hge0 := (hrel_ge k0 hk0_1 hk0_s).1
            simp [hge0]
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
            simp only [show ((η ((x : ℤ) + 1) (T_sim0 + τ')).inp != .hash) = true by simp [hRne],
                       Bool.true_and, beq_iff_eq]
            by_cases houtS : (η (x : ℤ) (T_sim0 + τ')).out = .star
            · simp only [houtS, ↓reduceIte, hReq, (ih' (x + 1) (by omega) hxw).2.2.2.1]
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
            · simp only [houtS, ↓reduceIte, reduceCtorEq, false_iff]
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
        rw [hC.2.2.2.2.2.2, hs1C]; simp only [s1Fixed, hW_eq]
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
              · simp only [show τ' + 1 = τ_pad0 by dsimp [τ_pad0]; omega, ↓reduceIte]
                simp [h0]
              · simp only [h0, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                by_cases h1 : τ' = τ_pad0
                · simp only [h1, show τ_pad0 + 1 ≠ τ_pad0 by omega, ↓reduceIte]; rfl
                · simp only [h1, show ¬ (τ' = τ_pad0 + 1) by omega, ↓reduceIte]
                  rw [hR_wall (by omega)]
                  simp [h1, show τ' + 1 ≠ τ_pad0 by dsimp [τ_pad0] at h0 ⊢; omega]
            · have hxw : x + 1 < W := by omega
              obtain ⟨hRne, hReq⟩ := hR_int hxw
              rw [hC.2.2.2.2.2.1, hReq, (ih' (x + 1) (by omega) hxw).2.2.2.2.2.1]
              have hRne_eq : ((η (((x + 1 : ℕ) : ℤ)) (T_sim0 + τ')).inp != .hash) = true := by
                rw [← hReq]; simp [hRne]
              simp only [show (x == W - 1) = false by exact beq_false_of_ne hxW1,
                         Bool.false_and, Bool.false_eq_true, ↓reduceIte, hxs, show s ≤ x + 1 by omega,
                         hRne_eq, Bool.true_and]
              by_cases h0 : τ' = τ_pad0 + 2 * (W - 1 - x)
              · simp only [h0, show ¬ (τ_pad0 + 2 * (W - 1 - x) + 1 = τ_pad0 + 2 * (W - 1 - x)) by omega, ↓reduceIte]; rfl
              · simp only [h0, show ¬ (τ' = τ_pad0 + 2 * (W - 1 - x) + 1) by omega, ↓reduceIte]
                by_cases hR0 : τ' = τ_pad0 + 2 * (W - 1 - (x + 1))
                · simp only [show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) by omega,
                             show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) + 1 by omega, ↓reduceIte]
                  simp only [hR0, ↓reduceIte]; rfl
                · by_cases hR1 : τ' = τ_pad0 + 2 * (W - 1 - (x + 1)) + 1
                  · simp only [show τ' + 1 = τ_pad0 + 2 * (W - 1 - x) by omega, ↓reduceIte]
                    simp only [hR0, ↓reduceIte]; simp only [hR1, ↓reduceIte]; rfl
                  · simp only [show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) by omega,
                               show τ' + 1 ≠ τ_pad0 + 2 * (W - 1 - x) + 1 by omega, ↓reduceIte]
                    simp only [hR0, hR1, ↓reduceIte]; rfl
        · -- `x < s`: `padL' = none` (since `τ' + 1 ≤ τ_pad_done`!)
          have hxle : x ≤ s - 1 := by omega
          have hsW : s < W := by
            have : 2 * s ≤ L * s := Nat.mul_le_mul_right _ (by omega)
            change s < L * s; omega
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
              have hRne_eq : ((η (((x + 1 : ℕ) : ℤ)) (T_sim0 + τ')).inp != .hash) = true := by
                rw [← hReq]; simp [hRne]
              simp only [hne1, hRne_eq, Bool.true_and, ↓reduceIte]
              by_cases hR0 : τ' = τ_pad0 + 2 * (W - 1 - (x + 1))
              · simp only [hR0, ↓reduceIte]; rfl
              · simp only [hR0, ↓reduceIte]; rfl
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
                    simp [hx_eq, show ¬ (τ_rel (s - 1) + 2 + (s - 1) * L - (s - 1) ≤ τ') by omega]
                  · have hlt := houtPkt_before_pad k x hk1 hks hsx hxkL
                    simp [hxs1, show ¬ (τ_pad0 + 2 * (W - 1 - (x - 1)) + 1 ≤ τ') by omega]
                rw [hLstar, ← hLeq]; simp [hLne]
            rw [hnot_pkt, hC.2.2.2.2.2.1]
            simp only [Bool.false_eq_true, ↓reduceIte, hsx]
            by_cases h0 : τ' = τ_pad0 + 2 * (W - 1 - x)
            · simp [h0]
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
    change T_sim0 + τ_pad_done ≤ T₁ + 6 * L * s + 5 * L + 6 * L * t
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

end Gacs.Sec09
