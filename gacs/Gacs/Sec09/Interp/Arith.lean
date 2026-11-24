import Gacs.Sec09.RuleSyntax

/-!
# Theorem 9.2 infrastructure, part 1: linear-time CA arithmetic

Exact cellular-automaton arithmetic primitives for the rule-language interpreter:
Avizienis carry-free signed-digit addition (`avizAdd`), Horner multiplication (`hornerMul`),
radix-2 SRT division and remainder (`srtDiv`), and a bijective base-2 countdown timer (`bjStep`).

Theorem 9.2 itself (bytecode compiler, `ruleInterprMedium`, `theorem_9_2`) is not yet formalized.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleInterpreter.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04

/-! ## Section 2: Exact Linear-Time 1D CA Arithmetic Primitives -/

/-! ### 2.1 Avizienis Carry-Free Signed-Digit Addition (`O(1)` Carry Depth) -/

/-- Signed binary digit `d ∈ {-1, 0, 1}`. -/
inductive SD : Type
  | neg  : SD
  | zero : SD
  | pos  : SD
  deriving DecidableEq, Repr

instance : Fintype SD where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

def SD.toInt : SD → ℤ
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def SD.negate : SD → SD
  | .neg  => .pos
  | .zero => .zero
  | .pos  => .neg

@[simp] theorem SD.negate_toInt (d : SD) : d.negate.toInt = -d.toInt := by
  cases d <;> rfl

def boolToSD : Bool → SD
  | false => .zero
  | true  => .pos

@[simp] theorem boolToSD_toInt (b : Bool) : (boolToSD b).toInt = if b then 1 else 0 := by
  cases b <;> rfl

/-- Integer value of a length-`W` signed-digit word `d : ℕ → SD`. -/
def sdVal (W : ℕ) (d : ℕ → SD) : ℤ :=
  ∑ i ∈ Finset.range W, (d i).toInt * (2 : ℤ) ^ i

/-- Natural value of a length-`W` bit word `b : ℕ → Bool`. -/
def natVal (W : ℕ) (b : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range W, if b i then 2 ^ i else 0

theorem natVal_lt_two_pow (W : ℕ) (b : ℕ → Bool) : natVal W b < 2 ^ W := by
  unfold natVal
  have h1 : (∑ i ∈ Finset.range W, if b i then 2 ^ i else 0) ≤ ∑ i ∈ Finset.range W, 2 ^ i :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_refl _ | exact Nat.zero_le _
  have h2 := FieldSlice.sum_two_pow_nat W
  omega

theorem sdVal_boolToSD (W : ℕ) (b : ℕ → Bool) :
    sdVal W (fun i => boolToSD (b i)) = (natVal W b : ℤ) := by
  unfold sdVal natVal
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> simp

theorem abs_sdVal_lt_two_pow (W : ℕ) (d : ℕ → SD) : |sdVal W d| < (2 : ℤ) ^ W := by
  have hbound : |sdVal W d| ≤ ∑ i ∈ Finset.range W, (2 : ℤ) ^ i := by
    calc |∑ i ∈ Finset.range W, (d i).toInt * (2 : ℤ) ^ i|
        ≤ ∑ i ∈ Finset.range W, |(d i).toInt * (2 : ℤ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range W, (2 : ℤ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ i := by positivity
        cases d i <;> simp [SD.toInt, abs_of_nonneg h2]
  have hgeom := FieldSlice.sum_two_pow_int W
  linarith

/-- Avizienis local transfer/interim pair `(t, w) ∈ SD × SD` from `(s_cur, s_prev)`. -/
def avizTW (sCur sPrev : ℤ) : SD × SD :=
  if sCur = 2 then (.pos, .zero)
  else if sCur = -2 then (.neg, .zero)
  else if sCur = 1 then (if 1 ≤ sPrev then (.pos, .neg) else (.zero, .pos))
  else if sCur = -1 then (if sPrev ≤ -1 then (.neg, .pos) else (.zero, .neg))
  else (.zero, .zero)

/-- Add two SDs that are guaranteed not to overflow `{-1, 0, 1}`. -/
def sdAddClamped (a b : SD) : SD :=
  match a.toInt + b.toInt with
  | -1 => .neg
  | 1  => .pos
  | _  => .zero

/-- Avizienis carry-free signed-digit addition of `a, b : ℕ → SD` (radius-2 leftward!). -/
def avizAdd (a b : ℕ → SD) (i : ℕ) : SD :=
  let s (k : ℕ) : ℤ := (a k).toInt + (b k).toInt
  let w_i : SD := (avizTW (s i) (if i = 0 then 0 else s (i - 1))).2
  let t_prev : SD :=
    if i = 0 then .zero
    else (avizTW (s (i - 1)) (if i - 1 = 0 then 0 else s (i - 2))).1
  sdAddClamped w_i t_prev

private lemma avizTW_spec_int (s s' : ℤ) (hs : -2 ≤ s ∧ s ≤ 2) :
    (avizTW s s').2.toInt + 2 * (avizTW s s').1.toInt = s := by
  rcases hs with ⟨h1, h2⟩
  interval_cases s <;> unfold avizTW <;> split_ifs <;> first | rfl | contradiction

private lemma avizTW_no_overflow_int (s s' s'' : ℤ) (h1 : -2 ≤ s ∧ s ≤ 2) (h2 : -2 ≤ s' ∧ s' ≤ 2) :
    (sdAddClamped (avizTW s s').2 (avizTW s' s'').1).toInt =
      (avizTW s s').2.toInt + (avizTW s' s'').1.toInt := by
  rcases h1 with ⟨ha, hb⟩; rcases h2 with ⟨hc, hd⟩
  interval_cases s <;> interval_cases s' <;> simp only [avizTW] <;> split_ifs <;> first | rfl | omega

private lemma sd_sum_bounds (a b : SD) : -2 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ 2 := by
  cases a <;> cases b <;> decide

/-- **Exactness of Avizienis Carry-Free Signed-Digit Addition:**
Whenever the top cell `W - 1` has `a (W - 1) = zero ∧ b (W - 1) = zero`,
`sdVal W (avizAdd a b) = sdVal W a + sdVal W b` in ONE radius-2 parallel step! -/
theorem avizAdd_val {W : ℕ} (hW : 1 ≤ W) (a b : ℕ → SD)
    (htopA : a (W - 1) = .zero) (htopB : b (W - 1) = .zero) :
    sdVal W (avizAdd a b) = sdVal W a + sdVal W b := by
  let s (k : ℕ) : ℤ := (a k).toInt + (b k).toInt
  let sPrev (k : ℕ) : ℤ := if k = 0 then 0 else s (k - 1)
  let tw (k : ℕ) : SD × SD := avizTW (s k) (sPrev k)
  have hpoint : ∀ i : ℕ, (avizAdd a b i).toInt =
      (tw i).2.toInt + if i = 0 then 0 else (tw (i - 1)).1.toInt := by
    intro i
    unfold avizAdd
    dsimp only [tw, sPrev, s]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, add_zero]
      cases (avizTW ((a 0).toInt + (b 0).toInt) 0).2 <;> rfl
    · simp only [hi0, ↓reduceIte]
      exact avizTW_no_overflow_int _ _ _ (sd_sum_bounds (a i) (b i)) (sd_sum_bounds (a (i - 1)) (b (i - 1)))
  have htw : ∀ i : ℕ, (tw i).2.toInt + 2 * (tw i).1.toInt = s i :=
    fun i => avizTW_spec_int (s i) (sPrev i) (sd_sum_bounds (a i) (b i))
  have ht_top : (tw (W - 1)).1 = .zero := by
    dsimp only [tw, s]
    rw [htopA, htopB]
    simp [SD.toInt, avizTW]
  -- Telescoping sum over `range W`
  have htele : ∀ n : ℕ, 1 ≤ n →
      sdVal n (avizAdd a b) + (tw (n - 1)).1.toInt * (2 : ℤ) ^ n = sdVal n a + sdVal n b := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := htw 0
        dsimp only [s] at h0
        simp only [sdVal, Finset.sum_range_one, pow_zero, mul_one, pow_one, Nat.zero_add,
          Nat.sub_self, hpoint 0, ↓reduceIte, add_zero]
        linarith
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1
        simp only [sdVal, Finset.sum_range_succ] at hih ⊢
        rw [hpoint k]
        simp only [hk0, ↓reduceIte, Nat.add_sub_cancel]
        have hk_tw := congrArg (· * (2 : ℤ) ^ k) (htw k)
        dsimp only [s] at hk_tw
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
        rw [hpow]
        linarith
  have hfin := htele W hW
  rw [ht_top] at hfin
  simp only [SD.toInt, zero_mul, add_zero] at hfin
  exact hfin

/-- Shift signed-digit word left by 1 bit (`mul2`: bit `0` becomes `.zero`). -/
def sdShiftL (d : ℕ → SD) (i : ℕ) : SD :=
  if i = 0 then .zero else d (i - 1)

theorem sdVal_shiftL {W : ℕ} (hW : 1 ≤ W) (d : ℕ → SD) (htop : d (W - 1) = .zero) :
    sdVal W (sdShiftL d) = 2 * sdVal W d := by
  have hsplit : ∀ n : ℕ, sdVal (n + 1) (sdShiftL d) = 2 * sdVal n d := by
    intro n
    induction n with
    | zero => simp [sdVal, sdShiftL, SD.toInt]
    | succ k ih =>
      unfold sdVal at ih ⊢
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hsh : sdShiftL d (k + 1) = d k := by simp [sdShiftL]
      rw [hsh]
      have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
      rw [hpow]; ring
  have hW' : W = (W - 1) + 1 := by omega
  conv_lhs => rw [hW', hsplit]
  conv_rhs => rw [hW', sdVal, Finset.sum_range_succ]
  rw [show W - 1 = W - 1 from rfl, htop]
  simp [sdVal, SD.toInt]

/-! ### 2.2 Horner Avizienis Linear-Time Multiplication (`n` Rounds) -/

/-- One Horner round of linear-time signed-digit multiplication:
`acc' = avizAdd (sdShiftL acc) (if yBit then x else 0)`. -/
def hornerMulRound (x : ℕ → SD) (yBit : Bool) (acc : ℕ → SD) : ℕ → SD :=
  avizAdd (sdShiftL acc) (fun i => if yBit then x i else .zero)

/-- Recursive loop for `hornerMul` (explicit arguments for clean induction). -/
def hornerMulGo (xSD : ℕ → SD) (y : ℕ → Bool) : ℕ → (ℕ → SD) → (ℕ → SD)
  | 0, acc => acc
  | k + 1, acc => hornerMulGo xSD y k (hornerMulRound xSD (y k) acc)

/-- `n` rounds of Horner multiplication computing `x * y` from MSB to LSB of `y`. -/
def hornerMul (n : ℕ) (x : ℕ → Bool) (y : ℕ → Bool) : ℕ → SD :=
  let xSD : ℕ → SD := fun i => if i < n then boolToSD (x i) else .zero
  hornerMulGo xSD y n (fun _ => .zero)

/-- **Exactness of Horner Avizienis Multiplication:**
For any `n`-bit numbers `x, y` and workspace `W ≥ 3 * n + 2`, `n` rounds of `hornerMul`
produce `sdVal W (hornerMul n x y) = (natVal n x : ℤ) * (natVal n y : ℤ)`! -/
theorem hornerMul_correct {n W : ℕ} (hW : 3 * n + 2 ≤ W) (x y : ℕ → Bool) :
    sdVal W (hornerMul n x y) = (natVal n x : ℤ) * (natVal n y : ℤ) := by
  let xSD : ℕ → SD := fun i => if i < n then boolToSD (x i) else .zero
  have hx_val : sdVal W xSD = (natVal n x : ℤ) := by
    unfold sdVal natVal
    have hsplit : Finset.range W = Finset.range n ∪ (Finset.Ico n W) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hhi : ∑ i ∈ Finset.Ico n W, (xSD i).toInt * (2 : ℤ) ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_Ico] at hi
      have hnot : ¬ (i < n) := by omega
      simp [xSD, hnot, SD.toInt]
    rw [hhi, add_zero]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [xSD, hi, boolToSD_toInt]
  have hgo : ∀ (k : ℕ) (acc : ℕ → SD), k ≤ n →
      (∀ i, n + 2 * (n - k) + 1 ≤ i → acc i = .zero) →
      sdVal W (hornerMulGo xSD y k acc) =
        (2 : ℤ) ^ k * sdVal W acc + (natVal n x : ℤ) * (natVal k y : ℤ) := by
    intro k
    induction k with
    | zero => intro acc _ _; simp [hornerMulGo, natVal]
    | succ k ih =>
      intro acc hk hsupp
      unfold hornerMulGo
      have hacc_top : acc (W - 1) = .zero := hsupp (W - 1) (by omega)
      have hacc_top2 : acc (W - 2) = .zero := hsupp (W - 2) (by omega)
      have hshift_top : sdShiftL acc (W - 1) = .zero := by
        unfold sdShiftL
        have hne : W - 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, show W - 1 - 1 = W - 2 by omega, hacc_top2]
      have hx_top : (if y k then xSD (W - 1) else .zero) = .zero := by
        have : ¬ (W - 1 < n) := by omega
        simp [xSD, this]
      have hnext_supp : ∀ i, n + 2 * (n - k) + 1 ≤ i → hornerMulRound xSD (y k) acc i = .zero := by
        intro i hi
        unfold hornerMulRound avizAdd
        have hxi : (if y k then xSD i else .zero) = .zero := by
          have : ¬ (i < n) := by omega
          simp [xSD, this]
        have hxi1 : (if y k then xSD (i - 1) else .zero) = .zero := by
          have : ¬ (i - 1 < n) := by omega
          simp [xSD, this]
        have hai : sdShiftL acc i = .zero := by
          unfold sdShiftL; split_ifs with h0
          · rfl
          · exact hsupp (i - 1) (by omega)
        have hai1 : sdShiftL acc (i - 1) = .zero := by
          unfold sdShiftL; split_ifs with h0
          · rfl
          · exact hsupp (i - 1 - 1) (by omega)
        simp [hxi, hxi1, hai, hai1, SD.toInt, avizTW, sdAddClamped]
      rw [ih _ (by omega) hnext_supp]
      have hround_val : sdVal W (hornerMulRound xSD (y k) acc) =
          2 * sdVal W acc + (if y k then (natVal n x : ℤ) else 0) := by
        unfold hornerMulRound
        rw [avizAdd_val (by omega) _ _ hshift_top hx_top, sdVal_shiftL (by omega) acc hacc_top]
        congr 1
        cases y k
        · simp [sdVal, SD.toInt]
        · simpa using hx_val
      rw [hround_val]
      have hnat_succ : (natVal (k + 1) y : ℤ) =
          (natVal k y : ℤ) + if y k then (2 : ℤ) ^ k else 0 := by
        unfold natVal; rw [Finset.sum_range_succ]; push_cast; split_ifs <;> ring
      rw [hnat_succ]
      cases y k <;> simp <;> ring
  unfold hornerMul
  rw [hgo n (fun _ => .zero) (le_refl n) (fun _ _ => rfl)]
  simp [sdVal, SD.toInt]

/-! ### 2.3 Radix-2 SRT Signed-Digit Division & Remainder (`n` Rounds) -/

/-- SRT quotient digit selection from top 3 signed digits `(d_{2n}, d_{2n-1}, d_{2n-2})`:
returns `sign(4 * d_{2n} + 2 * d_{2n-1} + d_{2n-2}) ∈ SD`. -/
def srtSelect (d2 d1 d0 : SD) : SD :=
  let T : ℤ := 4 * d2.toInt + 2 * d1.toInt + d0.toInt
  if 1 ≤ T then .pos
  else if T ≤ -1 then .neg
  else .zero

/-- Fold top two overflow digits `d_{m+2}, d_{m+1}` into `d_m` (preserving value whenever
`|4 * d_{m+2} + 2 * d_{m+1} + d_m| ≤ 1`, which ALWAYS holds when `|R| < 2^m`!). -/
def srtFoldTop (m : ℕ) (d : ℕ → SD) (i : ℕ) : SD :=
  if i = m then
    match 4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt with
    | 1  => .pos
    | -1 => .neg
    | _  => .zero
  else if i = m + 1 ∨ i = m + 2 then .zero
  else d i

private lemma srtFoldTop_aux (a b c : SD) (h : |4 * a.toInt + 2 * b.toInt + c.toInt| ≤ 1) :
    (match 4 * a.toInt + 2 * b.toInt + c.toInt with
     | 1 => SD.pos | -1 => SD.neg | _ => SD.zero).toInt =
      4 * a.toInt + 2 * b.toInt + c.toInt := by
  have h1 : -1 ≤ 4 * a.toInt + 2 * b.toInt + c.toInt ∧ 4 * a.toInt + 2 * b.toInt + c.toInt ≤ 1 :=
    abs_le.mp h
  generalize 4 * a.toInt + 2 * b.toInt + c.toInt = z at h1 ⊢
  rcases h1 with ⟨ha, hb⟩
  interval_cases z <;> rfl

theorem sdVal_srtFoldTop {m W : ℕ} (hW : m + 3 ≤ W) (d : ℕ → SD)
    (hzero : ∀ i, m + 3 ≤ i → d i = .zero)
    (hbound : |sdVal W d| < (2 : ℤ) ^ m) :
    sdVal W (srtFoldTop m d) = sdVal W d ∧
    (∀ i, m + 1 ≤ i → srtFoldTop m d i = .zero) := by
  have hsplit : sdVal W d = sdVal m d +
      (4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt) * (2 : ℤ) ^ m := by
    have h1 : sdVal W d = sdVal (m + 3) d := by
      unfold sdVal
      have hu : Finset.range W = Finset.range (m + 3) ∪ Finset.Ico (m + 3) W := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hz : ∑ i ∈ Finset.Ico (m + 3) W, (d i).toInt * (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_Ico] at hi; rw [hzero i hi.1]; simp [SD.toInt]
      rw [hz, add_zero]
    rw [h1]
    simp only [sdVal, Finset.sum_range_succ, pow_succ]; ring
  have hrem : |sdVal m d| < (2 : ℤ) ^ m := abs_sdVal_lt_two_pow m d
  have htop_le : |4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt| ≤ 1 := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    rw [hsplit] at hbound
    rw [abs_lt] at hrem hbound
    rw [abs_le]
    constructor <;> nlinarith
  have hfold_val : (srtFoldTop m d m).toInt =
      4 * (d (m + 2)).toInt + 2 * (d (m + 1)).toInt + (d m).toInt := by
    unfold srtFoldTop; simp only [↓reduceIte]
    exact srtFoldTop_aux (d (m + 2)) (d (m + 1)) (d m) htop_le
  have hzero' : ∀ i, m + 1 ≤ i → srtFoldTop m d i = .zero := by
    intro i hi
    unfold srtFoldTop
    by_cases him : i = m
    · omega
    · by_cases him12 : i = m + 1 ∨ i = m + 2
      · simp [him, him12]
      · simp [him, him12]; exact hzero i (by omega)
  refine ⟨?_, hzero'⟩
  have hsplit' : sdVal W (srtFoldTop m d) = sdVal m (srtFoldTop m d) +
      (srtFoldTop m d m).toInt * (2 : ℤ) ^ m := by
    have h1 : sdVal W (srtFoldTop m d) = sdVal (m + 1) (srtFoldTop m d) := by
      unfold sdVal
      have hu : Finset.range W = Finset.range (m + 1) ∪ Finset.Ico (m + 1) W := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hz : ∑ i ∈ Finset.Ico (m + 1) W, (srtFoldTop m d i).toInt * (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_Ico] at hi; rw [hzero' i hi.1]; simp [SD.toInt]
      rw [hz, add_zero]
    rw [h1]; simp only [sdVal, Finset.sum_range_succ]
  have hlo : sdVal m (srtFoldTop m d) = sdVal m d := by
    unfold sdVal
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold srtFoldTop
    have h1 : i ≠ m := by omega
    have h2 : ¬ (i = m + 1 ∨ i = m + 2) := by omega
    simp [h1, h2]
  rw [hsplit', hlo, hfold_val, hsplit]

/-- One round of radix-2 SRT signed-digit division on remainder `R` and shifted divisor `Ysh`:
1. Select `q = srtSelect (R (2n)) (R (2n - 1)) (R (2n - 2))`,
2. Compute `R_raw = avizAdd (sdShiftL R) (fun i => match q with | .pos => (Ysh i).negate | .neg => Ysh i | .zero => .zero)`,
3. Fold top digit at `2n`: `R' = srtFoldTop (2 * n) R_raw`. -/
def srtDivStep (n : ℕ) (Ysh : ℕ → SD) (R : ℕ → SD) : SD × (ℕ → SD) :=
  let q := srtSelect (R (2 * n)) (R (2 * n - 1)) (R (2 * n - 2))
  let addend : ℕ → SD := fun i =>
    match q with
    | .pos  => (Ysh i).negate
    | .neg  => Ysh i
    | .zero => .zero
  let R_raw := avizAdd (sdShiftL R) addend
  (q, srtFoldTop (2 * n) R_raw)

/-- **One-Step SRT Invariant (`|R'| < Ysh`, `R' = 2*R - q*Ysh`, top zeros preserved):** -/
theorem srtDivStep_spec {n W : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (Ysh : ℕ → SD) (R : ℕ → SD)
    (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh)
    (hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n))
    (hR_supp : ∀ i, 2 * n + 1 ≤ i → R i = .zero)
    (hR_bound : |sdVal W R| < sdVal W Ysh) :
    let (q, R') := srtDivStep n Ysh R
    sdVal W R' = 2 * sdVal W R - q.toInt * sdVal W Ysh ∧
    |sdVal W R'| < sdVal W Ysh ∧
    (∀ i, 2 * n + 1 ≤ i → R' i = .zero) := by
  dsimp only [srtDivStep]
  set q := srtSelect (R (2 * n)) (R (2 * n - 1)) (R (2 * n - 2))
  set addend : ℕ → SD := fun i =>
    match q with
    | .pos  => (Ysh i).negate
    | .neg  => Ysh i
    | .zero => .zero
  set R_raw := avizAdd (sdShiftL R) addend
  have hR_top : R (W - 1) = .zero := hR_supp (W - 1) (by omega)
  have hshift_top : sdShiftL R (W - 1) = .zero := by
    unfold sdShiftL; simp only [show W - 1 ≠ 0 by omega, ↓reduceIte]
    exact hR_supp (W - 1 - 1) (by omega)
  have hadd_top : addend (W - 1) = .zero := by
    dsimp only [addend]; rw [hY_supp (W - 1) (by omega)]; cases q <;> rfl
  have hadd_val : sdVal W addend = -q.toInt * sdVal W Ysh := by
    cases hq : q
    · simp [addend, hq, SD.toInt, sdVal]
    · simp [addend, hq, SD.toInt, sdVal]
    · simp only [addend, hq, sdVal, SD.negate_toInt, neg_mul, Finset.sum_neg_distrib]
      simp [SD.toInt]
  have hraw_val : sdVal W R_raw = 2 * sdVal W R - q.toInt * sdVal W Ysh := by
    dsimp only [R_raw]
    rw [avizAdd_val (by omega) _ _ hshift_top hadd_top, sdVal_shiftL (by omega) R hR_top, hadd_val]
    ring
  -- Show `|sdVal W R_raw| < sdVal W Ysh` using top 3 digits `T`!
  have hR_split : sdVal W R = sdVal (2 * n - 2) R +
      (4 * (R (2 * n)).toInt + 2 * (R (2 * n - 1)).toInt + (R (2 * n - 2)).toInt) *
        (2 : ℤ) ^ (2 * n - 2) := by
    have h1 : sdVal W R = sdVal (2 * n + 1) R := by
      unfold sdVal
      have hu : Finset.range W = Finset.range (2 * n + 1) ∪ Finset.Ico (2 * n + 1) W := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hz : ∑ i ∈ Finset.Ico (2 * n + 1) W, (R i).toInt * (2 : ℤ) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_Ico] at hi; rw [hR_supp i hi.1]; simp [SD.toInt]
      rw [hz, add_zero]
    rw [h1]
    have hstep : 2 * n + 1 = (2 * n - 2) + 3 := by omega
    rw [hstep]
    simp only [sdVal, Finset.sum_range_succ]
    have h0 : (2 * n - 2) + 1 = 2 * n - 1 := by omega
    have h2 : (2 * n - 2) + 2 = 2 * n := by omega
    rw [h0, h2]
    have hp1 : (2 : ℤ) ^ (2 * n - 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by
      have : (2 : ℤ) ^ ((2 * n - 2) + 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by rw [pow_succ]; ring
      rwa [h0] at this
    have hp2 : (2 : ℤ) ^ (2 * n) = 4 * (2 : ℤ) ^ (2 * n - 2) := by
      have : (2 : ℤ) ^ ((2 * n - 2) + 2) = 4 * (2 : ℤ) ^ (2 * n - 2) := by rw [pow_succ, pow_succ]; ring
      rwa [h2] at this
    rw [hp1, hp2]; ring
  set T : ℤ := 4 * (R (2 * n)).toInt + 2 * (R (2 * n - 1)).toInt + (R (2 * n - 2)).toInt
  have hrem_lt : |sdVal (2 * n - 2) R| < (2 : ℤ) ^ (2 * n - 2) :=
    abs_sdVal_lt_two_pow (2 * n - 2) R
  have hp_rel : (2 : ℤ) ^ (2 * n - 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by
    have h0 : (2 * n - 2) + 1 = 2 * n - 1 := by omega
    have : (2 : ℤ) ^ ((2 * n - 2) + 1) = 2 * (2 : ℤ) ^ (2 * n - 2) := by rw [pow_succ]; ring
    rwa [h0] at this
  have hraw_bound : |sdVal W R_raw| < sdVal W Ysh := by
    rw [hraw_val]
    rw [abs_lt] at hrem_lt hR_bound ⊢
    by_cases hT1 : 1 ≤ T
    · have hq : q = .pos := by dsimp only [q, srtSelect]; simp [T, hT1]
      rw [hq]; simp only [SD.toInt, one_mul]
      have hpos : 0 < sdVal W R := by
        rw [hR_split]
        have : (1 : ℤ) * (2 : ℤ) ^ (2 * n - 2) ≤ T * (2 : ℤ) ^ (2 * n - 2) :=
          mul_le_mul_of_nonneg_right hT1 (by positivity)
        linarith
      constructor <;> linarith
    · by_cases hTm1 : T ≤ -1
      · have hq : q = .neg := by dsimp only [q, srtSelect]; simp [T, hT1, hTm1]
        rw [hq]; simp only [SD.toInt, neg_mul, one_mul, sub_neg_eq_add]
        have hneg : sdVal W R < 0 := by
          rw [hR_split]
          have : T * (2 : ℤ) ^ (2 * n - 2) ≤ (-1 : ℤ) * (2 : ℤ) ^ (2 * n - 2) :=
            mul_le_mul_of_nonneg_right hTm1 (by positivity)
          linarith
        constructor <;> linarith
      · have hT0 : T = 0 := by omega
        have hq : q = .zero := by dsimp only [q, srtSelect]; simp [T, hT1, hTm1]
        rw [hq]; simp only [SD.toInt, zero_mul, sub_zero]
        rw [hR_split, hT0, zero_mul, add_zero]
        constructor <;> linarith
  -- Support of `R_raw`: zero for `i ≥ 2 * n + 3`!
  have hraw_supp : ∀ i, 2 * n + 3 ≤ i → R_raw i = .zero := by
    intro i hi
    dsimp only [R_raw]; unfold avizAdd
    have hsi : sdShiftL R i = .zero := by
      unfold sdShiftL; simp only [show i ≠ 0 by omega, ↓reduceIte]
      exact hR_supp (i - 1) (by omega)
    have hsi1 : sdShiftL R (i - 1) = .zero := by
      unfold sdShiftL; split_ifs with h0
      · rfl
      · exact hR_supp (i - 1 - 1) (by omega)
    have hai : addend i = .zero := by
      dsimp only [addend]; rw [hY_supp i (by omega)]; cases q <;> rfl
    have hai1 : addend (i - 1) = .zero := by
      dsimp only [addend]; rw [hY_supp (i - 1) (by omega)]; cases q <;> rfl
    simp [hsi, hsi1, hai, hai1, SD.toInt, avizTW, sdAddClamped]
  obtain ⟨hfold_eq, hfold_supp⟩ :=
    sdVal_srtFoldTop (by omega : 2 * n + 3 ≤ W) R_raw hraw_supp (lt_trans hraw_bound hY_hi)
  refine ⟨hfold_eq.trans hraw_val, ?_, hfold_supp⟩
  rw [hfold_eq]; exact hraw_bound

/-- Full `n`-round SRT division loop returning `(Q : ℤ, R_final : ℕ → SD)` (with exact
final negative-remainder adjustment). -/
def srtDivLoop (n : ℕ) (Ysh : ℕ → SD) : ℕ → ℤ → (ℕ → SD) → ℤ × (ℕ → SD)
  | 0, Q, R => (Q, R)
  | k + 1, Q, R =>
      let (q, R') := srtDivStep n Ysh R
      srtDivLoop n Ysh k (2 * Q + q.toInt) R'

/-- **Exactness of `n`-Round Radix-2 SRT Division & Remainder:**
Given `x < 2^n`, `1 ≤ y < 2^n`, normalization shift `s_norm < n` with `2^(n-1) ≤ y * 2^s_norm < 2^n`,
`Ysh` encoding `(y * 2^s_norm) * 2^n` and `R₀` encoding `x * 2^s_norm`:
after `n` SRT rounds + 1 conditional sign adjustment, `(Q_adj, R_adj)` gives the **EXACT**
Euclidean quotient `x / y` and remainder `x % y`! -/
theorem srtDiv_exact {n W x y s_norm : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (hx : x < 2 ^ n) (hy_pos : 0 < y) (hs : s_norm < n)
    (hY_lo_nat : 2 ^ (n - 1) ≤ y * 2 ^ s_norm)
    (hY_hi_nat : y * 2 ^ s_norm < 2 ^ n)
    (Ysh R₀ : ℕ → SD)
    (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_val : sdVal W Ysh = ((y * 2 ^ s_norm : ℕ) : ℤ) * (2 : ℤ) ^ n)
    (hR₀_supp : ∀ i, 2 * n + 1 ≤ i → R₀ i = .zero)
    (hR₀_val : sdVal W R₀ = ((x * 2 ^ s_norm : ℕ) : ℤ)) :
    let (Q_raw, R_raw) := srtDivLoop n Ysh n 0 R₀
    let Q_adj : ℤ := if sdVal W R_raw < 0 then Q_raw - 1 else Q_raw
    let R_adj : ℤ := if sdVal W R_raw < 0 then sdVal W R_raw + sdVal W Ysh else sdVal W R_raw
    Q_adj = (x / y : ℕ) ∧ R_adj = ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
  have hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh := by
    rw [hY_val]
    have h1 : (2 : ℤ) ^ (n - 1) ≤ ((y * 2 ^ s_norm : ℕ) : ℤ) := by exact_mod_cast hY_lo_nat
    have h2 : (2 : ℤ) ^ (2 * n - 1) = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n) := by
    rw [hY_val]
    have h1 : ((y * 2 ^ s_norm : ℕ) : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hY_hi_nat
    have h2 : (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h2]; exact mul_lt_mul_of_pos_right h1 (by positivity)
  have hR₀_bound : |sdVal W R₀| < sdVal W Ysh := by
    rw [hR₀_val, abs_of_nonneg (by positivity)]
    have h1 : ((x * 2 ^ s_norm : ℕ) : ℤ) < (2 : ℤ) ^ (2 * n - 1) := by
      have hxs : x * 2 ^ s_norm < 2 ^ n * 2 ^ (n - 1) := by
        have h2s : 2 ^ s_norm ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc x * 2 ^ s_norm < 2 ^ n * 2 ^ s_norm := Nat.mul_lt_mul_of_pos_right hx (by positivity)
          _ ≤ 2 ^ n * 2 ^ (n - 1) := Nat.mul_le_mul_left _ h2s
      have hpow : 2 ^ n * 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow] at hxs
      exact_mod_cast hxs
    linarith
  -- Induction on rounds `k`
  have hloop : ∀ (k : ℕ) (Q : ℤ) (R : ℕ → SD),
      (∀ i, 2 * n + 1 ≤ i → R i = .zero) →
      |sdVal W R| < sdVal W Ysh →
      let (Qf, Rf) := srtDivLoop n Ysh k Q R
      Qf * sdVal W Ysh + sdVal W Rf = (2 : ℤ) ^ k * (Q * sdVal W Ysh + sdVal W R) ∧
      |sdVal W Rf| < sdVal W Ysh := by
    intro k
    induction k with
    | zero => intro Q R _ hB; simp [srtDivLoop, hB]
    | succ k ih =>
      intro Q R hsupp hB
      unfold srtDivLoop
      have hstep := srtDivStep_spec hn hW Ysh R hY_supp hY_lo hY_hi hsupp hB
      rcases hst : srtDivStep n Ysh R with ⟨q, R'⟩
      rw [hst] at hstep
      obtain ⟨hval', hB', hsupp'⟩ := hstep
      have hih := ih (2 * Q + q.toInt) R' hsupp' hB'
      dsimp only at hih ⊢
      refine ⟨?_, hih.2⟩
      rw [hih.1, hval']
      have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := by ring
      rw [hpow]; ring
  have hres := hloop n 0 R₀ hR₀_supp hR₀_bound
  dsimp only
  set res := srtDivLoop n Ysh n 0 R₀
  obtain ⟨heq, hB⟩ := hres
  simp only [zero_mul, zero_add] at heq
  set Q_adj : ℤ := if sdVal W res.2 < 0 then res.1 - 1 else res.1
  set R_adj : ℤ := if sdVal W res.2 < 0 then sdVal W res.2 + sdVal W Ysh else sdVal W res.2
  have hadj_eq : Q_adj * sdVal W Ysh + R_adj = (2 : ℤ) ^ n * sdVal W R₀ := by
    dsimp only [Q_adj, R_adj]
    split_ifs <;> linarith
  have hadj_ge : 0 ≤ R_adj := by
    dsimp only [R_adj]; rw [abs_lt] at hB; split_ifs <;> linarith
  have hadj_lt : R_adj < sdVal W Ysh := by
    dsimp only [R_adj]; rw [abs_lt] at hB; split_ifs <;> linarith
  rw [hY_val, hR₀_val] at hadj_eq
  rw [hY_val] at hadj_lt
  -- Compare with Euclidean division `x = (x / y) * y + x % y` multiplied by `2^(n + s_norm)`!
  have hdivmod : ((x : ℤ)) = ((x / y : ℕ) : ℤ) * (y : ℤ) + ((x % y : ℕ) : ℤ) := by
    have h1 := Nat.div_add_mod x y
    have h2 : (y : ℤ) * ((x / y : ℕ) : ℤ) + ((x % y : ℕ) : ℤ) = (x : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h1]
    linarith
  have hmod_lt : ((x % y : ℕ) : ℤ) < (y : ℤ) := by
    exact_mod_cast Nat.mod_lt x hy_pos
  have hscale_pos : (0 : ℤ) < (2 : ℤ) ^ (n + s_norm) := by positivity
  have hpow_ns : (2 : ℤ) ^ n * ((x * 2 ^ s_norm : ℕ) : ℤ) = (x : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
    push_cast; rw [pow_add]; ring
  have hpow_y : ((y * 2 ^ s_norm : ℕ) : ℤ) * (2 : ℤ) ^ n = (y : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
    push_cast; rw [pow_add]; ring
  rw [hpow_ns, hpow_y] at hadj_eq
  rw [hpow_y] at hadj_lt
  have hQ_eq : Q_adj = ((x / y : ℕ) : ℤ) := by
    have hdiff : (Q_adj - ((x / y : ℕ) : ℤ)) * ((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) =
        ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) - R_adj := by
      have : (x : ℤ) * (2 : ℤ) ^ (n + s_norm) =
          ((x / y : ℕ) : ℤ) * ((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) +
          ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
        rw [hdivmod]; ring
      linarith
    have hpos_den : (0 : ℤ) < (y : ℤ) * (2 : ℤ) ^ (n + s_norm) := by positivity
    have hlt1 : ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) - R_adj <
        (y : ℤ) * (2 : ℤ) ^ (n + s_norm) := by nlinarith
    have hgt1 : -((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) <
        ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) - R_adj := by nlinarith
    rw [← hdiff] at hlt1 hgt1
    have hlt2 : Q_adj - ((x / y : ℕ) : ℤ) < 1 := by nlinarith
    have hgt2 : -1 < Q_adj - ((x / y : ℕ) : ℤ) := by nlinarith
    omega
  refine ⟨hQ_eq, ?_⟩
  rw [hQ_eq] at hadj_eq
  have : (x : ℤ) * (2 : ℤ) ^ (n + s_norm) =
      ((x / y : ℕ) : ℤ) * ((y : ℤ) * (2 : ℤ) ^ (n + s_norm)) +
      ((x % y : ℕ) : ℤ) * (2 : ℤ) ^ (n + s_norm) := by
    rw [hdivmod]; ring
  linarith

/-! ### 2.4 Zero-Latency Bijective Base-2 (`{0, 1, 2}`) Countdown Timer (`2 * N` Ticks) -/

/-- Configuration of a bijective base-2 countdown counter on `ℕ`:
`d i ∈ {0, 1, 2}` (`0` = empty above MSB, `1`/`2` = bijective digits) and borrow flag `b i`. -/
structure BjState where
  d : ℕ → Fin 3
  b : ℕ → Bool

/-- Weighted value of a `BjState` on `range W` (in `ℤ`). -/
def bjVal (W : ℕ) (st : BjState) : ℤ :=
  ∑ i ∈ Finset.range W, (((st.d i).1 : ℤ) - if st.b i then 1 else 0) * (2 : ℤ) ^ i

/-- Structural invariant of a `BjState` on `range W`:
no adjacent borrows, valid bijective prefix (`d i = 0 → d (i+1) = 0 ∧ ¬ b (i+1)`),
borrows only sit on nonzero digits, and top cell `W` is empty. -/
def BjValid (W : ℕ) (st : BjState) : Prop :=
  (∀ i, W ≤ i → st.d i = 0 ∧ st.b i = false) ∧
  (∀ i, st.b i = true → st.b (i + 1) = false) ∧
  (∀ i, st.b i = true → st.d i ≠ 0) ∧
  (∀ i, st.d i = 0 → st.d (i + 1) = 0 ∧ st.b (i + 1) = false)

/-- One radius-1 local CA tick of the bijective countdown:
if `inject = true` (even ticks) and `st.d 0 ≠ 0`, cell `0` starts a borrow; otherwise
every cell with `b i = true` decrements its digit and forwards a borrow only if `d i = 1 ∧ d (i+1) ≠ 0`. -/
def bjTick (inject : Bool) (st : BjState) : BjState where
  d := fun i =>
    let effB : Bool := if i = 0 ∧ inject ∧ st.d 0 ≠ 0 then true else st.b i
    if effB then
      if st.d i = 2 then 1
      else if st.d (i + 1) = 0 then 0
      else 2
    else st.d i
  b := fun i =>
    if i = 0 then false
    else
      let effBPrev : Bool := if i - 1 = 0 ∧ inject ∧ st.d 0 ≠ 0 then true else st.b (i - 1)
      effBPrev && decide (st.d (i - 1) = 1) && decide (st.d i ≠ 0)

/-- **Exactness of One Bijective Countdown Tick:**
- Preserves `BjValid W` (when `st.b 0 = false ∧ st.b 1 = false` on `inject = true`),
- Guarantees `(bjTick inject st).b 0 = false` (and `(bjTick false st).b 1 = false` on odd ticks!),
- Decreases `bjVal W` by `1` when `inject = true ∧ st.d 0 ≠ 0`, and keeps `bjVal W` unchanged otherwise! -/
theorem bjTick_spec {W : ℕ} (st : BjState) (inject : Bool)
    (hV : BjValid W st) (hb0 : inject = true → st.b 0 = false ∧ st.b 1 = false) :
    BjValid W (bjTick inject st) ∧
    (bjTick inject st).b 0 = false ∧
    (inject = false → st.b 0 = false → (bjTick inject st).b 1 = false) ∧
    bjVal W (bjTick inject st) =
      bjVal W st - (if inject ∧ st.d 0 ≠ 0 then 1 else 0) := by
  obtain ⟨htop, hnoAdj, hbnz, hpref⟩ := hV
  let effB (i : ℕ) : Bool := if i = 0 ∧ inject ∧ st.d 0 ≠ 0 then true else st.b i
  have heff_nz : ∀ i, effB i = true → st.d i ≠ 0 := by
    intro i hi
    dsimp only [effB] at hi
    split_ifs at hi with h0
    · rcases h0 with ⟨rfl, _, hnz0⟩; exact hnz0
    · exact hbnz i hi
  have heff_noAdj : ∀ i, effB i = true → effB (i + 1) = false := by
    intro i hi
    dsimp only [effB] at hi ⊢
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
    split_ifs at hi with h0
    · rcases h0 with ⟨rfl, hinj, _⟩; exact (hb0 hinj).2
    · exact hnoAdj i hi
  have heff_top : ∀ i, W ≤ i → effB i = false := by
    intro i hi
    dsimp only [effB]
    split_ifs with h0
    · rcases h0 with ⟨rfl, _, hnz0⟩; exact absurd (htop 0 hi).1 hnz0
    · exact (htop i hi).2
  have hvalid' : BjValid W (bjTick inject st) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- top zero
      intro i hi
      obtain ⟨hd, hb⟩ := htop i hi
      refine ⟨?_, ?_⟩
      · unfold bjTick; dsimp only
        have he : effB i = false := heff_top i hi
        change (if effB i then _ else st.d i) = 0
        rw [he]; simpa using hd
      · unfold bjTick; dsimp only
        by_cases h0 : i = 0
        · simp [h0]
        · simp [h0, hd]
    · -- no adjacent borrows
      intro i hi
      unfold bjTick at hi ⊢; dsimp only at hi ⊢
      by_cases h0 : i = 0
      · simp [h0] at hi
      · simp only [h0, ↓reduceIte] at hi
        have hne : i + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        have hePrev : effB (i - 1) = true := by
          change (effB (i - 1) && decide (st.d (i - 1) = 1) && decide (st.d i ≠ 0)) = true at hi
          simp only [Bool.and_eq_true] at hi; exact hi.1.1
        have heCur : effB i = false := by
          have := heff_noAdj (i - 1) hePrev
          rwa [show i - 1 + 1 = i by omega] at this
        change (effB i && decide (st.d i = 1) && decide (st.d (i + 1) ≠ 0)) = false
        simp [heCur]
    · -- borrows only on nonzero digits
      intro i hi
      unfold bjTick at hi ⊢; dsimp only at hi ⊢
      by_cases h0 : i = 0
      · simp [h0] at hi
      · simp only [h0, ↓reduceIte] at hi
        change (effB (i - 1) && decide (st.d (i - 1) = 1) && decide (st.d i ≠ 0)) = true at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        have heCur : effB i = false := by
          have := heff_noAdj (i - 1) hi.1.1
          rwa [show i - 1 + 1 = i by omega] at this
        change (if effB i then _ else st.d i) ≠ 0
        rw [heCur]; exact hi.2
    · -- proper bijective prefix
      intro i hi
      unfold bjTick at hi ⊢; dsimp only at hi ⊢
      change (if effB i then
        if st.d i = 2 then 1 else if st.d (i + 1) = 0 then 0 else 2
        else st.d i) = 0 at hi
      have hdi1 : st.d (i + 1) = 0 := by
        split_ifs at hi with h1 h2 h3
        · cases hi
        · exact h3
        · cases hi
        · exact (hpref i hi).1
      have hbi1 : effB (i + 1) = false := by
        dsimp only [effB]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
        by_contra hc
        have htr : st.b (i + 1) = true := by cases h : st.b (i + 1) <;> simp_all
        exact hbnz (i + 1) htr hdi1
      refine ⟨?_, ?_⟩
      · change (if effB (i + 1) then _ else st.d (i + 1)) = 0
        rw [hbi1]; simpa using hdi1
      · have hne : i + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        simp [hdi1]
  refine ⟨hvalid', rfl, ?_, ?_⟩
  · intro hinf hb0'
    unfold bjTick; simp [hinf, hb0']
  · -- Weighted value identity via telescoping sum!
    have hcell : ∀ i : ℕ,
        (((bjTick inject st).d i).1 : ℤ) -
          2 * (if (bjTick inject st).b (i + 1) then (1 : ℤ) else 0) =
        ((st.d i).1 : ℤ) - (if effB i then (1 : ℤ) else 0) := by
      intro i
      unfold bjTick; dsimp only
      have hne : i + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      change ((if effB i then
          if st.d i = 2 then (1 : Fin 3) else if st.d (i + 1) = 0 then 0 else 2
        else st.d i).1 : ℤ) -
        2 * (if (effB i && decide (st.d i = 1) && decide (st.d (i + 1) ≠ 0)) then (1 : ℤ) else 0) =
        ((st.d i).1 : ℤ) - (if effB i then (1 : ℤ) else 0)
      cases he : effB i
      · simp
      · have hnz := heff_nz i he
        rcases hd : st.d i with ⟨v, hv⟩
        interval_cases v
        · exact absurd (Fin.ext (by simp [hd])) hnz
        · by_cases hnext : st.d (i + 1) = 0
          · simp [hnext]
          · simp [hnext]
        · simp
    have hsum : ∀ n : ℕ,
        bjVal n (bjTick inject st) -
          (if (bjTick inject st).b n then (1 : ℤ) else 0) * (2 : ℤ) ^ n =
        ∑ i ∈ Finset.range n, (((st.d i).1 : ℤ) - if effB i then 1 else 0) * (2 : ℤ) ^ i := by
      intro n
      induction n with
      | zero => simp [bjVal, bjTick]
      | succ k ih =>
        unfold bjVal at ih ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hc := congrArg (· * (2 : ℤ) ^ k) (hcell k)
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
        rw [hpow]; linarith
    have htop_b : (bjTick inject st).b W = false := (hvalid'.1 W (le_refl W)).2
    have hfinal := hsum W
    rw [htop_b] at hfinal
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero] at hfinal
    rw [hfinal]
    -- Compare `∑ (d i - effB i) * 2^i` with `bjVal W st - (if inject ∧ st.d 0 ≠ 0 then 1 else 0)`
    by_cases hW0 : W = 0
    · subst hW0
      have hd0 : st.d 0 = 0 := (htop 0 (le_refl 0)).1
      simp [bjVal, hd0]
    · have h0_mem : (0 : ℕ) ∈ Finset.range W := Finset.mem_range.mpr (by omega)
      have hdiff : (∑ i ∈ Finset.range W, (((st.d i).1 : ℤ) - if effB i then 1 else 0) * (2 : ℤ) ^ i) -
          bjVal W st = -(if inject ∧ st.d 0 ≠ 0 then (1 : ℤ) else 0) := by
        unfold bjVal
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 0]
        · simp only [pow_zero, mul_one, effB, true_and]
          by_cases hinj : inject = true ∧ st.d 0 ≠ 0
          · have hb0' : st.b 0 = false := (hb0 hinj.1).1
            simp [hinj, hb0']
          · simp [hinj]
        · intro i _ hi0
          simp [effB, hi0]
        · intro h; exact absurd h0_mem h
      linarith

/-- Two-tick countdown step (one even tick with `inject = true` followed by one odd tick
with `inject = false`). Decrements `bjVal W` by `1` whenever `st.d 0 ≠ 0`, and preserves
`b 0 = false ∧ b 1 = false`! -/
def bjDoubleTick (st : BjState) : BjState :=
  bjTick false (bjTick true st)

/-- **Exact `2 * N`-Tick Zero-Latency Bijective Countdown:**
Starting from a valid `BjState` with `b 0 = false ∧ b 1 = false` and `bjVal W st = N`:
1. For every `k < N`, after `k` double-ticks (`2 * k` CA ticks), `st_k.d 0 ≠ 0` and `bjVal W st_k = N - k`.
2. After `N` double-ticks (`2 * N` CA ticks), `st_N.d 0 = 0` and `bjVal W st_N = 0`! -/
theorem bjDoubleTick_exact {W N : ℕ} (st : BjState)
    (hV : BjValid W st) (hb0 : st.b 0 = false) (hb1 : st.b 1 = false)
    (hval : bjVal W st = (N : ℤ)) :
    (∀ k ≤ N,
      let stk := bjDoubleTick^[k] st
      BjValid W stk ∧ stk.b 0 = false ∧ stk.b 1 = false ∧
      bjVal W stk = ((N - k : ℕ) : ℤ) ∧
      (k < N → stk.d 0 ≠ 0)) ∧
    (bjDoubleTick^[N] st).d 0 = 0 := by
  have hzero_iff : ∀ s : BjState, BjValid W s → s.d 0 = 0 → bjVal W s = 0 := by
    intro s hs hd0
    have hall : ∀ i, s.d i = 0 ∧ s.b i = false := by
      intro i
      induction i with
      | zero =>
        refine ⟨hd0, ?_⟩
        by_contra hb
        have htr : s.b 0 = true := by cases h : s.b 0 <;> simp_all
        exact hs.2.2.1 0 htr hd0
      | succ k ih => exact hs.2.2.2 k ih.1
    unfold bjVal
    apply Finset.sum_eq_zero
    intro i _
    rw [(hall i).1, (hall i).2]; simp
  have hmain : ∀ k ≤ N,
      let stk := bjDoubleTick^[k] st
      BjValid W stk ∧ stk.b 0 = false ∧ stk.b 1 = false ∧
      bjVal W stk = ((N - k : ℕ) : ℤ) ∧
      (k < N → stk.d 0 ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hV, hb0, hb1, by simpa using hval, fun hlt h0 => ?_⟩
      have := hzero_iff st hV h0; omega
    | succ k ih =>
      intro hk
      obtain ⟨hVk, hb0k, hb1k, hvalk, hne0⟩ := ih (by omega)
      have hd0_ne : (bjDoubleTick^[k] st).d 0 ≠ 0 := hne0 (by omega)
      rw [Function.iterate_succ_apply']
      unfold bjDoubleTick
      obtain ⟨hV1, hb01, _, hval1⟩ := bjTick_spec (bjDoubleTick^[k] st) true hVk (fun _ => ⟨hb0k, hb1k⟩)
      obtain ⟨hV2, hb02, hb12, hval2⟩ := bjTick_spec (bjTick true (bjDoubleTick^[k] st)) false hV1 (fun h => by cases h)
      have hval_eq : bjVal W (bjTick false (bjTick true (bjDoubleTick^[k] st))) = ((N - (k + 1) : ℕ) : ℤ) := by
        simp only [hd0_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Bool.false_eq_true,
          false_and, sub_zero] at hval1 hval2
        omega
      refine ⟨hV2, hb02, hb12 rfl hb01, hval_eq, fun hlt h0 => ?_⟩
      have := hzero_iff _ hV2 h0; omega
  refine ⟨hmain, ?_⟩
  obtain ⟨hVN, _, _, hvalN, _⟩ := hmain N (le_refl N)
  simp only [Nat.sub_self, Nat.cast_zero] at hvalN
  by_contra hd0
  -- If `d 0 ≠ 0` in a valid `BjState`, `bjVal W ≥ 1`!
  have hge1 : ∀ s : BjState, BjValid W s → s.b 0 = false → s.d 0 ≠ 0 → 1 ≤ bjVal W s := by
    intro s hs hsb0 hsd0
    have hnonneg : ∀ i, i < W →
        0 ≤ (((s.d i).1 : ℤ) - if s.b i then 1 else 0) := by
      intro i _
      by_cases hbi : s.b i = true
      · have hnz := hs.2.2.1 i hbi
        have h1 : 1 ≤ (s.d i).1 := by
          rcases h : s.d i with ⟨v, hv⟩
          interval_cases v
          · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hnz
          · omega
          · omega
        simp [hbi]; omega
      · simp [hbi]
    have hWpos : 0 < W := by
      by_contra hW0
      have h0 : W = 0 := by omega
      subst h0; exact hsd0 (hs.1 0 (le_refl 0)).1
    have h0_mem : (0 : ℕ) ∈ Finset.range W := Finset.mem_range.mpr hWpos
    have hsplit : bjVal W s = (((s.d 0).1 : ℤ) - if s.b 0 then 1 else 0) * (2 : ℤ) ^ 0 +
        ∑ i ∈ (Finset.range W).erase 0, (((s.d i).1 : ℤ) - if s.b i then 1 else 0) * (2 : ℤ) ^ i := by
      unfold bjVal; exact (Finset.add_sum_erase _ _ h0_mem).symm
    have hrest : 0 ≤ ∑ i ∈ (Finset.range W).erase 0,
        (((s.d i).1 : ℤ) - if s.b i then 1 else 0) * (2 : ℤ) ^ i :=
      Finset.sum_nonneg fun i hi => mul_nonneg
        (hnonneg i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))) (by positivity)
    have hfirst : 1 ≤ ((s.d 0).1 : ℤ) := by
      rcases h : s.d 0 with ⟨v, hv⟩
      interval_cases v
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hsd0
      · omega
      · omega
    rw [hsplit, hsb0]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, pow_zero, mul_one]
    linarith
  have := hge1 _ hVN (hmain N (le_refl N)).2.1 hd0
  omega

end Gacs.Sec09.Interpreter
