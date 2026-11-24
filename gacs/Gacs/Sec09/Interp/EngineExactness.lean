import Gacs.Sec09.Interp.Engines

/-!
# Theorem 9.2 infrastructure, part 3: exactness of the CA engines

The mirror lemma, sweep arithmetic (`addBin`, `subBin`, `sdToBin`, `binToBj`), exactness of
`BjShift` in all modes (`bjShift_exact`), and the `Pipe8` instantiations for multiplication and
division (`pipe8Mul_exact`, `pipe8Div_exact`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleInterpreter.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09.Interpreter

open Gacs
open Gacs.Sec04

/-! ### 3.7 Mirror Lemma, Sweep Arithmetic (`addBin`, `subBin`, `sdToBin`, `binToBj`), `BjShift` Exactness, and `Pipe8` Instantiations -/

/-- Left-right mirror of any radius-1 synchronous transition function. -/
def mirrorStep {α : Type*} (step : Option α → α → Option α → α) :
    Option α → α → Option α → α :=
  fun L C R => step R C L

/-- Reversing `Fin W` conjugates `syncRun step` into `syncRun (mirrorStep step)`. -/
theorem syncRun_mirror {α : Type*} (step : Option α → α → Option α → α)
    {W : ℕ} (init : Fin W → α) :
    ∀ (t : ℕ) (i : Fin W),
      syncRun (mirrorStep step) (fun j => init ⟨W - 1 - j.1, by omega⟩) t i =
        syncRun step init t ⟨W - 1 - i.1, by omega⟩ := by
  intro t
  induction t with
  | zero => intro i; simp [syncRun]
  | succ t ih =>
    intro i
    rw [syncRun_succ, syncRun_succ]
    generalize hcur : syncRun (mirrorStep step) (fun j : Fin W => init ⟨W - 1 - j.1, by have := j.isLt; omega⟩) t = cur at ih ⊢
    unfold syncStep mirrorStep
    have hL : (if h : 0 < i.1 then some (cur ⟨i.1 - 1, by have := i.isLt; omega⟩) else none) =
        (if h : W - 1 - i.1 + 1 < W then some (syncRun step init t ⟨W - 1 - i.1 + 1, h⟩) else none) := by
      by_cases hi0 : 0 < i.1
      · have hR : W - 1 - i.1 + 1 < W := by omega
        simp only [hi0, hR, dite_true]
        rw [ih ⟨i.1 - 1, by have := i.isLt; omega⟩]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · have hR : ¬ (W - 1 - i.1 + 1 < W) := by omega
        simp [hi0, hR]
    have hR : (if h : i.1 + 1 < W then some (cur ⟨i.1 + 1, h⟩) else none) =
        (if h : 0 < W - 1 - i.1 then some (syncRun step init t ⟨W - 1 - i.1 - 1, by omega⟩) else none) := by
      by_cases hiR : i.1 + 1 < W
      · have hL' : 0 < W - 1 - i.1 := by omega
        simp only [hiR, hL', dite_true]
        rw [ih ⟨i.1 + 1, hiR⟩]
        rfl
      · have hL' : ¬ (0 < W - 1 - i.1) := by omega
        simp [hiR, hL']
    dsimp only
    rw [hL, hR, ih i]

/-- Mirror conveyor (`mirrorStep convStep`) right-aligns any segment `[p, p + len)` to `[W - len, W)`! -/
theorem conveyorR_done {W : ℕ} (src : Fin W → Bool) (p len : ℕ) (hpl : p + len ≤ W)
    {t : ℕ} (ht : W - p ≤ t) (i : Fin W) :
    let revSrc : Fin W → Bool := fun k => src ⟨W - 1 - k.1, by have := k.isLt; omega⟩
    let mInit : Fin W → ConvCell := fun j =>
      convInit revSrc (W - (p + len)) len ⟨W - 1 - j.1, by have := j.isLt; omega⟩
    (syncRun (mirrorStep convStep) mInit t i).dst =
      (if h : W - len ≤ i.1 then src ⟨p + (i.1 - (W - len)), by have := i.isLt; omega⟩ else false) ∧
    (syncRun (mirrorStep convStep) mInit t i).filled = decide (W - len ≤ i.1) := by
  intro revSrc mInit
  have hmir := syncRun_mirror convStep (convInit revSrc (W - (p + len)) len) t i
  change (syncRun (mirrorStep convStep) mInit t i) = _ at hmir
  rw [hmir]
  have hpl' : W - (p + len) + len ≤ W := by omega
  have ht' : W - (p + len) + len ≤ t := by omega
  have hd := conveyor_done revSrc (W - (p + len)) len hpl' ht' ⟨W - 1 - i.1, by have := i.isLt; omega⟩
  have hiff : (W - 1 - i.1 < len) ↔ (W - len ≤ i.1) := by omega
  refine ⟨?_, ?_⟩
  · rw [hd.2]
    by_cases h : W - len ≤ i.1
    · have h' : W - 1 - i.1 < len := hiff.mpr h
      simp only [h, h', dite_true, revSrc]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · have h' : ¬ (W - 1 - i.1 < len) := fun hc => h (hiff.mp hc)
      simp only [h, h', dite_false]
  · rw [hd.1]; simp [hiff]

/-! #### Generic Telescoping Lemma for `sweepCarryR` / `sweepFoldR` Arithmetic -/

/-- Generic positional-base-2 telescoping lemma for ANY rightward sweep `sweepFoldR step c0 regs`. -/
theorem sweepFoldR_telescope {R C : Type*} (step : R → C → R × C)
    (phi outVal : R → ℤ) (psi : C → ℤ)
    (hcell : ∀ r c, outVal (step r c).1 - 2 * psi (step r c).2 = phi r - psi c)
    {W : ℕ} (c0 : C) (regs : Fin W → R) :
    ∀ k ≤ W,
      (∑ i ∈ Finset.range k,
          (if h : i < W then outVal ((sweepFoldR step c0 regs).1 ⟨i, h⟩) else 0) * (2 : ℤ) ^ i) -
        (2 : ℤ) ^ k * psi (sweepCarryR step c0 regs k) =
      (∑ i ∈ Finset.range k,
          (if h : i < W then phi (regs ⟨i, h⟩) else 0) * (2 : ℤ) ^ i) - psi c0 := by
  intro k hk
  induction k with
  | zero => simp [sweepCarryR]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : k < W := by omega
    have hcarry_succ : sweepCarryR step c0 regs (k + 1) =
        (step (regs ⟨k, hlt⟩) (sweepCarryR step c0 regs k)).2 := by
      rw [sweepCarryR]; simp only [hlt, dite_true]
    have hfold_k : (sweepFoldR step c0 regs).1 ⟨k, hlt⟩ =
        (step (regs ⟨k, hlt⟩) (sweepCarryR step c0 regs k)).1 := rfl
    have hc := congrArg (· * (2 : ℤ) ^ k) (hcell (regs ⟨k, hlt⟩) (sweepCarryR step c0 regs k))
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have ih' := ih (by omega)
    simp only [hlt, dite_true, hcarry_succ, hfold_k] at ih' ⊢
    rw [hpow]; linarith

/-- One-cell ripple-carry binary addition step (`(a, b) + cin → (sumBit, cout)`). -/
def addBinStep (ab : Bool × Bool) (cin : Bool) : Bool × Bool :=
  let s : ℕ := (if ab.1 then 1 else 0) + (if ab.2 then 1 else 0) + (if cin then 1 else 0)
  (decide (s % 2 = 1), decide (2 ≤ s))

/-- Exact positional value of ripple-carry addition (`sweepFoldR addBinStep false`). -/
theorem addBin_val {W : ℕ} (a b : Fin W → Bool) :
    let res := sweepFoldR (fun (p : Bool × Bool) (c : Bool) =>
      let (s, c') := addBinStep p c; ((s, false), c')) false (fun i => (a i, b i))
    natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩).1 else false) +
      (if res.2 then 2 ^ W else 0) =
    natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) +
    natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) := by
  intro res
  have htel := sweepFoldR_telescope
    (fun (p : Bool × Bool) (c : Bool) => let (s, c') := addBinStep p c; ((s, false), c'))
    (fun p => (if p.1 then (1 : ℤ) else 0) + (if p.2 then 1 else 0))
    (fun p => if p.1 then (1 : ℤ) else 0)
    (fun c => if c then -(1 : ℤ) else 0)
    (fun p c => by rcases p with ⟨x, y⟩; cases x <;> cases y <;> cases c <;> rfl)
    false (fun i => (a i, b i)) W (le_refl W)
  have hnat : ∀ (f : Fin W → Bool),
      ((natVal W (fun i => if h : i < W then f ⟨i, h⟩ else false) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range W, (if h : i < W then if f ⟨i, h⟩ then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    intro f
    unfold natVal
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]
    cases f ⟨i, hlt⟩ <;> simp
  have h1 := hnat (fun i => (res.1 i).1)
  have h2 := hnat a
  have h3 := hnat b
  have hsum_add : (∑ i ∈ Finset.range W,
      (if h : i < W then (if a ⟨i, h⟩ then (1 : ℤ) else 0) + (if b ⟨i, h⟩ then 1 else 0) else 0) * (2 : ℤ) ^ i) =
      ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) : ℕ) : ℤ) +
      ((natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
    rw [h2, h3, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; ring
  have hcarry_eq : sweepCarryR (fun (p : Bool × Bool) (c : Bool) =>
      let (s, c') := addBinStep p c; ((s, false), c')) false (fun i => (a i, b i)) W = res.2 := rfl
  rw [← h1, hsum_add, hcarry_eq] at htel
  have hz : ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩).1 else false) +
      (if res.2 then 2 ^ W else 0) : ℕ) : ℤ) =
      ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) +
        natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
    push_cast
    cases hres2 : res.2 <;> simp [hres2] at htel ⊢ <;> linarith
  exact_mod_cast hz

/-- One-cell ripple-borrow binary subtraction step (`a - b - bin → (diffBit, bout)`). -/
def subBinStep (ab : Bool × Bool) (bin : Bool) : Bool × Bool :=
  let v : ℤ := (if ab.1 then 1 else 0) - (if ab.2 then 1 else 0) - (if bin then 1 else 0)
  (decide (v % 2 ≠ 0), decide (v < 0))

/-- Exact positional value of ripple-borrow subtraction (`sweepFoldR subBinStep false`).
Notice: `res.2 = true ↔ natVal W a < natVal W b`! -/
theorem subBin_val {W : ℕ} (a b : Fin W → Bool) :
    let res := sweepFoldR (fun (p : Bool × Bool) (c : Bool) =>
      let (d, c') := subBinStep p c; ((d, false), c')) false (fun i => (a i, b i))
    ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩).1 else false) : ℕ) : ℤ) -
      (if res.2 then (2 : ℤ) ^ W else 0) =
    ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) : ℕ) : ℤ) -
    ((natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
  intro res
  have htel := sweepFoldR_telescope
    (fun (p : Bool × Bool) (c : Bool) => let (d, c') := subBinStep p c; ((d, false), c'))
    (fun p => (if p.1 then (1 : ℤ) else 0) - (if p.2 then 1 else 0))
    (fun p => if p.1 then (1 : ℤ) else 0)
    (fun c => if c then (1 : ℤ) else 0)
    (fun p c => by rcases p with ⟨x, y⟩; cases x <;> cases y <;> cases c <;> rfl)
    false (fun i => (a i, b i)) W (le_refl W)
  have hnat : ∀ (f : Fin W → Bool),
      ((natVal W (fun i => if h : i < W then f ⟨i, h⟩ else false) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range W, (if h : i < W then if f ⟨i, h⟩ then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    intro f; unfold natVal; push_cast
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; cases f ⟨i, hlt⟩ <;> simp
  have hsum_sub : (∑ i ∈ Finset.range W,
      (if h : i < W then (if a ⟨i, h⟩ then (1 : ℤ) else 0) - (if b ⟨i, h⟩ then 1 else 0) else 0) * (2 : ℤ) ^ i) =
      ((natVal W (fun i => if h : i < W then a ⟨i, h⟩ else false) : ℕ) : ℤ) -
      ((natVal W (fun i => if h : i < W then b ⟨i, h⟩ else false) : ℕ) : ℤ) := by
    rw [hnat a, hnat b, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; ring
  have hcarry_eq : sweepCarryR (fun (p : Bool × Bool) (c : Bool) =>
      let (d, c') := subBinStep p c; ((d, false), c')) false (fun i => (a i, b i)) W = res.2 := rfl
  rw [← hnat (fun i => (res.1 i).1), hsum_sub, hcarry_eq] at htel
  cases hres2 : res.2 <;> simp [hres2] at htel ⊢ <;> linarith

/-- One-cell signed-digit `SD` → unsigned binary step (`d - bin → (bit, bout)`). -/
def sdToBinStep (d : SD) (bin : Bool) : Bool × Bool :=
  let v : ℤ := d.toInt - (if bin then 1 else 0)
  (decide (v % 2 ≠ 0), decide (v < 0))

/-- Exact conversion from signed-digit array `d : Fin W → SD` to binary + sign borrow flag
via ONE rightward sweep (`sweepFoldR`). -/
theorem sdToBin_val {W : ℕ} (d : Fin W → SD) :
    let res := sweepFoldR (fun (x : SD) (c : Bool) =>
      let (b, c') := sdToBinStep x c; (if b then SD.pos else SD.zero, c')) false d
    ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩ == SD.pos) else false) : ℕ) : ℤ) -
      (if res.2 then (2 : ℤ) ^ W else 0) =
    sdVal W (fun i => if h : i < W then d ⟨i, h⟩ else .zero) := by
  intro res
  have htel := sweepFoldR_telescope
    (fun (x : SD) (c : Bool) => let (b, c') := sdToBinStep x c; (if b then SD.pos else SD.zero, c'))
    (fun x => x.toInt)
    (fun x => if x == SD.pos then (1 : ℤ) else 0)
    (fun c => if c then (1 : ℤ) else 0)
    (fun x c => by cases x <;> cases c <;> rfl)
    false d W (le_refl W)
  have hL : ((natVal W (fun i => if h : i < W then (res.1 ⟨i, h⟩ == SD.pos) else false) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range W, (if h : i < W then if res.1 ⟨i, h⟩ == SD.pos then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    unfold natVal; push_cast
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; cases res.1 ⟨i, hlt⟩ <;> simp
  have hR : sdVal W (fun i => if h : i < W then d ⟨i, h⟩ else .zero) =
      ∑ i ∈ Finset.range W, (if h : i < W then (d ⟨i, h⟩).toInt else 0) * (2 : ℤ) ^ i := by
    unfold sdVal
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]
  have hcarry_eq : sweepCarryR (fun (x : SD) (c : Bool) =>
      let (b, c') := sdToBinStep x c; (if b then SD.pos else SD.zero, c')) false d W = res.2 := rfl
  rw [← hL, ← hR, hcarry_eq] at htel
  cases hres2 : res.2 <;> simp [hres2] at htel ⊢ <;> linarith

/-- Step 1 of `binToBj` (leftward sweep `sweepFoldL`): computes `hasAbove[i] = ∃ j > i, bits[j]`. -/
def hasAboveStep (bit : Bool × Bool) (seenOne : Bool) : (Bool × Bool) × Bool :=
  ((bit.1, seenOne), seenOne || bit.1)

/-- Step 2 of `binToBj` (rightward sweep `sweepFoldR`): converts `(bit, hasAbove)` to bijective
base-2 digit `d ∈ {0, 1, 2}` and borrow `bor'`. -/
def binToBjStep (ba : Bool × Bool) (bor : Bool) : Fin 3 × Bool :=
  let v : ℤ := (if ba.1 then 1 else 0) - (if bor then 1 else 0)
  if !ba.2 && v == 0 then (0, false)
  else if v == 1 then (1, false)
  else if v == 0 then (2, true)
  else (1, true)

/-- Exactness of the 2-sweep binary-to-bijective base-2 converter (`sweepL` + `sweepR`, `4 * W` ticks):
produces a valid `BjState` with `BjValid W st`, `st.b = all false`, and `bjVal W st = natVal W bits`! -/
theorem binToBj_spec {W : ℕ} (bits : Fin W → Bool) :
    let step1 := (sweepFoldL hasAboveStep false (fun i => (bits i, false))).1
    let step2 := (sweepFoldR (fun (r : Bool × Bool × Fin 3) (c : Bool) =>
      let (d', c') := binToBjStep (r.1, r.2.1) c; ((r.1, r.2.1, d'), c'))
      false (fun i => (bits i, (step1 i).2, (0 : Fin 3)))).1
    let st : BjState := ⟨fun i => if h : i < W then (step2 ⟨i, h⟩).2.2 else 0, fun _ => false⟩
    BjValid W st ∧ st.b 0 = false ∧ st.b 1 = false ∧
    bjVal W st = ((natVal W (fun i => if h : i < W then bits ⟨i, h⟩ else false) : ℕ) : ℤ) := by
  intro step1 step2 st
  -- Characterize `sweepCarryL hasAboveStep` (true iff some bit at index `≥ W - k` is true)
  have hcarryL : ∀ k ≤ W,
      sweepCarryL hasAboveStep false (fun i => (bits i, false)) k = true ↔
        ∃ j : Fin W, W - k ≤ j.1 ∧ bits j = true := by
    intro k hk
    induction k with
    | zero =>
      simp only [sweepCarryL, Nat.sub_zero, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj; have := j.isLt; omega
    | succ k ih =>
      rw [sweepCarryL]
      have hlt : W - 1 - k < W := by omega
      simp only [hlt, dite_true, hasAboveStep, Bool.or_eq_true, ih (by omega)]
      constructor
      · rintro (⟨j, hj, hb⟩ | hb)
        · exact ⟨j, by omega, hb⟩
        · exact ⟨⟨W - 1 - k, hlt⟩, by dsimp only; omega, hb⟩
      · rintro ⟨j, hj, hb⟩
        by_cases hge : W - k ≤ j.1
        · exact Or.inl ⟨j, hge, hb⟩
        · right
          have hjeq : j = ⟨W - 1 - k, hlt⟩ := Fin.ext (by dsimp only; omega)
          rwa [← hjeq]
  have habove : ∀ i : Fin W, (step1 i).2 = true ↔ ∃ j : Fin W, i.1 < j.1 ∧ bits j = true := by
    intro i
    change sweepCarryL hasAboveStep false (fun k => (bits k, false)) (W - 1 - i.1) = true ↔ _
    rw [hcarryL (W - 1 - i.1) (by omega)]
    constructor <;> rintro ⟨j, hj, hb⟩ <;> exact ⟨j, by omega, hb⟩
  -- Characterize `sweepCarryR binToBjStep`: borrow `= true` implies some bit at index `≥ k` is true!
  let f2 := fun (r : Bool × Bool × Fin 3) (c : Bool) =>
    let (d', c') := binToBjStep (r.1, r.2.1) c; ((r.1, r.2.1, d'), c')
  let r2 : Fin W → Bool × Bool × Fin 3 := fun i => (bits i, (step1 i).2, 0)
  have hbor_imp : ∀ k ≤ W,
      sweepCarryR f2 false r2 k = true → ∃ j : Fin W, k ≤ j.1 ∧ bits j = true := by
    intro k hk
    induction k with
    | zero => simp [sweepCarryR]
    | succ k ih =>
      rw [sweepCarryR]
      have hlt : k < W := by omega
      simp only [hlt, dite_true]
      intro htrue
      by_cases hab : (step1 ⟨k, hlt⟩).2 = true
      · obtain ⟨j, hj, hbj⟩ := (habove ⟨k, hlt⟩).mp hab
        dsimp only at hj
        exact ⟨j, by omega, hbj⟩
      · have habF : (step1 ⟨k, hlt⟩).2 = false := by
          cases h : (step1 ⟨k, hlt⟩).2 <;> simp_all
        cases hck : sweepCarryR f2 false r2 k
        · rw [hck] at htrue
          cases hbk : bits ⟨k, hlt⟩ <;> simp [f2, r2, binToBjStep, habF, hbk] at htrue
        · rw [hck] at htrue
          cases hbk : bits ⟨k, hlt⟩
          · obtain ⟨j, hj, hbj⟩ := ih (by omega) hck
            have hjne : j.1 ≠ k := by
              intro heq
              have : j = ⟨k, hlt⟩ := Fin.ext heq
              rw [this, hbk] at hbj; cases hbj
            exact ⟨j, by omega, hbj⟩
          · simp [f2, r2, binToBjStep, habF, hbk] at htrue
  -- At `k = W`, borrow MUST be `false`!
  have hborW : sweepCarryR f2 false r2 W = false := by
    cases h : sweepCarryR f2 false r2 W
    · rfl
    · exfalso; obtain ⟨j, hj, _⟩ := hbor_imp W (le_refl W) h; omega
  -- If `step2 i` has `d = 0`, then `above i = false` and `carry (i+1) = false`, so all `j > i` have `d = 0`!
  have hd_zero_imp : ∀ i : Fin W, (step2 i).2.2 = 0 →
      (step1 i).2 = false ∧ sweepCarryR f2 false r2 (i.1 + 1) = false := by
    intro i hd0
    change (binToBjStep (bits i, (step1 i).2) (sweepCarryR f2 false r2 i.1)).1 = 0 at hd0
    have hnext : sweepCarryR f2 false r2 (i.1 + 1) =
        (binToBjStep (bits i, (step1 i).2) (sweepCarryR f2 false r2 i.1)).2 := by
      rw [sweepCarryR]; simp [i.isLt, f2, r2]
    rw [hnext]
    cases h1 : bits i <;> cases h2 : (step1 i).2 <;> cases h3 : sweepCarryR f2 false r2 i.1 <;>
      simp [binToBjStep, h1, h2, h3] at hd0 ⊢
  -- Prove `BjValid W st`
  have hvalid : BjValid W st := by
    refine ⟨fun i hi => ⟨by simp [st, show ¬ (i < W) by omega], rfl⟩,
            fun _ h => (by cases h),
            fun _ h => (by cases h), ?_⟩
    intro i hd0
    refine ⟨?_, rfl⟩
    by_cases hi1 : i + 1 < W
    · have hi : i < W := by omega
      simp only [st, hi, hi1, dite_true] at hd0 ⊢
      obtain ⟨habF, hcarF⟩ := hd_zero_imp ⟨i, hi⟩ hd0
      have hbi1 : bits ⟨i + 1, hi1⟩ = false := by
        cases h : bits ⟨i + 1, hi1⟩
        · rfl
        · exfalso
          have : (step1 ⟨i, hi⟩).2 = true := (habove ⟨i, hi⟩).mpr ⟨⟨i + 1, hi1⟩, by dsimp only; omega, h⟩
          rw [habF] at this; cases this
      have habi1 : (step1 ⟨i + 1, hi1⟩).2 = false := by
        cases h : (step1 ⟨i + 1, hi1⟩).2
        · rfl
        · exfalso
          obtain ⟨j, hj, hbj⟩ := (habove ⟨i + 1, hi1⟩).mp h
          have : (step1 ⟨i, hi⟩).2 = true := (habove ⟨i, hi⟩).mpr ⟨j, by dsimp only at hj ⊢; omega, hbj⟩
          rw [habF] at this; cases this
      change (binToBjStep (bits ⟨i + 1, hi1⟩, (step1 ⟨i + 1, hi1⟩).2)
        (sweepCarryR f2 false r2 (i + 1))).1 = 0
      rw [hbi1, habi1, hcarF]; rfl
    · simp [st, hi1]
  -- Prove `bjVal W st = natVal W bits` via `sweepFoldR_telescope`!
  have htel := sweepFoldR_telescope f2
    (fun r => if r.1 then (1 : ℤ) else 0)
    (fun r => (r.2.2.1 : ℤ))
    (fun c => if c then (1 : ℤ) else 0)
    (fun r c => by
      rcases r with ⟨b, a, d⟩
      cases b <;> cases a <;> cases c <;> rfl)
    false r2 W (le_refl W)
  rw [hborW] at htel
  simp only [Bool.false_eq_true, ite_false, mul_zero, sub_zero] at htel
  refine ⟨hvalid, rfl, rfl, ?_⟩
  unfold bjVal natVal
  rw [Nat.cast_sum]
  have hL : (∑ i ∈ Finset.range W, (((st.d i).1 : ℤ) - if st.b i then 1 else 0) * (2 : ℤ) ^ i) =
      ∑ i ∈ Finset.range W, (if h : i < W then ((step2 ⟨i, h⟩).2.2.1 : ℤ) else 0) * (2 : ℤ) ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp [st, hlt]
  have hR : (∑ i ∈ Finset.range W, ((if (if h : i < W then bits ⟨i, h⟩ else false) = true then 2 ^ i else 0 : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range W, (if h : i < W then if bits ⟨i, h⟩ = true then (1 : ℤ) else 0 else 0) * (2 : ℤ) ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < W := Finset.mem_range.mp hi
    simp only [hlt, dite_true]; cases bits ⟨i, hlt⟩ <;> simp
  rw [hL, hR]
  exact htel

/-! #### Exactness of `bjShiftStep` for All 4 Modes (`shiftLeft`, `shiftRight`, `fillMask`, `consumeDelim`) -/

/-- Pure specification of `k` steps of `shiftLeft`, `shiftRight`, or `fillMask`. -/
def shiftApply (mode : ShiftMode) {W : ℕ} (v1 v2 : Fin W → Bool) (k : ℕ) (i : Fin W) :
    Bool × Bool :=
  match mode with
  | .shiftLeft =>
      (if h : i.1 + k < W then v1 ⟨i.1 + k, h⟩ else false, v2 i)
  | .shiftRight =>
      (if h : k ≤ i.1 then v1 ⟨i.1 - k, by omega⟩ else false,
       if h : k ≤ i.1 then v2 ⟨i.1 - k, by omega⟩ else false)
  | .fillMask =>
      (if h : k ≤ i.1 then v1 ⟨i.1 - k, by omega⟩ else true, v2 i)
  | .consumeDelim => (v1 i, v2 i)

/-- Number of delimiters (`v1 j = true`) strictly to the left of position `x`. -/
def delimRank {W : ℕ} (v1 : Fin W → Bool) (x : ℕ) : ℕ :=
  ((Finset.range x).filter fun j => if h : j < W then v1 ⟨j, h⟩ else false).card

lemma delimRank_zero {W : ℕ} (v1 : Fin W → Bool) : delimRank v1 0 = 0 := by
  simp [delimRank]

lemma delimRank_succ {W : ℕ} (v1 : Fin W → Bool) (i : Fin W) :
    delimRank v1 (i.1 + 1) = delimRank v1 i.1 + (if v1 i then 1 else 0) := by
  unfold delimRank
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnot : i.1 ∉ (Finset.range i.1).filter
      (fun j => if h : j < W then v1 ⟨j, h⟩ else false) := by
    simp
  by_cases hv : v1 i = true
  · simp [i.isLt, hv, Finset.card_insert_of_notMem hnot]
  · have hvF : v1 i = false := by cases h : v1 i <;> simp_all
    simp [i.isLt, hvF]

/-- Exact characterization of `(bjIter st0 t).d 0` at every even tick `2 * k`! -/
theorem bjIter_d0_even {W N : ℕ} (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (hval : bjVal W st0 = (N : ℤ)) :
    ∀ k : ℕ, (bjIter st0 (2 * k)).d 0 ≠ 0 ↔ k < N := by
  obtain ⟨hleq, hdN⟩ := bjDoubleTick_exact st0 hV hb0 hb1 hval
  have hzero_fix : ∀ s : BjState, BjValid W s → s.d 0 = 0 →
      (∀ i, s.d i = 0 ∧ s.b i = false) ∧ bjDoubleTick s = s := by
    intro s hs hd0
    have hall : ∀ i, s.d i = 0 ∧ s.b i = false := by
      intro i
      induction i with
      | zero =>
        refine ⟨hd0, ?_⟩
        by_contra h
        have hbt : s.b 0 = true := by cases hb : s.b 0 <;> simp_all
        exact hs.2.2.1 0 hbt hd0
      | succ m ih => exact hs.2.2.2 m ih.1
    have htick : ∀ inj, bjTick inj s = s := by
      intro inj
      cases s with
      | mk d b =>
        dsimp only at hall ⊢
        unfold bjTick
        congr 1 <;> funext i
        · simp [(hall 0).1, (hall i).2]
        · by_cases hi0 : i = 0
          · simp [hi0, (hall 0).2]
          · simp [hi0, (hall 0).1, (hall (i - 1)).2, (hall i).1, (hall i).2]
    exact ⟨hall, by unfold bjDoubleTick; rw [htick true, htick false]⟩
  have hgeN : ∀ m : ℕ, bjDoubleTick^[N + m] st0 = bjDoubleTick^[N] st0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Function.iterate_succ_apply', ih]
      exact (hzero_fix _ (hleq N (le_refl N)).1 hdN).2
  intro k
  rw [bjIter_even]
  by_cases hk : k < N
  · exact ⟨fun _ => hk, fun _ => (hleq k (by omega)).2.2.2.2 hk⟩
  · have hkeq : k = N + (k - N) := by omega
    rw [hkeq, hgeN (k - N), hdN]
    simp [hk]

/-- **Exactness of `bjShiftStep` for ALL 4 modes (`shiftLeft`, `shiftRight`, `fillMask`, `consumeDelim`)!**
Starting from valid `BjState` `st0` with `bjVal W st0 = N` (`1 ≤ W`), at tick `t = 2 * N + 2 * W`:
1. `done0` at cell `0` FIRST becomes `true` at tick `2 * N + 2 * W` (and is `false` for all `t < 2 * N + 2 * W`!),
2. For `shiftLeft`/`shiftRight`/`fillMask`, every cell `i : Fin W` holds `(val, val2) = shiftApply mode v1 v2 N i`,
3. For `consumeDelim`, every cell `i : Fin W` holds `val = decide (v1 i = true ∧ N ≤ delimRank v1 i.1)`! -/
theorem bjShift_exact (mode : ShiftMode) {W N : ℕ} (hW : 1 ≤ W) (st0 : BjState)
    (hV : BjValid W st0) (hb0 : st0.b 0 = false) (hb1 : st0.b 1 = false)
    (hval : bjVal W st0 = (N : ℤ)) (v1 v2 : Fin W → Bool) :
    let run := syncRun (bjShiftStep mode) (bjShiftInit st0 v1 v2)
    (∀ t < 2 * N + 2 * W, (run t ⟨0, hW⟩).done0 = false) ∧
    (run (2 * N + 2 * W) ⟨0, hW⟩).done0 = true ∧
    (∀ i : Fin W,
      match mode with
      | .consumeDelim =>
          (run (2 * N + 2 * W) i).val = decide (v1 i = true ∧ N ≤ delimRank v1 i.1)
      | _ =>
          ((run (2 * N + 2 * W) i).val, (run (2 * N + 2 * W) i).val2) =
            shiftApply mode v1 v2 N i) := by
  intro run
  have htr := bjShift_tracks_bjIter mode st0 hV hb0 hb1 v1 v2
  have hd0 := bjIter_d0_even st0 hV hb0 hb1 hval
  -- Helper: inject-fire condition at cell `0` at tick `t`
  have hfire0 : ∀ t : ℕ,
      (!(run t ⟨0, hW⟩).parity && decide ((run t ⟨0, hW⟩).d ≠ 0)) =
        decide (t % 2 = 0 ∧ t / 2 < N) := by
    intro t
    obtain ⟨_, hpar, hd, _⟩ := htr t ⟨0, hW⟩
    rw [hpar, hd]
    by_cases hmod : t % 2 = 0
    · have h1 : (t % 2 == 1) = false := by
        have : t % 2 ≠ 1 := by omega
        simp [this]
      have ht2 : t = 2 * (t / 2) := by omega
      rw [h1, Bool.not_false, Bool.true_and]
      conv_lhs => rw [ht2]
      by_cases hlt : t / 2 < N
      · have hnz : (bjIter st0 (2 * (t / 2))).d 0 ≠ 0 := (hd0 (t / 2)).mpr hlt
        simp [hnz, hmod, hlt]
      · have hz : (bjIter st0 (2 * (t / 2))).d 0 = 0 := by
          by_contra hnz; exact hlt ((hd0 (t / 2)).mp hnz)
        simp [hz, hmod, hlt]
    · have h1 : (t % 2 == 1) = true := by
        have : t % 2 = 1 := by omega
        simp [this]
      simp [h1, hmod]
  -- Part A: Exact space-time trajectory of `stopR` and `done0`!
  -- `stopR(t, i)` is `false` for `t < 2*N + 1 + i`, and `true` at `t = 2*N + 1 + i`;
  -- `done0(t, i) = decide (2*N + 2*W - i ≤ t)`!
  have hstop_done : ∀ (t : ℕ) (i : Fin W),
      (t < 2 * N + 1 + i.1 → (run t i).stopR = false) ∧
      (t = 2 * N + 1 + i.1 → (run t i).stopR = true) ∧
      (run t i).done0 = decide (2 * N + 2 * W - i.1 ≤ t) := by
    intro t
    induction t with
    | zero =>
      intro i
      refine ⟨fun _ => rfl, fun h => by omega, ?_⟩
      change false = decide (2 * N + 2 * W - i.1 ≤ 0)
      have : ¬ (2 * N + 2 * W - i.1 ≤ 0) := by omega
      simp [this]
    | succ t ih =>
      intro i
      have hstep : run (t + 1) i = syncStep (bjShiftStep mode) (run t) i := by
        dsimp only [run]; rw [syncRun_succ]
      rw [hstep]; unfold syncStep bjShiftStep; dsimp only
      obtain ⟨hiz, hpar, hd, _⟩ := htr t i
      refine ⟨?_, ?_, ?_⟩
      · -- `t + 1 < 2*N + 1 + i` → `stopR' = false`
        intro hlt
        rw [hiz]
        by_cases hi0 : i.1 = 0
        · simp only [hi0, decide_true, ite_true]
          have ht2N : t < 2 * N := by omega
          by_cases hmod : t % 2 = 0
          · have hnz : (bjIter st0 t).d 0 ≠ 0 := by
              rw [show t = 2 * (t / 2) by omega]
              exact (hd0 (t / 2)).mpr (by omega)
            rw [hd, hi0]; simp [hnz]
          · have h1 : (t % 2 == 1) = true := by
              have : t % 2 = 1 := by omega
              simp [this]
            rw [hpar, h1]; simp
        · have hi_pos : 0 < i.1 := by omega
          simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true]
          exact (ih ⟨i.1 - 1, by have := i.isLt; omega⟩).1 (by dsimp only; omega)
      · -- `t + 1 = 2*N + 1 + i` → `stopR' = true`
        intro heq
        rw [hiz]
        by_cases hi0 : i.1 = 0
        · have ht2N : t = 2 * N := by omega
          have hz : (bjIter st0 t).d 0 = 0 := by
            rw [ht2N]; by_contra hnz; have := (hd0 N).mp hnz; omega
          have h1 : (t % 2 == 1) = false := by
            have : t % 2 = 0 := by omega
            simp [this]
          have hstF : (run t i).stopR = false := (ih i).1 (by omega)
          have hdnF : (run t i).done0 = false := by
            rw [(ih i).2.2]; simp [show ¬ (2 * N + 2 * W - i.1 ≤ t) by omega]
          rw [hpar, hd, h1, hstF, hdnF]
          simp [hi0, hz]
        · have hi_pos : 0 < i.1 := by omega
          simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true]
          exact (ih ⟨i.1 - 1, by have := i.isLt; omega⟩).2.1 (by dsimp only; omega)
      · -- `done0' = decide (2*N + 2*W - i ≤ t + 1)`
        rw [(ih i).2.2]
        by_cases hiR : i.1 + 1 < W
        · simp only [hiR, dite_true, (ih ⟨i.1 + 1, hiR⟩).2.2]
          by_cases h1 : 2 * N + 2 * W - i.1 ≤ t
          · have h2 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : 2 * N + 2 * W - (i.1 + 1) ≤ t
            · have h3 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
              simp [h1, h2, h3]
            · have h3 : ¬ (2 * N + 2 * W - i.1 ≤ t + 1) := by omega
              simp [h1, h2, h3]
        · simp only [hiR, dite_false]
          have hiW : i.1 = W - 1 := by omega
          by_cases h1 : 2 * N + 2 * W - i.1 ≤ t
          · have h2 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : t = 2 * N + 1 + i.1
            · have h3 : 2 * N + 2 * W - i.1 ≤ t + 1 := by omega
              rw [(ih i).2.1 h2]; simp [h3]
            · have hlt : t < 2 * N + 1 + i.1 := by omega
              have h3 : ¬ (2 * N + 2 * W - i.1 ≤ t + 1) := by omega
              rw [(ih i).1 hlt]; simp [h1, h3]
  -- Part B: Exact space-time trajectory of `(val, val2, tok)`!
  refine ⟨fun t ht => by rw [(hstop_done t ⟨0, hW⟩).2.2]; simp [show ¬ (2 * N + 2 * W ≤ t) by omega],
          by rw [(hstop_done (2 * N + 2 * W) ⟨0, hW⟩).2.2]; simp, ?_⟩
  cases mode with
  | consumeDelim =>
    -- Exact invariant for `consumeDelim`:
    -- `val(t, i) = decide (v1 i = true ∧ ¬ (delimRank v1 i < N ∧ 2 * delimRank v1 i + i < t))`
    -- `tok(t, i) = if i < t ∧ (t - 1 - i) % 2 = 0 ∧ delimRank v1 (i + 1) ≤ (t - 1 - i) / 2 ∧ (t - 1 - i) / 2 < N then some (false, false) else none`
    have hcd : ∀ (t : ℕ) (i : Fin W),
        (run t i).val = decide (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t)) ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧
              delimRank v1 (i.1 + 1) ≤ (t - 1 - i.1) / 2 ∧ (t - 1 - i.1) / 2 < N then
            some (false, false)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · change v1 i = decide (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < 0))
          cases v1 i <;> simp
        · change none = if i.1 < 0 ∧ _ then _ else none
          simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .consumeDelim) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        -- Incoming token at cell `i` at tick `t`:
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (false, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N then
              some (false, false)
            else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, delimRank_zero, Nat.sub_zero,
              Nat.zero_le, true_and]
            split_ifs <;> simp_all
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub1 : i.1 - 1 + 1 = i.1 := by omega
            have hsub2 : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp [hsub1, hsub2, hiff]
        rw [hinc, (ih i).1]
        have hrsucc := delimRank_succ v1 i
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = some (false, false) := by simp [htok]
          rw [htok_eq]; dsimp only
          set k := (t - i.1) / 2
          by_cases hunc : v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t)
          · -- Absorbed! Must have `k = delimRank v1 i.1`, `delimRank v1 (i.1 + 1) = k + 1`!
            have hk_eq : k = delimRank v1 i.1 := by omega
            simp only [decide_eq_true hunc, ite_true]
            refine ⟨?_, ?_⟩
            · have hcons : delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t + 1 := by omega
              simp [hcons]
            · have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧
                  delimRank v1 (i.1 + 1) ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N) := by
                intro hc; rw [hrsucc, hunc.1] at hc; simp at hc; omega
              simp only [Nat.add_sub_cancel, hno, ite_false]
          · -- Forwarded! Either `v1 i = false` (so `rank(i+1) = rank(i) ≤ k`), or already consumed (`rank(i) < k`, so `rank(i+1) ≤ k`)!
            simp only [decide_eq_false hunc, Bool.false_eq_true, ite_false]
            refine ⟨?_, ?_⟩
            · have hstill : ¬ (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t + 1)) := by
                intro hc; apply hunc; exact ⟨hc.1, fun h => hc.2 ⟨h.1, by omega⟩⟩
              simp only [hstill, decide_false]
            · have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧
                  delimRank v1 (i.1 + 1) ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N := by
                refine ⟨by omega, by omega, ?_, by omega⟩
                rw [hrsucc]
                by_cases hvi : v1 i = true
                · have hlt : delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t := by
                    by_contra hc; exact hunc ⟨hvi, hc⟩
                  simp only [hvi, ite_true]; omega
                · simp [hvi]; omega
              simp only [Nat.add_sub_cancel, hyes, and_self, ite_true]
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ delimRank v1 i.1 ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = none := by simp [htok]
          rw [htok_eq]; dsimp only
          refine ⟨?_, ?_⟩
          · have hiff : (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t)) ↔
                (v1 i = true ∧ ¬ (delimRank v1 i.1 < N ∧ 2 * delimRank v1 i.1 + i.1 < t + 1)) := by
              constructor
              · rintro ⟨hv, hn⟩; refine ⟨hv, fun hc => hn ⟨hc.1, ?_⟩⟩
                by_contra hge
                have hteq : t = 2 * delimRank v1 i.1 + i.1 := by omega
                apply htok; exact ⟨by omega, by omega, by omega, by omega⟩
              · rintro ⟨hv, hn⟩; exact ⟨hv, fun hc => hn ⟨hc.1, by omega⟩⟩
            simp only [hiff]
          · have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧
                delimRank v1 (i.1 + 1) ≤ (t - i.1) / 2 ∧ (t - i.1) / 2 < N) := by
              intro hc; apply htok
              rw [hrsucc] at hc
              refine ⟨by omega, by omega, ?_, by omega⟩
              split_ifs at hc <;> omega
            simp only [Nat.add_sub_cancel, hno, ite_false]
    intro i
    rw [(hcd (2 * N + 2 * W) i).1]
    have hlt : ∀ r, r < N → 2 * r + i.1 < 2 * N + 2 * W := fun r hr => by omega
    by_cases hv : v1 i = true <;> by_cases hr : N ≤ delimRank v1 i.1
    · simp [hv, hr, show ¬ (delimRank v1 i.1 < N) by omega]
    · have hr' : delimRank v1 i.1 < N := by omega
      simp [hv, hr, hr', hlt _ hr']
    · simp [hv]
    · simp [hv]
  | shiftLeft =>
    -- Exact invariant for `shiftLeft`:
    -- Let `cnt(t, i) = if t ≤ i then 0 else min N ((t - i + 1) / 2)`.
    -- `(val, val2) = shiftApply .shiftLeft v1 v2 (cnt t i) i`,
    -- `tok = if i < t ∧ (t - 1 - i) % 2 = 0 ∧ (t - 1 - i) / 2 < N then some (false, false) else none`!
    let cnt (t idx : ℕ) : ℕ := if t ≤ idx then 0 else min N ((t - idx + 1) / 2)
    have hsl : ∀ (t : ℕ) (i : Fin W),
        ((run t i).val, (run t i).val2) = shiftApply .shiftLeft v1 v2 (cnt t i.1) i ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧ (t - 1 - i.1) / 2 < N then
            some (false, false)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · simp [run, syncRun, bjShiftInit, shiftApply, cnt]
        · change none = if i.1 < 0 ∧ _ then _ else none; simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .shiftLeft) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (false, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then some (false, false) else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, Nat.sub_zero, Nat.zero_le, true_and]
            split_ifs <;> simp_all
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp [hsub, hiff]
        rw [hinc]
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = some (false, false) := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_succ : cnt (t + 1) i.1 = cnt t i.1 + 1 := by
            dsimp only [cnt]; split_ifs <;> omega
          have hcnt_R : cnt t (i.1 + 1) = cnt t i.1 := by
            dsimp only [cnt]; split_ifs <;> omega
          have hval2 : (run t i).val2 = v2 i := by
            have := congrArg Prod.snd (ih i).1; simpa [shiftApply] using this
          refine ⟨?_, ?_⟩
          · rw [hval2, hcnt_succ]
            unfold shiftApply; congr 1
            by_cases hiR : i.1 + 1 < W
            · simp only [hiR, dite_true]
              have hvR := congrArg Prod.fst (ih ⟨i.1 + 1, hiR⟩).1
              simp only [shiftApply, hcnt_R] at hvR
              rw [hvR]
              by_cases hlt : i.1 + (cnt t i.1 + 1) < W
              · have hlt' : i.1 + 1 + cnt t i.1 < W := by omega
                simp only [hlt, hlt', dite_true]; congr 1; exact Fin.ext (by dsimp only; omega)
              · have hlt' : ¬ (i.1 + 1 + cnt t i.1 < W) := by omega
                simp [hlt, hlt']
            · have hnot : ¬ (i.1 + (cnt t i.1 + 1) < W) := by omega
              simp [hiR, hnot]
          · have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N := by omega
            simp [hyes]
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (false, false) else none) = none := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt (t + 1) i.1 = cnt t i.1 := by
            dsimp only [cnt]; split_ifs <;> omega
          have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N) := by omega
          exact ⟨by rw [hcnt_eq]; exact (ih i).1, by simp only [Nat.add_sub_cancel, hno, ite_false]⟩
    intro i
    have hcntN : cnt (2 * N + 2 * W) i.1 = N := by dsimp only [cnt]; split_ifs <;> omega
    have hres := (hsl (2 * N + 2 * W) i).1
    rwa [hcntN] at hres
  | shiftRight =>
    let cnt (t idx : ℕ) : ℕ := if t ≤ idx then 0 else min N ((t - idx + 1) / 2)
    have hsr : ∀ (t : ℕ) (i : Fin W),
        ((run t i).val, (run t i).val2) = shiftApply .shiftRight v1 v2 (cnt t i.1) i ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧ (t - 1 - i.1) / 2 < N then
            some (shiftApply .shiftRight v1 v2 ((t - 1 - i.1) / 2) i)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · simp [run, syncRun, bjShiftInit, shiftApply, cnt]
        · change none = if i.1 < 0 ∧ _ then _ else none; simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .shiftRight) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (false, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i)
            else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, Nat.sub_zero, Nat.zero_le, true_and]
            by_cases h : t % 2 = 0 ∧ t / 2 < N <;> simp [h, shiftApply]
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp only [hsub, hiff]
            split_ifs
            · congr 1
              unfold shiftApply
              have hle_iff : ((t - i.1) / 2 ≤ i.1 - 1) ↔ ((t - i.1) / 2 + 1 ≤ i.1) := by omega
              by_cases hle : (t - i.1) / 2 + 1 ≤ i.1
              · have hle' : (t - i.1) / 2 ≤ i.1 - 1 := hle_iff.mpr hle
                simp only [hle, hle', dite_true]
                have hidx : (⟨i.1 - 1 - (t - i.1) / 2, by omega⟩ : Fin W) =
                    ⟨i.1 - ((t - i.1) / 2 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx]
              · have hle' : ¬ ((t - i.1) / 2 ≤ i.1 - 1) := fun hc => hle (hle_iff.mp hc)
                simp [hle, hle']
            · rfl
        rw [hinc]
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i) else none) =
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i) := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt t i.1 = (t - i.1) / 2 := by dsimp only [cnt]; split_ifs <;> omega
          have hcnt_succ : cnt (t + 1) i.1 = (t - i.1) / 2 + 1 := by dsimp only [cnt]; split_ifs <;> omega
          have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N := by omega
          refine ⟨by rw [hcnt_succ], ?_⟩
          simp only [Nat.add_sub_cancel, hyes, ite_true]
          congr 1; rw [← hcnt_eq]; exact (ih i).1
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some (shiftApply .shiftRight v1 v2 ((t - i.1) / 2 + 1) i) else none) = none := by
            simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt (t + 1) i.1 = cnt t i.1 := by dsimp only [cnt]; split_ifs <;> omega
          have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N) := by omega
          exact ⟨by rw [hcnt_eq]; exact (ih i).1, by simp only [Nat.add_sub_cancel, hno, ite_false]⟩
    intro i
    have hcntN : cnt (2 * N + 2 * W) i.1 = N := by dsimp only [cnt]; split_ifs <;> omega
    have hres := (hsr (2 * N + 2 * W) i).1
    rwa [hcntN] at hres
  | fillMask =>
    let cnt (t idx : ℕ) : ℕ := if t ≤ idx then 0 else min N ((t - idx + 1) / 2)
    have hfm : ∀ (t : ℕ) (i : Fin W),
        ((run t i).val, (run t i).val2) = shiftApply .fillMask v1 v2 (cnt t i.1) i ∧
        (run t i).tok =
          if i.1 < t ∧ (t - 1 - i.1) % 2 = 0 ∧ (t - 1 - i.1) / 2 < N then
            some ((shiftApply .fillMask v1 v2 ((t - 1 - i.1) / 2) i).1, false)
          else none := by
      intro t
      induction t with
      | zero =>
        intro i
        refine ⟨?_, ?_⟩
        · simp [run, syncRun, bjShiftInit, shiftApply, cnt]
        · change none = if i.1 < 0 ∧ _ then _ else none; simp
      | succ t ih =>
        intro i
        have hstep : run (t + 1) i = syncStep (bjShiftStep .fillMask) (run t) i := by
          dsimp only [run]; rw [syncRun_succ]
        rw [hstep]; unfold syncStep bjShiftStep; dsimp only
        obtain ⟨hiz, _, _, _⟩ := htr t i
        have hinc : (if (run t i).isZero = true then
              if (!(run t i).parity && decide ((run t i).d ≠ 0)) = true then some (true, false) else none
            else (if h : 0 < i.1 then some (run t ⟨i.1 - 1, by omega⟩) else none).bind BjShiftCell.tok) =
            if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false)
            else none := by
          rw [hiz]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hW⟩ := Fin.ext hi0
            rw [hi_eq]; simp only [decide_true, ite_true, hfire0 t, Nat.sub_zero, Nat.zero_le, true_and]
            by_cases h : t % 2 = 0 ∧ t / 2 < N <;> simp [h, shiftApply]
          · have hi_pos : 0 < i.1 := by omega
            simp only [hi0, decide_false, Bool.false_eq_true, ite_false, hi_pos, dite_true,
              Option.bind_some, (ih ⟨i.1 - 1, by omega⟩).2]
            have hsub : t - 1 - (i.1 - 1) = t - i.1 := by omega
            have hiff : (i.1 - 1 < t) ↔ (i.1 ≤ t) := by omega
            simp only [hsub, hiff]
            split_ifs
            · congr 1; congr 1
              unfold shiftApply
              have hle_iff : ((t - i.1) / 2 ≤ i.1 - 1) ↔ ((t - i.1) / 2 + 1 ≤ i.1) := by omega
              by_cases hle : (t - i.1) / 2 + 1 ≤ i.1
              · have hle' : (t - i.1) / 2 ≤ i.1 - 1 := hle_iff.mpr hle
                simp only [hle, hle', dite_true]
                congr 1; exact Fin.ext (by dsimp only; omega)
              · have hle' : ¬ ((t - i.1) / 2 ≤ i.1 - 1) := fun hc => hle (hle_iff.mp hc)
                simp [hle, hle']
            · rfl
        rw [hinc]
        by_cases htok : i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false) else none) =
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false) := by simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt t i.1 = (t - i.1) / 2 := by dsimp only [cnt]; split_ifs <;> omega
          have hcnt_succ : cnt (t + 1) i.1 = (t - i.1) / 2 + 1 := by dsimp only [cnt]; split_ifs <;> omega
          have hval1 : (run t i).val = (shiftApply .fillMask v1 v2 ((t - i.1) / 2) i).1 := by
            rw [← hcnt_eq]; exact congrArg Prod.fst (ih i).1
          have hval2 : (run t i).val2 = v2 i := by
            have := congrArg Prod.snd (ih i).1; simpa [shiftApply] using this
          have hyes : i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N := by omega
          refine ⟨?_, ?_⟩
          · rw [hval2, hcnt_succ]; rfl
          · simp only [Nat.add_sub_cancel, hyes, and_self, ite_true, hval1]
        · have htok_eq : (if i.1 ≤ t ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N then
              some ((shiftApply .fillMask v1 v2 ((t - i.1) / 2 + 1) i).1, false) else none) = none := by
            simp [htok]
          rw [htok_eq]; dsimp only
          have hcnt_eq : cnt (t + 1) i.1 = cnt t i.1 := by dsimp only [cnt]; split_ifs <;> omega
          have hno : ¬ (i.1 < t + 1 ∧ (t - i.1) % 2 = 0 ∧ (t - i.1) / 2 < N) := by omega
          exact ⟨by rw [hcnt_eq]; exact (ih i).1, by simp only [Nat.add_sub_cancel, hno, ite_false]⟩
    intro i
    have hcntN : cnt (2 * N + 2 * W) i.1 = N := by dsimp only [cnt]; split_ifs <;> omega
    have hres := (hfm (2 * N + 2 * W) i).1
    rwa [hcntN] at hres

/-! #### Concrete `Pipe8` Instantiations for `HornerMul` and `SRTDiv` -/

/-- Clamp an integer in `{-1, 0, 1}` to `SD`. -/
def SD.ofInt : ℤ → SD
  | 1  => .pos
  | -1 => .neg
  | _  => .zero

/-- Negated product `-q * d` in `SD`, matching `srtDivStep`'s `addend`. -/
def sdMulNeg (q d : SD) : SD :=
  match q with
  | .pos  => d.negate
  | .neg  => d
  | .zero => .zero

@[simp] lemma sdMulNeg_zero (q : SD) : sdMulNeg q .zero = .zero := by
  cases q <;> rfl

/-- Cell payload for `Pipe8`-based Horner multiplication: `(accDigit, xBit, yBit, yActive)`. -/
abbrev MulPVal := SD × Bool × Bool × Bool
/-- Broadcast payload for `Pipe8`-based Horner multiplication: `(curYBit, isActive)`. -/
abbrev MulBVal := Bool × Bool

def mulSelect (v _nb1 _nb2 _nb3 : MulPVal) : MulBVal := (v.2.2.1, v.2.2.2)

/-- Local left-radius-3 Horner-Avizienis update matching `hornerMulRound`! -/
def mulUpdate (g : MulBVal) (v nb1 nb2 nb3 : MulPVal) : MulPVal :=
  if !g.2 then v
  else
    let b0 : SD := if g.1 && v.2.1   then .pos else .zero
    let b1 : SD := if g.1 && nb1.2.1 then .pos else .zero
    let b2 : SD := if g.1 && nb2.2.1 then .pos else .zero
    let s0 : ℤ := nb1.1.toInt + b0.toInt
    let s1 : ℤ := nb2.1.toInt + b1.toInt
    let s2 : ℤ := nb3.1.toInt + b2.toInt
    let acc' : SD := sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1
    (acc', v.2.1, nb1.2.2.1, nb1.2.2.2)

def mulPipeInit {W : ℕ} (n : ℕ) (x y : ℕ → Bool) : Fin W → MulPVal :=
  fun i =>
    (SD.zero,
     if i.1 < n then x i.1 else false,
     if W - n ≤ i.1 then y (i.1 - (W - n)) else false,
     decide (W - n ≤ i.1))

/-- Forward-indexed Horner prefix: `k` rounds processing `y(n-1), ..., y(n-k)`. -/
def hornerPrefix (xSD : ℕ → SD) (y : ℕ → Bool) (n : ℕ) : ℕ → (ℕ → SD)
  | 0     => fun _ => .zero
  | k + 1 => hornerMulRound xSD (y (n - 1 - k)) (hornerPrefix xSD y n k)

private lemma hornerPrefix_eq_hornerMulGo (xSD : ℕ → SD) (y : ℕ → Bool) (n : ℕ) :
    ∀ m ≤ n, hornerMulGo xSD y (n - m) (hornerPrefix xSD y n m) =
      hornerMulGo xSD y n (fun _ => .zero) := by
  intro m hm
  induction m with
  | zero => simp [hornerPrefix]
  | succ m ih =>
    have h1 : n - m = (n - (m + 1)) + 1 := by omega
    have hprev := ih (by omega)
    rw [h1, hornerMulGo] at hprev
    have hidx : n - (m + 1) = n - 1 - m := by omega
    rwa [show hornerPrefix xSD y n (m + 1) = hornerMulRound xSD (y (n - 1 - m)) (hornerPrefix xSD y n m) from rfl,
      ← hidx]

/-- **Exactness of `Pipe8` Horner Multiplication (`pipe8Mul_exact`):**
For `1 ≤ W`, `3 * n + 2 ≤ W`, starting from `mulPipeInit n x y` (obtained via 1 `conveyorR`!),
`pipe8Step` finishes at exact tick `t_done = 8 * n + W` (with `bcast = some (_, false)` at cell `0`),
and every cell `i : Fin W` holds `val.1 = hornerMul n x y i`, hence
`sdVal W = natVal n x * natVal n y`! -/
theorem pipe8Mul_exact {W n : ℕ} (hW : 1 ≤ W) (hnW : 3 * n + 2 ≤ W) (x y : ℕ → Bool) :
    let step := pipe8Step (SD.zero, false, false, false) mulSelect mulUpdate
    let init := pipe8Init (BVal := MulBVal) (SD.zero, false, false, false) (mulPipeInit n x y)
    let isDone (c : Pipe8Cell MulPVal MulBVal) : Bool :=
      match c.bcast with | some (_, false) => true | _ => false
    (∀ t < 8 * n + W, isDone (syncRun step init t ⟨0, hW⟩) = false) ∧
    isDone (syncRun step init (8 * n + W) ⟨0, hW⟩) = true ∧
    sdVal W (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.1 else .zero) =
      ((natVal n x * natVal n y : ℕ) : ℤ) := by
  intro step init isDone
  let xM (i : ℕ) : Bool := if i < n then x i else false
  let xSD (i : ℕ) : SD := if i < n then boolToSD (x i) else .zero
  have hspec : ∀ (k : ℕ) (i : Fin W),
      pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k i =
        (if k ≤ n then
          (hornerPrefix xSD y n k i.1,
           xM i.1,
           if W - n + k ≤ i.1 then y (i.1 - (W - n + k)) else false,
           decide (W - n + k ≤ i.1))
        else
          (hornerPrefix xSD y n n i.1,
           xM i.1,
           false,
           false)) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [pipe8Spec, mulPipeInit, hornerPrefix, xM]
    | succ k ih =>
      intro i
      rw [pipe8Spec, Function.iterate_succ_apply']
      change pipe8Round (SD.zero, false, false, false) mulSelect mulUpdate hW
        (pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k) i = _
      unfold pipe8Round
      dsimp only
      have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
      have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hkn : k < n
      · have hle : k ≤ n := by omega
        have hle' : k + 1 ≤ n := by omega
        have htop_val := ih ⟨W - 1, by omega⟩
        dsimp only at htop_val
        simp only [hle, ite_true, show W - n + k ≤ W - 1 by omega, decide_true] at htop_val
        have hsel : ∀ a b c, mulSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, false, false, false)) a b c = (y (n - 1 - k), true) := by
          intro a b c
          simp only [htop_in, and_self, dite_true, htop_idx, htop_val, mulSelect]
          congr 2; omega
        rw [hsel]
        simp only [hle', ite_true, mulUpdate, Bool.not_true, Bool.false_eq_true, ite_false]
        have hget : ∀ (m : ℕ),
            (if h : 0 ≤ (i.1 : ℤ) - (m : ℤ) ∧ (i.1 : ℤ) - (m : ℤ) < (W : ℤ) then
              pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k
                ⟨((i.1 : ℤ) - (m : ℤ)).toNat, by omega⟩
            else (SD.zero, false, false, false)) =
            if m ≤ i.1 then
              (hornerPrefix xSD y n k (i.1 - m),
               xM (i.1 - m),
               if W - n + k ≤ i.1 - m then y (i.1 - m - (W - n + k)) else false,
               decide (W - n + k ≤ i.1 - m))
            else (SD.zero, false, false, false) := by
          intro m
          by_cases hm : m ≤ i.1
          · have hin : 0 ≤ (i.1 : ℤ) - (m : ℤ) ∧ (i.1 : ℤ) - (m : ℤ) < (W : ℤ) := by omega
            simp only [hin, and_self, hm, dite_true, ite_true, ih, hle]
            have hnat : ((i.1 : ℤ) - (m : ℤ)).toNat = i.1 - m := by omega
            simp [hnat]
          · have hnout : ¬ (0 ≤ (i.1 : ℤ) - (m : ℤ) ∧ (i.1 : ℤ) - (m : ℤ) < (W : ℤ)) := by omega
            simp [hm, hnout]
        have hg0 := hget 0; simp only [Nat.cast_zero, sub_zero, Nat.zero_le, ite_true, Nat.sub_zero] at hg0
        have hg1 := hget 1; simp only [Nat.cast_one] at hg1
        have hg2 := hget 2; simp only [Nat.cast_ofNat] at hg2
        have hg3 := hget 3; simp only [Nat.cast_ofNat] at hg3
        rw [hg0, hg1, hg2, hg3]
        have hbx : ∀ (yb : Bool) (idx : ℕ),
            (if yb = true ∧ xM idx = true then SD.pos else SD.zero) =
            (if yb = true then xSD idx else SD.zero) := by
          intro yb idx; dsimp only [xM, xSD]
          by_cases h : idx < n
          · simp only [h, ite_true]; cases yb <;> simp [boolToSD]; cases x idx <;> rfl
          · simp [h]
        have hacc_eq :
            (let nb1 := if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
                if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)
             let nb2 := if 2 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 2), xM (i.1 - 2),
                if W - n + k ≤ i.1 - 2 then y (i.1 - 2 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 2)) else (SD.zero, false, false, false)
             let nb3 := if 3 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 3), xM (i.1 - 3),
                if W - n + k ≤ i.1 - 3 then y (i.1 - 3 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 3)) else (SD.zero, false, false, false)
             let b0 : SD := if y (n - 1 - k) && xM i.1 then .pos else .zero
             let b1 : SD := if y (n - 1 - k) && nb1.2.1 then .pos else .zero
             let b2 : SD := if y (n - 1 - k) && nb2.2.1 then .pos else .zero
             let s0 : ℤ := nb1.1.toInt + b0.toInt
             let s1 : ℤ := nb2.1.toInt + b1.toInt
             let s2 : ℤ := nb3.1.toInt + b2.toInt
             sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1) =
            hornerPrefix xSD y n (k + 1) i.1 := by
          have hp1 : (if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
              if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)).1 =
            if 1 ≤ i.1 then hornerPrefix xSD y n k (i.1 - 1) else .zero := by split_ifs <;> rfl
          have hp2 : (if 2 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 2), xM (i.1 - 2),
              if W - n + k ≤ i.1 - 2 then y (i.1 - 2 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 2)) else (SD.zero, false, false, false)).1 =
            if 2 ≤ i.1 then hornerPrefix xSD y n k (i.1 - 2) else .zero := by split_ifs <;> rfl
          have hp3 : (if 3 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 3), xM (i.1 - 3),
              if W - n + k ≤ i.1 - 3 then y (i.1 - 3 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 3)) else (SD.zero, false, false, false)).1 =
            if 3 ≤ i.1 then hornerPrefix xSD y n k (i.1 - 3) else .zero := by split_ifs <;> rfl
          have hpx1 : (if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
              if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)).2.1 =
            if 1 ≤ i.1 then xM (i.1 - 1) else false := by split_ifs <;> rfl
          have hpx2 : (if 2 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 2), xM (i.1 - 2),
              if W - n + k ≤ i.1 - 2 then y (i.1 - 2 - (W - n + k)) else false,
              decide (W - n + k ≤ i.1 - 2)) else (SD.zero, false, false, false)).2.1 =
            if 2 ≤ i.1 then xM (i.1 - 2) else false := by split_ifs <;> rfl
          dsimp only
          rw [hp1, hp2, hp3, hpx1, hpx2]
          conv_rhs => rw [hornerPrefix]; unfold hornerMulRound avizAdd sdShiftL
          dsimp only
          have hi_cases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ 3 ≤ i.1 := by omega
          rcases hi_cases with h0 | h1 | h2 | h3
          · simp [h0, hbx, avizTW, SD.toInt]
          · simp [h1, hbx, avizTW, SD.toInt]
          · simp [h2, hbx, SD.toInt]
          · have h1 : 1 ≤ i.1 := by omega
            have h2 : 2 ≤ i.1 := by omega
            have hi0 : i.1 ≠ 0 := by omega
            have hi1 : i.1 - 1 ≠ 0 := by omega
            have hi2 : i.1 - 2 ≠ 0 := by omega
            have hs1 : i.1 - 1 - 1 = i.1 - 2 := by omega
            have hs2 : i.1 - 2 - 1 = i.1 - 3 := by omega
            simp [h1, h2, h3, hi0, hi1, hi2, hs1, hs2, hbx]
        have hy_eq :
            (if 1 ≤ i.1 then (hornerPrefix xSD y n k (i.1 - 1), xM (i.1 - 1),
                if W - n + k ≤ i.1 - 1 then y (i.1 - 1 - (W - n + k)) else false,
                decide (W - n + k ≤ i.1 - 1)) else (SD.zero, false, false, false)).2.2 =
            (if W - n + (k + 1) ≤ i.1 then y (i.1 - (W - n + (k + 1))) else false,
             decide (W - n + (k + 1) ≤ i.1)) := by
          by_cases hge : W - n + (k + 1) ≤ i.1
          · have h1 : 1 ≤ i.1 := by omega
            have hge' : W - n + k ≤ i.1 - 1 := by omega
            simp only [h1, hge, hge', ite_true, decide_true]
            congr 1; congr 1; omega
          · by_cases h1 : 1 ≤ i.1
            · have hge' : ¬ (W - n + k ≤ i.1 - 1) := by omega
              simp [h1, hge, hge']
            · simp [h1, hge]
        refine Prod.ext hacc_eq (Prod.ext rfl hy_eq)
      · -- `n ≤ k`: `yAct` at `W - 1` is `false` → `mulUpdate` is identity!
        have hnotlt : ¬ (k + 1 ≤ n) := by omega
        have htop_act : (pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW
            (mulPipeInit n x y) k ⟨W - 1, by omega⟩).2.2.2 = false := by
          rw [ih ⟨W - 1, by omega⟩]
          by_cases hkeq : k = n
          · rw [hkeq]; simp [show ¬ (W - n + n ≤ W - 1) by omega]
          · simp [show ¬ (k ≤ n) by omega]
        have hsel_f : ∀ a b c, (mulSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, false, false, false)) a b c).2 = false := by
          intro a b c
          simp only [htop_in, and_self, dite_true, htop_idx, mulSelect, htop_act]
        simp only [mulUpdate, hsel_f, Bool.not_false, ite_true, hnotlt, ite_false]
        have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
        simp only [hi_in, and_self, dite_true, Int.toNat_natCast, Fin.eta]
        rw [ih i]
        by_cases hkeq : k = n
        · rw [hkeq]
          have hno : ¬ (W - n + n ≤ i.1) := by omega
          simp [hno]
        · simp [show ¬ (k ≤ n) by omega]
  -- Now apply `pipe8_exact`!
  have hex := pipe8_exact (SD.zero, false, false, false) mulSelect mulUpdate hW (mulPipeInit n x y)
  refine ⟨?_, ?_, ?_⟩
  · -- For `t < 8 * n + W`, `isDone` at cell `0` is `false`!
    intro t ht
    rw [hex t]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    by_cases hle : t ≤ W - 1
    · simp [hle, pipe8Init]
    · simp only [hle, ite_false]
      by_cases hph1 : (t - (W - 1)) % 8 = 1
      · simp only [hph1, ite_true]
        set kk := (t - (W - 1) - 1) / 8
        have hkk : kk < n := by omega
        have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
        have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [htop_in, and_self, dite_true, htop_idx, hspec kk, show kk ≤ n by omega, ite_true,
          mulSelect, show W - n + kk ≤ W - 1 by omega, decide_true]
      · simp [hph1]
  · -- At `t = 8 * n + W`, `isDone` at cell `0` is `true`!
    rw [hex (8 * n + W)]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    have hgt : ¬ (8 * n + W ≤ W - 1) := by omega
    have hdt : 8 * n + W - (W - 1) = 8 * n + 1 := by omega
    have hk_eq : (8 * n + 1 - 1) / 8 = n := by omega
    have hph1 : (8 * n + 1) % 8 = 1 := by omega
    have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
    have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [hgt, ite_false, hdt, hk_eq, hph1, ite_true, htop_in, and_self, dite_true, htop_idx,
      hspec n, le_refl, mulSelect, show ¬ (W - n + n ≤ W - 1) by omega, decide_false]
  · -- At `t = 8 * n + W`, EVERY cell `i : Fin W` holds `hornerPrefix xSD y n n i = hornerMul n x y i`!
    have hpref_eq : hornerPrefix xSD y n n = hornerMul n x y := by
      have h := hornerPrefix_eq_hornerMulGo xSD y n n (le_refl n)
      simpa [hornerMul, hornerMulGo, xSD] using h
    have hcell : ∀ i : Fin W,
        (syncRun step init (8 * n + W) i).val.1 = hornerMul n x y i.1 := by
      intro i
      rw [hex (8 * n + W)]
      unfold pipe8Exact
      have hgt : ¬ (8 * n + W ≤ W - 1 - i.1) := by omega
      have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
      simp only [hgt, ite_false, hi_in, and_self, dite_true, Int.toNat_natCast, Fin.eta, hspec]
      have hnotle : ¬ ((8 * n + W - (W - 1 - i.1) - 1) / 8 + 1 ≤ n) := by omega
      simp [hnotle, hpref_eq]
    have hsd : sdVal W (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.1 else .zero) =
        sdVal W (hornerMul n x y) := by
      unfold sdVal
      apply Finset.sum_congr rfl; intro i hi
      have hlt : i < W := Finset.mem_range.mp hi
      simp only [hlt, dite_true, hcell ⟨i, hlt⟩]
    rw [hsd, hornerMul_correct hnW x y]
    push_cast; rfl

/-- Cell payload for `Pipe8`-based radix-2 SRT division:
`(R_digit, D_digit, Q_digit, cntActive, isTopCell, isZeroCell)`. -/
abbrev DivPVal := SD × SD × SD × Bool × Bool × Bool
/-- Broadcast payload for `Pipe8`-based SRT division: `(q_digit, isActive)`. -/
abbrev DivBVal := SD × Bool

def divSelect (v nb1 nb2 _nb3 : DivPVal) : DivBVal :=
  (srtSelect v.1 nb1.1 nb2.1, v.2.2.2.1)

/-- Local left-radius-3 SRT-Avizienis update matching `srtDivStep` (including top-cell `srtFoldTop`!) -/
def divUpdate (g : DivBVal) (v nb1 nb2 nb3 : DivPVal) : DivPVal :=
  if !g.2 then v
  else
    let q : SD := g.1
    let b0 := sdMulNeg q v.2.1
    let b1 := sdMulNeg q nb1.2.1
    let b2 := sdMulNeg q nb2.2.1
    let s0 : ℤ := nb1.1.toInt + b0.toInt
    let s1 : ℤ := nb2.1.toInt + b1.toInt
    let s2 : ℤ := nb3.1.toInt + b2.toInt
    let rRaw0 : SD := sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1
    let r' : SD :=
      if v.2.2.2.2.1 then
        let rRaw1 : SD := sdAddClamped (avizTW v.1.toInt s0).2 (avizTW s0 s1).1
        let rRaw2 : SD := (avizTW v.1.toInt s0).1
        SD.ofInt (4 * rRaw2.toInt + 2 * rRaw1.toInt + rRaw0.toInt)
      else rRaw0
    let q' : SD := if v.2.2.2.2.2 then q else nb1.2.2.1
    (r', v.2.1, q', nb1.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2)

def divPipeInit {W : ℕ} (n : ℕ) (R₀ Ysh : ℕ → SD) : Fin W → DivPVal :=
  let off := W - 1 - 2 * n
  fun i =>
    (if off ≤ i.1 then R₀ (i.1 - off) else .zero,
     if off ≤ i.1 then Ysh (i.1 - off) else .zero,
     SD.zero,
     decide (W - n ≤ i.1),
     decide (i.1 = W - 1),
     decide (i.1 = 0))

private lemma srtDivLoop_succ_step (n : ℕ) (Ysh : ℕ → SD) :
    ∀ (r : ℕ) (Q : ℤ) (R : ℕ → SD),
      srtDivLoop n Ysh (r + 1) Q R =
        let (q, R') := srtDivStep n Ysh (srtDivLoop n Ysh r Q R).2
        (2 * (srtDivLoop n Ysh r Q R).1 + q.toInt, R') := by
  intro r
  induction r with
  | zero => intro Q R; rfl
  | succ r ihr =>
    intro Q R
    unfold srtDivLoop
    exact ihr _ _

/-- **Exactness of `Pipe8` Radix-2 SRT Division (`pipe8Div_exact`):**
For `1 ≤ n`, `2 * n + 4 ≤ W`, normalized `Ysh` (`2^(2n-1) ≤ Ysh < 2^(2n)`), and `|R₀| < Ysh`,
`pipe8Step` finishes at exact tick `t_done = 8 * n + W` (with `bcast = some (_, false)` at cell `0`),
and produces the exact `(Q_raw, R_raw) = srtDivLoop n Ysh n 0 R₀` (with `Q_raw` in `[0, n)` and
`R_raw` right-aligned at `[W - 1 - 2*n, W)`)! -/
theorem pipe8Div_exact {W n : ℕ} (hn : 1 ≤ n) (hW : 2 * n + 4 ≤ W)
    (Ysh R₀ : ℕ → SD)
    (hY_supp : ∀ i, 2 * n ≤ i → Ysh i = .zero)
    (hY_lo : (2 : ℤ) ^ (2 * n - 1) ≤ sdVal W Ysh)
    (hY_hi : sdVal W Ysh < (2 : ℤ) ^ (2 * n))
    (hR₀_supp : ∀ i, 2 * n + 1 ≤ i → R₀ i = .zero)
    (hR₀_bound : |sdVal W R₀| < sdVal W Ysh) :
    let hW1 : 1 ≤ W := by omega
    let step := pipe8Step (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate
    let init := pipe8Init (BVal := DivBVal) (SD.zero, SD.zero, SD.zero, false, false, false)
      (divPipeInit n R₀ Ysh)
    let isDone (c : Pipe8Cell DivPVal DivBVal) : Bool :=
      match c.bcast with | some (_, false) => true | _ => false
    let res := srtDivLoop n Ysh n 0 R₀
    let off := W - 1 - 2 * n
    (∀ t < 8 * n + W, isDone (syncRun step init t ⟨0, hW1⟩) = false) ∧
    isDone (syncRun step init (8 * n + W) ⟨0, hW1⟩) = true ∧
    sdVal n (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.2.2.1 else .zero) =
      res.1 ∧
    (∀ (j : ℕ) (hj : j ≤ 2 * n), (syncRun step init (8 * n + W) ⟨off + j, by omega⟩).val.1 = res.2 j) ∧
    (∀ i : Fin W, i.1 < off → (syncRun step init (8 * n + W) i).val.1 = .zero) := by
  intro hW1 step init isDone res off
  let loopAt (k : ℕ) : ℤ × (ℕ → SD) := srtDivLoop n Ysh k 0 R₀
  have hloop_succ : ∀ k : ℕ,
      loopAt (k + 1) =
        let (q, R') := srtDivStep n Ysh (loopAt k).2
        (2 * (loopAt k).1 + q.toInt, R') := fun k => srtDivLoop_succ_step n Ysh k 0 R₀
  have hloop_inv : ∀ k ≤ n,
      (∀ i, 2 * n + 1 ≤ i → (loopAt k).2 i = .zero) ∧
      |sdVal W (loopAt k).2| < sdVal W Ysh := by
    intro k hk
    induction k with
    | zero => exact ⟨hR₀_supp, hR₀_bound⟩
    | succ k ih =>
      obtain ⟨hsupp, hB⟩ := ih (by omega)
      have hst := srtDivStep_spec hn hW Ysh (loopAt k).2 hY_supp hY_lo hY_hi hsupp hB
      rw [hloop_succ k]
      rcases h1 : srtDivStep n Ysh (loopAt k).2 with ⟨q, R'⟩
      rw [h1] at hst
      exact ⟨hst.2.2, hst.2.1⟩
  let qArr : ℕ → ℕ → SD := Nat.rec (fun _ => .zero) fun k prev =>
    let q := (srtDivStep n Ysh (loopAt k).2).1
    fun j => if j = 0 then q else prev (j - 1)
  have hqArr_val : ∀ k : ℕ, sdVal k (qArr k) = (loopAt k).1 ∧ ∀ j, k ≤ j → qArr k j = .zero := by
    intro k
    induction k with
    | zero => simp [qArr, sdVal, loopAt, srtDivLoop]
    | succ k ih =>
      have hsucc := hloop_succ k
      rcases h1 : srtDivStep n Ysh (loopAt k).2 with ⟨q, R'⟩
      rw [h1] at hsucc
      refine ⟨?_, ?_⟩
      · rw [hsucc]; dsimp only
        unfold sdVal
        rw [Finset.sum_range_succ']
        simp only [qArr, h1, ite_true, pow_zero, mul_one]
        have hshift : (∑ j ∈ Finset.range k, (if j + 1 = 0 then q else qArr k (j + 1 - 1)).toInt * (2 : ℤ) ^ (j + 1)) =
            2 * sdVal k (qArr k) := by
          unfold sdVal; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; ring
        rw [hshift, ih.1]
      · intro j hj
        have hj0 : j ≠ 0 := by omega
        simp only [qArr, hj0, ite_false]
        exact ih.2 (j - 1) (by omega)
  have hspec : ∀ (k : ℕ) (i : Fin W),
      pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
        (divPipeInit n R₀ Ysh) k i =
      let rk := min k n
      (if off ≤ i.1 then (loopAt rk).2 (i.1 - off) else .zero,
       if off ≤ i.1 then Ysh (i.1 - off) else .zero,
       qArr rk i.1,
       decide (W - n + rk ≤ i.1 ∧ k ≤ n),
       decide (i.1 = W - 1),
       decide (i.1 = 0)) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [pipe8Spec, divPipeInit, loopAt, srtDivLoop, qArr, off]
    | succ k ih =>
      intro i
      rw [pipe8Spec, Function.iterate_succ_apply']
      change pipe8Round (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
        (pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
          (divPipeInit n R₀ Ysh) k) i = _
      unfold pipe8Round; dsimp only
      have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
      have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hkn : k < n
      · have hmink : min k n = k := by omega
        have hmink1 : min (k + 1) n = k + 1 := by omega
        -- Check `divSelect` at top cell `W - 1`: `v.1 = R[2n]`, `nb1.1 = R[2n-1]`, `nb2.1 = R[2n-2]`!
        have hget : ∀ (m : ℕ) (idx : Fin W),
            (if h : 0 ≤ (idx.1 : ℤ) - (m : ℤ) ∧ (idx.1 : ℤ) - (m : ℤ) < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((idx.1 : ℤ) - (m : ℤ)).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false)) =
            if m ≤ idx.1 then
              (if off ≤ idx.1 - m then (loopAt k).2 (idx.1 - m - off) else .zero,
               if off ≤ idx.1 - m then Ysh (idx.1 - m - off) else .zero,
               qArr k (idx.1 - m),
               decide (W - n + k ≤ idx.1 - m),
               decide (idx.1 - m = W - 1),
               decide (idx.1 - m = 0))
            else (SD.zero, SD.zero, SD.zero, false, false, false) := by
          intro m idx
          by_cases hm : m ≤ idx.1
          · have hin : 0 ≤ (idx.1 : ℤ) - (m : ℤ) ∧ (idx.1 : ℤ) - (m : ℤ) < (W : ℤ) := by omega
            simp only [hin, hm, dite_true, ite_true, ih, hmink, show k ≤ n by omega, and_true]
            have hnat : ((idx.1 : ℤ) - (m : ℤ)).toNat = idx.1 - m := by omega
            simp [hnat]
          · have hnout : ¬ (0 ≤ (idx.1 : ℤ) - (m : ℤ) ∧ (idx.1 : ℤ) - (m : ℤ) < (W : ℤ)) := by omega
            simp [hm, hnout]
        have hsel : ∀ d3, divSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false))
            (if h : 0 ≤ (W : ℤ) - 2 ∧ (W : ℤ) - 2 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 2).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false))
            (if h : 0 ≤ (W : ℤ) - 3 ∧ (W : ℤ) - 3 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 3).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false))
            d3 = ((srtDivStep n Ysh (loopAt k).2).1, true) := by
          intro d3
          have ht0 := hget 0 ⟨W - 1, by omega⟩
          have ht1 := hget 1 ⟨W - 1, by omega⟩
          have ht2 := hget 2 ⟨W - 1, by omega⟩
          have hW1' : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
          have hW2' : ((W - 1 : ℕ) : ℤ) - 1 = (W : ℤ) - 2 := by omega
          have hW3' : ((W - 1 : ℕ) : ℤ) - 2 = (W : ℤ) - 3 := by omega
          simp only [Nat.cast_zero, sub_zero, Nat.zero_le, ite_true, Nat.sub_zero, hW1',
            show off ≤ W - 1 by omega, show W - 1 - off = 2 * n by omega,
            show W - n + k ≤ W - 1 by omega, decide_true] at ht0
          simp only [Nat.cast_one, hW2', show 1 ≤ W - 1 by omega, ite_true,
            show off ≤ W - 1 - 1 by omega, show W - 1 - 1 - off = 2 * n - 1 by omega] at ht1
          simp only [Nat.cast_ofNat, hW3', show 2 ≤ W - 1 by omega, ite_true,
            show off ≤ W - 1 - 2 by omega, show W - 1 - 2 - off = 2 * n - 2 by omega] at ht2
          rw [ht0, ht1, ht2]
          simp [divSelect, srtDivStep]
        rw [hsel]
        simp only [divUpdate, Bool.not_true, Bool.false_eq_true, ite_false, hmink1,
          show k + 1 ≤ n by omega, and_true]
        have hg0 := hget 0 i; simp only [Nat.cast_zero, sub_zero, Nat.zero_le, ite_true, Nat.sub_zero] at hg0
        have hg1 := hget 1 i; simp only [Nat.cast_one] at hg1
        have hg2 := hget 2 i; simp only [Nat.cast_ofNat] at hg2
        have hg3 := hget 3 i; simp only [Nat.cast_ofNat] at hg3
        rw [hg0, hg1, hg2, hg3]
        -- Check `q'` matches `qArr (k + 1) i.1` and `cnt'` matches `decide (W - n + (k + 1) ≤ i.1)`!
        have hq_eq : (if decide (i.1 = 0) = true then (srtDivStep n Ysh (loopAt k).2).1
            else (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.2.1) = qArr (k + 1) i.1 := by
          by_cases hi0 : i.1 = 0
          · simp [hi0, qArr]
          · have h1 : 1 ≤ i.1 := by omega
            simp [hi0, h1, qArr]
        have hcnt_eq : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
              if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
              decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
            else (SD.zero, SD.zero, SD.zero, false, false, false)).2.2.2.1 =
            decide (W - n + (k + 1) ≤ i.1) := by
          by_cases h1 : 1 ≤ i.1
          · simp only [h1, ite_true]
            have hiff : (W - n + k ≤ i.1 - 1) ↔ (W - n + (k + 1) ≤ i.1) := by omega
            simp [hiff]
          · have hno : ¬ (W - n + (k + 1) ≤ i.1) := by omega
            simp [h1, hno]
        -- Check `r'` matches `(if off ≤ i.1 then (loopAt (k + 1)).2 (i.1 - off) else .zero)`!
        have hr_eq :
            (let q := (srtDivStep n Ysh (loopAt k).2).1
             let nb1 := if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                 if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                 decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
               else (SD.zero, SD.zero, SD.zero, false, false, false)
             let nb2 := if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                 if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                 decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
               else (SD.zero, SD.zero, SD.zero, false, false, false)
             let nb3 := if 3 ≤ i.1 then (if off ≤ i.1 - 3 then (loopAt k).2 (i.1 - 3 - off) else .zero,
                 if off ≤ i.1 - 3 then Ysh (i.1 - 3 - off) else .zero, qArr k (i.1 - 3),
                 decide (W - n + k ≤ i.1 - 3), decide (i.1 - 3 = W - 1), decide (i.1 - 3 = 0))
               else (SD.zero, SD.zero, SD.zero, false, false, false)
             let b0 := sdMulNeg q (if off ≤ i.1 then Ysh (i.1 - off) else .zero)
             let b1 := sdMulNeg q nb1.2.1
             let b2 := sdMulNeg q nb2.2.1
             let s0 : ℤ := nb1.1.toInt + b0.toInt
             let s1 : ℤ := nb2.1.toInt + b1.toInt
             let s2 : ℤ := nb3.1.toInt + b2.toInt
             let rRaw0 : SD := sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1
             if decide (i.1 = W - 1) = true then
               let rRaw1 : SD := sdAddClamped (avizTW (if off ≤ i.1 then (loopAt k).2 (i.1 - off) else .zero).toInt s0).2 (avizTW s0 s1).1
               let rRaw2 : SD := (avizTW (if off ≤ i.1 then (loopAt k).2 (i.1 - off) else .zero).toInt s0).1
               SD.ofInt (4 * rRaw2.toInt + 2 * rRaw1.toInt + rRaw0.toInt)
             else rRaw0) =
            (if off ≤ i.1 then (loopAt (k + 1)).2 (i.1 - off) else .zero) := by
          rw [hloop_succ k]; dsimp only
          have hsuppR : ∀ j, 2 * n + 1 ≤ j → (loopAt k).2 j = .zero := (hloop_inv k (by omega)).1
          by_cases hoff : off ≤ i.1
          · simp only [hoff, ite_true]
            set j := i.1 - off
            have hj_le : j ≤ 2 * n := by omega
            have hnbR : ∀ m : ℕ,
                (if m ≤ i.1 then if off ≤ i.1 - m then (loopAt k).2 (i.1 - m - off) else .zero else .zero) =
                (if m ≤ j then (loopAt k).2 (j - m) else .zero) := by
              intro m
              by_cases hmj : m ≤ j
              · have h1 : m ≤ i.1 := by dsimp only [j] at hmj; omega
                have h2 : off ≤ i.1 - m := by dsimp only [j] at hmj; omega
                simp only [h1, h2, hmj, ite_true]
                rw [Nat.sub_right_comm]
              · by_cases h1 : m ≤ i.1
                · have h2 : ¬ (off ≤ i.1 - m) := by dsimp only [j] at hmj; omega
                  simp [h1, h2, hmj]
                · simp [h1, hmj]
            have hnbY : ∀ m : ℕ,
                (if m ≤ i.1 then if off ≤ i.1 - m then Ysh (i.1 - m - off) else .zero else .zero) =
                (if m ≤ j then Ysh (j - m) else .zero) := by
              intro m
              by_cases hmj : m ≤ j
              · have h1 : m ≤ i.1 := by dsimp only [j] at hmj; omega
                have h2 : off ≤ i.1 - m := by dsimp only [j] at hmj; omega
                simp only [h1, h2, hmj, ite_true]
                rw [Nat.sub_right_comm]
              · by_cases h1 : m ≤ i.1
                · have h2 : ¬ (off ≤ i.1 - m) := by dsimp only [j] at hmj; omega
                  simp [h1, h2, hmj]
                · simp [h1, hmj]
            have h1R := hnbR 1; have h2R := hnbR 2; have h3R := hnbR 3
            have h1Y := hnbY 1; have h2Y := hnbY 2
            have hraw : ∀ u : ℕ,
                avizAdd (sdShiftL (loopAt k).2)
                  (fun t => sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh t)) u =
                let q := (srtDivStep n Ysh (loopAt k).2).1
                let a0 := if 1 ≤ u then (loopAt k).2 (u - 1) else .zero
                let a1 := if 2 ≤ u then (loopAt k).2 (u - 2) else .zero
                let a2 := if 3 ≤ u then (loopAt k).2 (u - 3) else .zero
                let b0 := sdMulNeg q (Ysh u)
                let b1 := if 1 ≤ u then sdMulNeg q (Ysh (u - 1)) else .zero
                let b2 := if 2 ≤ u then sdMulNeg q (Ysh (u - 2)) else .zero
                let s0 : ℤ := a0.toInt + b0.toInt
                let s1 : ℤ := a1.toInt + b1.toInt
                let s2 : ℤ := a2.toInt + b2.toInt
                sdAddClamped (avizTW s0 s1).2 (avizTW s1 s2).1 := by
              intro u
              unfold avizAdd sdShiftL
              have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u := by omega
              rcases hu with rfl | rfl | rfl | h3
              · simp [avizTW, SD.toInt]
              · simp [avizTW, SD.toInt]
              · simp [SD.toInt]
              · have h1 : 1 ≤ u := by omega
                have h2 : 2 ≤ u := by omega
                have hu0 : u ≠ 0 := by omega
                have hu1 : u - 1 ≠ 0 := by omega
                have hu2 : u - 2 ≠ 0 := by omega
                have hs1 : u - 1 - 1 = u - 2 := by omega
                have hs2 : u - 2 - 1 = u - 3 := by omega
                simp [h1, h2, h3, hu0, hu1, hu2, hs1, hs2]
            have hproj1 : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 =
              if 1 ≤ j then (loopAt k).2 (j - 1) else .zero := by
              rw [← h1R]; split_ifs <;> rfl
            have hproj2 : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 =
              if 2 ≤ j then (loopAt k).2 (j - 2) else .zero := by
              rw [← h2R]; split_ifs <;> rfl
            have hproj3 : (if 3 ≤ i.1 then (if off ≤ i.1 - 3 then (loopAt k).2 (i.1 - 3 - off) else .zero,
                if off ≤ i.1 - 3 then Ysh (i.1 - 3 - off) else .zero, qArr k (i.1 - 3),
                decide (W - n + k ≤ i.1 - 3), decide (i.1 - 3 = W - 1), decide (i.1 - 3 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 =
              if 3 ≤ j then (loopAt k).2 (j - 3) else .zero := by
              rw [← h3R]; split_ifs <;> rfl
            have hproj1Y : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 =
              if 1 ≤ j then Ysh (j - 1) else .zero := by
              rw [← h1Y]; split_ifs <;> rfl
            have hproj2Y : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 =
              if 2 ≤ j then Ysh (j - 2) else .zero := by
              rw [← h2Y]; split_ifs <;> rfl
            rw [hproj1, hproj2, hproj3, hproj1Y, hproj2Y]
            have hneg_if1 : sdMulNeg (srtDivStep n Ysh (loopAt k).2).1
                (if 1 ≤ j then Ysh (j - 1) else .zero) =
                if 1 ≤ j then sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh (j - 1)) else .zero := by
              split_ifs <;> simp
            have hneg_if2 : sdMulNeg (srtDivStep n Ysh (loopAt k).2).1
                (if 2 ≤ j then Ysh (j - 2) else .zero) =
                if 2 ≤ j then sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh (j - 2)) else .zero := by
              split_ifs <;> simp
            rw [hneg_if1, hneg_if2]
            have hadd_eq : (fun t => match srtSelect ((loopAt k).2 (2 * n)) ((loopAt k).2 (2 * n - 1)) ((loopAt k).2 (2 * n - 2)) with
                | .pos => (Ysh t).negate | .neg => Ysh t | .zero => .zero) =
                (fun t => sdMulNeg (srtDivStep n Ysh (loopAt k).2).1 (Ysh t)) := rfl
            by_cases htop : i.1 = W - 1
            · -- Top cell `j = 2 * n`!
              have hj2n : j = 2 * n := by omega
              simp only [htop, decide_true, ite_true]
              conv_rhs => unfold srtDivStep srtFoldTop
              dsimp only
              simp only [hj2n, ite_true]
              erw [hadd_eq, hraw (2 * n), hraw (2 * n + 1), hraw (2 * n + 2)]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
              have h1_2n : 1 ≤ 2 * n := by omega
              have h2_2n : 2 ≤ 2 * n := by omega
              have h1_2n1 : 1 ≤ 2 * n + 1 := by omega
              have h2_2n1 : 2 ≤ 2 * n + 1 := by omega
              have h3_2n1 : 3 ≤ 2 * n + 1 := by omega
              have h1_2n2 : 1 ≤ 2 * n + 2 := by omega
              have h2_2n2 : 2 ≤ 2 * n + 2 := by omega
              have h3_2n2 : 3 ≤ 2 * n + 2 := by omega
              have hY2n : Ysh (2 * n) = .zero := hY_supp (2 * n) (le_refl _)
              have hY2n1 : Ysh (2 * n + 1) = .zero := hY_supp (2 * n + 1) (by omega)
              have hY2n2 : Ysh (2 * n + 2) = .zero := hY_supp (2 * n + 2) (by omega)
              have hR2n1 : (loopAt k).2 (2 * n + 1) = .zero := hsuppR (2 * n + 1) (le_refl _)
              have htw0 : ∀ x : ℤ, (avizTW 0 x).2 = .zero := fun x => by unfold avizTW; simp
              have hcl0 : ∀ d : SD, sdAddClamped .zero d = d := fun d => by cases d <;> rfl
              simp only [h1_2n, h2_2n, h1_2n1, h2_2n1, h3_2n1, h1_2n2, h2_2n2, h3_2n2, ite_true,
                show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega,
                show 2 * n + 1 - 3 = 2 * n - 2 by omega,
                show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 2 - 2 = 2 * n by omega,
                show 2 * n + 2 - 3 = 2 * n - 1 by omega,
                hY2n, hY2n1, hY2n2, hR2n1, sdMulNeg_zero, SD.toInt, add_zero, htw0, hcl0]
              rfl
            · -- Non-top cell `j < 2 * n`!
              have hjne : j ≠ 2 * n := by omega
              have hjne12 : ¬ (j = 2 * n + 1 ∨ j = 2 * n + 2) := by omega
              simp only [htop, decide_false, Bool.false_eq_true, ite_false]
              conv_rhs => unfold srtDivStep srtFoldTop
              dsimp only
              simp only [hjne, hjne12, ite_false]
              erw [hadd_eq, hraw j]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
          · -- Below `off`: all neighbors in `[0, i]` are below `off`, so all `R, Y = .zero` → `r' = .zero`!
            have hnotTop : i.1 ≠ W - 1 := by omega
            have h1 : ¬ (off ≤ i.1 - 1) := by omega
            have h2 : ¬ (off ≤ i.1 - 2) := by omega
            have h3 : ¬ (off ≤ i.1 - 3) := by omega
            simp only [hoff, hnotTop, decide_false, Bool.false_eq_true, ite_false]
            have hzero1 : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 = .zero := by
              split_ifs <;> simp [h1]
            have hzero2 : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 = .zero := by
              split_ifs <;> simp [h2]
            have hzero3 : (if 3 ≤ i.1 then (if off ≤ i.1 - 3 then (loopAt k).2 (i.1 - 3 - off) else .zero,
                if off ≤ i.1 - 3 then Ysh (i.1 - 3 - off) else .zero, qArr k (i.1 - 3),
                decide (W - n + k ≤ i.1 - 3), decide (i.1 - 3 = W - 1), decide (i.1 - 3 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).1 = .zero := by
              split_ifs <;> simp [h3]
            have hzero1Y : (if 1 ≤ i.1 then (if off ≤ i.1 - 1 then (loopAt k).2 (i.1 - 1 - off) else .zero,
                if off ≤ i.1 - 1 then Ysh (i.1 - 1 - off) else .zero, qArr k (i.1 - 1),
                decide (W - n + k ≤ i.1 - 1), decide (i.1 - 1 = W - 1), decide (i.1 - 1 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 = .zero := by
              split_ifs <;> simp [h1]
            have hzero2Y : (if 2 ≤ i.1 then (if off ≤ i.1 - 2 then (loopAt k).2 (i.1 - 2 - off) else .zero,
                if off ≤ i.1 - 2 then Ysh (i.1 - 2 - off) else .zero, qArr k (i.1 - 2),
                decide (W - n + k ≤ i.1 - 2), decide (i.1 - 2 = W - 1), decide (i.1 - 2 = 0))
              else (SD.zero, SD.zero, SD.zero, false, false, false)).2.1 = .zero := by
              split_ifs <;> simp [h2]
            rw [hzero1, hzero2, hzero3, hzero1Y, hzero2Y]
            simp [avizTW, SD.toInt, sdAddClamped]
        exact Prod.ext hr_eq (Prod.ext rfl (Prod.ext hq_eq (Prod.ext hcnt_eq (Prod.ext rfl rfl))))
      · -- `n ≤ k`: `cntActive` at `W - 1` is `false` → `divUpdate` freezes!
        have hmink : min k n = n := by omega
        have hmink1 : min (k + 1) n = n := by omega
        have htop_act : (pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect
            divUpdate hW1 (divPipeInit n R₀ Ysh) k ⟨W - 1, by omega⟩).2.2.2.1 = false := by
          rw [ih ⟨W - 1, by omega⟩]
          simp [hmink, show ¬ (W - n + n ≤ W - 1 ∧ k ≤ n) by omega]
        have hsel_f : ∀ a b c, (divSelect
            (if h : 0 ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) then
              pipe8Spec (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
                (divPipeInit n R₀ Ysh) k ⟨((W : ℤ) - 1).toNat, by omega⟩
            else (SD.zero, SD.zero, SD.zero, false, false, false)) a b c).2 = false := by
          intro a b c
          simp only [htop_in, and_self, dite_true, htop_idx, divSelect, htop_act]
        simp only [divUpdate, hsel_f, Bool.not_false, ite_true, hmink1]
        have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
        simp only [hi_in, and_self, dite_true, Int.toNat_natCast, Fin.eta, ih i, hmink]
        have hno1 : ¬ (W - n + n ≤ i.1 ∧ k ≤ n) := by omega
        have hno2 : ¬ (W - n + n ≤ i.1 ∧ k + 1 ≤ n) := by omega
        simp [hno1, hno2]; omega
  -- Apply `pipe8_exact`!
  have hex := pipe8_exact (SD.zero, SD.zero, SD.zero, false, false, false) divSelect divUpdate hW1
    (divPipeInit n R₀ Ysh)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hex t]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    by_cases hle : t ≤ W - 1
    · simp [hle, pipe8Init]
    · simp only [hle, ite_false]
      by_cases hph1 : (t - (W - 1)) % 8 = 1
      · simp only [hph1, ite_true]
        set kk := (t - (W - 1) - 1) / 8
        have hkk : kk < n := by omega
        have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
        have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [htop_in, and_self, dite_true, htop_idx, hspec kk, show min kk n = kk by omega,
          divSelect, show W - n + kk ≤ W - 1 ∧ kk ≤ n by omega, decide_true]
      · simp [hph1]
  · rw [hex (8 * n + W)]
    unfold pipe8Exact isDone
    simp only [Nat.sub_zero]
    have hgt : ¬ (8 * n + W ≤ W - 1) := by omega
    have hdt : 8 * n + W - (W - 1) = 8 * n + 1 := by omega
    have hk_eq : (8 * n + 1 - 1) / 8 = n := by omega
    have hph1 : (8 * n + 1) % 8 = 1 := by omega
    have htop_in : (0 : ℤ) ≤ (W : ℤ) - 1 ∧ (W : ℤ) - 1 < (W : ℤ) := by omega
    have htop_idx : (⟨((W : ℤ) - 1).toNat, by omega⟩ : Fin W) = ⟨W - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [hgt, ite_false, hdt, hk_eq, hph1, ite_true, htop_in, and_self, dite_true, htop_idx,
      hspec n, min_self, divSelect, show ¬ (W - n + n ≤ W - 1 ∧ n ≤ n) by omega, decide_false]
  · -- `sdVal n Q = res.1`
    have hq_cell : ∀ i : Fin W, (syncRun step init (8 * n + W) i).val.2.2.1 = qArr n i.1 := by
      intro i
      rw [hex (8 * n + W)]; unfold pipe8Exact
      have hgt : ¬ (8 * n + W ≤ W - 1 - i.1) := by omega
      have hmin : min ((8 * n + W - (W - 1 - i.1) - 1) / 8 + 1) n = n := by omega
      have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
      simp [hgt, hi_in, hspec, hmin]
    have hsd : sdVal n (fun i => if h : i < W then (syncRun step init (8 * n + W) ⟨i, h⟩).val.2.2.1 else .zero) =
        sdVal n (qArr n) := by
      unfold sdVal; apply Finset.sum_congr rfl; intro i hi
      have hlt : i < W := by have := Finset.mem_range.mp hi; omega
      simp [hlt, hq_cell ⟨i, hlt⟩]
    rw [hsd, (hqArr_val n).1]
  · -- `R` at `[off, W)` equals `res.2`!
    intro j hj
    rw [hex (8 * n + W)]; unfold pipe8Exact
    have hgt : ¬ (8 * n + W ≤ W - 1 - (off + j)) := by omega
    have hmin : min ((8 * n + W - (W - 1 - (off + j)) - 1) / 8 + 1) n = n := by omega
    have hi_in : (0 : ℤ) ≤ ((off + j : ℕ) : ℤ) ∧ ((off + j : ℕ) : ℤ) < (W : ℤ) := by omega
    simp only [hgt, ite_false, hi_in, and_self, dite_true, Int.toNat_natCast, hspec, hmin,
      show off ≤ off + j by omega, ite_true, Nat.add_sub_cancel_left]
    rfl
  · -- `R` below `off` is `.zero`!
    intro i hi
    rw [hex (8 * n + W)]; unfold pipe8Exact
    have hgt : ¬ (8 * n + W ≤ W - 1 - i.1) := by omega
    have hmin : min ((8 * n + W - (W - 1 - i.1) - 1) / 8 + 1) n = n := by omega
    have hi_in : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (W : ℤ) := by omega
    simp [hgt, hi_in, hspec, hmin, show ¬ (off ≤ i.1) by omega]

end Gacs.Sec09.Interpreter
