import Gacs.Sec09.Univ.Defs

/-!
# Theorem 9.1, part 2: Stage 1 (program copier)

Stage 1 verification for `Univ.univMedium`: the single-head copier labels the program metadata
and tiles it across the computation interval (`univ_stage1_done`).

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

namespace Univ

/-! ### Stage 1 & Stage 2 Verification of `univMedium` -/

section UnivProof

variable {A : Type} [Fintype A] (M : ComputingMedium A) {N : ℕ} (hN : 2 ≤ N) (e : A ≃ Fin N)

lemma progLen_ge (hN : 2 ≤ N) : 153 ≤ progLen N := by
  unfold progLen
  have : 16 ≤ N ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
  omega

/-- Auxiliary: `inp` at interior `x ∈ [1, L * s - 1]` for `prog ++ X`. -/
lemma univ_inp_at {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) (x : ℕ) (hx1 : 1 ≤ x) (hxW : x < progLen N * s) (t : ℕ) :
    let prog := encodeProg M (by omega) e
    let η := univMedium.compTraj (prog ++ X) (progLen N * s)
    (η (x : ℤ) t).inp = (prog ++ X).getD (x - 1) .star ∧ (η (x : ℤ) t).inp ≠ .hash := by
  intro prog η
  have hpres : (η (x : ℤ) t).inp = (univMedium.compInit (prog ++ X) (progLen N * s) (x : ℤ)).inp :=
    univMedium.evolve_input_preserved _ _ t
  rw [hpres, ComputingMedium.compInit_interior _ _ (by omega) (by omega)]
  have hidx : ((x : ℤ) - 1).toNat = x - 1 := by omega
  rw [hidx]
  refine ⟨rfl, ?_⟩
  change (prog ++ X).getD (x - 1) .star ≠ .hash
  rw [List.getD_eq_getElem?_getD]
  cases h : (prog ++ X)[x - 1]? with
  | none => decide
  | some a =>
    have hmem := List.mem_of_getElem? h
    rw [List.mem_append] at hmem
    rcases hmem with hp | hXmem
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hlen : prog.length = progLen N := encodeProg_length M (by omega) e
      by_cases hlt : i < progLen N - 1
      · rcases encodeProg_lt_zero_or_one M (by omega) e i hlt with h0 | h1 <;>
          simp [prog, h0, h1]
      · have heq : i = progLen N - 1 := by omega
        subst heq
        have hlast := encodeProg_last M (by omega) e
        simp [prog, hlast]
    · exact hX a hXmem

/-- Once `s1.head = none` everywhere on `[1, W - 1]` and edge flags are set, `s1` is
permanently frozen and `fireWakeX = false` forever. -/
theorem univ_s1_frozen {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) (T : ℕ)
    (hEdge : ∀ x, 1 ≤ x → x < progLen N * s →
      let c := univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T
      c.s1.isLeftEdge = (x == 1) ∧ c.s1.isRightEdge = (x == progLen N * s - 1) ∧ c.s1.head = none) :
    ∀ (k : ℕ) (x : ℕ), 1 ≤ x → x < progLen N * s →
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) (T + k)).s1 =
      (univMedium.compTraj (encodeProg M (by omega) e ++ X) (progLen N * s) (x : ℤ) T).s1 := by
  set prog := encodeProg M (by omega) e
  set W := progLen N * s
  set η := univMedium.compTraj (prog ++ X) W
  intro k
  induction k with
  | zero => intro x _ _; rfl
  | succ m ih =>
    intro x hx1 hxW
    have hLge := progLen_ge (N := N) hN
    have hW2 : 2 ≤ W := by change 2 ≤ progLen N * s; nlinarith
    have hprev := ih x hx1 hxW
    have hxe := hEdge x hx1 hxW
    have hxin : (η (x : ℤ) (T + m)).inp ≠ .hash := (univ_inp_at M hN e hs hX x hx1 hxW (T + m)).2
    have hL_info : (η ((x : ℤ) - 1) (T + m)).inp = .hash ∨
        ((η ((x : ℤ) - 1) (T + m)).inp ≠ .hash ∧ (η ((x : ℤ) - 1) (T + m)).s1.head = none) := by
      by_cases hx1' : x = 1
      · left; subst hx1'
        have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0]; exact congrArg UnivCell.inp (univMedium.compTraj_wall_left (prog ++ X) W (T + m))
      · right
        have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        refine ⟨(univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T + m)).2, ?_⟩
        rw [ih (x - 1) (by omega) (by omega)]
        exact (hEdge (x - 1) (by omega) (by omega)).2.2
    have hR_info : (η ((x : ℤ) + 1) (T + m)).inp = .hash ∨
        ((η ((x : ℤ) + 1) (T + m)).inp ≠ .hash ∧ (η ((x : ℤ) + 1) (T + m)).s1.head = none) := by
      by_cases hxr : x + 1 = W
      · left
        have hW' : (x : ℤ) + 1 = (W : ℤ) := by omega
        rw [hW']; exact congrArg UnivCell.inp (univMedium.compTraj_wall_right (prog ++ X) W (T + m))
      · right
        have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        refine ⟨(univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T + m)).2, ?_⟩
        rw [ih (x + 1) (by omega) (by omega)]
        exact (hEdge (x + 1) (by omega) (by omega)).2.2
    have hLeq : ((η ((x : ℤ) - 1) (T + m)).inp == .hash) = (x == 1) := by
      by_cases hx1' : x = 1
      · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0, show η 0 (T + m) = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hne : (η ((x - 1 : ℕ) : ℤ) (T + m)).inp ≠ .hash :=
          (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) (T + m)).2
        simp [hx1', hne]
    have hReq : ((η ((x : ℤ) + 1) (T + m)).inp == .hash) = (x == W - 1) := by
      by_cases hxr : x = W - 1
      · subst hxr; have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
        rw [hW', show η (W : ℤ) (T + m) = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        have hne : (η ((x : ℤ) + 1) (T + m)).inp ≠ .hash := by
          rw [hcast]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) (T + m)).2
        simp [hxr, hne]
    rw [show T + (m + 1) = (T + m) + 1 by omega]
    have hstep : η (x : ℤ) ((T + m) + 1) = univTr (η ((x : ℤ) - 1) (T + m), η (x : ℤ) (T + m), η ((x : ℤ) + 1) (T + m)) :=
      evolveZ_succ univMedium.Tr _ (x : ℤ) (T + m)
    rw [hstep]
    dsimp only [univTr]
    simp only [hxin, ↓reduceIte]
    dsimp only [stepS1]
    rw [hprev, hLeq, hReq, hxe.1, hxe.2.1, hxe.2.2]
    have hcond : ¬ ((!(x == 1)) = true ∧ (η ((x : ℤ) - 1) (T + m)).inp = .hash) := by
      intro ⟨h1, h2⟩
      have : (x == 1) = true := by rw [← hLeq]; simp [h2]
      simp [this] at h1
    simp only [hcond, ↓reduceIte]
    have hfL : (if (η ((x : ℤ) - 1) (T + m)).inp = .hash then none
        else match (η ((x : ℤ) - 1) (T + m)).s1.head with
        | some h => match (s1Action (η ((x : ℤ) - 1) (T + m)).inp (η ((x : ℤ) - 1) (T + m)).s1 h).2.1 with
          | some (h', .right) => some h' | _ => none
        | none => none) = none := by
      rcases hL_info with h | ⟨hne, hhd⟩
      · simp [h]
      · simp [hne, hhd]
    have hfR : (if (η ((x : ℤ) + 1) (T + m)).inp = .hash then none
        else match (η ((x : ℤ) + 1) (T + m)).s1.head with
        | some h => match (s1Action (η ((x : ℤ) + 1) (T + m)).inp (η ((x : ℤ) + 1) (T + m)).s1 h).2.1 with
          | some (h', .left) => some h' | _ => none
        | none => none) = none := by
      rcases hR_info with h | ⟨hne, hhd⟩
      · simp [h]
      · simp [hne, hhd]
    erw [hfL, hfR]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
    cases hs1 : (η (x : ℤ) T).s1 with
    | mk il ir hd pm cp ifc ilc ist =>
      simp only [hs1] at hxe
      simp [hxe.1, hxe.2.1, hxe.2.2]

/-- Single-head Stage 1 invariant on `[1, W - 1]` (while Stage 2/3/4 remain completely quiescent). -/
private def S1Inv (X : List StdSym) (s t pos : ℕ) (h : S1Head)
    (pm : ℕ → Option ProgMeta) (cp fc lc st : ℕ → Bool) : Prop :=
  let prog := encodeProg M (by omega) e
  let L := progLen N
  let W := L * s
  let η := univMedium.compTraj (prog ++ X) W
  1 ≤ pos ∧ pos < W ∧
  ∀ x, 1 ≤ x → x < W →
    let c := η (x : ℤ) t
    c.out = .star ∧
    c.s1 = ⟨x == 1, x == W - 1, if x = pos then some h else none, pm x, cp x, fc x, lc x, st x⟩ ∧
    c.s2 = s2Blank ∧
    c.s3 = s3Blank ∧
    c.s4.colOut = .star ∧ c.s4.relSent = false ∧ c.s4.relR = false ∧
    c.s4.outPkt = none ∧ c.s4.padR = false ∧ c.s4.padL = none ∧
    (x ≠ L → c.s4.relPrev = false)

/-- Tick 1 satisfies `S1Inv` with head `.init true true .hdr0` at position `1`. -/
private theorem s1_tick_one {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) :
    S1Inv M hN e X s 1 1 (.init true true .hdr0)
      (fun _ => none) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) := by
  set prog := encodeProg M (by omega) e
  set W := progLen N * s
  have hLge := progLen_ge (N := N) hN
  have hW2 : 2 ≤ W := by change 2 ≤ progLen N * s; nlinarith
  refine ⟨by omega, by omega, ?_⟩
  intro x hx1 hxW
  have hxin := (univ_inp_at M hN e hs hX x hx1 hxW 0).2
  have h0L : (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp = .hash ↔ x = 1 := by
    constructor
    · intro h
      by_contra hne
      have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [hcast] at h
      exact (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) 0).2 h
    · intro h; subst h
      have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
      rw [h0, univMedium.compTraj_wall_left]; rfl
  have h0R : (univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0).inp = .hash ↔ x = W - 1 := by
    constructor
    · intro h
      by_contra hne
      have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
      rw [hcast] at h
      exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) 0).2 h
    · intro h; subst h
      have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      rw [hW', univMedium.compTraj_wall_right]; rfl
  have h0L_s : ∀ z : ℤ, (univMedium.compTraj (prog ++ X) W z 0).s1 = s1Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).s2 = s2Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).s3 = s3Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).s4 = s4Blank ∧
      (univMedium.compTraj (prog ++ X) W z 0).out = .star := by
    intro z
    unfold ComputingMedium.compTraj ComputingMedium.compInit
    simp only [evolveZ_zero]
    split_ifs <;> simp [univMedium, ComputingMedium.hashCell]
  have hLeq : ((univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp == .hash) = (x == 1) := by
    by_cases h : x = 1
    · rw [h0L.mpr h]; simp [h]
    · have hLh : (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp ≠ .hash := mt h0L.mp h
      simp [h, hLh]
  have hReq : ((univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0).inp == .hash) = (x == W - 1) := by
    by_cases h : x = W - 1
    · rw [h0R.mpr h]; simp [h]
    · have hRh : (univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0).inp ≠ .hash := mt h0R.mp h
      simp [h, hRh]
  have hstep : univMedium.compTraj (prog ++ X) W (x : ℤ) 1 =
      univTr (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0,
              univMedium.compTraj (prog ++ X) W (x : ℤ) 0,
              univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) 0
  dsimp only [S1Inv]
  rw [hstep]
  dsimp only [univTr]
  have hxin' : (univMedium.compTraj (prog ++ X) W (x : ℤ) 0).inp ≠ .hash := hxin
  simp only [hxin', ↓reduceIte]
  have hL0 := h0L_s ((x : ℤ) - 1)
  have hC0 := h0L_s (x : ℤ)
  have hR0 := h0L_s ((x : ℤ) + 1)
  have hs1eq : stepS1 (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0)
      (univMedium.compTraj (prog ++ X) W (x : ℤ) 0)
      (univMedium.compTraj (prog ++ X) W ((x : ℤ) + 1) 0) =
      (⟨x == 1, x == W - 1, if x = 1 then some (.init true true .hdr0) else none,
        none, false, false, false, false⟩, false) := by
    dsimp only [stepS1]
    rw [hL0.1, hC0.1, hR0.1, hLeq, hReq]
    by_cases hx1' : x = 1
    · rw [h0L.mpr hx1']; simp [s1Blank, hx1']
    · have hLh : (univMedium.compTraj (prog ++ X) W ((x : ℤ) - 1) 0).inp ≠ .hash := mt h0L.mp hx1'
      simp [s1Blank, hx1', hLh]
  rw [hs1eq]
  simp [stepS2, stepS3, stepS4, hL0.1, hL0.2.1, hL0.2.2.1, hL0.2.2.2.1, hL0.2.2.2.2,
    hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1, hC0.2.2.2.2,
    hR0.1, hR0.2.1, hR0.2.2.1, hR0.2.2.2.1,
    s1Blank, s2Blank, s3Blank, s4Blank, stepProbe, TapeMachine.applyOut, W]

/-- One-step generic move lemma for Stage 1: when `s1Action` at `pos` moves the head in
direction `dir ∈ {.left, .right}` staying inside `[1, W - 1]` with `fireWakeX = false`,
`S1Inv` advances by 1 tick cleanly! -/
private theorem s1_step_move {X : List StdSym} {s t pos : ℕ} {h h' : S1Head} {dir : MoveDir}
    {pm : ℕ → Option ProgMeta} {cp fc lc st : ℕ → Bool}
    {pm' : Option ProgMeta} {cp' fc' lc' st' : Bool}
    (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hinv : S1Inv M hN e X s t pos h pm cp fc lc st)
    (hdir : dir = .left ∨ dir = .right)
    (hnext : let nextPos := if dir = .left then pos - 1 else pos + 1
             1 ≤ nextPos ∧ nextPos < progLen N * s ∧
             (dir = .left → 1 < pos) ∧ (dir = .right → pos + 1 < progLen N * s))
    (hact : s1Action ((encodeProg M (by omega) e ++ X).getD (pos - 1) .star)
        ⟨pos == 1, pos == progLen N * s - 1, some h, pm pos, cp pos, fc pos, lc pos, st pos⟩ h =
        (⟨pos == 1, pos == progLen N * s - 1, none, pm', cp', fc', lc', st'⟩,
         some (h', dir), false))
    (hfc_only_L : ∀ x, 1 ≤ x → x < progLen N * s → x ≠ progLen N →
      (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) :
    S1Inv M hN e X s (t + 1) (if dir = .left then pos - 1 else pos + 1) h'
      (Function.update pm pos pm') (Function.update cp pos cp')
      (Function.update fc pos fc') (Function.update lc pos lc')
      (Function.update st pos st') := by
  set prog := encodeProg M (by omega) e
  set W := progLen N * s
  set η := univMedium.compTraj (prog ++ X) W
  obtain ⟨hpos1, hposW, hbody⟩ := hinv
  obtain ⟨hn1, hnW, hsafeL, hsafeR⟩ := hnext
  refine ⟨hn1, hnW, ?_⟩
  intro x hx1 hxW
  have hxin := (univ_inp_at M hN e hs hX x hx1 hxW t)
  have hC := hbody x hx1 hxW
  have hLeq : ((η ((x : ℤ) - 1) t).inp == .hash) = (x == 1) := by
    by_cases hx1' : x = 1
    · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
      rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      have hne : (η ((x - 1 : ℕ) : ℤ) t).inp ≠ .hash :=
        (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t).2
      simp [hx1', hne]
  have hReq : ((η ((x : ℤ) + 1) t).inp == .hash) = (x == W - 1) := by
    by_cases hxr : x = W - 1
    · subst hxr; have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
      have hne : (η ((x : ℤ) + 1) t).inp ≠ .hash := by
        rw [hcast]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t).2
      simp [hxr, hne]
  -- Neighbors' s2, s3, s4, out are blank/star
  have hnb_blank : ∀ z : ℤ, 0 ≤ z → z ≤ (W : ℤ) →
      (η z t).out = .star ∧ (η z t).s2 = s2Blank ∧ (η z t).s3 = s3Blank ∧
      (η z t).s4.colOut = .star ∧ (η z t).s4.relSent = false ∧ (η z t).s4.relR = false ∧
      (η z t).s4.outPkt = none ∧ (η z t).s4.padR = false ∧ (η z t).s4.padL = none := by
    intro z hz0 hzW
    by_cases hz : z = 0
    · subst hz; rw [show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell, s4Blank]
    · by_cases hzw : z = (W : ℤ)
      · subst hzw; rw [show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell, s4Blank]
      · have hcast : z = (z.toNat : ℤ) := by omega
        rw [hcast]
        have hb := hbody z.toNat (by omega) (by omega)
        exact ⟨hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
               hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
  have hLb := hnb_blank ((x : ℤ) - 1) (by omega) (by omega)
  have hCb := hnb_blank (x : ℤ) (by omega) (by omega)
  have hRb := hnb_blank ((x : ℤ) + 1) (by omega) (by omega)
  -- Compute `stepS1` cleanly
  have hs1 : stepS1 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) =
      (⟨x == 1, x == W - 1,
        if x = (if dir = .left then pos - 1 else pos + 1) then some h' else none,
        Function.update pm pos pm' x, Function.update cp pos cp' x,
        Function.update fc pos fc' x, Function.update lc pos lc' x,
        Function.update st pos st' x⟩, false) := by
    dsimp only [stepS1]
    rw [hLeq, hReq]
    have hnot_spawn : ¬ ((!(η (x : ℤ) t).s1.isLeftEdge) = true ∧ (η ((x : ℤ) - 1) t).inp = .hash) := by
      intro ⟨h1, h2⟩
      have hx1' : (x == 1) = true := by rw [← hLeq]; simp [h2]
      rw [hC.2.1] at h1; simp [hx1'] at h1
    simp only [hnot_spawn, ↓reduceIte]
    -- Compute `fromL`
    have hfromL : (if (η ((x : ℤ) - 1) t).inp = .hash then none
        else match (η ((x : ℤ) - 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) - 1) t).inp (η ((x : ℤ) - 1) t).s1 hd).2.1 with
          | some (h'', .right) => some h'' | _ => none
        | none => none) =
        if dir = .right ∧ x = pos + 1 then some h' else none := by
      by_cases hx1' : x = 1
      · subst hx1'
        have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        have hne0 : pos ≠ 0 := by omega
        rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
        simp [univMedium, ComputingMedium.hashCell, hne0]
      · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hLinp := univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t
        have hLs1 := (hbody (x - 1) (by omega) (by omega)).2.1
        rw [if_neg hLinp.2, hLs1]
        by_cases hxp : x = pos + 1
        · have heq : x - 1 = pos := by omega
          rw [hLinp.1, heq, if_pos rfl]
          have hact' : s1Action ((prog ++ X).getD (pos - 1) .star)
              ⟨pos == 1, pos == W - 1, some h, pm pos, cp pos, fc pos, lc pos, st pos⟩ h =
              (⟨pos == 1, pos == W - 1, none, pm', cp', fc', lc', st'⟩, some (h', dir), false) := hact
          dsimp only; rw [hact']
          rcases hdir with rfl | rfl <;> simp [hxp]
        · have hne : x - 1 ≠ pos := by omega
          simp [hne, hxp]
    -- Compute `fromR`
    have hfromR : (if (η ((x : ℤ) + 1) t).inp = .hash then none
        else match (η ((x : ℤ) + 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) + 1) t).inp (η ((x : ℤ) + 1) t).s1 hd).2.1 with
          | some (h'', .left) => some h'' | _ => none
        | none => none) =
        if dir = .left ∧ x + 1 = pos then some h' else none := by
      by_cases hxr : x + 1 = W
      · have hW' : (x : ℤ) + 1 = (W : ℤ) := by omega
        have hneW : ¬ (x + 1 = pos) := by omega
        rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell, hneW]
      · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hRinp := univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t
        have hRs1 := (hbody (x + 1) (by omega) (by omega)).2.1
        rw [if_neg hRinp.2, hRs1]
        by_cases hxp : x + 1 = pos
        · rw [hRinp.1, hxp, if_pos rfl]
          have hact' : s1Action ((prog ++ X).getD (pos - 1) .star)
              ⟨pos == 1, pos == W - 1, some h, pm pos, cp pos, fc pos, lc pos, st pos⟩ h =
              (⟨pos == 1, pos == W - 1, none, pm', cp', fc', lc', st'⟩, some (h', dir), false) := hact
          dsimp only; rw [hact']
          rcases hdir with rfl | rfl <;> simp
        · simp [hxp]
    erw [hfromL, hfromR]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
    -- Compute `ownS1` and combine heads
    have hhd_comb : (if dir = .right ∧ x = pos + 1 then some h' else none).orElse
        (fun _ => if dir = .left ∧ x + 1 = pos then some h' else none) =
        if x = (if dir = .left then pos - 1 else pos + 1) then some h' else none := by
      rcases hdir with rfl | rfl
      · have h1p := hsafeL rfl
        by_cases h : x = pos - 1
        · simp [h, Option.orElse]; omega
        · simp [h, show x + 1 ≠ pos by omega, Option.orElse]
      · by_cases h : x = pos + 1 <;> simp [h]
    rw [hhd_comb]
    by_cases hxp : x = pos
    · subst hxp
      rw [hC.2.1, if_pos rfl]
      dsimp only
      have hs1_id : S1State.mk ((x == 1) || (x == 1)) ((x == progLen N * s - 1) || (x == W - 1))
          (some h) (pm x) (cp x) (fc x) (lc x) (st x) =
          ⟨x == 1, x == W - 1, some h, pm x, cp x, fc x, lc x, st x⟩ := by
        simp [Bool.or_self, W]
      rw [hs1_id, hxin.1]
      have hact' : s1Action ((prog ++ X).getD (x - 1) .star)
          ⟨x == 1, x == W - 1, some h, pm x, cp x, fc x, lc x, st x⟩ h =
          (⟨x == 1, x == W - 1, none, pm', cp', fc', lc', st'⟩, some (h', dir), false) := hact
      rw [hact']
      simp [Function.update_self]
    · rw [hC.2.1, if_neg hxp]
      dsimp only
      simp [Function.update_of_ne hxp, Bool.or_self, W]
  have hstep : η (x : ℤ) (t + 1) = univTr (η ((x : ℤ) - 1) t, η (x : ℤ) t, η ((x : ℤ) + 1) t) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) t
  have hs2 : stepS2 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) false = s2Blank := by
    simp [stepS2, hLb.2.1, hCb.2.1, hRb.2.1, s2Blank]
  have hs3 : stepS3 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) = (s3Blank, none) := by
    simp [stepS3, hLb.2.2.1, hCb.2.1, hCb.2.2.1, hRb.2.1, hRb.2.2.1,
          s2Blank, s3Blank, stepProbe, wantCurBounce, wantHashBounce]
  have hη_eq : η (x : ℤ) (t + 1) =
      let (s4', out') := stepS4 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) none
      ⟨(η (x : ℤ) t).inp, TapeMachine.applyOut (η (x : ℤ) t).out out',
       ⟨x == 1, x == W - 1,
        if x = (if dir = .left then pos - 1 else pos + 1) then some h' else none,
        Function.update pm pos pm' x, Function.update cp pos cp' x,
        Function.update fc pos fc' x, Function.update lc pos lc' x,
        Function.update st pos st' x⟩,
       s2Blank, s3Blank, s4'⟩ := by
    rw [hstep]
    dsimp only [univTr]
    have hxin' : (η (x : ℤ) t).inp ≠ .hash := hxin.2
    simp only [hxin', ↓reduceIte, hs1, hs2, hs3]
  change (η (x : ℤ) (t + 1)).out = _ ∧
    (η (x : ℤ) (t + 1)).s1 = _ ∧
    (η (x : ℤ) (t + 1)).s2 = _ ∧
    (η (x : ℤ) (t + 1)).s3 = _ ∧
    (η (x : ℤ) (t + 1)).s4.colOut = _ ∧
    (η (x : ℤ) (t + 1)).s4.relSent = _ ∧
    (η (x : ℤ) (t + 1)).s4.relR = _ ∧
    (η (x : ℤ) (t + 1)).s4.outPkt = _ ∧
    (η (x : ℤ) (t + 1)).s4.padR = _ ∧
    (η (x : ℤ) (t + 1)).s4.padL = _ ∧
    (x ≠ progLen N → (η (x : ℤ) (t + 1)).s4.relPrev = _)
  rw [hη_eq]
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stepS4, hCb.1, hCb.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2, TapeMachine.applyOut]
  · simp [stepS4, hCb.2.2.2.1]
  · simp [stepS4, hCb.2.2.2.1, hCb.2.2.2.2.1]
  · simp [stepS4, hLb.2.2.2.2.2.1, hCb.2.2.2.1, hCb.2.2.2.2.1]
  · simp [stepS4, hCb.2.2.2.1, hRb.2.2.2.2.2.2.1]
  · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.1]
  · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2,
          hRb.2.2.2.2.2.2.2.2]
  · intro hneL
    have hprev : (η (x : ℤ) t).s4.relPrev = false := hC.2.2.2.2.2.2.2.2.2.2 hneL
    have hCs1 : (η (x : ℤ) t).s1 = ⟨x == 1, x == W - 1, if x = pos then some h else none, pm x, cp x, fc x, lc x, st x⟩ := hC.2.1
    have hnot : ¬ (fc x = true ∧ (pm x).any (·.isEnd) = true) := hfc_only_L x hx1 hxW hneL
    dsimp only [stepS4]
    rw [hCs1, hprev, hLb.2.2.2.2.2.1]
    simp only [Bool.false_or, Bool.and_false, Bool.or_false]
    by_cases h1 : (pm x).isSome = true ∧ st x = false ∧ (pm x).any (·.isEnd) = true ∧ fc x = true
    · exact absurd ⟨h1.2.2.2, h1.2.2.1⟩ hnot
    · cases hpm : pm x <;> cases hst : st x <;> cases hfc : fc x <;> simp_all

/-- Final step of Stage 1: `.goCol1End` at `pos = L` vanishes and fires `s2.wakeX := true` at `L`. -/
private theorem s1_step_finish {X : List StdSym} {s t : ℕ}
    {pm : ℕ → Option ProgMeta} {cp fc lc st : ℕ → Bool}
    (hs : 2 ≤ s) (hX : ∀ a ∈ X, a ≠ .hash)
    (hinv : S1Inv M hN e X s t (progLen N) .goCol1End pm cp fc lc st)
    (hpmL : pm (progLen N) = some (expectedMeta M (by omega) e (progLen N - 1)))
    (hfcL : fc (progLen N) = true) (hstL : st (progLen N) = false)
    (hfc_only_L : ∀ x, 1 ≤ x → x < progLen N * s → x ≠ progLen N →
      (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) :
    let prog := encodeProg M (by omega) e
    let W := progLen N * s
    let η := univMedium.compTraj (prog ++ X) W
    ∀ x, 1 ≤ x → x < W →
      let c := η (x : ℤ) (t + 1)
      c.out = .star ∧
      c.s1 = ⟨x == 1, x == W - 1, none, pm x, cp x, fc x, lc x, st x⟩ ∧
      c.s2 = ⟨x == progLen N, none, none, none, none, none⟩ ∧
      c.s3 = s3Blank ∧
      c.s4 = ⟨.star, x == progLen N, false, false, none, false, none⟩ := by
  intro prog W η x hx1 hxW
  set L := progLen N
  obtain ⟨_, _, hbody⟩ := hinv
  have hLge := progLen_ge (N := N) hN
  have hxin := univ_inp_at M hN e hs hX x hx1 hxW t
  have hC := hbody x hx1 hxW
  have hLeq : ((η ((x : ℤ) - 1) t).inp == .hash) = (x == 1) := by
    by_cases hx1' : x = 1
    · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
      rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      have hne : (η ((x : ℤ) - 1) t).inp ≠ .hash := by
        rw [hcast]; exact (univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t).2
      simp [hx1', hne]
  have hReq : ((η ((x : ℤ) + 1) t).inp == .hash) = (x == W - 1) := by
    by_cases hxr : x = W - 1
    · subst hxr; have hW' : ((W - 1 : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
      simp [univMedium, ComputingMedium.hashCell]
    · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
      have hne : (η ((x : ℤ) + 1) t).inp ≠ .hash := by
        rw [hcast]; exact (univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t).2
      simp [hxr, hne]
  have hnb_blank : ∀ z : ℤ, 0 ≤ z → z ≤ (W : ℤ) →
      (η z t).out = .star ∧ (η z t).s2 = s2Blank ∧ (η z t).s3 = s3Blank ∧
      (η z t).s4.colOut = .star ∧ (η z t).s4.relSent = false ∧ (η z t).s4.relR = false ∧
      (η z t).s4.outPkt = none ∧ (η z t).s4.padR = false ∧ (η z t).s4.padL = none := by
    intro z hz0 hzW
    by_cases hz : z = 0
    · subst hz; rw [show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
      simp [univMedium, ComputingMedium.hashCell, s4Blank]
    · by_cases hzw : z = (W : ℤ)
      · subst hzw; rw [show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell, s4Blank]
      · have hcast : z = (z.toNat : ℤ) := by omega
        rw [hcast]
        have hb := hbody z.toNat (by omega) (by omega)
        exact ⟨hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
               hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
  have hLb := hnb_blank ((x : ℤ) - 1) (by omega) (by omega)
  have hCb := hnb_blank (x : ℤ) (by omega) (by omega)
  have hRb := hnb_blank ((x : ℤ) + 1) (by omega) (by omega)
  have hpmL_end : (pm L).any (·.isEnd) = true := by
    rw [hpmL]; unfold expectedMeta; simp [L]
  have hs1 : stepS1 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) =
      (⟨x == 1, x == W - 1, none, pm x, cp x, fc x, lc x, st x⟩, x == L) := by
    dsimp only [stepS1]
    rw [hLeq, hReq]
    have hnot_spawn : ¬ ((!(η (x : ℤ) t).s1.isLeftEdge) = true ∧ (η ((x : ℤ) - 1) t).inp = .hash) := by
      intro ⟨h1, h2⟩
      have hx1' : (x == 1) = true := by rw [← hLeq]; simp [h2]
      rw [hC.2.1] at h1; simp [hx1'] at h1
    simp only [hnot_spawn, ↓reduceIte]
    have hfromL : (if (η ((x : ℤ) - 1) t).inp = .hash then none
        else match (η ((x : ℤ) - 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) - 1) t).inp (η ((x : ℤ) - 1) t).s1 hd).2.1 with
          | some (h'', .right) => some h'' | _ => none
        | none => none) = none := by
      by_cases hx1' : x = 1
      · subst hx1'; have h0 : (((1 : ℕ) : ℤ) - 1) = 0 := by omega
        rw [h0, show η 0 t = univMedium.hashCell from univMedium.compTraj_wall_left _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hLinp := univ_inp_at M hN e hs hX (x - 1) (by omega) (by omega) t
        have hLs1 := (hbody (x - 1) (by omega) (by omega)).2.1
        rw [if_neg hLinp.2, hLs1]
        by_cases hxp : x - 1 = L
        · rw [hxp, if_pos rfl]; simp [s1Action, hpmL_end]
        · simp [hxp]
    have hfromR : (if (η ((x : ℤ) + 1) t).inp = .hash then none
        else match (η ((x : ℤ) + 1) t).s1.head with
        | some hd => match (s1Action (η ((x : ℤ) + 1) t).inp (η ((x : ℤ) + 1) t).s1 hd).2.1 with
          | some (h'', .left) => some h'' | _ => none
        | none => none) = none := by
      by_cases hxr : x + 1 = W
      · have hW' : (x : ℤ) + 1 = (W : ℤ) := by omega
        rw [hW', show η (W : ℤ) t = univMedium.hashCell from univMedium.compTraj_wall_right _ _ _]
        simp [univMedium, ComputingMedium.hashCell]
      · have hcast : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hRinp := univ_inp_at M hN e hs hX (x + 1) (by omega) (by omega) t
        have hRs1 := (hbody (x + 1) (by omega) (by omega)).2.1
        rw [if_neg hRinp.2, hRs1]
        by_cases hxp : x + 1 = L
        · rw [hxp, if_pos rfl]; simp [s1Action, hpmL_end]
        · simp [hxp]
    erw [hfromL, hfromR]  -- erw: cross-module matcher (see Gacs/Sec09.lean)
    by_cases hxp : x = L
    · subst hxp; rw [hC.2.1, if_pos rfl]; simp [s1Action, hpmL_end, Bool.or_self, W]
    · rw [hC.2.1, if_neg hxp]; simp [hxp, Bool.or_self, W]
  have hstep : η (x : ℤ) (t + 1) = univTr (η ((x : ℤ) - 1) t, η (x : ℤ) t, η ((x : ℤ) + 1) t) :=
    evolveZ_succ univMedium.Tr _ (x : ℤ) t
  have hs2 : stepS2 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) (x == L) =
      ⟨x == L, none, none, none, none, none⟩ := by
    simp [stepS2, hLb.2.1, hCb.2.1, hRb.2.1, s2Blank]
  have hs3 : stepS3 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) = (s3Blank, none) := by
    simp [stepS3, hLb.2.2.1, hCb.2.1, hCb.2.2.1, hRb.2.1, hRb.2.2.1,
          s2Blank, s3Blank, stepProbe, wantCurBounce, wantHashBounce]
  have hη_eq : η (x : ℤ) (t + 1) =
      let (s4', out') := stepS4 (η ((x : ℤ) - 1) t) (η (x : ℤ) t) (η ((x : ℤ) + 1) t) none
      ⟨(η (x : ℤ) t).inp, TapeMachine.applyOut (η (x : ℤ) t).out out',
       ⟨x == 1, x == W - 1, none, pm x, cp x, fc x, lc x, st x⟩,
       ⟨x == L, none, none, none, none, none⟩, s3Blank, s4'⟩ := by
    rw [hstep]
    dsimp only [univTr]
    have hxin' : (η (x : ℤ) t).inp ≠ .hash := hxin.2
    simp only [hxin', ↓reduceIte, hs1, hs2, hs3]
  change (η (x : ℤ) (t + 1)).out = _ ∧
    (η (x : ℤ) (t + 1)).s1 = _ ∧
    (η (x : ℤ) (t + 1)).s2 = _ ∧
    (η (x : ℤ) (t + 1)).s3 = _ ∧
    (η (x : ℤ) (t + 1)).s4 = _
  rw [hη_eq]
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp [stepS4, hCb.1, hCb.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2, TapeMachine.applyOut]
  · ext
    · simp [stepS4, hCb.2.2.2.1]
    · dsimp only [stepS4]
      have hCs1 : (η (x : ℤ) t).s1 = ⟨x == 1, x == W - 1, if x = L then some .goCol1End else none, pm x, cp x, fc x, lc x, st x⟩ := hC.2.1
      rw [hCs1, hLb.2.2.2.2.2.1]
      simp only [Bool.and_false, Bool.or_false]
      by_cases hxp : x = L
      · subst hxp; simp [hpmL, hfcL, hstL, expectedMeta, L]
      · have hprev : (η (x : ℤ) t).s4.relPrev = false := hC.2.2.2.2.2.2.2.2.2.2 hxp
        have hnot := hfc_only_L x hx1 hxW hxp
        rw [hprev]
        simp only [Bool.false_or]
        have hbeq : (x == L) = false := beq_false_of_ne hxp
        rw [hbeq]
        cases hpm : pm x <;> cases hst : st x <;> cases hfc : fc x <;> simp_all
    · simp [stepS4, hCb.2.2.2.1, hCb.2.2.2.2.1]
    · simp [stepS4, hLb.2.2.2.2.2.1, hCb.2.2.2.1, hCb.2.2.2.2.1]
    · simp [stepS4, hCb.2.2.2.1, hRb.2.2.2.2.2.2.1]
    · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.1]
    · simp [stepS4, hLb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.1, hCb.2.2.2.2.2.2.2.2,
            hRb.2.2.2.2.2.2.2.2]

set_option maxHeartbeats 800000 in
/-- **Stage 1 Completion Theorem:** There exists `T₁ ≤ (2 * L^2 + 6 * L) * s` such that at tick `T₁`,
every cell `x ∈ [1, L * s - 1]` holds its exact periodic `expectedMeta ((x - 1) % L)` and
colony-boundary flags (`isFirstCol`, `isLastCol`, `isStub`), `s1.head = none` everywhere
(so `s1` is permanently frozen), `s2.wakeX x = (x == L)` (triggering Stage 2), `s3 = s3Blank`,
`s4.relPrev x = (x == L)`, and `out = .star`. -/
theorem univ_stage1_done {X : List StdSym} {s : ℕ} (hs : 2 ≤ s)
    (hX : ∀ a ∈ X, a ≠ .hash) :
    let prog := encodeProg M (by omega) e
    let L := progLen N
    let W := L * s
    let η := univMedium.compTraj (prog ++ X) W
    ∃ T₁ : ℕ, T₁ ≤ (2 * L ^ 2 + 6 * L) * s ∧
      ∀ x, 1 ≤ x → x < W →
        let c := η (x : ℤ) T₁
        c.out = .star ∧
        c.s1 = ⟨x == 1, x == W - 1, none,
                some (expectedMeta M (by omega) e ((x - 1) % L)),
                decide (x ≤ W - 1 - L),
                decide (x ≤ L),
                decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L),
                decide ((s - 1) * L < x)⟩ ∧
        c.s2 = ⟨x == L, none, none, none, none, none⟩ ∧
        c.s3 = s3Blank ∧
        c.s4 = ⟨.star, x == L, false, false, none, false, none⟩ := by
  intro prog L W η
  have hL_def : L = progLen N := rfl
  have hW_def : W = L * s := rfl
  have hLge : 153 ≤ L := progLen_ge (N := N) hN
  have hW_gt_2L : 2 * L ≤ W := by rw [hW_def]; nlinarith
  have hW_split : W = (s - 1) * L + L := by
    rw [hW_def, mul_comm L s, Nat.sub_mul, one_mul]
    have : L ≤ s * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hW_split2 : (s - 1) * L = (s - 2) * L + L := by
    rw [show s - 1 = (s - 2) + 1 by omega, Nat.add_mul, one_mul]
  have hprog_len : prog.length = L := encodeProg_length M (by omega) e
  have hget_prog : ∀ u (hu : u < L), (prog ++ X).getD u .star = prog[u]'(by rw [hprog_len]; omega) := by
    intro u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hprog_len]; omega),
        List.getElem?_eq_getElem (by rw [hprog_len]; omega)]
    rfl
  -- Reusable left-walk helper for `.seekL` over `copied = false` interior cells (`pos - d ≥ 1`)
  have hseekL_walk : ∀ (d t pos : ℕ) (pm : ℕ → Option ProgMeta) (cp fc lc st : ℕ → Bool),
      1 ≤ pos - d → d < pos → pos < W →
      (∀ z, pos - d < z → z ≤ pos → cp z = false) →
      (∀ x, 1 ≤ x → x < W → x ≠ L → (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) →
      S1Inv M hN e X s t pos .seekL pm cp fc lc st →
      S1Inv M hN e X s (t + d) (pos - d) .seekL pm cp fc lc st := by
    intro d
    induction d with
    | zero => intro t pos pm cp fc lc st _ _ _ _ _ hinv; simpa using hinv
    | succ d' ih =>
      intro t pos pm cp fc lc st h1 h2 h3 hcp hfc hinv
      have hmid := ih t pos pm cp fc lc st (by omega) (by omega) h3
        (fun z hz1 hz2 => hcp z (by omega) hz2) hfc hinv
      have hpos' : 1 < pos - d' := by omega
      have hcp' : cp (pos - d') = false := hcp (pos - d') (by omega) (by omega)
      have hne1 : (pos - d' == 1) = false := beq_false_of_ne (by omega)
      have hstep := s1_step_move M hN e hs hX hmid (Or.inl rfl)
        ⟨by simp; omega, by simp; change pos - d' - 1 < W; omega,
         fun _ => hpos', fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have h1' : cp (pos - d') ≠ true := by simp [hcp']
          have h2' : (pos - d' == 1) ≠ true := by simp [hne1]
          simp only [h1', h2']
          rfl) hfc
      have hcp_upd : Function.update cp (pos - d') false = cp := by
        funext z; by_cases h : z = pos - d' <;> simp [h, hcp']
      simp only [Function.update_eq_self, hcp_upd] at hstep
      simpa [show t + (d' + 1) = t + d' + 1 by omega, show pos - (d' + 1) = pos - d' - 1 by omega] using hstep
  -- Reusable right-walk helper for `.carryR m` over `pmeta ≠ none` cells
  have hcarryR_walk : ∀ (d t pos : ℕ) (m : ProgMeta) (pm : ℕ → Option ProgMeta) (cp fc lc st : ℕ → Bool),
      1 ≤ pos → pos + d < W →
      (∀ z, pos ≤ z → z < pos + d → (pm z).isSome = true) →
      (∀ x, 1 ≤ x → x < W → x ≠ L → (fc x = true ∧ (pm x).any (·.isEnd) = true) → False) →
      S1Inv M hN e X s t pos (.carryR m) pm cp fc lc st →
      S1Inv M hN e X s (t + d) (pos + d) (.carryR m) pm cp fc lc st := by
    intro d
    induction d with
    | zero => intro t pos m pm cp fc lc st _ _ _ _ hinv; simpa using hinv
    | succ d' ih =>
      intro t pos m pm cp fc lc st h1 h2 hpm hfc hinv
      have hmid := ih t pos m pm cp fc lc st h1 (by omega) (fun z hz1 hz2 => hpm z hz1 (by omega)) hfc hinv
      have hpm' : (pm (pos + d')).isSome = true := hpm (pos + d') (by omega) (by omega)
      have hstep := s1_step_move M hN e hs hX hmid (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change pos + d' + 1 < W; omega,
         fun h => by simp at h, fun _ => by change pos + d' + 1 < W; omega⟩
        (by dsimp only [s1Action]; rw [hpm']; simp only [↓reduceIte]; rfl) hfc
      simpa [show t + (d' + 1) = t + d' + 1 by omega, show pos + (d' + 1) = pos + d' + 1 by omega,
             Function.update_eq_self] using hstep
  -- Pass 1A: `.init` walks `1 → L`
  have hpass1A : ∀ u ≤ L - 1,
      S1Inv M hN e X s (1 + u) (1 + u)
        (.init (u % 2 == 0) (u % (2 * N) == 0) (slotKindOf (u / (2 * N))))
        (fun x => if x ≤ u then some (expectedMeta M (by omega) e (x - 1)) else none)
        (fun _ => false) (fun x => decide (x ≤ u)) (fun _ => false) (fun _ => false) := by
    intro u
    induction u with
    | zero =>
      intro _
      have h1 := s1_tick_one M hN e hs hX
      refine ⟨h1.1, h1.2.1, ?_⟩
      intro x hx1 hxW
      have hx := h1.2.2 x hx1 hxW
      have hne0 : ¬ (x ≤ 0) := by omega
      simpa [hne0, slotKindOf] using hx
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : k < L - 1 := by omega
      have hkl : k < prog.length := by rw [hprog_len]; omega
      have hget : (prog ++ X).getD ((1 + k) - 1) .star = prog[k]'hkl := by
        simpa using hget_prog k (by omega)
      have hzo := encodeProg_lt_zero_or_one M (by omega) e k hlt
      have hne_star : prog[k]'hkl ≠ .star := by rcases hzo with h0 | h1 <;> simp [prog, h0, h1]
      have hend_iff : ((!(k % 2 == 0)) && (prog[k]'hkl == .one)) = ((k + 1) % (2 * N) == 0) := by
        have hslot := encodeProg_getElem_lt M (by omega) e k hlt
        change ((!(k % 2 == 0)) && ((encodeProg M (by omega) e)[k]'hkl == .one)) = _
        rw [hslot, encodeSlot_getElem N _ (k % (2 * N)) (Nat.mod_lt _ (by omega))]
        have hmod2 : (k % (2 * N)) % 2 = k % 2 := Nat.mod_mod_of_dvd k ⟨N, rfl⟩
        by_cases hev : k % 2 = 0
        · have hnot0 : ¬ ((k + 1) % (2 * N) = 0) := by
            intro h0
            have : (k + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans ⟨N, rfl⟩ (Nat.dvd_iff_mod_eq_zero.mpr h0))
            omega
          simp [hev, hnot0]
        · have hmod_ne : ¬ ((k % (2 * N)) % 2 = 0) := by omega
          simp only [hmod_ne, ↓reduceDIte]
          have hdiv_iff : ((k % (2 * N)) / 2 + 1 = N) ↔ ((k + 1) % (2 * N) = 0) := by
            have hrem_odd : k % (2 * N) % 2 = 1 := by omega
            have hrem_lt : k % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
            have hnext : (k + 1) % (2 * N) = (k % (2 * N) + 1) % (2 * N) := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * N by omega)]
            rw [hnext]
            constructor
            · intro h; have : k % (2 * N) + 1 = 2 * N := by omega
              rw [this, Nat.mod_self]
            · intro h
              by_cases hlt' : k % (2 * N) + 1 < 2 * N
              · rw [Nat.mod_eq_of_lt hlt'] at h; omega
              · omega
          by_cases hlast : (k % (2 * N)) / 2 + 1 = N
          · have h0 := hdiv_iff.mp hlast; simp [hev, hlast, h0]
          · have h0 : ¬ ((k + 1) % (2 * N) = 0) := mt hdiv_iff.mpr hlast
            have hz : (StdSym.zero == StdSym.one) = false := rfl
            simp only [hlast, ↓reduceIte, hz, Bool.and_false, beq_false_of_ne h0]
      have hsk_next : (if ((!(k % 2 == 0)) && (prog[k]'hkl == .one)) then
          (slotKindOf (k / (2 * N))).next else slotKindOf (k / (2 * N))) =
          slotKindOf ((k + 1) / (2 * N)) := by
        rw [hend_iff]
        by_cases h0 : (k + 1) % (2 * N) = 0
        · have hdiv : (k + 1) / (2 * N) = k / (2 * N) + 1 := by
            have hdm := Nat.div_add_mod (k + 1) (2 * N)
            have hdm0 := Nat.div_add_mod k (2 * N)
            have hlt0 := Nat.mod_lt k (show 0 < 2 * N by omega)
            have hlt1 : k / (2 * N) < (k + 1) / (2 * N) := by
              by_contra hle; push_neg at hle
              have : (2 * N) * ((k + 1) / (2 * N)) ≤ (2 * N) * (k / (2 * N)) := Nat.mul_le_mul_left _ hle
              omega
            have hle1 : (k + 1) / (2 * N) ≤ k / (2 * N) + 1 := by
              by_contra hgt; push_neg at hgt
              have : (2 * N) * (k / (2 * N) + 2) ≤ (2 * N) * ((k + 1) / (2 * N)) := Nat.mul_le_mul_left _ (by omega)
              nlinarith
            omega
          rw [hdiv, ← slotKindOf_succ]; simp [h0]
        · have hdiv : (k + 1) / (2 * N) = k / (2 * N) := by
            have hdm := Nat.div_add_mod (k + 1) (2 * N)
            have hdm0 := Nat.div_add_mod k (2 * N)
            have hlt0 := Nat.mod_lt k (show 0 < 2 * N by omega)
            have hlt1 := Nat.mod_lt (k + 1) (show 0 < 2 * N by omega)
            have hle1 : (k + 1) / (2 * N) ≤ k / (2 * N) := by
              by_contra hgt
              have : (2 * N) * (k / (2 * N) + 1) ≤ (2 * N) * ((k + 1) / (2 * N)) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [Nat.mul_succ] at this; omega
            have hle2 : k / (2 * N) ≤ (k + 1) / (2 * N) := Nat.div_le_div_right (by omega)
            omega
          simp [h0, hdiv]
      have hev_next : (!(k % 2 == 0)) = ((k + 1) % 2 == 0) := by
        by_cases h : k % 2 = 0
        · simp [h, show (k + 1) % 2 = 1 by omega]
        · simp [h, show (k + 1) % 2 = 0 by omega]
      have hfc_ok : ∀ x, 1 ≤ x → x < W → x ≠ L →
          (decide (x ≤ k) = true ∧ (if x ≤ k then some (expectedMeta M (by omega) e (x - 1)) else none).any (·.isEnd) = true) →
          False := by
        intro x hx1 hxW _ ⟨h1, h2⟩
        have hxk : x ≤ k := of_decide_eq_true h1
        simp only [hxk, ↓reduceIte, Option.any_some] at h2
        unfold expectedMeta at h2
        simp [show x - 1 < progLen N - 1 by omega] at h2
      have hstep := s1_step_move M hN e hs hX hprev (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change 1 + k + 1 < W; omega,
         fun h => by simp at h, fun _ => by change 1 + k + 1 < W; omega⟩
        (by
          rw [hget]
          dsimp only [s1Action]
          simp only [hne_star, ↓reduceIte]
          rw [hsk_next, hend_iff, hev_next])
        hfc_ok
      -- Rewrite updated functions to match induction target
      have hpm_eq : Function.update (fun x => if x ≤ k then some (expectedMeta M (by omega) e (x - 1)) else none)
          (1 + k) (some ⟨(prog[k]'hkl == .one), (1 + k == 1), false, (k % 2 == 0), (k % (2 * N) == 0),
            slotKindOf (k / (2 * N))⟩) =
          (fun x => if x ≤ k + 1 then some (expectedMeta M (by omega) e (x - 1)) else none) := by
        funext x
        by_cases hxk : x = 1 + k
        · subst hxk
          simp only [Function.update_self, show 1 + k ≤ k + 1 by omega, ↓reduceIte, expectedMeta,
            show 1 + k - 1 = k by omega, show k < progLen N - 1 by omega, ↓reduceDIte]
          congr 1; congr 1
          by_cases h0 : k = 0 <;> simp [h0]
        · rw [Function.update_of_ne hxk]
          by_cases hle : x ≤ k
          · simp [hle, show x ≤ k + 1 by omega]
          · simp [hle, show ¬ (x ≤ k + 1) by omega]
      have hfc_eq : Function.update (fun x => decide (x ≤ k)) (1 + k) true =
          (fun x => decide (x ≤ k + 1)) := by
        funext x; by_cases hxk : x = 1 + k <;> simp [hxk] <;> omega
      rw [hpm_eq, hfc_eq] at hstep
      simpa [show 1 + (k + 1) = 1 + k + 1 by omega, Function.update_eq_self] using hstep
  -- Step at `pos = L` (`inp = .star`) finishes Pass 1A
  have h1A_end := hpass1A (L - 1) (le_refl _)
  have h1A_done : S1Inv M hN e X s (1 + L) (L - 1) .seekL
      (fun x => if x ≤ L then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
      (fun _ => false) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
    have hgetL : (prog ++ X).getD ((1 + (L - 1)) - 1) .star = .star := by
      have h1 := hget_prog (L - 1) (by omega)
      rw [show (1 + (L - 1)) - 1 = L - 1 by omega, h1]
      exact encodeProg_last M (by omega) e
    have hfc_ok : ∀ x, 1 ≤ x → x < W → x ≠ L →
        (decide (x ≤ L - 1) = true ∧
          (if x ≤ L - 1 then some (expectedMeta M (by omega) e (x - 1)) else none).any (·.isEnd) = true) →
        False := by
      intro x hx1 hxW _ ⟨h1, h2⟩
      have hxk : x ≤ L - 1 := of_decide_eq_true h1
      simp only [hxk, ↓reduceIte, Option.any_some] at h2
      unfold expectedMeta at h2; simp [show x - 1 < progLen N - 1 by omega] at h2
    have hstep := s1_step_move M hN e hs hX h1A_end (Or.inl rfl)
      ⟨by simp; omega, by simp; change L - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by rw [hgetL]; simp only [s1Action, ↓reduceIte]; rfl) hfc_ok
    have hpm_eq : Function.update (fun x => if x ≤ L - 1 then some (expectedMeta M (by omega) e (x - 1)) else none)
        (1 + (L - 1)) (some ⟨false, false, true, false, false, .colEnd⟩) =
        (fun x => if x ≤ L then some (expectedMeta M (by omega) e ((x - 1) % L)) else none) := by
      funext x
      by_cases hxl : x = L
      · subst hxl
        have h1L : 1 + (L - 1) = L := by omega
        rw [h1L, Function.update_self]
        simp [expectedMeta, Nat.mod_eq_of_lt (show L - 1 < L by omega), hL_def]
      · rw [Function.update_of_ne (by omega)]
        by_cases hle : x ≤ L - 1
        · simp [hle, show x ≤ L by omega, Nat.mod_eq_of_lt (show x - 1 < L by omega)]
        · simp [hle, show ¬ (x ≤ L) by omega]
    have hfc_eq : Function.update (fun x => decide (x ≤ L - 1)) (1 + (L - 1)) true =
        (fun x => decide (x ≤ L)) := by
      funext x; by_cases hxl : x = L <;> simp [show 1 + (L - 1) = L by omega, hxl] <;> omega
    rw [hpm_eq, hfc_eq] at hstep
    simpa [show 1 + L = 1 + (L - 1) + 1 by omega, show 1 + (L - 1) - 1 = L - 1 by omega,
           Function.update_eq_self] using hstep
  -- Helper: `fc x = decide (x ≤ L)` only has `isEnd = true` at `x = L`!
  have hfc_only_L : ∀ (k : ℕ) (x : ℕ), 1 ≤ x → x < W → x ≠ L →
      (decide (x ≤ L) = true ∧
        (if x ≤ L + k then some (expectedMeta M (by omega) e ((x - 1) % L)) else none).any (·.isEnd) = true) →
      False := by
    intro k x hx1 hxW hneL ⟨h1, h2⟩
    have hxl : x ≤ L := of_decide_eq_true h1
    have hle : x ≤ L + k := by omega
    simp only [hle, ↓reduceIte, Option.any_some] at h2
    rw [Nat.mod_eq_of_lt (by omega : x - 1 < L)] at h2
    unfold expectedMeta at h2
    simp [show x - 1 < progLen N - 1 by omega] at h2
  -- Pass 1B: periodic copy loop (`k` cells copied, `1 ≤ k ≤ W - 1 - L - 1`)
  -- Round 0 (`k = 0 → k = 1`)
  have hcopy1 : S1Inv M hN e X s (1 + L + (2 * L - 1)) L .seekL
      (fun x => if x ≤ L + 1 then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
      (fun x => decide (x ≤ 1)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
    have hw1 := hseekL_walk (L - 2) (1 + L) (L - 1) _ _ _ _ _
      (by omega) (by omega) (by omega) (fun _ _ _ => rfl) (hfc_only_L 0) h1A_done
    rw [show L - 1 - (L - 2) = 1 by omega] at hw1
    have hpick1 := s1_step_move M hN e hs hX hw1 (Or.inr rfl)
      ⟨by simp, by simp; change 2 < W; omega, fun h => by simp at h, fun _ => by change 2 < W; omega⟩
      (by dsimp only [s1Action]; simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl) (hfc_only_L 0)
    have hpick1' : S1Inv M hN e X s (1 + L + (L - 2) + 1) 2
        (.carryR (expectedMeta M (by omega) e 0))
        (fun x => if x ≤ L then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (fun x => decide (x = 1)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
      have hcp_eq : Function.update (fun _ : ℕ => false) 1 true = fun x => decide (x = 1) := by
        funext x; by_cases h : x = 1 <;> simp [h]
      simp only [Function.update_eq_self] at hpick1
      rw [hcp_eq] at hpick1
      have hhd_eq : ((if 1 ≤ L + 0 then some (expectedMeta M (by omega) e ((1 - 1) % L)) else none).getD defaultMeta) =
          expectedMeta M (by omega) e 0 := by simp [show (1 : ℕ) ≤ L by omega]
      rw [hhd_eq] at hpick1
      simpa [show MoveDir.right ≠ .left by decide] using hpick1
    have hw2 := hcarryR_walk (L - 1) (1 + L + (L - 2) + 1) 2 (expectedMeta M (by omega) e 0) _ _ _ _ _
      (by omega) (by omega) (fun z hz1 hz2 => by simp [show z ≤ L by omega]) (hfc_only_L 0) hpick1'
    rw [show 2 + (L - 1) = L + 1 by omega] at hw2
    have hneR : (L + 1 == progLen N * s - 1) = false := beq_false_of_ne (by change L + 1 ≠ W - 1; omega)
    have hpm_none0 : (if L + 1 ≤ L + 0 then some (expectedMeta M (by omega) e ((L + 1 - 1) % L)) else none) = none := by
      simp
    have hwr := s1_step_move M hN e hs hX hw2 (Or.inl rfl)
      ⟨by simp; omega, by simp; change L + 1 - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by dsimp only [s1Action]; rw [hpm_none0, Option.isSome_none, hneR]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) (hfc_only_L 0)
    have hpm_eq : Function.update (fun x => if x ≤ L + 0 then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (L + 1) (some (expectedMeta M (by omega) e 0)) =
        (fun x => if x ≤ L + 1 then some (expectedMeta M (by omega) e ((x - 1) % L)) else none) := by
      funext x; by_cases hx : x = L + 1
      · subst hx; simp [Function.update_self]
      · rw [Function.update_of_ne hx]
        by_cases h : x ≤ L <;> simp [h, show x ≤ L + 1 ↔ x ≤ L by omega]
    simp only [Function.update_eq_self, ↓reduceIte] at hwr
    rw [hpm_eq] at hwr
    refine ⟨by omega, by change L < W; omega, ?_⟩
    intro x hx1 hxW
    have hx := hwr.2.2 x hx1 hxW
    have hcp_x : decide (x = 1) = decide (x ≤ 1) := by by_cases h : x = 1 <;> simp [h] <;> omega
    dsimp only at hx
    rw [hcp_x] at hx
    simpa [show 1 + L + (2 * L - 1) = 1 + L + (L - 2) + 1 + (L - 1) + 1 by omega,
           show L + 1 - 1 = L by omega] using hx
  -- Rounds `1 ≤ k ≤ W - 2 - L` (`L + k < W - 1`)
  have hcopy_loop : ∀ k, 1 ≤ k → k ≤ W - 2 - L →
      S1Inv M hN e X s (1 + L + (2 * L - 1) + (k - 1) * (2 * L + 1)) (L + k - 1) .seekL
        (fun x => if x ≤ L + k then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (fun x => decide (x ≤ k)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
    intro k hk1 hkW
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk0 : k' = 0
      · subst hk0; simpa using hcopy1
      · have hprev := ih (by omega) (by omega)
        have hw1 := hseekL_walk (L - 1) _ (L + k' - 1) _ _ _ _ _
          (by omega) (by omega) (by omega)
          (fun z hz1 hz2 => by simp [show ¬ (z ≤ k') by omega]) (hfc_only_L k') hprev
        rw [show L + k' - 1 - (L - 1) = k' by omega] at hw1
        have hstep_p := s1_step_move M hN e hs hX hw1 (Or.inr rfl)
          ⟨by dsimp; omega, by simp; change k' + 1 < W; omega,
           fun h => by simp at h, fun _ => by change k' + 1 < W; omega⟩
          (by simp only [s1Action, show k' ≤ k' from le_refl _, decide_true, ↓reduceIte]; rfl) (hfc_only_L k')
        simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_p
        have hstep_c := s1_step_move M hN e hs hX hstep_p (Or.inr rfl)
          ⟨by dsimp; omega, by simp; change k' + 1 + 1 < W; omega,
           fun h => by simp at h, fun _ => by change k' + 1 + 1 < W; omega⟩
          (by dsimp only [s1Action]) (hfc_only_L k')
        simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_c
        have hhd_c : ((if k' + 1 ≤ L + k' then some (expectedMeta M (by omega) e ((k' + 1 - 1) % L)) else none).getD defaultMeta) =
            expectedMeta M (by omega) e (k' % L) := by simp [show k' + 1 ≤ L + k' by omega]
        rw [hhd_c] at hstep_c
        have hcp_upd : ∀ x, 1 ≤ x → x < W →
            Function.update (Function.update (fun y => decide (y ≤ k')) k' true) (k' + 1) true x = decide (x ≤ k' + 1) := by
          intro x _ _; by_cases h : x = k' + 1 <;> by_cases h' : x = k' <;> simp [h, h'] <;> omega
        have hstep_c' : S1Inv M hN e X s
            (1 + L + (2 * L - 1) + (k' - 1) * (2 * L + 1) + (L - 1) + 1 + 1) (k' + 2)
            (.carryR (expectedMeta M (by omega) e (k' % L)))
            (fun x => if x ≤ L + k' then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
            (fun x => decide (x ≤ k' + 1)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
          refine ⟨by omega, by change k' + 2 < W; omega, ?_⟩
          intro x hx1 hxW
          have hx := hstep_c.2.2 x hx1 hxW
          dsimp only at hx
          rw [hcp_upd x hx1 hxW] at hx
          simpa [show k' + 1 + 1 = k' + 2 by omega] using hx
        have hw2 := hcarryR_walk (L - 1) _ (k' + 2) (expectedMeta M (by omega) e (k' % L)) _ _ _ _ _
          (by omega) (by omega) (fun z hz1 hz2 => by simp [show z ≤ L + k' by omega]) (hfc_only_L k') hstep_c'
        rw [show k' + 2 + (L - 1) = L + k' + 1 by omega] at hw2
        have hneR : (L + k' + 1 == progLen N * s - 1) = false :=
          beq_false_of_ne (by change L + k' + 1 ≠ W - 1; omega)
        have hpm_none_k : (if L + k' + 1 ≤ L + k' then some (expectedMeta M (by omega) e ((L + k' + 1 - 1) % L)) else none) = none := by
          simp
        have hwr := s1_step_move M hN e hs hX hw2 (Or.inl rfl)
          ⟨by simp; omega, by simp; change L + k' + 1 - 1 < W; omega,
           fun _ => by omega, fun h => by simp at h⟩
          (by dsimp only [s1Action]; rw [hpm_none_k, Option.isSome_none, hneR]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) (hfc_only_L k')
        simp only [Function.update_eq_self, ↓reduceIte] at hwr
        have hpm_eq : Function.update
            (fun x => if x ≤ L + k' then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
            (L + k' + 1) (some (expectedMeta M (by omega) e (k' % L))) =
            (fun x => if x ≤ L + (k' + 1) then some (expectedMeta M (by omega) e ((x - 1) % L)) else none) := by
          funext x; by_cases hx : x = L + k' + 1
          · subst hx
            have hmod : (L + k' + 1 - 1) % L = k' % L := by
              rw [show L + k' + 1 - 1 = k' + L by omega, Nat.add_mod_right]
            simp [Function.update_self, hmod]
          · rw [Function.update_of_ne hx]
            by_cases h : x ≤ L + k' <;> simp [h, show x ≤ L + (k' + 1) ↔ x ≤ L + k' by omega]
        rw [hpm_eq] at hwr
        have ht_eq : 1 + L + (2 * L - 1) + (k' + 1 - 1) * (2 * L + 1) =
            1 + L + (2 * L - 1) + (k' - 1) * (2 * L + 1) + (L - 1) + 1 + 1 + (L - 1) + 1 := by
          rw [show k' + 1 - 1 = (k' - 1) + 1 by omega, Nat.add_mul, one_mul]; omega
        rw [ht_eq, show L + (k' + 1) - 1 = L + k' + 1 - 1 by omega]
        exact hwr
  -- Final copy round `k = W - 2 - L` writes cell `W - 1` (`isRightEdge = true`), enters `.markStub` at `W - 2`!
  let kLast := W - 2 - L
  have hcopy_pre := hcopy_loop kLast (by omega) (le_refl _)
  let tCopyPre := 1 + L + (2 * L - 1) + (kLast - 1) * (2 * L + 1)
  have hcopy_done : S1Inv M hN e X s (tCopyPre + (2 * L + 1)) (W - 2) .markStub
      (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
      (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
      (fun _ => false) (fun x => decide (x = W - 1)) := by
    have hw1 := hseekL_walk (L - 1) tCopyPre (L + kLast - 1) _ _ _ _ _
      (by omega) (by omega) (by omega)
      (fun z hz1 hz2 => by simp [show ¬ (z ≤ kLast) by omega]) (hfc_only_L kLast) hcopy_pre
    rw [show L + kLast - 1 - (L - 1) = kLast by omega] at hw1
    have hstep_p := s1_step_move M hN e hs hX hw1 (Or.inr rfl)
      ⟨by dsimp; omega, by simp; change kLast + 1 < W; omega,
       fun h => by simp at h, fun _ => by change kLast + 1 < W; omega⟩
      (by simp only [s1Action, show kLast ≤ kLast from le_refl _, decide_true, ↓reduceIte]; rfl) (hfc_only_L kLast)
    simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_p
    have hstep_c := s1_step_move M hN e hs hX hstep_p (Or.inr rfl)
      ⟨by dsimp; omega, by simp; change kLast + 1 + 1 < W; omega,
       fun h => by simp at h, fun _ => by change kLast + 1 + 1 < W; omega⟩
      (by dsimp only [s1Action]) (hfc_only_L kLast)
    simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep_c
    have hhd_c : ((if kLast + 1 ≤ L + kLast then some (expectedMeta M (by omega) e ((kLast + 1 - 1) % L)) else none).getD defaultMeta) =
        expectedMeta M (by omega) e (kLast % L) := by simp [show kLast + 1 ≤ L + kLast by omega]
    rw [hhd_c] at hstep_c
    have hcp_upd : ∀ x, 1 ≤ x → x < W →
        Function.update (Function.update (fun y => decide (y ≤ kLast)) kLast true) (kLast + 1) true x = decide (x ≤ W - 1 - L) := by
      intro x _ _; by_cases h : x = kLast + 1 <;> by_cases h' : x = kLast <;> simp [h, h', kLast] <;> omega
    have hstep_c' : S1Inv M hN e X s (tCopyPre + (L - 1) + 1 + 1) (kLast + 2)
        (.carryR (expectedMeta M (by omega) e (kLast % L)))
        (fun x => if x ≤ L + kLast then some (expectedMeta M (by omega) e ((x - 1) % L)) else none)
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L)) (fun _ => false) (fun _ => false) := by
      refine ⟨by omega, by change kLast + 2 < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep_c.2.2 x hx1 hxW
      dsimp only at hx
      rw [hcp_upd x hx1 hxW] at hx
      simpa [show kLast + 1 + 1 = kLast + 2 by omega] using hx
    have hw2 := hcarryR_walk (L - 1) _ (kLast + 2) (expectedMeta M (by omega) e (kLast % L)) _ _ _ _ _
      (by omega) (by omega) (fun z hz1 hz2 => by simp [show z ≤ L + kLast by omega]) (hfc_only_L kLast) hstep_c'
    rw [show kLast + 2 + (L - 1) = W - 1 by omega] at hw2
    have hpm_none_last : (if W - 1 ≤ L + kLast then some (expectedMeta M (by omega) e ((W - 1 - 1) % L)) else none) = none := by
      simp [show ¬ (W - 1 ≤ L + kLast) by omega]
    have hwr := s1_step_move M hN e hs hX hw2 (Or.inl rfl)
      ⟨by simp; omega, by simp; change W - 1 - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by dsimp only [s1Action]; rw [hpm_none_last, Option.isSome_none, show (W - 1 == progLen N * s - 1) = true by dsimp [W]; exact beq_self_eq_true _]; rfl) (hfc_only_L kLast)
    simp only [Function.update_eq_self, ↓reduceIte] at hwr
    refine ⟨by omega, by change W - 2 < W; omega, ?_⟩
    intro x hx1 hxW
    have hx := hwr.2.2 x hx1 hxW
    have hpm_x : Function.update
        (fun y => if y ≤ L + kLast then some (expectedMeta M (by omega) e ((y - 1) % L)) else none)
        (W - 1) (some (expectedMeta M (by omega) e (kLast % L))) x =
        some (expectedMeta M (by omega) e ((x - 1) % L)) := by
      by_cases h : x = W - 1
      · subst h
        have hmod : (W - 1 - 1) % L = kLast % L := by
          rw [show W - 1 - 1 = kLast + L by omega, Nat.add_mod_right]
        simp [Function.update_self, hmod]
      · rw [Function.update_of_ne h]
        have hxle : x ≤ L + kLast := by change x < W at hxW; omega
        simp [hxle]
    have hst_x : Function.update (fun _ : ℕ => false) (W - 1) true x = decide (x = W - 1) := by
      by_cases h : x = W - 1 <;> simp [h]
    have ht_eq : tCopyPre + (2 * L + 1) = tCopyPre + (L - 1) + 1 + 1 + (L - 1) + 1 := by omega
    simpa [ht_eq, show W - 1 - 1 = W - 2 by omega, hpm_x, hst_x] using hx
  -- Helper: `fc` invariant with full `pmeta`
  have hfc_full : ∀ x, 1 ≤ x → x < W → x ≠ L →
      (decide (x ≤ L) = true ∧ (some (expectedMeta M (by omega) e ((x - 1) % L))).any (·.isEnd) = true) →
      False := by
    intro x hx1 hxW hneL ⟨h1, h2⟩
    have hxl : x ≤ L := of_decide_eq_true h1
    simp only [Option.any_some] at h2
    rw [Nat.mod_eq_of_lt (by omega : x - 1 < L)] at h2
    unfold expectedMeta at h2; simp [show x - 1 < progLen N - 1 by omega] at h2
  -- Helper: `isEnd` of `expectedMeta ((x - 1) % L)` holds iff `L ∣ x` (for `1 ≤ x < W`)
  have hisEnd_iff : ∀ x, 1 ≤ x → x < W →
      (expectedMeta M (by omega) e ((x - 1) % L)).isEnd = decide (x % L = 0) := by
    intro x hx1 _
    unfold expectedMeta
    have hlt : (x - 1) % L < L := Nat.mod_lt _ (by omega)
    have hiff : ((x - 1) % L = L - 1) ↔ (x % L = 0) := by
      have hx1' : x = (x - 1) + 1 := by omega
      constructor
      · intro h
        rw [hx1', Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < L by omega),
            show L - 1 + 1 = L by omega, Nat.mod_self]
      · intro h
        have h0 := Nat.div_add_mod x L
        rw [h, add_zero] at h0
        have hq : 1 ≤ x / L := by nlinarith
        have hx' : x - 1 = L * (x / L - 1) + (L - 1) := by
          have : L * (x / L) = L * (x / L - 1) + L := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hx', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases h : (x - 1) % L < progLen N - 1
    · have hne : x % L ≠ 0 := by intro h0; have := hiff.mpr h0; omega
      simp [h, hne]
    · have heq : (x - 1) % L = L - 1 := by omega
      simp [h, hiff.mp heq]
  -- Helper: `isStart` of `expectedMeta ((x - 1) % L)` holds iff `(x - 1) % L = 0`
  have hisStart_iff : ∀ x, 1 ≤ x → x < W →
      (expectedMeta M (by omega) e ((x - 1) % L)).isStart = decide ((x - 1) % L = 0) := by
    intro x _ _
    unfold expectedMeta
    have hlt : (x - 1) % L < L := Nat.mod_lt _ (by omega)
    by_cases h : (x - 1) % L < progLen N - 1
    · simp only [h, ↓reduceDIte]
      by_cases h0 : (x - 1) % L = 0 <;> simp [h0]
    · have hne : (x - 1) % L ≠ 0 := by omega
      simp [h, hne]
  -- Pass 1C-1: `.markStub` walks left `L - 2` steps from `W - 2` down to `(s - 1) * L`
  let tStub0 := tCopyPre + (2 * L + 1)
  have hstub_loop : ∀ d ≤ L - 2,
      S1Inv M hN e X s (tStub0 + d) (W - 2 - d) .markStub
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun _ => false) (fun x => decide (W - 1 - d ≤ x)) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by omega, by change W - 2 - 0 < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hcopy_done.2.2 x hx1 hxW
      change x < W at hxW
      have heq : decide (x = W - 1) = decide (W - 1 - 0 ≤ x) := by
        by_cases h : x = W - 1
        · simp [h]
        · simp [h, show ¬ (W - 1 ≤ x) by omega]
      simpa [heq] using hx
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hnot_end : (expectedMeta M (by omega) e ((W - 2 - d' - 1) % L)).isEnd = false := by
        rw [hisEnd_iff (W - 2 - d') (by omega) (by omega)]
        have hrem : (W - 2 - d') % L ≠ 0 := by
          have hW_eq : W - 2 - d' = L * (s - 1) + (L - 2 - d') := by
            have : (s - 1) * L = L * (s - 1) := mul_comm _ _
            omega
          rw [hW_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hrem]
      have hstep := s1_step_move M hN e hs hX hprev (Or.inl rfl)
        ⟨by simp; omega, by simp; change W - 2 - d' - 1 < W; omega,
         fun _ => by omega, fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isEnd) (some (expectedMeta M (by omega) e ((W - 2 - d' - 1) % L))) = false := by
            rw [Option.any_some, hnot_end]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, ↓reduceIte] at hstep
      refine ⟨by omega, by change W - 2 - (d' + 1) < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep.2.2 x hx1 hxW
      have hst_x : Function.update (fun y => decide (W - 1 - d' ≤ y)) (W - 2 - d') true x =
          decide (W - 1 - (d' + 1) ≤ x) := by
        by_cases h : x = W - 2 - d' <;> simp [h] <;> omega
      rw [hst_x] at hx
      simpa [show tStub0 + (d' + 1) = tStub0 + d' + 1 by omega,
             show W - 2 - (d' + 1) = W - 2 - d' - 1 by omega] using hx
  -- Step at `(s - 1) * L` (`isEnd = true`) switches to `.markLast`!
  have hstub_end := hstub_loop (L - 2) (le_refl _)
  have hW_sub : W - 2 - (L - 2) = (s - 1) * L := by omega
  have hW_sub1 : W - 1 - (L - 2) = (s - 1) * L + 1 := by omega
  have hlast_start : S1Inv M hN e X s (tStub0 + (L - 2) + 1) ((s - 1) * L - 1) .markLast
      (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
      (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
      (fun x => decide ((s - 1) * L ≤ x ∧ x ≤ (s - 1) * L))
      (fun x => decide ((s - 1) * L < x)) := by
    rw [hW_sub] at hstub_end
    have hisE : (expectedMeta M (by omega) e (((s - 1) * L - 1) % L)).isEnd = true := by
      rw [hisEnd_iff ((s - 1) * L) (by omega) (by omega)]
      simp [Nat.mul_mod_left]
    have hstep := s1_step_move M hN e hs hX hstub_end (Or.inl rfl)
      ⟨by simp; omega, by simp; change (s - 1) * L - 1 < W; omega,
       fun _ => by omega, fun h => by simp at h⟩
      (by
        dsimp only [s1Action]
        have hcond : Option.any (fun x => x.isEnd) (some (expectedMeta M (by omega) e (((s - 1) * L - 1) % L))) = true := by
          rw [Option.any_some, hisE]
        rw [hcond]; simp only [↓reduceIte]; rfl) hfc_full
    simp only [Function.update_eq_self, ↓reduceIte] at hstep
    refine ⟨by omega, by change (s - 1) * L - 1 < W; omega, ?_⟩
    intro x hx1 hxW
    have hx := hstep.2.2 x hx1 hxW
    have hlc_x : Function.update (fun _ : ℕ => false) ((s - 1) * L) true x =
        decide ((s - 1) * L ≤ x ∧ x ≤ (s - 1) * L) := by
      by_cases h : x = (s - 1) * L <;> simp [h] <;> omega
    have hst_x : decide (W - 1 - (L - 2) ≤ x) = decide ((s - 1) * L < x) := by
      rw [hW_sub1]; by_cases h : (s - 1) * L < x <;> simp [h] <;> omega
    dsimp only at hx
    rw [hlc_x, hst_x] at hx
    exact hx
  -- Pass 1C-2: `.markLast` walks left `L - 2` steps from `(s - 1) * L - 1` down to `(s - 2) * L + 1`
  let tLast0 := tStub0 + (L - 2) + 1
  have hlast_loop : ∀ d ≤ L - 2,
      S1Inv M hN e X s (tLast0 + d) ((s - 1) * L - 1 - d) .markLast
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun x => decide ((s - 1) * L - d ≤ x ∧ x ≤ (s - 1) * L))
        (fun x => decide ((s - 1) * L < x)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hlast_start
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hnotS : (expectedMeta M (by omega) e (((s - 1) * L - 1 - d' - 1) % L)).isStart = false := by
        rw [hisStart_iff ((s - 1) * L - 1 - d') (by omega) (by omega)]
        have hrem : ((s - 1) * L - 1 - d' - 1) % L ≠ 0 := by
          rw [show (s - 1) * L - 1 - d' - 1 = (s - 2) * L + (L - 2 - d') by omega,
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [hrem]
      have hstep := s1_step_move M hN e hs hX hprev (Or.inl rfl)
        ⟨by simp; omega, by simp; change (s - 1) * L - 1 - d' - 1 < W; omega,
         fun _ => by omega, fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isStart) (some (expectedMeta M (by omega) e (((s - 1) * L - 1 - d' - 1) % L))) = false := by
            rw [Option.any_some, hnotS]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, ↓reduceIte] at hstep
      refine ⟨by omega, by change (s - 1) * L - 1 - (d' + 1) < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep.2.2 x hx1 hxW
      have hlc_x : Function.update (fun y => decide ((s - 1) * L - d' ≤ y ∧ y ≤ (s - 1) * L))
          ((s - 1) * L - 1 - d') true x =
          decide ((s - 1) * L - (d' + 1) ≤ x ∧ x ≤ (s - 1) * L) := by
        by_cases h : x = (s - 1) * L - 1 - d'
        · subst h; simp only [Function.update_self, true_eq_decide_iff]; omega
        · rw [Function.update_of_ne h]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      rw [hlc_x] at hx
      simpa [show tLast0 + (d' + 1) = tLast0 + d' + 1 by omega,
             show (s - 1) * L - 1 - (d' + 1) = (s - 1) * L - 1 - d' - 1 by omega] using hx
  -- Step at `(s - 2) * L + 1` (`isStart = true`) leads to `.goCol1End` at cell `2`!
  have hlast_end := hlast_loop (L - 2) (le_refl _)
  have hpos_s2 : (s - 1) * L - 1 - (L - 2) = (s - 2) * L + 1 := by omega
  have hlc_s2 : ∀ x, Function.update
      (fun y => decide ((s - 1) * L - (L - 2) ≤ y ∧ y ≤ (s - 1) * L))
      ((s - 2) * L + 1) true x = decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L) := by
    have hLsub : (s - 1) * L - (L - 2) = (s - 2) * L + 2 := by rw [hW_split2]; omega
    intro x; rw [hLsub]
    by_cases h : x = (s - 2) * L + 1
    · subst h; simp only [Function.update_self, true_eq_decide_iff]; omega
    · rw [Function.update_of_ne h]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  have hreach_goCol1 : ∃ tG : ℕ, tG ≤ tLast0 + (L - 2) + 1 + (s - 2) * L ∧
      S1Inv M hN e X s tG 2 .goCol1End
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
        (fun x => decide ((s - 1) * L < x)) := by
    rw [hpos_s2] at hlast_end
    have hisS : (expectedMeta M (by omega) e (((s - 2) * L + 1 - 1) % L)).isStart = true := by
      rw [hisStart_iff ((s - 2) * L + 1) (by omega) (by omega)]
      simp [Nat.mul_mod_left]
    by_cases hs2 : s = 2
    · have hpos1 : (s - 2) * L + 1 = 1 := by simp [hs2]
      have hstep := s1_step_move M hN e hs hX hlast_end (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change (s - 2) * L + 1 + 1 < W; omega,
         fun h => by simp at h, fun _ => by change (s - 2) * L + 1 + 1 < W; omega⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isStart) (some (expectedMeta M (by omega) e (((s - 2) * L + 1 - 1) % L))) = true := by
            rw [Option.any_some, hisS]
          have hleft1 : (((s - 2) * L + 1) == 1) = true := by rw [hpos1]; rfl
          rw [hcond, hleft1]; simp only [↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hstep
      refine ⟨tLast0 + (L - 2) + 1, by omega, by omega, by change 2 < W; omega, ?_⟩
      intro x hx1 hxW
      have hx := hstep.2.2 x hx1 hxW
      rw [hlc_s2 x, hpos1] at hx
      exact hx
    · have hs3 : 1 ≤ s - 2 := by omega
      have hs2L_ge : L ≤ (s - 2) * L := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ (s - 2) * L := Nat.mul_le_mul_right L hs3
      have hne1 : ((s - 2) * L + 1 == 1) = false := beq_false_of_ne (by omega)
      have hstep := s1_step_move M hN e hs hX hlast_end (Or.inl rfl)
        ⟨by simp; omega, by simp; change (s - 2) * L + 1 - 1 < W; omega,
         fun _ => by omega, fun h => by simp at h⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isStart) (some (expectedMeta M (by omega) e (((s - 2) * L + 1 - 1) % L))) = true := by
            rw [Option.any_some, hisS]
          rw [hcond, hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, ↓reduceIte] at hstep
      have hgoH0 : S1Inv M hN e X s (tLast0 + (L - 2) + 1) ((s - 2) * L) .goHomeL
          (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
          (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
          (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
          (fun x => decide ((s - 1) * L < x)) := by
        refine ⟨by omega, by change (s - 2) * L < W; omega, ?_⟩
        intro x hx1 hxW
        have hx := hstep.2.2 x hx1 hxW
        rw [hlc_s2 x] at hx
        exact hx
      have hhome_walk : ∀ d ≤ (s - 2) * L - 1,
          S1Inv M hN e X s (tLast0 + (L - 2) + 1 + d) ((s - 2) * L - d) .goHomeL
            (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
            (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
            (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
            (fun x => decide ((s - 1) * L < x)) := by
        intro d
        induction d with
        | zero => intro _; simpa using hgoH0
        | succ d' ih =>
          intro hd
          have hprev := ih (by omega)
          have hne1' : ((s - 2) * L - d' == 1) = false := beq_false_of_ne (by omega)
          have hst' := s1_step_move M hN e hs hX hprev (Or.inl rfl)
            ⟨by simp; omega, by simp; change (s - 2) * L - d' - 1 < W; omega,
             fun _ => by omega, fun h => by simp at h⟩
            (by dsimp only [s1Action]; rw [hne1']; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
          simp only [Function.update_eq_self, ↓reduceIte] at hst'
          simpa [show tLast0 + (L - 2) + 1 + (d' + 1) = tLast0 + (L - 2) + 1 + d' + 1 by omega,
                 show (s - 2) * L - (d' + 1) = (s - 2) * L - d' - 1 by omega] using hst'
      have hat1 := hhome_walk ((s - 2) * L - 1) (le_refl _)
      rw [show (s - 2) * L - ((s - 2) * L - 1) = 1 by omega] at hat1
      have hturn := s1_step_move M hN e hs hX hat1 (Or.inr rfl)
        ⟨by simp, by simp; change 2 < W; omega, fun h => by simp at h, fun _ => by change 2 < W; omega⟩
        (by dsimp only [s1Action]; simp only [beq_self_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hturn
      refine ⟨tLast0 + (L - 2) + 1 + ((s - 2) * L - 1) + 1, by omega, ?_⟩
      simpa using hturn
  -- Pass 1C-3: `.goCol1End` walks right `L - 2` steps from `2` to `L`, then `s1_step_finish`!
  obtain ⟨tG, htG_le, hgoG⟩ := hreach_goCol1
  have hcol1_walk : ∀ d ≤ L - 2,
      S1Inv M hN e X s (tG + d) (2 + d) .goCol1End
        (fun x => some (expectedMeta M (by omega) e ((x - 1) % L)))
        (fun x => decide (x ≤ W - 1 - L)) (fun x => decide (x ≤ L))
        (fun x => decide ((s - 2) * L < x ∧ x ≤ (s - 1) * L))
        (fun x => decide ((s - 1) * L < x)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hgoG
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hnotE : (expectedMeta M (by omega) e ((2 + d' - 1) % L)).isEnd = false := by
        rw [hisEnd_iff (2 + d') (by omega) (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]; simp
      have hst' := s1_step_move M hN e hs hX hprev (Or.inr rfl)
        ⟨by dsimp; omega, by simp; change 2 + d' + 1 < W; omega,
         fun h => by simp at h, fun _ => by change 2 + d' + 1 < W; omega⟩
        (by
          dsimp only [s1Action]
          have hcond : Option.any (fun x => x.isEnd) (some (expectedMeta M (by omega) e ((2 + d' - 1) % L))) = false := by
            rw [Option.any_some, hnotE]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) hfc_full
      simp only [Function.update_eq_self, show MoveDir.right ≠ .left by decide, ↓reduceIte] at hst'
      simpa [show tG + (d' + 1) = tG + d' + 1 by omega,
             show 2 + (d' + 1) = 2 + d' + 1 by omega] using hst'
  have hatL := hcol1_walk (L - 2) (le_refl _)
  rw [show 2 + (L - 2) = L by omega] at hatL
  have hfin := s1_step_finish M hN e hs hX hatL
    (by simp [hL_def])
    (by simp [hL_def])
    (by
      have hnot : ¬ ((s - 1) * L < L) := by
        have : L ≤ (s - 1) * L := by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (s - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
      simp only [decide_eq_false_iff_not]; rw [← hL_def]; exact hnot) hfc_full
  refine ⟨tG + (L - 2) + 1, ?_, hfin⟩
  have h1 : kLast ≤ L * s := by dsimp [kLast]; omega
  have h2 : (kLast - 1) * (2 * L + 1) ≤ (L * s) * (2 * L + 1) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (s - 2) * L ≤ L * s := by omega
  have h5 : 8 * L ≤ 4 * L * s := by nlinarith
  have h7 : (L * s) * (2 * L + 1) + L * s + 4 * L * s = (2 * L ^ 2 + 6 * L) * s := by ring
  dsimp [tLast0, tStub0, tCopyPre] at htG_le
  omega

end UnivProof

end Univ

end Gacs.Sec09
