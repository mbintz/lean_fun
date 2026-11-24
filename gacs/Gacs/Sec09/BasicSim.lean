import Gacs.Sec09.Mail

/-!
# Section 9.3: Basic block simulation (Theorem 9.3)

Gács, §9.3, pp. 90–97.

* Condition 9.20 (`Cond9_20`) and satisfiability of its parameters (`exists_selfSim_params`).
* `BasicSimCell`, the encoding `ϕ_*` / `ϕ^*` of Definition 9.19 (`basicSimBlockCode`), and the
  simulating transition function `basicSimTr` (Algorithms 9.3–9.7: Retrieve, Eval, Update).
* One work period is exact (`basicSim_one_period`); Theorem 9.3 Part 1 (`theorem_9_3_sim`) and
  Part 2 (`theorem_9_3_self_sim`).

Status caveats: `theorem_9_3_sim` assumes (`hUniv_eval`) that `Univ` computes `Tr₂` within the
exact Cpt-track layout instead of deriving this from Theorems 9.1–9.2, and `Cond9_20` is not
used by it. `theorem_9_3_self_sim` assumes an equivalence `BasicSimCell UCell Q U ≃ (Fin Cap₁ → StdSym)`,
which cannot exist because `BasicSimCell` contains `ℕ` (via `MailPacket`), so as stated it is vacuous.

Split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`; see `Gacs/Sec09.lean` for the layout.
-/

namespace Gacs.Sec09

open Gacs
open Gacs.Sec04

/-! ### Condition 9.20 and Existence of Self-Simulation Parameters -/

/-- **Condition 9.20 (Parameter Inequalities for Basic Block Simulation, pp. 95–96):**
Given cell capacities `Cap₁, Cap₂`, program length `progLen`, interpreter coefficient
`interprCoe`, universal cell capacity `CapUniv`, and overhead constants `c₁, c₂`:
1. Cell Capacity Lower Bound: `Cap₁ ≥ c₁ * ⌈log₂ U⌉ + CapUniv + c₂`
2. Colony Size Lower Bound: `Q ≥ interprCoe * (Cap₂ + progLen + ⌈log₂ U⌉ + 1)`
3. Work Period Lower Bound: `U ≥ 3 * Q + interprCoe * (progLen + 1)^2 * Cap₂`. -/
structure Cond9_20 (c₁ c₂ CapUniv interprCoe progLen Cap₁ Cap₂ Q U : ℕ) : Prop where
  cap_lb : c₁ * Nat.clog 2 U + CapUniv + c₂ ≤ Cap₁
  col_lb : interprCoe * (Cap₂ + progLen + Nat.clog 2 U + 1) ≤ Q
  per_lb : 3 * Q + interprCoe * (progLen + 1) ^ 2 * Cap₂ ≤ U

private lemma mul_clog_le_of_large (A B : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, A * Nat.clog 2 (B * k + B) + A ≤ k := by
  -- Choose `m` so `2^m ≥ max (B + 1) (4 * A + 4)`, and set `k₀ = 2^(2 * m)`.
  let m : ℕ := max (Nat.clog 2 (B + 1)) (Nat.clog 2 (4 * A + 4)) + 2
  have hm2 : 2 ≤ m := by omega
  have h2m_B : B + 1 ≤ 2 ^ m := by
    have h1 : B + 1 ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.clog 2 (B + 1) ≤ m := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have h2m_A : 4 * A + 4 ≤ 2 ^ m := by
    have h1 : 4 * A + 4 ≤ 2 ^ Nat.clog 2 (4 * A + 4) := Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.clog 2 (4 * A + 4) ≤ m := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  refine ⟨2 ^ (2 * m), Nat.one_le_two_pow, ?_⟩
  intro k hk
  -- Let `r = Nat.clog 2 k`, so `2^(r - 1) < k ≤ 2^r` and `2 * m ≤ r`.
  let r : ℕ := Nat.clog 2 k
  have hr_ge : 2 * m ≤ r := by
    have h1 := Nat.clog_mono_right 2 hk
    rwa [Nat.clog_pow 2 (2 * m) (by norm_num)] at h1
  have hk_le : k ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) k
  have hk_gt : 2 ^ (r - 1) < k := by
    have h1 : 1 < k := lt_of_lt_of_le (by
      have : 2 ≤ 2 ^ (2 * m) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) hk
    have hr1 : 1 ≤ r := by omega
    exact Nat.pow_pred_clog_lt_self (by norm_num) h1
  -- `B * k + B ≤ (B + 1) * k ≤ 2^m * 2^r = 2^(m + r)`, so `clog 2 (B * k + B) ≤ m + r`.
  have hBk : B * k + B ≤ 2 ^ (m + r) := by
    have hBk_le : B ≤ k := by
      have : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc B * k + B ≤ (B + 1) * k := by nlinarith
      _ ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul h2m_B hk_le
      _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
  have hclog_le : Nat.clog 2 (B * k + B) ≤ m + r :=
    le_trans (Nat.clog_mono_right 2 hBk) (by rw [Nat.clog_pow 2 (m + r) (by norm_num)])
  -- Now `A * (m + r) + A ≤ (2^m / 4) * (2 * r) + (2^m / 4) ≤ 2^(r - 1) < k`
  -- since `r ≤ 2^(r - m - 1)` because `r - m - 1 ≥ m - 1` and `2 * r ≤ 2^(r - m)`?
  -- Cleanly: `2^(r - 1) = 2^m * 2^(r - 1 - m)`, and `r + m + 1 ≤ 4 * (r - 1 - m) + 4 ≤ 4 * 2^(r - 1 - m)`!
  have hrm : r - 1 - m + m = r - 1 := by omega
  have hlin : m + r + 1 ≤ 4 * 2 ^ (r - 1 - m) := by
    have hlt : r - 1 - m < 2 ^ (r - 1 - m) := Nat.lt_two_pow_self
    have h1 : m ≤ r - 1 - m + 1 := by omega
    omega
  have hmul : A * (m + r) + A ≤ 2 ^ (r - 1) := by
    calc A * (m + r) + A = A * (m + r + 1) := by ring
      _ ≤ A * (4 * 2 ^ (r - 1 - m)) := Nat.mul_le_mul_left A hlin
      _ = (4 * A) * 2 ^ (r - 1 - m) := by ring
      _ ≤ 2 ^ m * 2 ^ (r - 1 - m) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (m + (r - 1 - m)) := (Nat.pow_add 2 m (r - 1 - m)).symm
      _ = 2 ^ (r - 1) := by congr 1; omega
  have hfinal : A * Nat.clog 2 (B * k + B) + A ≤ A * (m + r) + A :=
    Nat.add_le_add_right (Nat.mul_le_mul_left A hclog_le) A
  omega

/-- **Satisfiability of Condition 9.20 for Self-Simulation (`Cap₁ = Cap₂`):**
For any constants `c₁, c₂, CapUniv, interprCoe, progLen` (`1 ≤ interprCoe`), there exist
`Cap, Q, U` (`1 ≤ Cap, 2 ≤ Q, 1 ≤ U`) satisfying Condition 9.20 with `Cap₁ = Cap₂ = Cap`
(verifying Gács's remark on p. 96: "It is not difficult to find parameters satisfying the
above inequalities since `log Q ≪ Q`"). -/
theorem exists_selfSim_params (c₁ c₂ CapUniv interprCoe progLen : ℕ) (hI : 1 ≤ interprCoe) :
    ∃ Cap Q U : ℕ, 1 ≤ Cap ∧ 2 ≤ Q ∧ 1 ≤ U ∧
      Cond9_20 c₁ c₂ CapUniv interprCoe progLen Cap Cap Q U := by
  let A : ℕ := max c₁ (CapUniv + c₂) + 1
  let B : ℕ := 3 * interprCoe * (progLen + 2) + interprCoe * (progLen + 1) ^ 2 + 6 * interprCoe + 2
  obtain ⟨k₀, hk₀, hbound⟩ := mul_clog_le_of_large A B
  let Cap : ℕ := max k₀ 2
  have hCap_ge : k₀ ≤ Cap := le_max_left _ _
  have hCap1 : 1 ≤ Cap := by omega
  let U : ℕ := B * Cap + B
  let Q : ℕ := interprCoe * (Cap + progLen + Nat.clog 2 U + 1)
  have hclog_bound : A * Nat.clog 2 U + A ≤ Cap := hbound Cap hCap_ge
  have hclog_le_Cap : Nat.clog 2 U ≤ Cap := by
    have : 1 * Nat.clog 2 U ≤ A * Nat.clog 2 U := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨Cap, Q, U, hCap1, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Q]; nlinarith
  · dsimp [U, B]; omega
  · have h1 : c₁ * Nat.clog 2 U ≤ A * Nat.clog 2 U := Nat.mul_le_mul_right _ (by omega)
    have h2 : CapUniv + c₂ ≤ A := by omega
    omega
  · exact le_refl Q
  · have hQ_le : Q ≤ interprCoe * (2 * Cap + progLen + 1) := by
      dsimp [Q]; exact Nat.mul_le_mul_left interprCoe (by omega)
    have h3Q : 3 * Q ≤ 3 * interprCoe * (progLen + 2) * Cap + 6 * interprCoe * Cap := by
      have h1 : 3 * Q ≤ 3 * (interprCoe * (2 * Cap + progLen + 1)) := Nat.mul_le_mul_left 3 hQ_le
      have h2 : interprCoe * (progLen + 1) ≤ interprCoe * (progLen + 2) * Cap :=
        calc interprCoe * (progLen + 1) ≤ interprCoe * (progLen + 2) * 1 := by nlinarith
          _ ≤ interprCoe * (progLen + 2) * Cap := Nat.mul_le_mul_left _ hCap1
      nlinarith
    dsimp [U, B]
    nlinarith

/-! ### Theorem 9.3: Basic Block Simulation (`Sim-prog_1`) and Self-Simulation (`Sim-prog_0`) -/

/-- Cell state of the basic block-simulating CA `M₁ = CA(Tr₁)` (Section 9.3 & Definition 9.19):
holds `Addr ∈ Fin Q`, `Age ∈ Fin U`, `Info : StdSym` (bit of represented state `v`),
the three retrieved neighbor strings `retL, retC, retR : StdSym`, mail tracks
`mail : MailIdx → MailPacket StdSym`, and the universal computing track `cpt : UCell`. -/
structure BasicSimCell (UCell : Type*) (Q U : ℕ) where
  addr : Fin Q
  age  : Fin U
  info : StdSym
  retL : StdSym
  retC : StdSym
  retR : StdSym
  mail : MailIdx → MailPacket StdSym
  cpt  : UCell

/-- **Definition 9.19 (`ϕ_*`):** Encode a cell state `v : Fin Cap₂ → StdSym` of `M₂` into
a colony of `Q` cells of `M₁`: `v` on `Info` over `[0, Cap₂)`, `Age = 0`, `Addr = i`,
and default values on `Mail` and `Cpt`. -/
def basicSimEnc {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ} (hU : 0 < U)
    (v : Fin Cap₂ → StdSym) : Fin Q → BasicSimCell UCell Q U :=
  fun i =>
    { addr := i
      age  := ⟨0, hU⟩
      info := if h : i.1 < Cap₂ then v ⟨i.1, h⟩ else .star
      retL := .star
      retC := .star
      retR := .star
      mail := fun _ => none
      cpt  := defaultCpt }

/-- **Definition 9.19 (`ϕ^*`):** Decode a colony of `Q` cells of `M₁` back to `Fin Cap₂ → StdSym`
by reading the `Info` track over `[0, Cap₂)`. -/
def basicSimDec {UCell : Type*} {Cap₂ Q U : ℕ} (hCQ : Cap₂ ≤ Q)
    (blk : Fin Q → BasicSimCell UCell Q U) : Fin Cap₂ → StdSym :=
  fun i => (blk ⟨i.1, lt_of_lt_of_le i.2 hCQ⟩).info

/-- `basicSimBlockCode` is a valid `BlockCode` (from `Sec04_Codes`) with `dec_enc`. -/
def basicSimBlockCode {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ}
    (hCQ : Cap₂ ≤ Q) (hU : 0 < U) :
    BlockCode (BasicSimCell UCell Q U) (Fin Cap₂ → StdSym) Q where
  enc := basicSimEnc defaultCpt hU
  dec := basicSimDec hCQ
  vacant := {fun _ => .star}
  vac := fun _ => .star
  vac_mem := Set.mem_singleton _
  dec_enc := fun v => by
    funext i
    simp [basicSimDec, basicSimEnc, i.2]

/-- Aligned `Q`-colony encoding of a configuration `ξ : ℤ → (Fin Cap₂ → StdSym)` on `ℤ`:
colony `y` occupies `[y * Q, (y + 1) * Q)`. -/
def encodeAligned {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ} (hQ : 0 < Q) (hU : 0 < U)
    (ξ : ℤ → (Fin Cap₂ → StdSym)) : ℤ → BasicSimCell UCell Q U :=
  fun x =>
    let y : ℤ := x / (Q : ℤ)
    let i : ℕ := (x % (Q : ℤ)).toNat
    have hi : i < Q := by
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have h1 := Int.emod_nonneg x hQp.ne'
      have h2 := Int.emod_lt_of_pos x hQp
      omega
    basicSimEnc defaultCpt hU (ξ y) ⟨i, hi⟩

theorem encodeAligned_at {UCell : Type*} (defaultCpt : UCell) {Cap₂ Q U : ℕ}
    (hQ : 0 < Q) (hU : 0 < U) (ξ : ℤ → (Fin Cap₂ → StdSym)) (y : ℤ) (i : Fin Q) :
    encodeAligned defaultCpt hQ hU ξ (y * (Q : ℤ) + (i.1 : ℤ)) =
      basicSimEnc defaultCpt hU (ξ y) i := by
  unfold encodeAligned
  have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hmod : (y * (Q : ℤ) + (i.1 : ℤ)) % (Q : ℤ) = (i.1 : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)]
  have hdiv : (y * (Q : ℤ) + (i.1 : ℤ)) / (Q : ℤ) = y := by
    have hed := Int.emod_add_mul_ediv (y * (Q : ℤ) + (i.1 : ℤ)) (Q : ℤ)
    rw [hmod] at hed
    nlinarith
  simp only [hdiv, hmod, Int.toNat_natCast, Fin.eta]

/-- **Algorithms 9.3–9.7 (`BasicSim` transition function `Tr₁`):**
Given `Univ : ComputingMedium UCell`, program prefix `progP : List StdSym`, and
parameters `(Cap₂, Q, U)` with `progP.length + 3 * Cap₂ + 2 ≤ Q` and `2 * Q + T_eval + 2 ≤ U`:
- `Age = 0`: post `Info` on `(.pos, .send)` and `(.neg, .send)` (and copy `Info` into `retC`).
- `Age ∈ [1, 2Q)`: step `Move-mail` (repaired `peerRepaired`); when a packet arrives on
  `(.pos, .recv)` (from left colony) or `(.neg, .recv)` (from right colony) with `Toaddr = Addr`,
  deposit into `retL` / `retR`!
- `Age = 2Q`: `Initialize` (eq. (9.6)) — load `#` walls at `Addr = 0` and `Addr = sCpt`, and
  `progP ⊔ retL ⊔ retC ⊔ retR` onto `Cpt.Input` over `[1, sCpt - 1]`!
  (Here `retL`, `retC`, `retR` are already retrieved into addresses `[bL, bL + Cap₂)`,
  `[bC, bC + Cap₂)`, `[bR, bR + Cap₂)` where `bL = progP.length + 1`,
  `bC = bL + Cap₂`, `bR = bC + Cap₂`, `sCpt = bR + Cap₂`!)
- `Age ∈ [2Q + 1, U - 1)`: `Interpret` — step `Univ.Tr` on the `Cpt` track!
- `Age = U - 1`: `Update` — copy `Univ.output cpt` from `[1, Cap₂]` (shifted to `[0, Cap₂)`?
  Wait: place `Info` on `[1, Cap₂]` or read `Cpt.Output` from `Addr + 1` via `rR.cpt`!) into `Info`,
  reset `Age := 0`, and clear `Mail` / `Cpt` to default (Def. 9.19)! -/
def basicSimTr {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U : ℕ} (hU : 0 < U) :
    DetTr (BasicSimCell UCell Q U) :=
  let bL : ℕ := progP.length + 1
  let bC : ℕ := bL + Cap₂
  let bR : ℕ := bC + Cap₂
  let sCpt : ℕ := bR + Cap₂
  fun (rL, rC, rR) =>
    let ax := rC.addr.1
    let aL := rL.addr.1
    let aR := rR.addr.1
    let eL := edgeKindOf Q (-1) ax aL
    let eR := edgeKindOf Q 1 ax aR
    let nextAge : Fin U := ⟨(rC.age.1 + 1) % U, Nat.mod_lt _ hU⟩
    if rC.age.1 = 0 then
      -- Post Info[0..Cap₂) on inter-colony sending tracks + intra-colony rightward track for retC
      let pktL : MailPacket StdSym := if ax < Cap₂ then some (bL + ax, rC.info) else none
      let pktR : MailPacket StdSym := if ax < Cap₂ then some (bR + ax, rC.info) else none
      let pktC : MailPacket StdSym := if ax < Cap₂ then some (bC + ax, rC.info) else none
      let newMail : MailIdx → MailPacket StdSym := fun idx =>
        match idx with
        | (.pos, .send)  => pktL
        | (.neg, .send)  => pktR
        | (.zero, .send) => pktC
        | _ => none
      let newRetC := if bC ≤ ax ∧ ax < bC + Cap₂ ∧ bC = 0 then rC.info else .star
      { rC with age := nextAge, mail := newMail, retL := .star, retC := newRetC, retR := .star }
    else if rC.age.1 < 2 * Q then
      -- Move-mail (Alg. 9.5) + deposit matching packets into retL / retC / retR (Alg. 9.6)
      let newMail : MailIdx → MailPacket StdSym := fun ⟨k, d⟩ =>
        match peerRepaired eL eR k d with
        | some (j, idx') => if j = -1 then rL.mail idx' else rR.mail idx'
        | none => none
      let newRetL :=
        match newMail (.pos, .recv) with
        | some (toA, v) => if toA = ax then v else rC.retL
        | none => rC.retL
      let newRetR :=
        match newMail (.neg, .recv) with
        | some (toA, v) => if toA = ax then v else rC.retR
        | none => rC.retR
      let newRetC :=
        match newMail (.zero, .send) with
        | some (toA, v) => if toA = ax then v else rC.retC
        | none => rC.retC
      { rC with age := nextAge, mail := newMail, retL := newRetL, retC := newRetC, retR := newRetR }
    else if rC.age.1 = 2 * Q then
      -- Initialize (eq. (9.6)): populate Cpt track for Univ(progP ⊔ retL ⊔ retC ⊔ retR; sCpt, T_eval)
      let cptCell : UCell :=
        if ax = 0 ∨ ax = sCpt then Univ.hashCell
        else if 1 ≤ ax ∧ ax < bL then Univ.initCell (progP.getD (ax - 1) .star)
        else if bL ≤ ax ∧ ax < bC then Univ.initCell rC.retL
        else if bC ≤ ax ∧ ax < bR then Univ.initCell rC.retC
        else if bR ≤ ax ∧ ax < sCpt then Univ.initCell rC.retR
        else Univ.allStar
      { rC with age := nextAge, cpt := cptCell }
    else if rC.age.1 + 1 < U then
      -- Interpret (Alg. 9.7): step Univ.Tr on Cpt track
      { rC with age := nextAge, cpt := Univ.Tr (rL.cpt, rC.cpt, rR.cpt) }
    else
      -- Update (Alg. 9.3): copy Cpt.Output[1..Cap₂] (from right neighbor `rR.cpt`) into Info[0..Cap₂)
      let newInfo : StdSym := if ax < Cap₂ then Univ.output rR.cpt else .star
      { addr := rC.addr
        age  := ⟨0, hU⟩
        info := newInfo
        retL := .star
        retC := .star
        retR := .star
        mail := fun _ => none
        cpt  := defaultCpt }

/-- Intra-colony rightward mail transport (`k = zero, d = send`) on an aligned `Q`-colony lattice. -/
theorem moveMail_zero_send {Info : Type*} {Q : ℕ} (hQ : 0 < Q)
    (init : ℤ → MailIdx → MailPacket Info) :
    ∀ (t : ℕ) (y : ℤ) (i : ℕ), t ≤ i → i < Q →
      ((moveMailStep Q)^[t] init) (y * (Q : ℤ) + (i : ℤ)) (.zero, .send) =
        init (y * (Q : ℤ) + ((i - t : ℕ) : ℤ)) (.zero, .send) := by
  intro t
  induction t with
  | zero => intro y i _ _; simp
  | succ n ih =>
    intro y i hle hi
    rw [Function.iterate_succ_apply']
    set prev := (moveMailStep Q)^[n] init
    have heL := aligned_edgeL_interior hQ y (by omega : 1 ≤ i) hi
    dsimp only [moveMailStep]
    simp only [heL, peerRepaired, MailSense.sign, ↓reduceIte]
    have hprev : y * (Q : ℤ) + (i : ℤ) + -1 = y * (Q : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
    rw [hprev, ih y (i - 1) (by omega) (by omega)]
    congr 2; omega

/-- Helper: encode a `Fin Cap₂ → StdSym` state as a `List StdSym` of length `Cap₂`. -/
def stateToList {Cap₂ : ℕ} (v : Fin Cap₂ → StdSym) : List StdSym :=
  List.ofFn v

set_option maxHeartbeats 800000 in
/-- **One work-period (`U` ticks) exactness of `BasicSim`:**
Suppose `Univ` computes `Tr₂(rL, rC, rR)` from `progP ++ stateToList rL ++ stateToList rC ++ stateToList rR`
within space `sCpt = progP.length + 3 * Cap₂ + 1` and time `T_eval`, where `sCpt < Q` and
`2 * Q + 1 + T_eval < U`. Then after `U` ticks of `basicSimTr` starting from `encodeAligned ξ`,
the configuration is identically `encodeAligned (stepZ Tr₂ ξ)`! -/
theorem basicSim_one_period {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U T_eval : ℕ}
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hQ : 0 < Q) (hU : 0 < U)
    (hSpace : progP.length + 3 * Cap₂ + 1 < Q)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (hUniv_eval : ∀ (rL rC rR : Fin Cap₂ → StdSym),
      let inp := progP ++ stateToList rL ++ stateToList rC ++ stateToList rR
      let sCpt := progP.length + 3 * Cap₂ + 1
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₂ = stateToList (Tr₂ (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₂ → StdSym)) :
    let Tr₁ := basicSimTr Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) hU
    ∀ (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAligned defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ)) U =
        basicSimEnc defaultCpt hU (stepZ Tr₂ ξ y) i := by
  intro Tr₁
  let bL : ℕ := progP.length + 1
  let bC : ℕ := bL + Cap₂
  let bR : ℕ := bC + Cap₂
  let sCpt : ℕ := bR + Cap₂
  let ξ₀ := encodeAligned defaultCpt hQ hU ξ
  let η : ℤ → ℕ → BasicSimCell UCell Q U := evolveZ Tr₁ ξ₀
  have hη_succ : ∀ z t,
      η z (t + 1) = basicSimTr Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) hU
        (η (z - 1) t, η z t, η (z + 1) t) :=
    fun z t => evolveZ_succ Tr₁ ξ₀ z t
  -- Step 0: invariant that `addr`, `age`, `info` stay clean for all `t < U`
  have haddr_age : ∀ t < U, ∀ (y : ℤ) (i : Fin Q),
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).addr = i ∧
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).age.1 = t ∧
      (η (y * (Q : ℤ) + (i.1 : ℤ)) t).info = (if h : i.1 < Cap₂ then ξ y ⟨i.1, h⟩ else .star) := by
    intro t ht
    induction t with
    | zero =>
      intro y i
      dsimp only [η, ξ₀]; rw [evolveZ_zero, encodeAligned_at]
      simp [basicSimEnc]
    | succ n ih =>
      intro y i
      have hih := ih (by omega)
      have hC := hih y i
      rw [hη_succ]
      dsimp only [basicSimTr]
      simp only [hC.2.1]
      split_ifs <;> first | omega | simp [hC.1, hC.2.2, Nat.mod_eq_of_lt ht]
      all_goals simp_all [Nat.mod_eq_of_lt ht]
  -- Step 1: Mail configuration after tick 1 (`t = 1`) and `Move-mail` ticks `1 + k` (`k < 2Q`)
  let mailInit : ℤ → MailIdx → MailPacket StdSym := fun x idx =>
    let j := (x % (Q : ℤ)).toNat
    let y := x / (Q : ℤ)
    if h : j < Cap₂ then
      match idx with
      | (.pos, .send)  => some (bL + j, ξ y ⟨j, h⟩)
      | (.neg, .send)  => some (bR + j, ξ y ⟨j, h⟩)
      | (.zero, .send) => some (bC + j, ξ y ⟨j, h⟩)
      | _ => none
    else none
  have hmail_at : ∀ k < 2 * Q, ∀ x : ℤ,
      (η x (1 + k)).mail = ((moveMailStep Q)^[k] mailInit) x := by
    intro k hk
    induction k with
    | zero =>
      intro x
      have hx_decomp : x = (x / (Q : ℤ)) * (Q : ℤ) + (((x % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have h1 := Int.emod_nonneg x hQp.ne'
        have h2 := Int.emod_add_mul_ediv x (Q : ℤ)
        have h3 : ((x % (Q : ℤ)).toNat : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      have hi_lt : (x % (Q : ℤ)).toNat < Q := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have := Int.emod_nonneg x hQp.ne'
        have := Int.emod_lt_of_pos x hQp
        omega
      let y := x / (Q : ℤ)
      let i : Fin Q := ⟨(x % (Q : ℤ)).toNat, hi_lt⟩
      have h0_eq : η x 0 = basicSimEnc defaultCpt hU (ξ y) i := by
        dsimp only [η, ξ₀]; rw [evolveZ_zero, hx_decomp]; exact encodeAligned_at defaultCpt hQ hU ξ y i
      rw [show 1 + 0 = 0 + 1 by omega, hη_succ]
      dsimp only [basicSimTr]
      rw [h0_eq]
      simp only [basicSimEnc, ↓reduceIte, Function.iterate_zero, id_eq]
      funext idx
      dsimp only [mailInit]
      cases idx with
      | mk k' d' =>
        cases k' <;> cases d' <;> by_cases hc : (x % (Q : ℤ)).toNat < Cap₂ <;>
          simp [hc, i, y, bL, bC, bR]
    | succ m ih =>
      intro x
      have hih := ih (by omega)
      have hx_decomp : x = (x / (Q : ℤ)) * (Q : ℤ) + (((x % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have h1 := Int.emod_nonneg x hQp.ne'
        have h2 := Int.emod_add_mul_ediv x (Q : ℤ)
        have h3 : ((x % (Q : ℤ)).toNat : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      have hi_lt : (x % (Q : ℤ)).toNat < Q := by
        have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have := Int.emod_nonneg x hQp.ne'
        have := Int.emod_lt_of_pos x hQp
        omega
      have haddr_any : ∀ z : ℤ, (η z (1 + m)).addr.1 = (z % (Q : ℤ)).toNat := by
        intro z
        have hz_lt : (z % (Q : ℤ)).toNat < Q := by
          have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
          have := Int.emod_nonneg z hQp.ne'
          have := Int.emod_lt_of_pos z hQp
          omega
        have hz_d : z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
          have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
          have h1 := Int.emod_nonneg z hQp.ne'
          have h2 := Int.emod_add_mul_ediv z (Q : ℤ)
          have h3 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
          linarith
        have hza := (haddr_age (1 + m) (by omega) (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hz_lt⟩).1
        rw [← hz_d] at hza
        exact congrArg Fin.val hza
      have hage_x : (η x (1 + m)).age.1 = 1 + m := by
        have h1 := (haddr_age (1 + m) (by omega) (x / (Q : ℤ)) ⟨(x % (Q : ℤ)).toNat, hi_lt⟩).2.1
        rw [← hx_decomp] at h1
        exact h1
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply']
      rw [hη_succ]
      dsimp only [basicSimTr]
      have hne0 : ¬ (1 + m = 0) := by omega
      have hlt2Q : 1 + m < 2 * Q := by omega
      simp only [hage_x, hne0, hlt2Q, ↓reduceIte]
      funext ⟨k', d'⟩
      dsimp only [moveMailStep]
      rw [haddr_any x, haddr_any (x - 1), haddr_any (x + 1)]
      cases hpr : peerRepaired
          (edgeKindOf Q (-1) (x % (Q : ℤ)).toNat ((x - 1) % (Q : ℤ)).toNat)
          (edgeKindOf Q 1 (x % (Q : ℤ)).toNat ((x + 1) % (Q : ℤ)).toNat) k' d' with
      | none => rfl
      | some p =>
        rcases p with ⟨j, idx'⟩
        have hj_cases : j = -1 ∨ j = 1 := by
          cases k' <;> cases d' <;> unfold peerRepaired at hpr <;>
            simp [MailDir.sign, MailSense.sign] at hpr
          all_goals
            first
            | (cases hpr; left; rfl)
            | (cases hpr; right; rfl)
            | (cases he : edgeKindOf Q (-1) (x % (Q : ℤ)).toNat ((x - 1) % (Q : ℤ)).toNat <;>
                simp [he] at hpr <;> try (rcases hpr with ⟨rfl, _⟩; left; rfl))
            | (cases he2 : edgeKindOf Q 1 (x % (Q : ℤ)).toNat ((x + 1) % (Q : ℤ)).toNat <;>
                simp [he2] at hpr <;> try (rcases hpr with ⟨rfl, _⟩; right; rfl))
        rcases hj_cases with rfl | rfl
        · simp only [↓reduceIte, hih (x - 1)]
          rfl
        · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, hih (x + 1)]
  -- Step 2: Check `retL`, `retC`, `retR` at tick `2 * Q`!
  -- Each packet arrives at its exact unique matching tick `t_arr ∈ [1, 2Q - 1]` and no later tick
  -- overwrites it with a different value (in fact, only one packet has `toA = ax` per colony!).
  have hdiv_eq : ∀ (z : ℤ) (j : ℕ), j < Q → (z * (Q : ℤ) + (j : ℤ)) / (Q : ℤ) = z := by
    intro z j hj
    have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    have hmod : (z * (Q : ℤ) + (j : ℤ)) % (Q : ℤ) = (j : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hed := Int.emod_add_mul_ediv (z * (Q : ℤ) + (j : ℤ)) (Q : ℤ)
    rw [hmod] at hed; nlinarith
  have hretL_uniq : ∀ (k : ℕ), 1 ≤ k → k < 2 * Q → ∀ (y : ℤ) (r : Fin Cap₂),
      ∀ toA v, ((moveMailStep Q)^[k] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) =
        some (toA, v) → toA = bL + r.1 → v = ξ (y - 1) r := by
    intro k hk1 hk2 y r toA v hsome hto
    by_cases hlt : bL + r.1 < k
    · by_cases hle : k ≤ bL + r.1 + Q
      · rw [moveMail_pos_recv hQ mailInit k y (bL + r.1) hlt hle (by omega)] at hsome
        dsimp only [mailInit] at hsome
        rw [aligned_addr_eq hQ (y - 1) (by omega : bL + r.1 + Q - k < Q),
            hdiv_eq (y - 1) (bL + r.1 + Q - k) (by omega)] at hsome
        by_cases hcap : bL + r.1 + Q - k < Cap₂
        · rw [dif_pos hcap] at hsome
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          obtain ⟨h1, h2⟩ := hsome
          have hr_eq : bL + r.1 + Q - k = r.1 := by omega
          rw [← h2]
          congr 1; exact Fin.ext hr_eq
        · rw [dif_neg hcap] at hsome; cases hsome
      · exfalso
        have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), j + Q < m → j < Q →
            ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
          intro m
          induction m with
          | zero => intro z j h1 _; omega
          | succ m' ihm =>
            intro z j h1 hj
            rw [Function.iterate_succ_apply']
            set prev := (moveMailStep Q)^[m'] mailInit
            dsimp only [moveMailStep]
            by_cases hj0 : j = 0
            · subst hj0
              rw [aligned_edgeL_zero hQ z]
              simp only [peerRepaired, MailDir.sign, ↓reduceIte]
              have hprev : z * (Q : ℤ) + ((0 : ℕ) : ℤ) + -1 = (z - 1) * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) := by
                zify [show 1 ≤ Q by omega]; ring
              rw [hprev]
              have hsend_none : ∀ (p : ℕ) (w : ℤ) (u : ℕ), u < p → u < Q →
                  ((moveMailStep Q)^[p] mailInit) (w * (Q : ℤ) + (u : ℤ)) (.pos, .send) = none := by
                intro p
                induction p with
                | zero => intro _ _ h _; omega
                | succ p' ihp =>
                  intro w u hu huQ
                  rw [Function.iterate_succ_apply']
                  set prev2 := (moveMailStep Q)^[p'] mailInit
                  dsimp only [moveMailStep]
                  by_cases hu0 : u = 0
                  · subst hu0
                    rw [aligned_edgeL_zero hQ w]
                    simp [peerRepaired, MailDir.sign]
                  · rw [aligned_edgeL_interior hQ w (by omega) huQ]
                    simp only [peerRepaired, MailDir.sign, ↓reduceIte]
                    have hp : w * (Q : ℤ) + (u : ℤ) + -1 = w * (Q : ℤ) + ((u - 1 : ℕ) : ℤ) := by omega
                    rw [hp]; exact ihp w (u - 1) (by omega) (by omega)
              exact hsend_none m' (z - 1) (Q - 1) (by omega) (by omega)
            · rw [aligned_edgeL_interior hQ z (by omega) hj]
              simp only [peerRepaired, MailDir.sign, ↓reduceIte]
              have hprev : z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) := by omega
              rw [hprev]; exact ihm z (j - 1) (by omega) (by omega)
        rw [hnone k y (bL + r.1) (by omega) (by omega)] at hsome
        cases hsome
    · exfalso
      have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), m ≤ j → j < Q →
          ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
        intro m
        induction m with
        | zero => intro z j _ _; simp [mailInit]
        | succ m' ihm =>
          intro z j hm hj
          rw [Function.iterate_succ_apply']
          set prev := (moveMailStep Q)^[m'] mailInit
          dsimp only [moveMailStep]
          rw [aligned_edgeL_interior hQ z (by omega) hj]
          simp only [peerRepaired, MailDir.sign, ↓reduceIte]
          have hp : z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) := by omega
          rw [hp]; exact ihm z (j - 1) (by omega) (by omega)
      rw [hnone k y (bL + r.1) (by omega) (by omega)] at hsome
      cases hsome
  have hretL_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (2 * Q)).retL = ξ (y - 1) r := by
    intro y r
    have hretL_step : ∀ (t : ℕ), 1 ≤ t → t ≤ 2 * Q →
        (t ≤ Q + bL → (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) t).retL = .star) ∧
        (Q + bL < t → (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) t).retL = ξ (y - 1) r) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0_eq : η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) 0 =
              basicSimEnc defaultCpt hU (ξ y) ⟨bL + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]; exact encodeAligned_at defaultCpt hQ hU ξ y ⟨bL + r.1, by omega⟩
          rw [hη_succ]; dsimp only [basicSimTr]; rw [h0_eq]; simp [basicSimEnc]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bL + r.1, by omega⟩
          have hmail_next : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).mail =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) := by
            have := hmail_at n (by omega) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ))
            simpa [Nat.add_comm] using this
          have hstep_retL : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).retL =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | some (toA, v) => if toA = bL + r.1 then v else (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) n).retL
              | none => (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) n).retL := by
            have heq_m : (η (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (n + 1)).mail (.pos, .recv) =
                ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) :=
              congrFun hmail_next (.pos, .recv)
            rw [← heq_m]
            rw [hη_succ]
            dsimp only [basicSimTr]
            have hlt2Q : n < 2 * Q := by omega
            simp only [hCn.1, hCn.2.1, hn0, hlt2Q, ↓reduceIte]
          rw [hstep_retL]
          by_cases hneq : n = Q + bL
          · subst hneq
            have harr : ((moveMailStep Q)^[Q + bL] mailInit)
                (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) =
                some (bL + r.1, ξ (y - 1) r) := by
              rw [moveMail_pos_recv hQ mailInit (Q + bL) y (bL + r.1) (by omega) (by omega) (by omega)]
              have hidx : bL + r.1 + Q - (Q + bL) = r.1 := by omega
              rw [hidx]
              dsimp only [mailInit]
              rw [aligned_addr_eq hQ (y - 1) (by omega : r.1 < Q),
                  hdiv_eq (y - 1) r.1 (by omega), dif_pos r.2]
            rw [harr]
            exact ⟨fun h => by omega, fun _ => by simp⟩
          · constructor
            · intro hle
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | none => exact hih.1 (by omega)
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bL + r.1
                · exfalso
                  by_cases hlt' : bL + r.1 < n
                  · rw [moveMail_pos_recv hQ mailInit n y (bL + r.1) hlt' (by omega) (by omega)] at hm
                    dsimp only [mailInit] at hm
                    rw [aligned_addr_eq hQ (y - 1) (by omega : bL + r.1 + Q - n < Q)] at hm
                    by_cases hc : bL + r.1 + Q - n < Cap₂
                    · rw [dif_pos hc] at hm
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      obtain ⟨h1, _⟩ := hm; omega
                    · rw [dif_neg hc] at hm; cases hm
                  · have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), m ≤ j → j < Q →
                        ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.pos, .recv) = none := by
                      intro m; induction m with
                      | zero => intro z j _ _; simp [mailInit]
                      | succ m' ihm =>
                        intro z j h1 h2; rw [Function.iterate_succ_apply']
                        set prev := (moveMailStep Q)^[m'] mailInit; dsimp only [moveMailStep]
                        rw [aligned_edgeL_interior hQ z (by omega) h2]
                        simp only [peerRepaired, MailDir.sign, ↓reduceIte]
                        rw [show z * (Q : ℤ) + (j : ℤ) + -1 = z * (Q : ℤ) + ((j - 1 : ℕ) : ℤ) by omega]
                        exact ihm z (j - 1) (by omega) (by omega)
                    rw [hnone n y (bL + r.1) (by omega) (by omega)] at hm; cases hm
                · simp only [hto, ↓reduceIte]; exact hih.1 (by omega)
            · intro hgt
              have hprev_eq := hih.2 (by omega)
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bL + r.1 : ℕ) : ℤ)) (.pos, .recv) with
              | none => exact hprev_eq
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bL + r.1
                · simp only [hto, ↓reduceIte]
                  exact hretL_uniq n (by omega) (by omega) y r toA v hm hto
                · simp only [hto, ↓reduceIte]; exact hprev_eq
    exact (hretL_step (2 * Q) (by omega) (le_refl _)).2 (by omega)
  -- Analogously, `retC` at tick `2 * Q` (arrives at `k = bC`, `< Q < 2 * Q`!)
  have hretC_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (2 * Q)).retC = ξ y r := by
    intro y r
    have hretC_step : ∀ (t : ℕ), 1 ≤ t → t ≤ 2 * Q →
        (Q ≤ t → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = ξ y r) ∧
        (t ≤ bC → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = .star) ∧
        (bC < t → (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) t).retC = ξ y r) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          have hbC0 : ¬ (progP.length + 1 + Cap₂ = 0) := by omega
          have h1 : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) 1).retC = .star := by
            have h0_eq : η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) 0 =
                basicSimEnc defaultCpt hU (ξ y) ⟨bC + r.1, by omega⟩ := by
              dsimp only [η, ξ₀]; rw [evolveZ_zero]; exact encodeAligned_at defaultCpt hQ hU ξ y ⟨bC + r.1, by omega⟩
            rw [hη_succ]; dsimp only [basicSimTr]; rw [h0_eq]; simp [basicSimEnc, hbC0]
          exact ⟨fun h => by omega, fun _ => h1, fun h => by omega⟩
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bC + r.1, by omega⟩
          have hmail_next : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (n + 1)).mail (.zero, .send) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ))) (.zero, .send)
            simpa [Nat.add_comm] using this
          have hstep_retC : (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (n + 1)).retC =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
              | some (toA, v) => if toA = bC + r.1 then v else (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC
              | none => (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC := by
            rw [← hmail_next]
            rw [hη_succ]
            dsimp only [basicSimTr]
            have hlt2Q : n < 2 * Q := by omega
            simp only [hCn.1, hCn.2.1, hn0, hlt2Q, ↓reduceIte]
          rw [hstep_retC]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) =
                some (toA, v) → toA = bC + r.1 → n = bC ∧ v = ξ y r := by
            intro toA v hm hto
            by_cases hle : n ≤ bC + r.1
            · rw [moveMail_zero_send hQ mailInit n y (bC + r.1) hle (by omega)] at hm
              dsimp only [mailInit] at hm
              rw [aligned_addr_eq hQ y (by omega : bC + r.1 - n < Q),
                  hdiv_eq y (bC + r.1 - n) (by omega)] at hm
              by_cases hc : bC + r.1 - n < Cap₂
              · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                obtain ⟨h1, h2⟩ := hm
                refine ⟨by omega, ?_⟩
                rw [← h2]; congr 1; apply Fin.ext; dsimp only; omega
              · simp only [hc, ↓reduceDIte] at hm; cases hm
            · exfalso
              have hnone : ∀ (p : ℕ) (w : ℤ) (u : ℕ), u < p → u < Q →
                  ((moveMailStep Q)^[p] mailInit) (w * (Q : ℤ) + (u : ℤ)) (.zero, .send) = none := by
                intro p; induction p with
                | zero => intro _ _ h _; omega
                | succ p' ihp =>
                  intro w u hu huQ; rw [Function.iterate_succ_apply']
                  set prev := (moveMailStep Q)^[p'] mailInit; dsimp only [moveMailStep]
                  by_cases hu0 : u = 0
                  · subst hu0; rw [aligned_edgeL_zero hQ w]; simp [peerRepaired, MailSense.sign]
                  · rw [aligned_edgeL_interior hQ w (by omega) huQ]
                    simp only [peerRepaired, MailSense.sign, ↓reduceIte]
                    rw [show w * (Q : ℤ) + (u : ℤ) + -1 = w * (Q : ℤ) + ((u - 1 : ℕ) : ℤ) by omega]
                    exact ihp w (u - 1) (by omega) (by omega)
              rw [hnone n y (bC + r.1) (by omega) (by omega)] at hm; cases hm
          by_cases hnbC : n = bC
          · subst hnbC
            have harr : ((moveMailStep Q)^[bC] mailInit)
                (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) = some (bC + r.1, ξ y r) := by
              rw [moveMail_zero_send hQ mailInit bC y (bC + r.1) (by omega) (by omega)]
              have hidx : bC + r.1 - bC = r.1 := by omega
              rw [hidx]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ y (by omega : r.1 < Q), hdiv_eq y r.1 (by omega), dif_pos r.2]
            rw [harr]
            exact ⟨fun _ => by simp, fun h => by omega, fun _ => by simp⟩
          · have hpres : (match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
                | some (toA, v) => if toA = bC + r.1 then v else (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC
                | none => (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC) =
                (η (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) n).retC := by
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bC + r.1 : ℕ) : ℤ)) (.zero, .send) with
              | none => rfl
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bC + r.1
                · exact absurd (hval toA v hm hto).1 hnbC
                · simp [hto]
            rw [hpres]
            exact ⟨fun h => hih.2.2 (by omega), fun h => hih.2.1 (by omega), fun h => hih.2.2 (by omega)⟩
    exact (hretC_step (2 * Q) (by omega) (le_refl _)).1 (by omega)
  -- Analogously, `retR` at tick `2 * Q` (arrives at `k = Q - bR`! Notice `bR < Q`, so `1 ≤ Q - bR < Q < 2 * Q`!)
  have hretR_2Q : ∀ (y : ℤ) (r : Fin Cap₂),
      (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (2 * Q)).retR = ξ (y + 1) r := by
    intro y r
    have hretR_step : ∀ (t : ℕ), 1 ≤ t → t ≤ 2 * Q →
        (t ≤ Q - bR → (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) t).retR = .star) ∧
        (Q - bR < t → (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) t).retR = ξ (y + 1) r) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          have h0_eq : η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) 0 =
              basicSimEnc defaultCpt hU (ξ y) ⟨bR + r.1, by omega⟩ := by
            dsimp only [η, ξ₀]; rw [evolveZ_zero]; exact encodeAligned_at defaultCpt hQ hU ξ y ⟨bR + r.1, by omega⟩
          rw [hη_succ]; dsimp only [basicSimTr]; rw [h0_eq]; simp [basicSimEnc]
        · have hih := ih (by omega) (by omega)
          have hCn := haddr_age n (by omega) y ⟨bR + r.1, by omega⟩
          have hmail_next : (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (n + 1)).mail (.neg, .recv) =
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) := by
            have := congrFun (hmail_at n (by omega) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ))) (.neg, .recv)
            simpa [Nat.add_comm] using this
          have hstep_retR : (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (n + 1)).retR =
              match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
              | some (toA, v) => if toA = bR + r.1 then v else (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR
              | none => (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR := by
            rw [← hmail_next]
            rw [hη_succ]
            dsimp only [basicSimTr]
            have hlt2Q : n < 2 * Q := by omega
            simp only [hCn.1, hCn.2.1, hn0, hlt2Q, ↓reduceIte]
          rw [hstep_retR]
          have hval : ∀ toA v,
              ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) =
                some (toA, v) → toA = bR + r.1 → n = Q - bR ∧ v = ξ (y + 1) r := by
            intro toA v hm hto
            by_cases h1 : Q ≤ bR + r.1 + n
            · by_cases h2 : bR + r.1 + n < 2 * Q
              · rw [moveMail_neg_recv hQ mailInit n y (bR + r.1) h1 h2 (by omega)] at hm
                dsimp only [mailInit] at hm
                rw [aligned_addr_eq hQ (y + 1) (by omega : bR + r.1 + n - Q < Q),
                    hdiv_eq (y + 1) (bR + r.1 + n - Q) (by omega)] at hm
                by_cases hc : bR + r.1 + n - Q < Cap₂
                · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨h1', h2'⟩ := hm
                  refine ⟨by omega, ?_⟩
                  rw [← h2']; congr 1; apply Fin.ext; dsimp only; omega
                · simp only [hc, ↓reduceDIte] at hm; cases hm
              · exfalso
                have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), 2 * Q ≤ j + m → j < Q →
                    ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.neg, .recv) = none := by
                  intro m; induction m with
                  | zero => intro z j h1 h2; omega
                  | succ m' ihm =>
                    intro z j h1 hj; rw [Function.iterate_succ_apply']
                    set prev := (moveMailStep Q)^[m'] mailInit; dsimp only [moveMailStep]
                    by_cases hjL : j + 1 = Q
                    · have hje : j = Q - 1 := by omega
                      subst hje; rw [aligned_edgeR_last hQ z]
                      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                      have hn : z * (Q : ℤ) + ((Q - 1 : ℕ) : ℤ) + 1 = (z + 1) * (Q : ℤ) + ((0 : ℕ) : ℤ) := by
                        zify [show 1 ≤ Q by omega]; ring
                      rw [hn]
                      have hsnone : ∀ (p : ℕ) (w : ℤ) (u : ℕ), Q ≤ u + p → u < Q →
                          ((moveMailStep Q)^[p] mailInit) (w * (Q : ℤ) + (u : ℤ)) (.neg, .send) = none := by
                        intro p; induction p with
                        | zero => intro _ _ h1 h2; omega
                        | succ p' ihp =>
                          intro w u h1 h2; rw [Function.iterate_succ_apply']
                          set prev2 := (moveMailStep Q)^[p'] mailInit; dsimp only [moveMailStep]
                          by_cases huL : u + 1 = Q
                          · have hue : u = Q - 1 := by omega
                            subst hue; rw [aligned_edgeR_last hQ w]
                            simp [peerRepaired, MailDir.sign]
                          · rw [aligned_edgeR_interior hQ w (by omega)]
                            simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                            rw [show w * (Q : ℤ) + (u : ℤ) + 1 = w * (Q : ℤ) + ((u + 1 : ℕ) : ℤ) by omega]
                            exact ihp w (u + 1) (by omega) (by omega)
                      exact hsnone m' (z + 1) 0 (by omega) hQ
                    · rw [aligned_edgeR_interior hQ z (by omega)]
                      simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                      rw [show z * (Q : ℤ) + (j : ℤ) + 1 = z * (Q : ℤ) + ((j + 1 : ℕ) : ℤ) by omega]
                      exact ihm z (j + 1) (by omega) (by omega)
                rw [hnone n y (bR + r.1) (by omega) (by omega)] at hm; cases hm
            · exfalso
              have hnone : ∀ (m : ℕ) (z : ℤ) (j : ℕ), j + m < Q →
                  ((moveMailStep Q)^[m] mailInit) (z * (Q : ℤ) + (j : ℤ)) (.neg, .recv) = none := by
                intro m; induction m with
                | zero => intro z j _; simp [mailInit]
                | succ m' ihm =>
                  intro z j h1; rw [Function.iterate_succ_apply']
                  set prev := (moveMailStep Q)^[m'] mailInit; dsimp only [moveMailStep]
                  rw [aligned_edgeR_interior hQ z (by omega)]
                  simp only [peerRepaired, MailDir.sign, neg_neg, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                  rw [show z * (Q : ℤ) + (j : ℤ) + 1 = z * (Q : ℤ) + ((j + 1 : ℕ) : ℤ) by omega]
                  exact ihm z (j + 1) (by omega)
              rw [hnone n y (bR + r.1) (by omega)] at hm; cases hm
          by_cases hnbR : n = Q - bR
          · subst hnbR
            have harr : ((moveMailStep Q)^[Q - bR] mailInit)
                (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) = some (bR + r.1, ξ (y + 1) r) := by
              rw [moveMail_neg_recv hQ mailInit (Q - bR) y (bR + r.1) (by omega) (by omega) (by omega)]
              have hidx : bR + r.1 + (Q - bR) - Q = r.1 := by omega
              rw [hidx]; dsimp only [mailInit]
              rw [aligned_addr_eq hQ (y + 1) (by omega : r.1 < Q),
                  hdiv_eq (y + 1) r.1 (by omega), dif_pos r.2]
            rw [harr]
            exact ⟨fun h => by omega, fun _ => by simp⟩
          · have hpres : (match ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
                | some (toA, v) => if toA = bR + r.1 then v else (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR
                | none => (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR) =
                (η (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) n).retR := by
              cases hm : ((moveMailStep Q)^[n] mailInit) (y * (Q : ℤ) + ((bR + r.1 : ℕ) : ℤ)) (.neg, .recv) with
              | none => rfl
              | some p =>
                rcases p with ⟨toA, v⟩
                by_cases hto : toA = bR + r.1
                · exact absurd (hval toA v hm hto).1 hnbR
                · simp [hto]
            rw [hpres]
            exact ⟨fun h => hih.1 (by omega), fun h => hih.2 (by omega)⟩
    exact (hretR_step (2 * Q) (by omega) (le_refl _)).2 (by omega)
  -- Step 3: At tick `2 * Q + 1`, `Cpt` on `[y * Q, y * Q + sCpt]` equals `Univ.compInit inp sCpt`!
  let inpOf (y : ℤ) : List StdSym :=
    progP ++ stateToList (ξ (y - 1)) ++ stateToList (ξ y) ++ stateToList (ξ (y + 1))
  have hcpt_init : ∀ (y : ℤ) (a : ℕ), a ≤ sCpt →
      (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1)).cpt = Univ.compInit (inpOf y) sCpt (a : ℤ) := by
    intro y a ha
    have haQ : a < Q := by omega
    have hC := haddr_age (2 * Q) (by omega) y ⟨a, haQ⟩
    dsimp only at hC
    rw [hη_succ]
    dsimp only [basicSimTr]
    have hne0 : ¬ (2 * Q = 0) := by omega
    have hnotlt : ¬ (2 * Q < 2 * Q) := by omega
    simp only [hC.1, hC.2.1, hne0, hnotlt, ↓reduceIte]
    unfold ComputingMedium.compInit
    by_cases hwall : a = 0 ∨ a = sCpt
    · have hwall' : a = 0 ∨ a = progP.length + 1 + Cap₂ + Cap₂ + Cap₂ := hwall
      have hwallZ : (a : ℤ) = 0 ∨ (a : ℤ) = (sCpt : ℤ) := by omega
      simp only [hwall', hwallZ, ↓reduceIte]
    · have hwall' : ¬ (a = 0 ∨ a = progP.length + 1 + Cap₂ + Cap₂ + Cap₂) := hwall
      have hwallZ : ¬ ((a : ℤ) = 0 ∨ (a : ℤ) = (sCpt : ℤ)) := by omega
      have h1 : 1 ≤ (a : ℤ) ∧ (a : ℤ) < (sCpt : ℤ) := by omega
      simp only [hwall', hwallZ, h1, and_self, ↓reduceIte]
      have hidx : ((a : ℤ) - 1).toNat = a - 1 := by omega
      rw [hidx]
      by_cases hP : a < bL
      · have h1a : 1 ≤ a := by omega
        have h1a' : 1 ≤ a ∧ a < progP.length + 1 := ⟨h1a, hP⟩
        simp only [h1a', and_self, ↓reduceIte]
        congr 1
        simp only [inpOf, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_left (by omega : a - 1 < progP.length)]
      · by_cases hL : a < bC
        · have hbLa : progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂ := ⟨by omega, hL⟩
          have hnotP : ¬ (1 ≤ a ∧ a < progP.length + 1) := by omega
          simp only [hnotP, hbLa, ↓reduceIte]
          have heq : a = bL + (a - bL) := by omega
          have hret := hretL_2Q y ⟨a - bL, by omega⟩
          rw [← heq] at hret
          rw [hret]
          congr 1
          simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
          rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
              List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
          simp [show a - 1 - progP.length < Cap₂ by omega]
          congr 1; congr 1; apply Fin.ext; dsimp only; omega
        · by_cases hC' : a < bR
          · have hbCa : progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ := ⟨by omega, hC'⟩
            have hnotP : ¬ (1 ≤ a ∧ a < progP.length + 1) := by omega
            have hnotL : ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) := by omega
            simp only [hnotP, hnotL, hbCa, ↓reduceIte]
            have heq : a = bC + (a - bC) := by omega
            have hret := hretC_2Q y ⟨a - bC, by omega⟩
            rw [← heq] at hret
            rw [hret]
            congr 1
            simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
            simp [show a - 1 - progP.length - Cap₂ < Cap₂ by omega]
            congr 1; congr 1; apply Fin.ext; dsimp only; omega
          · have hbRa : progP.length + 1 + Cap₂ + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂ + Cap₂ := by omega
            have hnotP : ¬ (1 ≤ a ∧ a < progP.length + 1) := by omega
            have hnotL : ¬ (progP.length + 1 ≤ a ∧ a < progP.length + 1 + Cap₂) := by omega
            have hnotC : ¬ (progP.length + 1 + Cap₂ ≤ a ∧ a < progP.length + 1 + Cap₂ + Cap₂) := by omega
            simp only [hnotP, hnotL, hnotC, hbRa, ↓reduceIte]
            have heq : a = bR + (a - bR) := by omega
            have hret := hretR_2Q y ⟨a - bR, by omega⟩
            rw [← heq] at hret
            rw [hret]
            congr 1
            simp only [inpOf, stateToList, List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (by omega : progP.length ≤ a - 1),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_append_right (by simp; omega), List.getElem?_ofFn]
            simp [show a - 1 - progP.length - Cap₂ - Cap₂ < Cap₂ by omega]
            congr 1; congr 1; apply Fin.ext; dsimp only; omega
  -- Step 4: During `Interpret` (`t ∈ [0, U - 1 - (2Q + 1)]`), `Cpt` evolves exactly as `Univ.compTraj`!
  have hcpt_evolve : ∀ (k : ℕ), 2 * Q + 1 + k < U → ∀ (y : ℤ) (a : ℕ), a ≤ sCpt →
      (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1 + k)).cpt = Univ.compTraj (inpOf y) sCpt (a : ℤ) k := by
    intro k hk
    induction k with
    | zero => intro y a ha; simpa [ComputingMedium.compTraj] using hcpt_init y a ha
    | succ m ih =>
      intro y a ha
      have hih := ih (by omega)
      have hCa := haddr_age (2 * Q + 1 + m) (by omega) y ⟨a, by omega⟩
      rw [show 2 * Q + 1 + (m + 1) = (2 * Q + 1 + m) + 1 by omega]
      rw [hη_succ]
      dsimp only [basicSimTr]
      have hne0 : ¬ (2 * Q + 1 + m = 0) := by omega
      have hnotlt : ¬ (2 * Q + 1 + m < 2 * Q) := by omega
      have hne2Q : ¬ (2 * Q + 1 + m = 2 * Q) := by omega
      have hltU : 2 * Q + 1 + m + 1 < U := by omega
      simp only [hCa.2.1, hne0, hnotlt, hne2Q, hltU, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        rw [hih y 0 (by omega)]
        simp only [Nat.cast_zero]
        have hwall : Univ.compTraj (inpOf y) sCpt 0 m = Univ.hashCell :=
          Univ.compTraj_wall_left (inpOf y) sCpt m
        rw [hwall, Univ.quiescent_hash _ (by simp)]
        exact (Univ.compTraj_wall_left (inpOf y) sCpt (m + 1)).symm
      · by_cases haS : a = sCpt
        · subst haS
          rw [hih y sCpt (le_refl _)]
          have hwall : Univ.compTraj (inpOf y) sCpt (sCpt : ℤ) m = Univ.hashCell :=
            Univ.compTraj_wall_right (inpOf y) sCpt m
          rw [hwall, Univ.quiescent_hash _ (by simp)]
          exact (Univ.compTraj_wall_right (inpOf y) sCpt (m + 1)).symm
        · have hL : (η (y * (Q : ℤ) + (a : ℤ) - 1) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt ((a : ℤ) - 1) m := by
            have hp : y * (Q : ℤ) + (a : ℤ) - 1 = y * (Q : ℤ) + ((a - 1 : ℕ) : ℤ) := by omega
            have hp' : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
            rw [hp, hp']; exact hih y (a - 1) (by omega)
          have hC' : (η (y * (Q : ℤ) + (a : ℤ)) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt (a : ℤ) m := hih y a ha
          have hR : (η (y * (Q : ℤ) + (a : ℤ) + 1) (2 * Q + 1 + m)).cpt =
              Univ.compTraj (inpOf y) sCpt ((a : ℤ) + 1) m := by
            have hn : y * (Q : ℤ) + (a : ℤ) + 1 = y * (Q : ℤ) + ((a + 1 : ℕ) : ℤ) := by omega
            have hn' : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
            rw [hn, hn']; exact hih y (a + 1) (by omega)
          rw [hL, hC', hR]
          exact (evolveZ_succ Univ.Tr (Univ.compInit (inpOf y) sCpt) (a : ℤ) m).symm
  -- Step 5: At tick `U` (`Update` from `U - 1`), `Info[0..Cap₂)` becomes `Tr₂(ξ(y-1), ξ(y), ξ(y+1))`!
  intro y i
  have hC_last := haddr_age (U - 1) (by omega) y i
  have hUeq : U = (U - 1) + 1 := by omega
  change η (y * (Q : ℤ) + (i.1 : ℤ)) U = basicSimEnc defaultCpt hU (stepZ Tr₂ ξ y) i
  conv_lhs => rw [hUeq]
  rw [hη_succ]
  dsimp only [basicSimTr]
  have hne0 : ¬ (U - 1 = 0) := by omega
  have hnotlt : ¬ (U - 1 < 2 * Q) := by omega
  have hne2Q : ¬ (U - 1 = 2 * Q) := by omega
  have hnotltU : ¬ (U - 1 + 1 < U) := by omega
  simp only [hC_last.1, hC_last.2.1, hne0, hnotlt, hne2Q, hnotltU, ↓reduceIte]
  unfold basicSimEnc
  congr 1
  by_cases hi : i.1 < Cap₂
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hR_cpt : (η (y * (Q : ℤ) + (i.1 : ℤ) + 1) (U - 1)).cpt =
        Univ.compTraj (inpOf y) sCpt (((i.1 + 1 : ℕ) : ℤ)) (U - 1 - (2 * Q + 1)) := by
      have hn : y * (Q : ℤ) + (i.1 : ℤ) + 1 = y * (Q : ℤ) + ((i.1 + 1 : ℕ) : ℤ) := by omega
      have ht : U - 1 = 2 * Q + 1 + (U - 1 - (2 * Q + 1)) := by omega
      conv_lhs => rw [hn, ht]
      exact hcpt_evolve (U - 1 - (2 * Q + 1)) (by omega) y (i.1 + 1) (by omega)
    rw [hR_cpt]
    obtain ⟨w', hw'_res, hw'_take⟩ := hUniv_eval (ξ (y - 1)) (ξ y) (ξ (y + 1))
    have hst := Univ.compResult_stable hw'_res (show T_eval ≤ U - 1 - (2 * Q + 1) by omega)
    rw [ComputingMedium.compResult_eq_some_iff] at hst
    have h1 : (w'.take Cap₂)[i.1]? = w'[i.1]? := List.getElem?_take_of_lt hi
    rw [hw'_take, stateToList, List.getElem?_ofFn, hst.2, List.getElem?_ofFn] at h1
    have hi_s : i.1 < progP.length + 3 * Cap₂ + 1 - 1 := by omega
    simp only [hi, hi_s, ↓reduceDIte, Option.some.injEq] at h1
    have hcast : ((i.1 : ℤ) + 1) = ((i.1 + 1 : ℕ) : ℤ) := by omega
    have hsCpt : sCpt = progP.length + 3 * Cap₂ + 1 := by omega
    rw [← hcast, hsCpt]
    exact h1.symm
  · simp [hi]

/-- **Theorem 9.3, Part 1 (`Sim-prog_1` — Basic Block Simulation of `CA(Tr₂, Q, U)`):**
Iterating `basicSim_one_period` over `n : ℕ` steps shows that `CA(Tr₁)` is an exact
`(Q, U)`-block simulation of `CA(Tr₂)`: for every initial configuration `ξ : ℤ → (Fin Cap₂ → StdSym)`,
every colony `y : ℤ`, every address `i : Fin Q`, and every simulated time step `n : ℕ`,
`evolveZ Tr₁ (encodeAligned ξ) (y * Q + i) (n * U) = ϕ_*(evolveZ Tr₂ ξ y n)(i)`. -/
theorem theorem_9_3_sim {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP : List StdSym) {Cap₂ Q U T_eval : ℕ}
    (Tr₂ : DetTr (Fin Cap₂ → StdSym))
    (hQ : 0 < Q) (hU : 0 < U)
    (hSpace : progP.length + 3 * Cap₂ + 1 < Q)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (hUniv_eval : ∀ (rL rC rR : Fin Cap₂ → StdSym),
      let inp := progP ++ stateToList rL ++ stateToList rC ++ stateToList rR
      let sCpt := progP.length + 3 * Cap₂ + 1
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₂ = stateToList (Tr₂ (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₂ → StdSym)) :
    let Tr₁ := basicSimTr Univ defaultCpt progP (Cap₂ := Cap₂) (Q := Q) hU
    ∀ (n : ℕ) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁ (encodeAligned defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        basicSimEnc defaultCpt hU (evolveZ Tr₂ ξ y n) i := by
  intro Tr₁ n
  induction n with
  | zero =>
    intro y i
    simp [encodeAligned_at]
  | succ m ih =>
    intro y i
    have hsplit : (m + 1) * U = m * U + U := by ring
    have hev_add : ∀ (η₀ : ℤ → BasicSimCell UCell Q U) (x : ℤ) (a b : ℕ),
        evolveZ Tr₁ η₀ x (a + b) = evolveZ Tr₁ (fun z => evolveZ Tr₁ η₀ z a) x b := by
      intro η₀ x a b
      unfold evolveZ
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hsplit, hev_add]
    have hmid : (fun z => evolveZ Tr₁ (encodeAligned defaultCpt hQ hU ξ) z (m * U)) =
        encodeAligned defaultCpt hQ hU (fun w => evolveZ Tr₂ ξ w m) := by
      funext z
      have hQp : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      have hzi : (z % (Q : ℤ)).toNat < Q := by
        have := Int.emod_nonneg z hQp.ne'
        have := Int.emod_lt_of_pos z hQp
        omega
      have hzd : z = (z / (Q : ℤ)) * (Q : ℤ) + (((z % (Q : ℤ)).toNat : ℕ) : ℤ) := by
        have h1 := Int.emod_nonneg z hQp.ne'
        have h2 := Int.emod_add_mul_ediv z (Q : ℤ)
        have h3 : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg h1
        linarith
      conv_lhs => rw [hzd]
      rw [ih (z / (Q : ℤ)) ⟨(z % (Q : ℤ)).toNat, hzi⟩]
      conv_rhs => rw [hzd]
      exact (encodeAligned_at defaultCpt hQ hU (fun w => evolveZ Tr₂ ξ w m) (z / (Q : ℤ))
        ⟨(z % (Q : ℤ)).toNat, hzi⟩).symm
    rw [hmid]
    have hone := basicSim_one_period Univ defaultCpt progP Tr₂ hQ hU hSpace hTime hUniv_eval
      (fun w => evolveZ Tr₂ ξ w m) y i
    have hstep2 : stepZ Tr₂ (fun w => evolveZ Tr₂ ξ w m) y = evolveZ Tr₂ ξ y (m + 1) :=
      (evolveZ_succ Tr₂ ξ y m).symm
    rw [hstep2] at hone
    exact hone

/-- **Theorem 9.3, Part 2 (`Sim-prog_0` — Self-Simulation):**
When `BasicSimCell UCell Q U` is encoded in `Cap₁` symbols (`e : BasicSimCell UCell Q U ≃ (Fin Cap₁ → StdSym)`)
and `progP₀` (`Interpr ⊔ Sim-prog_0`, using `My-rules` per Remark 9.4 & Def. 9.14) computes
the conjugated transition function `Tr₁'` on `Univ` within space `sCpt < Q` and time
`T_eval` with `2 * Q + T_eval + 2 ≤ U`, the resulting CA `CA(Tr₁')` has an exact `(Q, U)`-block
simulation of `CA(Tr₁')` **itself**! -/
theorem theorem_9_3_self_sim {UCell : Type*} [Fintype UCell]
    (Univ : ComputingMedium UCell) (defaultCpt : UCell)
    (progP₀ : List StdSym) {Cap₁ Q U T_eval : ℕ}
    (hQ : 0 < Q) (hU : 0 < U)
    (hSpace : progP₀.length + 3 * Cap₁ + 1 < Q)
    (hTime : 2 * Q + 1 + T_eval + 1 ≤ U)
    (e : BasicSimCell UCell Q U ≃ (Fin Cap₁ → StdSym))
    (hMyRules : ∀ (rL rC rR : Fin Cap₁ → StdSym),
      let Tr₁ := basicSimTr Univ defaultCpt progP₀ (Cap₂ := Cap₁) (Q := Q) hU
      let Tr₁' : DetTr (Fin Cap₁ → StdSym) := fun (a, b, c) => e (Tr₁ (e.symm a, e.symm b, e.symm c))
      let inp := progP₀ ++ stateToList rL ++ stateToList rC ++ stateToList rR
      let sCpt := progP₀.length + 3 * Cap₁ + 1
      ∃ w', Univ.compResult inp sCpt T_eval = some w' ∧
            w'.take Cap₁ = stateToList (Tr₁' (rL, rC, rR)))
    (ξ : ℤ → (Fin Cap₁ → StdSym)) :
    let Tr₁ := basicSimTr Univ defaultCpt progP₀ (Cap₂ := Cap₁) (Q := Q) hU
    let Tr₁' : DetTr (Fin Cap₁ → StdSym) := fun (a, b, c) => e (Tr₁ (e.symm a, e.symm b, e.symm c))
    let encSelf (ζ : ℤ → (Fin Cap₁ → StdSym)) : ℤ → (Fin Cap₁ → StdSym) :=
      fun x => e (encodeAligned defaultCpt hQ hU ζ x)
    ∀ (n : ℕ) (y : ℤ) (i : Fin Q),
      evolveZ Tr₁' (encSelf ξ) (y * (Q : ℤ) + (i.1 : ℤ)) (n * U) =
        e (basicSimEnc defaultCpt hU (evolveZ Tr₁' ξ y n) i) := by
  intro Tr₁ Tr₁' encSelf n y i
  have hconj : ∀ (t : ℕ) (ζ : ℤ → BasicSimCell UCell Q U) (x : ℤ),
      evolveZ Tr₁' (fun z => e (ζ z)) x t = e (evolveZ Tr₁ ζ x t) := by
    intro t
    induction t with
    | zero => intro ζ x; rfl
    | succ k ih =>
      intro ζ x
      rw [evolveZ_succ, evolveZ_succ, ih ζ (x - 1), ih ζ x, ih ζ (x + 1)]
      simp [Tr₁']
  rw [hconj (n * U) (encodeAligned defaultCpt hQ hU ξ) (y * (Q : ℤ) + (i.1 : ℤ))]
  congr 1
  exact theorem_9_3_sim Univ defaultCpt progP₀ Tr₁' hQ hU hSpace hTime hMyRules ξ n y i

end Gacs.Sec09
