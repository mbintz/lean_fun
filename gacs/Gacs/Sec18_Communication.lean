import Gacs.Sec02_Automata
import Gacs.Sec10_RobustMedia
import Gacs.Sec12_ProgramOutline
import Mathlib.Tactic

/-!
# Section 18: Asynchronous Communication (`Post-mail`, `Move-mail`, and Lemma 18.1)

Faithful Lean 4 formalization of Section 18 of Peter Gács,
*Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 2024):

- **Section 18.1 (Mail indices, `Edge_j`, `j(k, d)`, `peer(k, d)`, `Mail-to-receive`):**
  Directed mail indices `(k, d) ∈ {-1, 0, 1} × {-1, 1}`, colony boundary classification
  `Edge_j(x) ∈ {0, 1, 1.5, ∞}`, routing functions `jDir` and `peer`, and `MailPacket`
  with `(Info, Fromaddr, Toaddr, Adj)`.
- **Section 18.2 (`Mail-free`, `Mail-legal`, Algorithms 18.1–18.5):**
  Handshaking condition `Mail-free_{k, d}` (eq. (18.1)), error-checking condition
  `Mail-legal_{k, d}(r)`, `Move-mail` (Alg. 18.1), `Receive-mail` (Alg. 18.2),
  `Post-mail(1, ...)` (Alg. 18.3), general `Post-mail(k, ...)` (Alg. 18.4), and
  intra-colony `Copy` (Alg. 18.5).
- **Section 18.3 (Complete Proof of Lemma 18.1):**
  Full continuous-time asynchronous variable-period pipeline model (`AsyncMailChain`, matching
  Condition 10.16(b) dwell bounds `[T_•, T^•]` and Condition 10.16(e) atomicity with observation
  time `t' ∈ (σ₁, σ₂ - T_• / 4]`). Using the unified wave-number coordinate `effWave(y, t)`
  (satisfying the universal 1-Lipschitz handshaking invariant `0 ≤ w(y, t) - w(y + 1, t) ≤ 1`),
  we prove:
  1. `pipeline_wave_invariant`: global wave monotonicity and neighbor-lag preservation by
     light-cone induction on multiples of `T_• / 4`,
  2. `lemma_18_1_wave_bound` & `lemma_18_1_tight`: tight arrival bound
     `t₀ + 2 T^• (m + (Q - 1 - x) + 1)`,
  3. `lemma_18_1`: Gács's exact bound `t₀ + 2 T^• (m + 2 d(x))`, and
  4. `lemma_18_1_delivery`: end-to-end delivery of `F(x)` with exact content and `.adj` bit
     to destination cell `x` in the right neighbor colony.
- **Machine-verified errata in Section 18 (`0003117v2`):**
  1. `erratum_18_edge_sign` (p. 172, `Edge_j`): Prints `(Addr(y) - e_{-j}) / j ≥ 0` instead of
     `(e_{-j} - Addr(y)) / j ≥ 0`, rejecting valid left-channel junctions and falsely accepting
     interior cells of neighbor colonies. Repaired `edgeVal` is symmetric (`edgeVal_symm`).
  2. `erratum_18_mail_legal_sign` (p. 174, `Mail-legal`): Prints `sign(Addr - Toaddr) ≠ r`
     instead of `sign(Addr - Toaddr) ≠ -j` (prose p. 173 line 7874), rejecting every in-transit
     packet at `r = j`.
  3. `erratum_18_premature_blank_deadlock` (Algs. 18.1 & 18.3, pp. 174–176): Without guarding
     `Move-mail` against pulling unposted `#` from the left neighbor (`incoming ≠ # ∨ Fromaddr = a`),
     cell `x + 1` can overwrite its posted packet with `#` before cell `x` wakes up to post,
     deadlocking `Post-mail`. Guarding `#`-pulling (matching prose line 7862 "with a defined value")
     yields a completely deadlock-free asynchronous handshaking pipeline.
-/

namespace Gacs.Sec18

open Gacs Gacs.Sec12

/-! ### 1. Mail Indices, Colony Edges `Edge_j`, and Mail Packets (pp. 172–173) -/

/-- Mail track kind `k ∈ {-1, 0, 1}`: inter-colony leftward (`-1`), intra-colony (`0`),
or inter-colony rightward (`1`) (Section 18, p. 172). -/
inductive MailKind : Type
  | left  : MailKind   -- k = -1
  | intra : MailKind   -- k =  0
  | right : MailKind   -- k = +1
  deriving DecidableEq, Repr

/-- Signed integer value of `MailKind` in `{-1, 0, 1}`. -/
def MailKind.sign : MailKind → ℤ
  | .left  => -1
  | .intra => 0
  | .right => 1

/-- Index set `Mail-ind = {(k, d) : k ∈ {-1, 0, 1}, d ∈ {-1, 1}}` (p. 172). -/
abbrev MailInd : Type := MailKind × Dir

/-- Colony end-cell address `e_{-1} = 0`, `e_1 = Q - 1` (eq. (14.2), recalled p. 172). -/
def endAddr (Q : ℕ) : Dir → ℤ
  | .left  => 0
  | .right => (Q : ℤ) - 1

/-- Values of `Edge_j(x) ∈ {0, 1, 1.5, ∞}` classifying the boundary between cell `x` and
its neighbor `y = ϑ_j(x)` (p. 172). -/
inductive EdgeVal : Type
  | sameColony : EdgeVal   -- 0: same extended colony
  | adjColony  : EdgeVal   -- 1: adjacent neighbor colony
  | extColony  : EdgeVal   -- 1.5: extended (non-adjacent) neighbor colony
  | none       : EdgeVal   -- ∞: no valid neighbor colony
  deriving DecidableEq, Repr

/-- Literal `Edge_j` predicate printed on p. 172 (lines 7784–7822), using `(ay - e_{-j}) * j ≥ 0`
in the `1.5` branch (shown erroneous in `erratum_18_edge_sign`). -/
def edgeValPaper (Q : ℕ) (j : Dir) (ax ay : ℤ) : EdgeVal :=
  if ay = ax + j.sign then
    .sameColony
  else if ax = endAddr Q j ∧ ay = endAddr Q j.neg then
    .adjColony
  else
    let dx := (ax - endAddr Q j) * j.sign
    let dy := (ay - endAddr Q j.neg) * j.sign
    if 0 ≤ dx ∧ 0 ≤ dy ∧ ¬ (0 < dx ∧ 0 < dy) then .extColony else .none

/-- Repaired symmetric `Edge_j` predicate: at an extended-colony junction, `x` extends in
direction `+j` (`(ax - e_j) * j ≥ 0`) while `y` extends toward `x` in direction `-j`
(`(e_{-j} - ay) * j ≥ 0`), with at most one strictly positive. -/
def edgeVal (Q : ℕ) (j : Dir) (ax ay : ℤ) : EdgeVal :=
  if ay = ax + j.sign then
    .sameColony
  else if ax = endAddr Q j ∧ ay = endAddr Q j.neg then
    .adjColony
  else
    let dx := (ax - endAddr Q j) * j.sign
    let dy := (endAddr Q j.neg - ay) * j.sign
    if 0 ≤ dx ∧ 0 ≤ dy ∧ ¬ (0 < dx ∧ 0 < dy) then .extColony else .none

/-- Repaired `edgeVal` is completely symmetric across the junction: `Edge_j(x, y) = Edge_{-j}(y, x)`. -/
theorem edgeVal_symm (Q : ℕ) (j : Dir) (ax ay : ℤ) :
    edgeVal Q j ax ay = edgeVal Q j.neg ay ax := by
  cases j <;> unfold edgeVal <;> simp [Dir.neg, Dir.sign, endAddr] <;>
    split_ifs <;> first | rfl | omega

/-- **Erratum (Section 18, p. 172, `Edge_j` sign):**
With Gács's printed formula `(Addr(y) - e_{-j}) / j ≥ 0` (`edgeValPaper`):
1. A valid left-channel junction (`ax = Q - 1`, `ay = -1`, `j = +1`) is rejected as `∞`;
2. An interior cell of the neighbor colony (`ax = Q - 1`, `ay = 1`, `j = +1`) is falsely
   accepted as `1.5`.
With the repaired sign `(e_{-j} - Addr(y)) * j ≥ 0` (`edgeVal`), both cases are classified
correctly. -/
theorem erratum_18_edge_sign {Q : ℕ} (hQ : 3 ≤ Q) :
    edgeValPaper Q .right ((Q : ℤ) - 1) (-1) = .none ∧
    edgeValPaper Q .right ((Q : ℤ) - 1) 1 = .extColony ∧
    edgeVal Q .right ((Q : ℤ) - 1) (-1) = .extColony ∧
    edgeVal Q .right ((Q : ℤ) - 1) 1 = .none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [edgeValPaper, edgeVal, endAddr, Dir.neg, Dir.sign] <;> omega

/-- Neighbor direction `j(k, d)` from which `Mail_{k, d}` reads (eq. (9.4) repaired &
p. 173 line 7865: `j(k, d) = -d` for `k = 0`, and `j(k, d) = -k` for `|k| = 1`, so
`j(k, d) = j(k, d')` holds identically). -/
def jDir : MailKind → Dir → Dir
  | .intra, d => d.neg
  | .right, _ => .left
  | .left,  _ => .right

/-- Peer mail index `peer(k, d)` read from direction `j(k, d)` given `Edge_{j(k, d)}(x)`
(eq. (9.4) & p. 173). -/
def peer (k : MailKind) (d : Dir) (e : EdgeVal) : Option MailInd :=
  match k, e with
  | .intra, .sameColony => some (.intra, d)
  | .intra, _           => none
  | .right, .sameColony => some (.right, d)
  | .left,  .sameColony => some (.left, d)
  | .right, .adjColony  => if d = .left then some (.right, .right) else none
  | .right, .extColony  => if d = .left then some (.right, .right) else none
  | .left,  .adjColony  => if d = .left then some (.left, .right) else none
  | .left,  .extColony  => if d = .left then some (.left, .right) else none
  | _,      .none       => none

theorem jDir_peer_eq {k : MailKind} {d : Dir} {e : EdgeVal} {p : MailInd}
    (hp : peer k d e = some p) : jDir p.1 p.2 = jDir k d := by
  cases k <;> cases d <;> cases e <;> simp [peer] at hp <;> subst hp <;> rfl

/-- Mail packet carried on track `Mail_{k, d}` (Section 18, pp. 172–173):
contains payload slice `info`, source address `fromAddr`, destination address `toAddr`,
and colony-adjacency flag `adj`. A blank slot `#` is represented by `none : Option (MailPacket InfoVal)`. -/
structure MailPacket (InfoVal : Type*) where
  info     : InfoVal
  fromAddr : ℤ
  toAddr   : ℤ
  adj      : Bool
  deriving DecidableEq, Repr

/-- Content equality ignoring the colony-boundary `adj` flag (needed for `Mail-free` when a
packet crosses an `Edge = 1.5` non-adjacent junction where `adj` is set to `false`). -/
def MailPacket.sameContent {InfoVal : Type*} (p q : MailPacket InfoVal) : Prop :=
  p.info = q.info ∧ p.fromAddr = q.fromAddr ∧ p.toAddr = q.toAddr

instance {InfoVal : Type*} [DecidableEq InfoVal] (p q : MailPacket InfoVal) :
    Decidable (p.sameContent q) := by
  unfold MailPacket.sameContent; infer_instance

/-- `Mail-to-receive(k, d)` (p. 173, eq. (9.5) + three boundary rules):
reads `Mail_{peer(k, d)}` from the neighbor in direction `j(k, d)`, returning `#` (`none`)
if `Edge = ∞` or `peer` is undefined, and setting `.adj` to `true` (`1`) at `Edge = 1`
or `false` (`0`) at `Edge = 1.5`. -/
def mailToReceive {InfoVal : Type*} (k : MailKind) (d : Dir) (e : EdgeVal)
    (nbMail : MailInd → Option (MailPacket InfoVal)) : Option (MailPacket InfoVal) :=
  match peer k d e with
  | none => none
  | some p =>
    match nbMail p with
    | none => none
    | some pkt =>
      match e with
      | .adjColony => some { pkt with adj := true }
      | .extColony => some { pkt with adj := false }
      | _          => some pkt

/-! ### 2. `Mail-free`, `Mail-legal`, and Algorithms 18.1–18.5 (pp. 173–178) -/

/-- Integer sign function `sign(z) ∈ {-1, 0, 1}`. -/
def signInt (z : ℤ) : ℤ :=
  if z < 0 then -1 else if 0 < z then 1 else 0

theorem signInt_ne_one_iff (z : ℤ) : signInt z ≠ 1 ↔ z ≤ 0 := by
  unfold signInt; split_ifs <;> omega

theorem signInt_ne_neg_one_iff (z : ℤ) : signInt z ≠ -1 ↔ 0 ≤ z := by
  unfold signInt; split_ifs <;> omega

/-- **Condition `Mail-free_{k, d}` (eq. (18.1), p. 173):**
A cell at address `addr` with current mail `cur`, incoming mail `incoming`, and downstream
neighbor mail `downstream` (in direction `-j`) is free to accept `incoming` if:
1. (on receiving/intra tracks) `incoming` is not destined for an earlier address
   (`sign(addr - incoming.toAddr) ≠ -j`), and
2. `cur = #`, or `cur` has already been forwarded downstream (`sameContent`), or `cur` has
   reached its destination (`cur.toAddr = addr`). -/
def MailFree {InfoVal : Type*} (k : MailKind) (d : Dir) (addr : ℤ)
    (cur incoming downstream : Option (MailPacket InfoVal)) : Prop :=
  let j := jDir k d
  (match incoming with
   | none => True
   | some p => (k ≠ .intra ∧ d = .right) ∨ signInt (addr - p.toAddr) ≠ -j.sign) ∧
  (match cur with
   | none => True
   | some p0 =>
     (∃ pD, downstream = some pD ∧ p0.sameContent pD) ∨
     ((k = .intra ∨ d = .left) ∧ p0.toAddr = addr))

/-- Guarded `Mail-free` preventing premature `#`-forwarding (prose line 7862 "with a defined
value" + line 7943): an already-posted packet `p0` is overwritten by `#` only once the final
packet (`fromAddr = endFrom`) has passed through (or `cur = #`). -/
def MailFreeGuarded {InfoVal : Type*} (k : MailKind) (d : Dir) (endFrom addr : ℤ)
    (cur incoming downstream : Option (MailPacket InfoVal)) : Prop :=
  MailFree k d addr cur incoming downstream ∧
  (incoming = none → match cur with | none => True | some p0 => p0.fromAddr = endFrom)

/-- Literal `Mail-legal_{k, d}(r)` printed on p. 174 (line 7883), checking
`sign(Addr - cur.Toaddr) ≠ r` instead of `≠ -j` (shown erroneous in `erratum_18_mail_legal_sign`). -/
def MailLegalPaper {InfoVal : Type*} (r : Dir) (addr : ℤ)
    (cur nb : Option (MailPacket InfoVal)) : Prop :=
  match cur with
  | none => True
  | some p =>
    signInt (addr - p.toAddr) ≠ r.sign ∧
    match nb with
    | none => True
    | some q =>
      (q.toAddr - p.toAddr = 0 ∨ q.toAddr - p.toAddr = r.sign) ∧
      (q.fromAddr - p.fromAddr = 0 ∨ q.fromAddr - p.fromAddr = r.sign)

/-- Repaired `Mail-legal_{k, d}(r)` matching the prose on p. 173 (line 7874):
checks that `cur` has not passed its destination in direction `-j` (on receiving/intra tracks),
and that `toAddr` and `fromAddr` increase by `0` or `r` toward neighbor `r`. -/
def MailLegal {InfoVal : Type*} (k : MailKind) (d r : Dir) (addr : ℤ)
    (cur nb : Option (MailPacket InfoVal)) : Prop :=
  let j := jDir k d
  match cur with
  | none => True
  | some p =>
    ((k ≠ .intra ∧ d = .right) ∨ signInt (addr - p.toAddr) ≠ -j.sign) ∧
    match nb with
    | none => True
    | some q =>
      (q.toAddr - p.toAddr = 0 ∨ q.toAddr - p.toAddr = r.sign) ∧
      (q.fromAddr - p.fromAddr = 0 ∨ q.fromAddr - p.fromAddr = r.sign)

/-- **Erratum (Section 18, p. 174, `Mail-legal` direction sign):**
For rightward mail (`k = +1`, `d = -1`, `j = -1`), a valid in-transit packet with `toAddr = 5`
passing through cell `addr = 2` (with left neighbor holding `toAddr = 4`) fails the printed
`MailLegalPaper` at `r = j = -1` (since `sign(2 - 5) = -1 = r`), whereas the repaired
`MailLegal` (checking `≠ -j = +1`) accepts it! -/
theorem erratum_18_mail_legal_sign :
    let cur : Option (MailPacket Unit) := some ⟨(), 5, 5, true⟩
    let nbL : Option (MailPacket Unit) := some ⟨(), 4, 4, true⟩
    ¬ MailLegalPaper .left 2 cur nbL ∧
    MailLegal .right .left .left 2 cur nbL := by
  refine ⟨?_, ?_⟩
  · simp [MailLegalPaper, signInt, Dir.sign]
  · simp [MailLegal, jDir, signInt, Dir.sign]

open Classical in
/-- **Algorithm 18.1 (`Move-mail(k, d)`):**
If `cur` fails `MailLegal` toward downstream `-j`, erase to `#`; otherwise if `MailFreeGuarded`
and `MailLegal` toward upstream `j` hold, replace `cur` with `incoming`. -/
noncomputable def moveMailStep {InfoVal : Type*} (k : MailKind) (d : Dir) (endFrom addr : ℤ)
    (cur incoming nbUp nbDown : Option (MailPacket InfoVal)) : Option (MailPacket InfoVal) :=
  let j := jDir k d
  if ¬ MailLegal k d j.neg addr cur nbDown then
    none
  else if MailFreeGuarded k d endFrom addr cur incoming nbDown ∧ MailLegal k d j addr cur nbUp then
    incoming
  else
    cur

/-- **Algorithm 18.2 (`Receive-mail(k, F, G, S, a, b, n)`):**
When `addr ∈ [b, b + n)` and the upstream mail packet has `toAddr = addr`, writes `pkt.info`
into slice `((pkt.fromAddr - a) mod S)` of receiver field `G`. -/
def receiveMailStep {InfoVal : Type*} (S : ℕ) (a b n addr : ℤ)
    (incoming : Option (MailPacket InfoVal)) (G : ℤ → InfoVal) : ℤ → InfoVal :=
  match incoming with
  | none => G
  | some pkt =>
    if b ≤ addr ∧ addr < b + n ∧ addr = pkt.toAddr then
      fun slice => if slice = (pkt.fromAddr - a) % (S : ℤ) then pkt.info else G slice
    else
      G

/-- **Algorithm 18.3 (`Post-mail(1, F, G, S, a, b, n)`):**
Posts slices `F(S - 1), ..., F(0)` backwards from address `a + n - 1` down to `a` onto
`Mail_{1, 1}`, waiting for the right neighbor to finish posting and for each slice to be
forwarded rightward before advancing. -/
def postMailRightStep {InfoVal : Type*} [DecidableEq InfoVal]
    (S : ℕ) (a b n addr : ℤ) (F : ℤ → InfoVal)
    (cur rightNb : Option (MailPacket InfoVal)) : Option (MailPacket InfoVal) :=
  let addr' := addr - a
  if 0 ≤ addr' ∧ addr' < n then
    match cur with
    | none =>
      let readyToPost : Bool :=
        decide (addr' = n - 1) ||
        match rightNb with
        | some pR => decide (pR.toAddr - b = (S : ℤ) * (addr' + 1))
        | none    => false
      if readyToPost then
        some ⟨F ((S : ℤ) - 1), addr, b + (S : ℤ) * addr' + ((S : ℤ) - 1), true⟩
      else
        none
    | some p0 =>
      match rightNb with
      | some pR =>
        if p0.fromAddr = addr ∧ p0.sameContent pR then
          let i := (p0.toAddr - b) % (S : ℤ)
          if i ≠ 0 then
            some ⟨F (i - 1), addr, p0.toAddr - 1, true⟩
          else if addr' = 0 then
            none
          else
            some p0
        else
          some p0
      | none => some p0
  else
    cur

/-- **Algorithm 18.4 (`Post-mail(k, F, G, S, a, b, n)`):**
General directional posting rule for `k ∈ {-1, 0, 1}` with `δ_j = (j + 1) / 2 ∈ {0, 1}`. -/
def postMailStep {InfoVal : Type*} [DecidableEq InfoVal]
    (k : MailKind) (S : ℕ) (a b n addr : ℤ) (F : ℤ → InfoVal)
    (cur fwdNb : Option (MailPacket InfoVal)) : Option (MailPacket InfoVal) :=
  let d : Dir := if k ≠ .intra then .right else if a ≤ b then .right else .left
  let j := jDir k d
  let dj : ℤ := (j.sign + 1) / 2
  let dnj : ℤ := (j.neg.sign + 1) / 2
  let addr' := addr - a
  if 0 ≤ addr' ∧ addr' < n then
    match cur with
    | none =>
      let readyToPost : Bool :=
        decide (addr' = dnj * (n - 1)) ||
        match fwdNb with
        | some pF => decide (pF.toAddr - b = (S : ℤ) * (addr' - j.sign) - dj * ((S : ℤ) - 1))
        | none    => false
      if readyToPost then
        some ⟨F (dnj * ((S : ℤ) - 1)), addr, b + (S : ℤ) * addr' + dnj * ((S : ℤ) - 1), true⟩
      else
        none
    | some p0 =>
      match fwdNb with
      | some pF =>
        if p0.fromAddr = addr ∧ p0.sameContent pF then
          let i := (p0.toAddr - b) % (S : ℤ)
          if i ≠ dj * ((S : ℤ) - 1) then
            some ⟨F (i + j.sign), addr, p0.toAddr + j.sign, true⟩
          else if addr' = dj * (n - 1) then
            none
          else
            some p0
        else
          some p0
      | none => some p0
  else
    cur

/-- Algorithm 18.4 reduces identically to Algorithm 18.3 when `k = +1` (`MailKind.right`). -/
theorem postMailStep_right_eq {InfoVal : Type*} [DecidableEq InfoVal]
    (S : ℕ) (a b n addr : ℤ) (F : ℤ → InfoVal)
    (cur fwdNb : Option (MailPacket InfoVal)) :
    postMailStep .right S a b n addr F cur fwdNb =
      postMailRightStep S a b n addr F cur fwdNb := by
  unfold postMailStep postMailRightStep
  simp only [ne_eq, jDir, Dir.neg, Dir.sign]
  norm_num
  simp only [sub_eq_add_neg]

/-- **Algorithm 18.5 (`Copy`):** Parameters `(d, S₁, S₂)` and age-step budget `⌈λ S Q⌉`. -/
structure CopySpec where
  a   : ℤ
  b   : ℤ
  n1  : ℕ
  n2  : ℕ
  Q   : ℕ
  lam : ℝ

def CopySpec.dir (c : CopySpec) : Dir :=
  if c.a ≤ c.b then .right else .left

def CopySpec.S1 (c : CopySpec) : ℕ :=
  if c.n2 < c.n1 then c.n1 / c.n2 else 1

def CopySpec.S2 (c : CopySpec) : ℕ :=
  if c.n2 < c.n1 then 1 else c.n2 / c.n1

noncomputable def CopySpec.ageSteps (c : CopySpec) : ℕ :=
  Nat.ceil (c.lam * (max c.S1 c.S2 : ℝ) * (c.Q : ℝ))

/-- **Erratum (Section 18, Algs. 18.1 & 18.3 — Premature `#`-forwarding deadlock):**
Without guarding `Move-mail` against overwriting a defined packet with unposted `#` from the
left neighbor: if `Q = 3`, `Mail(0) = #`, `Mail(1) = pkt 1`, `Mail(2) = pkt 1`, then raw
`MailFree` holds at cell `1` for `incoming = #`, allowing `Move-mail` to reset `Mail(1) ← #`;
afterwards BOTH cell `0` and cell `1` fail `Post-mail`'s trigger condition and remain `#`. -/
theorem erratum_18_premature_blank_deadlock :
    let pkt1 : MailPacket Unit := ⟨(), 1, 1, true⟩
    MailFree .right .right 1 (some pkt1) none (some pkt1) ∧
    postMailRightStep 1 0 0 3 0 (fun _ => ()) none none = none ∧
    postMailRightStep 1 0 0 3 1 (fun _ => ()) none (some pkt1) = none ∧
    ¬ MailFreeGuarded .right .right 0 1 (some pkt1) none (some pkt1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨trivial, Or.inl ⟨⟨(), 1, 1, true⟩, rfl, rfl, rfl, rfl⟩⟩
  · decide
  · decide
  · rintro ⟨_, hguard⟩
    have h0 := hguard rfl
    norm_num at h0

/-! ### 3. Complete Proof of Lemma 18.1 (Asynchronous Pipeline Delivery Bound) -/

/-- Packet carrying cell `x`'s track value `F x` with `fromAddr = toAddr = x`. -/
def mkPkt {InfoVal : Type*} (F : ℕ → InfoVal) (x : ℕ) (adj : Bool) : MailPacket InfoVal :=
  ⟨F x, (x : ℤ), (x : ℤ), adj⟩

/-- Combined guarded `Post-mail(1, F, G, 1, 0, 0, Q)` + `Move-mail(1, ·)` step at cell `y`
along the chain `0, 1, ..., shift + Q - 1` (sending colony `[0, Q)`, channel `[Q, shift)`,
receiving colony `[shift, shift + Q)`). -/
def pipelineStep {InfoVal : Type*} [DecidableEq InfoVal]
    (Q shift : ℕ) (F : ℕ → InfoVal) (adjFlag : Bool)
    (y : ℕ) (mL m0 mR : Option (MailPacket InfoVal)) : Option (MailPacket InfoVal) :=
  if y < Q then
    match m0 with
    | none =>
      if y = Q - 1 then
        some (mkPkt F y true)
      else
        match mR with
        | some pR => if pR.toAddr = (y + 1 : ℤ) then some (mkPkt F y true) else none
        | none    => none
    | some p0 =>
      if 0 < y then
        match mL with
        | some pL =>
          match mR with
          | some pR => if p0.sameContent pR then some pL else some p0
          | none    => some p0
        | none => some p0
      else
        some p0
  else
    match mL with
    | none => m0
    | some pL =>
      let inc : MailPacket InfoVal := if y = shift then { pL with adj := adjFlag } else pL
      let notPast : Bool := decide (y < shift ∨ ((y - shift : ℕ) : ℤ) ≤ inc.toAddr)
      let free : Bool :=
        match m0 with
        | none => true
        | some p0 =>
          (match mR with | some pR => decide (p0.sameContent pR) | none => false) ||
          decide (shift ≤ y ∧ p0.toAddr = ((y - shift : ℕ) : ℤ))
      if notPast && free then some inc else m0

/-- Asynchronous variable-period mail trajectory on the damage-free chain `0, ..., shift + Q - 1`
starting at time `t₀` with all mail slots `#` (`none`), obeying Condition 10.16(b) (dwell bounds
`[T_lo, T_hi]`) and Condition 10.16(e) (atomicity with observation time `t' ∈ (σ₁, σ₂ - T_lo / 4]`). -/
structure AsyncMailChain (InfoVal : Type*) [DecidableEq InfoVal]
    (Q shift : ℕ) (F : ℕ → InfoVal) (adjFlag : Bool) (t₀ T_lo T_hi : ℝ) where
  hQ : 1 ≤ Q
  hShift : Q ≤ shift
  hT_lo : 0 < T_lo
  hT : T_lo ≤ T_hi
  mail : ℕ → ℝ → Option (MailPacket InfoVal)
  sw : ℕ → ℕ → ℝ
  sw_zero : ∀ y, sw y 0 = t₀
  dwell_lb : ∀ y k, T_lo ≤ sw y (k + 1) - sw y k
  dwell_ub : ∀ y k, sw y (k + 1) - sw y k ≤ T_hi
  init_blank : ∀ y, y ≤ shift + Q - 1 → mail y t₀ = none
  const_on_dwell : ∀ y k t, sw y k ≤ t → t < sw y (k + 1) → mail y t = mail y (sw y k)
  obs_trans : ∀ y, y ≤ shift + Q - 1 → ∀ k, ∃ t' : ℝ,
    sw y k < t' ∧ t' ≤ sw y (k + 1) - T_lo / 4 ∧
    mail y (sw y (k + 1)) =
      pipelineStep Q shift F adjFlag y
        (if 0 < y then mail (y - 1) t' else none)
        (mail y t')
        (if y < shift + Q - 1 then mail (y + 1) t' else none)

namespace AsyncMailChain

variable {InfoVal : Type*} [DecidableEq InfoVal]
  {Q shift : ℕ} {F : ℕ → InfoVal} {adjFlag : Bool} {t₀ T_lo T_hi : ℝ}

/-- First (minimum) active wave number at cell `y`: `Q - y` for sending cells `y < Q`
(which post packet `y`), and `1` for channel/receiving cells `y ≥ Q` (which first receive
packet `Q - 1`). Wave `w` carries packet `p = Q - w`. -/
def minWave (Q y : ℕ) : ℕ :=
  if y < Q then Q - y else 1

/-- Last (maximum) active wave number at cell `y`: `Q` before the receiving colony (packet `0`),
and `shift + Q - y` inside the receiving colony (stopping at destination packet `y - shift`). -/
def maxWave (Q shift y : ℕ) : ℕ :=
  if y < shift then Q else shift + Q - y

/-- Initial (blank `#`) effective wave number of cell `y`: `minWave Q y - 1`. -/
def initWave (Q y : ℕ) : ℕ :=
  minWave Q y - 1

/-- Expected mail slot at cell `y` for effective wave `w ∈ [initWave Q y, maxWave Q shift y]`:
`none` (`#`) when `w = initWave Q y`, and `some (mkPkt F (Q - w) ...)` when `minWave Q y ≤ w`. -/
def waveSlot (Q shift : ℕ) (F : ℕ → InfoVal) (adjFlag : Bool) (y w : ℕ) :
    Option (MailPacket InfoVal) :=
  if w < minWave Q y then none
  else some (mkPkt F (Q - w) (if shift ≤ y then adjFlag else true))

/-- Decode the effective wave number of cell `y` from its mail slot:
`initWave Q y` if `#` (`none`), and `Q - p.toAddr.toNat` if `some p`. -/
def effWaveOfSlot (Q y : ℕ) : Option (MailPacket InfoVal) → ℕ
  | none   => initWave Q y
  | some p => Q - p.toAddr.toNat

/-- Continuous-time effective wave `effWave C y t` of cell `y` at time `t`. -/
def effWave (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) (y : ℕ) (t : ℝ) : ℕ :=
  effWaveOfSlot Q y (C.mail y t)

/-- Predicate that packet `x < Q` (wave `Q - x`) has reached cell `y` by time `t`. -/
def HasReached (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (x y : ℕ) (t : ℝ) : Prop :=
  Q - x ≤ C.effWave y t

omit [DecidableEq InfoVal] in
theorem effWaveOfSlot_waveSlot {y w : ℕ} (hQ : 1 ≤ Q) (hShift : Q ≤ shift)
    (_hy : y ≤ shift + Q - 1) (hlo : initWave Q y ≤ w) (hhi : w ≤ maxWave Q shift y) :
    effWaveOfSlot Q y (waveSlot Q shift F adjFlag y w) = w := by
  unfold waveSlot
  by_cases hlt : w < minWave Q y
  · simp only [hlt, ite_true, effWaveOfSlot]
    unfold initWave minWave at hlo hlt ⊢; split_ifs at hlo hlt ⊢ <;> omega
  · simp only [hlt, ite_false, effWaveOfSlot, mkPkt, Int.toNat_natCast]
    unfold minWave at hlt; unfold maxWave at hhi
    split_ifs at hlt hhi <;> omega

omit [DecidableEq InfoVal] in
theorem waveSlot_init (y : ℕ) :
    waveSlot Q shift F adjFlag y (initWave Q y) = none := by
  unfold waveSlot initWave minWave
  by_cases hy : y < Q <;> simp only [hy, ite_true, ite_false]
  · have : Q - y - 1 < Q - y := by omega
    simp [this]
  · simp

theorem sw_strictMono (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) (y : ℕ) :
    StrictMono (C.sw y) := by
  apply strictMono_nat_of_lt_succ
  intro k
  linarith [C.dwell_lb y k, C.hT_lo]

theorem sw_ge_t0 (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) (y k : ℕ) :
    t₀ ≤ C.sw y k := by
  induction k with
  | zero => rw [C.sw_zero]
  | succ k ih => linarith [C.dwell_lb y k, C.hT_lo]

theorem sw_ge (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) (y k : ℕ) :
    t₀ + (k : ℝ) * T_lo ≤ C.sw y k := by
  induction k with
  | zero => simp [C.sw_zero]
  | succ k ih => push_cast; linarith [C.dwell_lb y k]

theorem exists_sw_gt (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) (y : ℕ) (t : ℝ) :
    ∃ k : ℕ, t < C.sw y k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((t - t₀) / T_lo)
  refine ⟨k, ?_⟩
  have h1 : t - t₀ < (k : ℝ) * T_lo := (div_lt_iff₀ C.hT_lo).mp hk
  linarith [C.sw_ge y k]

open Classical in
noncomputable def dwellIdx (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (y : ℕ) (t : ℝ) : ℕ :=
  Nat.find (C.exists_sw_gt y t) - 1

theorem dwellIdx_spec (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (y : ℕ) {t : ℝ} (ht : t₀ ≤ t) :
    C.sw y (C.dwellIdx y t) ≤ t ∧ t < C.sw y (C.dwellIdx y t + 1) := by
  classical
  unfold dwellIdx
  set k := Nat.find (C.exists_sw_gt y t)
  have hk_gt : t < C.sw y k := Nat.find_spec (C.exists_sw_gt y t)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, C.sw_zero] at hk_gt
    linarith
  have hk_sub : k - 1 + 1 = k := by omega
  rw [hk_sub]
  refine ⟨?_, hk_gt⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min (C.exists_sw_gt y t) (show k - 1 < k by omega) hlt

theorem dwellIdx_eq_of_mem (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (y : ℕ) {t : ℝ} {k : ℕ} (h1 : C.sw y k ≤ t) (h2 : t < C.sw y (k + 1)) :
    C.dwellIdx y t = k := by
  have ht : t₀ ≤ t := le_trans (C.sw_ge_t0 y k) h1
  have ⟨hs1, hs2⟩ := C.dwellIdx_spec y ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsw := (C.sw_strictMono y).monotone (show C.dwellIdx y t + 1 ≤ k from hlt)
    linarith
  · have hsw := (C.sw_strictMono y).monotone (show k + 1 ≤ C.dwellIdx y t from hgt)
    linarith

theorem dwellIdx_mono (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (y : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₀ ≤ t₁) (hle : t₁ ≤ t₂) :
    C.dwellIdx y t₁ ≤ C.dwellIdx y t₂ := by
  have ⟨h1lo, _⟩ := C.dwellIdx_spec y ht₁
  have ⟨_, h2hi⟩ := C.dwellIdx_spec y (ht₁.trans hle)
  by_contra hgt
  push Not at hgt
  have hsw := (C.sw_strictMono y).monotone (show C.dwellIdx y t₂ + 1 ≤ C.dwellIdx y t₁ from hgt)
  linarith

theorem eval_eq_sw_dwellIdx (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (y : ℕ) {t : ℝ} (ht : t₀ ≤ t) :
    C.mail y t = C.mail y (C.sw y (C.dwellIdx y t)) := by
  have ⟨h1, h2⟩ := C.dwellIdx_spec y ht
  exact C.const_on_dwell y (C.dwellIdx y t) t h1 h2

theorem dwellIdx_le_succ_in_quarter_Tlo (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    (y : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₀ ≤ t₁) (hle : t₁ ≤ t₂) (hbound : t₂ ≤ t₁ + T_lo / 4) :
    C.dwellIdx y t₂ ≤ C.dwellIdx y t₁ + 1 := by
  have ⟨_, h1hi⟩ := C.dwellIdx_spec y ht₁
  have ⟨h2lo, _⟩ := C.dwellIdx_spec y (ht₁.trans hle)
  by_contra hgt
  push Not at hgt
  have hsw := (C.sw_strictMono y).monotone (show C.dwellIdx y t₁ + 2 ≤ C.dwellIdx y t₂ from hgt)
  have hlb := C.dwell_lb y (C.dwellIdx y t₁ + 1)
  linarith [C.hT_lo]

/-- **2-step observation lemma (Lemma 18.1 timing engine):**
For any cell `y ≤ shift + Q - 1` and any time `T ≥ t₀`, there is a switching step `k` with
`sw y (k + 1) ≤ T + 2 * T_hi` whose observation time `t'` satisfies `T < t'`. -/
theorem exists_switch_observing_after (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    {y : ℕ} (hy : y ≤ shift + Q - 1) {T : ℝ} (hT : t₀ ≤ T) :
    ∃ (k : ℕ) (t' : ℝ),
      T < t' ∧ C.sw y k < t' ∧ t' ≤ C.sw y (k + 1) - T_lo / 4 ∧
      C.sw y (k + 1) ≤ T + 2 * T_hi ∧
      C.mail y (C.sw y (k + 1)) =
        pipelineStep Q shift F adjFlag y
          (if 0 < y then C.mail (y - 1) t' else none)
          (C.mail y t')
          (if y < shift + Q - 1 then C.mail (y + 1) t' else none) := by
  set k₀ := C.dwellIdx y T
  have ⟨hlo, hhi⟩ := C.dwellIdx_spec y hT
  obtain ⟨t', ht'_lo, ht'_hi, hobs⟩ := C.obs_trans y hy (k₀ + 1)
  have hsw1 : C.sw y (k₀ + 1) ≤ T + T_hi := by linarith [C.dwell_ub y k₀]
  have hsw2 : C.sw y (k₀ + 2) ≤ T + 2 * T_hi := by linarith [C.dwell_ub y (k₀ + 1)]
  exact ⟨k₀ + 1, t', lt_trans hhi ht'_lo, ht'_lo, ht'_hi, hsw2, hobs⟩

/-- **Unified One-Step Wave Law for `pipelineStep`:**
On states matching `waveSlot` with neighbor wave invariant `0 ≤ wL - w0 ≤ 1` and `0 ≤ w0 - wR ≤ 1`,
cell `y` advances from wave `w0` to `w0 + 1` **if and only if**:
`w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0)`,
and otherwise remains at `waveSlot ... y w0`! -/
theorem pipelineStep_waveSlot {y wL w0 wR : ℕ}
    (hQ : 1 ≤ Q) (hShift : Q ≤ shift) (hy : y ≤ shift + Q - 1)
    (hw0_lo : initWave Q y ≤ w0) (hw0_hi : w0 ≤ maxWave Q shift y)
    (hwL_lo : 0 < y → initWave Q (y - 1) ≤ wL)
    (hwL_hi : 0 < y → wL ≤ maxWave Q shift (y - 1))
    (hwR_lo : y < shift + Q - 1 → initWave Q (y + 1) ≤ wR)
    (hwR_hi : y < shift + Q - 1 → wR ≤ maxWave Q shift (y + 1))
    (hLagL : 0 < y → w0 ≤ wL ∧ wL ≤ w0 + 1)
    (hLagR : y < shift + Q - 1 → wR ≤ w0 ∧ w0 ≤ wR + 1) :
    pipelineStep Q shift F adjFlag y
      (if 0 < y then waveSlot Q shift F adjFlag (y - 1) wL else none)
      (waveSlot Q shift F adjFlag y w0)
      (if y < shift + Q - 1 then waveSlot Q shift F adjFlag (y + 1) wR else none) =
    if w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0) then
      waveSlot Q shift F adjFlag y (w0 + 1)
    else
      waveSlot Q shift F adjFlag y w0 := by
  have _ := hwR_hi
  by_cases hyQ : y < Q
  · -- Case A: Sending cell `y < Q` (`minWave = Q - y`, `initWave = Q - y - 1`, `maxWave = Q`)
    have hminY : minWave Q y = Q - y := by simp [minWave, hyQ]
    have hinitY : initWave Q y = Q - y - 1 := by simp [initWave, hminY]
    have hmaxY : maxWave Q shift y = Q := by simp [maxWave, show y < shift by omega]
    have hnotShift : ¬ shift ≤ y := by omega
    by_cases hblank : w0 < minWave Q y
    · -- Subcase A1: `w0 = Q - y - 1` (`waveSlot ... y w0 = none`)
      have hw0_eq : w0 = Q - y - 1 := by omega
      have hslot0 : waveSlot Q shift F adjFlag y w0 = none := by simp [waveSlot, hblank]
      have hslot1 : waveSlot Q shift F adjFlag y (w0 + 1) = some (mkPkt F y true) := by
        have hge : ¬ (w0 + 1 < minWave Q y) := by omega
        have hsub : Q - (w0 + 1) = y := by omega
        simp [waveSlot, hge, hsub, hnotShift]
      -- Note: if `0 < y`, then `initWave Q (y - 1) = Q - y = w0 + 1`, so `wL = w0 + 1` automatically!
      have hL_auto : 0 < y → wL = w0 + 1 := by
        intro hy0
        have h1 := hwL_lo hy0
        have h2 := (hLagL hy0).2
        have hinitL : initWave Q (y - 1) = Q - y := by
          unfold initWave minWave; simp [show y - 1 < Q by omega]; omega
        omega
      by_cases hyEnd : y = Q - 1
      · -- `y = Q - 1`: `w0 = 0`, so `wR = 0 = w0` automatically!
        have hR_auto : y < shift + Q - 1 → wR = w0 := by
          intro hlt; have := (hLagR hlt).1; omega
        have hcond : w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0) :=
          ⟨by omega, hL_auto, hR_auto⟩
        rw [ite_eq_left hcond]
        simp only [pipelineStep, hyQ, ite_true, hslot0, hslot1]
        simp [hyEnd]
      · -- `y < Q - 1`: `y + 1 < Q`, `minWave Q (y + 1) = Q - y - 1 = w0`
        have hylt : y < shift + Q - 1 := by omega
        have hy1Q : y + 1 < Q := by omega
        have hminR : minWave Q (y + 1) = w0 := by simp [minWave, hy1Q]; omega
        have hlagR := hLagR hylt
        by_cases hReq : wR = w0
        · have hcond : w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0) :=
            ⟨by omega, hL_auto, fun _ => hReq⟩
          have hslotR : waveSlot Q shift F adjFlag (y + 1) wR =
              some (mkPkt F (y + 1) (if shift ≤ y + 1 then adjFlag else true)) := by
            have hge : ¬ (wR < minWave Q (y + 1)) := by omega
            have hsub : Q - wR = y + 1 := by omega
            simp [waveSlot, hge, hsub]
          rw [ite_eq_left hcond]
          simp only [pipelineStep, hyQ, ite_true, hslot0, hyEnd, ite_false, hylt, hslotR, mkPkt,
            hslot1]
          simp
        · have hcond : ¬ (w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0)) :=
            fun h => hReq (h.2.2 hylt)
          have hRlt : wR < minWave Q (y + 1) := by omega
          have hslotR : waveSlot Q shift F adjFlag (y + 1) wR = none := by
            simp [waveSlot, hRlt]
          rw [ite_eq_right hcond]
          simp only [pipelineStep, hyQ, ite_true, hslot0, hyEnd, ite_false, hylt, hslotR]
    · -- Subcase A2: `minWave Q y ≤ w0` (`waveSlot ... y w0 = some (mkPkt F (Q - w0) true)`)
      have hslot0 : waveSlot Q shift F adjFlag y w0 = some (mkPkt F (Q - w0) true) := by
        simp [waveSlot, hblank, hnotShift]
      by_cases hy0 : 0 < y
      · have hylt : y < shift + Q - 1 := by omega
        have hlagL := hLagL hy0
        have hlagR := hLagR hylt
        have hminL : minWave Q (y - 1) = Q - (y - 1) := by simp [minWave, show y - 1 < Q by omega]
        have hminR : minWave Q (y + 1) ≤ w0 := by
          unfold minWave; split_ifs <;> omega
        by_cases hcond : w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0)
        · have hwL : wL = w0 + 1 := hcond.2.1 hy0
          have hwR : wR = w0 := hcond.2.2 hylt
          have hslotL : waveSlot Q shift F adjFlag (y - 1) wL = some (mkPkt F (Q - (w0 + 1)) true) := by
            rw [hwL]
            have hge : ¬ (w0 + 1 < minWave Q (y - 1)) := by omega
            have hns : ¬ shift ≤ y - 1 := by omega
            simp [waveSlot, hge, hns]
          have hslotR : waveSlot Q shift F adjFlag (y + 1) wR =
              some (mkPkt F (Q - w0) (if shift ≤ y + 1 then adjFlag else true)) := by
            rw [hwR]
            have hge : ¬ (w0 < minWave Q (y + 1)) := by omega
            simp [waveSlot, hge]
          have hslot1 : waveSlot Q shift F adjFlag y (w0 + 1) = some (mkPkt F (Q - (w0 + 1)) true) := by
            have hge : ¬ (w0 + 1 < minWave Q y) := by omega
            simp [waveSlot, hge, hnotShift]
          have hsame : (mkPkt F (Q - w0) true).sameContent
              (mkPkt F (Q - w0) (if shift ≤ y + 1 then adjFlag else true)) := ⟨rfl, rfl, rfl⟩
          rw [ite_eq_left hcond]
          simp only [pipelineStep, hyQ, ite_true, hslot0, hy0, hylt, hslotL, hslotR, hsame, hslot1]
        · rw [ite_eq_right hcond]
          simp only [pipelineStep, hyQ, ite_true, hslot0, hy0, hylt]
          -- Show `pipelineStep` leaves `some (mkPkt F (Q - w0) true)` unchanged!
          by_cases hLlt : wL < minWave Q (y - 1)
          · simp [waveSlot, hLlt]
          · have hnsL : ¬ shift ≤ y - 1 := by omega
            have hslotL : waveSlot Q shift F adjFlag (y - 1) wL = some (mkPkt F (Q - wL) true) := by
              simp [waveSlot, hLlt, hnsL]
            rw [hslotL]
            by_cases hRlt : wR < minWave Q (y + 1)
            · simp [waveSlot, hRlt]
            · have hslotR : waveSlot Q shift F adjFlag (y + 1) wR =
                  some (mkPkt F (Q - wR) (if shift ≤ y + 1 then adjFlag else true)) := by
                simp [waveSlot, hRlt]
              rw [hslotR]
              dsimp only
              by_cases hsame : (mkPkt F (Q - w0) true).sameContent
                  (mkPkt F (Q - wR) (if shift ≤ y + 1 then adjFlag else true))
              · simp only [hsame, ite_true]
                -- `sameContent` implies `Q - w0 = Q - wR`, so `wR = w0`; hence `wL = w0`!
                have hto : ((Q - w0 : ℕ) : ℤ) = ((Q - wR : ℕ) : ℤ) := hsame.2.2
                have hwR_eq : wR = w0 := by omega
                have hwL_le : wL ≤ Q := by
                  have := hwL_hi hy0
                  unfold maxWave at this
                  have hltS : y - 1 < shift := by omega
                  simp [hltS] at this; exact this
                have hwL_eq : wL = w0 := by
                  by_contra hne
                  have hwL1 : wL = w0 + 1 := by omega
                  exact hcond ⟨by omega, fun _ => hwL1, fun _ => hwR_eq⟩
                rw [hwL_eq]
              · simp only [hsame, ite_false]
      · -- `y = 0`: `minWave = Q = maxWave`, so `w0 = Q` and `pipelineStep` stays `m0`
        have hnotlt : ¬ w0 < maxWave Q shift y := by omega
        simp [pipelineStep, hyQ, hslot0, hy0, hnotlt]
  · -- Case B: Channel / receiving cell `Q ≤ y ≤ shift + Q - 1` (`minWave = 1`, `initWave = 0`)
    have hy0 : 0 < y := by omega
    have hminY : minWave Q y = 1 := by simp [minWave, hyQ]
    have hinitY : initWave Q y = 0 := by simp [initWave, hminY]
    have hlagL := hLagL hy0
    have hminL : minWave Q (y - 1) = 1 := by
      unfold minWave; split_ifs with h <;> omega
    -- Note: `w0 < maxWave Q shift y` ↔ `y < shift ∨ (y - shift : ℕ) < Q - w0`!
    by_cases hblank : w0 < minWave Q y
    · -- Subcase B1: `w0 = 0` (`waveSlot ... y 0 = none`)
      have hw0_eq : w0 = 0 := by omega
      have hslot0 : waveSlot Q shift F adjFlag y w0 = none := by simp [waveSlot, hblank]
      have hR_auto : y < shift + Q - 1 → wR = w0 := by
        intro hlt; have := (hLagR hlt).1; omega
      have hmaxPos : 0 < maxWave Q shift y := by unfold maxWave; split_ifs <;> omega
      by_cases hwL1 : wL = 1
      · have hcond : w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0) :=
          ⟨by omega, fun _ => by omega, hR_auto⟩
        have hslotL : waveSlot Q shift F adjFlag (y - 1) wL =
            some (mkPkt F (Q - 1) (if shift ≤ y - 1 then adjFlag else true)) := by
          rw [hwL1]
          have hge : ¬ (1 < minWave Q (y - 1)) := by omega
          simp [waveSlot, hge]
        have hslot1 : waveSlot Q shift F adjFlag y (w0 + 1) =
            some (mkPkt F (Q - 1) (if shift ≤ y then adjFlag else true)) := by
          rw [hw0_eq]
          have hge : ¬ (0 + 1 < minWave Q y) := by omega
          simp [waveSlot, hge]
        have hinc_eq : (if y = shift then { mkPkt F (Q - 1) (if shift ≤ y - 1 then adjFlag else true) with adj := adjFlag }
            else mkPkt F (Q - 1) (if shift ≤ y - 1 then adjFlag else true)) =
            mkPkt F (Q - 1) (if shift ≤ y then adjFlag else true) := by
          have hadj : (if y = shift then adjFlag else if shift ≤ y - 1 then adjFlag else true) =
              (if shift ≤ y then adjFlag else true) := by
            split_ifs <;> first | rfl | omega
          cases hys : decide (y = shift) <;> simp_all [mkPkt]
        have hnotPast : y < shift ∨ ((y - shift : ℕ) : ℤ) ≤ ((Q - 1 : ℕ) : ℤ) := by omega
        rw [ite_eq_left hcond]
        simp only [pipelineStep, hyQ, ite_false, hy0, ite_true, hslotL, hslot0, hinc_eq, hslot1]
        simp only [mkPkt, hnotPast, decide_true, Bool.and_self, ite_true]
      · have hcond : ¬ (w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0)) :=
          fun h => hwL1 (by have := h.2.1 hy0; omega)
        have hwL0 : wL = 0 := by omega
        have hslotL : waveSlot Q shift F adjFlag (y - 1) wL = none := by
          simp [waveSlot, hminL, hwL0]
        rw [ite_eq_right hcond]
        simp only [pipelineStep, hyQ, ite_false, hy0, ite_true, hslotL, hslot0]
    · -- Subcase B2: `1 ≤ w0` (`waveSlot ... y w0 = some (mkPkt F (Q - w0) ...)`)
      have hw0_pos : 1 ≤ w0 := by omega
      have hslot0 : waveSlot Q shift F adjFlag y w0 =
          some (mkPkt F (Q - w0) (if shift ≤ y then adjFlag else true)) := by
        simp [waveSlot, hblank]
      have hgeL : ¬ (wL < minWave Q (y - 1)) := by omega
      have hslotL : waveSlot Q shift F adjFlag (y - 1) wL =
          some (mkPkt F (Q - wL) (if shift ≤ y - 1 then adjFlag else true)) := by
        simp [waveSlot, hgeL]
      have hadj : (if y = shift then adjFlag else if shift ≤ y - 1 then adjFlag else true) =
          (if shift ≤ y then adjFlag else true) := by
        split_ifs <;> first | rfl | omega
      have hinc_eq : (if y = shift then { mkPkt F (Q - wL) (if shift ≤ y - 1 then adjFlag else true) with adj := adjFlag }
          else mkPkt F (Q - wL) (if shift ≤ y - 1 then adjFlag else true)) =
          mkPkt F (Q - wL) (if shift ≤ y then adjFlag else true) := by
        cases hys : decide (y = shift) <;> simp_all [mkPkt]
      by_cases hcond : w0 < maxWave Q shift y ∧ (0 < y → wL = w0 + 1) ∧ (y < shift + Q - 1 → wR = w0)
      · have hylt : y < shift + Q - 1 := by
          unfold maxWave at hcond; split_ifs at hcond <;> omega
        have hwL : wL = w0 + 1 := hcond.2.1 hy0
        have hwR : wR = w0 := hcond.2.2 hylt
        have hminR : minWave Q (y + 1) = 1 := by simp [minWave, show ¬ y + 1 < Q by omega]
        have hslotR : waveSlot Q shift F adjFlag (y + 1) wR =
            some (mkPkt F (Q - w0) (if shift ≤ y + 1 then adjFlag else true)) := by
          rw [hwR]
          have hgeR : ¬ (w0 < minWave Q (y + 1)) := by omega
          simp [waveSlot, hgeR]
        have hslot1 : waveSlot Q shift F adjFlag y (w0 + 1) =
            some (mkPkt F (Q - (w0 + 1)) (if shift ≤ y then adjFlag else true)) := by
          have hge1 : ¬ (w0 + 1 < minWave Q y) := by omega
          simp [waveSlot, hge1]
        have hnotPast : y < shift ∨ ((y - shift : ℕ) : ℤ) ≤ ((Q - (w0 + 1) : ℕ) : ℤ) := by
          unfold maxWave at hcond; split_ifs at hcond <;> omega
        have hsame : (mkPkt F (Q - w0) (if shift ≤ y then adjFlag else true)).sameContent
            (mkPkt F (Q - w0) (if shift ≤ y + 1 then adjFlag else true)) := ⟨rfl, rfl, rfl⟩
        rw [ite_eq_left hcond]
        simp only [pipelineStep, hyQ, ite_false, hy0, ite_true, hslotL, hslot0, hylt, hslotR,
          hinc_eq, hslot1]
        rw [hwL, decide_eq_true hsame]
        simp only [mkPkt, hnotPast, decide_true, Bool.true_or, Bool.and_self, ite_true]
      · rw [ite_eq_right hcond]
        simp only [pipelineStep, hyQ, ite_false, hy0, ite_true, hslotL, hslot0, hinc_eq]
        -- Show `pipelineStep` leaves `some (mkPkt F (Q - w0) ...)` unchanged!
        by_cases hwL_eq : wL = w0
        · rw [hwL_eq]; simp only [ite_self]
        · have hwL1 : wL = w0 + 1 := by omega
          by_cases hltMax : w0 < maxWave Q shift y
          · -- Then `y < shift + Q - 1` and `wR ≠ w0`, so `wR = w0 - 1` and `free = false`!
            have hylt : y < shift + Q - 1 := by
              unfold maxWave at hltMax; split_ifs at hltMax <;> omega
            have hwR_ne : wR ≠ w0 := fun h => hcond ⟨hltMax, fun _ => hwL1, fun _ => h⟩
            have hwR_lt : wR < w0 := by have := (hLagR hylt).1; omega
            have hnotDest : ¬ (shift ≤ y ∧ (mkPkt F (Q - w0) (if shift ≤ y then adjFlag else true)).toAddr =
                ((y - shift : ℕ) : ℤ)) := by
              simp only [mkPkt]; unfold maxWave at hltMax; split_ifs at hltMax <;> omega
            have hminR : minWave Q (y + 1) = 1 := by simp [minWave, show ¬ y + 1 < Q by omega]
            by_cases hR0 : wR < minWave Q (y + 1)
            · have hslotR : waveSlot Q shift F adjFlag (y + 1) wR = none := by
                simp [waveSlot, hR0]
              simp only [hylt, ite_true, hslotR, hnotDest, decide_false, Bool.or_false,
                Bool.and_false, Bool.false_eq_true, ite_false]
            · have hslotR : waveSlot Q shift F adjFlag (y + 1) wR =
                  some (mkPkt F (Q - wR) (if shift ≤ y + 1 then adjFlag else true)) := by
                simp [waveSlot, hR0]
              have hnotSame : ¬ (mkPkt F (Q - w0) (if shift ≤ y then adjFlag else true)).sameContent
                  (mkPkt F (Q - wR) (if shift ≤ y + 1 then adjFlag else true)) := by
                intro hs
                have hto : ((Q - w0 : ℕ) : ℤ) = ((Q - wR : ℕ) : ℤ) := hs.2.2
                unfold maxWave at hltMax; split_ifs at hltMax <;> omega
              simp only [hylt, ite_true, hslotR, hnotSame, hnotDest, decide_false, Bool.or_false,
                Bool.and_false, Bool.false_eq_true, ite_false]
          · -- `w0 = maxWave Q shift y`, so `wL = w0 + 1` means `y ≥ shift` and `Q - wL < y - shift` (`notPast = false`)!
            have hnotPast : ¬ (y < shift ∨ ((y - shift : ℕ) : ℤ) ≤
                (mkPkt F (Q - wL) (if shift ≤ y then adjFlag else true)).toAddr) := by
              have hwL_le : wL ≤ maxWave Q shift (y - 1) := hwL_hi hy0
              simp only [mkPkt]; unfold maxWave at hltMax hw0_hi hwL_le
              split_ifs at hltMax hw0_hi hwL_le <;> omega
            simp only [hnotPast, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- **Global Wave-Order Invariant (`pipeline_wave_invariant`):**
By light-cone induction on `N : ℕ` over `[t₀, t₀ + N * (T_lo / 4)]`:
for ALL `t ≥ t₀`,
1. Every cell `y ≤ shift + Q - 1` has `initWave Q y ≤ effWave C y t ≤ maxWave Q shift y` and
   `C.mail y t = waveSlot Q shift F adjFlag y (C.effWave y t)`;
2. Adjacent cells satisfy the universal handshaking invariant
   `C.effWave (y + 1) t ≤ C.effWave y t ≤ C.effWave (y + 1) t + 1`;
3. `C.effWave y` is monotone non-decreasing on `[t₀, ∞)`. -/
theorem pipeline_wave_invariant (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) :
    (∀ t : ℝ, t₀ ≤ t →
      (∀ y, y ≤ shift + Q - 1 →
        initWave Q y ≤ C.effWave y t ∧
        C.effWave y t ≤ maxWave Q shift y ∧
        C.mail y t = waveSlot Q shift F adjFlag y (C.effWave y t)) ∧
      (∀ y, y < shift + Q - 1 →
        C.effWave (y + 1) t ≤ C.effWave y t ∧
        C.effWave y t ≤ C.effWave (y + 1) t + 1)) ∧
    (∀ y, y ≤ shift + Q - 1 → ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      C.effWave y t₁ ≤ C.effWave y t₂) := by
  have hQ := C.hQ
  have hShift := C.hShift
  have hSlice : ∀ N : ℕ,
      (∀ t : ℝ, t₀ ≤ t → t ≤ t₀ + (N : ℝ) * (T_lo / 4) →
        (∀ y, y ≤ shift + Q - 1 →
          initWave Q y ≤ C.effWave y t ∧
          C.effWave y t ≤ maxWave Q shift y ∧
          C.mail y t = waveSlot Q shift F adjFlag y (C.effWave y t)) ∧
        (∀ y, y < shift + Q - 1 →
          C.effWave (y + 1) t ≤ C.effWave y t ∧
          C.effWave y t ≤ C.effWave (y + 1) t + 1)) ∧
      (∀ y, y ≤ shift + Q - 1 → ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
        t₂ ≤ t₀ + (N : ℝ) * (T_lo / 4) → C.effWave y t₁ ≤ C.effWave y t₂) := by
    intro N
    induction N with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro t ht0 ht1
        have hteq : t = t₀ := by linarith
        rw [hteq]
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have hblank := C.init_blank y hy
          have hw : C.effWave y t₀ = initWave Q y := by rw [effWave, hblank]; rfl
          rw [hw, hblank, waveSlot_init y]
          refine ⟨le_rfl, ?_, rfl⟩
          unfold initWave minWave maxWave; split_ifs <;> omega
        · have h1 : C.effWave y t₀ = initWave Q y := by
            rw [effWave, C.init_blank y (by omega)]; rfl
          have h2 : C.effWave (y + 1) t₀ = initWave Q (y + 1) := by
            rw [effWave, C.init_blank (y + 1) (by omega)]; rfl
          rw [h1, h2]
          unfold initWave minWave; split_ifs <;> omega
      · intro y _ t₁ t₂ ht₁ hle ht₂
        have h1 : t₁ = t₀ := by linarith
        have h2 : t₂ = t₀ := by linarith
        rw [h1, h2]
    | succ N ih =>
      rcases ih with ⟨ihInv, ihMono⟩
      set T_N : ℝ := t₀ + (N : ℝ) * (T_lo / 4)
      have hTN_ge : t₀ ≤ T_N := by
        have hnn : 0 ≤ (N : ℝ) * (T_lo / 4) := mul_nonneg (Nat.cast_nonneg N) (by linarith [C.hT_lo])
        show t₀ ≤ t₀ + (N : ℝ) * (T_lo / 4)
        linarith
      have hTsucc : t₀ + ((N + 1 : ℕ) : ℝ) * (T_lo / 4) = T_N + T_lo / 4 := by
        simp only [T_N]; push_cast; ring
      -- Helper describing any cell `y` at any `t ∈ (T_N, T_N + T_lo / 4]`
      have hCell : ∀ t : ℝ, T_N < t → t ≤ T_N + T_lo / 4 →
          ∀ y, y ≤ shift + Q - 1 →
            initWave Q y ≤ C.effWave y t ∧
            C.effWave y t ≤ maxWave Q shift y ∧
            C.mail y t = waveSlot Q shift F adjFlag y (C.effWave y t) ∧
            (C.effWave y t = C.effWave y T_N ∨
              (C.effWave y t = C.effWave y T_N + 1 ∧
               ∃ t' : ℝ, t₀ ≤ t' ∧ t' ≤ T_N ∧
                 (0 < y → C.effWave (y - 1) t' = C.effWave y T_N + 1) ∧
                 (y < shift + Q - 1 → C.effWave (y + 1) t' = C.effWave y T_N))) := by
        intro t hgt ht_hi y hy
        have ht0 : t₀ ≤ t := le_trans hTN_ge hgt.le
        set k₀ := C.dwellIdx y T_N
        set k₁ := C.dwellIdx y t
        have hk_ge : k₀ ≤ k₁ := C.dwellIdx_mono y hTN_ge hgt.le
        have hk_le : k₁ ≤ k₀ + 1 := C.dwellIdx_le_succ_in_quarter_Tlo y hTN_ge hgt.le ht_hi
        have hcases : k₁ = k₀ ∨ k₁ = k₀ + 1 := by omega
        rcases hcases with hk_eq | hk_succ
        · have hmeq : C.mail y t = C.mail y T_N := by
            rw [C.eval_eq_sw_dwellIdx y ht0, C.eval_eq_sw_dwellIdx y hTN_ge]
            change C.mail y (C.sw y k₁) = C.mail y (C.sw y k₀)
            rw [hk_eq]
          have hweq : C.effWave y t = C.effWave y T_N := by simp [effWave, hmeq]
          have hN := (ihInv T_N hTN_ge le_rfl).1 y hy
          rw [hweq, hmeq]
          exact ⟨hN.1, hN.2.1, hN.2.2, Or.inl rfl⟩
        · obtain ⟨t', ht'_lo, ht'_hi, hobs⟩ := C.obs_trans y hy k₀
          have hsw_le : C.sw y (k₀ + 1) ≤ t := by
            have h := (C.dwellIdx_spec y ht0).1
            change C.sw y k₁ ≤ t at h
            rwa [hk_succ] at h
          have ht'_ge : t₀ ≤ t' := le_trans (C.sw_ge_t0 y k₀) ht'_lo.le
          have ht'_le_TN : t' ≤ T_N := by linarith [C.hT_lo]
          have ht'_lt_sw : t' < C.sw y (k₀ + 1) := by linarith [C.hT_lo]
          have hidx_t' : C.dwellIdx y t' = k₀ := C.dwellIdx_eq_of_mem y ht'_lo.le ht'_lt_sw
          have hmail_t' : C.mail y t' = C.mail y T_N := by
            rw [C.eval_eq_sw_dwellIdx y ht'_ge, C.eval_eq_sw_dwellIdx y hTN_ge]
            change C.mail y (C.sw y (C.dwellIdx y t')) = C.mail y (C.sw y k₀)
            rw [hidx_t']
          have hw_t' : C.effWave y t' = C.effWave y T_N := by simp [effWave, hmail_t']
          have hIH := ihInv t' ht'_ge ht'_le_TN
          have hmail_t : C.mail y t = C.mail y (C.sw y (k₀ + 1)) := by
            rw [C.eval_eq_sw_dwellIdx y ht0]
            change C.mail y (C.sw y k₁) = C.mail y (C.sw y (k₀ + 1))
            rw [hk_succ]
          have hL_slot : (if 0 < y then C.mail (y - 1) t' else none) =
              (if 0 < y then waveSlot Q shift F adjFlag (y - 1) (C.effWave (y - 1) t') else none) := by
            split_ifs with h0
            · exact (hIH.1 (y - 1) (by omega)).2.2
            · rfl
          have hR_slot : (if y < shift + Q - 1 then C.mail (y + 1) t' else none) =
              (if y < shift + Q - 1 then waveSlot Q shift F adjFlag (y + 1) (C.effWave (y + 1) t') else none) := by
            split_ifs with hlt
            · exact (hIH.1 (y + 1) (by omega)).2.2
            · rfl
          rw [hL_slot, (hIH.1 y hy).2.2, hR_slot] at hobs
          have hLagL : 0 < y → C.effWave y t' ≤ C.effWave (y - 1) t' ∧
              C.effWave (y - 1) t' ≤ C.effWave y t' + 1 := by
            intro hy0
            have h := hIH.2 (y - 1) (by omega)
            rwa [show y - 1 + 1 = y by omega] at h
          have heval := pipelineStep_waveSlot (F := F) (adjFlag := adjFlag) hQ hShift hy
            (hIH.1 y hy).1 (hIH.1 y hy).2.1
            (fun h0 => (hIH.1 (y - 1) (by omega)).1)
            (fun h0 => (hIH.1 (y - 1) (by omega)).2.1)
            (fun hlt => (hIH.1 (y + 1) (by omega)).1)
            (fun hlt => (hIH.1 (y + 1) (by omega)).2.1)
            hLagL (fun hlt => hIH.2 y hlt)
          rw [heval] at hobs
          rw [hmail_t, hobs]
          by_cases hadv : C.effWave y t' < maxWave Q shift y ∧
              (0 < y → C.effWave (y - 1) t' = C.effWave y t' + 1) ∧
              (y < shift + Q - 1 → C.effWave (y + 1) t' = C.effWave y t')
          · rw [ite_eq_left hadv]
            have hlo1 : initWave Q y ≤ C.effWave y t' + 1 := by have := (hIH.1 y hy).1; omega
            have hhi1 : C.effWave y t' + 1 ≤ maxWave Q shift y := by omega
            have heff : C.effWave y t = C.effWave y t' + 1 := by
              unfold effWave
              rw [hmail_t, hobs, ite_eq_left hadv]
              exact effWaveOfSlot_waveSlot hQ hShift hy hlo1 hhi1
            rw [heff]
            refine ⟨hlo1, hhi1, rfl, Or.inr ⟨by rw [hw_t'], t', ht'_ge, ht'_le_TN, ?_, ?_⟩⟩
            · intro h0; rw [← hw_t']; exact hadv.2.1 h0
            · intro hlt; rw [← hw_t']; exact hadv.2.2 hlt
          · rw [ite_eq_right hadv]
            have heff : C.effWave y t = C.effWave y t' := by
              unfold effWave
              rw [hmail_t, hobs, ite_eq_right hadv]
              exact effWaveOfSlot_waveSlot hQ hShift hy (hIH.1 y hy).1 (hIH.1 y hy).2.1
            rw [heff]
            exact ⟨(hIH.1 y hy).1, (hIH.1 y hy).2.1, rfl, Or.inl hw_t'⟩
      refine ⟨?_, ?_⟩
      · intro t ht0 ht_hi
        rw [hTsucc] at ht_hi
        by_cases hle : t ≤ T_N
        · exact ihInv t ht0 hle
        · push Not at hle
          refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · have hc := hCell t hle ht_hi y hy
            exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
          · have hcy := (hCell t hle ht_hi y (by omega)).2.2.2
            have hcyp := (hCell t hle ht_hi (y + 1) (by omega)).2.2.2
            have hLagN := (ihInv T_N hTN_ge le_rfl).2 y hy
            rcases hcy with hy0 | ⟨hy1, t₁, ht₁0, ht₁N, _, hyR⟩ <;>
            rcases hcyp with hyp0 | ⟨hyp1, t₂, ht₂0, ht₂N, hypL, _⟩
            · omega
            · have hmono := ihMono y (by omega) t₂ T_N ht₂0 ht₂N le_rfl
              have hL := hypL (by omega)
              rw [show y + 1 - 1 = y by omega] at hL
              omega
            · have hmono := ihMono (y + 1) (by omega) t₁ T_N ht₁0 ht₁N le_rfl
              have hR := hyR hy
              omega
            · omega
      · intro y hy t₁ t₂ ht₁ hle ht₂
        rw [hTsucc] at ht₂
        by_cases h2 : t₂ ≤ T_N
        · exact ihMono y hy t₁ t₂ ht₁ hle h2
        · push Not at h2
          by_cases h1 : t₁ ≤ T_N
          · have h1N := ihMono y hy t₁ T_N ht₁ h1 le_rfl
            have h2N := (hCell t₂ h2 ht₂ y hy).2.2.2
            rcases h2N with h | ⟨h, _⟩ <;> omega
          · push Not at h1
            -- Both `t₁, t₂ ∈ (T_N, T_N + T_lo / 4]`: same dwell index or `t₁` is at `k₀` and `t₂` at `k₀ + 1`!
            set k₀ := C.dwellIdx y T_N
            have hk1_ge : k₀ ≤ C.dwellIdx y t₁ := C.dwellIdx_mono y hTN_ge h1.le
            have hk12 : C.dwellIdx y t₁ ≤ C.dwellIdx y t₂ := C.dwellIdx_mono y ht₁ hle
            have hk2_le : C.dwellIdx y t₂ ≤ k₀ + 1 :=
              C.dwellIdx_le_succ_in_quarter_Tlo y hTN_ge h2.le ht₂
            by_cases heq : C.dwellIdx y t₁ = C.dwellIdx y t₂
            · have hm : C.mail y t₁ = C.mail y t₂ := by
                rw [C.eval_eq_sw_dwellIdx y ht₁, C.eval_eq_sw_dwellIdx y (ht₁.trans hle), heq]
              simp [effWave, hm]
            · have hk1 : C.dwellIdx y t₁ = k₀ := by omega
              have hm1 : C.mail y t₁ = C.mail y T_N := by
                rw [C.eval_eq_sw_dwellIdx y ht₁, C.eval_eq_sw_dwellIdx y hTN_ge, hk1]
              have hw1 : C.effWave y t₁ = C.effWave y T_N := by simp [effWave, hm1]
              have h2N := (hCell t₂ h2 ht₂ y hy).2.2.2
              rcases h2N with h | ⟨h, _⟩ <;> omega
  refine ⟨fun t ht => ?_, fun y hy t₁ t₂ ht₁ hle => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((t - t₀) / (T_lo / 4))
    have hle : t ≤ t₀ + (N : ℝ) * (T_lo / 4) := by
      have := (div_lt_iff₀ (by linarith [C.hT_lo])).mp hN
      linarith
    exact (hSlice N).1 t ht hle
  · obtain ⟨N, hN⟩ := exists_nat_gt ((t₂ - t₀) / (T_lo / 4))
    have hle2 : t₂ ≤ t₀ + (N : ℝ) * (T_lo / 4) := by
      have := (div_lt_iff₀ (by linarith [C.hT_lo])).mp hN
      linarith
    exact (hSlice N).2 y hy t₁ t₂ ht₁ hle hle2

/-- **Core Inductive Wave-Arrival Bound (Lemma 18.1):**
For every cell `y ≤ shift + Q - 1` and every active wave `w ∈ [minWave Q y, maxWave Q shift y]`,
cell `y` reaches wave `w` by time `t₀ + 2 * T_hi * (y + 2 * w - Q)`. -/
theorem lemma_18_1_wave_bound (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi) :
    ∀ (K : ℕ) (y w : ℕ),
      y ≤ shift + Q - 1 →
      minWave Q y ≤ w → w ≤ maxWave Q shift y →
      y + 2 * w - Q ≤ K →
      w ≤ C.effWave y (t₀ + 2 * T_hi * (K : ℝ)) := by
  have hQ := C.hQ
  have hShift := C.hShift
  have hThi : 0 ≤ T_hi := le_trans C.hT_lo.le C.hT
  have ⟨hInv, hMono⟩ := pipeline_wave_invariant C
  intro K
  induction K with
  | zero =>
    intro y w hy hlo _ hK
    exfalso
    unfold minWave at hlo
    split_ifs at hlo <;> omega
  | succ K ih =>
    intro y w hy hlo hhi hK
    set T_prev : ℝ := t₀ + 2 * T_hi * (K : ℝ)
    have hTprev_ge : t₀ ≤ T_prev := by
      have : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      have : 0 ≤ 2 * T_hi * (K : ℝ) := by positivity
      linarith
    have hTcurr : t₀ + 2 * T_hi * ((K + 1 : ℕ) : ℝ) = T_prev + 2 * T_hi := by
      simp only [T_prev]; push_cast; ring
    rw [hTcurr]
    obtain ⟨k, t', hT_lt, ht'_lo, ht'_hi, hsw_le, hobs⟩ :=
      C.exists_switch_observing_after hy hTprev_ge
    have ht'_ge : t₀ ≤ t' := le_trans hTprev_ge hT_lt.le
    -- If `y` already has `w ≤ effWave y t'`, monotonicity finishes immediately!
    by_cases halready : w ≤ C.effWave y t'
    · have hsw_ge_t' : t' ≤ C.sw y (k + 1) := by linarith [C.hT_lo]
      exact halready.trans (hMono y hy t' (T_prev + 2 * T_hi) ht'_ge (hsw_ge_t'.trans hsw_le))
    · -- Otherwise, by IH at `T_prev < t'`:
      -- (1) `w - 1 ≤ effWave y t'`, so `effWave y t' = w - 1`!
      have hy_ge : w - 1 ≤ C.effWave y t' := by
        by_cases hbase : w = minWave Q y
        · have h := (hInv t' ht'_ge).1 y hy
          unfold initWave at h; omega
        · have hprev := ih y (w - 1) hy (by omega) (by omega) (by
            unfold minWave at hlo; split_ifs at hlo <;> omega)
          exact hprev.trans (hMono y hy T_prev t' hTprev_ge hT_lt.le)
      have hy_eq : C.effWave y t' = w - 1 := by omega
      -- (2) If `0 < y`, then `w ≤ effWave (y - 1) t'`, hence by neighbor lag `effWave (y - 1) t' = w`!
      have hL_eq : 0 < y → C.effWave (y - 1) t' = w := by
        intro hy0
        have hLag := (hInv t' ht'_ge).2 (y - 1) (by omega)
        rw [show y - 1 + 1 = y by omega, hy_eq] at hLag
        have hL_ge : w ≤ C.effWave (y - 1) t' := by
          by_cases hbase : w < minWave Q (y - 1)
          · have h := (hInv t' ht'_ge).1 (y - 1) (by omega)
            unfold initWave at h; unfold minWave at h hbase hlo
            split_ifs at h hbase hlo <;> omega
          · have hmaxL : w ≤ maxWave Q shift (y - 1) := by
              unfold maxWave at hhi ⊢; split_ifs at hhi ⊢ <;> omega
            have hprev := ih (y - 1) w (by omega) (by omega) hmaxL (by
              unfold minWave at hlo; split_ifs at hlo <;> omega)
            exact hprev.trans (hMono (y - 1) (by omega) T_prev t' hTprev_ge hT_lt.le)
        omega
      -- (3) If `y < shift + Q - 1`, then `w - 1 ≤ effWave (y + 1) t'`, hence `effWave (y + 1) t' = w - 1`!
      have hR_eq : y < shift + Q - 1 → C.effWave (y + 1) t' = w - 1 := by
        intro hylt
        have hLag := (hInv t' ht'_ge).2 y hylt
        rw [hy_eq] at hLag
        have hR_ge : w - 1 ≤ C.effWave (y + 1) t' := by
          by_cases hbase : w - 1 < minWave Q (y + 1)
          · have h := (hInv t' ht'_ge).1 (y + 1) (by omega)
            unfold initWave at h; unfold minWave at h hbase hlo
            split_ifs at h hbase hlo <;> omega
          · have hmaxR : w - 1 ≤ maxWave Q shift (y + 1) := by
              unfold maxWave at hhi ⊢; split_ifs at hhi ⊢ <;> omega
            have hprev := ih (y + 1) (w - 1) (by omega) (by omega) hmaxR (by
              unfold minWave at hlo; split_ifs at hlo <;> omega)
            exact hprev.trans (hMono (y + 1) (by omega) T_prev t' hTprev_ge hT_lt.le)
        omega
      -- Evaluate `pipelineStep` at `t'` using `pipelineStep_waveSlot`:
      have hIH_t' := hInv t' ht'_ge
      have hL_slot : (if 0 < y then C.mail (y - 1) t' else none) =
          (if 0 < y then waveSlot Q shift F adjFlag (y - 1) (C.effWave (y - 1) t') else none) := by
        split_ifs with h0
        · exact (hIH_t'.1 (y - 1) (by omega)).2.2
        · rfl
      have hR_slot : (if y < shift + Q - 1 then C.mail (y + 1) t' else none) =
          (if y < shift + Q - 1 then waveSlot Q shift F adjFlag (y + 1) (C.effWave (y + 1) t') else none) := by
        split_ifs with hlt
        · exact (hIH_t'.1 (y + 1) (by omega)).2.2
        · rfl
      rw [hL_slot, (hIH_t'.1 y hy).2.2, hR_slot] at hobs
      have hLagL' : 0 < y → C.effWave y t' ≤ C.effWave (y - 1) t' ∧
          C.effWave (y - 1) t' ≤ C.effWave y t' + 1 := by
        intro hy0
        have h := hIH_t'.2 (y - 1) (by omega)
        rwa [show y - 1 + 1 = y by omega] at h
      have heval := pipelineStep_waveSlot (F := F) (adjFlag := adjFlag) hQ hShift hy
        (hIH_t'.1 y hy).1 (hIH_t'.1 y hy).2.1
        (fun h0 => (hIH_t'.1 (y - 1) (by omega)).1)
        (fun h0 => (hIH_t'.1 (y - 1) (by omega)).2.1)
        (fun hlt => (hIH_t'.1 (y + 1) (by omega)).1)
        (fun hlt => (hIH_t'.1 (y + 1) (by omega)).2.1)
        hLagL' (fun hlt => hIH_t'.2 y hlt)
      rw [heval] at hobs
      have hw_pos : 1 ≤ w := by unfold minWave at hlo; split_ifs at hlo <;> omega
      have hcond : C.effWave y t' < maxWave Q shift y ∧
          (0 < y → C.effWave (y - 1) t' = C.effWave y t' + 1) ∧
          (y < shift + Q - 1 → C.effWave (y + 1) t' = C.effWave y t') := by
        refine ⟨by omega, fun h0 => by rw [hL_eq h0, hy_eq]; omega,
                fun hlt => by rw [hR_eq hlt, hy_eq]⟩
      rw [ite_eq_left hcond] at hobs
      have hw_sw : C.effWave y (C.sw y (k + 1)) = w := by
        unfold effWave
        rw [hobs, hy_eq, show w - 1 + 1 = w by omega]
        exact effWaveOfSlot_waveSlot hQ hShift hy (by unfold initWave; omega) hhi
      have hmono_sw := hMono y hy (C.sw y (k + 1)) (T_prev + 2 * T_hi) (C.sw_ge_t0 y (k + 1)) hsw_le
      omega

/-- **Tight Lemma 18.1 Bound:**
For any sending cell `x < Q` and any cell `y = x + m` (`m ≤ shift`, so `y` lies on the path
from `x` to its destination `x + shift` in the right neighbor colony), packet `x` has reached
`y` by time `t₀ + 2 * T_hi * (m + (Q - 1 - x) + 1)`. -/
theorem lemma_18_1_tight (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    {x m : ℕ} (hx : x < Q) (hm : m ≤ shift) :
    C.HasReached x (x + m) (t₀ + 2 * T_hi * ((m + (Q - 1 - x) + 1 : ℕ) : ℝ)) := by
  have hy : x + m ≤ shift + Q - 1 := by omega
  have hlo : minWave Q (x + m) ≤ Q - x := by unfold minWave; split_ifs <;> omega
  have hhi : Q - x ≤ maxWave Q shift (x + m) := by unfold maxWave; split_ifs <;> omega
  have hK : (x + m) + 2 * (Q - x) - Q ≤ m + (Q - 1 - x) + 1 := by omega
  exact lemma_18_1_wave_bound C (m + (Q - 1 - x) + 1) (x + m) (Q - x) hy hlo hhi hK

/-- **Lemma 18.1 (Asynchronous Communication Delivery Time Bound, p. 176):**
For a sending cell `x < Q`, let `d(x) = (shift + Q - 1) - x` be the distance from `x` to the
right end of the receiving range, and let `y = x + m` (`m ≤ shift`) be `m` steps to the right
of `x`. Then at time `t₀ + 2 * T_hi * (m + 2 * d(x))`, the information from `x` has reached `y`. -/
theorem lemma_18_1 (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    {x m : ℕ} (hx : x < Q) (hm : m ≤ shift) :
    let d : ℕ := (shift + Q - 1) - x
    C.HasReached x (x + m) (t₀ + 2 * T_hi * ((m + 2 * d : ℕ) : ℝ)) := by
  intro d
  have hShift := C.hShift
  have hThi : 0 ≤ T_hi := le_trans C.hT_lo.le C.hT
  have htight := lemma_18_1_tight C hx hm
  have hle_nat : m + (Q - 1 - x) + 1 ≤ m + 2 * d := by omega
  have hle_real : t₀ + 2 * T_hi * ((m + (Q - 1 - x) + 1 : ℕ) : ℝ) ≤
      t₀ + 2 * T_hi * ((m + 2 * d : ℕ) : ℝ) := by
    have hcast : ((m + (Q - 1 - x) + 1 : ℕ) : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ) := by exact_mod_cast hle_nat
    nlinarith
  have hge_t0 : t₀ ≤ t₀ + 2 * T_hi * ((m + (Q - 1 - x) + 1 : ℕ) : ℝ) := by
    have : 0 ≤ ((m + (Q - 1 - x) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hMono := (pipeline_wave_invariant C).2 (x + m) (by omega) _ _ hge_t0 hle_real
  exact htight.trans hMono

/-- **End-to-End Delivery Corollary of Lemma 18.1:**
For every cell `x < Q` of the sending colony, at its destination cell `y = x + shift`
(address `x` of the right neighbor colony), by time `t_arr = t₀ + 2 * T_hi * (shift + Q - x)`
(and hence by `t₀ + 2 * T_hi * (shift + Q)`, or `t₀ + 4 * Q * T_hi` for adjacent colonies),
the mail slot of `y` holds the **exact** packet `mkPkt F x adjFlag` carrying `F x` with
`fromAddr = toAddr = x` and adjacency bit `adjFlag`! -/
theorem lemma_18_1_delivery (C : AsyncMailChain InfoVal Q shift F adjFlag t₀ T_lo T_hi)
    {x : ℕ} (hx : x < Q) :
    C.mail (x + shift) (t₀ + 2 * T_hi * ((shift + (Q - 1 - x) + 1 : ℕ) : ℝ)) =
      some (mkPkt F x adjFlag) := by
  have hQ := C.hQ
  have hShift := C.hShift
  have hThi : 0 ≤ T_hi := le_trans C.hT_lo.le C.hT
  set t_arr : ℝ := t₀ + 2 * T_hi * ((shift + (Q - 1 - x) + 1 : ℕ) : ℝ)
  have ht_ge : t₀ ≤ t_arr := by
    have : 0 ≤ ((shift + (Q - 1 - x) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hreach : Q - x ≤ C.effWave (x + shift) t_arr := lemma_18_1_tight C hx le_rfl
  have hinv := (pipeline_wave_invariant C).1 t_arr ht_ge |>.1 (x + shift) (by omega)
  have hmax : maxWave Q shift (x + shift) = Q - x := by
    unfold maxWave
    have hns : ¬ x + shift < shift := by omega
    simp only [hns, ite_false]
    omega
  have hweq : C.effWave (x + shift) t_arr = Q - x := by
    have hhi := hinv.2.1
    rw [hmax] at hhi
    omega
  rw [hinv.2.2, hweq]
  unfold waveSlot
  have hmin : minWave Q (x + shift) = 1 := by
    unfold minWave
    have hnq : ¬ x + shift < Q := by omega
    simp [hnq]
  have hge1 : ¬ Q - x < minWave Q (x + shift) := by rw [hmin]; omega
  have hsub : Q - (Q - x) = x := by omega
  have hsh : shift ≤ x + shift := by omega
  simp [hge1, hsub, hsh]

end AsyncMailChain

end Gacs.Sec18
