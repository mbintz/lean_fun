# Audit: can the Lemma 11.7 witness be built for the real colony construction?

*Date: 2026-11-24. Repo state: commit `56f7513`. Read-only audit; nothing was compiled or edited.*
*Audience: agents working on `ColonyProgram`, Sec13–21, `MainTheorems`, and the Sec09 hierarchy work.*

## Question

Lemma 11.7 (one level `k → k+1` of robust simulation) is derived from the hypothesis structure
`ColonyLevelSimWitness` (`Gacs/Sec20_ColonyTower.lean:1513`). It converts to
`LevelSimWitness` (`Gacs/Sec20_FullLemma11_7.lean:1179`) and feeds
`lemma_11_7_robust_simulation_of_colonySwitchTraj` (`Sec20_ColonyTower.lean:1716`).
The per-level `HasRestorationProperty` required by `GeometricAllHooks`, `RemainingIntegrationHooks`
and the hierarchy hooks ultimately has to come from here. Nothing in the repo constructs either
witness structure.

The audit asks: **can the witness be constructed for the intended instance?** In that instance:

- level-`k` cells are `ColonyCellState` evolving under `colonyStep`, satisfying Condition 10.16
  in damage-free windows;
- `Φ*` decodes each colony (Sec19 `decodeColony` / `decodeHistory`) and marks damaged
  macro-cells bad;
- `M_next` is the level-`k+1` robust medium.

## Summary

**Not as currently stated.**

- Five issues are blocking and verified (section A). One clause is provably unsatisfiable, two
  clauses contradict each other, the colony program lacks randomness, a parameter equation is
  inconsistent, and `colonyStep` is not a robust medium.
- Several more clauses are stronger than the paper (section B).
- The concrete instance itself is not defined anywhere (section C).

None of this indicates that Gács's theorem is false. Most items are formalization-design
mismatches. **A2 and A4 are inconsistencies in the paper itself** and should become errata.

Labels used below:
- **VERIFIED**: checked by hand against the code and the paper text.
- **AUDIT**: found by a read-only audit pass; plausible, but not independently re-derived. Check
  these before acting on them.

---

## A. Blocking issues (VERIFIED)

### A1. Clause (b1) of `ColonyLevelSimWitness` is unsatisfiable

**Where.** `Sec20_ColonyTower.lean:1574–1580`, the fourth conjunct of (b1). The same hypothesis
shape appears in the bridge lemmas at `:1178` (`exists_member_colony_traceback_path_with_age`) and
`:1439` (`dwellTraceWitness_of_colonySwitchTraj`).

**The conjunct.**
```
∀ t ∈ (s₁, s₂], ∀ s s_prev t' r s0,
  s₁ < s ≤ t → s₁ ≤ s_prev < s → η_c y s = η_c y t →
  η_c y s = applyColonyRule prm r (η_c (y-B) t') s0 (η_c (y+B) t') →
  s0.isLive ∧ r ≠ .finish ∧ r ≠ .healSync
```

**Why it is false.**
- `applyColonyRule` returns `s0` unchanged when the chosen rule's guard fails
  (`ColonyProgram.lean:1003ff`):
  - `.healSync => if … left then … else if … right then … else s0`
  - `.finish => if localFinishGuard … then finishCell … else s0`
- `localFinishGuard` (`:705`) requires `s0.frozen = 0`, while `localHealSyncGuard` (`:650`)
  requires `0 < j.sign * s0.frozen`. So **for every state, one of `finish` / `healSync` is a
  no-op**.
- Take `t = s = s₂`, `s_prev = s₁`, `s0 := η_c y s₂`, and `r :=` that no-op rule. The premise
  holds and the conclusion `r ≠ .finish ∧ r ≠ .healSync` fails.

**Consequence.** (b1) can only hold if no cell ever has two switching times in a damage-free
window, which is false for any working colony. So `ColonyLevelSimWitness` cannot be instantiated
for any real history, and `lemma_11_7_robust_simulation_of_colonySwitchTraj` holds only
vacuously.

**Likely intent.** Quantify over the rule that actually produced the change, e.g. add
`s0 ≠ η_c y s`, or state the property via `selectColonyRule`.

**Also in (b1) (AUDIT).**
- The `hMarchSep` conjunct (`:1583–1595`) quantifies over every `STPath`. It is unsatisfiable
  because `.vertical true` links carry no duration bound (`Sec15_Gaps.lean:77–88`).
- `η_c` is existential and not tied to `H.η ω`. In `LevelSimWitness`, (b1) is effectively only an
  arithmetic lower bound on `s₂ − s₁`.

### A2. `hDamMap` and `hAdapted` contradict each other (paper-level issue)

**Where.** The clauses `hDamMap` and `hAdapted` in both witness structures. In
`Sec10_RobustMedia.lean`: `IsIsland` `:382`, `damageMap` `:389`, `IsAdapted` `:841`.

**Why they conflict.**
- `hDamMap` forces `Φ*(η)(x,t) ∈ Bad*` exactly on `damageMap(Damage(η))`.
- `damageMap` removes islands. Whether a set is an island depends on its distance from
  *the rest of the damage*, and that includes damage up to about `γ·T•_{k+1}` (plus `β·T•_k`)
  **after** `t`.
- `IsAdapted` requires `Φ*(H)` to be non-anticipating (past σ-algebras).
- For any noise model in which different futures can follow the same past, the event
  `Φ*(H)(x,t) ∈ Bad*` is not measurable with respect to the past at times just after `t`.

**The paper has the same tension.**
- Def 10.2 (txt 4419–4426) encodes damage in states: `Damage(η) = {(x,t) : η(x,t) ∈ Bad}`,
  `Bad ⊆ Vacant`.
- Def 10.3 (txt 4440–4459): "the set Damage(η*) is obtained after we remove all islands of
  Damage(η)".
- Def 4.24 (txt 1665–1672): simulations are non-anticipating, and local with dependence on
  `η((w,t) + V*)` where `V* = I × (u, 0]`; "All our simulations will be local".

**Proposed erratum:** Def 10.3 vs Def 4.24.

**Possible repairs (unverified).**
- Allow a bounded look-ahead `L ≈ (γ+β)·T•*` in adaptedness and absorb it into the
  restoration-window margins of Lemma 10.5. AUDIT estimates the current margin `α_W − α_in`
  at about `0.5·T•*`, against a look-ahead of about `5·T•*`, so the windows would need widening.
- Alternatively, define the bad-marking causally.

### A3. The colony program has no randomness, so `hCoinSplit` cannot hold

**Where.**
- `ColonyProgram.lean`: `ColonyCellState` (`:79`) has no Rand field; `colonyStep` (`:1146`) is
  deterministic; `ColonyRule` has no Randomize rule.
- `computeHook` (`ColonyProgramParams`, `:470`) only sees `ColonyCellState` triples.
- The new `Gacs/Sec09_ColonyRuleProg.lean` also contains no rand/coin.
- `RobustSpec.Tr`'s `Bool × Bool` argument holds *adjacency* bits (`trEval`, around
  `Sec10_RobustMedia.lean:1166`), not random bits.

**Paper.**
- The Randomize sub-rule of Compute (txt 8513–8516) "takes the Rand bit of the first cell of the
  colony, and places its α*-code into … Hold". This becomes the big cell's Rand bit.
- Lemma 20.2(c) (around txt 8742; proof around 8827–8837) bounds the big cell's coin.

**Consequence.**
- In damage-free windows the decoded `randBit` is a deterministic function of the history, so
  `P(randBit = j) ≈ 1` for some `j`. That contradicts the `(1/2 + ε')` bound.
- Self-organization (§21) needs coin tossing at every level, so the Sec21 colony bridges are
  affected too.

**Fix.**
- Add a Rand component to the colony cell state, with the base-level coin entering through the
  state's `randBit`.
- Add a Randomize step to Compute and route its result to the macro-cell's `randBit`.

### A4. §11's `U′_k` is inconsistent with §12's work period (paper-level issue)

**Where.**
- `Sec11_Parameters.lean`: `U'` (`:53`) is `R * Q k / w k`, and `U'_eq` (`:95`) gives
  `R^(k+3+shift) * k²`.
- `Sec20_RobustSimulation.lean:73`: `Uprime c = p1 * U`.
- `Sec12_ProgramOutline.lean`: `U` (`:575`) is `growEnd + 4Q`, with
  `growStart = (2K+1)·R·P*·Q`; `p1` (`:763`) is `4λ·p0 = 20λ²`.
- The witness clause is `hU' : p.U' k = Uprime prm.ctx.cfg`.

**Paper.**
- (11.9) (around txt 5000–5007): `U′_k = R·Q_k / w_k` with `w_k = 1/(R k²)`, so
  `U′_k = R² k² Q_k`.
- (12.2)–(12.3) (txt 5311–5321): `U′_k = p₁·U_k`, and
  `U = grow-end + 4Q ≥ 2K·R·P*·Q`.
- Def 19.2 (txt 8104–8112): `P*` track packets of `w*·Q` cells, so `P* = 1/w_{k+1} = R(k+1)²`.

**Consequence.** `p₁·U_k ≥ 20λ² · 2K · R²(k+1)² Q_k`. That exceeds (11.9)'s
`U′_k = R² k² Q_k` by a factor greater than `40Kλ²` (at least 320 for `K ≥ 8`, `λ ≥ 1`).
So `hU'` cannot hold for the paper-faithful configuration.

**Proposed erratum:** (11.9) vs (12.2)–(12.3).

**Fix.** Define `U′_k := p₁·U_k` (polynomially larger). Then re-verify:
- Lemma 11.6 ((11.10)–(11.17)) and `λ < 2`;
- all parameter algebra built on `U'_eq`: Sec11, `Sec16_SharpProgress`, Sec20, Sec21, and
  `MainTheorems.natParamsShift2`;
- the new `Sec09_ColonyRuleProg` fit, which uses the §11 value `U'_nat = R^(k+5)·k²` as its
  time budget.

### A5. Raw `colonyStep` is not a robust medium

**Where.** `Sec10_RobustMedia.lean`: `TimeMarking` (`:1176`) and `LatentProperty` (`:1184`)
formalize Conditions 10.9 and 10.10 (paper txt 4599–4617).

**Violations.**
- **Cond 10.9 (time marking: every transition changes a non-vacant cell's Det).** Violated:
  `| .idle => s0` (`ColonyProgram.lean:1110`) is selected for live cells when no other rule
  fires.
- **Cond 10.10, part 2 (Tr must not distinguish a vacant neighbour from a latent one).**
  Violated: the Birth branch of `applyColonyRule` tests `sL.kind = .vac ∧ sR.kind = .vac`
  (around `:1009`). AUDIT lists further cases (`dyingNb`, `localNonGermLess`).
- **Cond 10.11 (cling to life).** Plausible once adjacency bits are wired in (AUDIT).
- `colonyStep` takes no adjacency argument (it uses the stored `s0.adj`), so
  `indep_adj_left/right` needs wiring (AUDIT).

**Fix.** A wrapper:
- a tick bit, as in `marchTickTr` (Sec08);
- latent neighbours sanitised to `vac`;
- adjacency bits taken from `Tr`'s argument.

This changes `colonyStep`'s behaviour at the Det level. The existing `colonyStep` lemmas
(ColonyProgram, the Sec13–19 bridges, Sec15 `ColonySwitchTraj`) must be re-proved, so it is
cheapest to do this early.

---

## B. Clauses stronger than the paper

- **(e) retrieval window.** It requires `detPart` equality at **every** safe `t'` in `J₁`.
  - VERIFIED: its only consumer, `lemma_20_7_cond_10_16_e` (`Sec20_FullLemma11_7.lean:1027`),
    uses a single `t'`, and Cond 10.16(e) (`Sec10_RobustMedia.lean:1425`) is `∃ t'`.
  - AUDIT: likely false when `K ≳ p1/1.5`, because a neighbour switches inside the window.
  - **Fix:** use `∃ t'`.
- **(f1)/(f2) growth.**
  - VERIFIED: a premise is missing. `Cond_10_16_f` (`Sec10_RobustMedia.lean:1437`) assumes a
    creator throughout `[a, a+2T•]` *and* no non-vacant `y` with `0 < |y−x| < B` on
    `[a, a+3T•]`. (f1)/(f2) assume a creator at a single time and no exclusion.
  - AUDIT: counterexamples with a non-aligned blocker or a non-adjacent creator.
  - Also: with `Tr* = colonyStep`, `Tr*(vac,vac,vac)` is latent (Birth), so `vac` counts as a
    potential creator.
  - **Fix:** state `Cond_10_16_f` directly. The consumer `lemma_20_8_cond_10_16_f` (`:1067`)
    reportedly already has the needed hypotheses in scope.
- **(b2) sharp progress (AUDIT).** `prog ≤ U + 2Q` is too small for a newborn's first dwell
  (about `2U − birth age`). The paper has `RQ` of slack in `T•* = T•·(p₁U + RQ)`.
- **(c) Compute-legal (AUDIT).** `heval_tr` fixes a single `plNext` for all inputs, but
  `evalFn`'s payload commands depend on the inputs. It is unsatisfiable if Det includes the
  payload, as in the paper (Det = All \ Rand).
- **(d2) birth mechanism (AUDIT).** Stricter than Cond 10.16(d): it pins the previous state to
  `vac` and restricts the legality witness to vacant flanks. The paper allows germ-born states
  to depend on germ information (txt 4777–4781).
- **`hCoinSplit`, even once randomness exists (AUDIT).**
  - It needs mixed coin/damage product bounds and windows starting at random (stopping) times.
  - `RobustMedium.IsTrajectory` provides separate restoration bounds and fixed-window coin
    bounds, so the induction hypothesis is too weak. Compare the paper's Def 7.2 (strong
    trajectories); `Sec07.IsStrongTrajectory` exists only at the base level.

## C. Missing infrastructure (needed regardless)

- **A concrete colony `RobustSpec` / `RobustMedium.** This needs a vacant/bad marker,
  `randBit`, `detPart`, `isLatent`, `Tr` with adjacency bits, and proofs of Conds 10.9–10.11.
  These conditions are currently proved only for `detCAToRobustMedium` (Sec10) and
  `baseRobustSpec` (`Sec10_BaseLevel`).
- **A concrete `Φ*`.** This needs:
  - colony decoding via Sec19 `decodeColony` / `decodeHistory`;
  - bad-marking;
  - a conflict-resolution layer for `hBody` (template: Sec04
    `BlockCode.decodeConfig_isBodyConfig`);
  - `toMacro none = vac`.

  AUDIT: `decodeHistory`'s "latest switching time" ranges over uncountably many times, so
  measurability needs a rational-time reformulation.
- **A specification for `computeHook` and `incomingMail`.** These fields of
  `ColonyProgramParams` (`:470`) are unconstrained, so Compute and Retrieve behaviour cannot be
  derived from `colonyStep`. The specification should give inputs/outputs and the timing budget.
  This is also the seam where the Sec09 interpreter plugs in, so agree on it before both sides
  build further.
- **Window start (AUDIT).** (b1) and (b2) allow `s₁ ∈ (a − 2T•*, …]`. The paper proves
  `σ₁, σ₂ ∈ (a, a+2T•*]`, with about `2T•*` of clean history before that.

## D. What looks fine

- The almost-sure path conditions have a legitimate source. `HasComputationProperty`
  (`Sec10_RobustMedia.lean:1450`) includes Cond 10.16(b)–(f) almost surely, matching the paper's
  "prohibited events have probability 0".
- `Sec15` `ColonySwitchTraj` is set in the right model: asynchronous switching under
  Cond 10.16(b) and (e). Once randomness is a separate state component and `η_c` is the Det
  projection, the full-state vs `detPart` seam is bookkeeping.
- The parameter bookkeeping clauses are consistent: `hBk`, `hBnext` (`B_{k+1} = B_k·Q_k` with
  `natParamsShift2`), `hTlo*` / `hThi*`, `hEps*`, `hα*`, `hRp`, `hQp`, `ht_u`, `ht_p`,
  `htoMacro_notBad`. AUDIT suggests adding three missing links:
  - `prm.ctx.cfg.B = M_k.B`;
  - `M_k.ε' ≤ ε'_k`;
  - `MacroCellState`'s `P_star` = `cfg.P_star`.
- `hBody` is dischargeable with a conflict-resolution layer.

## E. Recommended order

1. **Stop adding reduction layers on top of Lemma 11.7.** `GeometricAllHooks` and the other hook
   bundles inherit everything above.
2. **Fix the colony program:** Rand + Randomize, the time-marking tick, latent sanitisation, and
   adjacency bits. Re-prove the affected `colonyStep` lemmas.
3. **Fix the parameters:** `U′_k := p₁·U_k`. Re-verify Lemma 11.6 and the downstream algebra.
4. **Resolve the damage-map look-ahead:** bounded look-ahead adaptedness plus Lemma 10.5 margins.
5. **Redesign the witness.** Require `Φ*(H)` to satisfy the paper's Cond 10.16(b)–(f) directly
   (plus restoration and coin conditions in a strengthened inductive form) instead of custom
   clauses. Fix the intent of (b1), and change (e) to `∃ t'`.
6. **Define the concrete instance:** the colony `RobustMedium` and `Φ*`. Specify
   `computeHook` / `incomingMail` as the interface the Sec09 interpreter will satisfy.
7. **Only then construct the witness,** generically in `k`.

Also: add A2 and A4 to `ERRATA.md`.

## Method

- One manual pass over the witness definitions.
- Three parallel read-only audit passes:
  - (b1), (b2), (c), (e);
  - (d1), (d2), (f1), (f2), `hBody`, `hAdapted`, and the robust-medium conditions;
  - `hDamMap`, `hCoinSplit`, and the parameter clauses.
- The VERIFIED items were then re-checked by hand against the code at `56f7513` and against
  `0003117v2.txt`.
- Line numbers refer to `56f7513` and may drift.
