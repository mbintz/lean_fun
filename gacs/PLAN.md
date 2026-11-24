# Formalization Plan: Gács (2024), *Reliable Cellular Automata with Self-Organization*

Target manuscript: [`0003117v2.pdf`](./0003117v2.pdf) (arXiv:math/0003117v2, Jan 25, 2024, 231 pp., 22 sections).

**Guiding principles:**
1. **Faithfulness to Gács's actual construction:** Verify Gács's colony/gap/healing/attribution/self-organization construction itself—not a substitute automaton.
2. **Audit transparency:** Every theorem in `Gacs` is checked by `checks/Axioms.lean` to depend only on `propext`, `Classical.choice`, and `Quot.sound` (no `sorry`, no custom axioms, no `native_decide`).
3. **Errata log:** Any typo, off-by-one, or missing hypothesis uncovered in `0003117v2` during formalization is documented in [`ERRATA.md`](./ERRATA.md).

---

## Five-Phase Architecture & Checklist

### Phase 1 — Public Statement Layer & Abstract Amplifier RG Engine (§§2–7, 10–11)
- [x] `Gacs/Sec02_Automata.lean` — Sites ($\mathbb{Z}_m$/$\mathbb{Z}$), bit-string states & fields, deterministic CA (`CA(Tr, Λ)`), existence & uniqueness of trajectories, legality, random histories, filtrations, `PCA(P, Λ)`, `CCA(R, Λ)`, `CA_ε(Tr, Λ)` perturbations.
- [x] `Gacs/Sec03_Results.lean` — `RemembersField`, `SelfOrganizing`, standard alphabet $\Sigma_0 = \{0,1,\#,\ast\}$, specification order $\preceq$, standard computing transition functions, `Init`, slowdown functions $h_0, h_1$, and exact statements of **Theorems 3.1, 3.2, 3.3, 3.4**.
- [x] `Gacs/Sec04_Codes.lean` — Colonies, addresses, work periods, block codes $(\phi_*, \phi^*)$ (`Prop 4.17`), generalized media, block & general simulations, trickle-down, initial stability.
- [x] `Gacs/Sec05_Hierarchy.lean` — Hierarchical codes, fitted sequences (`Prop 5.7`), trickle-down amplifiers (`Lemma 5.12` bundle), track aggregation (`Prop 5.17`), **information storage from an amplifier assumption (§5.3, eq. (5.10))**.
- [x] `Gacs/Sec06_FiniteSpace.lean` — Markov operator (`Measure.infinitePi` & Giry `Measure.bind`, eq. (6.2)), finite-space ergodicity of noisy PCAs via Dobrushin contraction, relaxation time & **`Lemma 6.11`**, Toom rule, Ex 6.12, Def 6.13, Gács–Reif 3D lift & `Prop 6.15` stmt, finite-space **Theorems 3.1, 3.3, 6.1**, reductions (`Thm 6.1 ⇒ Thm 3.4` & finite storage), exponential-in-$h_0$ relaxation lower bound, and finite-space amplifier storage bound.
- [ ] `Gacs/Sec07_Media.lean` — Trajectories (`Prop 7.6`, `Thm 7.1`), strong trajectories (`Prop 7.11–7.12`), canonical simulations (`Thm 7.2`), primitive variable-period media (`Prop 7.17`, `Thm 7.3`), **Theorems 7.4–7.6 & Cor 7.21**.
- [x] `Gacs/Sec10_RobustMedia.lean` — Space-time rectangles & canonical tiling, damage sets, islands & damage map (`Defs 10.2–10.3`), Restoration Property (`Cond 10.4`), **full proof of `Lemma 10.5`** (`lemma_10_5_canonical_sim`, `lemma_10_5_restoration_preservation`, `lemma_10_5_single_window`), `Rob(Tr, B, T_•, T^•, ε, ε')`, computation properties (`Conds 10.9–10.16`, `Ex 10.17`), plus machine-verified counterexamples for Errata #6–7.
- [x] `Gacs/Sec11_Parameters.lean` — Explicit amplifier parameters ($w_k, Q_k, U'_k, \delta_k, B_k, \mathrm{Cap}_k, T_\bullet^k, T^{\bullet,k}, D_k, \lambda, \varepsilon_k, \varepsilon'_k, \varepsilon''_k$), super-exponential decay **(11.10)**, complete **Lemma 11.6** inequalities **(11.11)–(11.17)**, $\lambda < 2$, summability $\sum \varepsilon''_{k+1} < 1/R^2 < 1/6$, plus machine-verified counterexamples for Erratum #3.

### Phase 2 — The Probabilistic Core (§§6, 7, 10)
- [x] **`Lemma 10.5`** (Simulation Damage Probability Bound: $\varepsilon_{k+1} = c_{\mathrm{Dam}}(Q_k U'_k \varepsilon_k)^2$) — proved in `Gacs/Sec10_RobustMedia.lean`.
- [ ] Complete measure-theoretic proofs of `Thms 7.1–7.3`, `Prop 7.17`, and `Prop 6.15`.

### Phase 3 — Universality, Synchronization & Rule Language (§§4, 8, 9)
- [x] `Gacs/Sec04_Universal.lean` — **`Theorem 4.1`** (intrinsically universal CA): explicit fixed-alphabet radius-1 deterministic CA `UnivTr` (`UnivState := UnivProg × UnivDyn`), `Example 4.21` aggregated simulation (`example_4_21_aggregated_sim`), 19-track spacetime invariant (`univTr_one_period`), overlap-free block code (`theorem_4_1_overlapFree`), and `theorem_4_1 : IsIntrinsicallyUniversal UnivTr`.
- [x] `Gacs/Sec08_Synchronization.lean` — Totally asynchronous CA (`ACA`), commutativity (`Defs 8.1–8.8`), `amod` & Marching Soldiers (`Def 8.10`), **`Theorem 8.1` (Commutative Simulation)** & invariant histories (with odd $U \ge 3$, plus machine-verified Erratum #15 for even $U \ge 4$), and **`Corollary 8.11` (Variable-Period Simulation)** via time-marked `marchTickTr` & light-cone induction on `Prim-var` (both pathwise and random-history forms).
- [ ] `Gacs/Sec09_RuleLanguage.lean` — **`Theorem 9.1`** (efficiently universal computing medium), **`Theorem 9.2`** (Rule Language), **`Theorem 9.3`** (Basic Block Simulation).

### Phase 4 — Deterministic Colony Self-Stabilization Engine (§§12–20 $\implies$ `Lemma 11.7`)
- [x] `Gacs/Sec12_ProgramOutline.lean` — Info track (`Def 12.1`), cell fields & exact strength `LinearOrder` (`Vac < Latent < Germ < Channel_{-1} < Channel_1 < Growth_{-1} < Growth_1 < Member`, eq. (12.1)), colonies & space-consistency (`Defs 12.3–12.4`), work-period phases (`Alg 12.1`, eq. (12.3)), delays $0 < p_0 < p_1 < p_2 < p_3$ (`Def 12.10`), countdown timer & rule `Finish` (`ValidCell`, `Conds 12.5, 12.6, 12.9`).
- [x] `Gacs/Sec13_LocalConsistency.lean` — Local maintenance (`Def 13.1`, `Ex 13.2`, `Cond 13.3`), color fitting (`ColorFit`, `Color3`), time consistency (`Def 13.5`, eq. (13.2)), siblings (`Def 13.6`), domains/depth (`Defs 13.7–13.8`), `Watch-depth`/`Loc-maintain`/`March` (`Algs 13.1–13.3`, `Cond 13.10`), protected/exposed edges & multi-domains (`Defs 13.11, 13.13`), and **`Lemmas 13.12, 13.14`** (plus machine-verified counterexamples for Errata #19–20).
- [x] `Gacs/Sec14_KillingCreation.lean` — Killing (`Watch-dying`, two-stage `Die`, `Purge`), Birth/Creation/Adaptation (`Non-germ-less` mutual exclusivity, `Adapt`, `makeSiblingOf`, **`Lemma 14.6`**, **`Lemma 14.7`** general/paper/repaired windows), Growth & Germ growth (`GLess` strict asymmetry, `ρ = 5/4`), Healing rules (repaired signed `Freeze`, `Heal.passive` + away-from-center check, repaired `End-heal`, `Control-decay`, `Heal-sync`, `Cond 14.16`), and **`Lemmas 14.17–14.19`** (Exposing, Parent, Glue), plus machine-verified Errata #27–30.
- [x] `Gacs/Sec15_Gaps.lean` — Space-time paths (`STPath`, `ageProgress`), constants (15.1)–(15.8), **`Lemma 15.3` (Crossing)** (unconditional two-pointer induction), **`Lemma 15.5` (Skirting)**, **`Lemma 15.8`** (b)–(c), `Decay` (Alg 15.1), gaps & gap paths (`Lemma 15.11`), **Running Gaps** (`Lemma 15.12`, `Corollary 15.13`), **`Lemma 15.14` (Healing Cause)** (constructive induction for both `Healing` and `Frozen`), **`Lemma 15.16` (Bad Gap Opening)**, and **`Lemma 15.17` (Bad Gap Inference)** (eliminating `End-heal` case), plus machine-verified Errata #31–33.
- [ ] `Gacs/Sec16_Attribution.lean` — Cover (`16.1`), **`Lemma 16.3` (Attribution)**, Colony Trace-back (`16.4`), Progress (`Cor 16.5`).
- [ ] `Gacs/Sec17_Healing.lean` — **`Lemma 17.2` (Healing)**.
- [x] `Gacs/Sec18_Communication.lean` — Asynchronous `Move-mail`/`Receive-mail`/`Post-mail`/`Copy` protocols (`Algs 18.1–18.5`), continuous-time wave invariant (`AsyncMailChain`), and complete proof of **`Lemma 18.1`** (both tight bound and Gács's $t_0 + 2T^\bullet(m + 2d(x))$ bound + exact packet delivery; plus machine-verified Errata #21–23).
- [x] `Gacs/Sec19_Computation.lean` — Burst-error-correcting coding (`BurstECC`, `SystematicCode`, `Δ`-cell grouping, half-swapped checks), colony encoding/decoding (`encodeColony`, `decodeColony`, `colonyCode`, `decodeHistory`), complete proof of **`Lemma 19.7`** (`Legalize` under `LegalizeDamage`), safe ages & simultaneous safe-window pigeonhole theorem (`exists_simultaneous_safe_time`), `Retrieve`, fault-tolerant `Compute`/`Refresh-payload`, sliding-window equivalence of `Update-payload` (`updatePayload_eq_sync`), `Finish`, and `Lift` (`lift_then_finish_germ_colony`), plus machine-verified Errata #24–26.
- [ ] `Gacs/Sec20_RobustSimulation.lean` — `Lemmas 20.1–20.8` (Legality `20.2`, Present Attribution `20.6`, Growth `20.8`) $\implies$ proves **`Lemma 11.7`**! *(Milestone: axiom-free proof of Theorem 3.3 & 1D Positive Rates Conjecture counterexample!)*

### Phase 5 — Self-Organization (§21 $\implies$ Theorems 3.1, 3.2, 3.4)
- [x] `Gacs/Sec21_ColorControl.lean` — Color control (`Notation 21.1`, `Defs 21.2, 21.6`, **`Lemmas 21.3–21.5, 21.7–21.8`** including non-Zeno persistence, non-crossing color paths, and iterated `d = 3 < 4` propagation), colony birth (eq. (21.7), **`Lemmas 21.9–21.10`** telescoping `5 L' - 4 L` escalation, **`Lemma 21.11`** measure-theoretic binomial-tail stalling union bound, **`Lemma 21.12`** color-control & germ-level lifting), and Def. 21.13 exports (`C1`, `C2`, `sigmaParam`, `IsGermLevelBlueMod`), plus machine-verified Errata #34–37.
- [ ] `Gacs/Sec21_SelfOrganization.lean` — **`Lemma 21.14` (Self-organization)**, lifting the simulation level $\implies$ proves **Theorems 3.1, 3.2, 3.4, 6.1**!
