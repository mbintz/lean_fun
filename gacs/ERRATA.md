# Errata & Subtle Points Found in `0003117v2.pdf` During Formalization

This file logs every typo, off-by-one, or unstated hypothesis encountered while formalizing Peter Gács, *Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2, Jan 25, 2024).

---

## Section 11 (Amplifiers / Parameter Inequalities)

1. **Inverted ratio in proof of (11.12) (p. 111, after Lemma 11.6):**
   - Manuscript writes: $\delta_{k+1}/\delta_k = \frac{Q_k w_k}{Q_{k+1} w_{k+1}} = \frac{(k+1)^2}{k^2 R}$.
   - Actual formula from $\delta_k = R w_k / Q_k$, $w_k = 1/(R k^2)$, $Q_k = R^{k+1}$:
     $$\frac{\delta_{k+1}}{\delta_k} = \frac{Q_k w_{k+1}}{Q_{k+1} w_k} = \frac{k^2}{(k+1)^2 R}.$$
   - **Impact:** Harmless (strictly favorable). Since $\frac{k^2}{(k+1)^2 R} < \frac{1}{R} < \frac{(k+1)^2}{k^2 R}$, the required bound $\frac{\delta_{k+1}}{\delta_k}(2 + \delta_{k+1}) < 1$ holds for all $R \ge 3$ and all $k \ge 1$.

2. **Induction step index in (11.10) (p. 110):**
   - Manuscript writes "For $k > 1$, using the inductive assumption..." when proving $\varepsilon_k \le \varepsilon^{2^{k-2} + 2^{(k-3)/2}}$.
   - **Impact:** Harmless; the same induction step works verbatim at $k = 1$, because at $k = 1$ the exponent is $2^{-1} + 2^{-1} = 1$ and the excess exponent from $k=1$ to $k=2$ is $2 - (1 + 2^{-1/2}) = 2^{-1/2}(\sqrt{2}-1) > 0$.

3. **Failure of bandwidth bound (11.15) at $k = 1, 2$ for $Q_k = R^{k+1}$ (p. 110–111, Lemma 11.6):**
   - With $w_k = 1/(R k^2)$ and $Q_k = R^{k+1}$ from (11.9), eq. (11.15) asks for $w_{k+1} Q_k \ge R(1/w_k + 1/w_{k+1})$, i.e.
     $$\frac{R^k}{(k+1)^2} \ge R^2 (k^2 + (k+1)^2).$$
   - For $k = 1$: $R/4 \ge 5 R^2$ fails for **all** $R > 0$ (verified in `Gacs/Sec11_Parameters.lean`).
   - For $k = 2$: $R^2/9 \ge 13 R^2$ fails for **all** $R > 0$ (verified in `Gacs/Sec11_Parameters.lean`).
   - For all $k \ge 3$: it holds for all sufficiently large $R$ (e.g. $R \ge 400$).
   - **Fix:** Either re-index levels starting at $k \ge 3$, or set $Q_k = R^{k+3}$ for $k \ge 1$ (shifting the exponent by $+2$), which makes (11.15) hold for all $k \ge 1$ as soon as $R \ge 20$.

4. **Missing base-cell capacity factor $c_0 = \mathrm{Cap}_1$ in (11.9) for (11.11) and (11.13) at $k = 1, 2$ (p. 110–111, Lemma 11.6):**
   - With $B_1 = 1$, $B_2 = Q_1 = R^2$, and $\mathrm{Cap}_k = B_k(1 + \delta_k)$, we have $w_1 \mathrm{Cap}_1 = \frac{1}{R}(1 + R^{-2}) < 1 < 4 R \log_2 R = R \log_2 U'_1$, and $w_2 \mathrm{Cap}_2 = \frac{R}{4}(1 + \delta_2) < R(2 + 5\log_2 R) = R \log_2 U'_2$ for all large $R$.
   - **Fix:** Multiply $\mathrm{Cap}_k$ by a fixed $k$-independent base-cell capacity $c_0$ (i.e. $\mathrm{Cap}_k = c_0 B_k (1 + \delta_k)$), representing the constant number of bits per base cell of $M_1$. Since $c_0$ cancels identically from both sides of (11.12) and (11.14), every inequality (11.11)–(11.17) then holds for all $k \ge 1$.

5. **Exponent of $R$ in reference formula (11.18) for $T_k^{\bullet *}$ (p. 112):**
   - Manuscript writes $T_k^{\bullet *} = \prod_{i < k} U'_i = B_k R^{k-1} ((k-1)!)^2 = R^{(k+1)(k+2)/2 - 2} ((k-1)!)^2$.
   - Actual formula from $U'_i = R Q_i / w_i = R^2 i^2 Q_i$ and $B_k = \prod_{1 \le i < k} Q_i = R^{k(k+1)/2 - 1}$:
     $$T_k^{\bullet *} = B_k R^{2(k-1)} ((k-1)!)^2 = R^{(k-1)(k+6)/2} ((k-1)!)^2$$
     (and even $B_k R^{k-1}$ equals $R^{(k^2+3k-4)/2}$, not $R^{(k+1)(k+2)/2 - 2} = R^{(k^2+3k-2)/2}$).
   - **Impact:** Harmless reference formula; the asymptotic scaling is unaffected.

---

## Section 10 (Robust Media & Lemma 10.5)

6. **Missing factor of 2 in restoration window $(\gamma + 2)V$ (Condition 10.4 & Lemma 10.5, pp. 98–100):**
   - Because $V = [-B/2, B/2) \times (-T^\bullet/2, T^\bullet/2]$ has half-width $1/2$ (not $1$), the margin from $W' = (x, t) + V^*$ to $((x, t) + (\gamma + 2)V^*)^c$ is only $(\gamma + 1)/2 = 3 < 5 = \gamma$.
   - Counterexample (`erratum_10_5_window_too_narrow` in `Gacs/Sec10_RobustMedia.lean`): with $B = T^\bullet = 1$, $B^* = T^{\bullet *} = 1000$, and $D = \{(0, 0), (3600, 0)\}$, we have $(0, 0) \in \mathrm{Damage}^* \cap V^*$ while $D \cap 7 V^* = \{(0, 0)\}$ is covered by a single copy of $\beta V$, falsifying the first claim in Lemma 10.5's proof.
   - **Fix:** Replace $(\gamma + 2)V$ by $\alpha_W V$ with $\alpha_W = 2\gamma + 3 = 13$ (and inner capture window $\alpha_{\mathrm{in}} = 2\gamma + 2 = 12$). This preserves Gács's exact $\gamma = 5$ and $\beta = 2\gamma + 5 = 15$ while giving strict margin $\alpha_W + 1 = 14 < 15 = \beta$ for half-open rectangles.

7. **Missing scale-separation hypothesis $B^*/B, T^{\bullet *}/T^\bullet \ge 2\beta$ in Lemma 10.5 (p. 99):**
   - Manuscript assumes only $B^* \ge B, T^{\bullet *} \ge T^\bullet$, which fails at $B^* = B = T^{\bullet *} = T^\bullet = 1$ with $D = \{(4k, 0) : k \in \mathbb{Z}\}$ (`erratum_10_5_no_scale_separation` in `Gacs/Sec10_RobustMedia.lean`): $(0, 0) \in \mathrm{Damage}^* \cap V^*$ yet every pair in $D \cap 13 V^*$ is too close ($< \beta$).
   - **Fix:** Require $2\beta B \le B^*$ and $2\beta T^\bullet \le T^{\bullet *}$ (automatically satisfied in the Section 11 amplifier since $Q_k \ge R^2$).

8. **Minor omissions/typos in Section 10 (pp. 98, 102–103):**
   - **Def. 10.13 (p. 102):** $\sigma_0$ is defined as the first switching time after $a + T^\bullet$ without an explicit upper bound; restricting $\sigma_0 \in (a + T^\bullet, a + 2T^\bullet]$ keeps creator survival $(\sigma_0 - T_\bullet/2, \sigma_0 + T_\bullet)$ inside $W_1(x, a)$.
   - **p. 98 (informal text after Cond. 10.4):** writes $(x, t) + \gamma V$ instead of $(x, t) + (\gamma + 2)V$.
   - **p. 103 (informal text after Def. 10.13):** writes $P\{\dots\} \le 1 + \varepsilon'$ twice instead of $0.5 + \varepsilon'$.

---

## Section 12 (Outline of the Program)

9. **Wait-timer pseudocode bug (§12.3, p. 119):**
   - Manuscript writes: `if Wait_r = 0 then Wait_r ← p else if Wait_r ≥ p then r else Wait_r ← Wait_r - 1`.
   - Starting from `Wait_r = 0`, step 1 sets `Wait_r ← p`, and step 2 hits `Wait_r ≥ p` and fires `r` forever without decrementing or resetting `Wait_r`.
   - **Fix:** The intended countdown timer (matching eq. (12.4) $\tau_i = (p_i + 1) T^\bullet$ and the text on p. 172 "decreasing its `Wait.March` variable from $p_1$") is `if Wait_r = 0 then (r; Wait_r ← p) else Wait_r ← Wait_r - 1`.

10. **Unstated hypothesis $\Delta \ge 1$ for $p_1 < p_2$ (Definition 12.10, p. 119, eqs. (12.5)–(12.8)):**
    - With $\text{heal-span} = 2\Delta + 1$, $p_1 = 4\lambda p_0$, and $p_2 = 2(2\Delta + 1)\lambda p_0$, the strict inequality $p_1 < p_2$ holds if and only if $\Delta \ge 1$ ($\text{heal-span} \ge 3$; automatically satisfied in §15).

---

## Section 6 & Section 3 (Finite Space, Ergodicity & Relaxation Time)

11. **Off-by-one in Markov operator cylinder formula (6.2) (Definition 6.3, p. 53):**
    - Manuscript writes $(P\mu)(s) = \sum_{r \in S^{2n+1}} \prod_{j = -n+1}^{n-1} P(s_j, (r_{j-1}, r_j, r_{j+1})) \mu(r)$.
    - The product over $j \in [-n+1, n-1]$ computes $(P\mu)(s)$ on $\Lambda(n - 1)$ rather than $\Lambda(n)$ (relative to Notation 6.1).

12. **Off-by-one time index in proof of Lemma 6.11 (p. 56):**
    - With $r = r_\infty(n, \delta) = \sup\{t : D_\infty^n(t) > \delta\}$, the manuscript claims it suffices to show $D_m^n(r) \le D_\infty^n(r)$. When $D_\infty^n(r) > \delta$, this alone does not rule out $D_m^n(r + 1) > \delta$; one needs $D_m^n(r + 1) \le D_\infty^n(r + 1) \le \delta$.
    - **Impact:** Harmless; the hypothesis $r < (m - 1)/2 - n$ still suffices because for $t = r + 1$ steps, the time-1 dependency box $\Lambda(n + r)$ has width $2(n + r) + 1 < m$ (injective mod $m$), while time-0 wrapping is absorbed automatically by the $m$-periodic lift $\nu_\infty$ (proved in `Gacs/Sec06_FiniteSpace.lean`).

13. **Missing hypotheses in Definition 6.13 (*strongly not forgetful*, p. 57):**
    - Manuscript defines $P$ as strongly not forgetful if it has "two disjoint (weakly) closed translation-invariant sets of measures", omitting that the sets must be *nonempty* and consist of *$P$-invariant* measures (without mentioning $P$, the definition holds vacuously for every $P$).

14. **Omitted base term and time factor in finite-space clause of Theorem 3.1 (p. 21):**
    - Manuscript writes "at time $t$, the probability of forgetting it at time $t$ is bounded by $\varepsilon^{h_0(N, c_2)}$", omitting the $f(t) + O(\varepsilon)$ base term and linear factor $t$ (both of which appear in Theorems 3.3 and 6.1 and are required by the immediately following sentence asserting lifetime exponential in $h_0(N, c_2)$).

---

## Section 8 (Synchronization, Commutative & Variable-Period Simulation)

15. **Even $U \ge 4$ breaks commutativity in Theorem 8.1 (pp. 77–78):**
    - Manuscript states "Let $U > 2$ be a positive integer", claiming that if two neighbors $x, x + 1$ are both free then neither lags behind the other modulo $U$, so they must have the same `Age`.
    - Counterexample (`erratum_8_1_even_U_not_commutative` in `Gacs/Sec08_Synchronization.lean`): for every **even** $U = 2k \ge 4$, when $x \le 0$ has `Age` $= 0$ and $x \ge 1$ has `Age` $= k$, both $(\pm k) \mathbin{\mathrm{amod}} 2k = k > 0$, so both $0$ and $1$ are free, yet updating either blocks the other; thus `marchTr (2k) Tr₂` is **not** commutative.
    - **Fix:** Require **odd** $U \ge 3$ (e.g. $U = 3$).

16. **Missing time-marking bit in Corollary 8.11 (pp. 78–79):**
    - Raw Marching Soldiers `marchTr` returns $s_0$ unchanged when blocked by a lagging neighbor, violating `Prim-var`'s time-marking condition eq. (7.24).
    - **Fix:** Augment `MarchState` with a 1-bit `tick` toggle (`marchTickTr` in `Gacs/Sec08_Synchronization.lean`), which satisfies eq. (7.24) unconditionally while preserving the exact Marching Soldiers simulation.

---

## Section 13 (Local Consistency)

17. **Wrong equation reference for $\Delta$ in Definition 13.1 (p. 122):**
    - Manuscript cites `(15.3)` (`split-n`) for $\Delta$ instead of `(13.4)` ($\Delta = 5$).

18. **Ambiguous connective in Definition 13.6 (p. 124) & typos in Remark 13.7 / Algorithm 13.1 (pp. 124–125):**
    - Definition 13.6 writes "if one of the following properties holds" for items 1)–4), whereas `(1) ∨ (2)` is disjunctive while liveness, `(3)` fitting colors, `(4)` germ `G-size`/`Dominant`, and agreement in stable locally maintained fields are conjunctive (and the `Age = 0` cell in `(2)` must be `Member` from `Finish`).
    - Remark after Definition 13.7 omits `≤ c + 1` in `Fit_1(c, d)`.
    - Algorithm 13.1 (`Watch-depth`) writes `Addr = e_j` instead of `Addr mod Q = e_j` (and has typo `Depth_{j.F}` instead of `Depth_{j,F}`).

19. **Omitted boundary ages (`Age = 0`, `Age = grow-start`) in Lemma 13.12 (p. 127):**
    - Definition 13.11's post-expansion growth protection requires `j` to match the growth direction (`Growth_j`, not `Growth_{-j}`).
    - Lemma 13.12's proof cites an "address-dependent nature of expansion periods in Def. 12.7" (Def. 12.7 is age/kind-only; address-dependent monotonicity comes from Def. 13.5).
    - Counterexample (`erratum_13_12_counterexample_growStart` in `Gacs/Sec13_LocalConsistency.lean`): without excluding `Age(x) ∈ {0, grow-start}`, `x = Channel_{-1}` at `Addr = -2, Age = grow-start` is a left exposed edge, while its right sibling `y = Growth_{-1}` at `Addr = -1, Age = grow-start + 1` is not a left colony endcell and becomes a **protected** left edge when `x` dies.
    - **Fix:** Exclude `Age(x) = 0` and `Age(x) = grow-start` (automatically satisfied whenever `Age(x) > grow-end`).

20. **Center-cell age & growth-step subtleties in Lemma 13.14 (pp. 127–128):**
    - Counterexample (`erratum_13_14_center_age_exceeds_growEnd` in `Gacs/Sec13_LocalConsistency.lean`): in Lemma 13.14(a), both edge cells of a size-3 doubly protected germ domain can lie in their expansion period `(0, grow-end]` (at `Age = grow-end`) while the center cell at `⌊Q/2⌋` has `Age = grow-end + 1 > grow-end` (not in its expansion period).
    - In Lemma 13.14(b), growing by `< d` steps must mean *total* growth `< d` (preserving size `< Q`), and expanding germs of size `< 3` can also enter the protected germ exception after `< d` growth steps.

---

## Section 18 (Asynchronous Communication & Lemma 18.1)

21. **Reversed sign in `Edge_j(x)` extended-colony condition (p. 172):**
    - Manuscript prints $(\mathrm{Addr}(x) - e_j)/j \ge 0,\; (\mathrm{Addr}(y) - e_{-j})/j \ge 0$ for the `1.5` branch.
    - Counterexample (`erratum_18_edge_sign` in `Gacs/Sec18_Communication.lean`): for $j = +1$, a valid left-channel junction ($a_x = Q - 1, a_y = -1$) is rejected as $\infty$, while an interior cell ($a_x = Q - 1, a_y = 1$) is falsely accepted as `1.5`.
    - **Fix:** Replace $(\mathrm{Addr}(y) - e_{-j})/j \ge 0$ by $(e_{-j} - \mathrm{Addr}(y))/j \ge 0$ (which also makes `Edge_j(x, y) = Edge_{-j}(y, x)` symmetric).

22. **Direction sign typo in `Mail-legal_{k, d}(r)` (p. 174):**
    - Manuscript prints $\mathrm{sign}(\mathrm{Addr} - \mathrm{Mail}_{k,d}.\mathrm{Toaddr}) \ne r$ instead of $\ne -j(k, d)$ (contradicting the prose on p. 173 "has not gone beyond the cell with $\mathrm{Addr} = \mathrm{Toaddr}$ in the direction $-j$").
    - Counterexample (`erratum_18_mail_legal_sign` in `Gacs/Sec18_Communication.lean`): rejects valid in-transit rightward mail at $r = j = -1$.

23. **Premature `#`-forwarding deadlock in Algorithms 18.1 & 18.3 (pp. 174–176):**
    - Without guarding `Move-mail` against pulling unposted `#` from the left neighbor (`incoming ≠ # ∨ Fromaddr = a`, matching the prose on p. 173 "rewrite `Mail_{k,d}` with a defined value"), cell $x + 1$ can overwrite its posted packet with `#` before cell $x$ posts, deadlocking `Post-mail` (`erratum_18_premature_blank_deadlock` in `Gacs/Sec18_Communication.lean`).
    - *(Minor harmless note in Lemma 18.1 proof, p. 177: writes $m'' = m + 1$ for $(x'', y'') = (x + 1, y + 1)$, whose actual distance is $m$, giving $n'' = n - 2 \le n - 1$.)*

---

## Section 19 (Computation, Burst ECC, `Legalize`, and Lifting)

24. **Check-symbol budget contradiction between Definition 19.1 (p. 178) and Lemma 19.7 / Definitions 19.5–19.6 (pp. 181–183):**
    - Definition 19.1 states that $4$ error-check symbols suffice (correcting $t = 2$ symbols), whereas Lemma 19.7's proof (p. 183) explicitly requires `Decode` to correct **4 symbol errors**, and Definitions 19.5–19.6 specify 4 bursts of up to 2 consecutive symbols (8 symbol errors).
    - Machine-verified impossibility (`erratum_19_check_symbol_budget` in `Gacs/Sec19_Computation.lean`): by the systematic Singleton bound (`systematic_two_codewords_dist_le`), any nontrivial systematic code with $r = 4$ check symbols has minimum distance $d_{\min} \le 5 < 2 \cdot 4 + 1$, making 4-error correction mathematically impossible.
    - **Fix:** Use at least $2t = 8$ error-check symbols for Lemma 19.7's 4-error correction (and at least $16$ check symbols for 4 bursts of 2 symbols in Definitions 19.5–19.6).

25. **Opposite-neighbor index sign bug in Algorithm 19.4 (`Retrieve`, p. 186) & omitted mail lines:**
    - In Algorithm 19.4, `Receive-mail` writes data from neighbor $-k$ into `Age_{-k}`, `Doomed_{-k}`, `Retrieved_{-k}`, `Payload-from-nb_{-k}`, yet the blanking guard tests `Doomed_k = 1 or (New_k = 1 and Age_k < K · Q)` (the *opposite* neighbor $+k$) before blanking `Retrieved_{-k}`!
    - Counterexample (`erratum_19_retrieve_index_sign` in `Gacs/Sec19_Computation.lean`): when the right neighbor is doomed and the left neighbor is healthy, literal `Retrieve` blanks the healthy left neighbor and preserves the doomed right neighbor.
    - Additionally, Algorithm 19.3 (`Send`, p. 184) omits `Post-mail` for `Payload-to-nb_k`, while Algorithm 19.4 omits `Receive-mail` for `New`.
    - **Fix:** Test `Doomed_{-k}` and `(New_{-k}, Age_{-k})` when blanking `Retrieved_{-k}`, and include the matching `Post-mail`/`Receive-mail` lines.

26. **Wrong packet count (`P - 1` instead of `P* - 1`) in Algorithm 19.11 (`Proc-payload`, p. 192):**
    - Line (1) of Algorithm 19.11 (and its prose on p. 191) computes the boundary payload track-packet index for neighbor $k \in \{-1, 1\}$ as $i = (P - 1)(k + 1)/2$, using the *field-packet* count $P = 1/w_k$ instead of the *track-packet* count $P^* = 1/w_{k+1}$ (Definition 19.2 and p. 187, which specifies $\mathrm{Payload}'_{P^* - 1}$ for the left neighbor).
    - Machine-verified (`erratum_19_proc_payload_packet_count` in `Gacs/Sec19_Computation.lean`): under `Sec11.Params` for any level $k \ge 1$, $P_k - 1 < P_{k+1} - 1$, so $k = +1$ strictly misses the rightmost track packet $\mathrm{Payload}'_{P^* - 1}$.
    - **Fix:** Replace $P - 1$ by $P^* - 1$.
    - *(Minor Section 19 typos noted: eq. (19.7) on p. 185 drops the factor of 2 on $KQ$ when subtracting both unsafe endpoints, printing $KQ(2RP^* - 1)$ instead of $2KQ(RP^* - 1)$; Algorithm 19.6 swaps arguments 2 and 3 of `Check_0` vs eq. (19.5); Algorithm 19.7 prints `Cpt.Vote_r.Pl-commands`; Algorithm 19.11 drops subscript $i$ on `Payload_i`.)*

---

## Section 14 (Killing, Creation, Growth, Healing, and Continuity)

27. **Arithmetic/variable typos and delay mismatches in Lemma 14.7 proof (p. 132):**
    - **Variable/arithmetic typos:** Writes $t_3 = t_2 + \tau_0 + T^\bullet = t_1 + \tau_0 + 5T^\bullet$ (actually $t_1 + \tau_0 + 3T^\bullet \le t_0 + \tau_0 + 5T^\bullet$), repeats $t_1$ in $t_4 = t_3 + 2T^\bullet = t_1 + \tau_0 + 7T^\bullet$, and references an undefined $t_6$ in $t_6 + 2T^\bullet = t_0 + \tau_0 + 11T^\bullet$ (meant $t_5 + 2T^\bullet$).
    - **Delay mismatches:** `Create(1)` sets $\mathrm{Creating}_1 \leftarrow_{p_0} 1$ (takes $\tau_0$, not $2T^\bullet$); `Adapt(2)` invokes $\mathrm{Die}(p_1)$ (takes $2\tau_1$ under Cond. 14.16(a), not $\tau_0$); and Condition 10.16(f) requires an obstacle-free window of width $3T^\bullet$ (not $2T^\bullet$).
    - **Fix:** `lemma_14_7_general` in `Gacs/Sec14_KillingCreation.lean` proves the general 3-stage elimination argument, instantiated to both the paper's window $J = (t_0, t_0 + \tau_0 + 11T^\bullet]$ (`lemma_14_7_paper_window`) and the repaired full-delay window $J = (t_0, t_0 + \tau_0 + 2\tau_1 + 12T^\bullet]$ (`lemma_14_7_repaired_window`).

28. **Unsigned absolute value in Algorithm 14.17(2) (`Freeze`, p. 139):**
    - Algorithm 14.17(2) prints `if 1 ≤ |Frozen^j| < Δ and (j = -1 or not 1 ≤ |Frozen^{-j}| < Δ) then Frozen ←_1 Frozen^j + j`, contradicting the prose on pp. 138–139 and eq. (14.6), which require the signed propagation guard $1 \le j \cdot \mathrm{Frozen}^j < \Delta$.
    - Counterexample (`erratum_14_17_freeze_abs_sign` in `Gacs/Sec14_KillingCreation.lean`): with $\mathrm{Frozen}(x - B) = +2$ and $\mathrm{Frozen}(x + B) = 0$ ($\Delta \ge 3$), the literal `|Frozen^j|` rule wrongly sets $\mathrm{Frozen}(x) = +1$ instead of $0$.
    - **Fix:** Replace $1 \le |\mathrm{Frozen}^j| < \Delta$ by $1 \le j \cdot \mathrm{Frozen}^j < \Delta$ (`freezePropGuard` & `freeze_eq_14_6_waves`).

29. **Modulus typo (`Addr mod U` instead of `Addr mod Q`) in Algorithm 14.21 (`End-heal`, p. 142):**
    - Prints `0 < |e_j - (Addr mod U))| ≤ heal-span` (also with an unmatched closing parenthesis) instead of `0 < |e_j - (Addr mod Q)| ≤ heal-span`, since $e_{-1} = 0, e_1 = Q - 1$ are colony addresses modulo $Q$.

30. **Observation-interval upper bound typo in Lemma 14.18 (p. 144):**
    - Lemma 14.18 writes $t' \in (u - 3T^\bullet, u - T_\bullet / 2]$, whereas Condition 10.16(e) (p. 105) yields $t' \in (u - 3T^\bullet, u - T_\bullet / 4]$.
    - *(Minor harmless note in Lemma 14.6 proof, p. 131: cites minimum dying delay $p_0$, whereas `Die(p)` is always invoked with $p \ge p_1 > p_0$.)*

---

## Section 15 (Paths and Running Gaps)

31. **Rate-inequality drop of $+1$ in $\tau_2$ and $T_\bullet$/$T^\bullet$ typo in Lemma 15.12 (p. 157):**
    - Equation (15.11) has rate $1/(3\tau_2)$ with $\tau_2 = (p_2 + 1)T^\bullet$, yet the combining calculation on p. 157 silently drops the $+1$ to write $1/(3p_2 T^\bullet) - 1/(p_3 T_\bullet)$ and prints $1/(3p_3 T_\bullet)$ instead of $1/(3p_3 T^\bullet)$ at the final step.
    - Machine-verified counterexample (`erratum_15_12_tau2_vs_tau3` in `Gacs/Sec15_Gaps.lean`): with literal $\tau_2 = (p_2 + 1)T^\bullet$ at $\Delta = 5$ ($\mathrm{heal\text{-}span} = 11$), $\lambda = 1$, $T_\bullet = T^\bullet = 1$, $1/(3\tau_2) - 1/(p_3 T_\bullet) = 107/146520 < 1/1323 = 1/(3\tau_3)$.
    - **Fix:** Using exact $\tau_2$, the repaired bound $1/(3\tau_2) - 1/(p_3 T_\bullet) \ge 1/(4\tau_3)$ holds unconditionally (`lemma_15_12_rate_tau2_repaired`).

32. **Island-loss accounting discrepancies in Steps 3 & 5 of Lemma 15.12 (pp. 157–159):**
    - In Step 3, the prose bounds the island's total gap reduction by $(\mathrm{island\text{-}size} + 10)B$, whereas the displayed inequality writes $(2\,\mathrm{island\text{-}size} + 19)B$.
    - In Step 5, adding two Part-2 losses ($-2$ each) to the displayed $-19$ yields $-23$, not $-21$ (whereas adding $-4$ to the prose's $-10$ yields $-14 < -21$, making eq. (15.1)'s $\mathrm{gap\text{-}lb}$ safe under the prose bound). Step 5 also omits the island height $u_1 - u_0$ from $|v_n - v_0 - \mathrm{purge\text{-}t}|_+$.

33. **Minor inequalities in Section 15.1 (pp. 148–150):**
    - Lemma 15.5 proof (p. 148) writes $\Delta < p_0$, whereas at $\Delta = 5, \lambda = 1$ we have $p_0 = 5 = \Delta$; only $\Delta \le p_0$ is needed (`skirting_purge_time_le`).
    - Lemma 15.8(a) (p. 149) writes total space projection $< 2.1 QB$ for a path passing through up to 3 colonies; Lemma 15.8(b) (p. 150) uses parental-link duration $\ge T_\bullet / 2$ (mirroring Erratum #30 vs. Condition 10.16(e)'s $T_\bullet / 4$).

---

## Section 21 (Color Control and Colony Birth)

34. **Control-window time budget shortfall and endpoint typos in Definition 21.2 & Lemma 21.3 (pp. 205–206):**
    - Equation (21.3) sets $J_t = (t - (p_0 + 2)T^\bullet, t]$, yet Case 1 of Lemma 21.3 chains creation of $y_1 + B$, turning on $\mathrm{Creating}_1$ at $y_1 + B$, and attempting creation of $y_1 + 2B$, requiring $(p_0 + 4)T^\bullet$ (optimistic $2T^\bullet$ + $p_0 T^\bullet$ + $2T^\bullet$) or $(p_0 + 7)T^\bullet$ (literal Condition 10.16(f) $3T^\bullet$ + $\tau_0$ + $3T^\bullet$), both strictly exceeding $(p_0 + 2)T^\bullet$ (`erratum_21_3_window_budget` in `Gacs/Sec21_ColorControl.lean`).
    - Minor typos in Lemma 21.3 proof: p. 205 writes $I = (x_0 - B, x_0 + B]$ instead of $(x_0 - B, x_0 + B)$ (`erratum_21_3_endpoint_disjoint`: at $z = x_0 + B$, $[z, z + B)$ is disjoint from $[x_0, x_0 + B)$); Case 2 sets $z \leftarrow x_2 + B$ unconditionally even when $x_2 > x_0 - B$ (where $z \leftarrow x_2$ itself intersects $[x_0, x_0 + B)$).

35. **Distance bound $d < 4$ in Lemma 21.5 eq. (21.6) vs. Lemma 21.12's $d = 25$ (pp. 207 & 215):**
    - By eq. (12.7), $p_1 = 4\lambda p_0$, so eq. (21.6) ($d < p_1 / (\lambda p_0) = 4$) forces $d \le 3$ (`erratum_21_5_d_bound_four` in `Gacs/Sec21_ColorControl.lean`), making Lemma 21.12's direct single-shot invocation of Lemma 21.5 at distance $d = 25$ invalid.
    - **Fix:** Iterate Lemma 21.5 in steps of radius $d_0 = 3 < 4$ (`lemma_21_5_iterated`).

36. **Reversed inequality in single-step stalling bound of Lemma 21.11 (p. 212):**
    - Proof prints $1 - (1/2 - \varepsilon')^{\lambda + 2} < 1 - (1/2 - \varepsilon')^5 < 1 - 2^{-5}$, but for every $0 < \varepsilon' < 1/2$, $1 - (1/2 - \varepsilon')^5 > 1 - 2^{-5}$ (`erratum_21_11_exp5_wrong_way` in `Gacs/Sec21_ColorControl.lean`).
    - **Fix:** Using $\lambda < 2$ (eq. (11.2)), $\lambda + 2 < 4$ yields $1 - (1/2 - \varepsilon')^{\lambda + 2} < 1 - (1/2 - \varepsilon')^4 < 1 - 2^{-5}$ for all $0 \le \varepsilon' \le 1/16$ (`single_step_stall_prob_lt`).

37. **Dropped factor $R$ in Lemma 21.11 step count (pp. 212–213, eqs. (21.12)–(21.15)):**
    - Equation (21.12) defines $H_s = 10\lambda \tau_2 R L_s$, so for $L_s < 5Q$ each step takes $< 50\lambda \tau_2 R Q$, whereas p. 212 drops $R$ and writes $\le 50\lambda \tau_2 Q$, inferring $n \ge c R^2 k^2$ (eq. (21.15)).
    - Machine-verified (`erratum_21_11_dropped_R_in_step_count` in `Gacs/Sec21_ColorControl.lean`): for a germ stalling near $L_s = 4Q$ over horizon $2T^{\bullet*} < 4 U'_k T^\bullet = 4 R^2 k^2 Q T^\bullet$, the step count satisfies $n < R k^2 / (10 \lambda p_2)$ (linear in $R$), so $r n < R k^2$ unless $\theta_k$ carries a positive constant factor $c_{\mathrm{birth}}$ or $U'_k$ is scaled accordingly.
    - *(Minor Section 21.1–21.2 typos noted: p. 213 writes $\ln(1 + x) < 1 + x$ instead of $\ln(1 + x) < x$; eq. (21.17) prints $+ 4 \ln n \log Q$ instead of $- 4 \ln n \log Q$ inside the negated exponent; Lemma 21.12 p. 214 prints "germ-level for $\eta^*$ at time $t_1$" instead of "at time $t_2$"; Lemma 21.4 p. 206 refers to undefined $I$ and $t_1 - 2T^\bullet$; Lemma 21.5 p. 207 prints $t_0$ for $t_1$; Lemma 21.7 p. 207 mixes $|J'| \le 2|J|$ with $\Gamma(J, mB)$ of size $3|J|$; Lemma 21.8 p. 208 prints "present in $J$" instead of "$J'$".)*

---

## Section 16 (Attribution and Progress)

38. **One-sided age condition typo in Lemma 16.1(b) statement (p. 164):**
    - Lemma 16.1(b) prints `with |Age(c_1) > U - 2Q - split-n` (unmatched absolute-value bar and one-sided), whereas the proof (p. 165) and Lemma 16.3 require the two-sided modular bound $|\mathrm{Age}(c_1) \operatorname{amod} U| > 2Q + \mathrm{split\text{-}n}$.
    - Machine-verified counterexample (`erratum_16_1_b_onesided_age` in `Gacs/Sec16_Attribution.lean`): at $\mathrm{age}_1 = 1$, the one-sided bound $\mathrm{age}_1 \le U - 2Q - \mathrm{split\text{-}n}$ holds, yet $|\mathrm{Age}(c_1) \operatorname{amod} U| = 1 \le 2Q + \mathrm{split\text{-}n}$, allowing `ExposingCause.doomedCut`.

39. **Dropped $+3\Delta$ / factor-of-2 and exception-set omissions in Lemma 16.3 (p. 165):**
    - Lemma 16.3 drops $+3\Delta$ from $\mathrm{grow\text{-}end} + n_J$ (printing $\mathrm{grow\text{-}end} + 2|J|/(p_1 T_\bullet)$) and in part (b) also drops the factor $2$ (printing $\mathrm{grow\text{-}end} + |J|/(p_1 T_\bullet)$).
    - The exception-set bound writes $|E| \le 2\,\mathrm{split\text{-}t} + (4Q + \mathrm{split\text{-}n})\tau_1$, omitting the island height $+\,\mathrm{island\text{-}size}\cdot T^\bullet$ and the factor $2$ on $\mathrm{split\text{-}n}$ ($|\mathrm{Age} \operatorname{amod} U| \le 2Q + \mathrm{split\text{-}n}$ covers $4Q + 2\,\mathrm{split\text{-}n} + 1$ ages). Repaired in `SatisfiesAttribQ` / `lemma_16_3_attribution`.

40. **Algebra typos in Lemma 16.4 proof (pp. 167–169):**
    - Page 167 prints $|K|/(p_1 T_\bullet) = (2\,\mathrm{split\text{-}t} + \mathrm{island\text{-}size})\tau_2\,\mathrm{split\text{-}n}/(p_1 T_\bullet)$ (doubly multiplying by $\tau_2\,\mathrm{split\text{-}n}$; the actual expression $(2\,\mathrm{split\text{-}n}\cdot \tau_2 + \mathrm{island\text{-}size}\cdot T^\bullet)/(p_1 T_\bullet)$ unconditionally satisfies $\le \frac{3}{2}\lambda\,\mathrm{heal\text{-}span}\,\mathrm{split\text{-}n}$ in `lemma_16_4_island_drift_bound`), and subsequently prints $\lambda\,\mathrm{heal\text{-}span}\,\mathrm{split\text{-}n}\,B$ instead of $2\lambda\,\mathrm{heal\text{-}span}\,\mathrm{split\text{-}n}\,B$.
    - Page 169 keeps $-|K|$ in $(t_1 - t_0 - |K|)/(4 p_1 T^\bullet) - V$ without absorbing $|K|/(4 p_1 T^\bullet)$ into $V \le 4Q$ (repaired in `lemma_16_4_step3_lower_bound`).

---

## Section 17 (Healing)

41. **Minor notes in Lemma 17.2 proof (p. 171):**
    - Step 4 claims `Heal-sync` closes the age gap between $L(t)$ and $R(t)$ within $2\Delta\tau_0$, but during the $\Delta\tau_1$ of `Heal-revive` plus $(u_0, u_2]$ the age discrepancy can reach $\sim 4\Delta$. Harmless: since $3\tau_0 < \tau_1$, $\mathrm{purge\text{-}t} + \Delta(\tau_1 + 9\tau_0) < \mathrm{heal\text{-}t}$ (`step4_repaired_sync_time_lt_healT` in `Gacs/Sec17_Healing.lean`).
    - Step 5 treats only $L(t)$ disappearing (WLOG); `lemma_17_2_healing` handles both sides explicitly.

---

## Section 7 (More Restrictions on Media)

42. **Literal eq. (7.11) fails for dependent random constraint types (Definition 7.10, p. 64):**
    - Equation (7.11) writes $\mathbb{E}\bigl[h \prod_i g(\alpha_i(\eta), V_i(\eta), \eta)\bigr] \le \mathbb{E}[h]\,\mathbb{E}\bigl[\prod_i b(\alpha_i(\eta))\bigr]$, which fails even for an i.i.d. uniform $\mathrm{PCA}(P, 1, 1)$ on $\mathrm{Fin}\,3$ when a later stopping-time type $\alpha_2$ depends on an earlier indicator $g_1$ (e.g., $\alpha_2 = \delta$ if $g_1 = 1$, else $\omega$): $\mathrm{LHS} = \mathbb{E}[g_1^2] = 1/3 > 1/6 = (1/2)(1/3) = \mathrm{RHS}$ (`counterexample_eq_7_11` in `Gacs/Sec07_Media.lean`).
    - **Fix:** Replace the literal right-hand side by the branching-tree ratio/supermartingale condition `IsStrongTrajectory` (`ConstraintTree`, where $\mathbb{E}[h \prod_i (g_i / c_i)] \le \mathbb{E}[h]$ over deterministic upper bounds $b(\alpha_i) \le c_i$, including bail-out to $\omega$), which is provably satisfied by every $\mathrm{PCA}(P, B, T)$ and $\mathrm{CCA}(R, B)$ (`proposition_7_11`, `proposition_7_12_pca`, `proposition_7_12_cca`) and preserved under canonical simulations (`theorem_7_2`).

43. **Pair-count and inequality typos in Example 7.14 (pp. 68–69):**
    - Example 7.14 writes $N = 6 Q_1^2 U_1$ for the number of unordered pairs in $[x - B_2, x + 2B_2) \times (t - 2T_2, t]$ and then writes $b_2(\alpha_2) = 3 Q_1 U_1 \varepsilon^2 > N \varepsilon^2 = \sum_{i=1}^N \prod_{j=1}^2 g_1(\alpha_1, W_{i,j})$.
    - The box contains $3 Q_1 \cdot 2 U_1 = 6 Q_1 U_1$ fine points, so the exact pair count is $N = \binom{6 Q_1 U_1}{2} = 3 Q_1 U_1 (6 Q_1 U_1 - 1)$ (`ex714PairCount_eq`), and $b_2(\alpha_2)$ must be $\min(1, N\varepsilon^2)$ (and the sum prints $g_1$ instead of $b_1$, while p. 68 prints $(nB_1, nT_1)$ instead of $(mB_2, nT_2)$).

44. **Rate scaling, `K'`, and initial phase in Theorem 7.3 (pp. 72–74):**
    - Theorem 7.3 sets total transition rate $\sum_{s'} R_n(s', r) = 3n$, giving mean dwell period $3n / (3n) = 1$, which sits on the upper boundary $T^\bullet = 1$ (so condition (b) would fail with probability $\to 1/2$ as $n \to \infty$!). Scaling the rate to $3n / T_{\mathrm{mid}}$ with $T_{\mathrm{mid}} = (T_\bullet + 1)/2 \in (T_\bullet, 1)$ centers the mean dwell period strictly inside $(T_\bullet, 1)$, making Chebyshev bounds (Prop. 7.17) decay as $O(1/n)$ (`theorem_7_3_perturbed`, `theorem_7_3`).
    - On p. 74, condition (d) defines $K'(r) = S \setminus \{r_0\}$ and $K''(r)$ as elements with phase $0$, which gives $R(K'', r) / R(K', r) \approx 1/2$ only when $i = 3n - 1$ (and $= 0$ for $i \ne 3n - 1$); the intended conditioning set is $K'(r) = \{s' : \pi(s') \ne \pi(r_0)\}$ (switches of $\pi(\eta)$). Also, for the first dwell period $(0, \sigma_1]$ to consist of $3n$ phases, initial states must start at phase $i = 0$ (or `Prim-var` conditions apply from the first switch onward).

45. **Minor Section 7 typos (pp. 63–72):**
    - Propositions 7.11–7.12 (p. 64) print $\mathrm{PCA}(B, B, T)$ for $\mathrm{PCA}(P, B, T)$; Theorem 7.3 (p. 73) prints $R(K(r), r)$ for $R_n(K(r), r)$ and $\varepsilon'|S|$ for $\varepsilon'|S'|$.

---

## Formalization Notes (Section 6.2 — `Sec06_GacsReif.lean`)

46. **Cylinder measurability requirement in `Sec06.Random3DHistory` (Proposition 6.15 formalization note):**
    - In `Gacs/Sec06_FiniteSpace.lean`, `Random3DHistory` omitted cylinder measurability of `H.η` with respect to `H.mΩ` (unlike Definition 2.9 of the manuscript, where random histories are measurable maps). Without measurability, outer-measure subadditivity allows non-measurable partitions to violate literal `Sec06.Proposition_6_15_Stmt` already at $t = 2$ on a finite $2Mr$-element space (`not_proposition_6_15_stmt` in `Gacs/Sec06_GacsReif.lean`).
    - **Fix:** Under the standard measurability hypothesis `IsMeasurable3DHistory H` (`∀ w t s, MeasurableSet { ω | H.η ω w t = s }`, matching Definition 2.9), `proposition_6_15_measurable` proves `Proposition_6_15_Measurable_Stmt` via Gács's polar-functional explanation-tree method with explicit universal constants $\varepsilon_0 = 1 / (10 \cdot 48^{16})$, $c_1 = 4000$, $d_1 = 12$.

---

## Section 20 (The Simulated Medium is Robust)

47. **Factor-of-4 overshoot in Lemma 20.2(b) upper dwell bound (p. 197) vs. eq. (11.5) / Lemma 11.7(a):**
    - Lemma 20.2, part 4 (p. 197) invokes Lemma 16.4(c) / Corollary 16.5 to bound the big-cell dwell period $\sigma_2 - \sigma_1$ from above by $T^{\bullet*} = T^\bullet(p_1 U + RQ)$ (eq. (11.5)). However, Lemma 16.4(c) / Corollary 16.5 have a factor of $4$ in the denominator (`(t₁ - t₀)/(4 p₁ T^•)`), which yields only $\sigma_2 - \sigma_1 \le 4(U + 8Q) p_1 T^\bullet$ (`lemma_20_2_part4_paper_route` in `Gacs/Sec20_RobustSimulation.lean`).
    - Machine-verified (`erratum_20_2_part4_factor4`, `erratum_11_7_Thi_succ_unreachable`): because $RQ \le U < 3 p_1 U$, $4(U + 8Q) p_1 T^\bullet > T^{\bullet*}$ strictly for every `ProgramConfig`, so Lemma 16.4(c) / Corollary 16.5 cannot reach Condition 10.16(b)'s upper bound or Lemma 11.7(a)'s $T^{\bullet,k+1}$.
    - **Fix:** A sharp (factor-1) progress lower bound closes the upper bound (`lemma_20_2_part4_repaired` in `Gacs/Sec20_RobustSimulation.lean`), now proved directly from `Algorithm 13.3 (March)` / `SameWorkPeriod` max-plus dynamics in `Gacs/Sec16_SharpProgress.lean` (`sharp_march_static_reach`, `sharp_march_dynamic_reach`, `sharp_lemma_16_4_c`, `sharp_lemma_20_2_part4_dwell_ub`, `sharp_lemma_11_7_dwell_ub_level`), closing `σ₂ - σ₁ ≤ T^{•, k+1}` verbatim for `R ≥ 960` while preserving `λ < 2`.

48. **Healing wake $4\tau_2$ in eq. (20.1) is strictly shorter than $\mathrm{heal\text{-}t}$ (p. 198):**
    - Equation (20.1) defines the healing wake height as $4\tau_2$, which is used to cover Lemma 17.2's healing horizon $\mathrm{heal\text{-}t}$ plus the island height $\mathrm{island\text{-}size}\cdot T^\bullet$.
    - Machine-verified counterexample (`erratum_20_1_healing_wake_short` in `Gacs/Sec20_RobustSimulation.lean`): at $\Delta = 5, \lambda = 1$ ($p_0 = 5, p_1 = 20, p_2 = 110, \tau_2 = 111 T^\bullet$), $4\tau_2 = 444 T^\bullet < 456 T^\bullet = \mathrm{heal\text{-}t}$ even before adding the island height.
    - **Fix:** Enlarging the wake height to $5\tau_2$ gives $\mathrm{heal\text{-}t} + \mathrm{island\text{-}size}\cdot T^\bullet \le 5\tau_2$ unconditionally for every `ProgramConfig` (`healing_wake_repaired`).

49. **`Wait ← p₁` $(p_1 + 1)$-step countdown cycle exceeds $T^{\bullet*}$ (Section 12.3, eqs. (12.2) & (12.4), pp. 116 & 119):**
    - Section 12.3 writes `if Wait_r = 0 then Wait_r ← p else if Wait_r ≥ p then r else Wait_r ← Wait_r - 1` with $\tau_i = (p_i + 1)T^\bullet$ (eq. (12.4)), giving a $(p_1 + 1)$-step cycle per `Age` increment, whereas eq. (12.2) sets $U'_k = p_1 U_k$.
    - Machine-verified (`erratum_wait_reset_p1_exceeds_ThiStar` in `Gacs/Sec16_SharpProgress.lean`): for every `ProgramConfig` and every $T^\bullet > 0$, $R Q < U$, so even a single unblocked cell running at dwell period $T^\bullet$ takes $(p_1 + 1) U T^\bullet > T^\bullet (p_1 U + R Q) = T^{\bullet*}$.
    - **Fix:** An exact $p_1$-step ready-latch countdown (`Wait ∈ {0, ..., p₁ - 1}`, matching eq. (12.2) $U' = p_1 U$) is mathematically necessary and suffices for the factor-1 max-plus bound (`march_local_step_of_switches`).

50. **Condition 14.16(a) killing clause vs. §19.4 `Finish` outer-germ trimming (pp. 142 & 192):**
    - Condition 14.16(a) (`Sec14.SatisfiesCond14_16.kill_rule`) states that `Finish` kills a live cell only when `Doomed = true`, whereas Algorithm 19.12 (`Finish`, §19.4, `Sec19.finishRule19`) also kills outer `Germ` cells (`kind = .germ ∧ ¬ IsInnerAddr Q addr`) at `Age = U - 1`.
    - Reconciled cleanly in `Gacs/ColonyProgram.lean`: `colonyRule_kill_full` proves the exact complete killing characterization (including outer-germ trimming at `Finish`), and `colonyProgram_satisfies_cond14_16` proves verbatim `Sec14.SatisfiesCond14_16` on all non-outer-germ cells.

---

## Section 21.3–21.4 & Section 3 (Self-Organization and Headline Theorems)

51. **Exponent mismatch in Lemma 21.14 eq. (21.23) fails at $k = 2, 3$ (p. 217, line 9726):**
    - Line 9726 writes $(C_1 Q_k \sigma_k)^2 = C_1^2 R^{2k+2} e^{-2 R k^2} < \theta_k / 2$, substituting $e^{-R k^2}$ for $\sigma_k$ instead of eq. (21.20)'s $\sigma_k = 2 \theta_{k-1} = 2 e^{-R (k-1)^2}$.
    - Machine-verified (`erratum_21_14_sigma_sq_gt_theta_k2`, `erratum_21_14_sigma_sq_gt_theta_k3` in `Gacs/Sec21_SelfOrganization.lean`): at $k = 2$ and $k = 3$, $2(k-1)^2 < k^2$, so $(C_1 Q_k \sigma_k)^2 > \theta_k / 2$ for EVERY $R > 0$, $C_1 \ge 1$, $Q_k \ge 1$.
    - **Fix:** Shifting to $\tilde{\theta}_k = e^{-R(k+2)^2}$ and $\tilde{\sigma}_{k+1} = 2\tilde{\theta}_k$ (`thetaShift`, `sigmaShift`) preserves the quadratic exponent growth and closes eq. (21.23) uniformly for all $k \ge 1$ (`eq_21_23_sum_le_sigma_star`).

52. **Universal-`N` finite-space Theorems 3.1 & 3.3 fail at $N = 2$ (pp. 20–22 vs. p. 219, lines 9893 & 9915–9921):**
    - The statements of finite-space Theorems 3.1 & 3.3 quantify over all finite ring sizes $N \ne 0$ without a threshold $N \ge N_0$ (even though the proof on p. 219 line 9893 explicitly assumes "for large $n, N$").
    - Machine-verified disproof (`erratum_theorem_3_3_fin_false_at_N2` in `Gacs/Sec21_SelfOrganization.lean`): at $N = 2$, $\mathrm{Alph} = \mathrm{Bool}$, $h_0(2, c) = h_{0,\mathrm{paper}}(2, c) = c > 1$, yet an explicit geometric single-fault coupling on $\Omega = \mathrm{Fin}(T+1)$ (with faithful `IsPerturbedCAFinTrajectory`) couples $\psi^*(\mathrm{false}, \mathrm{false})$ and $\psi^*(\mathrm{true}, \mathrm{true})$ into the same mixed state on $\mathbb{Z}_2$, forcing error probability $\ge 1/2$ at $t = \lceil 1/\varepsilon \rceil$ while $C\varepsilon + t\varepsilon^c \to 0$.
    - In addition, on finite rings $\mathbb{Z}_N$ starting from a homogeneous initial state, Theorem 3.1 carries a time-independent self-organization failure term $\mathbb{P}(\neg B) \le Q_K \sigma_K \le N^{-c_1}$ (p. 219 line 9915), which is dropped from the final displayed bound on line 9921.
    - **Fix:** Repaired large-$N$ statements `Theorem_3_1_FinStmtLarge`, `Theorem_3_3_FinStmtLarge`, and `Theorem_6_1_FinStmtLarge` quantify over $N = 0 \lor N_0 \le N$ (and include the $N^{-c_1}$ term for $N \ne 0$ in Theorem 3.1), while reproducing infinite-space `Theorem_3_1_InfStmt`, `Theorem_3_3_InfStmt`, and `Theorem_3_4_Stmt` verbatim at $N = 0$.

53. **Minor typos in Sections 21.3–21.4 (pp. 216–224):**
    - Lemma 21.14 (p. 216–217): statement writes $(C_1 Q \sigma)^2$ while proof derives $(3 C_1 Q)^2 \sigma^2$ (`lemma_21_14_self_organization` proves the stronger $(3 C_1 Q)^2$ bound).
    - Proof of Theorem 7.6 (pp. 221–223): Part 4 writes $(2 C_1 + 7)\theta_l$ for $(4 C_1 + 9)\theta_l$; Part 5 writes $(2 C_1 + 3)\theta_k$ for $(4 C_1 + 5)\theta_k$; typos $J_l \to J_1$ (line 9972), $[n_l - a_k, \dots) \to [n_l + a_k, \dots)$ (line 9974), $A_{l,2} \to A_{i,2}$ (line 10055), and $\eta^{l+1}$ at $v_{l+1} \to \eta^k$ at $v_k$ (line 10079).

---

## Section 11 / Section 20 Parameter Alignment

54. **`(1 + w_k)^2` factor in Lemma 10.5 damage-squaring vs. eq. (11.8) (`Sec20_FullLemma11_7.lean`):**
    - Equation (11.5) gives $T^{\bullet,k+1}/T^{\bullet,k} = U'_k(1 + w_k) > U'_k$ with $w_k = R Q_k / U'_k \le 1/R$, whereas eq. (11.8) writes $\varepsilon_{k+1} = c_{\mathrm{Dam}}(Q_k U'_k \varepsilon_k)^2$ without the $(1 + w_k)^2$ factor from Lemma 10.5.
    - **Fix:** Taking $p.c_{\mathrm{Dam}} \ge (1 + 1/R)^2 \cdot c_{\mathrm{Dam}}^{\mathrm{Lem\,10.5}}$ (e.g., $p.c_{\mathrm{Dam}} \ge 2\,c_{\mathrm{Dam}}^{\mathrm{Lem\,10.5}}$ for all $R \ge 3$) absorbs $(1 + w_k)^2$ cleanly into the constant `p.cDam` (`level_restoration_eps_bound`, `cDam_cond_of_two_mul` in `Gacs/Sec20_FullLemma11_7.lean`).

---

## Section 9 (Some Simulations — `Sec09/*`)

55. **Light-cone impossibility of literal Definition 9.2 time bound $d\cdot t$ (pp. 80–81, lines 3771–3787):**
    - Definition 9.2 requires $\mathrm{Tr}(X; s, t) = \mathrm{Tr}_0(\mathrm{prog} \sqcup X; c\cdot s, d\cdot t)$ for all strings $X$ and positive integers $s, t$ whenever the LHS is defined, without adding $+ s$ (or assuming $s \le t$).
    - Machine-verified disproof (`erratum_9_1_light_cone` in `Gacs/Sec09/ComputingMedium.lean`): for any finite-alphabet radius-1 computing medium `Univ`, at $t = 1$ and $s = \max(|p_A|, |p_B|) + 2\max(d_A, d_B) + 5$, interior site $x = P + d + 2$ lies strictly outside the light cone of `prog` (`evolve_light_cone`), so `Univ` cannot distinguish `copyMedium` from `flipMedium` on $X = 0^{s-1}$.
    - **Fix:** Repair the simulation time bound to $d(s + t)$ (`EfficientlyUniversal`, matching $O(t)$ whenever $s \le t$), proved constructively by `theorem_9_1 : EfficientlyUniversal Univ.univMedium` in `Gacs/Sec09/Univ/Theorem91.lean`.

56. **Sign/branch bug in eq. (9.4) traps inter-colony receiving mail (p. 92, lines 4188–4196):**
    - Equation (9.4) defines for $|k| = 1$: if $\mathrm{Edge}_{-kd}(x) = 0$ then $j = -kd, d' = d$; else if $\mathrm{Edge}_{kd}(x) > 0$ then $j = kd, d' = -d$.
    - Machine-verified counterexample (`erratum_9_4_mail_trapped` in `Gacs/Sec09/Mail.lean`): for any $Q \ge 3$ and two adjacent aligned $Q$-colonies $A, B$ on receiving track $(k = +1, d = -1)$, $-kd = +1$, so at the left endcell $Q$ of colony $B$ ($\mathrm{Edge}_{-1} = 1, \mathrm{Edge}_{+1} = 0$), the first branch $\mathrm{Edge}_{+1} = 0$ fires and reads from $j = +1$ (cell $Q + 1$) instead of crossing from cell $Q - 1$ of colony $A$, and cell $Q + 1$ also reads from $j = +1$. Thus incoming mail on $(+1, -1)$ moves leftward and never propagates from $A$ across $B$.
    - **Fix:** For $|k| = 1$, always read from $j = -k$, staying on $(k, d)$ when $\mathrm{Edge}_{-k} = 0$ and crossing from $(k, +1)$ when $\mathrm{Edge}_{-k} = 1$ and $d = -1$ (`peerRepaired`), yielding exact inter-colony delivery (`moveMail_pos_recv`, `moveMail_neg_recv`, `copy_neighbors_correct`).

---

## Lemma 11.7 Audit Errata (`AUDIT_Lemma_11_7.md`, Sections 4, 10, 11, 12, 19)

57. **Definition 10.3 `damageMap` (future island-removal) contradicts Definition 4.24 non-anticipating `IsAdapted` (pp. 37–38 & 97–98, lines 1665–1672 & 4421–4459):**
    - Definition 10.2 defines $\mathrm{Damage}(\eta) = \{(x, t) : \eta(x, t) \in \mathrm{Bad}\}$, and Definition 10.3 defines $\mathrm{Damage}(\eta^*)$ of $\eta^* = \Phi^*(\eta)$ by removing all islands of $\mathrm{Damage}(\eta)$, where $A \subseteq \mathrm{Damage}(\eta)$ is an island iff covered by a translate of $\beta V$ and separated from the rest of $\mathrm{Damage}(\eta)$ by at least $\gamma V^*$ ($\gamma = 5, \beta = 2\gamma + 5 = 15$). Whether a damage point at time $t$ belongs to an island therefore depends on damage occurring up to $\gamma T^{\bullet*}$ (plus $\beta T^\bullet$) *after* $t$.
    - Meanwhile, Definition 4.24 requires simulations to be non-anticipating ($\eta^*(\cdot, t)$ measurable in $\mathcal{A}_t$, depending only on a past window $I \times (u, 0]$; note line 1669 also prints $u \ge 0$ instead of $u \le 0$) and asserts "All our simulations will be local, unless stated otherwise."
    - For any non-degenerate noise process in which distinct futures can follow the same past, $\Phi^*(\eta)(x, t) \in \mathrm{Bad}^*$ cannot be $\mathcal{A}_t$-measurable.
    - **Fix:** Allow bounded look-ahead $L \approx (\gamma + \beta) T^{\bullet*}$ in adaptedness (`IsAdaptedWithLookahead`) and widen Lemma 10.5's restoration-window margins to absorb $L$ (or use a causal bad-marking).

58. **Equation (11.9)'s $U'_k = R Q_k / w_k$ contradicts equations (12.2)–(12.3) & Definition 19.2's $U'_k = p_1 U_k$ (pp. 109, 116–117, 185, lines 5001–5008, 5308–5325, 8104–8112):**
    - Equation (11.9) defines $w_k = 1/(R k^2)$ and $U'_k = R Q_k / w_k = R^2 k^2 Q_k$.
    - Equations (12.2)–(12.3) define $U'_k = p_1 U_k$ with $U_k = \mathrm{grow\text{-}end} + 4 Q_k > \mathrm{grow\text{-}start} = (2K + 1) R P^* Q_k$, where $p_1 = 4\lambda p_0 = 20\lambda^2$ (eq. (12.7)) and Definition 19.2 sets $P^* = 1/w_{k+1} = R (k + 1)^2$.
    - Consequently $p_1 U_k \ge 20\lambda^2 (2K + 1) R^2 (k + 1)^2 Q_k > 40 K \lambda^2 \cdot R^2 k^2 Q_k$, exceeding eq. (11.9)'s $U'_k$ by a factor $> 40 K \lambda^2 \ge 320$ (for $K \ge 8, \lambda \ge 1$). Thus eq. (11.9) and eqs. (12.2)–(12.3) cannot simultaneously hold.
    - **Fix:** Redefine $U'_k := p_1 U_k$ (polynomially larger by a constant factor $O(K\lambda^2)$ and $(k+1)^2$) and re-verify Lemma 11.6 (`(11.10)–(11.17)`, $\lambda < 2$, $\sum \varepsilon''_{k+1} < 1/R^2$), sharp dwell bounds, and Section 9 budgets.
