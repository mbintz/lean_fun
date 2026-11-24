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
