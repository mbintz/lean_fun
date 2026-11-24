import Gacs.Sec09.ComputingMedium
import Gacs.Sec09.TapeMachine
import Gacs.Sec09.RuleSyntax
import Gacs.Sec09.Mail
import Gacs.Sec09.BasicSim
import Gacs.Sec09.Univ.Defs
import Gacs.Sec09.Univ.Stage1
import Gacs.Sec09.Univ.Stage2
import Gacs.Sec09.Univ.Stage3
import Gacs.Sec09.Univ.Stage3B_Invariant
import Gacs.Sec09.Univ.Stage3B_IdleEnter
import Gacs.Sec09.Univ.Stage3B_ActiveP1
import Gacs.Sec09.Univ.Stage3B_ActiveP2
import Gacs.Sec09.Univ.Stage4
import Gacs.Sec09.Univ.Theorem91
import Gacs.Sec09.Interp.Arith
import Gacs.Sec09.Interp.Engines
import Gacs.Sec09.Interp.EngineExactness
import Gacs.Sec09.Interp.MacroCA

/-!
# Section 9: Some simulations

Gács, *Reliable Cellular Automata with Self-Organization* (arXiv:math/0003117v2), §9, pp. 80–97.

Umbrella module. Section 9 is split into:

* `Gacs.Sec09.ComputingMedium`: standard computing media, the computation result
  `Tr(X; s, t)` (Definition 9.1), the radius-1 light cone, the erratum for Definition 9.2
  (`erratum_9_1_light_cone`), the repaired `EfficientlyUniversal` (time `d * (s + t)`), and
  Definition 9.3. Shared by both halves below.
* `Gacs.Sec09.TapeMachine`: generic 1D tape machines embedded as computing media.
* `Gacs.Sec09.RuleSyntax`: Remark 9.4 (Kleene fixpoint), rule-language syntax and semantics
  (Definitions 9.6–9.14) with `RuleStmt.desugar_equiv`, and Example 9.10 (`March_0`).
* `Gacs.Sec09.Mail`: mail tracks, colony edges, the erratum for eq. (9.4), `Move-mail`, `Copy`.
* `Gacs.Sec09.BasicSim`: Condition 9.20, the basic block simulation (Algorithms 9.3–9.7), and
  Theorem 9.3.
* `Gacs.Sec09.Univ.*`: the concrete universal medium `Univ.univMedium` (`Univ.Defs`), its
  verification in stages (`Univ.Stage1` … `Univ.Stage4`), and Theorem 9.1 (`Univ.Theorem91`).
* `Gacs.Sec09.Interp.*`: infrastructure for the Theorem 9.2 interpreter: linear-time CA
  arithmetic (`Interp.Arith`), generic CA engines (`Interp.Engines`, `Interp.EngineExactness`),
  and the `MacroCA` framework (`Interp.MacroCA`).

These files were split verbatim out of the former monolithic `Gacs/Sec09_RuleLanguage.lean`
and `Gacs/Sec09_RuleInterpreter.lean`. The two duplicated blocks of those files were merged:
`ComputingMedium` keeps the (identical) `Sec09_RuleLanguage` copy, and `RuleSyntax` keeps the
`Sec09_RuleInterpreter` copy of the rule language, which is a strict superset.

**Cross-module matchers.** Several proofs restate a `match` expression from a definition and then
`rw` with it. Inside one file Lean reuses the definition's auxiliary matcher constant for the
restated `match` (its matcher cache is per module), so plain `rw` worked. Across files the
restated `match` gets a fresh, definitionally equal matcher constant, and `rw` no longer finds
it. Two fixes are used, and every affected line is tagged with a comment mentioning
"cross-module matcher":

* where the restated `match` sits inside a larger rewritten term, `rw` became `erw`, which
  compares the two matchers by unfolding them;
* where the `match` is itself the head of the rewritten term (so even `erw` never compares the
  two), the fact is routed through a helper lemma stated in `Univ.Defs` next to `stepS3`, whose
  `match` therefore shares `stepS3`'s matcher: `Univ.clkRFilter_eq_none` and
  `Univ.evalW_isStep_cast`.

These are the only changes to proof text. Apart from that, `private` was dropped from the
declarations that a later file uses.

## Status

* Theorem 9.2 (Rule Language) is not yet stated or proved: the bytecode compiler,
  `ruleInterprMedium`, and `theorem_9_2` remain to be written on top of `Interp.MacroCA`.
* `theorem_9_3_sim` assumes (`hUniv_eval`) that `Univ` computes `Tr₂` within the exact Cpt-track
  layout, instead of deriving it from Theorems 9.1–9.2.
* `theorem_9_3_self_sim` is vacuous as stated: it assumes an equivalence between `BasicSimCell`
  (which contains `ℕ` via `MailPacket`) and a finite type.
-/
