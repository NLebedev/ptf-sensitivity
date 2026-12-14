# Verification record

The local runs were performed on 14 December 2026. They concern the exact theorem in this repository. They do not certify originality, acceptance by a journal or an official leaderboard entry.

## Two builds and a control

[check.py](check.py) checks the pinned statement, dependencies and exact fraction. In the controlled build it replaces the embedded benchmark definitions with an import of [VerifierStatement.lean](VerifierStatement.lean). It compiles the project’s literal restatement and both literal conclusions. An attempted substitution of the coefficient one must be rejected by the type checker.

A second build uses [Submission.lean](Submission.lean) unchanged. The checker audits the axiom lists of 28 declarations, including `Race.bound`. The reported dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. Lean’s checker replays the newly compiled declarations against its imported dependencies. These builds trust the imported Mathlib cache and compiler. Review the source hashes and local results in [receipt.json](receipt.json).

## Exact challenge comparison

The [verifier](https://github.com/bigospeedrun/verifier) issue parser generated the rational challenge from the trusted statement, matching the same positive integer parameters, threshold at zero, polynomial degree and uniform average as the solution. The trusted challenge is a theorem template. The submitted proof contains the proof of that statement. Comparator compared the two exported declarations and their dependencies. The default Lean kernel and Nanoda accepted the submitted proof.

[comparison.json](comparison.json) records the exact challenge and solution hashes, nine dependency revisions and tool pins. The local run used macOS, source checkouts of the pinned tools and Comparator’s documented non-Linux development mode. It did not reproduce the official Linux runner or its isolation, GitHub retrieval and resource limits. Official results are determined by the board.

## Exact rounding

With $C=5/\sqrt{2\pi}$, the bounding fractions in the arithmetic check are

```text
1099646815791560702693725128689645941180/551281160114214688240754134456021129191 < C
9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 > C
```

Their cross determinant equals one. A rational strictly between them must have numerator at least the sum of the two numerators, which exceeds the 40-digit limit. The script encloses $\pi$ by alternating sums in Machin’s formula, then compares squared rational quantities. Lean separately proves the upper direction with nested radical inequalities. Minimality under the digit limit is established by the supplied arithmetic argument, outside the scope of `Race.bound`.
