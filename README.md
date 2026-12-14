# A coefficient below two for the average sensitivity of polynomial threshold functions

**Nikita Lebedev** · 14 December 2026

I directed this work. OpenAI Codex developed the reflected grading argument and generated the new Lean proofs, tests and manuscript. Claude Fable 5.2 reviewed an earlier draft. The [source history](CHANGES.md) distinguishes inherited material from the changes.

[Read the four-page paper](paper/threshold.pdf) · [Proof guide](PROOF.md) · [Lean source](Submission.lean) · [Local checks](CHECKS.md)

## Statement

For a real polynomial $p$ of total degree at most $d$ on the uniform sign cube, with $n,d\ge 1$ and $\operatorname{sgn}(0)=1$, put $B_n\sim\operatorname{Bin}(n,1/2)$. The average number of single-coordinate flips that change the sign satisfies

$$
\operatorname{AS}(\operatorname{sgn} p)
\le d\left(5\,\mathbb{E}|B_n-n/2|-\frac32\,\mathbf{1}_{n\ {\rm odd}}\right)
\le \frac{5}{\sqrt{2\pi}}\,d\sqrt n .
$$

The coefficient is approximately **1.9947114020**. It is five sixths of the earlier $6/\sqrt{2\pi}$ coefficient of [Niedbala Giraudin](https://hexagonmath.org/pdf/2611.00439v1), formalized by [Petersen](https://github.com/mvp593/math/tree/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b). The question of the best uniform coefficient remains open here.

The proof cuts off the weighted grading below $(n-d)/2$ and subtracts it from its reflection by a parity-twisted sign. A trace estimate retains a term in the edge count that would otherwise be discarded. For $1\le d\le n$, the paper also bounds the answer by $5/2$ times the average sensitivity of the classical symmetric example. The comparison to that example is an analytical argument in the paper.

## Formal result

The Lean project uses Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The single-file proof imports only Mathlib.

| Declaration | Scope |
|---|---|
| `GradingGap.polynomial_finite` | Finite binomial estimate including the odd correction |
| `GradingGap.polynomial_five` | Analytic uniform coefficient for all positive dimensions and degree caps |
| `GradingGap.pi_for_five` and `GradingGap.rational_bound` | The exact rational below is strictly above the analytic coefficient |
| `GradingGap.benchmark` and `Race.bound` | The parameterized [Big O Speedrun statement](https://github.com/bigospeedrun/verifier/blob/5e9e4183dd2b5fcb2d90edd74df8a59a69635992/challenges/average-sensitivity/VerifierStatement.lean) for $1\le d\le n$ |

Exact rational coefficient for the board

```text
9382566679625894988601727508489965298031/4703721385552194481955471263168955961494
```

[rounding.py](rounding.py) checks by exact arithmetic that this is the least rational above $5/\sqrt{2\pi}$ fitting the board’s 40-digit cap on each integer. This is a statement about how to encode a given bound. We make no claim of an optimal extremal theorem.

## Reproduction

Run in a fresh checkout with the pinned Lean toolchain and Python 3.10 or later. The first two commands obtain the pinned dependencies and their compiled cache if needed.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env python3 -B check.py --receipt fresh.json
python3 -B rounding.py
```

[receipt.json](receipt.json) records a local two-build audit. [comparison.json](comparison.json) records a separate development run of the verifier’s pinned Comparator with both Lean’s kernel and Nanoda. Neither constitutes an official board result or independent peer review. See [CHECKS.md](CHECKS.md) for the precise scope.

## Attribution

The construction draws on [OpenAI’s weighted grading](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf), the distance-two analysis of David Niedbala Giraudin and the Lean work of Max Petersen, OpenAI, Anchen0823 and prior contributors. Earlier coupling improvements are credited to Prathmesh Lagdive, Vaibhav Aglave and Suraj Damre. See [CHANGES.md](CHANGES.md), [NOTICE](NOTICE) and the [Apache 2.0 software license](LICENSE) for details.
