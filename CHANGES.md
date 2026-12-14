# Provenance and modifications

## Starting source

[Max Petersen, Submission.lean](https://github.com/mvp593/math/blob/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b/Submission.lean) at Git commit `55f332d62d249f4d39a25bc1ff1b1bef1b9c608b` is the starting source. The [corresponding verifier issue](https://github.com/bigospeedrun/verifier/issues/319) records the earlier bound. The comparison was checked on 14 December 2026.

The Git blob is `592c041f76077cb60cb97aafb34939964d97f793`. Its file SHA-256 is `454491cde8eeb1b6c62c99ccd15acd37c24677e9b0e1917569cf96303f514607`. The project’s [VERIFIED_README.md](https://github.com/mvp593/math/blob/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b/VERIFIED_README.md) at the same commit prints `0622c8b47b0a03832256ab33ed5effa70f996be725bc453648b8e6fc51e5b813`. We used the source identified by its Git blob and independently computed file digest. The other digest is recorded here for reproducibility. It was not used to identify the input.

The [upstream license](https://github.com/mvp593/math/blob/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b/LICENSE) and [notices](https://github.com/mvp593/math/blob/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b/NOTICE) accompany this version. The original copyright line and earlier source attribution are explicitly delimited in the main Lean file.

## Mathematics and inherited code

- [OpenAI](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf) introduced the weighted polynomial spaces, grading and coordinate commutator contraction used here. See in particular its Section 4.
- [Prathmesh Lagdive, Vaibhav Aglave and Suraj Damre](https://doi.org/10.5281/zenodo.23269472) improved earlier coupling estimates. The [reconstruction by Q. Chen](https://github.com/canghaimeng/openai-math-improvement/tree/main/problems/bound-127) also treats the previous binomial estimate.
- [David Niedbala Giraudin, Lemma 3](https://hexagonmath.org/pdf/2611.00439v1#page=2) supplies the distance-two counting method. That paper also analyzes the square of a coordinate commutator and the edge deficits for the earlier full grading.
- The proof file retains selected modules from Petersen’s formalization, including earlier work of OpenAI and Anchen0823. They supply the cube model, algebra of the weighted spaces, coordinate matrices, multilinearization, binomial and Wallis estimates and additional lemmas. The sequence of imported credits is retained in [NOTICE](NOTICE).

## Statement

[VerifierStatement.lean](VerifierStatement.lean) is identical to [the benchmark file](https://github.com/bigospeedrun/verifier/blob/5e9e4183dd2b5fcb2d90edd74df8a59a69635992/challenges/average-sensitivity/VerifierStatement.lean) at `5e9e4183dd2b5fcb2d90edd74df8a59a69635992` and to the profile retrieved on 14 December 2026. Its file SHA-256 is `7bdf2589dc16ce832a81f9e59de61e8c277ee51ac38a361705dfd1cd4fecc14b`. The adapter is credited to Anchen0823, who used OpenAI Codex. The standalone solution includes the statement body exactly and groups its imports at the top. The controlled build uses the separate file directly. [Literal.lean](Literal.lean) provides a second expression of the definitions written in the same project.

## Changes on 13–14 December 2026

The new argument starts at the heading “The negative part of the binomial grading” in [Submission.lean](Submission.lean). The namespace `GradingGap` constructs the reflected negative part, uses crossed integer cutoffs for its coordinate differences, bounds the corresponding trace by an alternating projection and counts sensitive edges. The extra distance-weighted estimate gives the coefficient five. Earlier wrappers and the unused earlier numerical certificates have been removed.

The new rational certificate uses Mathlib’s `pi_lower_bound` tactic, following the radical approach in the predecessor. Here the threshold is directly $25D^2/(2N^2)$ for the numerator $N$ and denominator $D$ of the submitted coefficient. The witness consists of 130 exact rational bounds. The endpoint `Race.bound` is newly derived. The [paper](paper/threshold.pdf), [rounding check](rounding.py), [audit script](check.py), literal restatement and supporting notes were produced as part of this project. Human direction and AI contributions are described in the [README](README.md).
