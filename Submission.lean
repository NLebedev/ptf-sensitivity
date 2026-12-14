/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Modified 13–14 December 2026 under the direction of Nikita Lebedev. New material was developed with OpenAI Codex.
Derived from mvp593/math at 55f332d62d249f4d39a25bc1ff1b1bef1b9c608b.
See CHANGES.md for the source map. The reflected grading argument in
namespace GradingGap, the coefficient-five proof, the rational certificate
and the final Race.bound are the modifications in this submission.
The first copyright line belongs to the upstream source.
License for the Lean code, including these changes: Apache-2.0.
-/
/- BEGIN QUOTED UPSTREAM ATTRIBUTION (mvp593/math, describing the earlier work)
The OAI construction and model are authored by OpenAI, openai/math commit
1581d4cbdd69a0faf34b2089614fe2a814316a6a, Apache-2.0, with the recorded
Lean 4.33.1 compatibility changes. The coupling refinement is credited to
Prathmesh Lagdive, Vaibhav Aglave and Suraj Damre, manuscript/code revision
5e9f26cf74935f08be20f9ac4deb57b291d707d8. The new proofs, integration,
constant extraction and target adapter are published by Anchen0823 under
Apache-2.0. See LICENSE and NOTICE in this repo.
END QUOTED UPSTREAM ATTRIBUTION
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.MonotoneConvergence

/- BEGIN FROZEN MODEL -/
namespace OAI

/-!
# Polynomial thresholds and average sensitivity

The Boolean cube encodes the sign cube `{−1,1}^n`:
`false` represents `−1` and `true` represents `1`. The public statement
quantifies directly over real multilinear polynomials and uses uniform counting
probability, the convention `sign(0) = 1`, and the exact constant `8`.

`GotsmanLinialStatement` is a proposition definition, not a proof of the bound.
-/

open scoped BigOperators

namespace LeanBlast.GotsmanLinial

/-- The sign cube `{−1,1}^n`, with Boolean coordinates encoding the signs. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Interpret a Boolean cube coordinate as the corresponding real sign. -/
def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

/-- Reverse one coordinate of a cube vertex. -/
def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

/-- The threshold convention assigns `1` at zero. -/
noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Vertices at which reversing coordinate `i` changes the function. -/
noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flip i x)

/-- Number of ordered sensitive edges, indexed by their initial vertex and direction. -/
noncomputable def sensitiveEdgeCount {n : ℕ} (f : Cube n → ℝ) : ℕ :=
  ∑ i : Fin n, (sensitiveVertices f i).card

/-- Sum of the uniform probabilities that a coordinate flip changes `f`. -/
noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

/-- Every exponent in every supported monomial is at most one. -/
def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

/-- Evaluate a real polynomial at the signs represented by a cube vertex. -/
noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

/-- The polynomial threshold function with the nonnegative-at-zero convention. -/
noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

/-- The average-sensitivity bound for positive dimension and degree at most the dimension. -/
def GotsmanLinialStatement : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ 8 * (d : ℝ) * Real.sqrt (n : ℝ)

end LeanBlast.GotsmanLinial

end OAI

/-!
Copyright (c) 2026 Anchen0823. All rights reserved.
Released under Apache 2.0 as described in LICENSE.
Prepared with assistance from OpenAI Codex.

Parameterized target for the Big O Speedrun average-sensitivity board.
The imported OpenAI model is frozen byte for byte; see README.md and NOTICE.
No estimate or proof of a bound is assumed here.
-/

namespace BigOSpeedrun.AverageSensitivity

open OAI.LeanBlast.GotsmanLinial

/-- A universal, attained coefficient on the uniform sign cube. The controller
must supply an exact nonnegative rational `C`; smaller values are better.
The polynomial is arbitrary, not assumed multilinear. -/
def Bound (C : ℚ) : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      averageSensitivity (polynomialThreshold p) ≤
        (C : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ)

end BigOSpeedrun.AverageSensitivity
/- END FROZEN MODEL -/


/- Begin source module OAI.Combinatorics.GotsmanLinial.Statement (OAI/Combinatorics/GotsmanLinial/Statement.lean). -/
namespace OAI

open scoped BigOperators

namespace LeanBlast.GotsmanLinial

@[simp] theorem flip_apply_same {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i x i = !(x i) := by
  simp [flip]

theorem flip_apply_ne {n : ℕ} (i : Fin n) (x : Cube n) (j : Fin n) (h : j ≠ i) :
    flip i x j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, h]

theorem flip_ne_self {n : ℕ} (i : Fin n) (x : Cube n) : flip i x ≠ x := by
  intro h
  have hi := congrFun h i
  cases hxi : x i <;> simp [flip, hxi] at hi

theorem flip_injective_direction {n : ℕ} (x : Cube n) :
    Function.Injective (fun i : Fin n => flip i x) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  cases hxi : x i <;> simp [flip, hij, hxi] at hi

theorem flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flip i) :=
  flip_flip i

theorem flip_bijective {n : ℕ} (i : Fin n) : Function.Bijective (flip i) :=
  (flip_involutive i).bijective

@[simp] theorem cubeCoord_flip_same {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord (flip i x) i = -cubeCoord x i := by
  cases hxi : x i <;> simp [cubeCoord, flip, hxi]

theorem cubeCoord_flip_ne {n : ℕ} (x : Cube n) (i j : Fin n) (h : j ≠ i) :
    cubeCoord (flip i x) j = cubeCoord x j := by
  simp [cubeCoord, flip, h]

theorem cubeCoord_cases {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

@[simp] theorem cubeCoord_sq {n : ℕ} (x : Cube n) (i : Fin n) :
    (cubeCoord x i) ^ 2 = 1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

@[simp] theorem thresholdSign_zero : thresholdSign 0 = 1 := by
  simp [thresholdSign]

theorem thresholdSign_eq_one_iff (t : ℝ) : thresholdSign t = 1 ↔ 0 ≤ t := by
  by_cases h : 0 ≤ t
  · simp [thresholdSign, h]
  · simp [thresholdSign, h, show (-1 : ℝ) ≠ 1 by norm_num]

theorem thresholdSign_eq_neg_one_iff (t : ℝ) : thresholdSign t = -1 ↔ t < 0 := by
  by_cases h : 0 ≤ t
  · simp [thresholdSign, h, not_lt.mpr h, show (1 : ℝ) ≠ -1 by norm_num]
  · simp [thresholdSign, h, lt_of_not_ge h]

theorem thresholdSign_cases (t : ℝ) : thresholdSign t = 1 ∨ thresholdSign t = -1 := by
  unfold thresholdSign
  split <;> simp

@[simp] theorem thresholdSign_sq (t : ℝ) : thresholdSign t ^ 2 = 1 := by
  rcases thresholdSign_cases t with h | h <;> simp [h]

@[simp] theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

/-- The Boolean encoding represents every sign vector exactly once. -/
noncomputable def cubeEquivSignVectors (n : ℕ) :
    Cube n ≃ {x : Fin n → ℝ // ∀ i, x i = 1 ∨ x i = -1} := by
  classical
  exact
    { toFun := fun x => ⟨cubeCoord x, cubeCoord_cases x⟩
      invFun := fun x i => decide (x.1 i = 1)
      left_inv := by
        intro x
        funext i
        cases hxi : x i <;> simp [cubeCoord, hxi, show (-1 : ℝ) ≠ 1 by norm_num]
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        rcases x.2 i with hxi | hxi <;>
          simp [cubeCoord, hxi, show (-1 : ℝ) ≠ 1 by norm_num] }

theorem averageSensitivity_eq_count {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f = (sensitiveEdgeCount f : ℝ) / (2 : ℝ) ^ n := by
  simp [averageSensitivity, sensitiveEdgeCount, Finset.sum_div]

theorem averageSensitivity_eq_uniform {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f =
      ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (Fintype.card (Cube n) : ℝ) := by
  simp [averageSensitivity]

end LeanBlast.GotsmanLinial

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.Statement. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.BinomialMoments (OAI/Combinatorics/GotsmanLinial/BinomialMoments.lean). -/
namespace OAI

/-!
Exact finite moments of the symmetric binomial weights. These identities provide
the grading multiplicities and the variance used in the finite coupling estimate.
No probabilistic assumptions or measures enter the statements.
-/

namespace LeanBlast.GotsmanLinial

open scoped BigOperators

/-- The normalizing denominator is positive, also when `n = 0`. -/
theorem binomialDenominator_pos (n : ℕ) : 0 < (2 : ℝ) ^ n :=
  pow_pos (by norm_num) n

theorem binomialDenominator_ne_zero (n : ℕ) : (2 : ℝ) ^ n ≠ 0 :=
  ne_of_gt (binomialDenominator_pos n)

/-- The real sum of one row of Pascal's triangle. -/
theorem sum_choose_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

/-- Pascal recursion for an arbitrary real function of the binomial index. -/
theorem sum_choose_succ (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k) +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) :=
  Finset.sum_choose_succ_mul (fun k _ => f k) n

/-- The first raw binomial moment, with a formula valid at `n = 0`. -/
theorem sum_choose_mul_index_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) =
      (n : ℝ) * (2 : ℝ) ^ n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_choose_succ]
      simp_rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [Finset.sum_add_distrib, ih, sum_choose_range]
      simp only [pow_succ]
      ring

/-- The second raw binomial moment, with a formula valid at `n = 0`. -/
theorem sum_choose_mul_index_sq_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ n / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_choose_succ]
      have hshift :
          (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) =
            (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) +
              2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) +
              ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      rw [hshift, ih, sum_choose_mul_index_range, sum_choose_range]
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      ring

/-- Exact centered second moment before dividing by `2^n`. -/
theorem sum_choose_centered_sq_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) / 2) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  calc
    _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) -
          (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) +
          ((n : ℝ) ^ 2 / 4) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = _ := by
        rw [sum_choose_mul_index_sq_range, sum_choose_mul_index_range, sum_choose_range]
        ring

/-- The same total mass on the grading-index type. -/
theorem sum_choose (n : ℕ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ)) = (2 : ℝ) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ))]
  exact sum_choose_range n

theorem sum_choose_mul_index (n : ℕ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ) * (k.val : ℝ)) =
      (n : ℝ) * (2 : ℝ) ^ n / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * (k : ℝ))]
  exact sum_choose_mul_index_range n

theorem sum_choose_mul_index_sq (n : ℕ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ) * (k.val : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ n / 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * (k : ℝ) ^ 2)]
  exact sum_choose_mul_index_sq_range n

theorem sum_choose_centered_sq (n : ℕ) :
    (∑ k : Fin (n + 1),
      (n.choose k.val : ℝ) * ((k.val : ℝ) - (n : ℝ) / 2) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) / 2) ^ 2)]
  exact sum_choose_centered_sq_range n

/-- The symmetric binomial probability weights, presented as a finite real function. -/
noncomputable def binomialWeight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (n.choose k.val : ℝ) / (2 : ℝ) ^ n

theorem binomialWeight_nonneg (n : ℕ) (k : Fin (n + 1)) :
    0 ≤ binomialWeight n k :=
  div_nonneg (Nat.cast_nonneg _) (le_of_lt (binomialDenominator_pos n))

theorem sum_binomialWeight (n : ℕ) : (∑ k : Fin (n + 1), binomialWeight n k) = 1 := by
  unfold binomialWeight
  rw [← Finset.sum_div, sum_choose, div_self (binomialDenominator_ne_zero n)]

theorem binomialWeight_mean (n : ℕ) :
    (∑ k : Fin (n + 1), binomialWeight n k * (k.val : ℝ)) = (n : ℝ) / 2 := by
  unfold binomialWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_choose_mul_index]
  field_simp [binomialDenominator_ne_zero n]

theorem binomialWeight_variance (n : ℕ) :
    (∑ k : Fin (n + 1), binomialWeight n k * ((k.val : ℝ) - (n : ℝ) / 2) ^ 2) =
      (n : ℝ) / 4 := by
  unfold binomialWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_choose_centered_sq]
  field_simp [binomialDenominator_ne_zero n]

/-- The binomial coefficients are invariant under reflection about `n/2`. -/
theorem choose_reflect (n : ℕ) (k : Fin (n + 1)) :
    n.choose (n - k.val) = n.choose k.val :=
  Nat.choose_symm (Nat.le_of_lt_succ k.isLt)

theorem choose_rev (n : ℕ) (k : Fin (n + 1)) :
    n.choose k.rev.val = n.choose k.val := by
  simpa only [Fin.val_rev, Nat.add_sub_add_right] using choose_reflect n k

theorem binomialWeight_rev (n : ℕ) (k : Fin (n + 1)) :
    binomialWeight n k.rev = binomialWeight n k := by
  simp only [binomialWeight, choose_rev]

theorem index_rev_real (n : ℕ) (k : Fin (n + 1)) :
    (k.rev.val : ℝ) = (n : ℝ) - (k.val : ℝ) := by
  rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]

/-- Reflecting a binomial index preserves every real finite expectation. -/
theorem binomialWeight_reflect (n : ℕ) (φ : ℝ → ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k * φ ((n : ℝ) - (k.val : ℝ))) =
      ∑ k : Fin (n + 1), binomialWeight n k * φ (k.val : ℝ) := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n + 1))
    (fun k : Fin (n + 1) => binomialWeight n k * φ (k.val : ℝ))
  change (∑ k : Fin (n + 1), binomialWeight n k.rev * φ (k.rev.val : ℝ)) = _ at h
  simpa only [binomialWeight_rev, index_rev_real] using h

/-- Standard deviation corresponding to the preceding finite variance identity. -/
theorem binomialSigma_sq (n : ℕ) : (Real.sqrt (n : ℝ) / 2) ^ 2 = (n : ℝ) / 4 := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  norm_num

theorem binomialSigma_nonneg (n : ℕ) : 0 ≤ Real.sqrt (n : ℝ) / 2 :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

end LeanBlast.GotsmanLinial

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.BinomialMoments. -/
/- Begin source module OAI.Combinatorics.GotsmanLinial.HilbertSchmidt (OAI/Combinatorics/GotsmanLinial/HilbertSchmidt.lean). -/
namespace OAI

open scoped BigOperators ComplexConjugate

namespace LeanBlast.GotsmanLinial

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Hilbert--Schmidt norm squared for the counting inner product.
This explicit entry sum does not use any norm instance on matrices. -/
noncomputable def hsNormSq (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem hsNormSq_nonneg (A : Matrix ι κ ℂ) : 0 ≤ hsNormSq A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

@[simp] theorem hsNormSq_zero : hsNormSq (0 : Matrix ι κ ℂ) = 0 := by
  simp [hsNormSq]

theorem hsNormSq_smul (c : ℂ) (A : Matrix ι κ ℂ) :
    hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  simp [hsNormSq, mul_pow, Finset.mul_sum]

theorem hsNormSq_real_smul (c : ℝ) (A : Matrix ι κ ℂ) :
    hsNormSq ((c : ℂ) • A) = c ^ 2 * hsNormSq A := by
  rw [hsNormSq_smul]
  simp

@[simp] theorem hsNormSq_conjTranspose (A : Matrix ι κ ℂ) :
    hsNormSq A.conjTranspose = hsNormSq A := by
  simp only [hsNormSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem ofReal_sq_norm (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem ofReal_fintype_sum (f : ι → ℝ) :
    (↑(∑ i, f i) : ℂ) = ∑ i, (f i : ℂ) :=
  map_sum Complex.ofRealHom f Finset.univ

omit [Fintype κ] in
theorem ofReal_sum_sq_norm_column (A : Matrix ι κ ℂ) (j : κ) :
    (↑(∑ i, ‖A i j‖ ^ 2) : ℂ) = (A.conjTranspose * A) j j := by
  rw [ofReal_fintype_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => ofReal_sq_norm _

theorem ofReal_hsNormSq (A : Matrix ι κ ℂ) :
    (hsNormSq A : ℂ) = Matrix.trace (A.conjTranspose * A) := by
  rw [hsNormSq, Finset.sum_comm]
  rw [ofReal_fintype_sum]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun j _ => ofReal_sum_sq_norm_column A j

theorem hsNormSq_eq_re_trace (A : Matrix ι κ ℂ) :
    hsNormSq A = (Matrix.trace (A.conjTranspose * A)).re := by
  exact congrArg Complex.re (ofReal_hsNormSq A)

theorem hsNormSq_eq_sum_columns (A : Matrix ι κ ℂ) :
    hsNormSq A = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
  exact Finset.sum_comm

omit [Fintype κ] in
theorem sum_sq_norm_column_eq_re (A : Matrix ι κ ℂ) (j : κ) :
    ∑ i, ‖A i j‖ ^ 2 = ((A.conjTranspose * A) j j).re := by
  exact congrArg Complex.re (ofReal_sum_sq_norm_column A j)

theorem hsNormSq_mul_left_of_unitary [DecidableEq ι]
    (U : Matrix ι ι ℂ) (A : Matrix ι κ ℂ) (hU : U.conjTranspose * U = 1) :
    hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_re_trace, hsNormSq_eq_re_trace]
  congr 2
  calc
    (U * A).conjTranspose * (U * A) = A.conjTranspose *
        (U.conjTranspose * U) * A := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A.conjTranspose * A := by rw [hU, Matrix.mul_one]

theorem hsNormSq_mul_right_of_unitary [DecidableEq κ]
    (A : Matrix ι κ ℂ) (U : Matrix κ κ ℂ) (hU : U * U.conjTranspose = 1) :
    hsNormSq (A * U) = hsNormSq A := by
  rw [← hsNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul]
  rw [hsNormSq_mul_left_of_unitary U.conjTranspose A.conjTranspose]
  · exact hsNormSq_conjTranspose A
  · simpa using hU

@[simp] theorem hsNormSq_diagonal [DecidableEq ι] (d : ι → ℂ) :
    hsNormSq (Matrix.diagonal d) = ∑ i, ‖d i‖ ^ 2 := by
  simp [hsNormSq, Matrix.diagonal_apply, apply_ite]

@[simp] theorem hsNormSq_one [DecidableEq ι] :
    hsNormSq (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  rw [hsNormSq_eq_re_trace]
  simp

theorem hsNormSq_of_unitary [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U.conjTranspose * U = 1) : hsNormSq U = Fintype.card ι := by
  rw [hsNormSq_eq_re_trace, hU]
  simp

theorem hsNormSq_diagonal_of_norm_one [DecidableEq ι] (d : ι → ℂ)
    (hd : ∀ i, ‖d i‖ = 1) :
    hsNormSq (Matrix.diagonal d) = Fintype.card ι := by
  simp [hsNormSq_diagonal, hd]

theorem hsNormSq_projection (P : Matrix ι ι ℂ)
    (hself : P.conjTranspose = P) (hidem : P * P = P) :
    hsNormSq P = (Matrix.trace P).re := by
  rw [hsNormSq_eq_re_trace, hself, hidem]

theorem sum_sq_norm_column_of_unitary [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (j : ι) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  rw [sum_sq_norm_column_eq_re, hU]
  simp

theorem sq_norm_entry_le_one_of_unitary [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (i j : ι) :
    ‖U i j‖ ^ 2 ≤ 1 := by
  rw [← sum_sq_norm_column_of_unitary U hU j]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)

end LeanBlast.GotsmanLinial

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.HilbertSchmidt. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.ProjectionBlocks (OAI/Combinatorics/GotsmanLinial/ProjectionBlocks.lean). -/
namespace OAI

/-!
# Matrix blocks of a finite orthogonal projection family

The Hilbert--Schmidt quantity below is the explicit sum of squared entry norms
rather than an ambient matrix norm instance.
-/

open scoped BigOperators ComplexConjugate
open Module

noncomputable section

namespace LeanBlast.GotsmanLinial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A finite orthogonal decomposition of the identity by Hermitian projections. -/
structure OrthogonalProjectionFamily (P : κ → Matrix ι ι ℂ) : Prop where
  selfAdjoint : ∀ k, IsSelfAdjoint (P k)
  idempotent : ∀ k, P k * P k = P k
  orthogonal : ∀ r s, r ≠ s → P r * P s = 0
  sum_eq_one : ∑ k, P k = 1

namespace OrthogonalProjectionFamily

variable {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)

include hP

theorem conjTranspose_eq (k : κ) : (P k).conjTranspose = P k := by
  simpa only [IsSelfAdjoint, Matrix.star_eq_conjTranspose] using hP.selfAdjoint k

theorem mul_eq_ite [DecidableEq κ] (r s : κ) :
    P r * P s = if r = s then P r else 0 := by
  by_cases hrs : r = s
  · subst s
    simp [hP.idempotent]
  · simp [hrs, hP.orthogonal r s hrs]

end OrthogonalProjectionFamily

variable {P : κ → Matrix ι ι ℂ}

theorem sum_projection_blocks (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    (∑ r, ∑ s, P s * B * P r) = B := by
  simp_rw [← Matrix.sum_mul, hP.sum_eq_one, Matrix.one_mul]
  rw [← Matrix.mul_sum, hP.sum_eq_one, Matrix.mul_one]

theorem projection_block_ext (hP : OrthogonalProjectionFamily P)
    {A B : Matrix ι ι ℂ} (h : ∀ r s, P s * A * P r = P s * B * P r) : A = B := by
  rw [← sum_projection_blocks hP A, ← sum_projection_blocks hP B]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h r s

/-- The real-valued spectral multiplier defined by the projection family. -/
def matrixGrading (P : κ → Matrix ι ι ℂ) (weight : κ → ℝ) : Matrix ι ι ℂ :=
  ∑ k, (weight k : ℂ) • P k

theorem projection_mul_matrixGrading (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (s : κ) : P s * matrixGrading P weight = (weight s : ℂ) • P s := by
  classical
  simp only [matrixGrading, Matrix.mul_sum, Matrix.mul_smul, hP.mul_eq_ite]
  simp

theorem matrixGrading_mul_projection (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (r : κ) : matrixGrading P weight * P r = (weight r : ℂ) • P r := by
  classical
  simp only [matrixGrading, Matrix.sum_mul, Matrix.smul_mul, hP.mul_eq_ite]
  simp

theorem projection_commutator (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) (r s : κ) :
    P s * (matrixGrading P weight * B - B * matrixGrading P weight) * P r =
      ((weight s - weight r : ℝ) : ℂ) • (P s * B * P r) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  calc
    P s * (matrixGrading P weight * B) * P r -
        P s * (B * matrixGrading P weight) * P r =
      (P s * matrixGrading P weight) * B * P r -
        P s * B * (matrixGrading P weight * P r) := by simp only [Matrix.mul_assoc]
    _ = ((weight s : ℂ) • P s) * B * P r -
        P s * B * ((weight r : ℂ) • P r) := by
      rw [projection_mul_matrixGrading hP, matrixGrading_mul_projection hP]
    _ = ((weight s - weight r : ℝ) : ℂ) • (P s * B * P r) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_sub, sub_smul]

theorem projection_anticommutator (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) (r s : κ) :
    P s * (matrixGrading P weight * B + B * matrixGrading P weight) * P r =
      ((weight s + weight r : ℝ) : ℂ) • (P s * B * P r) := by
  rw [Matrix.mul_add, Matrix.add_mul]
  calc
    P s * (matrixGrading P weight * B) * P r +
        P s * (B * matrixGrading P weight) * P r =
      (P s * matrixGrading P weight) * B * P r +
        P s * B * (matrixGrading P weight * P r) := by simp only [Matrix.mul_assoc]
    _ = ((weight s : ℂ) • P s) * B * P r +
        P s * B * ((weight r : ℂ) • P r) := by
      rw [projection_mul_matrixGrading hP, matrixGrading_mul_projection hP]
    _ = ((weight s + weight r : ℝ) : ℂ) • (P s * B * P r) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_add, add_smul]

omit [DecidableEq ι] in
theorem trace_projection_sandwich (Q A : Matrix ι ι ℂ) (hQ : Q * Q = Q) :
    Matrix.trace (Q * A * Q) = Matrix.trace (Q * A) := by
  rw [Matrix.trace_mul_cycle, hQ]

theorem hsNormSq_projection_mul (hP : OrthogonalProjectionFamily P)
    (s : κ) (B : Matrix ι ι ℂ) :
    hsNormSq (P s * B) = (Matrix.trace (B.conjTranspose * P s * B)).re := by
  rw [hsNormSq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq]
  congr 2
  calc
    (B.conjTranspose * P s) * (P s * B) =
        B.conjTranspose * (P s * P s) * B := by simp only [Matrix.mul_assoc]
    _ = B.conjTranspose * P s * B := by rw [hP.idempotent]

theorem hsNormSq_mul_projection (hP : OrthogonalProjectionFamily P)
    (r : κ) (B : Matrix ι ι ℂ) :
    hsNormSq (B * P r) = (Matrix.trace (P r * (B.conjTranspose * B))).re := by
  rw [hsNormSq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq]
  have heq : (P r * B.conjTranspose) * (B * P r) =
      P r * (B.conjTranspose * B) * P r := by simp only [Matrix.mul_assoc]
  rw [heq, trace_projection_sandwich _ _ (hP.idempotent r)]

theorem hsNormSq_left_projection_decomposition (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) : hsNormSq B = ∑ s, hsNormSq (P s * B) := by
  simp_rw [hsNormSq_projection_mul hP]
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  simp_rw [← Matrix.sum_mul]
  rw [← Matrix.mul_sum, hP.sum_eq_one, Matrix.mul_one, hsNormSq_eq_re_trace]

theorem hsNormSq_right_projection_decomposition (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) : hsNormSq B = ∑ r, hsNormSq (B * P r) := by
  simp_rw [hsNormSq_mul_projection hP]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    hP.sum_eq_one, Matrix.one_mul, hsNormSq_eq_re_trace]

theorem hsNormSq_block_parseval (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ r, ∑ s, hsNormSq (P s * B * P r) := by
  rw [hsNormSq_right_projection_decomposition hP B]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Matrix.mul_assoc] using hsNormSq_left_projection_decomposition hP (B * P r)

theorem hsNormSq_matrixGrading (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) :
    hsNormSq (matrixGrading P weight) = ∑ r, weight r ^ 2 * hsNormSq (P r) := by
  classical
  rw [hsNormSq_block_parseval hP]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · rw [projection_mul_matrixGrading hP, Matrix.smul_mul, hP.idempotent,
      hsNormSq_real_smul]
  · intro s _ hsr
    rw [projection_mul_matrixGrading hP, Matrix.smul_mul,
      hP.orthogonal s r hsr, smul_zero, hsNormSq_zero]
  · simp

theorem hsNormSq_matrixGrading_trace (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) :
    hsNormSq (matrixGrading P weight) = ∑ r, weight r ^ 2 * (Matrix.trace (P r)).re := by
  rw [hsNormSq_matrixGrading hP]
  apply Finset.sum_congr rfl
  intro r _
  rw [hsNormSq_projection (P r) (hP.conjTranspose_eq r) (hP.idempotent r)]

theorem sum_hsNormSq_blocks_column (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r : κ) (hB : B.conjTranspose * B = 1) :
    (∑ s, hsNormSq (P s * B * P r)) = hsNormSq (P r) := by
  calc
    (∑ s, hsNormSq (P s * B * P r)) = hsNormSq (B * P r) := by
      simpa only [Matrix.mul_assoc] using
        (hsNormSq_left_projection_decomposition hP (B * P r)).symm
    _ = hsNormSq (P r) := hsNormSq_mul_left_of_unitary B (P r) hB

theorem sum_hsNormSq_blocks_row (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (s : κ) (hB : B * B.conjTranspose = 1) :
    (∑ r, hsNormSq (P s * B * P r)) = hsNormSq (P s) := by
  rw [← hsNormSq_right_projection_decomposition hP (P s * B)]
  exact hsNormSq_mul_right_of_unitary (P s) B hB

theorem sum_hsNormSq_blocks_column_trace (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r : κ) (hB : B.conjTranspose * B = 1) :
    (∑ s, hsNormSq (P s * B * P r)) = (Matrix.trace (P r)).re := by
  rw [sum_hsNormSq_blocks_column hP B r hB]
  exact hsNormSq_projection (P r) (hP.conjTranspose_eq r) (hP.idempotent r)

theorem sum_hsNormSq_blocks_row_trace (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (s : κ) (hB : B * B.conjTranspose = 1) :
    (∑ r, hsNormSq (P s * B * P r)) = (Matrix.trace (P s)).re := by
  rw [sum_hsNormSq_blocks_row hP B s hB]
  exact hsNormSq_projection (P s) (hP.conjTranspose_eq s) (hP.idempotent s)

theorem hsNormSq_commutator (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) :
    hsNormSq (matrixGrading P weight * B - B * matrixGrading P weight) =
      ∑ r, ∑ s, (weight s - weight r) ^ 2 * hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_commutator hP, hsNormSq_real_smul]

theorem hsNormSq_anticommutator (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) :
    hsNormSq (matrixGrading P weight * B + B * matrixGrading P weight) =
      ∑ r, ∑ s, (weight s + weight r) ^ 2 * hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_anticommutator hP, hsNormSq_real_smul]

/-- The degree grading associated to projections indexed from zero to `n`. -/
def degreeGrading {n : ℕ} (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixGrading P fun k => (k.val : ℝ)

/-- The degree grading centered at `n / 2`. -/
def centeredGrading {n : ℕ} (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixGrading P fun k => (k.val : ℝ) - (n : ℝ) / 2

theorem hsNormSq_centeredGrading {n : ℕ} {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) :
    hsNormSq (centeredGrading P) =
      ∑ k, ((k.val : ℝ) - (n : ℝ) / 2) ^ 2 * hsNormSq (P k) :=
  hsNormSq_matrixGrading hP _

theorem hsNormSq_centeredGrading_trace {n : ℕ} {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) :
    hsNormSq (centeredGrading P) =
      ∑ k, ((k.val : ℝ) - (n : ℝ) / 2) ^ 2 * (Matrix.trace (P k)).re :=
  hsNormSq_matrixGrading_trace hP _

theorem centeredGrading_eq {n : ℕ} {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) :
    centeredGrading P = degreeGrading P - (((n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp only [centeredGrading, degreeGrading, matrixGrading, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, hP.sum_eq_one]

theorem projection_centered_anticommutator {n : ℕ}
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r s : Fin (n + 1)) :
    P s * (centeredGrading P * B + B * centeredGrading P) * P r =
      (((s.val : ℝ) + (r.val : ℝ) - n : ℝ) : ℂ) • (P s * B * P r) := by
  rw [centeredGrading, projection_anticommutator hP]
  congr 2
  ring

theorem hsNormSq_centered_anticommutator {n : ℕ}
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) :
    hsNormSq (centeredGrading P * B + B * centeredGrading P) =
      ∑ r, ∑ s, ((s.val : ℝ) + (r.val : ℝ) - n) ^ 2 *
        hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_centered_anticommutator hP, hsNormSq_real_smul]

section OperatorTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

/-- Matrix representation of a continuous operator in an orthonormal basis,
bundled with its algebraic compatibility. -/
def operatorMatrixEquiv (b : OrthonormalBasis ι ℂ E) :
    (E →L[ℂ] E) ≃ₐ[ℂ] Matrix ι ι ℂ :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixOrthonormal b).toAlgEquiv

/-- Matrix entries for the counting orthonormal basis or any chosen
orthonormal basis. -/
def operatorMatrix (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) : Matrix ι ι ℂ :=
  operatorMatrixEquiv b T

theorem operatorMatrix_eq_toMatrix (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) :
    operatorMatrix b T = LinearMap.toMatrixOrthonormal b T.toLinearMap := rfl

theorem operatorMatrix_apply (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (i j : ι) :
    operatorMatrix b T i j = inner ℂ (b i) (T (b j)) :=
  LinearMap.toMatrixOrthonormal_apply_apply b T.toLinearMap i j

theorem operatorMatrix_injective (b : OrthonormalBasis ι ℂ E) :
    Function.Injective (operatorMatrix b) := (operatorMatrixEquiv b).injective

@[simp]
theorem operatorMatrix_zero (b : OrthonormalBasis ι ℂ E) :
    operatorMatrix b (0 : E →L[ℂ] E) = 0 := map_zero (operatorMatrixEquiv b)

@[simp]
theorem operatorMatrix_one (b : OrthonormalBasis ι ℂ E) :
    operatorMatrix b (1 : E →L[ℂ] E) = 1 := map_one (operatorMatrixEquiv b)

@[simp]
theorem operatorMatrix_add (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E) :
    operatorMatrix b (A + B) = operatorMatrix b A + operatorMatrix b B :=
  map_add (operatorMatrixEquiv b) A B

@[simp]
theorem operatorMatrix_sub (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E) :
    operatorMatrix b (A - B) = operatorMatrix b A - operatorMatrix b B :=
  map_sub (operatorMatrixEquiv b) A B

@[simp]
theorem operatorMatrix_mul (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E) :
    operatorMatrix b (A * B) = operatorMatrix b A * operatorMatrix b B :=
  map_mul (operatorMatrixEquiv b) A B

@[simp]
theorem operatorMatrix_smul (b : OrthonormalBasis ι ℂ E) (z : ℂ) (T : E →L[ℂ] E) :
    operatorMatrix b (z • T) = z • operatorMatrix b T :=
  (operatorMatrixEquiv b).toLinearEquiv.map_smul z T

@[simp]
theorem operatorMatrix_sum (b : OrthonormalBasis ι ℂ E) (T : κ → E →L[ℂ] E) :
    operatorMatrix b (∑ k, T k) = ∑ k, operatorMatrix b (T k) :=
  map_sum (operatorMatrixEquiv b) T Finset.univ

theorem operatorMatrix_isSelfAdjoint (b : OrthonormalBasis ι ℂ E)
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) : IsSelfAdjoint (operatorMatrix b T) := by
  have hlin : IsSelfAdjoint T.toLinearMap :=
    (ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff T).mpr hT
  exact hlin.map (LinearMap.toMatrixOrthonormal b)

/-- Transfer an actually constructed orthogonal family of Hilbert-space
projections to the matrix interface used by the block estimates. -/
theorem orthogonalProjectionFamily_operatorMatrix (b : OrthonormalBasis ι ℂ E)
    (T : κ → E →L[ℂ] E)
    (hself : ∀ k, IsSelfAdjoint (T k))
    (hidem : ∀ k, T k * T k = T k)
    (horth : ∀ r s, r ≠ s → T r * T s = 0)
    (hsum : ∑ k, T k = 1) :
    OrthogonalProjectionFamily (fun k => operatorMatrix b (T k)) where
  selfAdjoint k := operatorMatrix_isSelfAdjoint b (T k) (hself k)
  idempotent k := by rw [← operatorMatrix_mul, hidem k]
  orthogonal r s hrs := by rw [← operatorMatrix_mul, horth r s hrs, operatorMatrix_zero]
  sum_eq_one := by rw [← operatorMatrix_sum, hsum, operatorMatrix_one]

end OperatorTransport

/-- The standard-basis matrix representation is inverse to the standard
Euclidean continuous linear operator associated to a matrix. -/
@[simp]
theorem operatorMatrix_toEuclideanCLM (A : Matrix ι ι ℂ) :
    operatorMatrix (EuclideanSpace.basisFun ι ℂ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) = A :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℂ)).apply_symm_apply A

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.ProjectionBlocks. -/
/- Begin source module OAI.Combinatorics.GotsmanLinial.Commutator (OAI/Combinatorics/GotsmanLinial/Commutator.lean). -/
namespace OAI

/-!
# Entry bounds for a tridiagonal grading commutator

All norms here are norms of individual complex entries.  No default
norm on a matrix is used.  A complete orthogonal family defines a phase
unitary with eigenvalues `I^k`.  For a tridiagonal operator the commutator is
the difference of two unitary conjugates divided by `2 I`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace LeanBlast.GotsmanLinial

section SpectralMultiplier

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- A complex spectral multiplier for a finite family of projections. -/
def spectralMultiplier (P : κ → Matrix ι ι ℂ) (a : κ → ℂ) : Matrix ι ι ℂ :=
  ∑ k, a k • P k

variable (P : κ → Matrix ι ι ℂ)
variable (hmul : ∀ r s, P r * P s = if r = s then P r else 0)
include hmul

theorem spectralMultiplier_mul_projection (a : κ → ℂ) (r : κ) :
    spectralMultiplier P a * P r = a r • P r := by
  classical
  simp [spectralMultiplier, Finset.sum_mul, hmul]

theorem projection_mul_spectralMultiplier (a : κ → ℂ) (r : κ) :
    P r * spectralMultiplier P a = a r • P r := by
  classical
  simp [spectralMultiplier, Finset.mul_sum, hmul]

theorem spectralMultiplier_mul (a b : κ → ℂ) :
    spectralMultiplier P a * spectralMultiplier P b =
      spectralMultiplier P (fun k => a k * b k) := by
  change spectralMultiplier P a * (∑ k, b k • P k) = _
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, spectralMultiplier_mul_projection P hmul, smul_smul]
  simp only [spectralMultiplier, mul_comm]

omit hmul [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem star_spectralMultiplier (hstar : ∀ k, star (P k) = P k) (a : κ → ℂ) :
    star (spectralMultiplier P a) = spectralMultiplier P (fun k => star (a k)) := by
  simp only [spectralMultiplier, star_sum, star_smul, hstar]

theorem spectralMultiplier_unitary
    (hstar : ∀ k, star (P k) = P k) (hsum : ∑ k, P k = 1)
    (a : κ → ℂ) (ha : ∀ k, a k * star (a k) = 1) :
    spectralMultiplier P a ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_spectralMultiplier P hstar,
    spectralMultiplier_mul P hmul]
  simpa only [spectralMultiplier, ha, one_smul] using hsum

theorem spectralMultiplier_sandwich_block (a b : κ → ℂ)
    (Z : Matrix ι ι ℂ) (r s : κ) :
    P s * (spectralMultiplier P a * Z * spectralMultiplier P b) * P r =
      (a s * b r) • (P s * Z * P r) := by
  calc
    _ = ((P s * spectralMultiplier P a) * Z) *
        (spectralMultiplier P b * P r) := by simp only [mul_assoc]
    _ = ((a s • P s) * Z) * (b r • P r) := by
      rw [projection_mul_spectralMultiplier P hmul,
        spectralMultiplier_mul_projection P hmul]
    _ = _ := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

theorem spectralMultiplier_commutator_block (a : κ → ℂ)
    (Z : Matrix ι ι ℂ) (r s : κ) :
    P s * (spectralMultiplier P a * Z - Z * spectralMultiplier P a) * P r =
      (a s - a r) • (P s * Z * P r) := by
  have hleft : P s * (spectralMultiplier P a * Z) * P r =
      a s • (P s * Z * P r) := by
    rw [← mul_assoc (P s) (spectralMultiplier P a) Z,
      projection_mul_spectralMultiplier P hmul]
    simp only [smul_mul_assoc]
  have hright : P s * (Z * spectralMultiplier P a) * P r =
      a r • (P s * Z * P r) := by
    calc
      _ = (P s * Z) * (spectralMultiplier P a * P r) := by simp only [mul_assoc]
      _ = _ := by rw [spectralMultiplier_mul_projection P hmul, mul_smul_comm]
  rw [mul_sub, sub_mul, hleft, hright, sub_smul]

omit hmul [DecidableEq κ] in
theorem spectral_blocks_reconstruct (hsum : ∑ k, P k = 1) (B : Matrix ι ι ℂ) :
    (∑ s, ∑ r, P s * B * P r) = B := by
  simp only [← Finset.mul_sum, hsum, mul_one, ← Finset.sum_mul, one_mul]

omit hmul [DecidableEq κ] in
theorem spectral_blocks_ext (hsum : ∑ k, P k = 1) (A B : Matrix ι ι ℂ)
    (h : ∀ r s, P s * A * P r = P s * B * P r) : A = B := by
  rw [← spectral_blocks_reconstruct P hsum A, ← spectral_blocks_reconstruct P hsum B]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => h r s

end SpectralMultiplier

theorem I_pow_mul_star (k : ℕ) : Complex.I ^ k * star (Complex.I ^ k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj']
  simp

theorem phase_coeff_adjacent (r s : ℕ) (h₁ : s ≤ r + 1) (h₂ : r ≤ s + 1) :
    Complex.I ^ s * star (Complex.I ^ r) - star (Complex.I ^ s) * Complex.I ^ r =
      (2 * Complex.I) * ((s : ℂ) - (r : ℂ)) := by
  have hcases : s = r ∨ s = r + 1 ∨ r = s + 1 := by omega
  rcases hcases with h | h | h
  · subst s
    simp [mul_comm]
  · subst s
    simp only [pow_succ, star_mul, Complex.star_def, Complex.conj_I, Nat.cast_add,
      Nat.cast_one]
    calc
      _ = (2 * Complex.I) * (Complex.I ^ r * star (Complex.I ^ r)) := by
        simp only [Complex.star_def]
        ring
      _ = _ := by rw [I_pow_mul_star]; ring
  · subst r
    simp only [pow_succ, star_mul, Complex.star_def, Complex.conj_I, Nat.cast_add,
      Nat.cast_one]
    calc
      _ = -(2 * Complex.I) * (Complex.I ^ s * star (Complex.I ^ s)) := by
        simp only [Complex.star_def]
        ring
      _ = _ := by rw [I_pow_mul_star]; ring

/-- The difference of two unitary matrices, divided by `2 I`, has entries
of modulus at most one. -/
theorem entry_norm_le_one_of_two_unitaries
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C U V : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (h : (2 * Complex.I) • C = U - V) (x y : ι) : ‖C x y‖ ≤ 1 := by
  have heq := congrArg (fun A : Matrix ι ι ℂ => A x y) h
  have hn : (2 : ℝ) * ‖C x y‖ = ‖U x y - V x y‖ := by
    simpa [norm_mul] using congrArg norm heq
  have htri := norm_sub_le (U x y) (V x y)
  have hu₂ := sq_norm_entry_le_one_of_unitary U hU.1 x y
  have hv₂ := sq_norm_entry_le_one_of_unitary V hV.1 x y
  have hu : ‖U x y‖ ≤ 1 := by nlinarith [norm_nonneg (U x y)]
  have hv : ‖V x y‖ ≤ 1 := by nlinarith [norm_nonneg (V x y)]
  linarith

section GradingCommutator

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Fin (n + 1) → Matrix ι ι ℂ}

/-- The spectral phase `I^k` of the degree grading. -/
def gradingPhase (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  spectralMultiplier P fun k => Complex.I ^ k.val

theorem gradingPhase_unitary (hP : OrthogonalProjectionFamily P) :
    gradingPhase P ∈ Matrix.unitaryGroup ι ℂ := by
  exact spectralMultiplier_unitary P hP.mul_eq_ite (fun k => (hP.selfAdjoint k).star_eq)
    hP.sum_eq_one _ (fun k => I_pow_mul_star k.val)

/-- Tridiagonality means that blocks at grading distance greater than one vanish. -/
def BlockTridiagonal (P : Fin (n + 1) → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) : Prop :=
  ∀ r s : Fin (n + 1), (r.val + 1 < s.val ∨ s.val + 1 < r.val) →
    P s * Z * P r = 0

/-- Two opposite phase conjugations differ by `2 I` times the grading commutator. -/
theorem grading_commutator_phase_identity (hP : OrthogonalProjectionFamily P)
    (Z : Matrix ι ι ℂ) (htri : BlockTridiagonal P Z) :
    (2 * Complex.I) • (degreeGrading P * Z - Z * degreeGrading P) =
      gradingPhase P * Z * star (gradingPhase P) -
        star (gradingPhase P) * Z * gradingPhase P := by
  apply projection_block_ext hP
  intro r s
  rw [Matrix.mul_smul, Matrix.smul_mul, degreeGrading, projection_commutator hP,
    Matrix.mul_sub, Matrix.sub_mul]
  simp only [gradingPhase,
    star_spectralMultiplier P (fun k => (hP.selfAdjoint k).star_eq)]
  rw [spectralMultiplier_sandwich_block P hP.mul_eq_ite,
    spectralMultiplier_sandwich_block P hP.mul_eq_ite]
  by_cases hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val
  · simp only [htri r s hfar, smul_zero, sub_self]
  · have hsr : s.val ≤ r.val + 1 := by omega
    have hrs : r.val ≤ s.val + 1 := by omega
    rw [← sub_smul, smul_smul, phase_coeff_adjacent r.val s.val hsr hrs]
    simp

/-- Every entry of the tridiagonal degree commutator has modulus at most one. -/
theorem norm_degreeGrading_commutator_entry_le_one
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ)
    (x y : ι) : ‖(degreeGrading P * Z - Z * degreeGrading P) x y‖ ≤ 1 := by
  have hW := gradingPhase_unitary hP
  have hWstar := Unitary.star_mem hW
  have hU : gradingPhase P * Z * star (gradingPhase P) ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem ((Matrix.unitaryGroup ι ℂ).mul_mem hW hZ) hWstar
  have hV : star (gradingPhase P) * Z * gradingPhase P ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem ((Matrix.unitaryGroup ι ℂ).mul_mem hWstar hZ) hW
  exact entry_norm_le_one_of_two_unitaries _ _ _ hU hV
    (grading_commutator_phase_identity hP Z htri) x y

/-- The Hilbert--Schmidt commutator bound is a consequence of block Parseval
and the fact that each nonzero block has grading distance at most one. -/
theorem hsNormSq_degreeGrading_commutator_le
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) :
    hsNormSq (degreeGrading P * Z - Z * degreeGrading P) ≤ hsNormSq Z := by
  rw [degreeGrading, hsNormSq_commutator hP, hsNormSq_block_parseval hP Z]
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro s _
  by_cases hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val
  · simp only [htri r s hfar, hsNormSq_zero, mul_zero, le_refl]
  · have hsr : (s.val : ℝ) ≤ (r.val : ℝ) + 1 := by
      exact_mod_cast (show s.val ≤ r.val + 1 by omega)
    have hrs : (r.val : ℝ) ≤ (s.val : ℝ) + 1 := by
      exact_mod_cast (show r.val ≤ s.val + 1 by omega)
    have hsq : ((s.val : ℝ) - (r.val : ℝ)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right hsq (hsNormSq_nonneg _)).trans_eq (one_mul _)

theorem hsNormSq_degreeGrading_commutator_le_card
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ) :
    hsNormSq (degreeGrading P * Z - Z * degreeGrading P) ≤ Fintype.card ι := by
  calc
    _ ≤ hsNormSq Z := hsNormSq_degreeGrading_commutator_le hP Z htri
    _ = _ := hsNormSq_of_unitary Z hZ.1

/-- Centering the grading does not change its commutator. -/
theorem centeredGrading_commutator_eq (hP : OrthogonalProjectionFamily P)
    (Z : Matrix ι ι ℂ) :
    centeredGrading P * Z - Z * centeredGrading P =
      degreeGrading P * Z - Z * degreeGrading P := by
  rw [centeredGrading_eq hP]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

theorem norm_centeredGrading_commutator_entry_le_one
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ)
    (x y : ι) : ‖(centeredGrading P * Z - Z * centeredGrading P) x y‖ ≤ 1 := by
  rw [centeredGrading_commutator_eq hP]
  exact norm_degreeGrading_commutator_entry_le_one hP Z htri hZ x y

theorem sq_norm_centeredGrading_commutator_entry_le_one
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ)
    (x y : ι) : ‖(centeredGrading P * Z - Z * centeredGrading P) x y‖ ^ 2 ≤ 1 := by
  rw [sq_le_one_iff₀ (norm_nonneg _)]
  exact norm_centeredGrading_commutator_entry_le_one hP Z htri hZ x y

theorem hsNormSq_centeredGrading_commutator_le_card
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ) :
    hsNormSq (centeredGrading P * Z - Z * centeredGrading P) ≤ Fintype.card ι := by
  rw [centeredGrading_commutator_eq hP]
  exact hsNormSq_degreeGrading_commutator_le_card hP Z htri hZ

end GradingCommutator

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.Commutator. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.CoordinateMultipliers (OAI/Combinatorics/GotsmanLinial/CoordinateMultipliers.lean). -/
namespace OAI

/-!
# Actual diagonal sign and coordinate operators on the cube

The matrices here act on the cube with its counting inner product.  Their
continuous linear maps act on `EuclideanSpace`, so all operator-norm statements
refer to the intended Euclidean norm.  The Hilbert--Schmidt statements use the
explicit squared-entry sum `hsNormSq`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace LeanBlast.GotsmanLinial

variable {n : ℕ}

/-- Multiplication by a real function on the cube, represented in the point-mass basis. -/
def signMatrix (h : Cube n → ℝ) : Matrix (Cube n) (Cube n) ℂ :=
  Matrix.diagonal (fun x => (h x : ℂ))

/-- The actual cube coordinate-sign matrix `Z_i`. -/
def coordinateSignMatrix (i : Fin n) : Matrix (Cube n) (Cube n) ℂ :=
  signMatrix (fun x => cubeCoord x i)

@[simp] theorem signMatrix_apply (h : Cube n → ℝ) (x y : Cube n) :
    signMatrix h x y = if x = y then (h x : ℂ) else 0 := by
  simp [signMatrix, Matrix.diagonal_apply]

@[simp] theorem signMatrix_apply_self (h : Cube n → ℝ) (x : Cube n) :
    signMatrix h x x = (h x : ℂ) := by simp

@[simp] theorem coordinateSignMatrix_apply (i : Fin n) (x y : Cube n) :
    coordinateSignMatrix i x y = if x = y then (cubeCoord x i : ℂ) else 0 :=
  signMatrix_apply _ x y

@[simp] theorem signMatrix_conjTranspose (h : Cube n → ℝ) :
    (signMatrix h).conjTranspose = signMatrix h := by
  simp [signMatrix, Matrix.diagonal_conjTranspose]

@[simp] theorem signMatrix_star (h : Cube n → ℝ) :
    star (signMatrix h) = signMatrix h :=
  signMatrix_conjTranspose h

theorem signMatrix_isHermitian (h : Cube n → ℝ) : (signMatrix h).IsHermitian :=
  signMatrix_conjTranspose h

/-- A sign-valued real diagonal is an involution. -/
theorem signMatrix_mul_self (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) : signMatrix h * signMatrix h = 1 := by
  classical
  rw [signMatrix, Matrix.diagonal_mul_diagonal]
  have hs : (fun x => (h x : ℂ) * (h x : ℂ)) = fun _ : Cube n => (1 : ℂ) := by
    funext x
    rcases hh x with hx | hx <;> simp [hx]
  rw [hs, Matrix.diagonal_one]

theorem signMatrix_conjTranspose_mul (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    (signMatrix h).conjTranspose * signMatrix h = 1 := by
  rw [signMatrix_conjTranspose, signMatrix_mul_self h hh]

theorem signMatrix_mul_conjTranspose (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    signMatrix h * (signMatrix h).conjTranspose = 1 := by
  rw [signMatrix_conjTranspose, signMatrix_mul_self h hh]

theorem signMatrix_unitary (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    signMatrix h ∈ Matrix.unitaryGroup (Cube n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, signMatrix_star]
  exact signMatrix_mul_self h hh

/-- A real sign diagonal commutes with every complex diagonal weight. -/
theorem signMatrix_commute_diagonal (h : Cube n → ℝ) (d : Cube n → ℂ) :
    Commute (signMatrix h) (Matrix.diagonal d) := by
  change signMatrix h * Matrix.diagonal d = Matrix.diagonal d * signMatrix h
  simp only [signMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

theorem signMatrix_mul_diagonal_comm (h : Cube n → ℝ) (d : Cube n → ℂ) :
    signMatrix h * Matrix.diagonal d = Matrix.diagonal d * signMatrix h :=
  (signMatrix_commute_diagonal h d).eq

@[simp] theorem signMatrix_mulVec (h : Cube n → ℝ) (v : Cube n → ℂ) (x : Cube n) :
    (signMatrix h *ᵥ v) x = (h x : ℂ) * v x := by
  simp [signMatrix, Matrix.mulVec_diagonal]

theorem hsNormSq_signMatrix (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) : hsNormSq (signMatrix h) = (2 : ℝ) ^ n := by
  rw [hsNormSq_of_unitary _ (signMatrix_conjTranspose_mul h hh), card_cube]
  simp

@[simp] theorem coordinateSignMatrix_conjTranspose (i : Fin n) :
    (coordinateSignMatrix i).conjTranspose = coordinateSignMatrix i :=
  signMatrix_conjTranspose _

@[simp] theorem coordinateSignMatrix_star (i : Fin n) :
    star (coordinateSignMatrix i) = coordinateSignMatrix i :=
  signMatrix_star _

theorem coordinateSignMatrix_isHermitian (i : Fin n) :
    (coordinateSignMatrix i).IsHermitian := signMatrix_isHermitian _

@[simp] theorem coordinateSignMatrix_mul_self (i : Fin n) :
    coordinateSignMatrix i * coordinateSignMatrix i = 1 :=
  signMatrix_mul_self _ (fun x => cubeCoord_cases x i)

@[simp] theorem coordinateSignMatrix_conjTranspose_mul (i : Fin n) :
    (coordinateSignMatrix i).conjTranspose * coordinateSignMatrix i = 1 := by simp

@[simp] theorem coordinateSignMatrix_mul_conjTranspose (i : Fin n) :
    coordinateSignMatrix i * (coordinateSignMatrix i).conjTranspose = 1 := by simp

theorem coordinateSignMatrix_unitary (i : Fin n) :
    coordinateSignMatrix i ∈ Matrix.unitaryGroup (Cube n) ℂ :=
  signMatrix_unitary _ (fun x => cubeCoord_cases x i)

theorem coordinateSignMatrix_commute_diagonal (i : Fin n) (d : Cube n → ℂ) :
    Commute (coordinateSignMatrix i) (Matrix.diagonal d) :=
  signMatrix_commute_diagonal _ d

theorem coordinateSignMatrix_mul_diagonal_comm (i : Fin n) (d : Cube n → ℂ) :
    coordinateSignMatrix i * Matrix.diagonal d =
      Matrix.diagonal d * coordinateSignMatrix i :=
  (coordinateSignMatrix_commute_diagonal i d).eq

@[simp] theorem coordinateSignMatrix_mulVec (i : Fin n) (v : Cube n → ℂ) (x : Cube n) :
    (coordinateSignMatrix i *ᵥ v) x = (cubeCoord x i : ℂ) * v x :=
  signMatrix_mulVec _ v x

@[simp] theorem hsNormSq_coordinateSignMatrix (i : Fin n) :
    hsNormSq (coordinateSignMatrix i) = (2 : ℝ) ^ n :=
  hsNormSq_signMatrix _ (fun x => cubeCoord_cases x i)

/-- The same diagonal action on the counting-inner-product Euclidean space. -/
def signMultiplier (h : Cube n → ℝ) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h)

/-- The actual coordinate multiplier on Euclidean space. -/
def coordinateMultiplier (i : Fin n) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  signMultiplier (fun x => cubeCoord x i)

@[simp] theorem toEuclideanCLM_signMatrix (h : Cube n → ℝ) :
    Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h) = signMultiplier h := rfl

@[simp] theorem toEuclideanCLM_coordinateSignMatrix (i : Fin n) :
    Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (coordinateSignMatrix i) =
      coordinateMultiplier i := rfl

@[simp] theorem signMultiplier_apply (h : Cube n → ℝ)
    (v : EuclideanSpace ℂ (Cube n)) (x : Cube n) :
    signMultiplier h v x = (h x : ℂ) * v x := by
  change (signMatrix h *ᵥ fun y => v y) x = _
  exact signMatrix_mulVec h _ x

@[simp] theorem coordinateMultiplier_apply (i : Fin n)
    (v : EuclideanSpace ℂ (Cube n)) (x : Cube n) :
    coordinateMultiplier i v x = (cubeCoord x i : ℂ) * v x :=
  signMultiplier_apply _ v x

theorem signMultiplier_isSelfAdjoint (h : Cube n → ℝ) :
    IsSelfAdjoint (signMultiplier h) := by
  change star (Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h)) =
    Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h)
  rw [← map_star, signMatrix_star]

theorem coordinateMultiplier_isSelfAdjoint (i : Fin n) :
    IsSelfAdjoint (coordinateMultiplier i) := signMultiplier_isSelfAdjoint _

theorem signMultiplier_mul_self (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) : signMultiplier h * signMultiplier h = 1 := by
  change Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h) *
    Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h) = 1
  rw [← map_mul, signMatrix_mul_self h hh, map_one]

@[simp] theorem coordinateMultiplier_mul_self (i : Fin n) :
    coordinateMultiplier i * coordinateMultiplier i = 1 :=
  signMultiplier_mul_self _ (fun x => cubeCoord_cases x i)

theorem norm_signMultiplier_apply (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) (v : EuclideanSpace ℂ (Cube n)) :
    ‖signMultiplier h v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  rcases hh x with hx | hx <;> simp [signMultiplier_apply, hx]

@[simp] theorem norm_coordinateMultiplier_apply (i : Fin n)
    (v : EuclideanSpace ℂ (Cube n)) : ‖coordinateMultiplier i v‖ = ‖v‖ :=
  norm_signMultiplier_apply _ (fun x => cubeCoord_cases x i) v

theorem norm_signMultiplier_le_one (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) : ‖signMultiplier h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp [norm_signMultiplier_apply h hh]

theorem norm_coordinateMultiplier_le_one (i : Fin n) : ‖coordinateMultiplier i‖ ≤ 1 :=
  norm_signMultiplier_le_one _ (fun x => cubeCoord_cases x i)

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.CoordinateMultipliers. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.CubeOperators (OAI/Combinatorics/GotsmanLinial/CubeOperators.lean). -/
-- Modified for Lean 4.33.1 compatibility: import paths and conditional rewrite lemma names.

namespace OAI

/-!
# Coordinate commutators and Hamming-distance energy

The coordinate sign matrices are the actual diagonal operators of the Boolean
cube. The identities here turn their Hilbert--Schmidt and entry estimates into
the energy estimates used by the edge-recovery argument.
-/

open scoped BigOperators

namespace LeanBlast.GotsmanLinial

variable {n : ℕ}

/-- In the point basis, a coordinate commutator records the difference of the
two endpoint signs. -/
theorem coordinate_commutator_apply
    (M : Matrix (Cube n) (Cube n) ℂ) (i : Fin n) (x y : Cube n) :
    (M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y =
      (((cubeCoord y i - cubeCoord x i : ℝ) : ℂ)) * M x y := by
  simp only [coordinateSignMatrix, signMatrix, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_sub]
  ring

/-- Squaring a coordinate difference gives four exactly on the coordinates
where the Boolean endpoints differ. -/
theorem coordinate_commutator_sq_norm
    (M : Matrix (Cube n) (Cube n) ℂ) (i : Fin n) (x y : Cube n) :
    ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 =
      (if x i ≠ y i then (4 : ℝ) else 0) * ‖M x y‖ ^ 2 := by
  rw [coordinate_commutator_apply, norm_mul, mul_pow]
  congr 1
  cases hx : x i <;> cases hy : y i <;> norm_num [cubeCoord, hx, hy]

/-- Summing the squared entries over coordinates counts Hamming distance. -/
theorem sum_coordinate_commutator_sq_norm
    (M : Matrix (Cube n) (Cube n) ℂ) (x y : Cube n) :
    (∑ i : Fin n,
      ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2) =
      4 * (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
  classical
  simp_rw [coordinate_commutator_sq_norm, ite_mul, zero_mul]
  calc
    (∑ i : Fin n, if x i ≠ y i then 4 * ‖M x y‖ ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), 4 * ‖M x y‖ ^ 2 := by
      rw [Finset.sum_filter]
    _ = (hammingDist x y : ℝ) * (4 * ‖M x y‖ ^ 2) := by
      simp [hammingDist, nsmul_eq_mul]
    _ = 4 * (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by ring

/-- The total coordinate-commutator energy is four times the distance-weighted
entry energy. -/
theorem sum_hsNormSq_coordinate_commutator
    (M : Matrix (Cube n) (Cube n) ℂ) :
    (∑ i : Fin n, hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M)) =
      4 * ∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
  classical
  simp only [hsNormSq]
  calc
    (∑ i : Fin n, ∑ x : Cube n, ∑ y : Cube n,
        ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2) =
        ∑ x : Cube n, ∑ y : Cube n, ∑ i : Fin n,
          ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Cube n, ∑ y : Cube n,
        4 * (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
      simp_rw [sum_coordinate_commutator_sq_norm]
    _ = 4 * ∑ x : Cube n, ∑ y : Cube n,
        (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
      simp only [Finset.mul_sum, mul_assoc]

/-- A uniform coordinate-commutator Hilbert--Schmidt bound gives the distance
energy inequality for the actual cube matrix. -/
theorem distance_energy_le_of_coordinate_commutator_bound
    (M : Matrix (Cube n) (Cube n) ℂ)
    (hbound : ∀ i : Fin n,
      hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M) ≤ (2 : ℝ) ^ n) :
    (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hbound i)
  rw [sum_hsNormSq_coordinate_commutator] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- A coordinate at which distinct endpoints differ turns an entrywise
commutator estimate into the edge-entry cap `1/4`. -/
theorem off_diagonal_sq_norm_le_quarter_of_commutator_bound
    (M : Matrix (Cube n) (Cube n) ℂ)
    (hbound : ∀ (i : Fin n) (x y : Cube n),
      ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 ≤ 1)
    (x y : Cube n) (hxy : x ≠ y) : ‖M x y‖ ^ 2 ≤ (1 : ℝ) / 4 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    apply hxy
    funext i
    exact not_not.mp (not_exists.mp h i)
  have h := hbound i x y
  rw [coordinate_commutator_sq_norm, if_pos hi] at h
  linarith

end LeanBlast.GotsmanLinial

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.CubeOperators. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.Walsh (OAI/Combinatorics/GotsmanLinial/Walsh.lean). -/
-- Modified for Lean 4.33.1 compatibility: import paths and conditional rewrite lemma names.

namespace OAI

/-!
# Walsh characters of the Boolean cube

The characters are the real sign monomials, regarded as complex-valued
functions.  Counting orthogonality proves linear independence; the cardinality
comparison then gives a basis.  The degree filtration and its dimensions are
constructed from this concrete basis.
-/

noncomputable section

open scoped BigOperators symmDiff
open Finset Submodule Module

namespace LeanBlast.GotsmanLinial

/-- The complex-valued Walsh character associated to a subset of coordinates. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, (cubeCoord x i : ℂ)

@[simp] theorem walshChar_empty {n : ℕ} (x : Cube n) :
    walshChar ∅ x = 1 := by simp [walshChar]

@[simp] theorem walshChar_singleton {n : ℕ} (i : Fin n) (x : Cube n) :
    walshChar {i} x = (cubeCoord x i : ℂ) := by simp [walshChar]

theorem walshChar_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar S x = ∏ i : Fin n, if i ∈ S then (cubeCoord x i : ℂ) else 1 := by
  exact (Fintype.prod_ite_mem S (fun i => (cubeCoord x i : ℂ))).symm

@[simp] theorem star_walshChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    star (walshChar S x) = walshChar S x := by
  simp [walshChar]

theorem walshChar_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walshChar S x * walshChar T x = walshChar (S ∆ T) x := by
  classical
  simp only [walshChar_eq_prod_univ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    cases hx : x i <;> simp [Finset.mem_symmDiff, hS, hT, cubeCoord, hx]

@[simp] theorem walshChar_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar S x * walshChar S x = 1 := by
  simpa using walshChar_mul S S x

theorem walshChar_univ_mul {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar Finset.univ x * walshChar S x = walshChar (Finset.univ \ S) x := by
  rw [walshChar_mul]
  congr 1
  ext i
  simp [Finset.mem_symmDiff]

theorem sum_walshChar {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Cube n, walshChar S x) = if S = ∅ then (2 : ℂ) ^ n else 0 := by
  classical
  have hc (b : Bool) : ((if b then (1 : ℝ) else -1 : ℝ) : ℂ) =
      (if b then (1 : ℂ) else -1) := by cases b <;> simp
  simp_rw [walshChar_eq_prod_univ, cubeCoord, hc]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i ∈ S then (if b then (1 : ℂ) else -1) else 1)]
  by_cases hS : S = ∅
  · subst S
    simp
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Orthogonality for the unnormalized counting inner product. -/
theorem walshChar_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Cube n, star (walshChar S x) * walshChar T x) =
      if S = T then (2 : ℂ) ^ n else 0 := by
  simp_rw [star_walshChar, walshChar_mul]
  rw [sum_walshChar]
  simp

/-- Unnormalized Fourier coefficient as a linear functional. -/
def walshCoefficientLinear {n : ℕ} (S : Finset (Fin n)) :
    (Cube n → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x, star (walshChar S x) * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem walshCoefficientLinear_char {n : ℕ} (S T : Finset (Fin n)) :
    walshCoefficientLinear S (walshChar T) = if S = T then (2 : ℂ) ^ n else 0 :=
  walshChar_orthogonality S T

theorem walshChar_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (walshChar (n := n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have h := congrArg (walshCoefficientLinear S) hc
  have h' : c S * (2 : ℂ) ^ n = 0 := by
    simpa only [map_sum, map_smul, walshCoefficientLinear_char, map_zero,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ (by norm_num))

theorem walsh_index_card (n : ℕ) :
    Fintype.card (Finset (Fin n)) = Module.finrank ℂ (Cube n → ℂ) := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Cube]

/-- The concrete Walsh basis, indexed by coordinate subsets. -/
def walshBasis (n : ℕ) : Basis (Finset (Fin n)) ℂ (Cube n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (walshChar_linearIndependent n) (walsh_index_card n)

@[simp] theorem walshBasis_apply {n : ℕ} (S : Finset (Fin n)) :
    walshBasis n S = walshChar S := by
  simp [walshBasis]

/-- Functions of Fourier degree at most `k`. -/
def fourierSpace (n k : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ (walshChar '' {S : Finset (Fin n) | S.card ≤ k})

theorem fourierSpace_mono (n : ℕ) : Monotone (fourierSpace n) := by
  intro k l hkl
  apply Submodule.span_mono
  rintro f ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans hkl, rfl⟩

theorem fourierSpace_eq_top {n k : ℕ} (hk : n ≤ k) : fourierSpace n k = ⊤ := by
  apply top_unique
  rw [← (walshChar_linearIndependent n).span_eq_top_of_card_eq_finrank (walsh_index_card n)]
  apply Submodule.span_mono
  rintro f ⟨S, rfl⟩
  have hS : S.card ≤ n := by simpa using S.card_le_univ
  exact ⟨S, hS.trans hk, rfl⟩

/-- Fourier degree filtration in the Hilbert space with counting inner product. -/
def fourierEuclideanSpace (n k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierSpace n k).map
    (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap

@[simp] theorem mem_fourierEuclideanSpace {n k : ℕ}
    (f : EuclideanSpace ℂ (Cube n)) :
    f ∈ fourierEuclideanSpace n k ↔ (fun x => f x) ∈ fourierSpace n k := by
  change f ∈ (fourierSpace n k).map
    (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  rfl

theorem fourierEuclideanSpace_mono (n : ℕ) : Monotone (fourierEuclideanSpace n) := by
  intro k l hkl
  exact Submodule.map_mono (fourierSpace_mono n hkl)

theorem fourierEuclideanSpace_eq_top {n k : ℕ} (hk : n ≤ k) :
    fourierEuclideanSpace n k = ⊤ := by
  unfold fourierEuclideanSpace
  rw [fourierSpace_eq_top hk, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr
    (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.surjective

/-- Shift the degree filtration so that its zeroth member is bottom. -/
def fourierFlag (n : ℕ) : ℕ → Submodule ℂ (EuclideanSpace ℂ (Cube n))
  | 0 => ⊥
  | k + 1 => fourierEuclideanSpace n k

@[simp] theorem fourierFlag_zero (n : ℕ) : fourierFlag n 0 = ⊥ := rfl

@[simp] theorem fourierFlag_succ (n k : ℕ) :
    fourierFlag n (k + 1) = fourierEuclideanSpace n k := rfl

theorem fourierFlag_mono (n : ℕ) : Monotone (fourierFlag n) := by
  intro k l hkl
  cases k with
  | zero => exact bot_le
  | succ k =>
    cases l with
    | zero => omega
    | succ l => exact fourierEuclideanSpace_mono n (Nat.le_of_succ_le_succ hkl)

@[simp] theorem fourierFlag_top (n : ℕ) : fourierFlag n (n + 1) = ⊤ :=
  fourierEuclideanSpace_eq_top (le_refl n)

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.Walsh. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.PolynomialDegree (OAI/Combinatorics/GotsmanLinial/PolynomialDegree.lean). -/
-- Modified for Lean 4.33.1 compatibility: import paths and conditional rewrite lemma names.

namespace OAI

/-!
# Polynomial degree and the Walsh filtration

The polynomial lemmas concern real multilinear
`MvPolynomial`s. Restriction to the cube is justified by an explicit monomial
expansion rather than assumed as an alternate polynomial representation.
-/

open scoped BigOperators symmDiff

namespace LeanBlast.GotsmanLinial

noncomputable section

variable {n d : ℕ}

/-- Adding a constant preserves the multilinearity condition. -/
theorem IsMultilinear.add_C {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) (c : ℝ) : IsMultilinear (p + MvPolynomial.C c) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  · exact hp m hm i
  · have hm0 : m = 0 := by
      by_cases hc : c = 0
      · simp [hc] at hm
      · simpa [MvPolynomial.support_C, hc] using hm
    simp [hm0]

/-- Adding a constant cannot violate an existing total-degree upper bound. -/
theorem totalDegree_add_C_le {p : MvPolynomial (Fin n) ℝ}
    (hd : p.totalDegree ≤ d) (c : ℝ) :
    (p + MvPolynomial.C c).totalDegree ≤ d := by
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hd (by simp))

/-- Every exponent occurring in a supported multilinear monomial is one. -/
theorem IsMultilinear.exponent_eq_one {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) {m : Fin n →₀ ℕ} (hm : m ∈ p.support)
    {i : Fin n} (hi : i ∈ m.support) : m i = 1 := by
  exact Nat.le_antisymm (hp m hm i)
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

/-- A supported monomial has no more variables than the polynomial's total
degree. This estimate does not require multilinearity. -/
theorem monomial_support_card_le_totalDegree {p : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree := by
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ m.support, m i := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

/-- Faithful evaluation of a multilinear polynomial as products over
the supports of its monomials. -/
theorem polynomialValue_eq_multilinear_expansion {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) (x : Cube n) :
    polynomialValue p x =
      ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, cubeCoord x i := by
  classical
  unfold polynomialValue
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [hp.exponent_eq_one hm hi, pow_one]

/-- The same faithful expansion, with values regarded as complex numbers. -/
theorem polynomialValue_walsh_expansion {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) (x : Cube n) :
    (polynomialValue p x : ℂ) =
      ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) * walshChar m.support x := by
  rw [polynomialValue_eq_multilinear_expansion hp]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, walshChar]

/-- A character of degree at most `d` belongs to the corresponding filtration. -/
theorem walshChar_mem_fourierSpace {S : Finset (Fin n)} (hS : S.card ≤ d) :
    walshChar S ∈ fourierSpace n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- The exact polynomial bridge into the complex Walsh filtration. -/
theorem polynomialValue_mem_fourierSpace {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) :
    (fun x => (polynomialValue p x : ℂ)) ∈ fourierSpace n d := by
  classical
  have hsum : (∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) • walshChar m.support) ∈
      fourierSpace n d := by
    apply Submodule.sum_mem
    intro m hm
    exact Submodule.smul_mem _ _
      (walshChar_mem_fourierSpace ((monomial_support_card_le_totalDegree hm).trans hd))
  convert hsum using 1
  ext x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    polynomialValue_walsh_expansion hp x

/-- Complex conjugation preserves Fourier degree, since each character is real. -/
theorem fourierSpace_star {a : Cube n → ℂ} (ha : a ∈ fourierSpace n d) :
    star a ∈ fourierSpace n d := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      have hstar : star (walshChar S) = walshChar S := by
        ext x
        exact star_walshChar S x
      rw [hstar]
      exact walshChar_mem_fourierSpace hS
  | zero => simpa only [star_zero] using (fourierSpace n d).zero_mem
  | add a b _ _ ha hb =>
      simpa only [star_add] using (fourierSpace n d).add_mem ha hb
  | smul c a _ ha =>
      simpa only [star_smul] using (fourierSpace n d).smul_mem (star c) ha

/-- The filtration is multiplicative. The symmetric difference of two index
sets has cardinality at most the sum of their cardinalities. -/
theorem fourierSpace_mul {r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpace n s) :
    a * b ∈ fourierSpace n (r + s) := by
  classical
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨T, hT, rfl⟩ := hb
      have hST : (S ∆ T).card ≤ r + s :=
        (Finset.card_le_card Finset.symmDiff_subset_union).trans
          ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
      convert walshChar_mem_fourierSpace hST using 1
      ext x
      exact walshChar_mul S T x
  | zero_left b hb => simp
  | zero_right a ha => simp
  | add_left a b c _ _ _ ha hb =>
      simpa only [add_mul] using (fourierSpace n (r + s)).add_mem ha hb
  | add_right a b c _ _ _ ha hb =>
      simpa only [mul_add] using (fourierSpace n (r + s)).add_mem ha hb
  | smul_left c a b _ _ hab =>
      simpa only [smul_mul_assoc] using (fourierSpace n (r + s)).smul_mem c hab
  | smul_right c a b _ _ hab =>
      simpa only [mul_smul_comm] using (fourierSpace n (r + s)).smul_mem c hab

/-- The precise multiplication-conjugation rule used in the weighted pairing. -/
theorem fourierSpace_conj_mul {r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpace n s) :
    (fun x => star (b x) * a x) ∈ fourierSpace n (r + s) := by
  simpa only [Nat.add_comm, Pi.mul_def, Pi.star_def] using
    fourierSpace_mul (fourierSpace_star hb) ha

/-- Multiplication by one cube coordinate raises the degree by at most one. -/
theorem cubeCoord_mul_mem_fourierSpace {r : ℕ} {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (i : Fin n) :
    (fun x => (cubeCoord x i : ℂ) * a x) ∈ fourierSpace n (r + 1) := by
  have hi : walshChar {i} ∈ fourierSpace n 1 :=
    walshChar_mem_fourierSpace (by simp)
  have h := fourierSpace_mul hi ha
  rw [Nat.add_comm] at h
  convert h using 1
  ext x
  simp only [Pi.mul_apply, walshChar_singleton]

/-- Functions whose Walsh support starts in degree `k`. -/
def fourierSpaceFrom (n k : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ (walshChar '' {S : Finset (Fin n) | k ≤ S.card})

theorem walshChar_mem_fourierSpaceFrom {S : Finset (Fin n)} (hS : d ≤ S.card) :
    walshChar S ∈ fourierSpaceFrom n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Full parity complements character index sets, taking low degree `d` to
Fourier support in degrees at least `n - d`. -/
theorem parity_mul_mem_fourierSpaceFrom {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n d) :
    (fun x => walshChar Finset.univ x * a x) ∈ fourierSpaceFrom n (n - d) := by
  classical
  change walshChar Finset.univ * a ∈ fourierSpaceFrom n (n - d)
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      have hSc : n - d ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        simpa using Nat.sub_le_sub_left hS n
      convert walshChar_mem_fourierSpaceFrom hSc using 1
      ext x
      exact walshChar_univ_mul S x
  | zero => simp
  | add a b _ _ ha hb =>
      simpa only [mul_add] using (fourierSpaceFrom n (n - d)).add_mem ha hb
  | smul c a _ ha =>
      simpa only [mul_smul_comm] using (fourierSpaceFrom n (n - d)).smul_mem c ha

/-- Low and high Fourier support with a strict gap have zero counting pairing.
There is no conjugation in this formulation because Walsh characters are real;
it applies directly to the product appearing in the weighted proof. -/
theorem sum_mul_eq_zero_of_fourier_separated {r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpaceFrom n s) (hrs : r < s) :
    (∑ x : Cube n, a x * b x) = 0 := by
  classical
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨T, hT, rfl⟩ := hb
      have hne : S ≠ T := by
        intro h
        subst T
        exact (not_lt_of_ge (hT.trans hS)) hrs
      simpa only [star_walshChar, if_neg hne] using walshChar_orthogonality S T
  | zero_left b hb => simp
  | zero_right a ha => simp
  | add_left a b c _ _ _ ha hb =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | add_right a b c _ _ _ ha hb =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
  | smul_left c a b _ _ hab =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_zero] using
        congrArg (fun z : ℂ => c * z) hab
  | smul_right c a b _ _ hab =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, mul_zero] using
        congrArg (fun z : ℂ => c * z) hab

/-- The polynomial has high Fourier support after multiplication by
full parity, with no alternate polynomial-class assumption. -/
theorem parity_polynomialValue_mem_fourierSpaceFrom {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) :
    (fun x => walshChar Finset.univ x * (polynomialValue p x : ℂ)) ∈
      fourierSpaceFrom n (n - d) :=
  parity_mul_mem_fourierSpaceFrom (polynomialValue_mem_fourierSpace hp hd)

/-- Every Fourier coefficient below `n - d` of the parity-transformed
polynomial vanishes. -/
theorem parity_polynomialValue_low_coefficient_eq_zero {p : MvPolynomial (Fin n) ℝ}
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) {S : Finset (Fin n)}
    (hS : S.card < n - d) :
    walshCoefficientLinear S
      (fun x => walshChar Finset.univ x * (polynomialValue p x : ℂ)) = 0 := by
  have h := sum_mul_eq_zero_of_fourier_separated
    (walshChar_mem_fourierSpace (Nat.le_refl S.card))
    (parity_polynomialValue_mem_fourierSpaceFrom hp hd) hS
  simpa only [walshCoefficientLinear, LinearMap.coe_mk, AddHom.coe_mk, star_walshChar] using h

end

end LeanBlast.GotsmanLinial

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.PolynomialDegree. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.SignParity (OAI/Combinatorics/GotsmanLinial/SignParity.lean). -/
namespace OAI

/-!
# Removing threshold zeros and turning sensitive edges into constant-sign edges

All graph pairs are ordered. The cube coordinates are the real
signs encoded by `Bool` in the public statement.
-/

open scoped BigOperators

namespace LeanBlast.GotsmanLinial

/-- Full parity, with values in the reals. -/
noncomputable def fullParity {n : ℕ} (x : Cube n) : ℝ :=
  ∏ i : Fin n, cubeCoord x i

/-- Two cube vertices differ by a single coordinate flip. -/
def CubeAdjacent {n : ℕ} (x y : Cube n) : Prop :=
  ∃ i : Fin n, flip i x = y

/-- All ordered pairs of neighboring vertices. -/
noncomputable def orderedNeighborPairs (n : ℕ) : Finset (Cube n × Cube n) := by
  classical
  exact Finset.univ.filter fun e => hammingDist e.1 e.2 = 1

/-- Ordered neighboring pairs at which a real function has equal values. -/
noncomputable def orderedConstantEdges {n : ℕ} (h : Cube n → ℝ) :
    Finset (Cube n × Cube n) := by
  classical
  exact (orderedNeighborPairs n).filter fun e => h e.1 = h e.2

private theorem exists_pos_lt_finset {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ s, 0 < a x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε < a x := by
  classical
  revert ha
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, by norm_num, by simp⟩
  | @insert x s hx ih =>
      intro ha
      obtain ⟨ε, hε, hεa⟩ := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
      have hax : 0 < a x := ha x (Finset.mem_insert_self x s)
      refine ⟨min ε (a x / 2), lt_min hε (by linarith), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (hεa y hy)

/-- A positive constant removes all zeros of a real function on a finite set
without changing its threshold signs, including the convention `sign(0)=1`. -/
theorem exists_pos_shift_nonzero_preserves_sign {α : Type*} [Fintype α]
    (v : α → ℝ) : ∃ ε : ℝ, 0 < ε ∧ (∀ x, v x + ε ≠ 0) ∧
      (∀ x, thresholdSign (v x + ε) = thresholdSign (v x)) := by
  classical
  let a : α → ℝ := fun x => if v x < 0 then -v x else 1
  have ha : ∀ x ∈ (Finset.univ : Finset α), 0 < a x := by
    intro x _
    by_cases hx : v x < 0
    · simp [a, hx, neg_pos.mpr hx]
    · simp [a, hx]
  obtain ⟨ε, hε, hεa⟩ := exists_pos_lt_finset Finset.univ a ha
  have hneg : ∀ x, v x < 0 → v x + ε < 0 := by
    intro x hx
    have he : ε < -v x := by simpa [a, hx] using hεa x (Finset.mem_univ x)
    linarith
  refine ⟨ε, hε, ?_, ?_⟩
  · intro x
    by_cases hx : v x < 0
    · exact ne_of_lt (hneg x hx)
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (le_of_not_gt hx) hε)
  · intro x
    by_cases hx : v x < 0
    · simp [thresholdSign, not_le.mpr hx, not_le.mpr (hneg x hx)]
    · have hv : 0 ≤ v x := le_of_not_gt hx
      simp [thresholdSign, hv, add_nonneg hv hε.le]

@[simp] theorem fullParity_sq {n : ℕ} (x : Cube n) : fullParity x ^ 2 = 1 := by
  rw [fullParity, ← Finset.prod_pow]
  simp

theorem fullParity_cases {n : ℕ} (x : Cube n) :
    fullParity x = 1 ∨ fullParity x = -1 :=
  sq_eq_one_iff.mp (fullParity_sq x)

/-- Reversing one coordinate reverses full parity. -/
@[simp] theorem fullParity_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    fullParity (flip i x) = -fullParity x := by
  classical
  have hc : cubeCoord (flip i x) = Function.update (cubeCoord x) i (-cubeCoord x i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [cubeCoord_flip_ne x i j hj, Function.update_of_ne hj]
  unfold fullParity
  rw [hc, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, neg_mul,
    Finset.mul_prod_erase Finset.univ (cubeCoord x) (Finset.mem_univ i)]

@[simp] theorem hammingDist_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    hammingDist x (flip i x) = 1 := by
  classical
  have hset : (Finset.univ.filter fun j => x j ≠ flip i x j) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      cases hx : x i <;> simp [flip, hx]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp [flip, hj]
  simp only [hammingDist, hset, Finset.card_singleton]

/-- The flip definition of adjacency agrees with Hamming distance one. -/
theorem adjacent_iff_hammingDist_eq_one {n : ℕ} (x y : Cube n) :
    CubeAdjacent x y ↔ hammingDist x y = 1 := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    exact hammingDist_flip i x
  · intro hxy
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hxy
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      have hmem : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [hi]; simp
      have hneq : x i ≠ y i := (Finset.mem_filter.mp hmem).2
      rw [flip_apply_same]
      cases hx : x i <;> cases hy : y i <;> simp_all
    · have heq : x j = y j := by
        by_contra hneq
        have hmem : j ∈ Finset.univ.filter (fun j => x j ≠ y j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩
        rw [hi] at hmem
        exact hj (Finset.mem_singleton.mp hmem)
      rw [flip_apply_ne i x j hj, heq]

/-- A vertex and a direction identify a unique ordered cube edge. -/
def directedEdgeEmbedding (n : ℕ) : (Fin n × Cube n) ↪ (Cube n × Cube n) where
  toFun e := (e.2, flip e.1 e.2)
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ heq
    have hxy : x = y := congrArg Prod.fst heq
    subst y
    have hij : i = j := flip_injective_direction x (congrArg Prod.snd heq)
    subst j
    rfl

theorem orderedNeighborPairs_eq_map {n : ℕ} :
    orderedNeighborPairs n = Finset.univ.map (directedEdgeEmbedding n) := by
  classical
  ext e
  constructor
  · intro he
    have hd : hammingDist e.1 e.2 = 1 := (Finset.mem_filter.mp he).2
    obtain ⟨i, hi⟩ := (adjacent_iff_hammingDist_eq_one e.1 e.2).mpr hd
    exact Finset.mem_map.mpr ⟨(i, e.1), Finset.mem_univ _, Prod.ext rfl hi⟩
  · intro he
    obtain ⟨⟨i, x⟩, _, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_flip i x⟩

/-- The `n * 2^n` count includes both orientations of every cube edge. -/
theorem card_orderedNeighborPairs (n : ℕ) :
    (orderedNeighborPairs n).card = n * 2 ^ n := by
  rw [orderedNeighborPairs_eq_map]
  simp

theorem card_orderedConstantEdges {n : ℕ} (h : Cube n → ℝ) :
    (orderedConstantEdges h).card =
      ∑ i : Fin n, (Finset.univ.filter fun x => h x = h (flip i x)).card := by
  classical
  unfold orderedConstantEdges
  rw [orderedNeighborPairs_eq_map, Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter fun e : Fin n × Cube n => h e.2 = h (flip e.1 e.2)).card = _
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_prod_type _

/-- Twisting a sign-valued function by parity changes sensitivity into
equality across a coordinate flip. -/
theorem parity_twist_eq_iff {n : ℕ} {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n) (x : Cube n) :
    fullParity x * f x = fullParity (flip i x) * f (flip i x) ↔
      f x ≠ f (flip i x) := by
  rw [fullParity_flip]
  rcases fullParity_cases x with hp | hp <;>
    rcases hf x with hx | hx <;>
    rcases hf (flip i x) with hy | hy <;> norm_num [hp, hx, hy]

theorem parity_twist_cases {n : ℕ} {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (x : Cube n) :
    fullParity x * f x = 1 ∨ fullParity x * f x = -1 := by
  rcases fullParity_cases x with hp | hp <;>
    rcases hf x with hx | hx <;> simp [hp, hx]

theorem card_orderedConstantEdges_parity {n : ℕ} {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (orderedConstantEdges (fun x => fullParity x * f x)).card = sensitiveEdgeCount f := by
  classical
  rw [card_orderedConstantEdges]
  unfold sensitiveEdgeCount
  apply Finset.sum_congr rfl
  intro i _
  unfold sensitiveVertices
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  exact parity_twist_eq_iff hf i x

/-- Exact uniform normalization: both sides count each sensitive undirected
edge twice, once in each direction. -/
theorem averageSensitivity_eq_parity_edges {n : ℕ} {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    averageSensitivity f =
      ((orderedConstantEdges (fun x => fullParity x * f x)).card : ℝ) / (2 : ℝ) ^ n := by
  rw [averageSensitivity_eq_count, card_orderedConstantEdges_parity hf]

theorem polynomialThreshold_sensitivity_eq_parity_edges {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    averageSensitivity (polynomialThreshold p) =
      ((orderedConstantEdges (fun x => fullParity x * polynomialThreshold p x)).card : ℝ) /
        (2 : ℝ) ^ n :=
  averageSensitivity_eq_parity_edges (fun x => thresholdSign_cases (polynomialValue p x))

/-- The real parity used for threshold signs is exactly the full complex
Walsh character under the standard real embedding. -/
@[simp] theorem ofReal_fullParity {n : ℕ} (x : Cube n) :
    (fullParity x : ℂ) = walshChar Finset.univ x := by
  simp only [fullParity, Complex.ofReal_prod, walshChar]

@[simp] theorem polynomialValue_add_C {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (ε : ℝ) (x : Cube n) :
    polynomialValue (p + MvPolynomial.C ε) x = polynomialValue p x + ε := by
  simp [polynomialValue]

/-- The zero-removal reduction preserves multilinearity, the degree bound,
and the entire threshold function. -/
theorem exists_nonzero_polynomial_same_threshold {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      IsMultilinear q ∧ q.totalDegree ≤ d ∧
        (∀ x : Cube n, polynomialValue q x ≠ 0) ∧
        polynomialThreshold q = polynomialThreshold p := by
  obtain ⟨ε, _hε, hnonzero, hsign⟩ :=
    exists_pos_shift_nonzero_preserves_sign (polynomialValue p)
  refine ⟨p + MvPolynomial.C ε, hp.add_C ε, totalDegree_add_C_le hd ε, ?_, ?_⟩
  · intro x
    simpa only [polynomialValue_add_C] using hnonzero x
  · funext x
    simpa only [polynomialThreshold, polynomialValue_add_C] using hsign x

end LeanBlast.GotsmanLinial

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.SignParity. -/
/- Begin source module OAI.Combinatorics.GotsmanLinial.ProjectionTrace (OAI/Combinatorics/GotsmanLinial/ProjectionTrace.lean). -/
namespace OAI

/-!
# Traces of actual orthogonal projections

The trace calculation uses the algebraic theorem for a projection onto a
submodule. In particular, no spectral decomposition or matrix norm instance
is needed. Matrix transport is valid in every basis, and hence in the
orthonormal basis used for the weighted grading.
-/

noncomputable section

namespace LeanBlast.GotsmanLinial

section General

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The actual orthogonal projection is algebraically a projection onto its
specified submodule. -/
theorem starProjection_isProj (K : Submodule 𝕜 E) :
    LinearMap.IsProj K K.starProjection.toLinearMap where
  map_mem := K.starProjection_apply_mem
  map_id := fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx

/-- The trace of the actual orthogonal projection is the dimension of its range. -/
theorem trace_starProjection (K : Submodule 𝕜 E) :
    LinearMap.trace 𝕜 E K.starProjection.toLinearMap = (Module.finrank 𝕜 K : 𝕜) :=
  (starProjection_isProj K).trace

variable [Fintype ι] [DecidableEq ι]

/-- The matrix trace of an orthogonal projection is independent of the chosen basis. -/
theorem trace_toMatrix_starProjection (b : Module.Basis ι 𝕜 E) (K : Submodule 𝕜 E) :
    Matrix.trace (LinearMap.toMatrix b b K.starProjection.toLinearMap) =
      (Module.finrank 𝕜 K : 𝕜) := by
  rw [← LinearMap.trace_eq_matrix_trace 𝕜 b, trace_starProjection]

/-- The orthonormal matrix representation used by the grading has the correct trace. -/
theorem trace_toMatrixOrthonormal_starProjection (b : OrthonormalBasis ι 𝕜 E)
    (K : Submodule 𝕜 E) :
    Matrix.trace (LinearMap.toMatrixOrthonormal b K.starProjection.toLinearMap) =
      (Module.finrank 𝕜 K : 𝕜) :=
  trace_toMatrix_starProjection b.toBasis K

end General

section Complex

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

/-- The real trace required by Hilbert--Schmidt block-mass computations. -/
theorem re_trace_toMatrixOrthonormal_starProjection (b : OrthonormalBasis ι ℂ E)
    (K : Submodule ℂ E) :
    (Matrix.trace (LinearMap.toMatrixOrthonormal b K.starProjection.toLinearMap)).re =
      (Module.finrank ℂ K : ℝ) := by
  rw [trace_toMatrixOrthonormal_starProjection]
  simp

end Complex

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.ProjectionTrace. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.WalshDimensions (OAI/Combinatorics/GotsmanLinial/WalshDimensions.lean). -/
namespace OAI

/-!
Dimensions of the Walsh degree filtration, derived from the
linear independence of the concrete characters.
-/

noncomputable section

open scoped BigOperators
open Module

namespace LeanBlast.GotsmanLinial

/-- Count low-degree character indices by partitioning them according to cardinality. -/
theorem card_finset_card_le (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card ≤ k} =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  let e : {S : Finset (Fin n) // S.card ≤ k} ≃
      (Σ j : Fin (k + 1), {S : Finset (Fin n) // S.card = j.val}) := {
    toFun := fun S => ⟨⟨S.val.card, Nat.lt_succ_of_le S.property⟩, ⟨S.val, rfl⟩⟩
    invFun := fun a => ⟨a.2.val, by
      rw [a.2.property]
      exact Nat.le_of_lt_succ a.1.isLt⟩
    left_inv := fun S => by rfl
    right_inv := fun a => by
      rcases a with ⟨⟨j, hj⟩, ⟨S, hS⟩⟩
      dsimp at hS
      subst j
      rfl
  }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range _ _

/-- The dimension of the degree-`k` Fourier subspace is the number of indices of
cardinality at most `k`. This formula remains valid beyond the saturated stage. -/
theorem fourierSpace_finrank (n k : ℕ) :
    finrank ℂ (fourierSpace n k) = ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  rw [fourierSpace, Set.image_eq_range]
  calc
    _ = Fintype.card {S : Finset (Fin n) // S.card ≤ k} := by
      exact finrank_span_eq_card ((walshChar_linearIndependent n).comp
        (Subtype.val : {S : Finset (Fin n) // S.card ≤ k} → Finset (Fin n))
        Subtype.val_injective)
    _ = _ := card_finset_card_le n k

/-- Each new degree contributes exactly the next binomial multiplicity. -/
theorem fourierSpace_finrank_add (n k : ℕ) :
    finrank ℂ (fourierSpace n k) + n.choose (k + 1) =
      finrank ℂ (fourierSpace n (k + 1)) := by
  simp only [fourierSpace_finrank]
  exact (Finset.sum_range_succ (fun j => n.choose j) (k + 1)).symm

theorem fourierSpace_finrank_sub (n k : ℕ) :
    finrank ℂ (fourierSpace n (k + 1)) - finrank ℂ (fourierSpace n k) =
      n.choose (k + 1) := by
  rw [← fourierSpace_finrank_add]
  exact Nat.add_sub_cancel_left _ _

@[simp] theorem fourierSpace_zero_finrank (n : ℕ) :
    finrank ℂ (fourierSpace n 0) = 1 := by
  simp [fourierSpace_finrank]

/-- At or above degree `n`, the Fourier space has the full cube dimension. -/
theorem fourierSpace_finrank_of_le {n k : ℕ} (hnk : n ≤ k) :
    finrank ℂ (fourierSpace n k) = 2 ^ n := by
  rw [fourierSpace_eq_top hnk, finrank_top]
  simp [Module.finrank_fintype_fun_eq_card]

/-- Arbitrary invertible linear changes of coordinates preserve every Fourier dimension. -/
theorem map_fourierSpace_finrank {E : Type*} [AddCommGroup E] [Module ℂ E]
    (n k : ℕ) (D : (Cube n → ℂ) ≃ₗ[ℂ] E) :
    finrank ℂ ((fourierSpace n k).map D.toLinearMap) =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  rw [D.finrank_map_eq, fourierSpace_finrank]

/-- Passing to the counting Euclidean Hilbert space changes no dimensions. -/
theorem fourierEuclideanSpace_finrank (n k : ℕ) :
    finrank ℂ (fourierEuclideanSpace n k) =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  exact map_fourierSpace_finrank n k (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm

/-- With the bottom stage inserted, stage `k` contains exactly degrees below `k`. -/
theorem fourierFlag_finrank (n k : ℕ) :
    finrank ℂ (fourierFlag n k) = ∑ j ∈ Finset.range k, n.choose j := by
  cases k with
  | zero =>
      rw [fourierFlag_zero, finrank_bot]
      simp
  | succ k => exact fourierEuclideanSpace_finrank n k

/-- The degree-`k` layer has the prescribed binomial dimension increment. -/
theorem fourierFlag_finrank_add (n k : ℕ) :
    finrank ℂ (fourierFlag n k) + n.choose k =
      finrank ℂ (fourierFlag n (k + 1)) := by
  simp only [fourierFlag_finrank]
  exact (Finset.sum_range_succ (fun j => n.choose j) k).symm

theorem fourierFlag_finrank_sub (n k : ℕ) :
    finrank ℂ (fourierFlag n (k + 1)) - finrank ℂ (fourierFlag n k) =
      n.choose k := by
  rw [← fourierFlag_finrank_add]
  exact Nat.add_sub_cancel_left _ _

/-- Any invertible weight preserves the dimensions of all stages of the Euclidean flag. -/
theorem map_fourierFlag_finrank (n k : ℕ)
    (D : EuclideanSpace ℂ (Cube n) ≃ₗ[ℂ] EuclideanSpace ℂ (Cube n)) :
    finrank ℂ ((fourierFlag n k).map D.toLinearMap) =
      ∑ j ∈ Finset.range k, n.choose j := by
  rw [D.finrank_map_eq, fourierFlag_finrank]

/-- In particular, an invertible weight preserves each binomial dimension increment. -/
theorem map_fourierFlag_finrank_add (n k : ℕ)
    (D : EuclideanSpace ℂ (Cube n) ≃ₗ[ℂ] EuclideanSpace ℂ (Cube n)) :
    finrank ℂ ((fourierFlag n k).map D.toLinearMap) + n.choose k =
      finrank ℂ ((fourierFlag n (k + 1)).map D.toLinearMap) := by
  rw [D.finrank_map_eq, D.finrank_map_eq]
  exact fourierFlag_finrank_add n k

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.WalshDimensions. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.WeightedGrading (OAI/Combinatorics/GotsmanLinial/WeightedGrading.lean). -/
namespace OAI

/-!
# The actual weighted orthogonal grading of the cube

The construction first orthogonalizes an arbitrary finite flag of subspaces.
It then transports the concrete Walsh flag by the invertible square-root
weight and takes the orthogonal projections in the counting Hilbert space.
The resulting matrices are proved to form an orthogonal decomposition of
the identity with the prescribed binomial multiplicities.
-/

noncomputable section

open scoped BigOperators
open Module

namespace LeanBlast.GotsmanLinial

section FiniteFlag

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

local instance : CompleteSpace E := FiniteDimensional.complete 𝕜 E

/-- The new orthogonal layer appearing between two consecutive stages of a flag. -/
def flagLayer (K : ℕ → Submodule 𝕜 E) (k : ℕ) : Submodule 𝕜 E :=
  K (k + 1) ⊓ (K k)ᗮ

/-- The actual orthogonal projection onto a layer of a finite-dimensional flag. -/
def flagProjection (K : ℕ → Submodule 𝕜 E) (k : ℕ) : E →L[𝕜] E :=
  (flagLayer K k).starProjection

omit [FiniteDimensional 𝕜 E] in
theorem flagLayer_le_next (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    flagLayer K k ≤ K (k + 1) := inf_le_left

omit [FiniteDimensional 𝕜 E] in
theorem flagLayer_le_prev_orthogonal (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    flagLayer K k ≤ (K k)ᗮ := inf_le_right

theorem flagLayer_sup_prev (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    K k ⊔ flagLayer K k = K (k + 1) := by
  simpa only [flagLayer, inf_comm] using
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hK (Nat.le_succ k))

theorem flagLayer_finrank_add (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    finrank 𝕜 (K k) + finrank 𝕜 (flagLayer K k) = finrank 𝕜 (K (k + 1)) := by
  change finrank 𝕜 (K k) + finrank 𝕜 (K (k + 1) ⊓ (K k)ᗮ : Submodule 𝕜 E) = _
  rw [inf_comm]
  exact Submodule.finrank_add_inf_finrank_orthogonal (hK (Nat.le_succ k))

theorem flagLayer_finrank (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    finrank 𝕜 (flagLayer K k) = finrank 𝕜 (K (k + 1)) - finrank 𝕜 (K k) := by
  have h := flagLayer_finrank_add K hK k
  omega

omit [FiniteDimensional 𝕜 E] in
theorem flagLayer_isOrtho_of_lt (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    {r s : ℕ} (hrs : r < s) : flagLayer K r ⟂ flagLayer K s := by
  apply Submodule.IsOrtho.symm
  exact (flagLayer_le_prev_orthogonal K s).trans
    (Submodule.orthogonal_le ((flagLayer_le_next K r).trans (hK hrs)))

omit [FiniteDimensional 𝕜 E] in
theorem flagLayer_isOrtho (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    {r s : ℕ} (hrs : r ≠ s) : flagLayer K r ⟂ flagLayer K s := by
  rcases lt_or_gt_of_ne hrs with h | h
  · exact flagLayer_isOrtho_of_lt K hK h
  · exact (flagLayer_isOrtho_of_lt K hK h).symm

theorem flagLayer_iSup_eq_top (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    (hzero : K 0 = ⊥) (n : ℕ) (htop : K (n + 1) = ⊤) :
    (⨆ k : Fin (n + 1), flagLayer K k.val) = ⊤ := by
  let S := ⨆ k : Fin (n + 1), flagLayer K k.val
  have hle : ∀ m, m ≤ n + 1 → K m ≤ S := by
    intro m
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      intro hm
      rw [← flagLayer_sup_prev K hK m]
      exact sup_le (ih (by omega))
        (le_iSup (fun k : Fin (n + 1) => flagLayer K k.val) ⟨m, by omega⟩)
  apply top_unique
  rw [← htop]
  exact hle (n + 1) le_rfl

omit [FiniteDimensional 𝕜 E] in
theorem flagLayer_orthogonalFamily (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    (n : ℕ) :
    OrthogonalFamily 𝕜 (fun k : Fin (n + 1) => flagLayer K k.val)
      (fun k => (flagLayer K k.val).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro r s hrs
  exact flagLayer_isOrtho K hK (fun h => hrs (Fin.ext h))

theorem flagProjection_isSelfAdjoint (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    IsSelfAdjoint (flagProjection K k) :=
  isSelfAdjoint_starProjection (flagLayer K k)

theorem flagProjection_idempotent (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    flagProjection K k * flagProjection K k = flagProjection K k :=
  (flagLayer K k).isIdempotentElem_starProjection.eq

theorem flagProjection_mul_eq_zero (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    {r s : ℕ} (hrs : r ≠ s) : flagProjection K r * flagProjection K s = 0 :=
  (flagLayer_isOrtho K hK hrs).starProjection_comp_starProjection

theorem sum_flagProjection (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    (hzero : K 0 = ⊥) (n : ℕ) (htop : K (n + 1) = ⊤) :
    (∑ k : Fin (n + 1), flagProjection K k.val) = 1 := by
  ext x
  change (∑ k : Fin (n + 1), (flagLayer K k.val).starProjection) x = x
  rw [sum_apply]
  apply (flagLayer_orthogonalFamily K hK n).sum_projection_of_mem_iSup
  rw [flagLayer_iSup_eq_top K hK hzero n htop]
  trivial

@[simp]
theorem range_flagProjection (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    (flagProjection K k).range = flagLayer K k :=
  Submodule.range_starProjection (flagLayer K k)

theorem flagProjection_apply_mem_next (K : ℕ → Submodule 𝕜 E) (k : ℕ) (x : E) :
    flagProjection K k x ∈ K (k + 1) :=
  (flagLayer K k).starProjection_apply_mem x |>.1

theorem flagProjection_apply_eq_zero_of_mem_prev (K : ℕ → Submodule 𝕜 E)
    (k : ℕ) {x : E} (hx : x ∈ K k) : flagProjection K k x = 0 := by
  have ho : x ∈ (flagLayer K k)ᗮ :=
    Submodule.orthogonal_le (flagLayer_le_prev_orthogonal K k)
      ((K k).le_orthogonal_orthogonal hx)
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho)

end FiniteFlag

section InvertibleWeights

variable {Ω : Type*} [Fintype Ω]

/-- Multiplication by pointwise nonzero coefficients is a linear equivalence. -/
def coordinateMulEquiv (a : Ω → ℂ) (ha : ∀ x, a x ≠ 0) :
    (Ω → ℂ) ≃ₗ[ℂ] (Ω → ℂ) where
  toFun f x := a x * f x
  invFun f x := (a x)⁻¹ * f x
  left_inv f := by
    funext x
    simp only [← mul_assoc, inv_mul_cancel₀ (ha x), one_mul]
  right_inv f := by
    funext x
    simp only [← mul_assoc, mul_inv_cancel₀ (ha x), one_mul]
  map_add' f g := by
    funext x
    exact mul_add _ _ _
  map_smul' c f := by
    funext x
    exact mul_left_comm _ _ _

/-- Multiplication by the square root of a strictly positive weight, in the
counting Euclidean Hilbert space. -/
def sqrtWeightEquiv (w : Ω → ℝ) (hw : ∀ x, 0 < w x) :
    EuclideanSpace ℂ Ω ≃ₗ[ℂ] EuclideanSpace ℂ Ω :=
  ((WithLp.linearEquiv 2 ℂ (Ω → ℂ)).trans
    (coordinateMulEquiv (fun x => (Real.sqrt (w x) : ℂ))
      (fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (hw x)))))).trans
    (WithLp.linearEquiv 2 ℂ (Ω → ℂ)).symm

omit [Fintype Ω] in
@[simp]
theorem sqrtWeightEquiv_apply (w : Ω → ℝ) (hw : ∀ x, 0 < w x)
    (f : EuclideanSpace ℂ Ω) (x : Ω) :
    sqrtWeightEquiv w hw f x = (Real.sqrt (w x) : ℂ) * f x := rfl

omit [Fintype Ω] in
@[simp]
theorem sqrtWeightEquiv_symm_apply (w : Ω → ℝ) (hw : ∀ x, 0 < w x)
    (f : EuclideanSpace ℂ Ω) (x : Ω) :
    (sqrtWeightEquiv w hw).symm f x = (Real.sqrt (w x) : ℂ)⁻¹ * f x := rfl

end InvertibleWeights

section Transport

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- Transport a degree flag through an invertible linear weight operator. -/
def transportFlag (D : E ≃ₗ[𝕜] E) (F : ℕ → Submodule 𝕜 E) (k : ℕ) :
    Submodule 𝕜 E := (F k).map D.toLinearMap

theorem transportFlag_monotone (D : E ≃ₗ[𝕜] E) (F : ℕ → Submodule 𝕜 E)
    (hF : Monotone F) : Monotone (transportFlag D F) := by
  intro i j hij
  exact Submodule.map_mono (hF hij)

theorem transportFlag_zero (D : E ≃ₗ[𝕜] E) (F : ℕ → Submodule 𝕜 E)
    (hF : F 0 = ⊥) : transportFlag D F 0 = ⊥ := by
  simp [transportFlag, hF]

theorem transportFlag_top (D : E ≃ₗ[𝕜] E) (F : ℕ → Submodule 𝕜 E)
    (k : ℕ) (hF : F k = ⊤) : transportFlag D F k = ⊤ := by
  simp [transportFlag, hF]

theorem transportFlag_finrank (D : E ≃ₗ[𝕜] E) (F : ℕ → Submodule 𝕜 E) (k : ℕ) :
    finrank 𝕜 (transportFlag D F k) = finrank 𝕜 (F k) :=
  D.finrank_map_eq (F k)

/-- The weighted construction preserves every prescribed dimension increment. -/
theorem transportFlag_layer_finrank [FiniteDimensional 𝕜 E] (D : E ≃ₗ[𝕜] E)
    (F : ℕ → Submodule 𝕜 E) (hF : Monotone F) (k d : ℕ)
    (hd : finrank 𝕜 (F k) + d = finrank 𝕜 (F (k + 1))) :
    finrank 𝕜 (flagLayer (transportFlag D F) k) = d := by
  have h := flagLayer_finrank_add (transportFlag D F) (transportFlag_monotone D F hF) k
  rw [transportFlag_finrank, transportFlag_finrank] at h
  omega

end Transport

section MatrixTransport

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

/-- Matrix of an actual flag-layer projection in an orthonormal basis. -/
def flagProjectionMatrix (b : OrthonormalBasis ι ℂ E)
    (K : ℕ → Submodule ℂ E) (k : ℕ) : Matrix ι ι ℂ :=
  operatorMatrix b (flagProjection K k)

/-- The matrix projection-family laws follow from the constructed Hilbert-space
projections, without any additional grading hypothesis. -/
theorem flagProjectionMatrix_family (b : OrthonormalBasis ι ℂ E)
    (K : ℕ → Submodule ℂ E) (hK : Monotone K) (hzero : K 0 = ⊥)
    (n : ℕ) (htop : K (n + 1) = ⊤) :
    OrthogonalProjectionFamily (fun k : Fin (n + 1) => flagProjectionMatrix b K k.val) :=
  orthogonalProjectionFamily_operatorMatrix b
    (fun k : Fin (n + 1) => flagProjection K k.val)
    (fun k => flagProjection_isSelfAdjoint K k.val)
    (fun k => flagProjection_idempotent K k.val)
    (fun _ _ hrs => flagProjection_mul_eq_zero K hK (fun h => hrs (Fin.ext h)))
    (sum_flagProjection K hK hzero n htop)

theorem trace_flagProjectionMatrix (b : OrthonormalBasis ι ℂ E)
    (K : ℕ → Submodule ℂ E) (k : ℕ) :
    Matrix.trace (flagProjectionMatrix b K k) = (finrank ℂ (flagLayer K k) : ℂ) :=
  trace_toMatrixOrthonormal_starProjection b (flagLayer K k)

theorem re_trace_flagProjectionMatrix (b : OrthonormalBasis ι ℂ E)
    (K : ℕ → Submodule ℂ E) (k : ℕ) :
    (Matrix.trace (flagProjectionMatrix b K k)).re = (finrank ℂ (flagLayer K k) : ℝ) :=
  re_trace_toMatrixOrthonormal_starProjection b (flagLayer K k)

end MatrixTransport

section WeightedCube

variable {n : ℕ}

/-- The weighted degree-`k` subspace of the counting Hilbert space. -/
def weightedFourierSpace (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierEuclideanSpace n k).map (sqrtWeightEquiv w hw).toLinearMap

/-- The weighted Fourier flag, shifted by one so that stage zero is bottom. -/
def weightedFourierFlag (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    ℕ → Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  transportFlag (sqrtWeightEquiv w hw) (fourierFlag n)

@[simp]
theorem weightedFourierFlag_zero (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    weightedFourierFlag w hw 0 = ⊥ :=
  transportFlag_zero _ _ (fourierFlag_zero n)

@[simp]
theorem weightedFourierFlag_succ (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : ℕ) :
    weightedFourierFlag w hw (k + 1) = weightedFourierSpace w hw k := rfl

theorem weightedFourierFlag_mono (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    Monotone (weightedFourierFlag w hw) :=
  transportFlag_monotone _ _ (fourierFlag_mono n)

@[simp]
theorem weightedFourierFlag_top (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    weightedFourierFlag w hw (n + 1) = ⊤ :=
  transportFlag_top _ _ _ (fourierFlag_top n)

/-- Weighting preserves the exact binomial dimensions of the orthogonal layers. -/
theorem weightedFourierFlag_layer_finrank (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : ℕ) :
    finrank ℂ (flagLayer (weightedFourierFlag w hw) k) = n.choose k :=
  transportFlag_layer_finrank (sqrtWeightEquiv w hw) (fourierFlag n)
    (fourierFlag_mono n) k (n.choose k) (fourierFlag_finrank_add n k)

/-- Actual orthogonal projection onto weighted Fourier layer `k`. -/
def weightedProjection (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : Fin (n + 1)) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  flagProjection (weightedFourierFlag w hw) k.val

/-- The projection represented in the point-mass orthonormal basis. -/
def weightedProjectionMatrix (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) : Matrix (Cube n) (Cube n) ℂ :=
  flagProjectionMatrix (EuclideanSpace.basisFun (Cube n) ℂ)
    (weightedFourierFlag w hw) k.val

theorem weightedProjection_apply_mem (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) (f : EuclideanSpace ℂ (Cube n)) :
    weightedProjection w hw k f ∈ weightedFourierSpace w hw k.val :=
  flagProjection_apply_mem_next (weightedFourierFlag w hw) k.val f

theorem weightedProjection_annihilate_prev (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) {f : EuclideanSpace ℂ (Cube n)}
    (hf : f ∈ weightedFourierFlag w hw k.val) : weightedProjection w hw k f = 0 :=
  flagProjection_apply_eq_zero_of_mem_prev (weightedFourierFlag w hw) k.val hf

theorem weightedProjectionMatrix_family (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    OrthogonalProjectionFamily (weightedProjectionMatrix w hw) :=
  flagProjectionMatrix_family (EuclideanSpace.basisFun (Cube n) ℂ)
    (weightedFourierFlag w hw) (weightedFourierFlag_mono w hw)
    (weightedFourierFlag_zero w hw) n (weightedFourierFlag_top w hw)

theorem weightedProjectionMatrix_trace (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) :
    Matrix.trace (weightedProjectionMatrix w hw k) = (n.choose k.val : ℂ) := by
  rw [weightedProjectionMatrix, trace_flagProjectionMatrix, weightedFourierFlag_layer_finrank]

theorem weightedProjectionMatrix_trace_re (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) :
    (Matrix.trace (weightedProjectionMatrix w hw k)).re = (n.choose k.val : ℝ) := by
  rw [weightedProjectionMatrix_trace]
  simp

theorem weightedProjectionMatrix_hsNormSq (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) : hsNormSq (weightedProjectionMatrix w hw k) = (n.choose k.val : ℝ) := by
  rw [hsNormSq_projection _ ((weightedProjectionMatrix_family w hw).conjTranspose_eq k)
    ((weightedProjectionMatrix_family w hw).idempotent k)]
  exact weightedProjectionMatrix_trace_re w hw k

/-- Every real diagonal multiplier commutes with the positive square-root weight. -/
theorem sqrtWeightEquiv_commute_signMultiplier
    (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (h : Cube n → ℝ)
    (f : EuclideanSpace ℂ (Cube n)) :
    signMultiplier h (sqrtWeightEquiv w hw f) =
      sqrtWeightEquiv w hw (signMultiplier h f) := by
  ext x
  simp only [signMultiplier_apply, sqrtWeightEquiv_apply]
  exact mul_left_comm _ _ _

theorem sqrtWeightEquiv_commute_coordinateMultiplier
    (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (i : Fin n)
    (f : EuclideanSpace ℂ (Cube n)) :
    coordinateMultiplier i (sqrtWeightEquiv w hw f) =
      sqrtWeightEquiv w hw (coordinateMultiplier i f) :=
  sqrtWeightEquiv_commute_signMultiplier w hw (fun x => cubeCoord x i) f

end WeightedCube

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.WeightedGrading. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.CoordinateDegree (OAI/Combinatorics/GotsmanLinial/CoordinateDegree.lean). -/
namespace OAI

/-!
# Coordinate multiplication raises the Fourier degree by at most one

The unweighted polynomial degree bound is transported to the actual diagonal matrices and continuous linear operators
on the counting-inner-product Euclidean space, including the shifted flag used
by the weighted grading construction.
-/

noncomputable section

open scoped Matrix

namespace LeanBlast.GotsmanLinial

variable {n k : ℕ}

/-- The actual coordinate-sign matrix raises the unweighted degree by at most one. -/
theorem coordinateSignMatrix_mem_fourierSpace (i : Fin n) {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n k) :
    coordinateSignMatrix i *ᵥ a ∈ fourierSpace n (k + 1) := by
  change (fun x => (coordinateSignMatrix i *ᵥ a) x) ∈ fourierSpace n (k + 1)
  simpa only [coordinateSignMatrix_mulVec] using cubeCoord_mul_mem_fourierSpace ha i

/-- The continuous coordinate multiplier has the same degree shift in Euclidean space. -/
theorem coordinateMultiplier_mem_fourierEuclideanSpace (i : Fin n)
    {a : EuclideanSpace ℂ (Cube n)} (ha : a ∈ fourierEuclideanSpace n k) :
    coordinateMultiplier i a ∈ fourierEuclideanSpace n (k + 1) := by
  apply (mem_fourierEuclideanSpace _).2
  simpa only [coordinateMultiplier_apply] using
    cubeCoord_mul_mem_fourierSpace ((mem_fourierEuclideanSpace _).1 ha) i

/-- Submodule-map form of the Euclidean coordinate-degree shift. -/
theorem coordinateMultiplier_map_fourierEuclideanSpace_le (i : Fin n) :
    (fourierEuclideanSpace n k).map (coordinateMultiplier i).toLinearMap ≤
      fourierEuclideanSpace n (k + 1) := by
  rintro a ⟨b, hb, rfl⟩
  exact coordinateMultiplier_mem_fourierEuclideanSpace i hb

/-- The shifted flag also has a one-step coordinate shift, including its bottom term. -/
theorem coordinateMultiplier_fourierFlag_shift (i : Fin n) :
    ∀ k (a : EuclideanSpace ℂ (Cube n)), a ∈ fourierFlag n k →
      coordinateMultiplier i a ∈ fourierFlag n (k + 1) := by
  intro k a ha
  cases k with
  | zero =>
      have ha0 : a = 0 := by simpa using ha
      simp [ha0]
  | succ k =>
      exact coordinateMultiplier_mem_fourierEuclideanSpace i ha

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.CoordinateDegree. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.GradingShift (OAI/Combinatorics/GotsmanLinial/GradingShift.lean). -/
namespace OAI

/-!
# A degree shift is tridiagonal in the associated orthogonal grading

These lemmas retain the degree-shift premise explicitly. The cube application
discharges it using coordinate multiplication and the weighted Fourier flag.
-/

noncomputable section

namespace LeanBlast.GotsmanLinial

section FiniteFlag

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

local instance : CompleteSpace E := FiniteDimensional.complete 𝕜 E

/-- An operator that raises the flag index by at most one has no blocks
strictly above the first off-diagonal. -/
theorem flagProjection_mul_shift_eq_zero
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (Z : E →L[𝕜] E)
    (hshift : ∀ k x, x ∈ K k → Z x ∈ K (k + 1))
    {r s : ℕ} (hrs : r + 1 < s) :
    flagProjection K s * Z * flagProjection K r = 0 := by
  ext x
  change flagProjection K s (Z (flagProjection K r x)) = 0
  apply flagProjection_apply_eq_zero_of_mem_prev
  exact hK (by omega : r + 1 + 1 ≤ s)
    (hshift (r + 1) (flagProjection K r x) (flagProjection_apply_mem_next K r x))

/-- Self-adjointness gives the other half of the band by taking adjoints. -/
theorem flagProjection_tridiagonal
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (Z : E →L[𝕜] E)
    (hZ : IsSelfAdjoint Z)
    (hshift : ∀ k x, x ∈ K k → Z x ∈ K (k + 1))
    {r s : ℕ} (hrs : r + 1 < s ∨ s + 1 < r) :
    flagProjection K s * Z * flagProjection K r = 0 := by
  rcases hrs with hrs | hsr
  · exact flagProjection_mul_shift_eq_zero K hK Z hshift hrs
  · have h := congrArg star (flagProjection_mul_shift_eq_zero K hK Z hshift hsr)
    simpa only [star_mul, star_zero, (flagProjection_isSelfAdjoint K r).star_eq,
      (flagProjection_isSelfAdjoint K s).star_eq, hZ.star_eq, mul_assoc] using h

/-- The band property is preserved by taking matrices or any other ring
representation of the operator algebra. -/
theorem map_flagProjection_tridiagonal
    {A : Type*} [Ring A] (F : (E →L[𝕜] E) →+* A)
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (Z : E →L[𝕜] E)
    (hZ : IsSelfAdjoint Z)
    (hshift : ∀ k x, x ∈ K k → Z x ∈ K (k + 1))
    {r s : ℕ} (hrs : r + 1 < s ∨ s + 1 < r) :
    F (flagProjection K s) * F Z * F (flagProjection K r) = 0 := by
  rw [← map_mul, ← map_mul, flagProjection_tridiagonal K hK Z hZ hshift hrs, map_zero]

omit [FiniteDimensional 𝕜 E] in
/-- Commutation transports a degree-shift statement through a weight map. -/
theorem shift_mem_map_of_commute
    (V : ℕ → Submodule 𝕜 E) (D Z : E →ₗ[𝕜] E)
    (hcommute : ∀ x, Z (D x) = D (Z x))
    (hshift : ∀ k x, x ∈ V k → Z x ∈ V (k + 1))
    (k : ℕ) {x : E} (hx : x ∈ (V k).map D) :
    Z x ∈ (V (k + 1)).map D := by
  rcases hx with ⟨y, hy, rfl⟩
  exact ⟨Z y, hshift k y hy, (hcommute y).symm⟩

end FiniteFlag

section MatrixFlag

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

/-- The concrete matrix form consumed by the commutator estimate. -/
theorem operatorMatrix_flagProjection_tridiagonal
    (b : OrthonormalBasis ι ℂ E)
    (K : ℕ → Submodule ℂ E) (hK : Monotone K) (Z : E →L[ℂ] E)
    (hZ : IsSelfAdjoint Z)
    (hshift : ∀ k x, x ∈ K k → Z x ∈ K (k + 1))
    (n : ℕ) (r s : Fin (n + 1))
    (hrs : r.val + 1 < s.val ∨ s.val + 1 < r.val) :
    operatorMatrix b (flagProjection K s.val) * operatorMatrix b Z *
      operatorMatrix b (flagProjection K r.val) = 0 := by
  exact map_flagProjection_tridiagonal (operatorMatrixEquiv b).toRingHom
    K hK Z hZ hshift hrs

end MatrixFlag

section WeightedCube

variable {n : ℕ}

/-- Coordinate signs commute with the actual positive square-root weight. -/
theorem coordinateMultiplier_sqrtWeight_commute
    (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (i : Fin n)
    (a : EuclideanSpace ℂ (Cube n)) :
    coordinateMultiplier i (sqrtWeightEquiv w hw a) =
      sqrtWeightEquiv w hw (coordinateMultiplier i a) := by
  ext x
  simp only [coordinateMultiplier_apply, sqrtWeightEquiv_apply]
  exact mul_left_comm _ _ _

/-- The actual weighted Fourier flag retains the one-step coordinate shift. -/
theorem coordinateMultiplier_weightedFlag_shift
    (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (i : Fin n) :
    ∀ k (a : EuclideanSpace ℂ (Cube n)),
      a ∈ transportFlag (sqrtWeightEquiv w hw) (fourierFlag n) k →
      coordinateMultiplier i a ∈
        transportFlag (sqrtWeightEquiv w hw) (fourierFlag n) (k + 1) := by
  intro k a ha
  exact shift_mem_map_of_commute (fourierFlag n) (sqrtWeightEquiv w hw).toLinearMap
    (coordinateMultiplier i).toLinearMap
    (coordinateMultiplier_sqrtWeight_commute w hw i)
    (coordinateMultiplier_fourierFlag_shift i) k ha

/-- Tridiagonality for the actually constructed weighted Fourier projections,
expressed in an arbitrary orthonormal coordinate system. -/
theorem weightedFlag_operatorMatrix_tridiagonal
    (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (b : OrthonormalBasis (Cube n) ℂ (EuclideanSpace ℂ (Cube n)))
    (i : Fin n) (r s : Fin (n + 1))
    (hrs : r.val + 1 < s.val ∨ s.val + 1 < r.val) :
    flagProjectionMatrix b (transportFlag (sqrtWeightEquiv w hw) (fourierFlag n)) s.val *
      operatorMatrix b (coordinateMultiplier i) *
      flagProjectionMatrix b (transportFlag (sqrtWeightEquiv w hw) (fourierFlag n)) r.val = 0 := by
  exact operatorMatrix_flagProjection_tridiagonal b
    (transportFlag (sqrtWeightEquiv w hw) (fourierFlag n))
    (transportFlag_monotone _ _ (fourierFlag_mono n))
    (coordinateMultiplier i) (coordinateMultiplier_isSelfAdjoint i)
    (coordinateMultiplier_weightedFlag_shift w hw i) n r s hrs

/-- The raw coordinate-sign matrices are tridiagonal for the actual weighted
Fourier projection family. There is no remaining degree-shift hypothesis. -/
theorem weightedProjectionMatrix_tridiagonal
    (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (i : Fin n) (r s : Fin (n + 1))
    (hrs : r.val + 1 < s.val ∨ s.val + 1 < r.val) :
    weightedProjectionMatrix w hw s * coordinateSignMatrix i *
      weightedProjectionMatrix w hw r = 0 := by
  simpa only [weightedProjectionMatrix, weightedFourierFlag, coordinateMultiplier,
    signMultiplier, operatorMatrix_toEuclideanCLM, coordinateSignMatrix] using
    weightedFlag_operatorMatrix_tridiagonal w hw
      (EuclideanSpace.basisFun (Cube n) ℂ) i r s hrs

end WeightedCube

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.GradingShift. -/

/- Begin source module OAI.Combinatorics.GotsmanLinial.BlockVanishing (OAI/Combinatorics/GotsmanLinial/BlockVanishing.lean). -/
namespace OAI

/-!
# Vanishing of low antidiagonal blocks

The geometric step is reduced to an explicit finite sum: multiplication on
both sides by the square root of a positive weight turns the weighted pairing
into a Fourier pairing against the signed weight.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace LeanBlast.GotsmanLinial

/-- The threshold convention at zero is compatible with the signed absolute
value identity used to build the weighted grading. -/
theorem abs_mul_thresholdSign (t : ℝ) : |t| * thresholdSign t = t := by
  by_cases ht : 0 ≤ t
  · simp [thresholdSign, ht, abs_of_nonneg ht]
  · simp [thresholdSign, ht, abs_of_neg (lt_of_not_ge ht)]

/-- If the image of one subspace under an operator is orthogonal to a second
subspace, the corresponding projection block vanishes. -/
theorem projectionBlock_eq_zero_of_pairing
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (H : E →L[𝕜] E)
    (hpair : ∀ u ∈ U, ∀ v ∈ V, inner 𝕜 v (H u) = 0) :
    V.starProjection * H * U.starProjection = 0 := by
  ext x
  change V.starProjection (H (U.starProjection x)) = 0
  apply (Submodule.starProjection_apply_eq_zero_iff V).mpr
  intro v hv
  exact hpair _ (U.starProjection_apply_mem x) v hv

/-- Lift an orthogonality calculation on preimages through a common linear map
to a zero block between subspaces of its images. -/
theorem projectionBlock_eq_zero_of_map_pairing
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (A B U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (D : E →ₗ[𝕜] E) (H : E →L[𝕜] E)
    (hU : U ≤ A.map D) (hV : V ≤ B.map D)
    (hpair : ∀ a ∈ A, ∀ b ∈ B, inner 𝕜 (D b) (H (D a)) = 0) :
    V.starProjection * H * U.starProjection = 0 := by
  apply projectionBlock_eq_zero_of_pairing U V H
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := hU hu
  obtain ⟨b, hb, rfl⟩ := hV hv
  exact hpair a ha b hb

/-- The finite pairing identity underlying the low antidiagonal cutoff.
The norm and inner product are the counting Euclidean ones. -/
theorem sqrtWeight_inner_eq_sum
    {Ω : Type*} [Fintype Ω]
    (w h : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (D : EuclideanSpace ℂ Ω →ₗ[ℂ] EuclideanSpace ℂ Ω)
    (hD : ∀ a x, D a x = (Real.sqrt (w x) : ℂ) * a x)
    (H : EuclideanSpace ℂ Ω →L[ℂ] EuclideanSpace ℂ Ω)
    (hH : ∀ a x, H a x = (h x : ℂ) * a x)
    (a b : EuclideanSpace ℂ Ω) :
    inner ℂ (D b) (H (D a)) =
      ∑ x, star (b x) * a x * ((w x : ℂ) * (h x : ℂ)) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [RCLike.inner_apply', hH, hD, hD]
  calc
    star ((Real.sqrt (w x) : ℂ) * b x) *
        ((h x : ℂ) * ((Real.sqrt (w x) : ℂ) * a x)) =
      star (b x) * a x *
        (((Real.sqrt (w x) : ℂ) * (Real.sqrt (w x) : ℂ)) * (h x : ℂ)) := by
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
    _ = star (b x) * a x * ((w x : ℂ) * (h x : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw x)]

/-- Replace the weight times the diagonal sign by the actual signed weight. -/
theorem sqrtWeight_inner_eq_sum_signedWeight
    {Ω : Type*} [Fintype Ω]
    (w h : Ω → ℝ) (q : Ω → ℂ) (hw : ∀ x, 0 ≤ w x)
    (hwq : ∀ x, (w x : ℂ) * (h x : ℂ) = q x)
    (D : EuclideanSpace ℂ Ω →ₗ[ℂ] EuclideanSpace ℂ Ω)
    (hD : ∀ a x, D a x = (Real.sqrt (w x) : ℂ) * a x)
    (H : EuclideanSpace ℂ Ω →L[ℂ] EuclideanSpace ℂ Ω)
    (hH : ∀ a x, H a x = (h x : ℂ) * a x)
    (a b : EuclideanSpace ℂ Ω) :
    inner ℂ (D b) (H (D a)) = ∑ x, star (b x) * a x * q x := by
  rw [sqrtWeight_inner_eq_sum w h hw D hD H hH]
  simp only [hwq]

/-- High Fourier support of the signed weight kills every pairing whose two
unweighted degrees have smaller total degree. -/
theorem sqrtWeight_pairing_eq_zero_of_fourier_separation
    {n r s k : ℕ} (w h : Cube n → ℝ) (q : Cube n → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hwq : ∀ x, (w x : ℂ) * (h x : ℂ) = q x)
    (D : EuclideanSpace ℂ (Cube n) →ₗ[ℂ] EuclideanSpace ℂ (Cube n))
    (hD : ∀ a x, D a x = (Real.sqrt (w x) : ℂ) * a x)
    (H : EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n))
    (hH : ∀ a x, H a x = (h x : ℂ) * a x)
    (a b : EuclideanSpace ℂ (Cube n))
    (ha : WithLp.ofLp a ∈ fourierSpace n r)
    (hb : WithLp.ofLp b ∈ fourierSpace n s)
    (hq : q ∈ fourierSpaceFrom n k) (hrs : r + s < k) :
    inner ℂ (D b) (H (D a)) = 0 := by
  rw [sqrtWeight_inner_eq_sum_signedWeight w h q hw hwq D hD H hH]
  exact sum_mul_eq_zero_of_fourier_separated (fourierSpace_conj_mul ha hb) hq hrs

/-- The choices `w = |p|` and `h = parity * sign(p)` multiply to the
high-degree signed polynomial, including at a zero of the polynomial. -/
theorem polynomial_signedWeight {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    ((|polynomialValue p x| : ℝ) : ℂ) *
        ((fullParity x * thresholdSign (polynomialValue p x) : ℝ) : ℂ) =
      walshChar Finset.univ x * (polynomialValue p x : ℂ) := by
  rw [Complex.ofReal_mul]
  calc
    ((|polynomialValue p x| : ℝ) : ℂ) *
        ((fullParity x : ℂ) * (thresholdSign (polynomialValue p x) : ℂ)) =
      (fullParity x : ℂ) *
        (((|polynomialValue p x| : ℝ) : ℂ) *
          (thresholdSign (polynomialValue p x) : ℂ)) := by ring
    _ = walshChar Finset.univ x * (polynomialValue p x : ℂ) := by
      rw [← Complex.ofReal_mul, abs_mul_thresholdSign]
      simp only [fullParity, walshChar, Complex.ofReal_prod]

/-- The weighted pairing vanishes for the polynomial, weight,
and parity-modified threshold sign.  No Fourier-support assumption remains. -/
theorem polynomial_sqrtWeight_pairing_eq_zero
    {n d r s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x, polynomialValue p x ≠ 0)
    (a b : EuclideanSpace ℂ (Cube n))
    (ha : WithLp.ofLp a ∈ fourierSpace n r)
    (hb : WithLp.ofLp b ∈ fourierSpace n s) (hrs : r + s < n - d) :
    let D := sqrtWeightEquiv (fun x => |polynomialValue p x|)
      (fun x => abs_pos.mpr (hnz x))
    inner ℂ (D b)
      (signMultiplier (fun x => fullParity x * thresholdSign (polynomialValue p x)) (D a))
        = 0 := by
  dsimp only
  apply sqrtWeight_pairing_eq_zero_of_fourier_separation
    (fun x => |polynomialValue p x|)
    (fun x => fullParity x * thresholdSign (polynomialValue p x))
    (fun x => walshChar Finset.univ x * (polynomialValue p x : ℂ))
    (fun x => abs_nonneg (polynomialValue p x)) (polynomial_signedWeight p)
    _ (fun a x => sqrtWeightEquiv_apply _ _ a x)
    _ (fun a x => signMultiplier_apply _ a x) a b ha hb
    (parity_polynomialValue_mem_fourierSpaceFrom hp hd) hrs

/-- The operator between two subspaces of weighted low-degree spaces is zero
below the polynomial's degree cutoff. -/
theorem polynomial_projectionBlock_eq_zero
    {n d r s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x, polynomialValue p x ≠ 0)
    (U V : Submodule ℂ (EuclideanSpace ℂ (Cube n)))
    (hU : U ≤ weightedFourierSpace (fun x => |polynomialValue p x|)
      (fun x => abs_pos.mpr (hnz x)) r)
    (hV : V ≤ weightedFourierSpace (fun x => |polynomialValue p x|)
      (fun x => abs_pos.mpr (hnz x)) s)
    (hrs : r + s < n - d) :
    V.starProjection *
      signMultiplier (fun x => fullParity x * thresholdSign (polynomialValue p x)) *
        U.starProjection = 0 := by
  apply projectionBlock_eq_zero_of_map_pairing
    (fourierEuclideanSpace n r) (fourierEuclideanSpace n s) U V
    (sqrtWeightEquiv (fun x => |polynomialValue p x|)
      (fun x => abs_pos.mpr (hnz x))).toLinearMap _ hU hV
  intro a ha b hb
  apply polynomial_sqrtWeight_pairing_eq_zero (r := r) (s := s) p hp hd hnz a b
  · simpa only [mem_fourierEuclideanSpace] using ha
  · simpa only [mem_fourierEuclideanSpace] using hb
  · exact hrs

/-- Low antidiagonal vanishing for the actual weighted grading constructed
from the polynomial.  All geometric hypotheses are discharged. -/
theorem weightedFlag_block_eq_zero_of_polynomial_degree
    {n d r s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x, polynomialValue p x ≠ 0) (hrs : r + s < n - d) :
    let K := weightedFourierFlag (fun x => |polynomialValue p x|)
      (fun x => abs_pos.mpr (hnz x))
    flagProjection K s *
      signMultiplier (fun x => fullParity x * thresholdSign (polynomialValue p x)) *
        flagProjection K r = 0 := by
  dsimp only
  apply polynomial_projectionBlock_eq_zero (r := r) (s := s) p hp hd hnz
  · simpa only [weightedFourierFlag_succ] using
      flagLayer_le_next
        (weightedFourierFlag (fun x => |polynomialValue p x|)
          (fun x => abs_pos.mpr (hnz x))) r
  · simpa only [weightedFourierFlag_succ] using
      flagLayer_le_next
        (weightedFourierFlag (fun x => |polynomialValue p x|)
          (fun x => abs_pos.mpr (hnz x))) s
  · exact hrs

/-- The same vanishing statement in any orthonormal matrix coordinates, ready
for the Hilbert-Schmidt block coupling. -/
theorem weightedFlag_matrixBlock_eq_zero_of_polynomial_degree
    {n d r s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x, polynomialValue p x ≠ 0) (hrs : r + s < n - d)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Cube n))) :
    let K := weightedFourierFlag (fun x => |polynomialValue p x|)
      (fun x => abs_pos.mpr (hnz x))
    operatorMatrix b (flagProjection K s) *
      operatorMatrix b
        (signMultiplier (fun x => fullParity x * thresholdSign (polynomialValue p x))) *
      operatorMatrix b (flagProjection K r) = 0 := by
  have h := congrArg (operatorMatrix b)
    (weightedFlag_block_eq_zero_of_polynomial_degree p hp hd hnz hrs)
  simpa only [operatorMatrix_mul, operatorMatrix_zero] using h

/-- The concrete cutoff used by the finite block coupling: actual weighted
projection matrices, actual diagonal parity-modified polynomial threshold,
and no unproved construction assumptions. -/
theorem weightedProjectionMatrix_block_eq_zero_of_polynomial_degree
    {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x, polynomialValue p x ≠ 0)
    (r s : Fin (n + 1)) (hrs : r.val + s.val < n - d) :
    let w := fun x => |polynomialValue p x|
    let hw : ∀ x, 0 < w x := fun x => abs_pos.mpr (hnz x)
    weightedProjectionMatrix w hw s *
      signMatrix (fun x => fullParity x * polynomialThreshold p x) *
        weightedProjectionMatrix w hw r = 0 := by
  have h := weightedFlag_matrixBlock_eq_zero_of_polynomial_degree
    (r := r.val) (s := s.val) p hp hd hnz hrs (EuclideanSpace.basisFun (Cube n) ℂ)
  simpa only [weightedProjectionMatrix, flagProjectionMatrix, signMultiplier,
    operatorMatrix_toEuclideanCLM, polynomialThreshold] using h

end LeanBlast.GotsmanLinial

end

end OAI
/- End source module OAI.Combinatorics.GotsmanLinial.BlockVanishing. -/
/- Begin source module AverageSensitivity.BinomialMAD (AverageSensitivity/BinomialMAD.lean). -/
open scoped BigOperators
namespace AverageSensitivity

noncomputable def rawMAD (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*|2*(j:ℝ)-(n:ℝ)|

theorem abs_walk_step (n j : ℕ) :
    |2*(j:ℝ)-(n:ℝ)-1|+|2*(j:ℝ)-(n:ℝ)+1| =
      2*|2*(j:ℝ)-(n:ℝ)| + if 2*j=n then 2 else 0 := by
  split_ifs with h
  · have he : 2*(j:ℝ)=(n:ℝ) := by exact_mod_cast h
    norm_num [he]
  · by_cases hlt : 2*j<n
    · have hr : 2*(j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      ring
    · have hgt : n+1≤2*j := by omega
      have hr : (n:ℝ)+1≤2*(j:ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      ring

theorem rawMAD_succ (n : ℕ) :
    rawMAD (n+1) = 2*rawMAD n +
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(if 2*j=n then 2 else 0) := by
  unfold rawMAD
  rw [Finset.sum_choose_succ_mul (fun j _ => |2*(j:ℝ)-((n+1:ℕ):ℝ)|) n]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*
        (2*|2*(j:ℝ)-(n:ℝ)|+(if 2*j=n then 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      have h := abs_walk_step n j
      have he : 2*((j:ℝ)+1)-((n:ℝ)+1)=2*(j:ℝ)-(n:ℝ)+1 := by ring
      rw [he]
      rw [show 2*(j:ℝ)-((n:ℝ)+1)=2*(j:ℝ)-(n:ℝ)-1 by ring]
      rw [← mul_add, h]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring

theorem rawMAD_succ_even (k : ℕ) :
    rawMAD (2*k+1) = 2*rawMAD (2*k)+2*((2*k).choose k : ℝ) := by
  rw [rawMAD_succ]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
    ring
  · intro j _ hj
    have h : ¬2*j=2*k := by omega
    simp [h]
  · simp
    omega

theorem rawMAD_succ_odd (k : ℕ) :
    rawMAD (2*k+2) = 2*rawMAD (2*k+1) := by
  have h := rawMAD_succ (2*k+1)
  have hz : (∑ j ∈ Finset.range (2*k+1+1), ((2*k+1).choose j : ℝ)*
      (if 2*j=2*k+1 then 2 else 0))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have he : ¬2*j=2*k+1 := by omega
    simp [he]
  simpa only [hz,add_zero] using h

theorem rawMAD_even (k : ℕ) :
    rawMAD (2*k) = 2*(k:ℝ)*(Nat.centralBinom k : ℝ) := by
  induction k with
  | zero => norm_num [rawMAD, Nat.centralBinom]
  | succ k ih =>
    have he := rawMAD_succ_even k
    have ho := rawMAD_succ_odd k
    have hc : ((k:ℝ)+1)*(Nat.centralBinom (k+1):ℝ) =
        2*(2*(k:ℝ)+1)*(Nat.centralBinom k:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [show 2*(k+1)=2*k+2 by omega,ho,he,ih]
    simp only [Nat.cast_add,Nat.cast_one,Nat.centralBinom] at *
    nlinarith

theorem rawMAD_odd (k : ℕ) :
    rawMAD (2*k+1) = 2*(2*(k:ℝ)+1)*(Nat.centralBinom k : ℝ) := by
  rw [rawMAD_succ_even,rawMAD_even]
  simp only [Nat.centralBinom]
  ring

noncomputable def central (k : ℕ) : ℝ := (Nat.centralBinom k:ℝ)/(4:ℝ)^k
noncomputable def mad (n : ℕ) : ℝ := rawMAD n/(2*(2:ℝ)^n)

theorem mad_even (k : ℕ) : mad (2*k) = (k:ℝ)*central k := by
  simp only [mad,rawMAD_even,central,pow_mul]
  norm_num
  ring

theorem mad_odd (k : ℕ) : mad (2*k+1) = (2*(k:ℝ)+1)*central k/2 := by
  simp only [mad,rawMAD_odd,central,pow_add,pow_mul]
  norm_num
  ring

theorem mad_zero : mad 0 = 0 := by
  simp [mad, rawMAD]

theorem mad_nonneg (n : ℕ) : 0 ≤ mad n := by
  unfold mad rawMAD
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
  exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

theorem central_step (k : ℕ) :
    (2*(k:ℝ)+2)*central (k+1) = (2*(k:ℝ)+1)*central k := by
  have hc : ((k:ℝ)+1)*(Nat.centralBinom (k+1):ℝ) =
        2*(2*(k:ℝ)+1)*(Nat.centralBinom k:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold central
  rw [pow_succ]
  field_simp
  nlinarith

end AverageSensitivity
/- End source module AverageSensitivity.BinomialMAD. -/

/- Begin source module AverageSensitivity.BlockRefinement (AverageSensitivity/BlockRefinement.lean). -/
open scoped BigOperators
open OAI.LeanBlast.GotsmanLinial
namespace AverageSensitivity

theorem binomial_mad_eq (n : ℕ) :
    (∑ s : Fin (n+1), binomialWeight n s * |(s.val:ℝ)-(n:ℝ)/2|) = mad n := by
  simp only [binomialWeight]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (n.choose j:ℝ)/(2:ℝ)^n*|(j:ℝ)-(n:ℝ)/2|)]
  unfold mad rawMAD
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have he : |2*(j:ℝ)-(n:ℝ)| = 2*|(j:ℝ)-(n:ℝ)/2| := by
    rw [show 2*(j:ℝ)-(n:ℝ) = 2*((j:ℝ)-(n:ℝ)/2) by ring,abs_mul]
    norm_num
  rw [he]
  ring

end AverageSensitivity
/- Begin source module AverageSensitivity.MADMonotone (AverageSensitivity/MADMonotone.lean). -/
/-!
# The tail weight: exact monotonicity, no affine majorant

`ConstantExtraction.central_tail` bounds `central k ^ 2` by an affine function of `k` with slack
parameters `(785147/250000, 402203/500000)`, and `mad_tail_squared` converts that into
`64 * mad n ^ 2 ≤ K * n`. The resulting `K` is loose because the affine majorant is strictly
worse than `central` itself.

The weight that actually governs the tail constant is

    tailWeight n = 64 * (mad n) ^ 2 / n .

Its exact structure, from `central_step` alone (both cases are a one-line arithmetic gap of 1):

* **odd subsequence decreases**:  `w (2k+3) / w (2k+1) = (2k+1)(2k+3)/(2k+2)^2 < 1`
* **even sits below the preceding odd**: `w (2k+2) / w (2k+1) = (2k+1)/(2k+2) < 1`
* **even subsequence increases**: `w (2k+2) / w (2k) = (2k+1)^2/(4k(k+1)) > 1`
  (note the direction — this one is *not* decreasing; see `BOARD-INTEL.md` §8)

Hence every even value lies below the odd value just before it, and the odd values decrease, so

    sup { tailWeight n | N ≤ n } = tailWeight N  (N odd)   =   tailWeight (N+1)  (N even).

So the optimal tail constant is a single exact rational evaluation at the window start, no case
analysis over the window, and `central_tail` is not needed at all.
-/

open scoped BigOperators
namespace AverageSensitivity

/-- The tail weight. Its supremum over `n ≥ N` is the optimal `K` for the large-`n` branch. -/
noncomputable def tailWeight (n : ℕ) : ℝ := 64*(mad n)^2/(n:ℝ)

/-- `central (k+1) = (2k+1)/(2k+2) * central k`, from `central_step`. -/
theorem central_succ_ratio (k : ℕ) :
    central (k+1) = (2*(k:ℝ)+1)/(2*(k:ℝ)+2) * central k := by
  have hc := central_step k
  have h2 : (2*(k:ℝ)+2) ≠ 0 := by positivity
  have h : central (k+1) * (2*(k:ℝ)+2) = (2*(k:ℝ)+1) * central k := by
    rw [mul_comm]; exact hc
  rw [div_mul_eq_mul_div, eq_div_iff h2, h]

/-- The same relation squared, **without any division**: the form `nlinarith` can use. -/
theorem sq_central_succ_mul (k : ℕ) :
    (2*(k:ℝ)+2)^2 * (central (k+1))^2 = (2*(k:ℝ)+1)^2 * (central k)^2 := by
  have hc := central_step k
  have h := congrArg (fun x : ℝ => x^2) hc
  rw [mul_pow, mul_pow] at h
  exact h

/-- **Odd subsequence decreases**: `w (2k+3) ≤ w (2k+1)`. -/
theorem tailWeight_odd_step (k : ℕ) :
    tailWeight (2*k+3) ≤ tailWeight (2*k+1) := by
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hcs := sq_central_succ_mul k
  unfold tailWeight
  rw [show 2*k+3 = 2*(k+1)+1 by ring, mad_odd, mad_odd]
  push_cast
  rw [div_pow, mul_pow, div_pow, mul_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hcs, sq_nonneg (central k), sq_nonneg (central (k+1)),
    sq_nonneg (2*(k:ℝ)+1), sq_nonneg (2*(k:ℝ)+3), hk0]

/-- **Every even value sits below the odd value just before it**: `w (2k+2) ≤ w (2k+1)`. -/
theorem tailWeight_even_le_odd (k : ℕ) :
    tailWeight (2*k+2) ≤ tailWeight (2*k+1) := by
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hcs := sq_central_succ_mul k
  unfold tailWeight
  rw [show 2*k+2 = 2*(k+1) by ring, mad_even, mad_odd]
  push_cast
  rw [mul_pow, div_pow, mul_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hcs, sq_nonneg (central k), sq_nonneg (central (k+1)),
    sq_nonneg (2*(k:ℝ)+1), hk0, hk1]
/-- **Every even value sits below the FOLLOWING odd value**: `w (2k+2) ≤ w (2k+3)`. -/
theorem tailWeight_even_le_next_odd (k : ℕ) :
    tailWeight (2*k+2) ≤ tailWeight (2*k+3) := by
  have hc2 : (0:ℝ) ≤ (central (k+1))^2 := sq_nonneg _
  have hxy : (0:ℝ) ≤ ((k:ℝ)+1)*(2*(k:ℝ)+3) := by positivity
  unfold tailWeight
  rw [show 2*k+2 = 2*(k+1) by ring, show 2*k+3 = 2*(k+1)+1 by ring,
    mad_even, mad_odd]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hc2, hxy, mul_nonneg hxy hc2]

/-- **The tail weight above 21 is maximised at 21 itself.** -/
theorem tailWeight_le_tailWeight_21 : ∀ j : ℕ, 21 ≤ j → tailWeight j ≤ tailWeight 21 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h21 : j = 21
    · rw [h21]
    · have h22 : 22 ≤ j := by omega
      rcases Nat.eq_or_lt_of_le h22 with h22' | h22'
      · -- j = 22: the even value below its preceding odd (= 21)
        subst h22'
        exact tailWeight_even_le_odd 10
      · rcases Nat.eq_or_lt_of_le h22' with h23' | h23'
        · -- j = 23: one odd step down
          subst h23'
          exact tailWeight_odd_step 10
        · -- j ≥ 24: step down and recurse
          have hj4 : 24 ≤ j := by omega
          rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk] at hj4 ih ⊢
            have hk1 : 1 ≤ k := by omega
            have hstep := tailWeight_even_le_odd (k-1)
            rw [show 2*(k-1)+2 = 2*k by omega,
                show 2*(k-1)+1 = 2*k-1 by omega] at hstep
            have hrec := ih (2*k-1) (by omega) (by omega)
            rw [show k + k = 2*k by omega]
            exact hstep.trans hrec
          · rw [hk] at hj4 ih ⊢
            have hk1 : 1 ≤ k := by omega
            have hstep := tailWeight_odd_step (k-1)
            rw [show 2*(k-1)+3 = 2*k+1 by omega,
                show 2*(k-1)+1 = 2*k-1 by omega] at hstep
            have hrec := ih (2*k-1) (by omega) (by omega)
            exact hstep.trans hrec

/-- The exact value of the sharp tail constant: `w 21 = 44801898141 / 2^32`. -/
theorem tailWeight_21_eq : tailWeight 21 = (44801898141/4294967296:ℝ) := by
  have hc10 : central 10 = (184756:ℝ)/1048576 := by
    unfold central
    have hcb : Nat.centralBinom 10 = 184756 := by decide
    rw [hcb]
    norm_num
  unfold tailWeight
  rw [show (21:ℕ) = 2*10+1 by norm_num, mad_odd, hc10]
  norm_num

/-- **The sharp tail bound**: `64 * mad n ^ 2 ≤ K* * n` for `n ≥ 20`, where the
optimal constant is the exact rational `K* = 44801898141 / 2^32` — the value of
`tailWeight 21` (the supremum), not an affine majorant with slack. -/
theorem mad_tail_squared_sharp (n : ℕ) (hn : 20 ≤ n) :
    64*(mad n)^2 ≤ (44801898141/4294967296:ℝ)*(n:ℝ) := by
  have hn0 : (0:ℝ) < ((n:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h : tailWeight n ≤ tailWeight 21 := by
    rcases Nat.eq_or_lt_of_le hn with h20 | h21n
    · subst h20
      exact tailWeight_even_le_next_odd 9
    · exact tailWeight_le_tailWeight_21 n h21n
  rw [tailWeight_21_eq] at h
  unfold tailWeight at h
  rw [div_le_div_iff₀ hn0 (by positivity : (0:ℝ) < 4294967296)] at h
  rw [show (44801898141/4294967296:ℝ)*((n:ℕ):ℝ) =
      44801898141*((n:ℕ):ℝ)/(4294967296:ℝ) by ring]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 4294967296)]
  exact h

end AverageSensitivity
/- End source module AverageSensitivity.MADMonotone. -/
/- Begin source module AverageSensitivity.Multilinearization (AverageSensitivity/Multilinearization.lean). -/
open scoped BigOperators
open OAI.LeanBlast.GotsmanLinial
namespace AverageSensitivity

noncomputable def parityExponent {n : ℕ} (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapRange (fun e => e%2) (by decide)

noncomputable def multilinearize {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial (parityExponent m) (MvPolynomial.coeff m p)

theorem multilinearize_isMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsMultilinear (multilinearize p) := by
  classical
  intro m hm i
  obtain ⟨s,hs,hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have he : m=parityExponent s := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hms)
  rw [he]
  simp only [parityExponent,Finsupp.mapRange_apply]
  omega

theorem parityExponent_degree_le {n : ℕ} (m : Fin n →₀ ℕ) :
    (parityExponent m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp)]
  apply Finset.sum_le_sum
  intro i _
  simp only [parityExponent,Finsupp.mapRange_apply]
  exact Nat.mod_le _ _

theorem multilinearize_degree_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (multilinearize p).totalDegree ≤ p.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans
    ((parityExponent_degree_le m).trans (MvPolynomial.le_totalDegree hm))

theorem sign_pow_mod_two (x : ℝ) (hx : x=1 ∨ x= -1) (e : ℕ) : x^(e%2)=x^e := by
  rcases hx with rfl | rfl
  · simp
  · have he : e=e%2+2*(e/2) := by omega
    conv_rhs => rw [he,pow_add,pow_mul]
    norm_num

theorem multilinearize_value {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (multilinearize p) x = polynomialValue p x := by
  classical
  unfold polynomialValue multilinearize
  rw [map_sum]
  conv_rhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,MvPolynomial.eval_monomial]
  congr 1
  rw [parityExponent,Finsupp.prod_mapRange_index (by simp)]
  apply Finset.prod_congr rfl
  intro i _
  exact sign_pow_mod_two _ (cubeCoord_cases x i) _


end AverageSensitivity
/- End source module AverageSensitivity.Multilinearization. -/

/- Begin source module AverageSensitivity.WallisMAD (AverageSensitivity/WallisMAD.lean). -/
/-!
# The Wallis estimate: `mad n ≤ √(n/(2π))` up to the odd/even correction

R7-FORMALIZATION-PLAN ingredient 4 (paper §6, eqs. 18–19). The chain:

* `wallis_mul_central_sq`: the normalized central binomial coefficient and the
  Wallis product cancel exactly — `(2k+1) · W k · (central k)² = 1`.  Proved by
  a one-line induction on `W_succ` + `sq_central_succ_mul`; no factorials.
* **eq. 18** — `central k² ≤ 4/(π(4k+1))`, i.e. `c_k² ≤ 1/(π(k+1/4))`.  The
  paper's engine is the *increasing* sequence `(k+1/4)·c_k²` — it rises to the
  limit `1/π`, so every term sits below `1/π`.  Here: `centralSqScaled` is
  monotone (`(4k+5)(2k+1)² − (4k+1)(2k+2)² = 1 > 0` times `c_k²`) and its limit
  is `4/π` from `tendsto_W_nhds_pi_div_two`, so `Monotone.ge_of_tendsto` gives
  the bound.  Note `le_W` alone is *not* strong enough (it yields
  `c_k² ≤ 2(2k+2)/(π(2k+1)²)`, missing eq. 18 by exactly `k ≤ 0`); the limit of
  the increasing sequence is what sharpens the squeeze.
* **eq. 19** — `2π·(mad n)²/n ≤ 2n/(2n+1)` for even `n` and `≤ 2n/(2n−1)` for
  odd `n`, i.e. `mad n ≤ √((n/2π)·(2n/(2n±1)))`.  The bare `mad n ≤ √(n/(2π))`
  holds for even `n`; the odd subsequence carries the `(2n−1)` correction.
* the uniform block corollary `2π·(mad n)²·(n+d)² ≤ n·(n+2d)²` — the squared
  form of `√(2π)·b_n·(n+d)/(√n·(n+2d)) ≤ 1` (their last three displays).  For
  odd `n` this needs `d ≥ 1` (the odd-n absorption; at `d = 0` the odd value
  `mad 1 = 1/2` beats `√(1/2π)`).
-/

open Filter
open scoped BigOperators Topology

namespace AverageSensitivity

/-! ## Positivity of the weights -/

theorem central_nonneg (k : ℕ) : 0 ≤ central k := by
  unfold central
  positivity

theorem central_pos (k : ℕ) : 0 < central k := by
  unfold central
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)

/-! ## The Wallis product cancels `central k` -/

/-- `(2k+1) · W k · (central k)² = 1` — the exact bridge between the Wallis
product and the normalized central binomial coefficient. -/
theorem wallis_mul_central_sq (k : ℕ) :
    ((2:ℝ)*k+1) * Real.Wallis.W k * (central k)^2 = 1 := by
  induction k with
  | zero => norm_num [Real.Wallis.W, central, Nat.centralBinom]
  | succ k ih =>
    have h1 : (2*(k:ℝ)+1) ≠ 0 := by positivity
    have h2 : (2*(k:ℝ)+2) ≠ 0 := by positivity
    have h3 : (2*(k:ℝ)+3) ≠ 0 := by positivity
    have hc : (central (k+1))^2 = (2*(k:ℝ)+1)^2 * (central k)^2 / (2*(k:ℝ)+2)^2 := by
      rw [eq_div_iff (by positivity : (2*(k:ℝ)+2)^2 ≠ 0), mul_comm]
      exact sq_central_succ_mul k
    push_cast
    rw [show (2:ℝ)*(k+1)+1 = 2*(k:ℝ)+3 by ring, Real.Wallis.W_succ, hc]
    have key : (2*(k:ℝ)+3) * (Real.Wallis.W k * ((2*(k:ℝ)+2)/(2*(k:ℝ)+1) *
        ((2*(k:ℝ)+2)/(2*(k:ℝ)+3)))) * ((2*(k:ℝ)+1)^2 * (central k)^2 / (2*(k:ℝ)+2)^2)
        = (2*(k:ℝ)+1) * Real.Wallis.W k * (central k)^2 := by
      field_simp [h1, h2, h3]
    rw [key, ih]

/-- Closed form: `central k² = 1/((2k+1)·W k)`. -/
theorem central_sq_eq (k : ℕ) : (central k)^2 = ((2*(k:ℝ)+1) * Real.Wallis.W k)⁻¹ :=
  eq_inv_of_mul_eq_one_right (wallis_mul_central_sq k)

/-! ## The increasing sequence `(k+1/4) · central k²` (paper eq. 18's engine) -/

/-- The scaled central square of the paper's increasing-sequence argument:
`centralSqScaled k = (4k+1) · (central k)²` — its limit is `4/π`. -/
noncomputable def centralSqScaled (k : ℕ) : ℝ := (4*(k:ℝ)+1) * (central k)^2

/-- **The sequence increases**: `(4k+5)·c_{k+1}² ≥ (4k+1)·c_k²`, with gap
exactly `(central k)²/(2k+2)² ≥ 0` since `(4k+5)(2k+1)² − (4k+1)(2k+2)² = 1`. -/
theorem centralSqScaled_succ_le (k : ℕ) : centralSqScaled k ≤ centralSqScaled (k+1) := by
  have hpos : 0 < (2*(k:ℝ)+2)^2 := by positivity
  have hkey : (2*(k:ℝ)+2)^2 * (centralSqScaled (k+1) - centralSqScaled k)
      = (central k)^2 := by
    have hc : (central (k+1))^2 = (2*(k:ℝ)+1)^2 * (central k)^2 / (2*(k:ℝ)+2)^2 := by
      rw [eq_div_iff (by positivity : (2*(k:ℝ)+2)^2 ≠ 0), mul_comm]
      exact sq_central_succ_mul k
    unfold centralSqScaled
    push_cast
    rw [hc]
    field_simp [hpos.ne']
    ring
  nlinarith [hkey, sq_nonneg (central k), hpos]

theorem centralSqScaled_monotone : Monotone centralSqScaled :=
  monotone_nat_of_le_succ centralSqScaled_succ_le

/-- **The limit is `4/π`**: `centralSqScaled k = ((4k+1)/(2k+1))·(W k)⁻¹ → 2·(π/2)⁻¹ = 4/π`. -/
theorem centralSqScaled_tendsto :
    Tendsto (fun k : ℕ => centralSqScaled k) atTop (𝓝 (4/Real.pi)) := by
  have hform : (fun k : ℕ => centralSqScaled k)
      = fun k : ℕ => ((4*(k:ℝ)+1)/(2*(k:ℝ)+1)) * (Real.Wallis.W k)⁻¹ := by
    ext k
    rw [centralSqScaled, central_sq_eq]
    field_simp [(by positivity : (2*(k:ℝ)+1) ≠ 0), (Real.Wallis.W_pos k).ne']
  have hA : Tendsto (fun k : ℕ => ((4*(k:ℝ)+1)/(2*(k:ℝ)+1))) atTop (𝓝 2) := by
    have h : (fun k : ℕ => ((4*(k:ℝ)+1)/(2*(k:ℝ)+1)))
        = fun k : ℕ => 2 - 1/(2*(k:ℝ)+1) := by
      ext k
      field_simp
      ring
    rw [h]
    have h1 : Tendsto (fun k : ℕ => (1:ℝ)/(2*(k:ℝ)+1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < (2:ℝ))
    have h2 : Tendsto (fun k : ℕ => (2:ℝ) - 1/(2*(k:ℝ)+1)) atTop (𝓝 (2 - (0:ℝ))) :=
      tendsto_const_nhds.sub h1
    rw [sub_zero] at h2
    exact h2
  have hB : Tendsto (fun k : ℕ => (Real.Wallis.W k)⁻¹) atTop (𝓝 ((Real.pi/2)⁻¹)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ Real.pi_div_two_pos.ne'
  have h2 : (2:ℝ) * (Real.pi/2)⁻¹ = 4/Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hform, ← h2]
  exact hA.mul hB

/-! ## Paper eq. 18: `central k² ≤ 4/(π(4k+1))` -/

/-- **eq. 18, division-free**: `π·(4k+1)·(central k)² ≤ 4`. -/
theorem central_sq_mul_le (k : ℕ) :
    Real.pi * ((4*(k:ℝ)+1) * (central k)^2) ≤ 4 := by
  have hle := Monotone.ge_of_tendsto centralSqScaled_monotone centralSqScaled_tendsto k
  rw [centralSqScaled] at hle
  have hmul : Real.pi * ((4*(k:ℝ)+1) * (central k)^2) ≤ Real.pi * (4 / Real.pi) :=
    mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have h4 : Real.pi * (4 / Real.pi) = 4 := by
    field_simp [Real.pi_ne_zero]
  rw [h4] at hmul
  exact hmul

/-- **Paper eq. 18** — the Wallis estimate on the normalized central binomial
coefficient: `(central k)² ≤ 4/(π(4k+1)) = 1/(π(k+1/4))`. -/
theorem central_sq_le (k : ℕ) : (central k)^2 ≤ 4/(Real.pi*(4*(k:ℝ)+1)) := by
  have hpos : 0 < Real.pi * (4*(k:ℝ)+1) := by positivity
  have h := central_sq_mul_le k
  have key : (central k)^2 * (Real.pi * (4*(k:ℝ)+1))
      = Real.pi * ((4*(k:ℝ)+1) * (central k)^2) := by ring
  rw [le_div_iff₀ hpos, key]
  exact h

/-! ## Paper eq. 19: `2π·(mad n)²/n` against `2n/(2n±1)` -/

/-- **eq. 19, even case** (`n = 2k`): `2π·(mad 2k)²/(2k) ≤ 2n/(2n+1) = 4k/(4k+1)`.
True at `k = 0` in Lean's totalized division (`0 ≤ 0`). -/
theorem mad_even_sq_le (k : ℕ) :
    2*Real.pi*(mad (2*k))^2/(2*(k:ℝ)) ≤ 2*(2*(k:ℝ))/(2*(2*(k:ℝ))+1) := by
  by_cases hk : k = 0
  · subst hk
    norm_num [mad_even, mad_zero]
  · have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h18 := central_sq_mul_le k
    have hstep : Real.pi * (k:ℝ) * (central k)^2 ≤ 4*(k:ℝ)/(4*(k:ℝ)+1) := by
      have h41 : 0 < (4*(k:ℝ)+1) := by positivity
      rw [le_div_iff₀ h41]
      have key : Real.pi * (k:ℝ) * (central k)^2 * (4*(k:ℝ)+1)
          = (k:ℝ) * (Real.pi * ((4*(k:ℝ)+1) * (central k)^2)) := by ring
      rw [key]
      exact (mul_le_mul_of_nonneg_left h18 (le_of_lt hk0)).trans
        (le_of_eq (by ring : (k:ℝ) * 4 = 4*(k:ℝ)))
    rw [mad_even]
    have key2 : 2*Real.pi*((k:ℝ)*central k)^2/(2*(k:ℝ)) = Real.pi * (k:ℝ) * (central k)^2 := by
      field_simp [hk0.ne']
    rw [key2]
    have hR : 2*(2*(k:ℝ))/(2*(2*(k:ℝ))+1) = 4*(k:ℝ)/(4*(k:ℝ)+1) := by ring
    rw [hR]
    exact hstep

/-- **eq. 19, odd case** (`n = 2k+1`): `2π·(mad (2k+1))²/(2k+1) ≤ 2n/(2n−1)`. -/
theorem mad_odd_sq_le (k : ℕ) :
    2*Real.pi*(mad (2*k+1))^2/(2*(k:ℝ)+1) ≤ 2*(2*(k:ℝ)+1)/(2*(2*(k:ℝ)+1)-1) := by
  have h18 := central_sq_mul_le k
  have hn0 : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
  have hstep : Real.pi * (2*(k:ℝ)+1) * (central k)^2 / 2
      ≤ 2*(2*(k:ℝ)+1)/(4*(k:ℝ)+1) := by
    have h41 : 0 < (4*(k:ℝ)+1) := by positivity
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div, le_div_iff₀ h41]
    have key : Real.pi * (2*(k:ℝ)+1) * (central k)^2 * (4*(k:ℝ)+1)
        = (2*(k:ℝ)+1) * (Real.pi * ((4*(k:ℝ)+1) * (central k)^2)) := by ring
    rw [key]
    exact (mul_le_mul_of_nonneg_left h18 (le_of_lt hn0)).trans
      (le_of_eq (by ring : (2*(k:ℝ)+1) * 4 = 2*(2*(k:ℝ)+1)*2))
  rw [mad_odd]
  have key2 : 2*Real.pi*(((2*(k:ℝ)+1)*central k/2))^2/(2*(k:ℝ)+1)
      = Real.pi * (2*(k:ℝ)+1) * (central k)^2 / 2 := by
    field_simp [hn0.ne']
  rw [key2]
  have hR : 2*(2*(k:ℝ)+1)/(2*(2*(k:ℝ)+1)-1) = 2*(2*(k:ℝ)+1)/(4*(k:ℝ)+1) := by ring
  rw [hR]
  exact hstep

/-! ## The estimate in `n`-form -/

/-- **eq. 19 for even `n`**: `2π·(mad n)²/n ≤ 2n/(2n+1)`. -/
theorem mad_sq_le_of_even (n : ℕ) (h : Even n) :
    2*Real.pi*(mad n)^2/(n:ℝ) ≤ 2*(n:ℝ)/(2*(n:ℝ)+1) := by
  obtain ⟨k, rfl⟩ := h
  rw [← two_mul]
  push_cast
  exact mad_even_sq_le k

/-- **eq. 19 for odd `n`**: `2π·(mad n)²/n ≤ 2n/(2n−1)`. -/
theorem mad_sq_le_of_odd (n : ℕ) (h : Odd n) :
    2*Real.pi*(mad n)^2/(n:ℝ) ≤ 2*(n:ℝ)/(2*(n:ℝ)-1) := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact mad_odd_sq_le k

/-! ## Square-root form: `mad n ≤ √((n/2π)·(2n/(2n±1)))` -/

/-- **Even `n`**: `mad n ≤ √((n/(2π))·(2n/(2n+1)))`. -/
theorem mad_le_sqrt_of_even (n : ℕ) (h : Even n) :
    mad n ≤ Real.sqrt ((n:ℝ)/(2*Real.pi) * (2*(n:ℝ)/(2*(n:ℝ)+1))) := by
  by_cases hn : n = 0
  · subst hn
    norm_num [mad_zero]
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq := mad_sq_le_of_even n h
    have hpos2 : (0:ℝ) < 2*Real.pi := by positivity
    have key : (2*Real.pi*(mad n)^2/(n:ℝ)) * ((n:ℝ)/(2*Real.pi)) = (mad n)^2 := by
      field_simp [Real.pi_ne_zero, hn0.ne']
    have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (div_pos hn0 hpos2))
    rw [key] at hmul
    have hX : 2*(n:ℝ)/(2*(n:ℝ)+1) * ((n:ℝ)/(2*Real.pi))
        = (n:ℝ)/(2*Real.pi) * (2*(n:ℝ)/(2*(n:ℝ)+1)) := by ring
    rw [hX] at hmul
    have := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mad_nonneg n)] at this
    exact this

/-- **Odd `n`**: `mad n ≤ √((n/(2π))·(2n/(2n−1)))` — the bare estimate carries
the odd/even correction `2n/(2n−1)`. -/
theorem mad_le_sqrt_of_odd (n : ℕ) (h : Odd n) :
    mad n ≤ Real.sqrt ((n:ℝ)/(2*Real.pi) * (2*(n:ℝ)/(2*(n:ℝ)-1))) := by
  have hn0 : (0:ℝ) < n := by
    obtain ⟨k, rfl⟩ := h
    push_cast
    positivity
  have hsq := mad_sq_le_of_odd n h
  have hpos2 : (0:ℝ) < 2*Real.pi := by positivity
  have key : (2*Real.pi*(mad n)^2/(n:ℝ)) * ((n:ℝ)/(2*Real.pi)) = (mad n)^2 := by
    field_simp [Real.pi_ne_zero, hn0.ne']
  have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (div_pos hn0 hpos2))
  rw [key] at hmul
  have hX : 2*(n:ℝ)/(2*(n:ℝ)-1) * ((n:ℝ)/(2*Real.pi))
      = (n:ℝ)/(2*Real.pi) * (2*(n:ℝ)/(2*(n:ℝ)-1)) := by ring
  rw [hX] at hmul
  have := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mad_nonneg n)] at this
  exact this

/-- **Corollary**: for even `n` the correction `2n/(2n+1) ≤ 1` collapses and the
bare Wallis estimate `mad n ≤ √(n/(2π))` holds. -/
theorem mad_le_sqrt_div_two_pi_of_even (n : ℕ) (h : Even n) :
    mad n ≤ Real.sqrt ((n:ℝ)/(2*Real.pi)) := by
  have h1 := mad_le_sqrt_of_even n h
  have h2 : (n:ℝ)/(2*Real.pi) * (2*(n:ℝ)/(2*(n:ℝ)+1)) ≤ (n:ℝ)/(2*Real.pi) := by
    have hpos : 0 ≤ (n:ℝ)/(2*Real.pi) := by positivity
    have hone : (2*(n:ℝ)/(2*(n:ℝ)+1)) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      linarith
    exact mul_le_of_le_one_right hpos hone
  exact h1.trans (Real.sqrt_le_sqrt h2)

/-! ## The uniform block corollary: `√(2π)·b_n·(n+d)/(√n·(n+2d)) ≤ 1` (squared) -/

/-- **Uniform block bound, even `n = 2k`** (squared form of
`√(2π)·mad n·(n+d)/(√n·(n+2d)) ≤ 1`): `2π·(mad 2k)²·(2k+d)² ≤ 2k·(2k+2d)²`. -/
theorem wallis_block_sq_of_even (k d : ℕ) :
    2*Real.pi*(mad (2*k))^2 * ((2*(k:ℝ))+d)^2 ≤ (2*(k:ℝ)) * ((2*(k:ℝ))+2*d)^2 := by
  by_cases hk : k = 0
  · subst hk
    norm_num [mad_even, mad_zero]
  · have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h18 := central_sq_mul_le k
    have h41 : 0 < (4*(k:ℝ)+1) := by positivity
    rw [mad_even, ← mul_le_mul_iff_of_pos_right h41]
    -- goal: 2π·(k·c)²·(2k+d)² * (4k+1) ≤ 2k·(2k+2d)² * (4k+1)
    have h1 : 2*Real.pi*((k:ℝ)*central k)^2 * ((2*(k:ℝ))+d)^2 * (4*(k:ℝ)+1)
        = 2*(k:ℝ)^2*((2*(k:ℝ))+d)^2 * (Real.pi * ((4*(k:ℝ)+1) * (central k)^2)) := by
      ring
    rw [h1]
    have h2 : 0 ≤ 2*(k:ℝ)^2*((2*(k:ℝ))+d)^2 := by positivity
    have h3 : 2*(k:ℝ)^2*((2*(k:ℝ))+d)^2 * 4 = 8*(k:ℝ)^2*((2*(k:ℝ))+d)^2 := by ring
    have hle := mul_le_mul_of_nonneg_left h18 h2
    rw [h3] at hle
    have h4 : 8*(k:ℝ)^2*((2*(k:ℝ))+d)^2 ≤ 2*(k:ℝ)*((2*(k:ℝ))+2*d)^2 * (4*(k:ℝ)+1) := by
      have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
      have hk0' : (0:ℝ) ≤ k := le_of_lt hk0
      nlinarith [mul_nonneg hk0' hd0, mul_nonneg (sq_nonneg (k:ℝ)) hd0,
        mul_nonneg hk0' (sq_nonneg (d:ℝ)), sq_nonneg (k:ℝ), sq_nonneg (d:ℝ)]
    exact hle.trans h4

/-- **Uniform block bound, odd `n = 2k+1`** — needs the odd-n absorption
`d ≥ 1`: `2π·(mad (2k+1))²·(2k+1+d)² ≤ (2k+1)·(2k+1+2d)²`. -/
theorem wallis_block_sq_of_odd (k d : ℕ) (hd : 0 < d) :
    2*Real.pi*(mad (2*k+1))^2 * ((2*(k:ℝ)+1)+d)^2
      ≤ (2*(k:ℝ)+1) * ((2*(k:ℝ)+1)+2*d)^2 := by
  have hn0 : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
  have h18 := central_sq_mul_le k
  have h41 : 0 < (4*(k:ℝ)+1) := by positivity
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [mad_odd, ← mul_le_mul_iff_of_pos_right h41]
  -- goal: 2π·(n·c/2)²·(n+d)² * (4k+1) ≤ n·(n+2d)² * (4k+1), n = 2k+1
  have h1 : 2*Real.pi*(((2*(k:ℝ)+1)*central k/2))^2 * ((2*(k:ℝ)+1)+d)^2 * (4*(k:ℝ)+1)
      = ((2*(k:ℝ)+1)^2 * ((2*(k:ℝ)+1)+d)^2 / 2)
        * (Real.pi * ((4*(k:ℝ)+1) * (central k)^2)) := by
    ring
  rw [h1]
  have h2 : 0 ≤ (2*(k:ℝ)+1)^2 * ((2*(k:ℝ)+1)+d)^2 / 2 := by positivity
  have h3 : ((2*(k:ℝ)+1)^2 * ((2*(k:ℝ)+1)+d)^2 / 2) * 4
      = 2*(2*(k:ℝ)+1)^2*((2*(k:ℝ)+1)+d)^2 := by ring
  have hle := mul_le_mul_of_nonneg_left h18 h2
  rw [h3] at hle
  have h4 : 2*(2*(k:ℝ)+1)^2*((2*(k:ℝ)+1)+d)^2
      ≤ (2*(k:ℝ)+1)*((2*(k:ℝ)+1)+2*d)^2 * (4*(k:ℝ)+1) := by
    -- certificate with u = 2k = n-1 ≥ 0, v = d-1 ≥ 0:
    -- (2n-1)(n+2d)² - 2n(n+d)² = (n-1)((4d-1)(n+1) + 6d²-4d) + 2(d-1)(d+1) + 1
    have hdiff : (2*(k:ℝ)+1)*((2*(k:ℝ)+1)+2*d)^2 * (4*(k:ℝ)+1)
        - 2*(2*(k:ℝ)+1)^2*((2*(k:ℝ)+1)+d)^2
        = (2*(k:ℝ)+1) * (1 + 8*(2*(k:ℝ)) + 4*((d:ℝ)-1) + 16*(2*(k:ℝ))*((d:ℝ)-1)
            + 3*(2*(k:ℝ))^2 + 2*((d:ℝ)-1)^2 + 4*(2*(k:ℝ))^2*((d:ℝ)-1)
            + 6*(2*(k:ℝ))*((d:ℝ)-1)^2) := by ring
    have hu : (0:ℝ) ≤ 2*(k:ℝ) := by positivity
    have hv : (0:ℝ) ≤ (d:ℝ)-1 := by linarith
    have hbr : (0:ℝ) ≤ (1 + 8*(2*(k:ℝ)) + 4*((d:ℝ)-1) + 16*(2*(k:ℝ))*((d:ℝ)-1)
        + 3*(2*(k:ℝ))^2 + 2*((d:ℝ)-1)^2 + 4*(2*(k:ℝ))^2*((d:ℝ)-1)
        + 6*(2*(k:ℝ))*((d:ℝ)-1)^2) := by
      nlinarith [mul_nonneg hu hv, sq_nonneg (2*(k:ℝ)), sq_nonneg ((d:ℝ)-1),
        mul_nonneg (sq_nonneg (2*(k:ℝ))) hv, mul_nonneg hu (sq_nonneg ((d:ℝ)-1))]
    have hm : (0:ℝ) ≤ 2*(k:ℝ)+1 := le_of_lt hn0
    have hnonneg : (0:ℝ) ≤ (2*(k:ℝ)+1)*((2*(k:ℝ)+1)+2*d)^2 * (4*(k:ℝ)+1)
        - 2*(2*(k:ℝ)+1)^2*((2*(k:ℝ)+1)+d)^2 := by
      rw [hdiff]
      exact mul_nonneg hm hbr
    linarith
  exact hle.trans h4

end AverageSensitivity
/- End source module AverageSensitivity.WallisMAD. -/

/- Begin source module AverageSensitivity.EdgeComparison32 (AverageSensitivity/EdgeComparison32.lean). -/
/-!
# Edge comparison with constant 3/2 (Giraudin Lemma 3)

Formalisation of the edge-comparison improvement in D. N. Giraudin,
"An edge comparison with constant 3/2 and the coefficient 6/sqrt(2 pi) for the
average sensitivity of polynomial threshold functions", Hexagon
preprint 2611.00439v1 (2026), Lemma 3, adapted to the in-tree
weighted-grading notation.

For a grading matrix `M = centeredGrading P` from an orthogonal projection
family `P` which is block-tridiagonal for every coordinate sign matrix `Z_i`,
and any sign function `h`, the number of ordered equal-sign edges of `h` is at
most `3/2` times the Hilbert-Schmidt square of the anticommutator `M*H + H*M`,
improving OpenAI's factor `2` (`edge_recovery`).

Proof skeleton (following Giraudin):
* With `A_i` the grade-diagonal part of `Z_i` and `B_i` its grade-(+1) part,
  `Z_i = A_i + B_i + B_i^*`, `B_i^2 = 0`, `A_i^2 + B_i B_i^* + B_i^* B_i = 1`,
  and `G_i := Z_i M Z_i - M` satisfies `G_i^2 = 1 - A_i^2`.
* Entrywise on the diagonal: `∑_{y} (x_i y_i - 1)^2 ‖M x y‖^2 = 1 - ‖A_i δx‖^2`,
  i.e. (dividing by 4) each coordinate deficit equals `a_i(x)/4` plus the mass
  at distance at least 2 in differing coordinates.
* Summing over all `x, i` gives the identity
  `A₀ = (1/4)∑_i ‖A_i‖^2_HS + ∑_{ρ≥2} (ρ-1) ‖Mxy‖^2` where `A₀` is the diagonal
  mass of `M` and `ρ = hammingDist`.
* Summing over equal slots `(x,i)` (with `h(flip i x) = h x`) and comparing with
  `(1/4)‖MH+HM‖^2 = A₀ + A_h + F_h`, the excess is a sum over unordered pairs
  `{x,y}`, `ρ ≥ 2`, of `‖Mxy‖^2 (2 - c(x,y) - 2·1{h x = h y})` where
  `c(x,y) = ν(x,y) + ν(y,x)` counts, over coordinates where `x,y` differ, the
  unequal edges incident to `x` resp. `y`. Equal-sign pairs contribute `≤ 0` when
  `h x ≠ h y` and `ρ = 2` the square argument gives `c(x,y) ≥ 2`, so only
  `ρ ≥ 3`, `h x ≠ h y` pairs contribute, each at most `2‖Mxy‖^2`.
* Hence `|E_h| ≤ ‖MH+HM‖^2 + 4·∑_{ρ≥3, ordered} ‖Mxy‖^2 ≤ ‖MH+HM‖^2 + 2A₀`
  and `A₀ ≤ (1/4)‖MH+HM‖^2`, giving `|E_h| ≤ (3/2)‖MH+HM‖^2`.
-/

open scoped BigOperators Matrix

namespace AverageSensitivity

open OAI.LeanBlast.GotsmanLinial

variable {n : ℕ} {P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ}

/-! ## Diagonal and off-diagonal parts of a coordinate sign matrix -/

/-- The grade-diagonal part of an operator: `A = ∑ k, P k * Z * P k`. -/
noncomputable def gradeDiag (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (Z : Matrix (Cube n) (Cube n) ℂ) : Matrix (Cube n) (Cube n) ℂ :=
  ∑ k, P k * Z * P k

/-- The grade-(+1) part of an operator (blocks `P s * Z * P r` with `s = r+1`). -/
noncomputable def gradeUp (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (Z : Matrix (Cube n) (Cube n) ℂ) : Matrix (Cube n) (Cube n) ℂ :=
  ∑ s : Fin (n + 1), ∑ r : Fin (n + 1),
    (if s.val = r.val + 1 then P s * Z * P r else 0)

/-- The grade-(-1) part of an operator (blocks `P s * Z * P r` with `r = s+1`). -/
noncomputable def gradeDown (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (Z : Matrix (Cube n) (Cube n) ℂ) : Matrix (Cube n) (Cube n) ℂ :=
  ∑ s : Fin (n + 1), ∑ r : Fin (n + 1),
    (if r.val = s.val + 1 then P s * Z * P r else 0)

theorem gradeDiag_conjTranspose (hP : OrthogonalProjectionFamily P) (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) :
    (gradeDiag P Z).conjTranspose = gradeDiag P Z := by
  simp only [gradeDiag, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [hP.conjTranspose_eq, hZ, Matrix.mul_assoc]

theorem gradeUp_conjTranspose (hP : OrthogonalProjectionFamily P) (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) :
    (gradeUp P Z).conjTranspose = gradeDown P Z := by
  classical
  simp only [gradeUp, gradeDown, Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with hsr
  · simp only [Matrix.conjTranspose_mul, hP.conjTranspose_eq, hZ, Matrix.mul_assoc]
  · simp


/-- Blocks of the grade-diagonal part: only diagonal blocks survive. -/
theorem gradeDiag_block (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * gradeDiag P Z * P r = if s = r then P s * Z * P r else 0 := by
  classical
  have h1 : P s * gradeDiag P Z * P r =
      ∑ k : Fin (n + 1), P s * (P k * Z * P k) * P r := by
    simp only [gradeDiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [h1]
  by_cases hsr : s = r
  · subst r
    rw [if_pos rfl]
    rw [Finset.sum_eq_single s]
    · have hss : P s * (P s * Z * P s) * P s = (P s * P s) * Z * (P s * P s) := by
        simp only [Matrix.mul_assoc]
      rw [hss, hP.idempotent s]
    · intro t _ hts
      have hst : s ≠ t := fun h => hts h.symm
      simp only [← Matrix.mul_assoc, hP.orthogonal s t hst, Matrix.zero_mul]
    · simp
  · rw [if_neg hsr]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h1t : s = t
    · subst t
      simp only [Matrix.mul_assoc, hP.orthogonal s r hsr, Matrix.mul_zero]
    · simp only [← Matrix.mul_assoc, hP.orthogonal s t h1t, Matrix.zero_mul]

/-- Blocks of the grade-(+1) part: only blocks with `s = r+1` survive. -/
theorem gradeUp_block (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * gradeUp P Z * P r =
      if s.val = r.val + 1 then P s * Z * P r else 0 := by
  classical
  have hsum : P s * gradeUp P Z * P r =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        P s * ((if a.val = b.val + 1 then P a * Z * P b else 0) * P r) := by
    simp only [gradeUp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [hsum]
  have hterm : ∀ a b : Fin (n + 1),
      P s * ((if a.val = b.val + 1 then P a * Z * P b else 0) * P r) =
        if (a.val = b.val + 1 ∧ a = s ∧ b = r) then P s * Z * P r else 0 := by
    intro a b
    by_cases hcond : a.val = b.val + 1 ∧ a = s ∧ b = r
    · obtain ⟨h1, rfl, rfl⟩ := hcond
      rw [if_pos h1, if_pos (And.intro h1 (And.intro rfl rfl))]
      have hss : P a * (P a * Z * P b * P b) = P a * Z * P b := by
        calc P a * (P a * Z * P b * P b) = (P a * P a) * Z * (P b * P b) := by
              simp only [Matrix.mul_assoc]
          _ = P a * Z * P b := by rw [hP.idempotent a, hP.idempotent b]
      exact hss
    · rw [if_neg hcond]
      by_cases h1 : a.val = b.val + 1
      · rw [if_pos h1]
        by_cases ha : a = s
        · subst a
          have hb : b ≠ r := fun hb => hcond ⟨h1, rfl, hb⟩
          simp only [Matrix.mul_assoc, hP.orthogonal b r hb, Matrix.mul_zero]
        · simp only [← Matrix.mul_assoc, hP.orthogonal s a (fun h => ha h.symm), Matrix.zero_mul]
      · rw [if_neg h1, Matrix.zero_mul, Matrix.mul_zero]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  by_cases hsr : s.val = r.val + 1
  · rw [if_pos hsr]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [if_pos (And.intro hsr (And.intro rfl rfl))]
      · intro b _ hbr
        rw [if_neg]
        rintro ⟨-, -, hb⟩
        exact hbr hb
      · simp
    · intro a _ has
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨-, ha, -⟩
      exact has ha
    · simp
  · rw [if_neg hsr]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro ⟨h1, rfl, rfl⟩
    exact hsr h1

/-- Blocks of the grade-(-1) part: only blocks with `r = s+1` survive. -/
theorem gradeDown_block (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * gradeDown P Z * P r =
      if r.val = s.val + 1 then P s * Z * P r else 0 := by
  classical
  have hsum : P s * gradeDown P Z * P r =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        P s * ((if b.val = a.val + 1 then P a * Z * P b else 0) * P r) := by
    simp only [gradeDown, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [hsum]
  have hterm : ∀ a b : Fin (n + 1),
      P s * ((if b.val = a.val + 1 then P a * Z * P b else 0) * P r) =
        if (b.val = a.val + 1 ∧ a = s ∧ b = r) then P s * Z * P r else 0 := by
    intro a b
    by_cases hcond : b.val = a.val + 1 ∧ a = s ∧ b = r
    · obtain ⟨h1, rfl, rfl⟩ := hcond
      rw [if_pos h1, if_pos (And.intro h1 (And.intro rfl rfl))]
      have hss : P a * (P a * Z * P b * P b) = P a * Z * P b := by
        calc P a * (P a * Z * P b * P b) = (P a * P a) * Z * (P b * P b) := by
              simp only [Matrix.mul_assoc]
          _ = P a * Z * P b := by rw [hP.idempotent a, hP.idempotent b]
      exact hss
    · rw [if_neg hcond]
      by_cases h1 : b.val = a.val + 1
      · rw [if_pos h1]
        by_cases ha : a = s
        · subst a
          have hb : b ≠ r := fun hb => hcond ⟨h1, rfl, hb⟩
          simp only [Matrix.mul_assoc, hP.orthogonal b r hb, Matrix.mul_zero]
        · simp only [← Matrix.mul_assoc, hP.orthogonal s a (fun h => ha h.symm), Matrix.zero_mul]
      · rw [if_neg h1, Matrix.zero_mul, Matrix.mul_zero]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  by_cases hsr : r.val = s.val + 1
  · rw [if_pos hsr]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [if_pos (And.intro hsr (And.intro rfl rfl))]
      · intro b _ hbr
        rw [if_neg]
        rintro ⟨-, -, hb⟩
        exact hbr hb
      · simp
    · intro a _ has
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨-, ha, -⟩
      exact has ha
    · simp
  · rw [if_neg hsr]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro ⟨h1, rfl, rfl⟩
    exact hsr h1


/-- `Z` decomposes as grade-diagonal + grade-up + grade-down when block-tridiagonal. -/
theorem eq_gradeDiag_add_gradeUp_add_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (htri : BlockTridiagonal P Z) :
    Z = gradeDiag P Z + gradeUp P Z + gradeDown P Z := by
  classical
  apply projection_block_ext hP
  intro s r
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    gradeDiag_block hP, gradeUp_block hP, gradeDown_block hP]
  by_cases hdiag : r = s
  · subst s
    simp only [show ¬ (r.val = r.val + 1) by omega, if_false, add_zero, if_true]
  · by_cases hup : r.val = s.val + 1
    · rw [if_neg hdiag, if_pos hup, if_neg (by omega : ¬ s.val = r.val + 1), add_zero, zero_add]
    · by_cases hdown : s.val = r.val + 1
      · rw [if_neg hdiag, if_neg hup, if_pos hdown, add_zero]
        simp
      · rw [if_neg hdiag, if_neg hup, if_neg hdown, add_zero, add_zero]
        have hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val := by omega
        exact htri s r hfar.symm


/-- Block of a product: `P s * (X * Y) * P r = ∑ t, (P s * X * P t) * (P t * Y * P r)`. -/
theorem block_mul (hP : OrthogonalProjectionFamily P)
    (X Y : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * (X * Y) * P r = ∑ t : Fin (n + 1), (P s * X * P t) * (P t * Y * P r) := by
  have h1 : P s * (X * Y) * P r = P s * X * (∑ t : Fin (n + 1), P t) * Y * P r := by
    rw [hP.sum_eq_one]
    simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [h1, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  have hid : P t * (P t * (Y * P r)) = P t * (Y * P r) := by
    rw [← Matrix.mul_assoc, hP.idempotent t]
  simp only [Matrix.mul_assoc, hid]

/-- The grade-(+1) part squares to zero: shift-by-2 blocks of `Z*Z` vanish by tridiagonality
applied to the *product* formula — in fact `B*B` has only shift-2 blocks, and each such block
is a sum of products of `Z`-blocks each of which... (proved via: `B*B` blocks at shift 2 equal
`(Z*Z)` shift-2 blocks which vanish since `Z*Z = 1` has no shift-2 part). -/
theorem gradeUp_mul_self (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ2 : Z * Z = 1) (htri : BlockTridiagonal P Z) :
    gradeUp P Z * gradeUp P Z = 0 := by
  classical
  apply projection_block_ext hP
  intro r s
  rw [block_mul hP]
  simp_rw [gradeUp_block hP]
  simp only [Matrix.mul_zero, Matrix.zero_mul]
  apply Finset.sum_eq_zero
  intro t _
  by_cases hst : s.val = t.val + 1
  · by_cases htr : t.val = r.val + 1
    · -- shift-2 block: vanishes because Z*Z = 1 has no shift-2 block
      have hblock : P s * (Z * Z) * P r = 0 := by
        rw [hZ2]
        have hab : s ≠ r := by
          intro h
          subst h
          omega
        simp [hP.orthogonal s r hab]
      have hprod : P s * (Z * Z) * P r =
          ∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r) :=
        block_mul hP Z Z s r
      rw [hprod] at hblock
      have hsingle : (∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r)) =
          (P s * Z * P t) * (P t * Z * P r) := by
        rw [Finset.sum_eq_single t]
        · intro u _ hut
          by_cases h1 : u.val + 1 < s.val ∨ s.val + 1 < u.val
          · rw [htri u s h1, Matrix.zero_mul]
          · by_cases h2 : r.val + 1 < u.val ∨ u.val + 1 < r.val
            · rw [htri r u h2, Matrix.mul_zero]
            · exfalso
              apply hut
              apply Fin.ext
              omega
        · simp
      rw [hsingle] at hblock
      rw [if_pos hst, if_pos htr]
      exact hblock
    · rw [if_neg htr, Matrix.mul_zero]
  · rw [if_neg hst, Matrix.zero_mul]


/-- The grade-(-1) part is the conjugate transpose of the grade-(+1) part (for self-adjoint `Z`). -/
theorem gradeDown_eq_conjTranspose_gradeUp (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) :
    gradeDown P Z = (gradeUp P Z).conjTranspose := by
  rw [gradeUp_conjTranspose hP Z hZ]



/-- `D * D = 0` for the grade-down part `D = B^*`. -/
theorem gradeDown_mul_self (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    gradeDown P Z * gradeDown P Z = 0 := by
  have h := congrArg Matrix.conjTranspose (gradeUp_mul_self hP Z hZ2 htri)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h
  rw [show (gradeUp P Z).conjTranspose = gradeDown P Z from
    (gradeDown_eq_conjTranspose_gradeUp hP Z hZ).symm] at h
  exact h



/-- The diagonal blocks of a product of a grade-(+1) part with a grade-diagonal part vanish. -/
theorem diag_block_gradeUp_gradeDiag (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeUp P Z * gradeDiag P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeUp_block hP, gradeDiag_block hP]
  by_cases h1 : s.val = t.val + 1
  · rw [if_pos h1]
    by_cases h2 : t = s
    · subst t; omega
    · rw [if_neg h2, Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem diag_block_gradeDiag_gradeUp (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeDiag P Z * gradeUp P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDiag_block hP, gradeUp_block hP]
  by_cases h1 : s = t
  · subst t
    rw [if_pos rfl, if_neg (by omega : ¬ s.val = s.val + 1), Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem diag_block_gradeDown_gradeDiag (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeDown P Z * gradeDiag P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDown_block hP, gradeDiag_block hP]
  by_cases h1 : t.val = s.val + 1
  · rw [if_pos h1]
    by_cases h2 : t = s
    · subst t; omega
    · rw [if_neg h2, Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem diag_block_gradeDiag_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeDiag P Z * gradeDown P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDiag_block hP, gradeDown_block hP]
  by_cases h1 : s = t
  · subst t
    rw [if_pos rfl, if_neg (by omega : ¬ s.val = s.val + 1), Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

/-- Off-diagonal blocks of shift-0 products vanish: `A*A`, `B*D`, `D*B` have only
diagonal blocks. -/
theorem offdiag_block_gradeDiag_gradeDiag (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) {s r : Fin (n + 1)} (h : s ≠ r) :
    P s * (gradeDiag P Z * gradeDiag P Z) * P r = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDiag_block hP, gradeDiag_block hP]
  by_cases h1 : s = t
  · subst t
    rw [if_pos rfl, if_neg h, Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem offdiag_block_gradeUp_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) {s r : Fin (n + 1)} (h : s ≠ r) :
    P s * (gradeUp P Z * gradeDown P Z) * P r = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeUp_block hP, gradeDown_block hP]
  split_ifs with h1 h2
  · exact absurd (Fin.ext (by omega : s.val = r.val)) h
  · simp
  · simp
  · simp
theorem offdiag_block_gradeDown_gradeUp (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) {s r : Fin (n + 1)} (h : s ≠ r) :
    P s * (gradeDown P Z * gradeUp P Z) * P r = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDown_block hP, gradeUp_block hP]
  split_ifs with h1 h2
  · exact absurd (Fin.ext (by omega : s.val = r.val)) h
  · simp
  · simp
  · simp

/-- Shift-zero identity: `A^2 + B * D + D * B = 1` where `D = B^*` is grade-down. -/
theorem gradeDiag_sq_add_down (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    gradeDiag P Z * gradeDiag P Z + gradeUp P Z * gradeDown P Z +
      gradeDown P Z * gradeUp P Z = 1 := by
  classical
  have hdec : Z = gradeDiag P Z + gradeUp P Z + gradeDown P Z :=
    eq_gradeDiag_add_gradeUp_add_gradeDown hP Z htri
  have hB2 : gradeUp P Z * gradeUp P Z = 0 := gradeUp_mul_self hP Z hZ2 htri
  -- gradeDown^2 = 0 by the symmetric shift argument (same proof with roles reversed):
  have hD2 : gradeDown P Z * gradeDown P Z = 0 := by
    apply projection_block_ext hP
    intro r s
    rw [block_mul hP]
    simp_rw [gradeDown_block hP]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with h1 h2
    · -- shift -2 block of Z*Z
      have hblock : P s * (Z * Z) * P r = 0 := by
        rw [hZ2]
        have hab : s ≠ r := by
          intro h
          subst h
          omega
        simp [hP.orthogonal s r hab]
      have hprod : P s * (Z * Z) * P r =
          ∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r) :=
        block_mul hP Z Z s r
      rw [hprod] at hblock
      have hsingle : (∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r)) =
          (P s * Z * P t) * (P t * Z * P r) := by
        rw [Finset.sum_eq_single t]
        · intro u _ hut
          by_cases hc1 : u.val + 1 < s.val ∨ s.val + 1 < u.val
          · rw [htri u s hc1, Matrix.zero_mul]
          · by_cases hc2 : r.val + 1 < u.val ∨ u.val + 1 < r.val
            · rw [htri r u hc2, Matrix.mul_zero]
            · exfalso
              apply hut
              apply Fin.ext
              omega
        · simp
      rw [hsingle] at hblock
      exact hblock
    · simp
    · simp
    · simp
  have hZZ : (gradeDiag P Z + gradeUp P Z + gradeDown P Z) *
      (gradeDiag P Z + gradeUp P Z + gradeDown P Z) = 1 := by
    rw [← hdec]; exact hZ2
  have hexp : (gradeDiag P Z + gradeUp P Z + gradeDown P Z) *
        (gradeDiag P Z + gradeUp P Z + gradeDown P Z) =
      (gradeDiag P Z * gradeDiag P Z + gradeUp P Z * gradeDown P Z + gradeDown P Z * gradeUp P Z)
        + (gradeDiag P Z * gradeUp P Z + gradeUp P Z * gradeDiag P Z
          + gradeDiag P Z * gradeDown P Z + gradeDown P Z * gradeDiag P Z)
        + (gradeUp P Z * gradeUp P Z + gradeDown P Z * gradeDown P Z) := by
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hexp, hB2, hD2, add_zero] at hZZ
  apply projection_block_ext hP
  intro r s
  have hz := congrArg (fun X => P s * X * P r) hZZ
  simp only [Matrix.mul_add, Matrix.add_mul] at hz
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  by_cases hsr : s = r
  · subst r
    -- hz : P s * (shift0 + shift1) * P s = P s * 1 * P s; diagonal blocks of shift1 terms vanish
    rw [Matrix.mul_one] at hz
    have e1 : P s * (gradeDiag P Z * gradeUp P Z) * P s = 0 := diag_block_gradeDiag_gradeUp hP Z s
    have e2 : P s * (gradeUp P Z * gradeDiag P Z) * P s = 0 := diag_block_gradeUp_gradeDiag hP Z s
    have e3 : P s * (gradeDiag P Z * gradeDown P Z) * P s = 0 := diag_block_gradeDiag_gradeDown hP Z s
    have e4 : P s * (gradeDown P Z * gradeDiag P Z) * P s = 0 := diag_block_gradeDown_gradeDiag hP Z s
    rw [e1, e2, e3, e4] at hz
    simp only [add_zero, Matrix.mul_zero, Matrix.zero_mul] at hz
    rw [Matrix.mul_one]
    exact hz
  · have hab : s ≠ r := hsr
    have e1 : P s * (gradeDiag P Z * gradeDiag P Z) * P r = 0 :=
      offdiag_block_gradeDiag_gradeDiag hP Z hab
    have e2 : P s * (gradeUp P Z * gradeDown P Z) * P r = 0 :=
      offdiag_block_gradeUp_gradeDown hP Z hab
    have e3 : P s * (gradeDown P Z * gradeUp P Z) * P r = 0 :=
      offdiag_block_gradeDown_gradeUp hP Z hab
    rw [e1, e2, e3]
    simp only [add_zero]
    have hone : P s * (1 : Matrix (Cube n) (Cube n) ℂ) * P r = 0 := by
      rw [Matrix.mul_one]; exact hP.orthogonal s r hab
    rw [hone]

/-- `A^2 + B * B^* + B^* * B = 1` for self-adjoint `Z`. -/
theorem gradeDiag_sq_add (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    gradeDiag P Z * gradeDiag P Z + gradeUp P Z * (gradeUp P Z).conjTranspose +
      (gradeUp P Z).conjTranspose * gradeUp P Z = 1 := by
  rw [← gradeDown_eq_conjTranspose_gradeUp hP Z hZ]
  exact gradeDiag_sq_add_down hP Z hZ2 htri


/-- The centered grading is self-adjoint (real weights, self-adjoint projections). -/
theorem centeredGrading_conjTranspose (hP : OrthogonalProjectionFamily P) :
    (centeredGrading P).conjTranspose = centeredGrading P := by
  simp only [centeredGrading, matrixGrading, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, hP.conjTranspose_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- The commutator `[M, Z]` for the centered grading equals `B - D` where
`B` is the grade-(+1) part and `D` the grade-(-1) part. -/
theorem commutator_eq_gradeUp_sub_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (htri : BlockTridiagonal P Z) :
    centeredGrading P * Z - Z * centeredGrading P =
      gradeUp P Z - gradeDown P Z := by
  classical
  have hdeg : degreeGrading P * Z - Z * degreeGrading P =
      gradeUp P Z - gradeDown P Z := by
    apply projection_block_ext hP
    intro r s
    have hblock : P s * (degreeGrading P * Z - Z * degreeGrading P) * P r =
        (((s.val : ℝ) - (r.val : ℝ) : ℝ) : ℂ) • (P s * Z * P r) :=
      projection_commutator hP (fun k => (k.val : ℝ)) Z r s
    rw [hblock, Matrix.mul_sub, Matrix.sub_mul, gradeUp_block hP, gradeDown_block hP]
    by_cases h1 : s.val = r.val + 1
    · have hw : (s.val : ℝ) - (r.val : ℝ) = (1 : ℝ) := by
        have hcast : (s.val : ℝ) = (r.val : ℝ) + 1 := by exact_mod_cast h1
        linarith
      rw [if_pos h1, if_neg (by omega : ¬ r.val = s.val + 1), hw]
      simp
    · by_cases h2 : r.val = s.val + 1
      · have hw : (s.val : ℝ) - (r.val : ℝ) = (-1 : ℝ) := by
          have hcast : (r.val : ℝ) = (s.val : ℝ) + 1 := by exact_mod_cast h2
          linarith
        rw [if_neg h1, if_pos h2, hw]
        simp
      · rw [if_neg h1, if_neg h2, sub_zero]
        by_cases hsr : s = r
        · subst r
          have hw : (s.val : ℝ) - (s.val : ℝ) = (0 : ℝ) := by ring
          rw [hw]
          simp
        · have hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val := by
            by_cases hlt : r.val < s.val
            · left; omega
            · right; omega
          rw [htri r s hfar]
          simp
  have hcen := centeredGrading_eq hP
  rw [hcen]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  -- scalar part cancels: (c • 1) * Z - Z * (c • 1) = 0
  have hgoal : degreeGrading P * Z - ((((n : ℝ) / 2 : ℝ) : ℂ)) • Z -
      (Z * degreeGrading P - ((((n : ℝ) / 2 : ℝ) : ℂ)) • Z) =
      degreeGrading P * Z - Z * degreeGrading P := by abel
  rw [hgoal]
  exact hdeg

/-- Giraudin's identity: `(Z * M * Z - M)^2 = 1 - A^2`. -/
theorem grade_conjugate_sq_eq (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    (Z * centeredGrading P * Z - centeredGrading P) *
        (Z * centeredGrading P * Z - centeredGrading P) =
      1 - gradeDiag P Z * gradeDiag P Z := by
  classical
  set M := centeredGrading P with hMdef
  set A := gradeDiag P Z with hAdef
  set B := gradeUp P Z with hBdef
  set D := gradeDown P Z with hDdef
  have hMs : M.conjTranspose = M := centeredGrading_conjTranspose hP
  have hB2 : B * B = 0 := gradeUp_mul_self hP Z hZ2 htri
  have hD2 : D * D = 0 := gradeDown_mul_self hP Z hZ hZ2 htri
  have hshift0 : A * A + B * D + D * B = 1 := gradeDiag_sq_add_down hP Z hZ2 htri
  have hcomm : M * Z - Z * M = B - D := commutator_eq_gradeUp_sub_gradeDown hP Z htri
  have hGself : (Z * M * Z - M).conjTranspose = Z * M * Z - M := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hZ, hMs, Matrix.mul_assoc]
  have hGfac : Z * M * Z - M = Z * (M * Z - Z * M) := by
    rw [Matrix.mul_sub]
    have htmp : Z * (Z * M) = M := by
      rw [← Matrix.mul_assoc, hZ2, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [show Z * (M * Z) = Z * M * Z from (Matrix.mul_assoc Z M Z).symm, htmp]
  have hG2 : (Z * M * Z - M) * (Z * M * Z - M) = (B - D).conjTranspose * (B - D) := by
    calc (Z * M * Z - M) * (Z * M * Z - M)
        = (Z * M * Z - M).conjTranspose * (Z * M * Z - M) := by rw [hGself]
      _ = (Z * (M * Z - Z * M)).conjTranspose * (Z * (M * Z - Z * M)) := by rw [hGfac]
      _ = (M * Z - Z * M).conjTranspose * (M * Z - Z * M) := by
          rw [Matrix.conjTranspose_mul, hZ]
          have hassoc : (M * Z - Z * M).conjTranspose * Z * (Z * (M * Z - Z * M)) =
              (M * Z - Z * M).conjTranspose * ((Z * Z) * (M * Z - Z * M)) := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, hZ2, Matrix.one_mul]
      _ = (B - D).conjTranspose * (B - D) := by rw [hcomm]
  have hCstar : (B - D).conjTranspose = D - B := by
    have e1 : B.conjTranspose = D := (gradeDown_eq_conjTranspose_gradeUp hP Z hZ).symm
    have e2 : D.conjTranspose = B := by
      have h := congrArg Matrix.conjTranspose (gradeUp_conjTranspose hP Z hZ)
      simp only [Matrix.conjTranspose_conjTranspose] at h
      exact h.symm
    rw [Matrix.conjTranspose_sub, e1, e2]
  rw [hG2, hCstar]
  have hexp : (D - B) * (B - D) = B * D + D * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hB2, hD2]
    simp only [sub_zero, zero_sub]
    abel
  rw [hexp]
  have : B * D + D * B = 1 - A * A := by
    have h := hshift0
    -- A*A + B*D + D*B = 1  ⇒  B*D + D*B = 1 - A*A
    rw [← h]
    abel
  exact this

/-- Squared norm of `z * conj z` form: `z * (starRingEnd ℂ) z = (‖z‖^2 : ℂ)`. -/
theorem mul_conj_eq_normSq_cast (z : ℂ) :
    z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  exact mul_comm _ _

/-- The square argument (Giraudin Step 3): if `x, y` differ exactly at `i, j`
and `h x ≠ h y`, then `ν(x,y) + ν(y,x) ≥ 2`. -/
theorem square_argument {h : Cube n → ℝ} {x y : Cube n} {i j : Fin n} (hij : i ≠ j)
    (hxi : x i ≠ y i) (hxj : x j ≠ y j)
    (hxy : ∀ k, x k ≠ y k → k = i ∨ k = j) (hne : h x ≠ h y) :
    (2 : ℝ) ≤ (∑ k : Fin n, (if x k ≠ y k ∧ h (flip k x) ≠ h x then (1 : ℝ) else 0)) +
      (∑ k : Fin n, (if x k ≠ y k ∧ h (flip k y) ≠ h y then (1 : ℝ) else 0)) := by
  classical
  have hsum_eq : ∀ z : Cube n, (∑ k : Fin n,
      (if x k ≠ y k ∧ h (flip k z) ≠ h z then (1 : ℝ) else 0)) =
      (if h (flip i z) ≠ h z then (1 : ℝ) else 0) +
      (if h (flip j z) ≠ h z then (1 : ℝ) else 0) := by
    intro z
    have hsubset : (∑ k ∈ ({i, j} : Finset (Fin n)),
        (if x k ≠ y k ∧ h (flip k z) ≠ h z then (1 : ℝ) else 0)) =
        ∑ k : Fin n, (if x k ≠ y k ∧ h (flip k z) ≠ h z then (1 : ℝ) else 0) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      obtain ⟨hki, hkj⟩ := hk
      have hnot : ¬ (x k ≠ y k ∧ h (flip k z) ≠ h z) := by
        intro hc
        rcases hxy k hc.1 with h | h
        · exact hki h
        · exact hkj h
      rw [if_neg hnot]
    rw [← hsubset, Finset.sum_pair hij]
    have ei : (if x i ≠ y i ∧ h (flip i z) ≠ h z then (1 : ℝ) else 0) =
        (if h (flip i z) ≠ h z then (1 : ℝ) else 0) := by
      by_cases hc : h (flip i z) ≠ h z
      · rw [if_pos hc, if_pos ⟨hxi, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    have ej : (if x j ≠ y j ∧ h (flip j z) ≠ h z then (1 : ℝ) else 0) =
        (if h (flip j z) ≠ h z then (1 : ℝ) else 0) := by
      by_cases hc : h (flip j z) ≠ h z
      · rw [if_pos hc, if_pos ⟨hxj, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    rw [ei, ej]
  have hflipi : flip i y = flip j x := by
    funext k
    by_cases hki : k = i
    · subst k
      rw [flip_apply_same, flip_apply_ne j x i hij]
      cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
    · by_cases hkj : k = j
      · subst k
        rw [flip_apply_ne i y j hij.symm, flip_apply_same]
        cases hxj' : x j <;> cases hyj' : y j <;> simp [hxj', hyj'] at hxj ⊢
      · have hxyk : x k = y k := by
          by_contra hc
          rcases hxy k hc with h | h
          · exact hki h
          · exact hkj h
        rw [flip_apply_ne i y k hki, flip_apply_ne j x k hkj, hxyk]
  have hflipj : flip j y = flip i x := by
    funext k
    by_cases hkj : k = j
    · subst k
      rw [flip_apply_same, flip_apply_ne i x j hij.symm]
      cases hxj' : x j <;> cases hyj' : y j <;> simp [hxj', hyj'] at hxj ⊢
    · by_cases hki : k = i
      · subst k
        rw [flip_apply_ne j y i hij, flip_apply_same]
        cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
      · have hxyk : x k = y k := by
          by_contra hc
          rcases hxy k hc with h | h
          · exact hki h
          · exact hkj h
        rw [flip_apply_ne j y k hkj, flip_apply_ne i x k hki, hxyk]
  rw [hsum_eq x, hsum_eq y, hflipi, hflipj]
  have key : ∀ hx hy a b : ℝ, hx ≠ hy →
      (2 : ℝ) ≤ (if a ≠ hx then (1 : ℝ) else 0) + (if b ≠ hx then (1 : ℝ) else 0) +
        ((if b ≠ hy then (1 : ℝ) else 0) + (if a ≠ hy then (1 : ℝ) else 0)) := by
    intro hx hy a b hne'
    by_cases h1 : a = hx <;> by_cases h2 : b = hx <;> by_cases h3 : b = hy <;>
      by_cases h4 : a = hy <;> simp_all <;> linarith
  exact key (h x) (h y) (h (flip i x)) (h (flip j x)) hne


/-- `hammingDist` as a sum of indicators. -/
theorem hammingDist_eq_sum_ind (x y : Cube n) :
    (hammingDist x y : ℝ) = ∑ i : Fin n, (if x i ≠ y i then (1 : ℝ) else 0) := by
  classical
  simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ≠ y i <;> simp [h]


end AverageSensitivity

/-!
# The negative part of the binomial grading

New argument and Lean proofs developed on December 13, 2026.
Use the negative part of the centered grading shifted by d/2. Average the
two adjacent integer cutoffs before taking the skew part with respect to H.
The conjugate coordinate differences split into orthogonal pairs.
An alternating projection gives an exact sum of the resulting energy bound.
See the separate proof note for a guide to the declarations.
-/

/-! ## RowMeasures -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

abbrev Level (n : ℕ) := Fin (n+1)
abbrev Mat (n : ℕ) := Matrix (Cube n) (Cube n) ℂ
abbrev Grading (n : ℕ) := Level n → Mat n

def origin (n : ℕ) (j : Level n) : ℝ := (j.val:ℝ)-(n:ℝ)/2
def sqCol (A : Mat n) (x : Cube n) := ∑ y, ‖A y x‖^2

lemma diag_gram (A : Mat n) (x : Cube n) :
    (Aᴴ * A) x x= (sqCol A x:ℂ) := by
  rw [Matrix.mul_apply,sqCol,Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Matrix.conjTranspose_apply,mul_comm]
  exact mul_conj_eq_normSq_cast _

lemma gram_re (A : Mat n) (x : Cube n) :
    ((Aᴴ * A) x x).re=sqCol A x := by rw [diag_gram,Complex.ofReal_re]

lemma herm_entry {A : Mat n} (h : Aᴴ=A) (x y : Cube n) :
    conj (A y x)=A x y := by
  have he := congrArg (fun B : Mat n => B x y) h
  dsimp only [Matrix.conjTranspose_apply] at he
  exact he

lemma herm_norm {A : Mat n} (h : Aᴴ=A) (x y : Cube n) :
    ‖A x y‖=‖A y x‖ := by
  rw [←herm_entry h x y,Complex.norm_conj]

variable {P : Grading n}

lemma multiplier_hermitian (hP : OrthogonalProjectionFamily P) (g : Level n → ℝ) :
    (matrixGrading P g)ᴴ=matrixGrading P g := by
  simp only [matrixGrading,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,hP.conjTranspose_eq]
  exact Finset.sum_congr rfl fun _ _ => by simp

lemma multiplier_product (hP : OrthogonalProjectionFamily P) (g h : Level n → ℝ) :
    matrixGrading P g * matrixGrading P h =
      matrixGrading P (fun j => g j*h j) := by
  rw [show matrixGrading P g=∑ j, (g j:ℂ) • P j from rfl,Matrix.sum_mul,show matrixGrading P (fun j => g j*h j)=∑ j, ((g j*h j:ℝ):ℂ) • P j from rfl]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Matrix.smul_mul,projection_mul_matrixGrading hP,smul_smul,Complex.ofReal_mul]

end GradingGap
end

/-! ## Travel -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

def travel (A : Mat n) (x : Cube n) :=
  ∑ y : Cube n, (hammingDist x y:ℝ) * ‖A x y‖^2

def bracket (A Z : Mat n) := A*Z-Z*A

lemma bracket_entry (A : Mat n) (i : Fin n) (x y : Cube n) :
    bracket A (coordinateSignMatrix i) y x =
      ((cubeCoord x i - cubeCoord y i:ℝ):ℂ) * A y x := by
  simp only [bracket,coordinateSignMatrix,signMatrix,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  push_cast
  ring

lemma bracket_square {A : Mat n} (hA : Aᴴ=A) (i : Fin n) (x y : Cube n) :
    ‖bracket A (coordinateSignMatrix i) y x‖^2 =
      4*((if x i≠y i then (1:ℝ) else 0)*‖A x y‖^2) := by
  rw [bracket_entry,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,herm_norm hA y x]
  cases hx : x i <;> cases hy : y i <;> norm_num [cubeCoord,hx,hy]

theorem travel_commutators {A : Mat n} (hA : Aᴴ=A) (x : Cube n) :
    ∑ i : Fin n, sqCol (bracket A (coordinateSignMatrix i)) x = 4*travel A x := by
  simp only [sqCol,bracket_square hA]
  rw [Finset.sum_comm,travel,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [←Finset.mul_sum,←Finset.sum_mul,hammingDist_eq_sum_ind]

lemma col_one (x : Cube n) : sqCol 1 x=1 := by
  rw [←gram_re,Matrix.conjTranspose_one,Matrix.one_mul]
  simp

lemma col_gram_sandwich (A W : Mat n) (x : Cube n) :
    ((Wᴴ*(Aᴴ*A)*W) x x).re=sqCol (A*W) x := by
  rw [←gram_re,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma col_contract {A B : Mat n} (h : Aᴴ*A=1-Bᴴ*B) (W : Mat n) (x : Cube n) :
    sqCol (A*W) x≤sqCol W x := by
  rw [←col_gram_sandwich,h,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      Matrix.sub_apply,Complex.sub_re,gram_re,col_gram_sandwich]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma projection_contract {A : Mat n} (h : Aᴴ=A) (hi : A*A=A) (W : Mat n)
    (x : Cube n) : sqCol (A*W) x≤sqCol W x := by
  refine col_contract (B:=1-A) ?_ W x
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,h,hi,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero,sub_sub_cancel]

variable {P : Grading n}

lemma grade_bracket_square (hP : OrthogonalProjectionFamily P)
    (Z : Mat n) (hz : Zᴴ=Z) (hs : Z*Z=1) (ht : BlockTridiagonal P Z) :
    (bracket (centeredGrading P) Z)ᴴ * bracket (centeredGrading P) Z =
      1-(gradeDiag P Z)ᴴ*gradeDiag P Z := by
  let M := centeredGrading P
  let G := Z*M*Z-M
  have hG : Gᴴ=G := by
    dsimp only [G,M]
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      hz,centeredGrading_conjTranspose hP,Matrix.mul_assoc]
  have he : bracket (centeredGrading P) Z=Z*G := by
    change M*Z-Z*M=Z*(Z*M*Z-M)
    rw [Matrix.mul_sub,←Matrix.mul_assoc,←Matrix.mul_assoc,hs,Matrix.one_mul]
  rw [he,Matrix.conjTranspose_mul,hz,hG,Matrix.mul_assoc G Z,
      ←Matrix.mul_assoc Z Z,hs,Matrix.one_mul,gradeDiag_conjTranspose hP Z hz]
  exact grade_conjugate_sq_eq hP Z hz hs ht

lemma grade_contraction (hP : OrthogonalProjectionFamily P)
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (i : Fin n) (W : Mat n) (x : Cube n) :
    sqCol (bracket (centeredGrading P) (coordinateSignMatrix i)*W) x≤sqCol W x :=
  col_contract (grade_bracket_square hP _ (coordinateSignMatrix_conjTranspose i)
    (coordinateSignMatrix_mul_self i) (htri i)) W x

end GradingGap
end

/-! ## StairWeights -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

def leftCut (n d : ℕ) := (n-d)/2
def rightCut (n d : ℕ) := (n-d)-(n-d)/2

def stepHeight (k i : ℕ) : ℝ := ((k-i:ℕ):ℝ)
def stepColor (k i : ℕ) : ℝ := (((k-i)%2:ℕ):ℝ)
def steps (k : ℕ) (j : Level n) := stepHeight k j.val
def stripe (k : ℕ) (j : Level n) := stepColor k j.val
def below (k : ℕ) (j : Level n) : ℝ := if j.val≤k then 1 else 0

def U (n : ℕ) (j : Level n) := (n:ℝ)/2 - j.val
def negPart (n d : ℕ) (j : Level n) :=
  (steps (leftCut n d) j + steps (rightCut n d) j)/2

lemma cut_sum (n d : ℕ) : leftCut n d + rightCut n d = n-d := by
  unfold leftCut rightCut; omega

lemma cut_order (n d : ℕ) : leftCut n d≤rightCut n d ∧ rightCut n d≤leftCut n d+1 := by
  unfold leftCut rightCut; omega

lemma step_zero {k : ℕ} {j : Level n} (h : k≤j.val) : steps k j=0 := by
  simp [steps,stepHeight,Nat.sub_eq_zero_of_le h]

lemma step_sub {k : ℕ} {j : Level n} (h : j.val≤k) :
    steps k j=(k:ℝ)-(j.val:ℝ) := Nat.cast_sub h

lemma negPart_zero {j : Level n} (h : rightCut n d≤j.val) :
    negPart n d j=0 := by
  rw [negPart,step_zero h,step_zero ((cut_order n d).1.trans h)]
  norm_num

lemma negPart_value (n d : ℕ) (j : Level n) :
    negPart n d j=max (U n j-(d:ℝ)/2) 0 := by
  have he : leftCut n d-j.val+(rightCut n d-j.val)=n-(d+2*j.val) := by
    unfold leftCut rightCut
    omega
  have hc : negPart n d j=(((n-(d+2*j.val)):ℕ):ℝ)/2 := by
    rw [negPart,steps,steps,stepHeight,stepHeight,←Nat.cast_add,he]
  rw [hc,U]
  by_cases h : d+2*j.val≤n
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have ht : (d:ℝ)+2*j.val≤n := by exact_mod_cast h
    rw [max_eq_left (by linarith)]
    ring
  have hs : (n:ℝ)<d+2*(j.val:ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
  rw [max_eq_right (by linarith),Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  norm_num

lemma step_alternates (k i : ℕ) :
    stepHeight k i-stepColor k i=stepHeight k (i+1)+stepColor k (i+1) := by
  have he : k-i = (k-(i+1))+((k-(i+1))%2)+((k-i)%2) := by omega
  rw [sub_eq_iff_eq_add,stepHeight,stepHeight,stepColor,stepColor]
  exact_mod_cast he

lemma stripe_idem (k : ℕ) (j : Level n) : stripe k j*stripe k j=stripe k j := by
  rw [stripe,stepColor]
  rcases (show (k-j.val)%2=0 ∨ (k-j.val)%2=1 by omega) with h|h <;> rw [h] <;> norm_num

lemma opposite_stripes {k : ℕ} {r s : Level n}
    (h₁ : r.val≤s.val+1) (h₂ : s.val≤r.val+1)
    (he : steps k s≠steps k r) : stripe k s+stripe k r=1 := by
  have hn : k-s.val≠k-r.val := fun h => he (by simp only [steps,stepHeight,h])
  unfold stripe stepColor
  exact_mod_cast (show (k-s.val)%2+(k-r.val)%2=1 by omega)

lemma slope_cut {r s : Level n} (k : ℕ) (h₁ : r.val≤s.val+1) (h₂ : s.val≤r.val+1) :
    steps k s-steps k r= -((below k s*below k r)*(origin n s-origin n r)) := by
  unfold below origin
  by_cases hs : s.val≤k
  · by_cases hr : r.val≤k
    · rw [step_sub hs,step_sub hr,if_pos hs,if_pos hr]
      ring
    rw [step_zero (show k≤s.val by omega),step_zero (show k≤r.val by omega),if_neg hr]
    ring
  rw [step_zero (show k≤s.val by omega),step_zero (show k≤r.val by omega),if_neg hs]
  ring

def flux (n k i : ℕ) : ℝ :=
  (i:ℝ)*(n.choose i:ℝ)*(stepHeight k i+stepColor k i)

lemma flux_difference (n k i : ℕ) (hi : i≤n) :
    flux n k (i+1)-flux n k i =
      (n.choose i:ℝ)*(((n:ℝ)-2*i)*stepHeight k i-(n:ℝ)*stepColor k i) := by
  have hb : ((i+1:ℕ):ℝ)*(n.choose (i+1):ℝ)=(n.choose i:ℝ)*((n:ℝ)-i) := by
    have he : (n.choose (i+1):ℝ)*((i+1:ℕ):ℝ)=(n.choose i:ℝ)*((n-i:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n i
    rw [Nat.cast_sub hi] at he
    rw [mul_comm];exact he
  rw [flux,flux,hb,←step_alternates]
  ring

theorem stripe_identity (n k : ℕ) :
    (n:ℝ)*(∑ j : Level n, (n.choose j.val:ℝ)*stripe k j) =
    2*(∑ j : Level n, (n.choose j.val:ℝ)*U n j*steps k j) := by
  have hs : (∑ j : Level n, (n.choose j.val:ℝ)*(((n:ℝ)-2*j.val)*steps k j -
      (n:ℝ)*stripe k j))=0 := by
    have h := Finset.sum_range_sub (flux n k) (n+1)
    have ht : flux n k (n+1)-flux n k 0=0 := by
      simp [flux]
    have he := h.trans ht
    rw [←he]
    rw [←Fin.sum_univ_eq_sum_range
      (fun i => flux n k (i+1)-flux n k i) (n+1)]
    exact Finset.sum_congr rfl fun j _ => (flux_difference n k _ (Nat.le_of_lt_succ j.isLt)).symm
  symm
  rw [←sub_eq_zero,←hs,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [U]
  ring

end GradingGap
end

/-! ## ColumnControl -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

variable {A B C Z H : Mat n}

def Contractive (A : Mat n) : Prop :=
  ∀ (W : Mat n) (x : Cube n), sqCol (A*W) x ≤ sqCol W x

lemma hs_columns (A : Mat n) : hsNormSq A=∑ x, sqCol A x :=
  hsNormSq_eq_sum_columns A

lemma col_nonnegative (A : Mat n) (x : Cube n) : 0≤sqCol A x :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma hs_contract (ha : Contractive A) (B : Mat n) : hsNormSq (A*B)≤hsNormSq B := by
  rw [hs_columns,hs_columns]
  exact Finset.sum_le_sum fun x _ => ha B x

lemma contract_mul (ha : Contractive A) (hb : Contractive B) : Contractive (A*B) := by
  intro W x
  rw [Matrix.mul_assoc]
  exact (ha (B*W) x).trans (hb W x)

lemma contract_neg (ha : Contractive A) : Contractive (-A) := by
  intro W x
  simpa only [Matrix.neg_mul,sqCol,Matrix.neg_apply,norm_neg] using ha W x

lemma unit_contract (ha : Aᴴ=A) (hi : A*A=1) : Contractive A := by
  intro W x
  rw [←col_gram_sandwich,ha,hi,Matrix.mul_one,gram_re]

lemma reverse_zero (h : Aᴴ*B=0) : Bᴴ*A=0 := by
  have hh := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using hh

lemma column_pythagoras (h : Aᴴ*B=0) (x : Cube n) :
    sqCol (A-B) x=sqCol A x+sqCol B x := by
  rw [←gram_re,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    h,reverse_zero h,sub_zero,zero_sub,sub_neg_eq_add,Matrix.add_apply,
    Complex.add_re,gram_re,gram_re]

lemma hs_pythagoras (h : Aᴴ*B=0) : hsNormSq (A-B)=hsNormSq A+hsNormSq B := by
  simp only [hs_columns,column_pythagoras h,Finset.sum_add_distrib]

lemma hs_pythagoras_add (h : Aᴴ*B=0) : hsNormSq (A+B)=hsNormSq A+hsNormSq B := by
  have hh : Aᴴ*(-B)=0 := by rw [Matrix.mul_neg,h,neg_zero]
  simpa only [sub_neg_eq_add,hsNormSq,Matrix.neg_apply,norm_neg] using hs_pythagoras hh

lemma col_parallelogram (A B : Mat n) (x : Cube n) :
    sqCol (A+B) x+sqCol (A-B) x=2*(sqCol A x+sqCol B x) := by
  simp only [←gram_re,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.add_apply,
    Matrix.sub_apply,Complex.add_re,Complex.sub_re]
  ring

lemma col_midpoint {D : Mat n} (he : D+D=A+B) (x : Cube n) :
    2*sqCol D x ≤ sqCol A x+sqCol B x := by
  have hh := col_parallelogram A B x
  rw [←he] at hh
  have hd := col_parallelogram D D x
  rw [sub_self,show sqCol (0:Mat n) x=0 by simp [sqCol]] at hd
  linarith only [hh,hd,col_nonnegative (A-B) x]

lemma hs_midpoint {D : Mat n} (he : D+D=A+B) :
    2*hsNormSq D≤hsNormSq A+hsNormSq B := by
  rw [hs_columns,hs_columns,hs_columns,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => col_midpoint he x

lemma col_orthogonal_action (h : Aᴴ*B=0) (W : Mat n) (x : Cube n) :
    sqCol ((A-B)*W) x=sqCol (A*W) x+sqCol (B*W) x := by
  rw [Matrix.sub_mul]
  refine column_pythagoras ?_ x
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᴴ,h,
    Matrix.zero_mul,Matrix.mul_zero]

/-- Orthogonal Hermitian contractions have a contractive difference.
Only the point-mass columns are needed here. -/
lemma col_orthogonal_difference (ha : Aᴴ=A) (hb : Bᴴ=B) (hz : A*B=0)
    (ca : Contractive A) (cb : Contractive B) (x : Cube n) :
    sqCol (A-B) x ≤ 1 := by
  have hab : Aᴴ*B=0 := by rw [ha,hz]
  have hba : B*A=0 := by simpa only [hb] using reverse_zero hab
  let D := A-B
  have hd : Dᴴ=D := by rw [show D=A-B from rfl,Matrix.conjTranspose_sub,ha,hb]
  have hu : sqCol (D*D) x ≤ sqCol D x := by
    unfold D
    rw [col_orthogonal_action hab,column_pythagoras hab,
        Matrix.mul_sub,Matrix.mul_sub,hz,hba,sub_zero,zero_sub]
    have hn : sqCol (-(B*B)) x=sqCol (B*B) x := by simp [sqCol]
    rw [hn]
    exact add_le_add (ca A x) (cb B x)
  have he : D*D=Dᴴ*D := by rw [hd]
  have hdiag : ‖(D*D) x x‖^2=(sqCol D x)^2 := by
    rw [he,diag_gram,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hlow := Finset.single_le_sum (s:=univ)
    (f:=fun y => ‖(D*D) y x‖^2) (fun _ _ => by positivity) (Finset.mem_univ x)
  have hh := hdiag.ge.trans (hlow.trans hu)
  change sqCol D x ≤ 1
  nlinarith only [hh]

/-- An alternating projection accounts for every off-diagonal block once. -/
lemma stripe_budget (ha : Aᴴ= -A) (hc : Cᴴ=C) (hi : C*C=C)
    (h : A=A*C+C*A) (hn : Contractive A) :
    hsNormSq A ≤ 2*hsNormSq C := by
  have hz : C*A*C=0 := by
    have he := congrArg (fun X => C*X*C) h
    have he' : C*A*C=C*A*C+C*A*C := by
      refine he.trans ?_
      rw [Matrix.mul_add,Matrix.add_mul,←Matrix.mul_assoc C C A,hi,
        Matrix.mul_assoc C (A*C) C,Matrix.mul_assoc A C C,hi,←Matrix.mul_assoc C A C]
    exact add_left_cancel (show C*A*C+C*A*C=C*A*C+0 by rw [←he',add_zero])
  have horth : (A*C)ᴴ*(C*A)=0 := by
    rw [Matrix.conjTranspose_mul,hc,ha,Matrix.mul_neg,Matrix.neg_mul,←Matrix.mul_assoc (C*A),hz,
      Matrix.zero_mul,neg_zero]
  have hsame : hsNormSq (C*A)=hsNormSq (A*C) := by
    rw [←hsNormSq_conjTranspose,Matrix.conjTranspose_mul,ha,hc,Matrix.neg_mul]
    simp [hsNormSq]
  have he : hsNormSq A=hsNormSq (A*C)+hsNormSq (C*A) :=
    (congrArg hsNormSq h).trans (hs_pythagoras_add horth)
  rw [hsame] at he
  linarith only [he,hs_contract hn C]

end GradingGap
end

/-! ## StairControl -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

variable {P : Grading n} {Z : Mat n}

def stair (P : Grading n) (k : ℕ) := matrixGrading P (steps k)
def projector (P : Grading n) (k : ℕ) := matrixGrading P (below k)
def striped (P : Grading n) (k : ℕ) := matrixGrading P (stripe k)
def difference (A Z : Mat n) := A-Z*A*Z

lemma projector_idem (hP : OrthogonalProjectionFamily P) (k : ℕ) :
    projector P k * projector P k=projector P k := by
  rw [projector,multiplier_product hP]
  congr 1
  funext i
  dsimp only [below]
  split_ifs <;> norm_num

lemma stripe_projector (hP : OrthogonalProjectionFamily P) (k : ℕ) :
    striped P k * striped P k=striped P k := by
  rw [striped,multiplier_product hP]
  exact congrArg (matrixGrading P) (funext (stripe_idem k))

lemma sandwich (hP : OrthogonalProjectionFamily P) (α β : Level n → ℝ)
    (X : Mat n) (r s : Level n) :
    P s * (matrixGrading P α * X * matrixGrading P β) * P r =
      ((α s * β r:ℝ):ℂ) • (P s * X * P r) := by
  calc
    _ = (P s * matrixGrading P α) * X * (matrixGrading P β * P r) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [projection_mul_matrixGrading hP,matrixGrading_mul_projection hP,
        Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]

lemma two_sides (hP : OrthogonalProjectionFamily P) (α : Level n → ℝ)
    (X : Mat n) (r s : Level n) :
    P s * (X*matrixGrading P α + matrixGrading P α*X) * P r =
      ((α s+α r:ℝ):ℂ) • (P s*X*P r) := by
  calc
    _ = P s*X*(matrixGrading P α*P r)+(P s*matrixGrading P α)*X*P r := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [projection_mul_matrixGrading hP,matrixGrading_mul_projection hP,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Complex.ofReal_add,add_smul,add_comm]

lemma stair_bracket (hP : OrthogonalProjectionFamily P)
    (ht : BlockTridiagonal P Z) (k : ℕ) :
    bracket (stair P k) Z = -(projector P k * bracket (centeredGrading P) Z * projector P k) := by
  apply projection_block_ext hP
  intro r s
  rw [stair,projector,bracket,projection_commutator hP,Matrix.mul_neg,Matrix.neg_mul,
    sandwich hP]
  have hm : centeredGrading P=matrixGrading P (origin n) := rfl
  rw [hm,bracket,projection_commutator hP]
  by_cases h : r.val+1<s.val ∨ s.val+1<r.val
  · rw [ht r s h,smul_zero,smul_zero,smul_zero,neg_zero]
  rw [slope_cut k (by omega) (by omega),Complex.ofReal_neg,Complex.ofReal_mul,smul_smul,neg_smul]

lemma stripe_split (hP : OrthogonalProjectionFamily P) (ht : BlockTridiagonal P Z) (k : ℕ) :
    bracket (stair P k) Z=
      bracket (stair P k) Z*striped P k + striped P k*bracket (stair P k) Z := by
  apply projection_block_ext hP
  intro r s
  rw [striped,two_sides hP,stair,bracket,projection_commutator hP]
  by_cases h : r.val+1<s.val ∨ s.val+1<r.val
  · rw [ht r s h,smul_zero,smul_zero]
  by_cases he : steps k s=steps k r
  · rw [he,sub_self,Complex.ofReal_zero,zero_smul,smul_zero]
  rw [opposite_stripes (by omega) (by omega) he,Complex.ofReal_one,one_smul]

lemma comm_contract (hP : OrthogonalProjectionFamily P) (hz : Zᴴ=Z)
    (hi : Z*Z=1) (ht : BlockTridiagonal P Z) (k : ℕ) :
    Contractive (bracket (stair P k) Z) := by
  have hq : Contractive (projector P k) :=
    projection_contract (multiplier_hermitian hP _) (projector_idem hP k)
  have hc : Contractive (bracket (centeredGrading P) Z) :=
    col_contract (grade_bracket_square hP Z hz hi ht)
  rw [stair_bracket hP ht k]
  exact contract_neg (contract_mul (contract_mul hq hc) hq)

lemma difference_eq (A : Mat n) (hi : Z*Z=1) :
    difference A Z=bracket A Z * Z := by
  rw [bracket,Matrix.sub_mul,Matrix.mul_assoc A Z Z,hi,Matrix.mul_one,difference]

lemma difference_herm {A : Mat n} (ha : Aᴴ=A) (hz : Zᴴ=Z) :
    (difference A Z)ᴴ=difference A Z := by
  rw [difference,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,ha,hz,Matrix.mul_assoc]

theorem stair_contract (hP : OrthogonalProjectionFamily P) (hz : Zᴴ=Z)
    (hi : Z*Z=1) (ht : BlockTridiagonal P Z) (k : ℕ) :
    Contractive (difference (stair P k) Z) := by
  rw [difference_eq _ hi]
  exact contract_mul (comm_contract hP hz hi ht k) (unit_contract hz hi)

lemma stripe_hs (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ)) (k : ℕ) :
    hsNormSq (striped P k)=∑ j : Level n, (n.choose j.val:ℝ)*stripe k j := by
  rw [striped,hsNormSq_matrixGrading_trace hP]
  exact Finset.sum_congr rfl fun j _ => by rw [sq,stripe_idem,htrace,mul_comm]

theorem stair_energy (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (hz : Zᴴ=Z) (hi : Z*Z=1) (ht : BlockTridiagonal P Z) (k : ℕ) :
    hsNormSq (difference (stair P k) Z) ≤
      2*∑ j : Level n, (n.choose j.val:ℝ)*stripe k j := by
  have ha : (bracket (stair P k) Z)ᴴ = -bracket (stair P k) Z := by
    rw [bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      hz,stair,multiplier_hermitian hP,neg_sub]
  have h := stripe_budget ha (multiplier_hermitian hP (stripe k))
    (stripe_projector hP k) (stripe_split hP ht k) (comm_contract hP hz hi ht k)
  rw [difference_eq _ hi,hsNormSq_mul_right_of_unitary _ Z (by rw [hz,hi]),←stripe_hs hP htrace]
  exact h

end GradingGap
end

/-! ## StairZero -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

variable {P : Grading n} {A B H Z : Mat n} {l r : ℕ}

/-- The integer lattice negative part at the cutoff (n-d)/2. -/
def negative (P : Grading n) (d : ℕ) := matrixGrading P (negPart n d)
def skew (P : Grading n) (d : ℕ) (H : Mat n) := difference (negative P d) H

def Forbidden (d : ℕ) (P : Grading n) (H : Mat n) : Prop :=
  ∀ r s : Level n, r.val+s.val<n-d → P s*H*P r=0

lemma multipliers_zero (hP : OrthogonalProjectionFamily P)
    (f g : Level n → ℝ) (A : Mat n)
    (h : ∀ s r, f s≠0 → g r≠0 → P s*A*P r=0) :
    matrixGrading P f*A*matrixGrading P g=0 := by
  apply projection_block_ext hP
  intro r s
  rw [sandwich hP,Matrix.mul_zero,Matrix.zero_mul]
  by_cases hs : f s=0
  · rw [hs,zero_mul,Complex.ofReal_zero,zero_smul]
  by_cases hr : g r=0
  · rw [hr,mul_zero,Complex.ofReal_zero,zero_smul]
  rw [h _ _ hs hr,smul_zero]

lemma stairs_orthogonal (hP : OrthogonalProjectionFamily P) (h : Forbidden d P H)
    (hk : l+r≤n-d+1) : stair P l*H*stair P r=0 := by
  refine multipliers_zero hP _ _ _ ?_
  intro s t hs ht
  have h₁ : s.val<l := lt_of_not_ge fun h => hs (step_zero h)
  have h₂ : t.val<r := lt_of_not_ge fun h => ht (step_zero h)
  exact h t s (by omega)

lemma through_coordinate (hP : OrthogonalProjectionFamily P)
    (h : Forbidden d P H) (ht : BlockTridiagonal P Z)
    {a b : Level n} (hle : a.val+b.val+1<n-d) :
    P a*(H*Z)*P b=0 := by
  have he : P a*(H*Z)*P b=∑ i, P a*H*P i*Z*P b := by
    rw [←Matrix.sum_mul,←Matrix.sum_mul,←Matrix.mul_sum,hP.sum_eq_one,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [he]
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hi : b.val + 1 < i.val
  · rw [Matrix.mul_assoc (P a*H*P i),Matrix.mul_assoc (P a*H),←Matrix.mul_assoc (P i),
      ht b i (Or.inl hi),Matrix.mul_zero]
  rw [h i a (by omega),Matrix.zero_mul,Matrix.zero_mul]

lemma stairs_one_step (hP : OrthogonalProjectionFamily P)
    (h : Forbidden d P H) (ht : BlockTridiagonal P Z)
    (hk : l+r≤n-d) : stair P l*(H*Z)*stair P r=0 := by
  refine multipliers_zero hP _ _ _ ?_
  intro s t hs ht'
  have h₁ : s.val<l := lt_of_not_ge fun h => hs (step_zero h)
  have h₂ : t.val<r := lt_of_not_ge fun h => ht' (step_zero h)
  exact through_coordinate hP h ht (by omega)

lemma difference_disjoint (hz : Z*Z=1) (hc : Z*H=H*Z)
    (h₀ : A*H*B=0) (h₁ : A*(H*Z)*B=0) :
    difference A Z*H*difference B Z=0 := by
  have a : A*H*(Z*B*Z)=0 := by
    calc
      _ = A*(H*Z)*B*Z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁,Matrix.zero_mul]
  have b : Z*A*Z*H*B=0 := by
    calc
      _ = Z*(A*(Z*H)*B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc,h₁,Matrix.mul_zero]
  have c : Z*A*Z*H*(Z*B*Z)=0 := by
    calc
      _ = Z*(A*((Z*H)*Z)*B)*Z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc,Matrix.mul_assoc H Z Z,hz,Matrix.mul_one,h₀,Matrix.mul_zero,Matrix.zero_mul]
  rw [difference,difference,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,h₀,a,b,c,sub_zero,sub_zero]

theorem stair_differences_orthogonal (hP : OrthogonalProjectionFamily P)
    (h : Forbidden d P H) (ht : BlockTridiagonal P Z) (hz : Z*Z=1)
    (hc : Z*H=H*Z) (hk : l+r≤n-d) :
    difference (stair P l) Z * H * difference (stair P r) Z=0 :=
  difference_disjoint hz hc (stairs_orthogonal hP h (by omega)) (stairs_one_step hP h ht hk)

lemma negative_split (P : Grading n) (d : ℕ) :
    negative P d+negative P d=stair P (leftCut n d)+stair P (rightCut n d) := by
  unfold negative stair matrixGrading
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [←add_smul,←add_smul,←Complex.ofReal_add,←Complex.ofReal_add]
  have hs : negPart n d j+negPart n d j=steps (leftCut n d) j+steps (rightCut n d) j := by
    unfold negPart;ring
  rw [hs]

lemma negative_zero (hP : OrthogonalProjectionFamily P) (h : Forbidden d P H) :
    negative P d*H*negative P d=0 := by
  refine multipliers_zero hP _ _ _ ?_
  intro s t hs ht
  have h₁ : s.val<rightCut n d := lt_of_not_ge fun h => hs (negPart_zero h)
  have h₂ : t.val<rightCut n d := lt_of_not_ge fun h => ht (negPart_zero h)
  have he := cut_order n d
  have hh := cut_sum n d
  exact h t s (by omega)

lemma skew_hermitian (hP : OrthogonalProjectionFamily P) (hH : Hᴴ=H) :
    (skew P d H)ᴴ=skew P d H :=
  difference_herm (multiplier_hermitian hP _) hH

lemma conjugate_hs (hh : Hᴴ=H) (hi : H*H=1) (A : Mat n) :
    hsNormSq (H*A*H)=hsNormSq A := by
  rw [hsNormSq_mul_right_of_unitary _ _ (by rw [hh,hi]),
    hsNormSq_mul_left_of_unitary _ _ (by rw [hh,hi])]

theorem skew_energy (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (h : Forbidden d P H) (hh : Hᴴ=H) (hi : H*H=1) :
    hsNormSq (skew P d H)=2*∑ j : Level n, (n.choose j.val:ℝ)*negPart n d j^2 := by
  have hn : (negative P d)ᴴ=negative P d := multiplier_hermitian hP _
  have hz : (negative P d)ᴴ*(H*negative P d*H)=0 := by
    rw [hn,←Matrix.mul_assoc,←Matrix.mul_assoc,negative_zero hP h,Matrix.zero_mul]
  rw [skew,difference,hs_pythagoras hz,conjugate_hs hh hi,←two_mul,negative,
      hsNormSq_matrixGrading_trace hP]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [htrace,mul_comm]

lemma coordinate_commutes (h : Cube n → ℝ) (i : Fin n) :
    coordinateSignMatrix i * signMatrix h=signMatrix h * coordinateSignMatrix i := by
  unfold coordinateSignMatrix signMatrix
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

lemma same_sign_zero (P : Grading n) (d : ℕ) (h : Cube n → ℝ)
    (hh : ∀ x, h x=1 ∨ h x= -1) (x y : Cube n) (he : h x=h y) :
    skew P d (signMatrix h) x y=0 := by
  simp only [skew,difference,signMatrix,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases hh y with hy|hy <;> simp [he,hy]

end GradingGap
end

/-! ## SkewControl -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

variable {P : Grading n} {H Z A B : Mat n} {l r : ℕ}

def component (P : Grading n) (H Z : Mat n) (l r : ℕ) :=
  difference (stair P l) Z - H*difference (stair P r) Z*H

lemma difference_swap (A : Mat n) (hc : Z*H=H*Z) :
    difference (difference A H) Z = difference (difference A Z) H := by
  have he : Z*(H*A*H)*Z=H*(Z*A*Z)*H := by
    calc
      _ = (Z*H)*A*(H*Z) := by simp only [Matrix.mul_assoc]
      _ = (H*Z)*A*(Z*H) := by rw [hc]
      _ = _ := by simp only [Matrix.mul_assoc]
  unfold difference
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,he]
  abel

lemma linear_difference (A B H : Mat n) :
    difference (A+B) H = difference A H+difference B H := by
  unfold difference
  rw [Matrix.mul_add,Matrix.add_mul]
  abel

lemma component_pair (P : Grading n) (d : ℕ) (hc : Z*H=H*Z) :
    difference (skew P d H) Z + difference (skew P d H) Z =
      component P H Z (leftCut n d) (rightCut n d)+
      component P H Z (rightCut n d) (leftCut n d) := by
  rw [skew,difference_swap _ hc,←linear_difference,←linear_difference,negative_split,
    linear_difference,linear_difference]
  unfold component difference
  abel

lemma conjugate_herm (hh : Hᴴ=H) (ha : Aᴴ=A) : (H*A*H)ᴴ=H*A*H := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hh,ha,Matrix.mul_assoc]

lemma conjugate_contract (hh : Hᴴ=H) (hi : H*H=1) (ha : Contractive A) :
    Contractive (H*A*H) :=
  contract_mul (contract_mul (unit_contract hh hi) ha) (unit_contract hh hi)

lemma component_zero (hP : OrthogonalProjectionFamily P)
    (h : Forbidden d P H) (ht : BlockTridiagonal P Z) (hz : Z*Z=1)
    (hc : Z*H=H*Z) (hk : l+r≤n-d) :
    difference (stair P l) Z * (H*difference (stair P r) Z*H)=0 := by
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,
    stair_differences_orthogonal hP h ht hz hc hk,Matrix.zero_mul]

theorem component_contract (hP : OrthogonalProjectionFamily P)
    (h : Forbidden d P H) (hh : Hᴴ=H) (hi : H*H=1)
    (ht : BlockTridiagonal P Z) (hZ : Zᴴ=Z) (hz : Z*Z=1)
    (hc : Z*H=H*Z) (hk : l+r≤n-d) (x : Cube n) :
    sqCol (component P H Z l r) x≤1 := by
  have ha (k : ℕ) : (difference (stair P k) Z)ᴴ=difference (stair P k) Z :=
    difference_herm (multiplier_hermitian hP _) hZ
  exact col_orthogonal_difference (ha l) (conjugate_herm hh (ha r))
    (component_zero hP h ht hz hc hk) (stair_contract hP hZ hz ht l)
    (conjugate_contract hh hi (stair_contract hP hZ hz ht r)) x

def stripeSize (n k : ℕ) := ∑ j : Level n, (n.choose j.val:ℝ)*stripe k j

theorem component_energy (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (h : Forbidden d P H) (hh : Hᴴ=H) (hi : H*H=1)
    (ht : BlockTridiagonal P Z) (hZ : Zᴴ=Z) (hz : Z*Z=1)
    (hc : Z*H=H*Z) (hk : l+r≤n-d) :
    hsNormSq (component P H Z l r) ≤ 2*stripeSize n l + 2*stripeSize n r := by
  have ha : (difference (stair P l) Z)ᴴ=difference (stair P l) Z :=
    difference_herm (multiplier_hermitian hP _) hZ
  have hz' : (difference (stair P l) Z)ᴴ*(H*difference (stair P r) Z*H)=0 := by
    rw [ha];exact component_zero hP h ht hz hc hk
  rw [component,hs_pythagoras hz',conjugate_hs hh hi]
  exact add_le_add (stair_energy hP htrace hZ hz ht l) (stair_energy hP htrace hZ hz ht r)

theorem difference_col (hP : OrthogonalProjectionFamily P)
    (h : Forbidden d P H) (hh : Hᴴ=H) (hi : H*H=1)
    (ht : BlockTridiagonal P Z) (hZ : Zᴴ=Z) (hz : Z*Z=1)
    (hc : Z*H=H*Z) (x : Cube n) :
    sqCol (difference (skew P d H) Z) x≤1 := by
  have h₁ := component_contract hP h hh hi ht hZ hz hc (cut_sum n d).le x
  have h₂ := component_contract hP h hh hi ht hZ hz hc
    (show rightCut n d+leftCut n d≤n-d by rw [add_comm,cut_sum]) x
  have hmid := col_midpoint (component_pair P d hc) x
  linarith only [h₁,h₂,hmid]

theorem difference_energy (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (h : Forbidden d P H) (hh : Hᴴ=H) (hi : H*H=1)
    (ht : BlockTridiagonal P Z) (hZ : Zᴴ=Z) (hz : Z*Z=1)
    (hc : Z*H=H*Z) :
    hsNormSq (difference (skew P d H) Z) ≤
      2*stripeSize n (leftCut n d)+2*stripeSize n (rightCut n d) := by
  have h₁ := component_energy hP htrace h hh hi ht hZ hz hc (cut_sum n d).le
  have h₂ := component_energy hP htrace h hh hi ht hZ hz hc
    (show rightCut n d+leftCut n d≤n-d by rw [add_comm,cut_sum])
  have hmid := hs_midpoint (component_pair P d hc)
  linarith only [h₁,h₂,hmid]

lemma bracket_diff_square (A : Mat n) (hz : Zᴴ=Z) (hi : Z*Z=1)
    (x : Cube n) : sqCol (bracket A Z) x=sqCol (difference A Z) x := by
  have he : Z*difference A Z= -bracket A Z := by
    rw [difference,bracket,Matrix.mul_sub,←Matrix.mul_assoc,←Matrix.mul_assoc,
      hi,Matrix.one_mul,neg_sub]
  have hs : sqCol (Z*difference A Z) x=sqCol (difference A Z) x := by
    rw [←col_gram_sandwich,hz,hi,Matrix.mul_one,gram_re]
  rw [he] at hs
  simpa only [sqCol,Matrix.neg_apply,norm_neg] using hs

lemma travel_difference {A : Mat n} (hA : Aᴴ=A) (x : Cube n) :
    ∑ i : Fin n, sqCol (difference A (coordinateSignMatrix i)) x=4*travel A x := by
  rw [←travel_commutators hA]
  exact Finset.sum_congr rfl fun i _ =>
    (bracket_diff_square A (coordinateSignMatrix_conjTranspose i)
      (coordinateSignMatrix_mul_self i) x).symm

lemma total_travel {A : Mat n} (hA : Aᴴ=A) :
    ∑ i : Fin n, hsNormSq (difference A (coordinateSignMatrix i))=
      4 * ∑ x, travel A x := by
  simp only [hs_columns]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => travel_difference hA _

theorem travel_budget (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (h : Forbidden d P H) (hh : Hᴴ=H) (hi : H*H=1)
    (ht : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (hc : ∀ i : Fin n, coordinateSignMatrix i*H=H*coordinateSignMatrix i) :
    ∑ x, travel (skew P d H) x ≤
      2*∑ j : Level n, (n.choose j.val:ℝ)*U n j*negPart n d j := by
  have he := Finset.sum_le_sum (s:=univ) fun i _ =>
    difference_energy hP htrace h hh hi (ht i) (coordinateSignMatrix_conjTranspose i)
      (coordinateSignMatrix_mul_self i) (hc i)
  rw [total_travel (skew_hermitian hP hh),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at he
  have ht' : (n:ℝ)*(2*stripeSize n (leftCut n d)+2*stripeSize n (rightCut n d)) =
      4*(2*∑ j : Level n, (n.choose j.val:ℝ)*U n j*negPart n d j) := by
    unfold stripeSize
    rw [mul_add,mul_left_comm (n:ℝ) 2,mul_left_comm (n:ℝ) 2,stripe_identity,stripe_identity]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold negPart;ring
  rw [ht'] at he
  linarith only [he]

end GradingGap
end

/-! ## SpatialCost -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

variable {K : Mat n} {h : Cube n → ℝ} {x y : Cube n}

/-- Slots among the differing bits that cross the given diagonal sign. -/
def crossings (h : Cube n → ℝ) (x y : Cube n) : ℝ :=
  ∑ i : Fin n, if x i≠y i ∧ h (flip i x)≠h x then 1 else 0

def payment (K : Mat n) (h : Cube n → ℝ) (x y : Cube n) :=
  crossings h x y * ‖K x y‖^2

lemma crossings_nn (h : Cube n → ℝ) (x y : Cube n) : 0≤crossings h x y :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma reverse_crossings (h : Cube n → ℝ) (x y : Cube n) :
    crossings h y x =
    ∑ i : Fin n, if x i≠y i ∧ h (flip i y)≠h y then (1:ℝ) else 0 := by
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hxy : x i=y i
  · simp [hxy]
  simp [hxy,Ne.symm hxy]

lemma one_crossing (hh : h x≠h y) (hd : hammingDist x y=1) :
    1≤crossings h x y := by
  let S := univ.filter fun i : Fin n => x i≠y i
  have hs : S.card=1 := hd
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  have hm (j : Fin n) : x j≠y j ↔ j=i := by
    have he : j∈S ↔ j=i := by rw [hi,mem_singleton]
    simpa only [S,mem_filter,mem_univ,true_and] using he
  have hflip : flip i x=y := by
    funext j
    by_cases hj : j=i
    · subst j
      have hn := (hm i).mpr rfl
      rw [flip_apply_same]
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hn ⊢
    rw [flip_apply_ne i x j hj]
    exact not_not.mp fun hn => hj ((hm j).mp hn)
  have hterm : (if x i≠y i ∧ h (flip i x)≠h x then (1:ℝ) else 0)=1 :=
    if_pos ⟨(hm i).mpr rfl,by rw [hflip];exact Ne.symm hh⟩
  exact hterm.ge.trans (Finset.single_le_sum (s:=univ)
    (f:=fun j : Fin n => if x j≠y j ∧ h (flip j x)≠h x then (1:ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (mem_univ i))

lemma two_crossings (hh : h x≠h y) (hd : hammingDist x y=2) :
    2≤crossings h x y+crossings h y x := by
  have hs : (univ.filter fun i : Fin n => x i≠y i).card=2 := hd
  obtain ⟨i,j,ne,he⟩ := Finset.card_eq_two.mp hs
  have hm (a : Fin n) : x a≠y a ↔ a=i ∨ a=j := by
    have hset : a∈(univ.filter fun i : Fin n => x i≠y i) ↔ a=i ∨ a=j := by
      rw [he];simp
    simpa only [mem_filter,mem_univ,true_and] using hset
  rw [reverse_crossings h x y]
  exact square_argument ne ((hm i).mpr (Or.inl rfl)) ((hm j).mpr (Or.inr rfl))
    (fun a => (hm a).mp) hh

lemma crossing_bound (hh : h x≠h y) :
    3-(hammingDist x y:ℝ)≤crossings h x y+crossings h y x := by
  by_cases hd : 3≤hammingDist x y
  · have hg : (3:ℝ)≤hammingDist x y := by exact_mod_cast hd
    exact (sub_nonpos.mpr hg).trans (add_nonneg (crossings_nn _ _ _) (crossings_nn _ _ _))
  have hn : hammingDist x y≠0 := fun he => hh (congrArg h (hammingDist_eq_zero.mp he))
  rcases (show hammingDist x y=1 ∨ hammingDist x y=2 by omega) with h₁|h₂
  · have hy : hammingDist y x=1 := by rw [hammingDist_comm,h₁]
    have he := add_le_add (one_crossing hh h₁) (one_crossing (Ne.symm hh) hy)
    rw [h₁,Nat.cast_one]
    linarith only [he]
  have he := two_crossings hh h₂
  rw [h₂,Nat.cast_ofNat]
  linarith only [he]

lemma payment_bound (hK : Kᴴ=K) (hz : ∀ x y, h x=h y → K x y=0) (x y : Cube n) :
    3*‖K x y‖^2-(hammingDist x y:ℝ)*‖K x y‖^2 ≤
      payment K h x y+payment K h y x := by
  rw [payment,payment,herm_norm hK y x,←add_mul,←sub_mul]
  by_cases he : h x=h y
  · simp [hz x y he]
  exact mul_le_mul_of_nonneg_right (crossing_bound he) (sq_nonneg _)

lemma crossing_total (hK : Kᴴ=K) (hz : ∀ x y, h x=h y → K x y=0) :
    3*hsNormSq K - (∑ x, travel K x) ≤ 2*∑ x, ∑ y, payment K h x y := by
  have he := Finset.sum_le_sum (s:=univ) fun x _ =>
    Finset.sum_le_sum (s:=univ) fun y _ => payment_bound hK hz x y
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at he
  have hh : (∑ x, ∑ y, payment K h y x) = ∑ x, ∑ y, payment K h x y := Finset.sum_comm
  rw [hh,←two_mul] at he
  exact he

def slot (K : Mat n) (h : Cube n → ℝ) (x : Cube n) (i : Fin n) :=
  ∑ y : Cube n, (if x i≠y i ∧ h (flip i x)≠h x then (1:ℝ) else 0)*‖K x y‖^2

lemma slot_le (hK : Kᴴ=K)
    (hd : ∀ (i : Fin n) x, sqCol (difference K (coordinateSignMatrix i)) x≤1)
    (h : Cube n → ℝ) (x : Cube n) (i : Fin n) :
    (if h x=h (flip i x) then (1:ℝ) else 0)+4*slot K h x i≤1 := by
  by_cases he : h x=h (flip i x)
  · have hz : slot K h x i=0 := by simp [slot,he]
    rw [if_pos he,hz];norm_num
  have hs := hd i x
  rw [←bracket_diff_square K (coordinateSignMatrix_conjTranspose i)
    (coordinateSignMatrix_mul_self i)] at hs
  simp only [sqCol,bracket_square hK] at hs
  rw [if_neg he,zero_add,slot,Finset.mul_sum]
  have hn : h (flip i x) ≠ h x := Ne.symm he
  refine le_trans (le_of_eq ?_) hs
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases hxy : x i≠y i
  · rw [if_pos ⟨hxy,hn⟩,if_pos hxy]
  rw [if_neg (show ¬(x i≠y i ∧ h (flip i x)≠h x) from fun h => hxy h.1),if_neg hxy]

lemma constant_total (h : Cube n → ℝ) :
    (∑ x : Cube n, ∑ i : Fin n, if h x=h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1:ℝ) else 0) =
      ((orderedConstantEdges h).card:ℝ) := by
  rw [Finset.sum_comm,card_orderedConstantEdges,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_boole (fun x => h x=h (flip i x)) _

lemma slot_total (K : Mat n) (h : Cube n → ℝ) (x : Cube n) :
    ∑ i, slot K h x i=∑ y, payment K h x y := by
  unfold slot payment crossings
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem spatial_bound (hK : Kᴴ=K) (hz : ∀ x y, h x=h y → K x y=0)
    (hd : ∀ (i : Fin n) x, sqCol (difference K (coordinateSignMatrix i)) x≤1) :
    ((orderedConstantEdges h).card:ℝ) ≤
      (n:ℝ)*(2:ℝ)^n-6*hsNormSq K+2*∑ x, travel K x := by
  have hs := Finset.sum_le_sum (s:=univ) fun x _ =>
    Finset.sum_le_sum (s:=univ) fun i _ => slot_le hK hd h x i
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,slot_total,constant_total,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,card_cube,
    Nat.cast_pow,Nat.cast_ofNat,mul_one] at hs
  linarith only [hs,crossing_total hK hz]

end GradingGap
end

/-! ## StairAverage -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

def correction (n : ℕ) : ℝ := if Odd n then 3/2 else 0

def refund (d : ℕ) (u : ℝ) :=
  let y := max (u-(d:ℝ)/2) 0
  (-12:ℝ)*y^2+4*u*y

lemma odd_distance (h : Odd n) (j : Level n) : (1:ℝ)/2 ≤ |U n j| := by
  obtain ⟨k,hk⟩ := h
  have he : n+1≤2*j.val ∨ 2*j.val+1≤n := by omega
  rw [U]
  rcases he with h|h
  · have hh : (n:ℝ)+1≤2*j.val := by exact_mod_cast h
    exact (show (1:ℝ)/2≤-((n:ℝ)/2-j.val) by linarith only [hh]).trans (neg_le_abs _)
  have hh : 2*(j.val:ℝ)+1≤n := by exact_mod_cast h
  exact (show (1:ℝ)/2≤(n:ℝ)/2-j.val by linarith only [hh]).trans (le_abs_self _)

lemma refund_negative {u : ℝ} (hu : u≤0) (d : ℕ) : refund d u=0 := by
  have h : u-(d:ℝ)/2≤0 := sub_nonpos.mpr (hu.trans (by positivity))
  simp [refund,max_eq_right h]

lemma refund_pair {u : ℝ} (d : ℕ) : refund d u+refund d (-u)=refund d |u| := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h,refund_negative (neg_nonpos.mpr h),add_zero]
  rw [abs_of_nonpos h,refund_negative h,zero_add]

lemma scalar_charge (hd : 1≤d) {u : ℝ} (hu : 0≤u) (hodd : Odd n → 1/2≤u) :
    8*u^2+refund d u ≤ 10*(d:ℝ)*u-2*d*correction n := by
  let y := max (u-(d:ℝ)/2) 0
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hy : 0≤y := le_max_right _ _
  have hl : u-y≤(d:ℝ)/2 := by
    have h : u-(d:ℝ)/2≤y := le_max_left _ _
    linarith only [h]
  have he : correction n≤3*(u-y) := by
    unfold correction y
    split_ifs with h
    · have h' := hodd h
      have hh : max (u-(d:ℝ)/2) 0≤u-1/2 :=
        max_le (by linarith) (by linarith)
      linarith only [hh]
    have hh : max (u-(d:ℝ)/2) 0≤u := max_le (by linarith) hu
    linarith only [hh]
  have hpos : 0≤2*u+3*y := by positivity
  calc
    _ = 4*(u-y)*(2*u+3*y) := by unfold refund;dsimp only [y];ring
    _ ≤ 2*(d:ℝ)*(2*u+3*y) :=
      mul_le_mul_of_nonneg_right (by linarith only [hl]) hpos
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he (show 0≤(d:ℝ) by positivity)]

lemma reflected_charge (hd : 1≤d) (j : Level n) :
    8*(U n j)^2+refund d (U n j)+refund d (-(U n j)) ≤
      10*(d:ℝ)*|U n j| - 2*d*correction n := by
  rw [add_assoc,refund_pair]
  have h := scalar_charge hd (abs_nonneg (U n j)) (fun h => odd_distance h j)
  rwa [sq_abs] at h

lemma reverse_height (j : Level n) : U n j.rev = -(U n j) := by
  rw [U,U,index_rev_real]
  ring

lemma reverse_average (g : ℝ → ℝ) (n : ℕ) :
    (∑ j : Level n, binomialWeight n j*g (-U n j)) =
      ∑ j : Level n, binomialWeight n j*g (U n j) := by
  have he := Equiv.sum_comp (Fin.revPerm (n:=n+1))
    (fun j : Level n => binomialWeight n j*g (U n j))
  change (∑ j : Level n, binomialWeight n j.rev*g (U n j.rev))=_ at he
  simpa only [binomialWeight_rev,reverse_height] using he

lemma abs_average (n : ℕ) :
    ∑ j : Level n, binomialWeight n j * |U n j| = mad n := by
  rw [←binomial_mad_eq]
  exact Finset.sum_congr rfl fun _ _ => by rw [U,abs_sub_comm]

lemma sq_average (n : ℕ) :
    ∑ j : Level n, binomialWeight n j*(U n j)^2=(n:ℝ)/4 := by
  rw [←binomialWeight_variance]
  exact Finset.sum_congr rfl fun _ _ => by rw [U,sub_sq_comm]

theorem averaged_charge (n : ℕ) (hd : 1≤d) :
    (n:ℝ)+(∑ j : Level n, binomialWeight n j*refund d (U n j)) ≤
      (d:ℝ)*(5*mad n-correction n) := by
  have hp (j : Level n) :
      8*(binomialWeight n j*(U n j)^2)+binomialWeight n j*refund d (U n j)+
        binomialWeight n j*refund d (-U n j) ≤
      10*(d:ℝ)*(binomialWeight n j * |U n j|)-(2*(d:ℝ)*correction n)*binomialWeight n j := by
    have he := mul_le_mul_of_nonneg_left (reflected_charge hd j) (binomialWeight_nonneg n j)
    linarith only [he]
  have h := Finset.sum_le_sum (s:=univ) fun j _ => hp j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sq_average,
    reverse_average (refund d),abs_average,sum_binomialWeight,mul_one] at h
  linarith only [h]

lemma reciprocal_pi_le : 1/Real.sqrt (2*Real.pi)≤(1:ℝ)/2 := by
  have hh := Real.pi_gt_three
  have hs : 2≤Real.sqrt (2*Real.pi) := by
    nlinarith only [Real.sq_sqrt (by positivity : (0:ℝ)≤2*Real.pi),hh,
      Real.sqrt_nonneg (2*Real.pi)]
  exact one_div_le_one_div_of_le (by norm_num) hs

lemma odd_mad (hn : 1≤n) (h : Odd n) :
    mad n ≤ (Real.sqrt (n:ℝ)+1/2)/Real.sqrt (2*Real.pi) := by
  have hp : (1:ℝ)≤n := by exact_mod_cast hn
  have hv : 0<2*(n:ℝ)-1 := by linarith
  have ht : 0<2*Real.pi := by positivity
  have h₁ : (n:ℝ)/(2*Real.pi)*(2*(n:ℝ)/(2*(n:ℝ)-1)) ≤ ((n:ℝ)+1)/(2*Real.pi) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [←mul_div_assoc,div_le_iff₀ hv]
    nlinarith only [hp]
  have h₂ : Real.sqrt ((n:ℝ)+1)≤Real.sqrt (n:ℝ)+1/2 := by
    have hg : 1≤Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hp
    nlinarith only [hg,Real.sqrt_nonneg ((n:ℝ)+1),
      Real.sq_sqrt (show (0:ℝ)≤n by positivity),Real.sq_sqrt (by positivity : 0≤(n:ℝ)+1)]
  refine (mad_le_sqrt_of_odd n h).trans ((Real.sqrt_le_sqrt h₁).trans ?_)
  rw [Real.sqrt_div (by positivity)]
  exact div_le_div_of_nonneg_right h₂ (by positivity)

theorem wallis_refund (hn : 1≤n) :
    5*mad n-correction n≤(5/Real.sqrt (2*Real.pi))*Real.sqrt (n:ℝ) := by
  rcases Nat.even_or_odd n with he|ho
  · have h := mad_le_sqrt_div_two_pi_of_even n he
    rw [Real.sqrt_div (by positivity)] at h
    have hc : 0≤correction n := by unfold correction;split_ifs <;> norm_num
    rw [div_mul_eq_mul_div,mul_comm (5:ℝ),mul_div_assoc]
    linarith only [h,hc]
  have h := odd_mad hn ho
  rw [correction,if_pos ho]
  rw [add_div] at h
  have hb := reciprocal_pi_le
  rw [show (1:ℝ)/2/Real.sqrt (2*Real.pi)=(1/2)*(1/Real.sqrt (2*Real.pi)) by ring] at h
  rw [div_mul_eq_mul_div,mul_comm (5:ℝ),mul_div_assoc]
  linarith only [h,hb]

end GradingGap
end

/-! ## ThresholdResult -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open OAI.LeanBlast.GotsmanLinial AverageSensitivity
open Finset
namespace GradingGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n d : ℕ}

lemma refund_counts (n d : ℕ) :
    (∑ j : Level n, binomialWeight n j*refund d (U n j))*(2:ℝ)^n =
      -12*(∑ j : Level n, (n.choose j.val:ℝ)*negPart n d j^2) +
      4*∑ j : Level n, (n.choose j.val:ℝ)*U n j*negPart n d j := by
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [binomialWeight,negPart_value,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity)]
  unfold refund
  ring

theorem constant_edges (hd : 1≤d) (h : Cube n → ℝ) (hh : ∀ x, h x=1 ∨ h x= -1)
    (P : Grading n) (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (hv : Forbidden d P (signMatrix h)) :
    ((orderedConstantEdges h).card:ℝ)/(2:ℝ)^n ≤ (d:ℝ)*(5*mad n-correction n) := by
  let H := signMatrix h
  let K := skew P d H
  have hHerm : Hᴴ=H := signMatrix_conjTranspose h
  have hInv : H*H=1 := signMatrix_mul_self h hh
  have ht : ∀ i : Fin n, coordinateSignMatrix i * H=H * coordinateSignMatrix i :=
    coordinate_commutes h
  have hZero : ∀ x y, h x=h y → K x y=0 := same_sign_zero P d h hh
  have hK : Kᴴ=K := skew_hermitian hP hHerm
  have hCol (i : Fin n) (x : Cube n) :
      sqCol (difference K (coordinateSignMatrix i)) x≤1 :=
    difference_col hP hv hHerm hInv (htri i) (coordinateSignMatrix_conjTranspose i)
      (coordinateSignMatrix_mul_self i) (ht i) x
  have hsp := spatial_bound hK hZero hCol
  have hE : hsNormSq K=2*∑ j : Level n, (n.choose j.val:ℝ)*negPart n d j^2 :=
    skew_energy hP htrace hv hHerm hInv
  have hD : ∑ x, travel K x ≤
      2*∑ j : Level n, (n.choose j.val:ℝ)*U n j*negPart n d j :=
    travel_budget hP htrace hv hHerm hInv htri ht
  refine le_trans ?_ (averaged_charge n hd)
  rw [div_le_iff₀ (by positivity : 0<(2:ℝ)^n),add_mul,refund_counts]
  linarith only [hsp,hE,hD]

theorem sensitivity_of_grading (hd : 1≤d)
    (f : Cube n → ℝ) (hf : ∀ x, f x=1 ∨ f x= -1)
    (P : Grading n) (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ j, (Matrix.trace (P j)).re=(n.choose j.val:ℝ))
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (hv : Forbidden d P (signMatrix (fun x => fullParity x*f x))) :
    averageSensitivity f ≤ (d:ℝ)*(5*mad n-correction n) := by
  rw [averageSensitivity_eq_parity_edges hf]
  exact constant_edges hd (fun x => fullParity x*f x) (parity_twist_cases hf) P hP htrace htri hv

theorem polynomial_nonzero (hd : 1≤d)
    (p : MvPolynomial (Fin n) ℝ) (hm : IsMultilinear p) (hp : p.totalDegree≤d)
    (hnz : ∀ x : Cube n, polynomialValue p x≠0) :
    averageSensitivity (polynomialThreshold p) ≤ (d:ℝ)*(5*mad n-correction n) := by
  let w : Cube n → ℝ := fun x => |polynomialValue p x|
  have hw (x : Cube n) : 0<w x := abs_pos.mpr (hnz x)
  apply sensitivity_of_grading hd (polynomialThreshold p)
    (fun x => thresholdSign_cases (polynomialValue p x))
    (weightedProjectionMatrix w hw) (weightedProjectionMatrix_family w hw)
    (weightedProjectionMatrix_trace_re w hw)
  · intro i
    exact weightedProjectionMatrix_tridiagonal w hw i
  intro r s hrs
  exact weightedProjectionMatrix_block_eq_zero_of_polynomial_degree p hm hp hnz r s hrs

theorem multilinear_finite (hd : 1≤d)
    (p : MvPolynomial (Fin n) ℝ) (hm : IsMultilinear p) (hp : p.totalDegree≤d) :
    averageSensitivity (polynomialThreshold p) ≤ (d:ℝ)*(5*mad n-correction n) := by
  obtain ⟨q,hq,hqd,hqnz,hqf⟩ := exists_nonzero_polynomial_same_threshold hm hp
  rw [←hqf]
  exact polynomial_nonzero hd q hq hqd hqnz

/-- The finite estimate also includes an odd-dimensional saving. -/
theorem polynomial_finite (hd : 1≤d) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤d) :
    averageSensitivity (polynomialThreshold p) ≤ (d:ℝ)*(5*mad n-correction n) := by
  have he : polynomialThreshold (multilinearize p)=polynomialThreshold p := by
    funext x
    unfold polynomialThreshold
    rw [multilinearize_value]
  rw [←he]
  exact multilinear_finite hd _ (multilinearize_isMultilinear p) ((multilinearize_degree_le p).trans hp)

/-- Uniform estimate for arbitrary real polynomial threshold functions.
The threshold convention assigns one at every zero. -/
theorem polynomial_five (hn : 1≤n) (hd : 1≤d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤d) :
    averageSensitivity (polynomialThreshold p) ≤
      (5/Real.sqrt (2*Real.pi))*(d:ℝ)*Real.sqrt (n:ℝ) := by
  refine (polynomial_finite hd p hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (wallis_refund hn) (Nat.cast_nonneg d)).trans ?_
  exact le_of_eq (by ring)

/-- Enough precision to certify the exact rounded board coefficient.
The witness chain is generated by rounding.py and checked by the
pi_lower_bound tactic from Mathlib, as in the predecessor's approach. -/
theorem pi_for_five : (276562435911263202652635154281795416585875576725746886626208115134604525133900450/88032557497626091970607051182748032630117199269234599597077407866770606652476961:ℝ) < Real.pi := by
  pi_lower_bound [1767766952966368811002110905262122598212089844221185091470849672488415598077633798562984417909551965918767307788640371281156045069813421515805151871374919789266528332409381990944749938126441/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1847759065022573512256366378793576573644833251727284972230195462561070015002204717429679869700689192195926051564495766061738355159808402855066443999115655796787674746585427611886754360028947/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19615705608064608982523644722684780739478674617866721900058321770906130270992101278301299717066015265197897325597551569362621921696763402182970903818105962447160847836573721472677305482637947/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19903694533443937724896739062189598431509497374597141236672259315697803337891730759450581685392967805754489862365963966922835730199755214378211375522656957497234473148686838994883287916343663/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19975909124103447854295432095182013888864072294092235886856341473712198119043148076623784885327883420823285506025841037898760506096936287723460393030743713345737006406656864021433533660990069/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999397637392408440231531299332344393700122162515459249288247575852763337509429550083803211055326146527371051148382791910671924403940930454181665723238836999083066854525578755025093747680981/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19998494036782890818432929823927664487012129376044356604881673460029674427737682669587003483178736752095251713424383640713651698553748219019372346932334364934106831296867799642381980659612681/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999623505652022853139808754571354323478345018886701838803153901616421389531801310890124520540051443369647376640439739302160340085157739200763750445571081289975055980760155608516586195042383/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999976469047880857557900628500599497764938168110938270553684933719116505565716761955048119140652037558990202522473956262499957327876881311999655101027936574048417212045824017076317015360669/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    799999058761361527943220568137220815238614338311812031379090023564089446862775837304352283253111881359913975373988353529332419566687574834941660959898421849826720659338008187518448372263083/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999997058628822191602282177387656771162638993493016013917959918976571494630626243463275084496018871724430167857844400464302539917139459196552887822019424794917099267948502115316649452862953/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999264657178511447314807073878569482011556889227690647321455713441619176391721068971969117725601542782815367858407297056820323109946412457180857834061527389991402408823033452039340942969/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3999999926465717175233387661611638858020304204971121413501255156218395318884545754690707701250695082698312512432752916717294942615252054075146399180580987912772353594790249117651653079036651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999908082146257819438662792122979177886063789056480615056533571519407830625509536782830947791707907282502914365956281574319532188792908497578907332489081719245330902855130288080761056653/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999977020536551253466155891082168010748323885642468356582766696923680854944264590474257654443439364961374046836286406939468932920696628363329068083962828382074287868882633086937277451363/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999997127567068494139722186417760890894579182852527107097079645649383640791552154795122672018686997910594737348205065181649358339957378260276018395073404353975271082162230239530173599231/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999998563783534195501917677009805209606662190316039060827824502520047552951007106559708454732035348126403425335815424630445305388866560570323313167705310236784502087608645489318321430261/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999640945883545652482955682147592783749925516017095591856487515604750904101019013622126259566286100672699780267460352974473487862631052557256224195805800419063555861524315034529655879/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3999999999982047294177242336691989297766058405861256364723973454031338723754342674236453470661089954851628083788522509017135811523223903569438648585038827325411770804416730164835546482721821/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999997755911772154033103505073007698443821045230054939422781847471370434578252913388455672967896733280236955856694553223982131009346613163182454550591465234006672819242356976519748569/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    199999999999943897794303842958943916890403601900006042775945506812795757022824538530495283413505662297879052729230775706128442458070631595946815325839841304576606848155348114144797107612371/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3999999999999719488971519204958914947032842172586935459409404728876178894596223179972565123853032826344655710384689933162327285036409439272108723753769605492514992861027882829484940806918459/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999649361214399003124954734597506378970304192262434608680480152923025091452116951095256334617218267071715311712722065209689183626543179468948669778646524159659704409765952919943973/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999912340303599750589133124324779106699115367600670275658405603537722408947416944963641625446077437386152439859188516307976403686180737909570785671348623980339948657228996135360967/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999994521268974984408819170905851855128969737500132477455736901456746091379358732050052416600239265854849949655739769063991109981770086766061379166928859686571757806417191412930269/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    399999999999999890425379499688161375171294802903269462510324794000416205779503013775478065296368754823106979777356449842568311237983557144493171869607660578220272550019166920959501387132983/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999315158621873050985144434932777207406392121750770587313547485686886889388449259303276469372053295866195174102914119441207857338728676241796678052688978620724834271600734705349/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999657579310936525489640919258920986399540632300406845423545535189520747089239981045867408052026245699801686172965805651475616977116856350734167329769990586143054829839230837451/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999914394827734131372227023676763520517622524139125254289659784575805482515940303129441983550408196617813848258152885627872306974848910813647799004060628644793193508818278753779/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999978598706933532843045305535567959749251963763000905254939254962152671011998648127378481583134718326413026502348040027879985170332908907545081221933390909131947300971893298873/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999994649676733383210760610734915557413553195288595483922785647045734532885784746941261190847849797239326331444200262236820174248893369116372997654165780847057794650187064603079/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999665604795836450672526988916965580163327150629844946600260629484237452874422709192928899853690928620527670428745216791852146250644342675107984044087963266608305438275897593/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999916401198959112668131048353287847654347553790712078165524050294528470434710918307780543132408332400159638003682199054391792078434308246930385206124399030068123128943365893/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999916401198959112668130873634299460807726494593709891133534025853096283229113949151342555341778086892942751228418863932079855280050048635071188511394587505992115992403940703/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999997910029973977816703270748863809102401780743720366582183952450327804985246910326777238863791097119323580852900605353952053815937923232138688191232089105293552203638699407/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999997387537467472270879088094831737184942419172960564492431342646719152320574072190074715511368251547019380419374692285783660128205596962325895366737156656399705561244903317/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    499999999999999999999967344218343403385988600118996639208468343547281489976528704845940062600352377294754689115565995211639365684188190694776489556375924897577056767326281248646169532221063/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999836721091717016929942999261983101538201847592978727079047501510278102885820830117182146107162214285308597662895310550860884203644444910167055727529338190935769243626587/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    312499999999999999999998724383529039194765179679130727171188803750446251453598807987482861461011746760546521852313480783572454904220370529615982660030113045762511024828155842335028012825793/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999989795068232313558121437427838785750353633635822216611637724095634361895688800655133194957222752759354943527115695896482893993748406396532635919061575913708011064034579/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1249999999999999999999999681095882259798691294919579282120173888579496414610163774194814725612899529980572006486795869868683756599401281228518261393421077978221782789950825880771753744772899/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999681095882259798691294919569112136542722961590657194777648092555431513355744901105758650191897621876079691295074682829644372037656331236559055997097323659475092101283/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999840547941129899345647459783284820317465778557108920445287973136996742658068101783271815495784357586256349294735489397232824688245500918826449097821900370710138831679/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999960136985282474836411864945741752082247963249388500302034265113605696482391265928684132054301139352838645874588776432910326410981152626857573376566293154149819693221/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999995017123160309354551483118215236104121042862739539731211567230748192470186478352114588168055499600829974182238789830056253394036920189514569761721450590560055448741/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999997508561580154677275741559107307688790527363440517014787866801720034081542591692933994182559886871768803826343026654934890545579013245775711161876551534653560381939/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999377140395038669318935389776807524493257211614550950520845691371981241963941928241386915927460390603903887935704999866317347876108342073214224809976123883960374897/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999844285098759667329733847444200668766790888575789093681703840898670974436116505384325604809188607154553500745255821216881648871891109317836797444999365458793223443/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999992214254937983366486692372210018283883001749691346634728847211635126923765236960800346977422855567857949092961393425155998911735421248959623087228372304362590901/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999998053563734495841621673093052503623817216519979204905597440249905843374855104875612127333993938888968169768156315869264184119746385109173048949815950502070444233/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999995133909336239604054182732631258467572082601545742418315618403993742746816905149395349393911473205348285893234360417440688679222414621949854437086559781171747357/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    999999999999999999999999999999939173866702995050677284157890728994741786586814686961201535609900306226578183531264234553666242863608346360907463985908795155013158057413901225450730227293681/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999999969586933351497525338642078945364266132237551843956822132805999943952011385561267756214576511822336091346646542935030960267400591424955488900749195617315022947/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999961983666689371906673302598681705260403217020566387696894769435865227455955505402284540924325082687048863428850997564328945282746478738501978749381534501169669/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999990495916672342976668325649670426310584424260189187028550489979962258036691417325079456842210597699910594067733923541453584862694628838472417210241568654643523/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999998811989584042872083540706208803288681916157681385569329023673151405695198966093439168656148717709307622530381855555894596925070298061837386840586658618247011/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999998811989584042872083540706208803288646631938970819867019076779565436553256199858037156012649603553961644409043284607128355529749362778403196735477211340107277/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999702997396010718020885176552200822159452721073294610360397514042236066909878622181771466362187309960183129687359611383961714627819365610216770632063346605241/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999962874674501339752610647069025102769862675644492752657725574228744412382098626038932668500098622667350889409691815998413652453173811758193365586072984588579/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999981437337250669876305323534512551384922723511037742124197272736055319193336792575053556095334708800572620177853586444201183045188974275982579128361495319701/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999997679667156333734538165441814068923115071241654447946628861767684512180488520345277473455868587320534037503405039985567566039064632417370205507654419666371/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999998839833578166867269082720907034461557501971174065245952456218301955750409435879853324041593467876875511350837995314541660572107827695117504885666865859397/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999927489598635429204317670056689653847343347422548472756997659494805041590670605291217378382021048917940769966557163545932918070416867975778408119313816759/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1249999999999999999999999999999999999995468099914714325269854378543103365458950998661926342389996622346140211761926282172551782220932494604106153513027721506470560645130926923695076801853567/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999981872399658857301079417514172413461835795779400352164637629393305385959392718572715536726101886670999538908012435665605748043493589677569322416592054957/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999998867024978678581317463594635775841364737107849282116462940007455349514842435745828530351446782629928419476435146052920710305431477563905915036411521381/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999998867024978678581317463594635775841364737075758472143006212050048790237937533454585164773657441371592990120971315680697011314998606893935576844519777959/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1249999999999999999999999999999999999999982297265291852833085368666183997521324016683371400775656719698392975292364185652722027502984376929260701254444147289139256119831733528832425932925737/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999964594530583705666170737332367995042648033304065438321905767604976264497023484017858247051115490331143143007777955363621149212429526858790957445351593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999999999999999998229726529185283308536866618399752132401664419804875727692482851192148754863109798089059644650312226058985349255999548522953439911023457296340169001/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999995574316322963208271342166545999380331004160559845289089483771254467199326963342560957982686632776258387685024025998405767462026691993172191778888897/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999446789540370401033917770818249922541375520054678570504005864035761113273364341822173976163520406455526097045223609980936826965235225787555577365903/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999999999999999999972339477018520051695888540912496127068776002542652392298048109649964580636891141134376659626762755591068680884654290970677578288800448077172041803/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999930848692546300129239721352281240317671940006237083397681217091538604524697649134101990305810277325896964465946341111390206832048010759240450629091/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999991356086568287516154965169035155039708992500775899562739405161986503474121750556802312808746285745144052092819729012360222469536182194281982719299/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999999999999999999999567804328414375807748258451757751985449625038748279862335920918627397562769333028110190693804209353705510184784801630302915039162911106795469753/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999999999999729877705258984879842661532348594990906015649210378308548335389658095954337365203193017661203786978485001816146215878060547490009700158398296033/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999864938852629492439921330766174297495453007824604277078597715796768544536869499109174527390298900687196148119387485499965759230037557020313111237/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999932469426314746219960665383087148747726503912302024529839301411126709338397351618034516015111575858386069491341865357710606934592119904406193903/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999991558678289343277495083172885893593465812989037749503434301536164039825736000266737041136887763401627913149361688762241339155200871383391469129/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999995779339144671638747541586442946796732906494518874306367699375553670057672541547678861397818733753136179932727118572718984420198798662262396229/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999472417393083954843442698305368349591613311814859274378792065927697824234209612657055825645305845776357725828103700565854576368167862496984853/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999868104348270988710860674576342087397903327953714817724874869230892522747623773114088840843699219358723911007762227116345835973063704776444939/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999934052174135494355430337288171043698951663976857408753709541209067269709945807800772530975896204418690906929314102384373296554185018603968003/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999983513043533873588857584322042760924737915994214352181631891964368130448494822027926139653601963275880780594567946008345536933126537677315483/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999995878260883468397214396080510690231184478998553588044983254657473364675936728636839847845252235329670698427503041818643002050663245235627829/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    999999999999999999999999999999999999999999999999999948478261043354965179951006383627889805987481919850560963438425858721148624805241305325977689643216822803021846860863519811404577117314371/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999999999999999999935597826304193706474938757979534862257484352399813200789534034648921029348411951883916194623523269759463983859622390975701613308523638603/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999935597826304193706474938757979534862257484352399813200685843035230300927740263301946980875251390581942204035163487681107199893584060358549/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999983899456576048426618734689494883715564371088099953300164980071343911475584556534865686761352089352496972261992146371413729771239466681057/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    2499999999999999999999999999999999999999999999999999999496858018001513331835459046715116111386596503123540630104996858687360515529037881575692093340618101557111727879341050138880247131843377/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999999999999999999999748429009000756665917729523357558055693298251561770315046169632992446120703474711665718646806287280281896931517447964687935762123439889/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999748429009000756665917729523357558055693298251561770315044587433904637586438213654385186796840281837657732198411872422822935767173457221/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999999999999999999999984276813062547291619858095209847378480831140722610644690261992758292840804493649379065864646798779812605688445967330843505267149945401/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3999999999999999999999999999999999999999999999999999999996855362612509458323971619041969475696166228144522128938051162458621217743503994674812757421573814210471008991454730417788547597853019/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999996069203265636822904964523802461844620207785180652661172563566794202350173944138593203316930784160965573096021275058024156300259366233/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999017300816409205726241130950615461155051946295163165293140867556108451793146293726406289867309596066548544929191054817472875641135189/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999754325204102301431560282737653865288762986573790791323285215380124479463890339623983163756490746255709340665039781848814296478976611/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999938581301025575357890070684413466322190746643447697830821303750724705273197820293019640394726645766369347943306321596231164358922993/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999984645325256393839472517671103366580547686660861924457705325931787025406251032284943900689656908891744962784391978907434510954540919/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999996161331314098459868129417775841645136921665215481114426331482578371919559731646966537084350180188570779808508332133632172659480577/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999040332828524614967032354443960411284230416303870278606582870621568952889743760224794390583542107494853646652729121331389721318209/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3999999999999999999999999999999999999999999999999999999999999952016641426230748351617722198020564211520815193513930329143530790647306984823617279221022877068629144666014207032165611318018059/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999940020801782788435439522152747525705264401018991892412911429413398371528261540648486370495377574303431452418249595237964720007351/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999985005200445697108859880538186881426316100254747973103227857353343971781723542107552051637393220983170401848343074123925590782133/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999998125650055712138607485067273360178289512531843496637903482169167820813329760167988708298847553479374817066786030369066774184651/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999062825027856069303742533636680089144756265921748318951741084583888449241669759562441879945451846747223137860908447480396509437/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999765706256964017325935633409170022286189066480437079737935271145970739971466794613615953143967655878044197244470440804287215929/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999970713282120502165741954176146252785773633310054634967241908893246299610841141661795915491671103678231725054910159129729279759/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999985356641060251082870977088073126392886816655027317483620954446623144444721544872784697914419945175800387577373998818513812101/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1999999999999999999999999999999999999999999999999999999999999999999633916026506277071774427201828159822170416375682937090523861165578577613669709581409573914151087749287970996343215798152629/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    4999999999999999999999999999999999999999999999999999999999999999999771197516566423169859017001142599888856510234801835681577413228486605773485925951161003392227626461160963366775954457487163/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999885598758283211584929508500571299944428255117400917840788706614243302232360757658428004158099212807812479370145657801698803/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3999999999999999999999999999999999999999999999999999999999999999999988559875828321158492950850057129994442825511740091784078870661424330206876520632913987977359556270212047879183507794493761/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999992849922392700724058094281285706246526765944837557365049294163390206376741644906051115542341853135981092415453589561296707/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999999996424961196350362029047140642853123263382972418778682524647081695103188051299891835541903232442876377866519097281929365617/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999553120149543795253630892580356640407922871552347335315580885211887898496427406442254742030977744184337074617487964568117/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    312499999999999999999999999999999999999999999999999999999999999999999996508751168310900418991348284036253186897434002713557152975665717874206983837003382482367677408908934476676172421057949/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999999999944140018692974406703861572544580050990358944043416914447610651485987311663383616329186665080123672928999941651922266227/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999999999986035004673243601675965393136145012747589736010854228611902662871496827910970376720388465160129738855835805593804650247/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999999999996508751168310900418991348284036253186897434002713557152975665717874206977437873719977853720663611002933065159752667793/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999563593896038862552373918535504531648362179250339194644121958214734275872170211700618504759790175634397074200009755513/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999890898474009715638093479633876132912090544812584798661030489553683568968041957768005955755241745424788671115942480881/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999999999999945449237004857819046739816938066456045272406292399330515244776841784484020904489359394073282647901918010878713745691/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    19999999999999999999999999999999999999999999999999999999999999999999999999986362309251214454761684954234516614011318101573099832628811194210446121005221472674624530549522924824732427224843001/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999998295288656401806845210619279314576751414762696637479078601399276305765125652538782289816700842270270129981763930581/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999999573822164100451711302654819828644187853690674159369769650349819076441281413125614195063574095061609222397213534221/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999999893455541025112927825663704957161046963422668539842442412587454769110320353280835962678980954046279911218164168029/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999999973363885256278231956415926239290261740855667134960610603146863692277580088320173516539313202904124828155719841037/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9999999999999999999999999999999999999999999999999999999999999999999999999999993340971314069557989103981559822565435213916783740152650786715923069395022080041162001676298500565885185878635199/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

/-- The stated rational upper endpoint for the analytic bound. -/
theorem rational_bound :
    (5:ℝ)/Real.sqrt (2*Real.pi) < 9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 := by
  have hpi := pi_for_five
  have h2pi : (0:ℝ) < 2*Real.pi := by positivity
  have hs : (0:ℝ) < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr h2pi
  have hR : (0:ℝ) < 9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 := by norm_num
  have hbase : (0:ℝ) ≤ 9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 * Real.sqrt (2*Real.pi) := le_of_lt (mul_pos hR hs)
  rw [div_lt_iff₀ hs, ← sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 5) hbase, mul_pow,
    Real.sq_sqrt h2pi.le]
  calc
    (5:ℝ)^2 = (9382566679625894988601727508489965298031/4703721385552194481955471263168955961494:ℝ)^2 * (2 * (276562435911263202652635154281795416585875576725746886626208115134604525133900450/88032557497626091970607051182748032630117199269234599597077407866770606652476961:ℝ)) := by norm_num
    _ < (9382566679625894988601727508489965298031/4703721385552194481955471263168955961494:ℝ)^2 * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpi (by norm_num : (0:ℝ)<2))
        (sq_pos_of_pos hR)

theorem benchmark :
    BigOSpeedrun.AverageSensitivity.Bound
      (9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 : ℚ) := by
  intro n d hn hd _ p hp
  refine (polynomial_five hn hd p hp).trans ?_
  have hc := rational_bound
  push_cast
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)

end GradingGap
end

namespace Race

theorem bound :
    BigOSpeedrun.AverageSensitivity.Bound
      (9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 : ℚ) :=
  GradingGap.benchmark

end Race
