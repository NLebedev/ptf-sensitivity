import VerifierStatement
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An independent expansion of the average-sensitivity endpoint

This file is checked against the pinned definitions before the
average-sensitivity proof is compiled. The two expressions use only
Mathlib operations and the literal if-then-else threshold rule.
-/

namespace Independent

noncomputable section

def formula {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  if 0 ≤ MvPolynomial.eval (fun i => if x i then (1:ℝ) else -1) p then 1 else -1

def sensitivity {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ := by
  classical
  exact ∑ i : Fin n,
    ((Finset.univ.filter (fun x : Fin n → Bool =>
        formula p x ≠ formula p (Function.update x i (!(x i))))).card : ℝ) /
      (2:ℝ)^n

def attained (q : ℚ) : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      sensitivity p ≤ (q:ℝ) * (d:ℝ) * Real.sqrt (n:ℝ)

def unrestricted : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      sensitivity p ≤ 5 / Real.sqrt (2*Real.pi) * (d:ℝ) * Real.sqrt (n:ℝ)

theorem frozen_matches (q : ℚ) : BigOSpeedrun.AverageSensitivity.Bound q ↔ attained q :=
  Iff.rfl

theorem sign_at_zero (n : ℕ) (x : Fin n → Bool) : formula 0 x = 1 := by
  simp [formula]

end

end Independent
