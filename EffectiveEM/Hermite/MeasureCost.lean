module

public import EffectiveEM.Hermite.HermiteBounds
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import EffectiveEM.Hermite.OrderSelection
import Mathlib.Tactic.Positivity

/-! # The constant in the Hermite measure and evaluation at Euler's number -/

public section

namespace EffectiveEM.Hermite

/-- The denominator of the constant for a specified order step and exponent resolution. -/
@[expose] def expCost (d p s : ℕ) : ℕ :=
  let D := Nat.pow 2 p * rowBase d
  cost D (rowBase d * Nat.pow D d) s

theorem expCost_pos (d p s : ℕ) : 0 < expCost d p s := by
  simp only [expCost, cost, rowBase, Nat.pow_eq]
  positivity

open Polynomial

lemma aeval_eq_fin {d : ℕ} (P : Polynomial ℤ) (hP : P.natDegree ≤ d) :
    aeval (Real.exp 1) P =
      ∑ i : Fin (d+1), (P.coeff i.val : ℝ) * Real.exp 1 ^ i.val := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range]
  simp only [zsmul_eq_mul]

end EffectiveEM.Hermite
