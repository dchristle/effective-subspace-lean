module

public import EffectiveEM.Main.MeasureStatement
public import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

namespace EffectiveEM.Cascade

open Polynomial Finset

/-- Coefficients of the homogeneous numerator of the affine substitution in `Y`. -/
def affineWeight (A U V d j r : ℕ) : ℤ :=
  (A : ℤ) ^ (d - j) * ((-(V : ℤ)) ^ r * (U : ℤ) ^ (j - r) * (j.choose r : ℤ))

/-- Coefficients in `Y` of `A^d P(X, (U - VY) / A)`. -/
def affineNumerator {d₁ d : ℕ} (A U V : ℕ)
    (c : Fin (d₁ + 1) → Fin (d + 1) → ℤ) (r : Fin (d + 1)) : ℤ[X] :=
  ofFn (d₁ + 1) (fun i => ∑ j, c i j * affineWeight A U V d j.val r.val)

theorem affineNumerator_degree {d₁ d : ℕ} (A U V : ℕ) (c : Fin (d₁ + 1) → Fin (d + 1) → ℤ)
    (r : Fin (d + 1)) : (affineNumerator A U V c r).natDegree ≤ d₁ :=
  Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)

theorem affineNumerator_top_ne_zero {d₁ d : ℕ} {A U V : ℕ} (hV : 0 < V)
    (c : Fin (d₁ + 1) → Fin (d + 1) → ℤ) (hc : ∃ i, c i (Fin.last d) ≠ 0) :
    affineNumerator A U V c (Fin.last d) ≠ 0 := by
  obtain ⟨i, hi⟩ := hc
  intro hzero
  have h := congrArg (fun p : ℤ[X] => p.coeff i.val) hzero
  change (affineNumerator A U V c (Fin.last d)).coeff i.val = 0 at h
  rw [affineNumerator, ofFn_coeff_eq_val_of_lt _ i.isLt,
    sum_eq_single (Fin.last d)] at h
  · simp [affineWeight, hi, hV.ne'] at h
  · intro j _ hj
    have hj' : j.val < d := by
      have := j.isLt
      have hne : j.val ≠ d := fun h => hj (Fin.ext h)
      omega
    simp [affineWeight, Nat.choose_eq_zero_of_lt hj']
  · simp

private theorem sum_affineWeight (A U V d j : ℕ) (hj : j ≤ d) (y : ℝ) :
    (∑ r : Fin (d + 1), (affineWeight A U V d j r.val : ℝ) * y ^ r.val) =
      (A : ℝ) ^ (d - j) * (U - V * y) ^ j := by
  push_cast [affineWeight]
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  rw [show (U : ℝ) - V * y = (-(V : ℝ)) * y + U by ring, add_pow]
  rw [Fin.sum_univ_eq_sum_range (fun r => (-(V : ℝ)) ^ r *
    ((U : ℝ) ^ (j - r) * ((j.choose r : ℝ) * y ^ r)))]
  rw [← sum_subset (s₁ := range (j + 1)) (s₂ := range (d + 1))
    (range_mono (by omega)) (fun r hr hr' => by
      simp only [mem_range, not_lt] at hr hr'
      simp [Nat.choose_eq_zero_of_lt (show j < r by omega)])]
  apply sum_congr rfl
  intro r _
  rw [mul_pow]
  ring

theorem affineNumerator_eval {d₁ d : ℕ} {A U V : ℕ} (hA : 0 < A)
    (c : Fin (d₁ + 1) → Fin (d + 1) → ℤ) (x y : ℝ) :
    (∑ r : Fin (d + 1), (affineNumerator A U V c r).eval₂ (Int.castRingHom ℝ) x * y ^ r.val) =
      (A : ℝ) ^ d * bivariateEval c x ((U - V * y) / A) := by
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  unfold bivariateEval
  simp_rw [affineNumerator, ofFn_eq_sum_monomial, eval₂_finsetSum, eval₂_monomial]
  simp only [map_sum, map_mul]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  trans (c i j : ℝ) * x ^ i.val *
    (∑ r : Fin (d + 1), (affineWeight A U V d j.val r.val : ℝ) * y ^ r.val)
  · rw [mul_sum]
    apply sum_congr rfl
    intro r _
    change (c i j : ℝ) * (affineWeight A U V d j.val r.val : ℝ) * x ^ i.val * y ^ r.val = _
    ring
  · rw [sum_affineWeight A U V d j.val (Nat.lt_succ_iff.mp j.isLt), div_pow]
    field_simp
    calc
      _ = (c i j : ℝ) * x ^ i.val * ((U - V * y) ^ j.val *
          ((A : ℝ) ^ (d - j.val) * (A : ℝ) ^ j.val)) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]; ring

private theorem abs_affineWeight_le {A U V d j r : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (hA : (A : ℝ) ≤ S) (hU : (U : ℝ) ≤ S) (hV : (V : ℝ) ≤ S) (hj : j ≤ d) :
    |(affineWeight A U V d j r : ℝ)| ≤ (2 * S) ^ d := by
  by_cases hr : r ≤ j
  · have hpow : (j.choose r : ℝ) ≤ 2 ^ d := by
      exact_mod_cast (j.choose_le_two_pow r).trans (Nat.pow_le_pow_right (by omega) hj)
    push_cast [affineWeight]
    simp only [abs_mul, abs_pow, abs_neg, Nat.abs_cast]
    calc
      _ ≤ S ^ (d - j) * (S ^ r * S ^ (j - r) * (2 : ℝ) ^ d) := by gcongr
      _ = _ := by
        rw [← pow_add, Nat.add_sub_of_le hr, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel hj, mul_pow, mul_comm]
  · simp [affineWeight, Nat.choose_eq_zero_of_lt (lt_of_not_ge hr), pow_nonneg (by positivity : 0 ≤ 2 * S)]

theorem affineNumerator_height {d₁ d A U V : ℕ} {H S : ℝ} (hH : 0 ≤ H) (hS : 1 ≤ S)
    (hA : (A : ℝ) ≤ S) (hU : (U : ℝ) ≤ S) (hV : (V : ℝ) ≤ S)
    (c : Fin (d₁ + 1) → Fin (d + 1) → ℤ) (hc : ∀ i j, |(c i j : ℝ)| ≤ H)
    (r : Fin (d + 1)) (i : ℕ) :
    |((affineNumerator A U V c r).coeff i : ℝ)| ≤ (d + 1 : ℝ) * (2 * S) ^ d * H := by
  by_cases hi : i < d₁ + 1
  · rw [affineNumerator, ofFn_coeff_eq_val_of_lt _ hi]
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (d + 1), H * (2 * S) ^ d := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hc _ j) (abs_affineWeight_le hS hA hU hV (Nat.lt_succ_iff.mp j.isLt))
          (abs_nonneg _) hH
      _ = _ := by simp [nsmul_eq_mul]; ring
  · rw [affineNumerator, ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
    simp only [Int.cast_zero, abs_zero]
    positivity

end EffectiveEM.Cascade
