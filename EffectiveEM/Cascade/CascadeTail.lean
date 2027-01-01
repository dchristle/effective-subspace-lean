module

public import EffectiveEM.Cascade.MahlerCascadeVector
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

public section

namespace EffectiveEM.Cascade

open Finset

/-- The equations on the truncated coefficients cancel the pseudo-remainders.
The full row is bounded by the Taylor error and the value of the divisor. -/
theorem cascade_row_tail {D W d : ℕ} (v : CascadeIndex D → ℝ)
    (α : CascadeIndex D → Fin W → ℝ) (ρ : CascadeIndex D → Fin d → ℝ)
    (Q : CascadeIndex D → ℝ) {L Cval y t g Kv Kα KQ KL Ktail : ℝ}
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hL : L ≠ 0)
    (hC : |Cval| ≤ t ^ W) (hv : ∀ a, |v a| ≤ Kv) (hα : ∀ a j, |α a j| ≤ Kα)
    (hQ : ∀ a, |Q a| ≤ KQ) (hInv : |L⁻¹| ≤ KL)
    (hα₀ : 0 ≤ Kα)
    (hdiv : ∀ a, L * y ^ a.1.val = Q a * Cval + ∑ r, ρ a r * y ^ r.val)
    (hker : ∀ r j, ∑ a, v a * α a j * ρ a r = 0)
    (htail : ∀ a, |g ^ a.1.val * t ^ a.2.val - ∑ j, α a j * t ^ j.val| ≤ Ktail * t ^ W) :
    |∑ a, v a * (y * g) ^ a.1.val * t ^ a.2.val| ≤
      ((Fintype.card (CascadeIndex D) : ℝ) * Kv * (Ktail + KL * (W * Kα * KQ))) * t ^ W := by
  let n : ℝ := Fintype.card (CascadeIndex D)
  let p (a : CascadeIndex D) := ∑ j, α a j * t ^ j.val
  let s := ∑ a, v a * (y * g) ^ a.1.val * t ^ a.2.val
  let s₀ := ∑ a, v a * y ^ a.1.val * p a
  have hKv : 0 ≤ Kv := (abs_nonneg _).trans (hv (0, 0))
  have hKL : 0 ≤ KL := (abs_nonneg _).trans hInv
  have hp (a : CascadeIndex D) : |p a| ≤ (W : ℝ) * Kα := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin W, Kα := by
        apply sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht₀ _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht₀ ht₁)).trans (hα a j)
      _ = _ := by simp [nsmul_eq_mul]
  have hrem : ∑ a, v a * p a * (∑ r, ρ a r * y ^ r.val) = 0 := by
    simp_rw [p, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = t ^ j.val * y ^ r.val * (∑ a, v a * α a j * ρ a r) := by
        rw [mul_sum]
        exact sum_congr rfl (fun a _ => by ring)
      _ = 0 := by rw [hker, mul_zero]
  have hscale : L * s₀ = Cval * (∑ a, v a * p a * Q a) := calc
    _ = ∑ a, v a * p a * (L * y ^ a.1.val) := by
      dsimp only [s₀]
      rw [mul_sum]
      exact sum_congr rfl (fun a _ => by ring)
    _ = (∑ a, v a * p a * (Q a * Cval)) + ∑ a, v a * p a * (∑ r, ρ a r * y ^ r.val) := by
      simp_rw [hdiv, mul_add, sum_add_distrib]
    _ = _ := by
      rw [hrem, add_zero, mul_sum]
      exact sum_congr rfl (fun a _ => by ring)
  have hsum : |∑ a, v a * p a * Q a| ≤ n * (Kv * (W * Kα * KQ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a : CascadeIndex D, Kv * (W * Kα * KQ) := by
        apply sum_le_sum
        intro a _
        rw [abs_mul, abs_mul, mul_assoc |v a|]
        exact mul_le_mul (hv a)
          (mul_le_mul (hp a) (hQ a) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg W) hα₀))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hKv
      _ = _ := by simp [n, nsmul_eq_mul]
  have hs₀ : |s₀| ≤ n * Kv * (KL * (W * Kα * KQ)) * t ^ W := by
    have heq : s₀ = L⁻¹ * (Cval * (∑ a, v a * p a * Q a)) := by
      rw [← hscale, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
    rw [heq, abs_mul, abs_mul]
    calc
      _ ≤ KL * (t ^ W * (n * (Kv * (W * Kα * KQ)))) :=
        mul_le_mul hInv (mul_le_mul hC hsum (abs_nonneg _) (pow_nonneg ht₀ _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hKL
      _ = _ := by ring
  have hs : |s - s₀| ≤ n * Kv * Ktail * t ^ W := by
    have heq : s - s₀ = ∑ a, v a * y ^ a.1.val * (g ^ a.1.val * t ^ a.2.val - p a) := by
      dsimp only [s, s₀]
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun a _ => by rw [mul_pow]; ring)
    rw [heq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a : CascadeIndex D, Kv * (Ktail * t ^ W) := by
        apply sum_le_sum
        intro a _
        simp only [abs_mul, abs_of_nonneg (pow_nonneg hy₀ _)]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy₀ hy₁)).trans (hv a))
          (htail a) (abs_nonneg _) hKv
      _ = _ := by simp [n, nsmul_eq_mul]; ring
  change |s| ≤ _
  calc
    |s| = |(s - s₀) + s₀| := by rw [sub_add_cancel]
    _ ≤ |s - s₀| + |s₀| := abs_add_le _ _
    _ ≤ _ := add_le_add hs hs₀
    _ = _ := by change _ = n * Kv * _ * _; ring

end EffectiveEM.Cascade
