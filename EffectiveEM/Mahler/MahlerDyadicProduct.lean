module

public import EffectiveEM.Cascade.MahlerCascadeVector
public import EffectiveEM.Mahler.MahlerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace EffectiveEM.Mahler

open EffectiveEM.Cascade

private theorem inv_radix_interval {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) h⟩

theorem dyadicApprox_eq_partialProduct {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    dyadicApprox B k = mahlerPartialProduct (1 / (B : ℝ)) k := by
  have hB0 : B ≠ 0 := by omega
  induction k with
  | zero => simp [dyadicApprox, dyadicNumerator, mahlerPartialProduct, hB0]
  | succ k ih =>
    have hq : 2 ≤ dyadicQ B k := hB.trans (dyadicQ_base_le B k)
    have hq0 : (dyadicQ B k : ℝ) ≠ 0 := by exact_mod_cast (show dyadicQ B k ≠ 0 by omega)
    have hpow : (1 / (B : ℝ)) ^ (2 ^ k : ℕ) = 1 / (dyadicQ B k : ℝ) := by
      simp [dyadicQ]
    rw [mahlerPartialProduct, Finset.prod_range_succ, ← mahlerPartialProduct, ← ih, hpow]
    rw [dyadicApprox, dyadicApprox, dyadicNumerator, dyadicQ_succ, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ dyadicQ B k), Nat.cast_one]
    field_simp

theorem xi_eq_dyadicApprox_mul {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    xi B = dyadicApprox B k * mahlerF (1 / (dyadicQ B k : ℝ)) := by
  obtain ⟨hp, hle⟩ := inv_radix_interval hB
  have hz : ‖(1 / (B : ℝ))‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hp]; linarith
  rw [xi, mahlerF_iterate _ hz k, ← dyadicApprox_eq_partialProduct hB k]
  simp [dyadicQ]

theorem xi_pos_le_one {B : ℕ} (hB : 2 ≤ B) : 0 < xi B ∧ xi B ≤ 1 := by
  obtain ⟨hp, hle⟩ := inv_radix_interval hB
  exact ⟨(mahlerF_near_one hp.le hle).1, (mahlerF_near_one hp.le hle).2.1⟩

theorem xi_sub_dyadicApprox_le {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    |xi B - dyadicApprox B k| ≤ 2 / (dyadicQ B k : ℝ) := by
  let τ := 1 / (dyadicQ B k : ℝ)
  obtain ⟨hp, hle⟩ := inv_radix_interval (hB.trans (dyadicQ_base_le B k))
  obtain ⟨-, hhi, htail⟩ := mahlerF_near_one hp.le hle
  obtain ⟨hu, hu'⟩ := dyadicApprox_pos_le_one hB k
  have hdist : xi B - dyadicApprox B k = -(dyadicApprox B k * (1 - mahlerF τ)) := by
    rw [xi_eq_dyadicApprox_mul hB k]
    change dyadicApprox B k * mahlerF τ - dyadicApprox B k = _
    ring
  rw [hdist, abs_neg, abs_of_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hhi))]
  calc
    _ ≤ 1 - mahlerF τ := mul_le_of_le_one_left (sub_nonneg.mpr hhi) hu'
    _ ≤ τ / (1 - τ) := htail
    _ ≤ τ * 2 := by
      have ht : τ ≤ 1 / 2 := hle
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hp.le (show 0 ≤ 1 - 2 * τ by linarith)]
    _ = _ := by dsimp [τ]; ring

end EffectiveEM.Mahler
