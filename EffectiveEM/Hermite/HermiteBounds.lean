module

public import EffectiveEM.Hermite.HermiteRows
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Effective bounds on the Hermite rows

A product of `k` linear factors with nodes in `[0,d]` has coefficients and values on
that interval bounded by `(d+1)^k`. The two estimates control the derivative sum
at zero and the derivative of its exponentially weighted version, respectively.
-/

public section

namespace EffectiveEM.Hermite

open Polynomial
open scoped Nat

@[expose] def rowBase (d : ℕ) : ℕ := Nat.pow (12 * Nat.pow (d + 1) 3) (d + 1)

private structure Growth (d k : ℕ) (p : ℝ[X]) : Prop where
  degree : p.natDegree ≤ k
  coeff : ∀ b, |p.coeff b| ≤ (d+1 : ℝ)^k
  value : ∀ x ∈ Set.Icc (0 : ℝ) d, |p.eval x| ≤ (d+1 : ℝ)^k

private theorem Growth.one (d : ℕ) : Growth d 0 1 := by
  refine ⟨by simp, fun b ↦ ?_, by simp⟩
  simp only [coeff_one, pow_zero]
  split <;> simp

private theorem Growth.factor {d k : ℕ} {p : ℝ[X]} (h : Growth d k p)
    (a : Fin (d+1)) : Growth d (k+1) (p * (X - C (a.val : ℝ))) := by
  have ha : (a.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  refine ⟨natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; exact Nat.add_le_add_right h.degree _),
    fun b ↦ ?_, fun x hx ↦ ?_⟩
  · have hX : |(p * X).coeff b| ≤ (d+1 : ℝ)^k := by
      cases b with
      | zero => rw [coeff_mul_X_zero, abs_zero]; positivity
      | succ b => rw [coeff_mul_X]; exact h.coeff b
    rw [mul_sub, coeff_sub, coeff_mul_C, pow_succ, mul_add, mul_one, add_comm (_ * _)]
    refine (abs_sub _ _).trans (add_le_add hX ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.val)]
    exact mul_le_mul (h.coeff b) ha (by positivity) (by positivity)
  · rw [eval_mul, eval_sub, eval_X, eval_C, abs_mul, pow_succ]
    apply mul_le_mul (h.value x hx) _ (abs_nonneg _) (by positivity)
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, Nat.cast_nonneg (α := ℝ) a.val]⟩

private theorem Growth.nodes {d k : ℕ} {p : ℝ[X]} (h : Growth d k p)
    (s : Finset (Fin (d+1))) :
    Growth d (k+s.card) (p * ∏ a ∈ s, (X - C (a.val : ℝ))) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, ← Nat.add_assoc, Finset.prod_insert ha,
      mul_comm (X - _), ← mul_assoc]
    exact ih.factor a

private theorem growth_row {d n : ℕ} (hn : 0 < n) (i : Fin (d+1)) :
    Growth d ((d+1)*n-1) ((rowPoly n i).map (algebraMap ℤ ℝ)) := by
  have hpow (k : ℕ) :
      Growth d ((d+1)*k) ((∏ a : Fin (d+1), (X - C (a.val : ℝ))) ^ k) := by
    induction k with
    | zero => simpa using Growth.one d
    | succ k ih =>
      rw [Nat.mul_succ, pow_succ]
      simpa using ih.nodes Finset.univ
  have hsize : (d+1)*n-1 = (d+1)*(n-1)+d := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : d+1 ≤ (d+1)*n := Nat.le_mul_of_pos_right _ hn
    omega
  rw [hsize]
  simpa [rowPoly, nodeProduct, omitted, Polynomial.map_prod, Finset.card_erase_of_mem]
    using (hpow (n-1)).nodes (Finset.univ.erase i)

private theorem eval_entry {d n : ℕ} (hn : 0 < n) (i j : Fin (d+1)) :
    ((rowPoly n i).map (algebraMap ℤ ℝ)).sumIDeriv.eval (j.val : ℝ) =
      ((n-1)! : ℝ) * entry n i j := by
  rw [sumIDeriv_map, eval_natCast_map, entry_spec hn]
  simp

private theorem Growth.derivatives {d N : ℕ} {p : ℝ[X]} (hN : 0 < N)
    (h : Growth d (N-1) p) :
    |p.sumIDeriv.eval 0| ≤ (N ! : ℝ) * (d+1 : ℝ)^N := by
  rw [sumIDeriv_apply_of_lt (n := N) (h.degree.trans_lt (by omega)), eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ Finset.range N, ((N-1)! : ℝ) * (d+1 : ℝ)^N := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
        nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hb' : b ≤ N-1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hb)
      exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hb'))
        ((h.coeff b).trans (pow_le_pow_right₀ (by simp) (Nat.sub_le _ _)))
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
        Nat.mul_factorial_pred hN.ne']

private theorem exp_nat_le (n : ℕ) : Real.exp n ≤ (3 : ℝ)^n := by
  rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

private theorem factorial_product_bound (r n : ℕ) :
    ((r*n)! : ℝ) ≤ (3 * (r : ℝ))^(r*n) * (n ! : ℝ)^r := by
  have h : (n : ℝ)^n ≤ 3^n * (n ! : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)).mp
      ((Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n).trans (exp_nat_le n))
  calc
    _ ≤ (((r*n : ℕ) : ℝ))^(r*n) := by exact_mod_cast Nat.factorial_le_pow (r*n)
    _ = (r : ℝ)^(r*n) * ((n : ℝ)^n)^r := by
      rw [Nat.cast_mul, mul_pow, ← pow_mul, Nat.mul_comm n r]
    _ ≤ (r : ℝ)^(r*n) * (3^n * (n ! : ℝ))^r := by gcongr
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm n r, mul_pow, ← mul_assoc, mul_comm (_ ^ _)]

private theorem scale_bound (d n : ℕ) :
    (n : ℝ) * (6 * (d+1 : ℝ)^3)^((d+1)*n) ≤ (rowBase d : ℝ)^n := by
  have hn : (n : ℝ) ≤ (2 : ℝ)^((d+1)*n) := by
    exact_mod_cast Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left n (Nat.succ_pos d)))
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  simp only [rowBase, Nat.pow_eq]
  push_cast
  rw [← mul_pow, ← pow_mul, ← mul_assoc]
  norm_num

theorem entry_bound {d n : ℕ} (hn : 0 < n) (i : Fin (d+1)) :
    |(entry n i 0 : ℝ)| ≤ (rowBase d : ℝ)^n * (n ! : ℝ)^d := by
  let N := (d+1)*n
  have hN : 0 < N := by unfold N; positivity
  have hval := Growth.derivatives hN (growth_row hn i)
  have hz := eval_entry hn i 0
  simp only [Fin.val_zero, Nat.cast_zero] at hz
  rw [hz, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hval
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr n.factorial_pos : (0 : ℝ) < _)
  calc
    _ = (n : ℝ) * (((n-1)! : ℝ) * |(entry n i 0 : ℝ)|) := by
      rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred hn.ne']
    _ ≤ (n : ℝ) * ((N ! : ℝ) * (d+1 : ℝ)^N) := by gcongr
    _ ≤ (n : ℝ) * (((3 * (d+1 : ℝ))^N * (n ! : ℝ)^(d+1)) * (d+1 : ℝ)^N) := by
      have h := factorial_product_bound (d+1) n
      rw [Nat.cast_add_one] at h
      gcongr
    _ = (n : ℝ) * (3 * (d+1 : ℝ)^2)^N * (n ! : ℝ)^(d+1) := by
      simp only [sq, mul_pow]
      ring
    _ ≤ (n : ℝ) * (6 * (d+1 : ℝ)^3)^N * (n ! : ℝ)^(d+1) := by
      gcongr <;> norm_num
    _ ≤ (rowBase d : ℝ)^n * (n ! : ℝ)^(d+1) :=
      mul_le_mul_of_nonneg_right (scale_bound d n) (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem weighted_deriv (p : ℝ[X]) (s x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (s-t) * p.sumIDeriv.eval t)
      (-(Real.exp (s-x) * p.eval x)) x := by
  have h := ((hasDerivAt_id' x).const_sub s).exp.mul (p.sumIDeriv.hasDerivAt x)
  convert h using 1
  have he := congrArg (eval x) (sumIDeriv_eq_self_add p)
  rw [eval_add] at he
  rw [he]
  ring

private theorem weighted_difference {d N : ℕ} {p : ℝ[X]} (hp : Growth d (N-1) p)
    (j : Fin (d+1)) :
    |p.sumIDeriv.eval 0 * Real.exp 1 ^ j.val - p.sumIDeriv.eval (j.val : ℝ)| ≤
      3^d * (d+1 : ℝ)^N * (d+1 : ℝ) := by
  have hj : (j.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hb (x : ℝ) (hx : x ∈ Set.Ico 0 (j.val : ℝ)) :
      ‖-(Real.exp (j.val - x) * p.eval x)‖ ≤ 3^d * (d+1 : ℝ)^N := by
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      ((Real.exp_le_exp.mpr ((sub_le_self _ hx.1).trans hj)).trans (exp_nat_le d))
      ((hp.value _ ⟨hx.1, hx.2.le.trans hj⟩).trans
        (pow_le_pow_right₀ (by simp) (Nat.sub_le _ _))) (abs_nonneg _) (by positivity)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (weighted_deriv p j.val x).hasDerivWithinAt) hb j.val
    (Set.right_mem_Icc.mpr (Nat.cast_nonneg _))
  rw [Real.norm_eq_abs, sub_self, Real.exp_zero, one_mul, sub_zero, abs_sub_comm,
    mul_comm (Real.exp _)] at h
  rw [← Real.exp_natCast_mul, mul_one]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem error_bound {d n : ℕ} (hn : 0 < n) (i j : Fin (d+1)) :
    |(entry n i 0 : ℝ) * Real.exp 1 ^ j.val - entry n i j| ≤
      (rowBase d : ℝ)^n / (2 * (d+1 : ℝ) * (n ! : ℝ)) := by
  let N := (d+1)*n
  have hN : 0 < N := by unfold N; positivity
  have hd : d ≤ N := Nat.le_succ d |>.trans (Nat.le_mul_of_pos_right _ hn)
  have h := weighted_difference (N := N) (growth_row hn i) j
  have hz := eval_entry hn i 0
  simp only [Fin.val_zero, Nat.cast_zero] at hz
  rw [hz, eval_entry hn, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h
  rw [le_div_iff₀' (by positivity)]
  calc
    _ = (n : ℝ) * (2 * (d+1 : ℝ)) * (((n-1)! : ℝ) *
        |(entry n i 0 : ℝ) * Real.exp 1 ^ j.val - entry n i j|) := by
      rw [← Nat.mul_factorial_pred hn.ne', Nat.cast_mul]
      ring
    _ ≤ (n : ℝ) * (2 * (d+1 : ℝ)) * (3^d * (d+1 : ℝ)^N * (d+1 : ℝ)) := by gcongr
    _ = (n : ℝ) * (2 * (d+1 : ℝ)^2 * 3^d * (d+1 : ℝ)^N) := by ring
    _ ≤ (n : ℝ) * ((2 * (d+1 : ℝ)^2)^N * 3^N * (d+1 : ℝ)^N) := by
      have ht : 1 ≤ 2 * (d+1 : ℝ)^2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hh := le_self_pow₀ ht hN.ne'
      gcongr
      norm_num
    _ = (n : ℝ) * (6 * (d+1 : ℝ)^3)^N := by
      rw [← mul_pow, ← mul_pow]
      congr 2
      ring
    _ ≤ _ := scale_bound d n

end EffectiveEM.Hermite
