import EffectiveEM.Cascade.CascadeHeight
import EffectiveEM.Mahler.MahlerProduct
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-! Integral truncation of `T^b / f(T)^a`, with a uniform real tail bound. -/

namespace EffectiveEM.Cascade

open EffectiveEM.Mahler

noncomputable section

open Polynomial Finset
open scoped BigOperators

private abbrev evalInt (t : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) t

@[simp] private theorem evalInt_X (t : ℝ) : evalInt t X = t := eval₂_X _ _

@[simp] private theorem evalInt_C (t : ℝ) (a : ℤ) : evalInt t (C a) = (a : ℝ) := eval₂_C _ _

private def dropPrefix : ℕ → ℤ[X] → ℤ[X]
  | 0, p => p
  | n + 1, p => dropPrefix n p.divX

private theorem evalInt_prefix (p : ℤ[X]) (t : ℝ) (W : ℕ) :
    evalInt t p - ∑ j ∈ range W, (p.coeff j : ℝ) * t ^ j =
      t ^ W * evalInt t (dropPrefix W p) := by
  induction W generalizing p with
  | zero => simp [dropPrefix]
  | succ W ih =>
    have h := congrArg (evalInt t) (X_mul_divX_add p)
    simp only [map_add, map_mul, evalInt_X, evalInt_C] at h
    rw [sum_range_succ', pow_succ', dropPrefix]
    have hsum : (∑ j ∈ range W, (p.coeff (j + 1) : ℝ) * t ^ (j + 1)) =
        t * ∑ j ∈ range W, ((p.divX).coeff j : ℝ) * t ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [coeff_divX, pow_succ]
      ring
    rw [hsum, pow_zero, mul_one]
    linear_combination t * ih p.divX - h

private def preProduct (W : ℕ) : ℤ[X] := mahlerPartialProduct X W

private theorem preProduct_coeff_zero (W : ℕ) : (preProduct W).coeff 0 = 1 := by
  change constantCoeff (preProduct W) = 1
  simp [preProduct, mahlerPartialProduct, map_prod, map_sub, map_pow,
    zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]

private theorem preProduct_eval (W : ℕ) (t : ℝ) :
    evalInt t (preProduct W) = mahlerPartialProduct t W := by
  simp [preProduct, mahlerPartialProduct, map_prod, map_sub, map_pow]

private theorem preProduct_approx (W : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    |mahlerF t - evalInt t (preProduct W)| ≤ 2 * t ^ W := by
  have ht1 : t ≤ 1 := by linarith
  have hpow : t ^ (2 ^ W : ℕ) ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht ht1 (Nat.one_le_pow' W 1)
  have hsmall := mahlerF_near_one (pow_nonneg ht _) (show t ^ (2 ^ W : ℕ) ≤ 1/2 by linarith)
  have hprod0 : 0 ≤ mahlerPartialProduct t W :=
    prod_nonneg fun j _ => sub_nonneg.mpr (pow_le_one₀ ht ht1)
  have hprod1 : mahlerPartialProduct t W ≤ 1 :=
    prod_le_one₀ (fun j _ => sub_nonneg.mpr (pow_le_one₀ ht ht1))
      (fun j _ => sub_le_self _ (pow_nonneg ht _))
  have hden : 0 < 1 - t ^ (2 ^ W : ℕ) := by linarith
  have htwo : t ^ (2 ^ W : ℕ) / (1 - t ^ (2 ^ W : ℕ)) ≤ 2 * t ^ (2 ^ W : ℕ) := by
    rw [div_le_iff₀ hden, mul_assoc, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
    exact le_mul_of_one_le_right (pow_nonneg ht _) (by linarith)
  rw [preProduct_eval, mahlerF_iterate t (by simpa [Real.norm_eq_abs, abs_of_nonneg ht] using
    (show t < 1 by linarith)) W, ← mul_sub_one, abs_mul,
    abs_of_nonneg hprod0, abs_of_nonpos (sub_nonpos.mpr hsmall.2.1), neg_sub]
  calc
    _ ≤ 1 * (1 - mahlerF (t ^ (2 ^ W : ℕ))) := mul_le_mul_of_nonneg_right hprod1
      (sub_nonneg.mpr hsmall.2.1)
    _ ≤ 2 * t ^ (2 ^ W : ℕ) := by simpa only [one_mul] using hsmall.2.2.trans htwo
    _ ≤ 2 * t ^ W := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht ht1 (Nat.lt_two_pow_self (n := W)).le) (by norm_num)

private def inversePoly (W : ℕ) : ℤ[X] := ∑ j ∈ range W, (1 - preProduct W) ^ j

private theorem inversePoly_approx (W : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    let K := unitEvalBound ((1 - preProduct W).divX)
    let A := unitEvalBound (inversePoly W)
    |(mahlerF t)⁻¹ - evalInt t (inversePoly W)| ≤ 3 * (K ^ W + 2 * A) * t ^ W := by
  let K := unitEvalBound ((1 - preProduct W).divX)
  let A := unitEvalBound (inversePoly W)
  let F := evalInt t (preProduct W)
  let J := evalInt t (inversePoly W)
  let f := mahlerF t
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hJ : |J| ≤ A := abs_eval₂_le_unitEvalBound _ ht1
  have hf : (0 : ℝ) < f := (mahlerF_near_one ht (by linarith)).1
  have hf₃ : f⁻¹ ≤ 3 := by
    have h := mahlerF_lower (show ‖t‖ ≤ 1/2 by simpa [Real.norm_eq_abs, abs_of_nonneg ht] using
      (show t ≤ 1/2 by linarith))
    rw [Real.norm_eq_abs, abs_of_pos hf] at h
    rw [inv_eq_one_div, div_le_iff₀ hf]
    linarith
  have hlin : |1 - F| ≤ t * K := by
    have h := congrArg (evalInt t) (X_mul_divX_add (1 - preProduct W))
    simp only [map_mul, map_sub, map_one, coeff_sub, AddMonoidAlgebra.coeff_one_zero,
      preProduct_coeff_zero, sub_self, map_zero, add_zero, evalInt_X] at h
    change t * evalInt t (1 - preProduct W).divX = 1 - F at h
    rw [← h, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (abs_eval₂_le_unitEvalBound _ ht1) ht
  have hgeom : J * F = 1 - (1 - F) ^ W := by
    have h := geom_sum_mul_neg (1 - F) W
    rw [sub_sub_cancel] at h
    simpa only [J, F, inversePoly, map_sum, map_pow, map_sub, map_one] using h
  have hdiff : |f * J - 1| ≤ (K ^ W + 2 * A) * t ^ W := by
    have he : f * J - 1 = -(1 - F) ^ W + (f - F) * J := by linear_combination hgeom
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_pow, abs_mul, add_mul]
    exact add_le_add (by
      simpa only [mul_pow, mul_comm (t ^ W)] using pow_le_pow_left₀ (abs_nonneg _) hlin W)
      (by
        calc
          |f - F| * |J| ≤ (2 * t ^ W) * A :=
            mul_le_mul (preProduct_approx W ht ht') hJ (abs_nonneg _) (by positivity)
          _ = _ := by ring)
  change |f⁻¹ - J| ≤ 3 * (K ^ W + 2 * A) * t ^ W
  have eq : f⁻¹ - J = -(f * J - 1) * f⁻¹ := by
    field_simp
    ring
  rw [eq, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hf.le)]
  calc
    _ ≤ ((K ^ W + 2 * A) * t ^ W) * 3 :=
      mul_le_mul hdiff hf₃ (inv_nonneg.mpr hf.le) (by
        exact mul_nonneg (add_nonneg (pow_nonneg (unitEvalBound_nonneg _) _)
          (mul_nonneg (by norm_num) (unitEvalBound_nonneg _))) (pow_nonneg ht _))
    _ = _ := by ring

private def invTerm (W a b : ℕ) : ℤ[X] := inversePoly W ^ a * X ^ b

/-- The fixed integral coefficients of the inverse Mahler series times a monomial. -/
def truncatedInvCoeff (W a b j : ℕ) : ℤ := (invTerm W a b).coeff j

private theorem truncatedInvCoeff_bound (W a b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 →
      |(mahlerF t)⁻¹ ^ a * t ^ b - ∑ j ∈ range W, (truncatedInvCoeff W a b j : ℝ) * t ^ j| ≤
        K * t ^ W := by
  let K := unitEvalBound ((1 - preProduct W).divX)
  let A := unitEvalBound (inversePoly W)
  let M := 3 * (K ^ W + 2 * A)
  let P := invTerm W a b
  let U := M * a * max 3 A ^ (a - 1)
  let V := unitEvalBound (dropPrefix W P)
  have hU : 0 ≤ U := by
    have := unitEvalBound_nonneg ((1 - preProduct W).divX)
    have := unitEvalBound_nonneg (inversePoly W)
    dsimp [U, M, K, A]
    positivity
  refine ⟨U + V, add_nonneg hU (unitEvalBound_nonneg _), fun t ht ht' => ?_⟩
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hf : (0 : ℝ) < mahlerF t := (mahlerF_near_one ht (by linarith)).1
  have hf₃ : |(mahlerF t)⁻¹| ≤ 3 := by
    have h := mahlerF_lower (show ‖t‖ ≤ 1/2 by simpa [Real.norm_eq_abs, abs_of_nonneg ht] using
      (show t ≤ 1/2 by linarith))
    rw [Real.norm_eq_abs, abs_of_pos hf] at h
    rw [abs_of_pos (inv_pos.mpr hf), inv_eq_one_div, div_le_iff₀ hf]
    linarith
  have hp : |(mahlerF t)⁻¹ ^ a * t ^ b - evalInt t P| ≤ U * t ^ W := by
    change |(mahlerF t)⁻¹ ^ a * t ^ b - evalInt t (inversePoly W ^ a * X ^ b)| ≤ _
    rw [map_mul, map_pow, map_pow, evalInt_X, ← sub_mul, abs_mul,
      abs_pow, abs_of_nonneg ht]
    apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht (by linarith))).trans
    refine (abs_pow_sub_pow_le (a := (mahlerF t)⁻¹) (b := evalInt t (inversePoly W)) (n := a)).trans ?_
    have hm : |(mahlerF t)⁻¹ - evalInt t (inversePoly W)| ≤ M * t ^ W :=
      inversePoly_approx W ht ht'
    have hmax : max |(mahlerF t)⁻¹| |evalInt t (inversePoly W)| ≤ max 3 A :=
      max_le_max hf₃ (abs_eval₂_le_unitEvalBound _ ht1)
    calc
      _ ≤ M * t ^ W * a * max 3 A ^ (a - 1) := by
        have hM : 0 ≤ M := by
          exact mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (unitEvalBound_nonneg _) _)
            (mul_nonneg (by norm_num) (unitEvalBound_nonneg _)))
        gcongr
      _ = _ := by unfold U; ring
  have hv : |evalInt t P - ∑ j ∈ range W, (truncatedInvCoeff W a b j : ℝ) * t ^ j| ≤ V * t ^ W := by
    change |evalInt t P - ∑ j ∈ range W, (P.coeff j : ℝ) * t ^ j| ≤ _
    rw [evalInt_prefix, abs_mul, abs_of_nonneg (pow_nonneg ht _), mul_comm V]
    exact mul_le_mul_of_nonneg_left (abs_eval₂_le_unitEvalBound _ ht1) (pow_nonneg ht _)
  rw [← sub_add_sub_cancel ((mahlerF t)⁻¹ ^ a * t ^ b) (evalInt t P), add_mul]
  exact (abs_add_le _ _).trans (add_le_add hp hv)

/-- One tail bound works for every inverse-series truncation in the finite cascade. -/
theorem truncatedInvCoeff_uniform (D W : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a b : Fin (D + 1)) (t : ℝ), 0 ≤ t → t ≤ 1 / 4 →
      |(mahlerF t)⁻¹ ^ a.val * t ^ b.val -
        ∑ j : Fin W, (truncatedInvCoeff W a.val b.val j.val : ℝ) * t ^ j.val| ≤ K * t ^ W := by
  classical
  have h (i : Fin (D + 1) × Fin (D + 1)) := truncatedInvCoeff_bound W i.1.val i.2.val
  choose f hf0 hf using h
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 M, le_max_left _ _, fun a b t ht ht' => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (truncatedInvCoeff W a.val b.val j : ℝ) * t ^ j)]
  exact (hf (a, b) t ht ht').trans (mul_le_mul_of_nonneg_right
    ((hM (Set.mem_range_self (a, b))).trans (le_max_right _ _)) (pow_nonneg ht _))

end

end EffectiveEM.Cascade
