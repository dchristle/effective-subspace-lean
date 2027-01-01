import EffectiveEM.Mahler.IntegerFactorHeight
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import EffectiveEM.Mahler.BoundedAuxiliary
import EffectiveEM.Mahler.MahlerBounds
import EffectiveEM.Mahler.MahlerAuxiliarySpecialization
import EffectiveEM.Mahler.MahlerDyadicProduct
import EffectiveEM.Mahler.MahlerFactorAggregation
import EffectiveEM.Mahler.MahlerSeriesEvaluation

/-!
# Quantitative elimination for the Mahler measure bound

The Sylvester estimate retains the contribution of a single small evaluation
in each determinant term. The coefficient estimate controls integer factors
uniformly in the degree and height of the original polynomial.
-/

namespace EffectiveEM.Mahler

open EffectiveEM.Cascade

open scoped BigOperators Polynomial Polynomial.Bivariate Nat
open Polynomial

private lemma abs_det_le_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : ι → ℝ) (h : ∀ i j, |M i j| ≤ b i) :
    |M.det| ≤ (Fintype.card (Equiv.Perm ι) : ℝ) * ∏ i, b i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, b i := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      have hσ : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [hσ, one_mul]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i (σ i))
    _ = _ := by simp [nsmul_eq_mul]

private lemma sylvester_entry_abs_le {P Q : ℝ[X]} {m n : ℕ}
    (hP : ∀ i, |P.coeff i| ≤ 1) (hQ : ∀ i, |Q.coeff i| ≤ 1)
    (i j : Fin (m + n)) : |P.sylvester Q m n i j| ≤ 1 := by
  induction j using Fin.addCases with
  | left j =>
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hQ]
  | right j =>
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hP]

private lemma sylvester_col_eval_left {P Q : ℝ[X]} {m n : ℕ} (hQ : Q.natDegree ≤ n)
    (x : ℝ) (j : Fin m) :
    (∑ i : Fin (m + n), x ^ (i : ℕ) * P.sylvester Q m n i (j.castAdd n)) =
      Q.eval x * x ^ (j : ℕ) := by
  have hc (i : Fin (m + n)) : P.sylvester Q m n i (j.castAdd n) =
      (Q * X ^ (j : ℕ)).coeff i := by
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, coeff_mul_X_pow', Set.mem_Icc]
    rw [ite_and]
    split_ifs with h₁ h₂
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rfl
  have hdeg : (Q * X ^ (j : ℕ)).natDegree < m + n := by
    have := natDegree_mul_le (p := Q) (q := X ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega
  calc
    _ = ∑ i : Fin (m + n), (Q * X ^ (j : ℕ)).coeff i * x ^ (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hc, mul_comm]
    _ = ∑ i ∈ Finset.range (m + n), (Q * X ^ (j : ℕ)).coeff i * x ^ i :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (Q * X ^ (j : ℕ)).coeff i * x ^ i) (m + n)
    _ = _ := by rw [← eval_eq_sum_range' hdeg, eval_mul, eval_pow, eval_X]

private lemma sylvester_col_eval_right {P Q : ℝ[X]} {m n : ℕ} (hP : P.natDegree ≤ m)
    (x : ℝ) (j : Fin n) :
    (∑ i : Fin (m + n), x ^ (i : ℕ) * P.sylvester Q m n i (j.natAdd m)) =
      P.eval x * x ^ (j : ℕ) := by
  have hc (i : Fin (m + n)) : P.sylvester Q m n i (j.natAdd m) =
      (P * X ^ (j : ℕ)).coeff i := by
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, coeff_mul_X_pow', Set.mem_Icc]
    rw [ite_and]
    split_ifs with h₁ h₂
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rfl
  have hdeg : (P * X ^ (j : ℕ)).natDegree < m + n := by
    have := natDegree_mul_le (p := P) (q := X ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega
  calc
    _ = ∑ i : Fin (m + n), (P * X ^ (j : ℕ)).coeff i * x ^ (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hc, mul_comm]
    _ = ∑ i ∈ Finset.range (m + n), (P * X ^ (j : ℕ)).coeff i * x ^ i :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (P * X ^ (j : ℕ)).coeff i * x ^ i) (m + n)
    _ = _ := by rw [← eval_eq_sum_range' hdeg, eval_mul, eval_pow, eval_X]

private lemma abs_resultant_le_of_unit_height (P Q : ℝ[X]) {m n : ℕ}
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) (hsize : 0 < m + n)
    (hP : ∀ i, |P.coeff i| ≤ 1) (hQ : ∀ i, |Q.coeff i| ≤ 1)
    {x : ℝ} (hx : |x| ≤ 1) :
    |P.resultant Q m n| ≤ (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) *
      (|P.eval x| + |Q.eval x|) := by
  classical
  let M := P.sylvester Q m n
  let i₀ : Fin (m + n) := ⟨0, hsize⟩
  let R : Fin (m + n) → ℝ := ∑ i : Fin (m + n), x ^ (i : ℕ) • M i
  have hd : (M.updateRow i₀ R).det = M.det := by
    rw [show R = ∑ i : Fin (m + n), x ^ (i : ℕ) • M i from rfl, Matrix.det_updateRow_sum]
    simp [i₀]
  let E := |P.eval x| + |Q.eval x|
  have hR (j : Fin (m + n)) : |R j| ≤ E := by
    have hpow (a : ℕ) : |x ^ a| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
    simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    induction j using Fin.addCases with
    | left j =>
      rw [sylvester_col_eval_left hn, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hpow _)).trans (le_add_of_nonneg_left (abs_nonneg _))
    | right j =>
      rw [sylvester_col_eval_right hm, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hpow _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  let b : Fin (m + n) → ℝ := fun i => if i = i₀ then E else 1
  have hb (i j : Fin (m + n)) : |M.updateRow i₀ R i j| ≤ b i := by
    rw [Matrix.updateRow_apply]
    by_cases hi : i = i₀
    · simpa [b, hi] using hR j
    · simpa [b, hi] using sylvester_entry_abs_le hP hQ i j
  have hp : ∏ i, b i = E := by simp [b, Finset.prod_ite_eq']
  change |M.det| ≤ _ * E
  rw [← hd, ← hp]
  exact abs_det_le_of_rows _ b hb

/-- If the integral Sylvester determinant is nonzero, at least one normalized
evaluation is large enough to account for that determinant. -/
theorem one_le_sylvester_bound (P Q : ℤ[X]) {m n : ℕ}
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) (hsize : 0 < m + n)
    (hres : P.resultant Q m n ≠ 0) {U V x : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hP : ∀ i, |(P.coeff i : ℝ)| ≤ U) (hQ : ∀ i, |(Q.coeff i : ℝ)| ≤ V)
    (hx : |x| ≤ 1) :
    1 ≤ (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) *
      (U ^ n * V ^ m) *
      (|P.eval₂ (Int.castRingHom ℝ) x| / U + |Q.eval₂ (Int.castRingHom ℝ) x| / V) := by
  let P₀ := P.map (Int.castRingHom ℝ)
  let Q₀ := Q.map (Int.castRingHom ℝ)
  let P₁ := C U⁻¹ * P₀
  let Q₁ := C V⁻¹ * Q₀
  have hm₁ : P₁.natDegree ≤ m := by
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hm)
  have hn₁ : Q₁.natDegree ≤ n := by
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hn)
  have hP₁ (i : ℕ) : |P₁.coeff i| ≤ 1 := by
    simp only [P₁, P₀, coeff_C_mul, coeff_map, Int.coe_castRingHom, inv_mul_eq_div,
      abs_div, abs_of_pos hU]
    exact (div_le_one hU).mpr (hP i)
  have hQ₁ (i : ℕ) : |Q₁.coeff i| ≤ 1 := by
    simp only [Q₁, Q₀, coeff_C_mul, coeff_map, Int.coe_castRingHom, inv_mul_eq_div,
      abs_div, abs_of_pos hV]
    exact (div_le_one hV).mpr (hQ i)
  have hr : P₁.resultant Q₁ m n = U⁻¹ ^ n * V⁻¹ ^ m * (P.resultant Q m n : ℝ) := by
    simp only [P₁, Q₁, resultant_C_mul_left, resultant_C_mul_right, mul_assoc, P₀, Q₀,
      resultant_map_map, Int.coe_castRingHom]
    ring
  have h₁ := abs_resultant_le_of_unit_height P₁ Q₁ hm₁ hn₁ hsize hP₁ hQ₁ hx
  rw [hr, abs_mul, abs_mul, abs_pow, abs_pow, abs_inv, abs_inv, abs_of_pos hU, abs_of_pos hV] at h₁
  simp only [P₁, P₀, Q₁, Q₀, eval_mul, eval_C, eval_map, inv_mul_eq_div,
    abs_div, abs_of_pos hU, abs_of_pos hV] at h₁
  have hscale : 0 < U ^ n * V ^ m := by positivity
  rw [inv_pow, inv_pow, ← mul_inv, inv_mul_eq_div, div_le_iff₀ hscale] at h₁
  have hnonzero : (1 : ℤ) ≤ |P.resultant Q m n| := Int.one_le_abs hres
  have hcast : (1 : ℝ) ≤ |(P.resultant Q m n : ℝ)| := by exact_mod_cast hnonzero
  convert hcast.trans h₁ using 1
  ring

private theorem resultant_ne_zero_of_rat_coprime {P Q : ℤ[X]}
    (h : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))) :
    P.resultant Q P.natDegree Q.natDegree ≠ 0 := by
  have he := resultant_ne_zero _ _ h
  rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_map_eq_of_injective Int.cast_injective,
    resultant_map_map] at he
  exact fun h0 => he (by rw [h0, map_zero])

private theorem coprime_one_of_pair {P Q₁ Q₂ : ℤ[X]} (hP : Irreducible P)
    (hPdeg : 0 < P.natDegree)
    (hQ : IsCoprime (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ))) :
    IsCoprime (P.map (Int.castRingHom ℚ)) (Q₁.map (Int.castRingHom ℚ)) ∨
    IsCoprime (P.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ)) := by
  have hIr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hP.isPrimitive hPdeg.ne')).mp hP
  rw [hIr.coprime_iff_not_dvd, hIr.coprime_iff_not_dvd]
  exact not_and_or.mp fun h => hIr.not_isUnit (hQ.isUnit_of_dvd' h.1 h.2)

/-- Common threshold and height bound for the dyadic auxiliary pair. -/
def mahlerPairBound (d : ℕ) : ℕ :=
  let L := 2 * d + 1
  let H := mahlerAuxHeight d
  let J := companionHeight L H
  4 + J + companionResultantHeight L J + (3 * L + 1) * J +
    contactBound L H ((d + 1) * (L + L) + 1)

theorem four_le_mahlerPairBound (d : ℕ) : 4 ≤ mahlerPairBound d := by
  dsimp only [mahlerPairBound]
  omega

/-- Scale controlling the normalized Sylvester determinant. -/
def mahlerScale (d : ℕ) : ℕ :=
  mahlerPairBound d + 2 * (3 * d + 1)! * Nat.pow (mahlerPairBound d) d

theorem one_le_mahlerScale (d : ℕ) : 1 ≤ mahlerScale d :=
  (show 1 ≤ 4 by decide).trans ((four_le_mahlerPairBound d).trans (Nat.le_add_right ..))

/-- Multiplicative constant for the Mahler product, including the factor-height loss. -/
def mahlerC (d : ℕ) : ℕ := Nat.pow (mahlerScale d) 2 * (Nat.pow 2 d * (d + 1))

theorem one_le_mahlerC (d : ℕ) : 1 ≤ mahlerC d := by
  have hs : 0 < mahlerScale d := one_le_mahlerScale d
  exact Nat.one_le_iff_ne_zero.mpr (by simp only [mahlerC, Nat.pow_eq]; positivity)

/-- Quadratic exponent for the Mahler product at positive degree. -/
def mahlerExp (d : ℕ) : ℕ := 18 * Nat.pow d 2 + 8 * d

theorem one_le_mahlerExp {d : ℕ} (hd : 1 ≤ d) : 1 ≤ mahlerExp d := by
  unfold mahlerExp
  omega

/-- Dyadic auxiliary pairs with bounded coefficients, separated evaluations,
and coprimality over the rational field. -/
structure MahlerApproximants (d : ℕ) where
  degree : ℕ
  heightExponent : ℕ
  start : ℕ
  heightConstant : ℝ
  degree_pos : 0 < degree
  heightConstant_ge : 1 ≤ heightConstant
  pair : ∀ B : ℕ, 2 ≤ B → ∀ k : ℕ, start ≤ k →
    ∃ Q : Fin 2 → ℤ[X],
      IsCoprime ((Q 0).map (Int.castRingHom ℚ)) ((Q 1).map (Int.castRingHom ℚ)) ∧
      ∀ i : Fin 2, (Q i).natDegree = degree ∧
        (∀ j, |((Q i).coeff j : ℝ)| ≤ heightConstant *
          (dyadicQ B k : ℝ) ^ ((i.val + 1) * heightExponent)) ∧
        |(Q i).eval₂ (Int.castRingHom ℝ) (xi B)| ≤
          (heightConstant * (dyadicQ B k : ℝ) ^ ((i.val + 1) * heightExponent)) /
          (dyadicQ B k : ℝ) ^ ((i.val + 1) * heightExponent * d + 1)

/-- Uniform dyadic auxiliary pairs with enhanced contact in the second variable. -/
private structure BoundedMahlerApproximants (d : ℕ) where
  degree : ℕ
  heightExponent : ℕ
  degree_pos : 0 < degree
  degree_le : degree ≤ 2 * d + 1
  degree_le_height : degree ≤ heightExponent
  height_le : heightExponent ≤ 4 * d + 2
  pair : ∀ B : ℕ, 2 ≤ B → ∀ k : ℕ, mahlerPairBound d < dyadicQ B k →
    ∃ Q : Fin 2 → ℤ[X],
      IsCoprime ((Q 0).map (Int.castRingHom ℚ)) ((Q 1).map (Int.castRingHom ℚ)) ∧
      ∀ i : Fin 2, (Q i).natDegree = degree ∧
        (∀ j, |((Q i).coeff j : ℝ)| ≤ (mahlerPairBound d : ℝ) *
          (dyadicQ B k : ℝ) ^ ((i.val + 1) * heightExponent)) ∧
        |(Q i).eval₂ (Int.castRingHom ℝ) (xi B)| ≤
          ((mahlerPairBound d : ℝ) * (dyadicQ B k : ℝ) ^ ((i.val + 1) * heightExponent)) /
          (dyadicQ B k : ℝ) ^ ((i.val + 1) * heightExponent * d + degree)

set_option maxHeartbeats 900000 in
private theorem mahler_irreducible_lower_bound {d : ℕ} (A : BoundedMahlerApproximants d) :
    ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], Irreducible P →
      0 < P.natDegree → P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
      ((mahlerScale d : ℝ) ^ 2 * (B : ℝ) * H) ^ (-(((18 * d + 8) * P.natDegree : ℕ) : ℤ)) ≤
        |P.eval₂ (Int.castRingHom ℝ) (xi B)| := by
  let m := A.degree
  let s := A.heightExponent
  let F : ℝ := ((3 * d + 1)! : ℕ)
  let E : ℝ := mahlerPairBound d
  let C : ℝ := mahlerScale d
  have hm : 0 < m := A.degree_pos
  have hmd : m ≤ 2 * d + 1 := A.degree_le
  have hsd : s ≤ 4 * d + 2 := A.height_le
  have hE : 1 ≤ E := by dsimp [E]; exact_mod_cast (show 1 ≤ 4 by decide).trans (four_le_mahlerPairBound d)
  have hEC : E ≤ C := Nat.cast_le.mpr (Nat.le_add_right ..)
  have hC := hE.trans hEC
  have hCbig : 2 * F * E ^ d ≤ C := by
    dsimp only [F, E, C, mahlerScale, Nat.pow_eq]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_add_of_nonneg_left (by positivity)
  intro B hB H hH P hP hp hd hPH
  let Z := C * (B : ℝ) * H
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hZB : (B : ℝ) ≤ Z :=
    (le_mul_of_one_le_left (by positivity) hC).trans (le_mul_of_one_le_right (by positivity) hH)
  have hZ1 := hBr.trans hZB
  have hZC : C ≤ Z :=
    (le_mul_of_one_le_right (by positivity) hBr).trans (le_mul_of_one_le_right (by positivity) hH)
  have hZH : H ≤ Z :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC hBr)
  obtain ⟨k, _, hq, hqu⟩ := exists_dyadicQ_between hB hZB
  let q : ℝ := dyadicQ B k
  have hq1 : 1 ≤ q := hZ1.trans hq.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hk : mahlerPairBound d < dyadicQ B k := by
    exact Nat.cast_lt (α := ℝ) |>.mp ((hEC.trans hZC).trans_lt hq)
  obtain ⟨Q, hQQ, hQ⟩ := A.pair B hB k hk
  obtain ⟨i, hres⟩ : ∃ i : Fin 2, P.resultant (Q i) P.natDegree (Q i).natDegree ≠ 0 := by
    rcases coprime_one_of_pair hP hp hQQ with h | h
    · exact ⟨0, resultant_ne_zero_of_rat_coprime h⟩
    · exact ⟨1, resultant_ne_zero_of_rat_coprime h⟩
  obtain ⟨hdeg, hcoef, heval⟩ := hQ i
  let e := (i.val + 1) * s
  let V := E * q ^ e
  have hV : 1 ≤ V := by
    exact (one_le_pow₀ hq1).trans (le_mul_of_one_le_left (by positivity) hE)
  have hx : |xi B| ≤ 1 := by
    rw [abs_of_pos (xi_pos_le_one hB).1]
    exact (xi_pos_le_one hB).2
  have hineq := one_le_sylvester_bound P (Q i) le_rfl le_rfl (by omega) hres
    (zero_lt_one.trans_le hH) (zero_lt_one.trans_le hV) hPH hcoef hx
  rw [hdeg, Fintype.card_perm, Fintype.card_fin] at hineq
  let S := |P.eval₂ (Int.castRingHom ℝ) (xi B)|
  let R := |(Q i).eval₂ (Int.castRingHom ℝ) (xi B)|
  let p := P.natDegree
  have hfactor : (1 : ℝ) ≤ F * (H ^ m * V ^ p) * (S / H + R / V) := by
    apply hineq.trans
    have hfac : (P.natDegree + A.degree)! ≤ (3 * d + 1)! := Nat.factorial_le (by dsimp [m] at hmd; omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfac)
      (by positivity)) (by positivity)
  have ht2 : V ^ p * (R / V) ≤ E ^ d / q ^ m := by
    have hdiv : R / V ≤ (q ^ (e * d + m))⁻¹ := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hV)).2
      exact (show R ≤ V / q ^ (e * d + m) from heval).trans_eq (by ring)
    calc
      _ ≤ V ^ d * (q ^ (e * d + m))⁻¹ :=
        mul_le_mul (pow_le_pow_right₀ hV hd) hdiv (by dsimp [R]; positivity) (by positivity)
      _ = _ := by
        rw [show V ^ d = E ^ d * q ^ (e * d) by simp [V, mul_pow, pow_mul], pow_add]
        field_simp
  have hthreshold : 2 * F * E ^ d * H ^ m ≤ q ^ m := by
    calc
      _ ≤ C ^ m * H ^ m := by
        exact mul_le_mul_of_nonneg_right (hCbig.trans (le_self_pow₀ hC hm.ne')) (by positivity)
      _ = (C * H) ^ m := (mul_pow ..).symm
      _ ≤ q ^ m := by
        apply pow_le_pow_left₀ (by positivity)
        exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hBr)
          (by positivity)).trans hq.le
  have hsmall : F * (H ^ m * V ^ p) * (R / V) ≤ 1 / 2 := by
    calc
      _ = F * H ^ m * (V ^ p * (R / V)) := by ring
      _ ≤ F * H ^ m * (E ^ d / q ^ m) := mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (pow_pos hq0 _)]
        linarith
  have hlarge : 1 ≤ 2 * F * (H ^ (m - 1) * V ^ p) * S := by
    have hHpow : H ^ m = H ^ (m - 1) * H := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [mul_add] at hfactor
    have hlow : 1 / 2 ≤ F * (H ^ m * V ^ p) * (S / H) := by linarith
    rw [hHpow, show F * (H ^ (m - 1) * H * V ^ p) * (S / H) =
      F * (H ^ (m - 1) * V ^ p) * S by field_simp] at hlow
    linarith
  let a := (18 * d + 8) * p
  have hVZ : V ^ p ≤ E ^ d * Z ^ (2 * e * p) := by
    dsimp only [V]
    rw [mul_pow, ← pow_mul, pow_mul Z (2 * e), pow_mul Z 2 e]
    exact mul_le_mul (pow_le_pow_right₀ hE hd)
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hq0.le hqu _) _) (by positivity) (by positivity)
  have hcost : m - 1 + 2 * e * p ≤ a := by
    have he : e ≤ 2 * s := Nat.mul_le_mul_right s (by have := i.isLt; omega)
    have hp' : 1 ≤ p := hp
    have h₁ : m - 1 ≤ 2 * d * p := (by omega : m - 1 ≤ 2 * d).trans (Nat.le_mul_of_pos_right _ hp')
    have h₂ := Nat.mul_le_mul_right p (show 2 * e ≤ 16 * d + 8 by omega)
    dsimp only [a]
    nlinarith
  have ha : 0 < a := Nat.mul_pos (by omega) hp
  have hprod : 2 * F * (H ^ (m - 1) * V ^ p) ≤ (C * Z) ^ a := by
    calc
      _ ≤ 2 * F * (Z ^ (m - 1) * (E ^ d * Z ^ (2 * e * p))) := by gcongr
      _ = (2 * F * E ^ d) * Z ^ (m - 1 + 2 * e * p) := by rw [pow_add]; ring
      _ ≤ C ^ a * Z ^ a := mul_le_mul (hCbig.trans (le_self_pow₀ hC ha.ne'))
        (pow_le_pow_right₀ hZ1 hcost) (by positivity) (by positivity)
      _ = _ := (mul_pow ..).symm
  rw [zpow_neg, zpow_natCast, ← one_div]
  change 1 / (C ^ 2 * (B : ℝ) * H) ^ a ≤ S
  rw [show C ^ 2 * (B : ℝ) * H = C * Z by dsimp only [Z]; ring,
    div_le_iff₀ (by positivity), mul_comm S]
  exact hlarge.trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _))

private theorem rat_coprime_of_resultant_ne_zero {P Q : ℤ[X]}
    (hP : P ≠ 0) (h : P.resultant Q P.natDegree Q.natDegree ≠ 0) :
    IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) := by
  by_contra hn
  have hP' : P.map (Int.castRingHom ℚ) ≠ 0 := by
    intro hz
    apply hP
    apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_zero]
    exact hz
  have hr := resultant_eq_zero_iff.mpr ⟨Or.inl hP', hn⟩
  rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_map_eq_of_injective Int.cast_injective,
    resultant_map_map] at hr
  exact h (Int.cast_eq_zero.mp hr)

private theorem abs_specialized_eval_le {Q u q C F : ℝ} {l m n : ℕ}
    (hq : 0 < q) (hu : 0 ≤ u) (hle : u ≤ q) (_hC : 0 ≤ C)
    (he : Q = q ^ l * u ^ m * F) (hF : |F| ≤ C * (1 / q) ^ n) :
    |Q| ≤ C * q ^ (l + m) / q ^ n := by
  rw [he, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq.le _), abs_of_nonneg (pow_nonneg hu _)]
  calc
    _ ≤ q ^ l * q ^ m * (C * (1 / q) ^ n) := by gcongr
    _ = _ := by rw [div_pow, one_pow, pow_add]; ring

set_option maxHeartbeats 1000000 in
private theorem exists_mahler_approximants {d : ℕ} (hd : 1 ≤ d) : Nonempty (BoundedMahlerApproximants d) := by
  classical
  have hf : PowerSeries.constantCoeff mahlerSeries ≠ 0 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hb : ∀ i, |PowerSeries.coeff i mahlerSeries| ≤ 1 := by
    intro i
    simp [mahlerSign_eq_of_digits, abs_pow]
  obtain ⟨A, hA, hm, hA0, hmd, hld, hheight, hord⟩ :=
    exists_bounded_mahler_auxiliary mahlerSeries hf hb hd
  let L := 2 * d + 1
  let H := mahlerAuxHeight d
  let J := companionHeight L H
  let C : ℝ := mahlerPairBound d
  have hC : 4 + J + companionResultantHeight L J + (3 * L + 1) * J +
      contactBound L H ((d + 1) * (L + L) + 1) = mahlerPairBound d := rfl
  have hJ : 1 ≤ J :=
    (one_le_mahlerAuxHeight d).trans (Nat.le_add_left ..)
  have hbounds := companion_bounds hld hmd hheight
  have hresbound := companion_resultant_bound hmd hJ hbounds
  let A₂ := mahlerCompanion A
  let m := A.natDegree
  let l := (Bivariate.swap A).natDegree
  let s := l + m
  let ν := (d + 1) * s + 1
  have hν (n : ℕ) (hn : n < ν) : PowerSeries.coeff n
      (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries) = 0 :=
    PowerSeries.coeff_of_lt_order _ ((ENat.natCast_lt_natCast.mpr hn).trans_le hord)
  have hcontact (z : ℝ) (hz : |z| ≤ 1 / 4) :
      |A.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) (mahlerF z)| ≤ C * |z| ^ ν := by
    apply (mahlerF_contact_bound hmd hheight hν hz).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply le_trans _ (Nat.le_add_left .. |>.trans_eq hC)
    dsimp only [contactBound, ν, s, l, m, H, L, Nat.pow_eq]
    gcongr
  have hl : ∀ j, (A.coeff j).natDegree ≤ l := mahlerAuxiliary_coeff_natDegree_le A
  have hl₂ : ∀ j, (A₂.coeff j).natDegree ≤ 2 * l + m := mahlerCompanion_coeff_natDegree_le A
  have hm₂ : A₂.natDegree = m := mahlerCompanion_natDegree hA.ne_zero
  have hA₂ : A₂ ≠ 0 := by intro h; rw [h, natDegree_zero] at hm₂; exact hm.ne' hm₂.symm
  let R := A.resultant A₂ m m
  have hR : R ≠ 0 := mahlerCompanion_resultant_ne_zero hA hm hA0
  let C₁ : ℝ := ((l + 1) * J : ℕ)
  let C₂ : ℝ := ((2 * l + m + 1) * J : ℕ)
  have hC₁C : C₁ ≤ C := by
    have h₁ : l ≤ L := hld
    apply Nat.cast_le.mpr
    exact (Nat.mul_le_mul_right J (by omega : l + 1 ≤ 3 * L + 1)).trans (by omega)
  have hC₂C : C₂ ≤ C := by
    have h₁ : l ≤ L := hld
    have h₂ : m ≤ L := hmd
    apply Nat.cast_le.mpr
    exact (Nat.mul_le_mul_right J (by omega : 2 * l + m + 1 ≤ 3 * L + 1)).trans (by omega)
  have hheight₁ := mahlerSpecialize_height_explicit A l hl (H := J)
    (fun j => (hbounds j).1.2)
  have hheight₂ := mahlerSpecialize_height_explicit A₂ (2 * l + m) hl₂ (H := J)
    (fun j => (hbounds j).2.2)
  refine ⟨⟨m, s, hm, hmd, Nat.le_add_left .., by dsimp [s, l, m]; omega, ?_⟩⟩
  intro B hB k hk
  let q := dyadicQ B k
  let u := dyadicNumerator B k
  let τ : ℝ := 1 / (q : ℝ)
  have hq : 0 < q := dyadicQ_pos (by omega) k
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₂ : (4 : ℝ) ≤ q := by
    exact_mod_cast (four_le_mahlerPairBound d).trans hk.le
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hτ : 0 < τ := one_div_pos.mpr hq'
  have hhalf : τ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq₂
  have hτ2 : τ ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hτ.le (show 0 ≤ 1 - τ by linarith)]
  have hτnorm : ‖τ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hτ]; linarith
  obtain ⟨hu, huq⟩ := dyadicNumerator_pos_le hB k
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have huq' : (u : ℝ) ≤ q := by exact_mod_cast huq
  have hlt (p : ℤ[X]) (hne : p ≠ 0) {M : ℕ} (hM : M ≤ mahlerPairBound d)
      (hp : ∀ i, |(p.coeff i : ℝ)| ≤ M) :
      p.eval₂ (Int.castRingHom ℝ) τ ≠ 0 := by
    apply reciprocal_eval_ne_zero hne
    apply lt_of_le_of_lt _ (hM.trans_lt hk)
    have h := hp p.natDegree
    rw [coeff_natDegree] at h
    have h' : |p.leadingCoeff| ≤ (M : ℤ) := by exact_mod_cast h
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using h' :
      (p.leadingCoeff.natAbs : ℤ) ≤ M)
  have hJC : J ≤ mahlerPairBound d := by omega
  have hL₁ := hlt A.leadingCoeff (leadingCoeff_ne_zero.mpr hA.ne_zero) hJC
    (hbounds A.natDegree).1.2
  have hL₂ := hlt A₂.leadingCoeff (leadingCoeff_ne_zero.mpr hA₂) hJC
    (hbounds A₂.natDegree).2.2
  have hRτ := hlt R hR (by omega : companionResultantHeight L J ≤ mahlerPairBound d)
    hresbound
  let Q₁ := mahlerSpecialize A l q u
  let Q₂ := mahlerSpecialize A₂ (2 * l + m) q u
  have hQ₁ : Q₁.natDegree = m := mahlerSpecialize_natDegree A hl hq hL₁
  have hQ₂ : Q₂.natDegree = m := (mahlerSpecialize_natDegree A₂ hl₂ hq hL₂).trans hm₂
  have hres : Q₁.resultant Q₂ Q₁.natDegree Q₂.natDegree ≠ 0 := by
    rw [hQ₁, hQ₂]
    simpa only [hm₂] using mahlerSpecialize_resultant_ne_zero A A₂ hl hl₂ hq hu hL₁ hL₂
      (by simpa only [hm₂] using hRτ)
  have hco := rat_coprime_of_resultant_ne_zero (P := Q₁) (Q := Q₂)
    (by intro h; rw [h, natDegree_zero] at hQ₁; exact hm.ne' hQ₁.symm) hres
  have hui : (q : ℝ) * xi B / (u : ℝ) = mahlerF τ := by
    rw [xi_eq_dyadicApprox_mul hB k]
    change (q : ℝ) * ((u : ℝ) / (q : ℝ) * mahlerF τ) / (u : ℝ) = _
    field_simp
  have hQ₁e := mahlerSpecialize_eval A hl hq hu (xi B)
  have hQ₂e := mahlerSpecialize_eval A₂ hl₂ hq hu (xi B)
  rw [hui] at hQ₁e hQ₂e
  have hAc₁ := hcontact τ (by rwa [abs_of_pos hτ])
  rw [abs_of_pos hτ] at hAc₁
  have hAc₂ : |A₂.eval₂ (eval₂RingHom (Int.castRingHom ℝ) τ) (mahlerF τ)| ≤ C * τ ^ (2 * ν) := by
    have heval : A₂.eval₂ (eval₂RingHom (Int.castRingHom ℝ) τ) (mahlerF τ) =
        (1 - τ) ^ m * A.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (τ ^ 2)) (mahlerF (τ ^ 2)) := by
      conv_lhs => rw [mahlerF_functional τ hτnorm]
      exact mahlerCompanion_eval hA.ne_zero τ _
    have harg : |τ ^ 2| = τ ^ 2 := abs_of_nonneg (sq_nonneg _)
    have hb := hcontact (τ ^ 2) (harg ▸ hτ2)
    rw [heval, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - τ)]
    calc
      _ ≤ |A.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (τ ^ 2)) (mahlerF (τ ^ 2))| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
      _ ≤ _ := by simpa only [harg, ← pow_mul] using hb
  let Q : Fin 2 → ℤ[X] := ![Q₁, Q₂]
  refine ⟨Q, hco, ?_⟩
  intro i
  fin_cases i
  · change Q₁.natDegree = m ∧ _
    refine ⟨hQ₁, fun j => (hheight₁ q u hq huq j).trans ?_, ?_⟩
    · change C₁ * (q : ℝ) ^ s ≤ C * (q : ℝ) ^ (1 * s)
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hC₁C (by positivity)
    · change |Q₁.eval₂ (Int.castRingHom ℝ) (xi B)| ≤
        C * (q : ℝ) ^ (1 * s) / (q : ℝ) ^ (1 * s * d + m)
      have hbound := abs_specialized_eval_le hq' hu'.le huq' (show 0 ≤ C by positivity) hQ₁e hAc₁
      rw [one_mul]
      apply hbound.trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply pow_le_pow_right₀ hq₁
      dsimp only [ν, s]
      nlinarith
  · change Q₂.natDegree = m ∧ _
    have h2s : 2 * l + m + m = 2 * s := by omega
    refine ⟨hQ₂, fun j => (hheight₂ q u hq huq j).trans ?_, ?_⟩
    · change C₂ * (q : ℝ) ^ (2 * l + m + A₂.natDegree) ≤ C * (q : ℝ) ^ (2 * s)
      rw [hm₂, h2s]
      exact mul_le_mul_of_nonneg_right hC₂C (by positivity)
    · change |Q₂.eval₂ (Int.castRingHom ℝ) (xi B)| ≤
        C * (q : ℝ) ^ (2 * s) / (q : ℝ) ^ (2 * s * d + m)
      have hbound := abs_specialized_eval_le hq' hu'.le huq' (show 0 ≤ C by positivity) hQ₂e hAc₂
      rw [hm₂, h2s] at hbound
      apply hbound.trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply pow_le_pow_right₀ hq₁
      dsimp only [ν, s]
      nlinarith

/-- Proposition 3.1 with a computable height constant and a quadratic exponent. -/
theorem mahler_transcendence_measure_explicit (d : ℕ) (hd : 1 ≤ d) :
    ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], P ≠ 0 →
      P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
      ((mahlerC d : ℝ) * (B : ℝ) * H) ^ (-(mahlerExp d : ℤ)) ≤
        |P.eval₂ (Int.castRingHom ℝ) (xi B)| := by
  obtain ⟨A⟩ := exists_mahler_approximants hd
  let K := (2 : ℝ) ^ d * (d + 1)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hC : 1 ≤ (mahlerScale d : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast one_le_mahlerScale d)
  rw [show mahlerExp d = (18 * d + 8) * d by simp only [mahlerExp, Nat.pow_eq]; ring,
    show (mahlerC d : ℝ) = (mahlerScale d : ℝ) ^ 2 * K by simp [mahlerC, K, Nat.pow_eq]]
  exact integer_polynomial_measure_by_degree d xi hK
    (fun {_ _ _} he hne hd {_} hH hP j => integer_factor_height_le d he hne hd hH hP j)
    hC _ (mahler_irreducible_lower_bound A)

/-- Proposition 3.1. Base-uniform polynomial lower bound for the Mahler product at the
reciprocal of an integral radix. The constants depend only on the degree. -/
theorem mahler_transcendence_measure_uniform (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, 1 ≤ a ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], P ≠ 0 →
      P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
      (C * (B : ℝ) * H) ^ (-(a : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (xi B)| := by
  let D := max 1 d
  have hd : 1 ≤ D := le_max_left ..
  exact ⟨mahlerC D, by exact_mod_cast one_le_mahlerC D,
    mahlerExp D, one_le_mahlerExp hd, fun B hB H hH P hP hdeg hcoef =>
      mahler_transcendence_measure_explicit D hd B hB H hH P hP
        (hdeg.trans (le_max_right _ _)) hcoef⟩

end EffectiveEM.Mahler
