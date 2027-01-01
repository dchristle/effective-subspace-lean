import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import EffectiveEM.Mahler.MahlerAuxiliary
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

/-- A uniform factor height bound from multiplicativity of Mahler measure. -/
theorem integer_factor_height_le (d : ℕ) {P F G : ℤ[X]} (h : P = F * G)
    (hne : P ≠ 0) (hd : P.natDegree ≤ d) {H : ℝ} (hH : 1 ≤ H)
    (hP : ∀ i, |(P.coeff i : ℝ)| ≤ H) (i : ℕ) :
    |(F.coeff i : ℝ)| ≤ (2 : ℝ) ^ d * (d + 1) * H := by
  let f := F.map (Int.castRingHom ℂ)
  let g := G.map (Int.castRingHom ℂ)
  let p := P.map (Int.castRingHom ℂ)
  have hp : p = f * g := by simp [p, f, g, h]
  have hFG : F * G ≠ 0 := h ▸ hne
  have hF : F ≠ 0 := fun h0 => hFG (by simp [h0])
  have hG : G ≠ 0 := fun h0 => hFG (by simp [h0])
  have hlead : 1 ≤ ‖g.leadingCoeff‖ := by
    rw [show g = G.map (Int.castRingHom ℂ) from rfl,
      leadingCoeff_map_of_injective (Int.cast_injective), Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hG)
  have hg : 1 ≤ g.mahlerMeasure := one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlead
  have hchoose : (f.natDegree.choose i : ℝ) ≤ (2 : ℝ) ^ d := by
    calc
      _ ≤ (d.choose i : ℝ) := by
        exact_mod_cast Nat.choose_le_choose i (natDegree_map_le.trans
          (natDegree_le_of_dvd ⟨G, h⟩ hne |>.trans hd))
      _ ≤ _ := by exact_mod_cast Nat.choose_le_two_pow d i
  have hnorm : ∀ j ∈ p.support, ‖p.coeff j‖ ≤ H := by
    intro j _
    simpa [p, Complex.norm_intCast] using hP j
  have hmeasure : p.mahlerMeasure ≤ (d + 1) * H := by
    refine (mahlerMeasure_le_sum_norm_coeff p).trans ?_
    rw [Polynomial.sum]
    calc
      _ ≤ ∑ _j ∈ p.support, H := Finset.sum_le_sum hnorm
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have hs : p.support ⊆ Finset.range (d + 1) := by
          intro j hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((le_natDegree_of_mem_supp j hj).trans (natDegree_map_le.trans hd)))
        exact_mod_cast (Finset.card_le_card hs).trans_eq (Finset.card_range _)
  calc
    _ = ‖f.coeff i‖ := by simp [f, Complex.norm_intCast]
    _ ≤ (f.natDegree.choose i : ℝ) * p.mahlerMeasure := by
      rw [hp]
      exact norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i f g hg
    _ ≤ (2 : ℝ) ^ d * ((d + 1) * H) :=
      mul_le_mul hchoose hmeasure p.mahlerMeasure_nonneg (by positivity)
    _ = _ := by ring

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

private theorem mahler_irreducible_lower_bound {d : ℕ} (A : MahlerApproximants d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, 1 ≤ a ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], Irreducible P →
      0 < P.natDegree → P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
      (C * (B : ℝ) * H) ^ (-(a : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (xi B)| := by
  let m := A.degree
  let s := A.heightExponent
  let F : ℝ := ((d + m)! : ℕ)
  let C : ℝ := 2 * F * A.heightConstant ^ d * A.heightConstant
  let K := max (2 ^ A.start) (m + 1)
  let a := 1 + m + d * (1 + 2 * K * (2 * s))
  have hF : 1 ≤ F := by
    change (1 : ℝ) ≤ ((d + m)! : ℕ)
    exact_mod_cast Nat.factorial_pos (d + m)
  have hCbig : 2 * F * A.heightConstant ^ d ≤ C :=
    le_mul_of_one_le_right (mul_nonneg (by positivity)
      (pow_nonneg (zero_le_one.trans A.heightConstant_ge) _)) A.heightConstant_ge
  have hC : 1 ≤ C := by
    have hpow : 1 ≤ A.heightConstant ^ d := one_le_pow₀ A.heightConstant_ge
    nlinarith [mul_le_mul hF hpow zero_le_one (by positivity : 0 ≤ F)]
  have hA_C : A.heightConstant ≤ C := by
    apply le_mul_of_one_le_left (zero_le_one.trans A.heightConstant_ge)
    have hpow : 1 ≤ A.heightConstant ^ d := one_le_pow₀ A.heightConstant_ge
    nlinarith [mul_le_mul hF hpow zero_le_one (by positivity : 0 ≤ F)]
  have hF_C : F ≤ C := by
    calc
      F ≤ (2 * F) * A.heightConstant ^ d := by
        exact (by linarith : F ≤ 2 * F).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ A.heightConstant_ge))
      _ ≤ C := hCbig
  refine ⟨C, hC, a + 1, by omega, ?_⟩
  intro B hB H hH P hP hp hd hPH
  let Z := C * (B : ℝ) * H
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hZB : (B : ℝ) ≤ Z := by
    exact (le_mul_of_one_le_left (by linarith) hC).trans (le_mul_of_one_le_right (by positivity) hH)
  have hZ2 : 2 ≤ Z := hBr.trans hZB
  have hZ1 : 1 ≤ Z := by linarith
  have hZC : C ≤ Z := by
    exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hH)
  have hZH : H ≤ Z := by
    apply le_mul_of_one_le_left (zero_le_one.trans hH)
    exact (by linarith : (1 : ℝ) ≤ B).trans (le_mul_of_one_le_left (by linarith) hC)
  have hK : 1 ≤ K := (by omega : 1 ≤ m + 1).trans (le_max_right _ _)
  obtain ⟨k, _, hq, hqu⟩ := exists_dyadicQ_between hB
    (hZB.trans (le_self_pow₀ hZ1 (by omega : K ≠ 0)))
  let q : ℝ := dyadicQ B k
  have hq' : Z ^ K < q := hq
  have hq1 : 1 ≤ q := (one_le_pow₀ hZ1).trans hq'.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqu' : q ≤ Z ^ (2 * K) := by rwa [Nat.mul_comm, pow_mul]
  have hk : A.start ≤ k := by
    by_contra! hk
    have hsmall : q < (dyadicQ B A.start : ℝ) := by
      change (dyadicQ B k : ℝ) < (dyadicQ B A.start : ℝ)
      exact_mod_cast dyadicQ_strictMono hB hk
    have hlarge : (dyadicQ B A.start : ℝ) ≤ Z ^ K := by
      rw [dyadicQ, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by linarith) hZB _).trans
        (pow_le_pow_right₀ hZ1 (le_max_left _ _))
    exact (not_lt_of_ge hlarge) (hq'.trans hsmall)
  obtain ⟨Q, hQQ, hQ⟩ := A.pair B hB k hk
  obtain ⟨i, hres⟩ : ∃ i : Fin 2, P.resultant (Q i) P.natDegree (Q i).natDegree ≠ 0 := by
    rcases coprime_one_of_pair hP hp hQQ with h | h
    · exact ⟨0, resultant_ne_zero_of_rat_coprime h⟩
    · exact ⟨1, resultant_ne_zero_of_rat_coprime h⟩
  obtain ⟨hdeg, hcoef, heval⟩ := hQ i
  let e := (i.val + 1) * s
  let V := A.heightConstant * q ^ e
  have hV : 1 ≤ V := by
    exact (one_le_pow₀ hq1).trans (le_mul_of_one_le_left (by positivity) A.heightConstant_ge)
  have hx : |xi B| ≤ 1 := by
    rw [abs_of_pos (xi_pos_le_one hB).1]
    exact (xi_pos_le_one hB).2
  have hineq := one_le_sylvester_bound P (Q i) le_rfl le_rfl (by omega) hres
    (zero_lt_one.trans_le hH) (zero_lt_one.trans_le hV) hPH hcoef hx
  rw [hdeg, Fintype.card_perm, Fintype.card_fin] at hineq
  let S := |P.eval₂ (Int.castRingHom ℝ) (xi B)|
  let R := |(Q i).eval₂ (Int.castRingHom ℝ) (xi B)|
  have hfactor : (1 : ℝ) ≤ F * (H ^ m * V ^ d) * (S / H + R / V) := by
    apply hineq.trans
    dsimp [S, R, F, m]
    gcongr
  have ht2 : V ^ d * (R / V) ≤ A.heightConstant ^ d / q := by
    have hdiv : R / V ≤ (q ^ (e * d + 1))⁻¹ := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hV)).2
      exact (show R ≤ V / q ^ (e * d + 1) from heval).trans_eq (by ring)
    calc
      _ ≤ V ^ d * (q ^ (e * d + 1))⁻¹ := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = _ := by
        rw [show V ^ d = A.heightConstant ^ d * q ^ (e * d) by simp [V, mul_pow, pow_mul], pow_succ]
        field_simp
  have hthreshold : 2 * F * A.heightConstant ^ d * H ^ m ≤ Z ^ K := by
    calc
      _ ≤ C * H ^ m := mul_le_mul_of_nonneg_right hCbig (by positivity)
      _ ≤ Z * Z ^ m := mul_le_mul hZC (pow_le_pow_left₀ (by positivity) hZH _) (by positivity) (by positivity)
      _ ≤ Z ^ K := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hZ1 (le_max_right _ _)
  have hsmall : F * (H ^ m * V ^ d) * (R / V) ≤ 1 / 2 := by
    calc
      _ = F * H ^ m * (V ^ d * (R / V)) := by ring
      _ ≤ F * H ^ m * (A.heightConstant ^ d / q) := mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ hq0]
        linarith [hthreshold.trans hq'.le]
  have hlarge : (1 : ℝ) / 2 ≤ F * (H ^ m * V ^ d) * S := by
    have hDiv : S / H ≤ S := div_le_self (abs_nonneg _) hH
    have hle := mul_le_mul_of_nonneg_left hDiv
      (show 0 ≤ F * (H ^ m * V ^ d) by positivity)
    rw [mul_add] at hfactor
    linarith
  have hVZ : V ≤ Z ^ (1 + 2 * K * (2 * s)) := by
    have he : e ≤ 2 * s := Nat.mul_le_mul_right s (by have := i.isLt; omega)
    calc
      _ ≤ Z * (Z ^ (2 * K)) ^ e := mul_le_mul (hA_C.trans hZC)
        (pow_le_pow_left₀ hq0.le hqu' _) (by positivity) (by positivity)
      _ ≤ Z * Z ^ (2 * K * (2 * s)) := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 (Nat.mul_le_mul_left _ he)) (by positivity)
      _ = _ := by rw [pow_add, pow_one]
  have hprod : F * (H ^ m * V ^ d) ≤ Z ^ a := by
    calc
      _ ≤ Z * (Z ^ m * (Z ^ (1 + 2 * K * (2 * s))) ^ d) := by gcongr; exact hF_C.trans hZC
      _ = _ := by simp [a, pow_add, pow_mul, Nat.mul_comm d, mul_assoc]
  have hlower : 1 / Z ≤ Z ^ a * S :=
    (one_div_le_one_div_of_le (by norm_num) hZ2).trans
      (hlarge.trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)))
  rw [zpow_neg, zpow_natCast]
  change (Z ^ (a + 1))⁻¹ ≤ S
  rw [← one_div, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hZ1) _), pow_succ]
  convert (div_le_iff₀ (zero_lt_one.trans_le hZ1)).mp hlower using 1
  ring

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
private theorem exists_mahler_approximants {d : ℕ} (hd : 1 ≤ d) : Nonempty (MahlerApproximants d) := by
  classical
  have hf : PowerSeries.constantCoeff mahlerSeries ≠ 0 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff]
  obtain ⟨A, hA, hm, hA0, hord⟩ := exists_irreducible_mahler_auxiliary mahlerSeries hf hd
  let A₂ := mahlerCompanion A
  let m := A.natDegree
  let l := (Bivariate.swap A).natDegree
  let s := l + m
  let ν := d * s + 1
  have hν (n : ℕ) (hn : n < ν) : PowerSeries.coeff n
      (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries) = 0 :=
    PowerSeries.coeff_of_lt_order _ ((ENat.natCast_lt_natCast.mpr hn).trans_le hord)
  obtain ⟨E, hE, hcontact⟩ := mahlerF_polynomial_order_bound A ν hν
  have hl : ∀ j, (A.coeff j).natDegree ≤ l := mahlerAuxiliary_coeff_natDegree_le A
  have hl₂ : ∀ j, (A₂.coeff j).natDegree ≤ 2 * l + m := mahlerCompanion_coeff_natDegree_le A
  have hm₂ : A₂.natDegree = m := mahlerCompanion_natDegree hA.ne_zero
  have hA₂ : A₂ ≠ 0 := by intro h; rw [h, natDegree_zero] at hm₂; exact hm.ne' hm₂.symm
  let R := A.resultant A₂ m m
  have hR : R ≠ 0 := mahlerCompanion_resultant_ne_zero hA hm hA0
  have hF : (A.leadingCoeff * A₂.leadingCoeff) * R ≠ 0 :=
    mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hA.ne_zero) (leadingCoeff_ne_zero.mpr hA₂)) hR
  obtain ⟨k₀, hk₀⟩ := exists_dyadicQ_eval₂_ne_zero hF
  obtain ⟨C₁, hC₁, hheight₁⟩ := mahlerSpecialize_height A l hl
  obtain ⟨C₂, hC₂, hheight₂⟩ := mahlerSpecialize_height A₂ (2 * l + m) hl₂
  let C := max E (max C₁ C₂)
  have hEC : E ≤ C := le_max_left _ _
  have hC₁C : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂C : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨m, s, k₀, C, hm, hE.trans hEC, ?_⟩⟩
  intro B hB k hk
  let q := dyadicQ B k
  let u := dyadicNumerator B k
  let τ : ℝ := 1 / (q : ℝ)
  have hq : 0 < q := dyadicQ_pos (by omega) k
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₂ : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (dyadicQ B k : ℝ)
    exact_mod_cast hB.trans (dyadicQ_base_le B k)
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hτ : 0 < τ := one_div_pos.mpr hq'
  have hhalf : τ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq₂
  have hτ2 : τ ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hτ.le (show 0 ≤ 1 - τ by linarith)]
  have hτnorm : ‖τ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hτ]; linarith
  obtain ⟨hu, huq⟩ := dyadicNumerator_pos_le hB k
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have huq' : (u : ℝ) ≤ q := by exact_mod_cast huq
  have hnonzero := hk₀ B hB k hk
  change ((A.leadingCoeff * A₂.leadingCoeff) * R).eval₂ (Int.castRingHom ℝ) τ ≠ 0 at hnonzero
  simp only [eval₂_mul, mul_ne_zero_iff] at hnonzero
  obtain ⟨⟨hL₁, hL₂⟩, hRτ⟩ := hnonzero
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
  have hAc₂ : |A₂.eval₂ (eval₂RingHom (Int.castRingHom ℝ) τ) (mahlerF τ)| ≤ E * τ ^ (2 * ν) := by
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
        C * (q : ℝ) ^ (1 * s) / (q : ℝ) ^ (1 * s * d + 1)
      have hbound := abs_specialized_eval_le hq' hu'.le huq' (zero_le_one.trans hE) hQ₁e hAc₁
      rw [one_mul, mul_comm s d]
      exact hbound.trans (by gcongr)
  · change Q₂.natDegree = m ∧ _
    have h2s : 2 * l + m + m = 2 * s := by omega
    refine ⟨hQ₂, fun j => (hheight₂ q u hq huq j).trans ?_, ?_⟩
    · change C₂ * (q : ℝ) ^ (2 * l + m + A₂.natDegree) ≤ C * (q : ℝ) ^ (2 * s)
      rw [hm₂, h2s]
      exact mul_le_mul_of_nonneg_right hC₂C (by positivity)
    · change |Q₂.eval₂ (Int.castRingHom ℝ) (xi B)| ≤
        C * (q : ℝ) ^ (2 * s) / (q : ℝ) ^ (2 * s * d + 1)
      have hbound := abs_specialized_eval_le hq' hu'.le huq' (zero_le_one.trans hE) hQ₂e hAc₂
      rw [hm₂, h2s] at hbound
      apply hbound.trans
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hEC (by positivity)) (by positivity)
      apply pow_le_pow_right₀ hq₁
      dsimp [ν]
      rw [show 2 * (d * s + 1) = 2 * s * d + 2 by ring]
      omega

/-- Proposition 3.1. Base-uniform polynomial lower bound for the Mahler product at the
reciprocal of an integral radix. The constants depend only on the degree. -/
theorem mahler_transcendence_measure_uniform (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, 1 ≤ a ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], P ≠ 0 →
      P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
      (C * (B : ℝ) * H) ^ (-(a : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (xi B)| := by
  let D := max 1 d
  obtain ⟨A⟩ := exists_mahler_approximants (d := D) (le_max_left _ _)
  let K := (2 : ℝ) ^ D * (D + 1)
  have hK : 1 ≤ K := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  obtain ⟨C, hC, a, ha, h⟩ := integer_polynomial_measure_of_irreducible D xi hK
    (fun {_ _ _} he hne hd {_} hH hP j => integer_factor_height_le D he hne hd hH hP j)
    (mahler_irreducible_lower_bound A)
  exact ⟨C, hC, a, ha, fun B hB H hH P hP hd hcoef =>
    h B hB H hH P hP (hd.trans (le_max_right _ _)) hcoef⟩

end EffectiveEM.Mahler
