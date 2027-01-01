import EffectiveEM.Cascade.CascadeHeight
import EffectiveEM.Mahler.MahlerAuxiliary
import EffectiveEM.Mahler.MahlerAuxiliarySpecialization
import EffectiveEM.Mahler.MahlerSeriesEvaluation
import Mathlib.Algebra.Polynomial.Expand

/-! # Uniform constants for auxiliary polynomials and their dyadic specializations -/

namespace EffectiveEM.Mahler

open EffectiveEM.Cascade Finset Polynomial
open scoped Nat Polynomial.Bivariate

private theorem coeff_mahlerSeries_pow_mul {p : ℤ[X]} {H : ℕ}
    (hp : ∀ i, |(p.coeff i : ℝ)| ≤ H) (j n : ℕ) :
    |((PowerSeries.coeff n ((p : PowerSeries ℤ) * mahlerSeries ^ j) : ℤ) : ℝ)| ≤
      H * (2 : ℝ) ^ j * 2 ^ n := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, mul_one, coeff_coe]
    exact (hp n).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Int.cast_sum]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ i ∈ range (n + 1), (H : ℝ) * 2 ^ j * 2 ^ i := by
        refine sum_le_sum fun i _ => ?_
        rw [Int.cast_mul, abs_mul, coeff_mahlerSeries, ← Real.norm_eq_abs (mahlerSign _ : ℝ),
          norm_mahlerSign, mul_one]
        exact ih i
      _ ≤ (H : ℝ) * 2 ^ j * 2 ^ (n + 1) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := geom_sum_mul (2 : ℝ) (n + 1)
        linarith
      _ = _ := by rw [pow_succ, pow_succ]; ring

/-- Bound for the analytic remainder after removing `ν` vanishing coefficients. -/
def contactBound (L H ν : ℕ) : ℕ := (L + 1) * (H * Nat.pow 2 L) * Nat.pow 2 ν * 2

theorem mahlerF_contact_bound {A : ℤ[X][Y]} {L H ν : ℕ}
    (hdeg : A.natDegree ≤ L) (hheight : ∀ j i, |((A.coeff j).coeff i : ℝ)| ≤ H)
    (hν : ∀ n < ν, PowerSeries.coeff n (contactEval mahlerSeries A) = 0)
    {z : ℝ} (hz : |z| ≤ 1 / 4) :
    |A.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) (mahlerF z)| ≤
      (contactBound L H ν : ℝ) * |z| ^ ν := by
  let c (n : ℕ) : ℝ := (PowerSeries.coeff n (contactEval mahlerSeries A) : ℤ)
  let K : ℝ := ((L + 1 : ℕ) : ℝ) * (H * (2 : ℝ) ^ L)
  have hc (n : ℕ) : |c n| ≤ K * 2 ^ n := by
    dsimp only [c, contactEval, coe_eval₂RingHom]
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg), map_sum, Int.cast_sum]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (L + 1), (H : ℝ) * 2 ^ L * 2 ^ n := by
        apply sum_le_sum
        intro i hi
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        exact (coeff_mahlerSeries_pow_mul (hheight i) i n).trans (by gcongr; norm_num)
      _ = K * 2 ^ n := by simp [K, mul_assoc]
  obtain ⟨_, hsum⟩ := mahlerF_polynomial_hasSum (z := z) (by rw [Real.norm_eq_abs]; linarith) A
  have hzero : (∑ n ∈ range ν, c n * z ^ n) = 0 :=
    sum_eq_zero fun n hn ↦ by simp [c, hν n (mem_range.mp hn)]
  have htail : A.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) (mahlerF z) =
      ∑' n : ℕ, c (n + ν) * z ^ (n + ν) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add ν]
    change (∑ n ∈ range ν, c n * z ^ n) + _ = _
    rw [hzero, zero_add]
    rfl
  let M := K * 2 ^ ν * |z| ^ ν
  have hdom (n : ℕ) : ‖c (n + ν) * z ^ (n + ν)‖ ≤ M * (1 / 2) ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      _ ≤ K * 2 ^ (n + ν) * |z| ^ (n + ν) := by gcongr; apply hc
      _ = M * (2 * |z|) ^ n := by dsimp only [M]; rw [mul_pow, pow_add, pow_add]; ring
      _ ≤ _ := by gcongr; linarith
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left M
  have hm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hs
  rw [htail, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hm).trans ((hm.tsum_le_tsum hdom hs).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  simp only [M, K, contactBound, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Height bound common to both coefficient families before specialization. -/
def companionHeight (L H : ℕ) : ℕ :=
  (3 * L + 1) * (H * Nat.pow ((L + 1) * 2) L) + H

theorem companion_bounds {A : ℤ[X][Y]} {L H : ℕ}
    (hl : (Bivariate.swap A).natDegree ≤ L) (hm : A.natDegree ≤ L)
    (hheight : ∀ j i, |((A.coeff j).coeff i : ℝ)| ≤ H) :
    ∀ j, PolyBound (A.coeff j) (3 * L) (companionHeight L H) ∧
      PolyBound ((mahlerCompanion A).coeff j) (3 * L) (companionHeight L H) := by
  intro j
  have hdeg := (mahlerAuxiliary_coeff_natDegree_le A j).trans hl
  refine ⟨(show PolyBound (A.coeff j) L H from ⟨hdeg, hheight j⟩).mono (by omega)
    (by exact_mod_cast (Nat.le_add_left H _)), ?_⟩
  rw [mahlerCompanion_coeff]
  have hcomp : PolyBound ((A.coeff j).comp (X ^ 2)) (2 * L) H := by
    constructor
    · rw [natDegree_comp, natDegree_X_pow]
      omega
    · intro i
      rw [← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
      split
      · apply hheight
      · simp
  have hX : PolyBound (1 - X) 1 2 := by
    have hx : PolyBound X 1 1 := by
      refine ⟨by simp, fun i => ?_⟩
      by_cases h : i = 1 <;> simp [coeff_X, h]
    simpa only [one_add_one_eq_two] using (PolyBound.one.mono (by decide : 0 ≤ 1) le_rfl).sub hx
  let n := A.natDegree - j
  have hn : n ≤ L := by dsimp [n]; omega
  have hpow : PolyBound ((1 - X) ^ n) L ((((L + 1) * 2 : ℕ) : ℝ) ^ L) := by
    have h := PolyBound.prod (range n) (fun _ => (1 - X : ℤ[X]))
      (K := ((L + 1 : ℕ) : ℝ)) (by simp [hn]) (fun _ _ => hX)
    simp only [prod_const, card_range, mul_one] at h
    refine h.mono hn ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) L]) hn
  refine (hcomp.mul hpow).mono (by omega) ?_
  rw [show 2 * L + L = 3 * L by omega]
  exact_mod_cast (Nat.le_add_right ((3 * L + 1) * (H * ((L + 1) * 2) ^ L)) H)

/-- Bound for the coefficients of the companion resultant. -/
def companionResultantHeight (L J : ℕ) : ℕ :=
  (2 * L)! * Nat.pow ((2 * L * (3 * L) + 1) * J) (2 * L)

theorem companion_resultant_bound {A : ℤ[X][Y]} {L J : ℕ}
    (hm : A.natDegree ≤ L) (hJ : 1 ≤ J)
    (h : ∀ j, PolyBound (A.coeff j) (3 * L) J ∧
      PolyBound ((mahlerCompanion A).coeff j) (3 * L) J) :
    ∀ i, |((A.resultant (mahlerCompanion A) A.natDegree A.natDegree).coeff i : ℝ)| ≤
      companionResultantHeight L J := by
  let m := A.natDegree
  have hmat (i j : Fin (m + m)) :
      PolyBound (A.sylvester (mahlerCompanion A) m m i j) (3 * L) J := by
    induction j using Fin.addCases with
    | left j =>
      rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact (h _).2
      · exact PolyBound.zero _ (by positivity)
    | right j =>
      rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact (h _).1
      · exact PolyBound.zero _ (by positivity)
  intro i
  apply ((PolyBound.det _ hmat).2 i).trans
  rw [Fintype.card_fin, companionResultantHeight, Nat.pow_eq]
  have hm' : m + m ≤ 2 * L := by dsimp [m]; omega
  have hp : 0 < J := hJ
  have hpow : ((m + m) * (3 * L) + 1) * J > 0 := by positivity
  have hle := (Nat.pow_le_pow_right hpow hm').trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right J
      (Nat.add_le_add_right (Nat.mul_le_mul_right (3 * L) hm') 1)) _)
  exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hm') hle

end EffectiveEM.Mahler
