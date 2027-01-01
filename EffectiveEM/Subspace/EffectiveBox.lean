import EffectiveEM.Subspace.SiegelSmallSolutions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace EffectiveEM.Subspace

namespace Differential

open scoped BigOperators
open Finset

private theorem operator_jet_div_factorial_eq_coeff (a : ℚ) (p : Polynomial ℚ) (n : ℕ) :
    ((operator a)^[n] p).eval 0 / (n.factorial : ℚ) =
      PowerSeries.coeff n (exponential a * (p : Series)) := by
  have h := PowerSeries.constantCoeff_iterate_derivative (exponential a * (p : Series)) n
  rw [iterate_derivative_exponential_mul, map_mul, exponential_const, one_mul,
    Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero] at h
  rw [div_eq_iff (by positivity : (n.factorial : ℚ) ≠ 0), h, mul_comm]

/-- Evaluation at one of an exponential times a polynomial is the sum of its formal Taylor series. -/
theorem hasSum_exponential_operator_jet (a : ℚ) (p : Polynomial ℚ) :
    HasSum (fun n : ℕ ↦ ((((operator a)^[n] p).eval 0 : ℚ) : ℝ) / (n.factorial : ℝ))
      (Real.exp (a : ℝ) * ((p.eval 1 : ℚ) : ℝ)) := by
  let u (n : ℕ) : ℝ := (a : ℝ) ^ n / n.factorial
  let v (n : ℕ) : ℝ := p.coeff n
  have hu : HasSum u (Real.exp (a : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a : ℝ)
  have hu' : Summable (fun n ↦ ‖u n‖) := NormedSpace.norm_expSeries_div_summable (a : ℝ)
  have hv₀ (n : ℕ) (hn : n ∉ range (p.natDegree + 1)) : v n = 0 := by
    have hdeg : p.natDegree < n := by have := mt mem_range.mpr hn; omega
    simp [v, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
  have hv : HasSum v ((p.eval 1 : ℚ) : ℝ) := by
    have hs : HasSum v (∑ n ∈ range (p.natDegree + 1), v n) :=
      hasSum_sum_of_ne_finset_zero hv₀
    simpa [v, Polynomial.eval_eq_sum_range] using hs
  have hv' : Summable (fun n ↦ ‖v n‖) :=
    (hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hv₀ n hn, norm_zero]).summable
  have hterm (n : ℕ) :
      ((((operator a)^[n] p).eval 0 : ℚ) : ℝ) / (n.factorial : ℝ) =
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, u kl.1 * v kl.2 := by
    calc
      _ = (((((operator a)^[n] p).eval 0 / (n.factorial : ℚ)) : ℚ) : ℝ) := by norm_cast
      _ = ((PowerSeries.coeff n (exponential a * (p : Series)) : ℚ) : ℝ) := by
        rw [operator_jet_div_factorial_eq_coeff]
      _ = _ := by
        rw [PowerSeries.coeff_mul]
        simp [u, v, Polynomial.coeff_coe]
  simp_rw [hterm]
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hu' hv').of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu' hv', hu.tsum_eq, hv.tsum_eq]
    at hs
  exact hs

/-- Taylor expansion after a fixed number of applications of the conjugated operator. -/
theorem hasSum_exponential_operator_jet_shift (a : ℚ) (p : Polynomial ℚ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((((operator a)^[n + k] p).eval 0 : ℚ) : ℝ) / (n.factorial : ℝ))
      (Real.exp (a : ℝ) * ((((operator a)^[k] p).eval 1 : ℚ) : ℝ)) := by
  simpa only [Function.iterate_add_apply] using
    hasSum_exponential_operator_jet a ((operator a)^[k] p)

/-- Taylor expansion at one after applying a row to the diagonal exponential system. -/
theorem hasSum_row_operator_jet_shift {ι : Type*} [Fintype ι] (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (r : ι → ℚ) (k : ℕ) :
    HasSum (fun n : ℕ ↦
      ((∑ i, r i * vectorJet a p (n + k) 0 i : ℚ) : ℝ) / (n.factorial : ℝ))
      (∑ i, (r i : ℝ) * (Real.exp (a i : ℝ) * (vectorJet a p k 1 i : ℝ))) := by
  have h := hasSum_sum (s := (univ : Finset ι)) fun i _ ↦
    (hasSum_exponential_operator_jet_shift (a i) (p i) k).mul_left (r i : ℝ)
  convert h using 1
  · funext n
    simp only [Rat.cast_sum, Rat.cast_mul, vectorJet, vectorOperator_iterate_apply, sum_div,
      mul_div_assoc]
  · simp only [vectorJet, vectorOperator_iterate_apply]

/-- The discrete-box Taylor identity for a rational row represented by exponential rows. -/
theorem discrete_box_taylor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (y : ι → ℚ) (f : κ → ι → ℚ) (z : κ → ℝ)
    (h : ∀ v : ι → ℚ, ((∑ i, y i * v i : ℚ) : ℝ) =
      ∑ j, z j * ∑ i, (f j i : ℝ) * (Real.exp (a i : ℝ) * (v i : ℝ))) (k : ℕ) :
    ((∑ i, y i * vectorJet a p k 1 i : ℚ) : ℝ) =
      ∑ j, z j * ∑' n : ℕ,
        ((∑ i, f j i * vectorJet a p (n + k) 0 i : ℚ) : ℝ) / (n.factorial : ℝ) := by
  rw [h]
  exact sum_congr rfl fun j _ ↦ congrArg (z j * ·)
    (hasSum_row_operator_jet_shift a p (f j) k).tsum_eq.symm

end Differential

/-- A coefficient in the divided-power basis `X^j / j!`. -/
def dividedPowerCoeff (p : Polynomial ℚ) (j : ℕ) : ℚ :=
  (j.factorial : ℚ) * p.coeff j

theorem dividedPowerCoeff_derivative_add (a : ℚ) (p : Polynomial ℚ) (j : ℕ) :
    dividedPowerCoeff (p.derivative + a • p) j =
      dividedPowerCoeff p (j + 1) + a * dividedPowerCoeff p j := by
  simp only [dividedPowerCoeff, Polynomial.coeff_add, Polynomial.coeff_derivative,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

/-- The integer divided-power coefficients of the iterates of `∂ + a`. -/
def integerJet (a : ℤ) (v : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => v
  | k + 1 => fun j => integerJet a v k (j + 1) + a * integerJet a v k j

theorem dividedPowerCoeff_iterate_eq_integerJet (a : ℤ) (p : Polynomial ℚ)
    (v : ℕ → ℤ) (hv : ∀ j, dividedPowerCoeff p j = v j) (k j : ℕ) :
    dividedPowerCoeff ((fun q : Polynomial ℚ => q.derivative + (a : ℚ) • q)^[k] p) j =
      (integerJet a v k j : ℚ) := by
  induction k generalizing j with
  | zero => exact hv j
  | succ k ih =>
    rw [Function.iterate_succ_apply', dividedPowerCoeff_derivative_add, ih, ih, integerJet]
    push_cast
    rfl

theorem integerJet_abs_le {a : ℤ} {v : ℕ → ℤ} {H G : ℕ}
    (ha : |a| ≤ (G : ℤ)) (hv : ∀ j, |v j| ≤ (H : ℤ)) (k j : ℕ) :
    |integerJet a v k j| ≤ ((H * (G + 1)^k : ℕ) : ℤ) := by
  induction k generalizing j with
  | zero => simpa [integerJet] using hv j
  | succ k ih =>
    simp only [integerJet, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at *
    calc
      _ ≤ |integerJet a v k (j + 1)| + |a| * |integerJet a v k j| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ (H : ℤ) * (G + 1)^k + G * (H * (G + 1)^k) :=
        add_le_add (ih _) (mul_le_mul ha (ih _) (abs_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by rw [pow_succ]; ring

/-- The origin vanishing removes low-order terms from the weighted Taylor series. -/
theorem weighted_taylor_tail {ι : Type*} [Fintype ι] (b : ι → ℕ) (z : ι → ℝ)
    (jet : ι → ℕ → ℝ) (P S k : ℕ) {t M H A : ℝ}
    (ht : 1 ≤ t) (hM : 0 ≤ M) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hz : ∀ j, t^P * |z j| ≤ M * t^(S * b j))
    (hzero : ∀ j i, i < S * b j → jet j i = 0)
    (hjet : ∀ j i, |jet j i| ≤ H * A^i) :
    t^P * |∑ j, z j * ∑' i : ℕ, jet j (i + k) / (i.factorial : ℝ)| ≤
      (Fintype.card ι : ℝ) * M * H * (A * t)^k * Real.exp (A * t) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hseries : HasSum (fun i : ℕ => (A * t)^i / (i.factorial : ℝ)) (Real.exp (A * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hrow (j : ι) : |∑' i : ℕ, (t^P * z j) * (jet j (i + k) / (i.factorial : ℝ))| ≤
      (M * H * (A * t)^k) * Real.exp (A * t) := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hseries.mul_left (M * H * (A * t)^k))
    intro i
    by_cases hi : i + k < S * b j
    · rw [hzero _ _ hi, zero_div, mul_zero, norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht₀ _), abs_div,
        abs_of_nonneg (Nat.cast_nonneg i.factorial : (0 : ℝ) ≤ i.factorial),
        ← mul_div_assoc, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc
        t^P * |z j| * |jet j (i + k)| ≤ (M * t^(S * b j)) * (H * A^(i + k)) :=
          mul_le_mul (hz j) (hjet j _) (abs_nonneg _) (by positivity)
        _ ≤ (M * t^(i + k)) * (H * A^(i + k)) := by
          gcongr
          exact Nat.le_of_not_gt hi
        _ = M * H * (A * t)^k * (A * t)^i := by
          simp only [pow_add, mul_pow]
          ring
  rw [← abs_of_nonneg (pow_nonneg ht₀ P), ← abs_mul, Finset.mul_sum]
  calc
    _ ≤ ∑ j, |t^P * (z j * ∑' i : ℕ, jet j (i + k) / (i.factorial : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, (M * H * (A * t)^k) * Real.exp (A * t) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc, ← tsum_mul_left]
      exact hrow j
    _ = _ := by simp; ring

/-- Multiplication by the degree factorial clears an integer divided-power expansion at one. -/
theorem factorial_mul_dividedPower_integral (n : ℕ) (v : Fin (n + 1) → ℤ) :
    ∃ z : ℤ, (n.factorial : ℚ) * (∑ i, (v i : ℚ) / (i.val.factorial : ℚ)) = z := by
  refine ⟨∑ i, (n.factorial / i.val.factorial : ℕ) * v i, ?_⟩
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (n.factorial : ℚ) * ((v i : ℚ) / (i.val.factorial : ℚ)) =
    ((n.factorial / i.val.factorial : ℕ) : ℚ) * (v i : ℚ)
  have hdvd := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ i.isLt)
  have hd : ((n.factorial / i.val.factorial : ℕ) : ℚ) * (i.val.factorial : ℚ) = n.factorial := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hd₀ : (i.val.factorial : ℚ) ≠ 0 := by positivity
  have he := (eq_div_iff hd₀).mpr hd
  rw [he]
  ring

/-- An integral jet through the degree of a polynomial gives an integral factorial-scaled
value at one. -/
theorem factorial_mul_eval_one_integral (p : Polynomial ℚ) (n : ℕ)
    (hdegree : p.natDegree ≤ n) (hcoeff : ∀ j : Fin (n + 1),
      ∃ v : ℤ, dividedPowerCoeff p j = v) :
    ∃ z : ℤ, (n.factorial : ℚ) * p.eval 1 = z := by
  choose v hv using hcoeff
  have hcoeff' (j : Fin (n + 1)) : p.coeff j = (v j : ℚ) / (j.val.factorial : ℚ) := by
    apply (eq_div_iff (by positivity : (j.val.factorial : ℚ) ≠ 0)).mpr
    simpa only [dividedPowerCoeff, mul_comm] using hv j
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegree)]
  simp only [one_pow, mul_one]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [hcoeff']
  exact factorial_mul_dividedPower_integral n v

/-- Clearing the degree factorial gives an integer after applying any integral row to the
differential jet at one. -/
theorem factorial_mul_terminal_row_integral {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (p : ι → Polynomial ℚ) (y : ι → ℤ) (n k : ℕ)
    (hdeg : ∀ i, (p i).natDegree ≤ n)
    (hcoeff : ∀ i j, ∃ v : ℤ, dividedPowerCoeff (p i) j = v) :
    ∃ z : ℤ, (n.factorial : ℚ) * Differential.rowForm (fun i => (y i : ℚ))
      (Differential.vectorJet (fun i => (a i : ℚ)) p k 1) = z := by
  choose v hv using hcoeff
  have hint (i : ι) : ∃ z : ℤ,
      (n.factorial : ℚ) * (((Differential.operator (a i : ℚ))^[k] (p i)).eval 1) = z := by
    apply factorial_mul_eval_one_integral
    · exact (Differential.operator_iterate_natDegree_le _ _ _).trans (hdeg i)
    · intro j
      exact ⟨integerJet (a i) (v i) k j,
        dividedPowerCoeff_iterate_eq_integerJet (a i) (p i) (v i) (hv i) k j⟩
  choose z hz using hint
  refine ⟨∑ i, y i * z i, ?_⟩
  simp only [Differential.rowForm_apply, Differential.vectorJet,
    Differential.vectorOperator_iterate_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hz]
  ring

private theorem origin_row_jet_abs_le {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (p : ι → Polynomial ℚ) (f : ι → ℤ) (G F H k : ℕ)
    (hA : ∀ i, |a i| ≤ (G : ℤ)) (hF : ∑ i, |f i| ≤ (F : ℤ))
    (hcoeff : ∀ i j, ∃ v : ℤ, dividedPowerCoeff (p i) j = v ∧ |v| ≤ (H : ℤ)) :
    |Differential.rowForm (fun i => (f i : ℚ)) (Differential.vectorJet (fun i => (a i : ℚ))
      p k 0)| ≤ (F : ℚ) * H * (G + 1)^k := by
  choose v hv using hcoeff
  have hjet (i : ι) : |Differential.vectorJet (fun i => (a i : ℚ)) p k 0 i| ≤
      (H : ℚ) * (G + 1)^k := by
    have he := dividedPowerCoeff_iterate_eq_integerJet (a i) (p i) (v i)
      (fun j => (hv i j).1) k 0
    have he' : Differential.vectorJet (fun i => (a i : ℚ)) p k 0 i =
        (integerJet (a i) (v i) k 0 : ℚ) := by
      rw [Differential.vectorJet, Differential.vectorOperator_iterate_apply, ← Polynomial.coeff_zero_eq_eval_zero]
      change ((fun q : Polynomial ℚ => q.derivative + (a i : ℚ) • q)^[k] (p i)).coeff 0 = _
      simpa only [dividedPowerCoeff, Nat.factorial_zero, Nat.cast_one, one_mul] using he
    rw [he']
    exact_mod_cast integerJet_abs_le (hA i) (fun j => (hv i j).2) k 0
  have hF' : ∑ i, |(f i : ℚ)| ≤ (F : ℚ) := by exact_mod_cast hF
  rw [Differential.rowForm_apply]
  calc
    _ ≤ ∑ i, |(f i : ℚ) * Differential.vectorJet (fun i => (a i : ℚ)) p k 0 i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(f i : ℚ)| * ((H : ℚ) * (G + 1)^k) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hjet i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hF' (by positivity)

/-- An integral value of absolute value strictly below one vanishes after clearing
a nonzero denominator. -/
theorem eq_zero_of_factorial_mul_integral {n : ℕ} {x : ℝ}
    (hi : ∃ z : ℤ, (n.factorial : ℝ) * x = z)
    (hbound : (n.factorial : ℝ) * |x| < 1) : x = 0 := by
  obtain ⟨z, hz⟩ := hi
  have h₀ : (0 : ℝ) < n.factorial := by positivity
  have hsmall : |z| < 1 := by
    have h : |(z : ℝ)| < 1 := by
      rw [← hz, abs_mul, abs_of_nonneg h₀.le]
      exact hbound
    exact_mod_cast h
  have hz₀ : z = 0 := by
    have := abs_lt.mp hsmall
    omega
  rw [hz₀, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left h₀.ne'

/-- An integer threshold using `3 ^ A` as an upper bound for `exp A`. -/
def endpointThreshold (m N K A L C : ℕ) : ℕ :=
  max (startingScale m) (Nat.pow N N * Nat.pow A K * Nat.pow 3 A * L * (1 + C) + 1)

/-- The slope strictly below the box weight leaves a full extra power of the scale after
clearing denominators and imposing the terminal jet conditions. -/
theorem endpoint_exponent_budget {m num den B t : ℕ} (h : num < den * B) :
    (degreeMultiplier m num + endpointMultiplier m) * t + t ≤
      originMultiplier m den * t * B := by
  have h₁ := Nat.mul_le_mul_left (4 * (m + 1)^3) (Nat.succ_le_of_lt h)
  have h₂ : m + 2 * m^2 + 1 + 2 ≤ 4 * (m + 1)^3 := by
    calc
      _ ≤ 4 * m^3 + 12 * m^2 + 12 * m + 4 := by omega
      _ = _ := by ring
  have h₃ : degreeMultiplier m num + endpointMultiplier m + 1 ≤ originMultiplier m den * B := by
    simp only [degreeMultiplier, endpointMultiplier, originMultiplier, Nat.pow_eq]
    have hleft : 4 * num * (m + 1)^3 + 1 + (m + 2 * m^2 + 1) + 1 ≤
        4 * (m + 1)^3 * (num + 1) := by
      rw [mul_add, mul_one]
      have he : 4 * num * (m + 1)^3 = 4 * (m + 1)^3 * num := by ring
      rw [he]
      omega
    refine hleft.trans (h₁.trans_eq ?_)
    ring
  calc
    _ = (degreeMultiplier m num + endpointMultiplier m + 1) * t := by ring
    _ ≤ (originMultiplier m den * B) * t := Nat.mul_le_mul_right _ h₃
    _ = _ := by ring

/-- The Taylor bound is strictly below one after clearing the degree factorial. -/
theorem endpoint_factorial_bound {P N K k t A L : ℕ} {C x : ℝ}
    (ht : 1 ≤ t) (hA : 1 ≤ A) (hC : 0 ≤ C) (hk : k ≤ K * t)
    (hbudget : (N + K) * t + t ≤ P)
    (hscale : (N : ℝ)^N * (A : ℝ)^K * 3^A * (L : ℝ) * (1 + C) < (t : ℝ))
    (hTaylor : (t : ℝ)^P * |x| ≤
      C * (L : ℝ)^t * ((A : ℝ) * t)^k * Real.exp ((A : ℝ) * t)) :
    ((N * t).factorial : ℝ) * |x| < 1 := by
  let T := (N : ℝ)^N * (A : ℝ)^K * 3^A * (L : ℝ) * (1 + C)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := zero_lt_one.trans_le ht'
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAt : (1 : ℝ) ≤ (A : ℝ) * t := one_le_mul_of_one_le_of_one_le hA' ht'
  have hfact : ((N * t).factorial : ℝ) ≤ ((N : ℝ)^N)^t * (t : ℝ)^(N * t) := by
    have h : ((N * t).factorial : ℝ) ≤ ((N : ℝ) * t)^(N * t) := by
      exact_mod_cast Nat.factorial_le_pow (N * t)
    simpa only [mul_pow, pow_mul (N : ℝ)] using h
  have hpoly : ((A : ℝ) * t)^k ≤ ((A : ℝ)^K)^t * (t : ℝ)^(K * t) := by
    simpa only [mul_pow, pow_mul (A : ℝ)] using pow_le_pow_right₀ hAt hk
  have hexp : Real.exp ((A : ℝ) * t) ≤ ((3 : ℝ)^A)^t := by
    rw [Real.exp_mul_natCast, show (A : ℝ) = (A : ℝ) * 1 by rw [mul_one], Real.exp_natCast_mul]
    gcongr
    exact Real.exp_one_lt_three.le
  have hCt : C ≤ (1 + C)^t := by
    calc
      _ ≤ (1 + C)^1 := by linarith [pow_one (1 + C)]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) ht
  have hbound : (t : ℝ)^P * (((N * t).factorial : ℝ) * |x|) ≤
      (t : ℝ)^((N + K) * t) * T^t := calc
    _ = ((N * t).factorial : ℝ) * ((t : ℝ)^P * |x|) := by ring
    _ ≤ (((N : ℝ)^N)^t * (t : ℝ)^(N * t)) *
        ((1 + C)^t * (L : ℝ)^t * (((A : ℝ)^K)^t * (t : ℝ)^(K * t)) *
          ((3 : ℝ)^A)^t) := by
      refine mul_le_mul hfact (hTaylor.trans ?_) (by positivity) (by positivity)
      gcongr
    _ = _ := by
      dsimp [T]
      simp only [add_mul, pow_add, mul_pow]
      ring
  have hstrict : (t : ℝ)^((N + K) * t) * T^t < (t : ℝ)^P := by
    calc
      _ < (t : ℝ)^((N + K) * t) * (t : ℝ)^t :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hscale (by positivity) (by omega))
          (pow_pos ht₀ _)
      _ = (t : ℝ)^((N + K) * t + t) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ ht' hbudget
  have hb := hbound.trans_lt hstrict
  apply (mul_lt_mul_iff_of_pos_left (pow_pos ht₀ P)).mp
  simpa only [mul_one] using hb

/-- A discrete box forces all prescribed terminal jets of an integral auxiliary polynomial
to vanish once the explicit factorial threshold is met. -/
theorem terminal_jets_zero_of_discrete_box {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℤ) (p : ι → Polynomial ℚ) (f : κ → ι → ℤ) (y : ι → ℤ)
    (b : κ → ℕ) (z : κ → ℝ) (G F H L P S N K t C : ℕ) (M : ℝ)
    (ht : 1 ≤ t) (hM : 0 ≤ M) (hA : ∀ i, |a i| ≤ (G : ℤ))
    (hF : ∀ j, ∑ i, |f j i| ≤ (F : ℤ))
    (hC : (Fintype.card κ : ℝ) * M * F * H ≤ C)
    (hscale : endpointThreshold (Fintype.card ι) N K (G + 1) L C ≤ t)
    (hbudget : (N + K) * t + t ≤ P)
    (hdegree : ∀ i, (p i).natDegree ≤ N * t)
    (hcoeff : ∀ i j, ∃ v : ℤ, dividedPowerCoeff (p i) j = v ∧ |v| ≤ (H * L^t : ℕ))
    (hjet : ∀ j k, k < S * b j → Differential.rowForm (fun i => (f j i : ℚ))
      (Differential.vectorJet (fun i => (a i : ℚ)) p k 0) = 0)
    (hrep : ∀ v : ι → ℝ, ∑ i, (y i : ℝ) * v i =
      ∑ j, z j * ∑ i, (f j i : ℝ) * (Real.exp (a i : ℝ) * v i))
    (hz : ∀ j, (t : ℝ)^P * |z j| ≤ M * (t : ℝ)^(S * b j)) :
    ∀ k < K * t, Differential.rowForm (fun i => (y i : ℚ))
      (Differential.vectorJet (fun i => (a i : ℚ)) p k 1) = 0 := by
  intro k hk
  let aQ : ι → ℚ := fun i => (a i : ℚ)
  let fQ : κ → ι → ℚ := fun j i => (f j i : ℚ)
  let yQ : ι → ℚ := fun i => (y i : ℚ)
  let jet (j : κ) (i : ℕ) : ℝ :=
    (Differential.rowForm (fQ j) (Differential.vectorJet aQ p i 0) : ℚ)
  let x : ℝ := (Differential.rowForm yQ (Differential.vectorJet aQ p k 1) : ℚ)
  have hrep' (v : ι → ℚ) : ((∑ i, yQ i * v i : ℚ) : ℝ) =
      ∑ j, z j * ∑ i, (fQ j i : ℝ) * (Real.exp (aQ i : ℝ) * (v i : ℝ)) := by
    simpa [aQ, fQ, yQ] using hrep (fun i => (v i : ℝ))
  have hTaylor : x = ∑ j, z j * ∑' i : ℕ, jet j (i + k) / (i.factorial : ℝ) := by
    simpa only [x, jet, Differential.rowForm_apply] using
      Differential.discrete_box_taylor aQ p yQ fQ z hrep' k
  have hzero (j i) (hi : i < S * b j) : jet j i = 0 := by
    simp only [jet, fQ, aQ, hjet j i hi, Rat.cast_zero]
  have hmajor (j i) : |jet j i| ≤ ((F : ℝ) * H * (L : ℝ)^t) * ((G : ℝ) + 1)^i := by
    have hh := origin_row_jet_abs_le a p (f j) G F (H * L^t) i hA (hF j) hcoeff
    convert (Rat.cast_le (K := ℝ)).mpr hh using 1 <;>
      simp [jet, fQ, aQ, mul_assoc]
  have htail := weighted_taylor_tail b z jet P S k (by exact_mod_cast ht) hM
    (by positivity) (by positivity) hz hzero hmajor
  rw [← hTaylor] at htail
  have htail' : (t : ℝ)^P * |x| ≤ ((Fintype.card κ : ℝ) * M * F * H) *
      (L : ℝ)^t * (((G + 1 : ℕ) : ℝ) * t)^k * Real.exp (((G + 1 : ℕ) : ℝ) * t) := by
    push_cast
    convert htail using 1
    ring
  have hs : N^N * (G + 1)^K * 3^(G + 1) * L * (1 + C) < t :=
    (le_max_right _ _).trans hscale
  have hscale' : (N : ℝ)^N * ((G + 1 : ℕ) : ℝ)^K * 3^(G + 1) * (L : ℝ) *
      (1 + (Fintype.card κ : ℝ) * M * F * H) < (t : ℝ) := by
    have hh : (N : ℝ)^N * ((G + 1 : ℕ) : ℝ)^K * 3^(G + 1) * (L : ℝ) *
        (1 + (C : ℝ)) < (t : ℝ) := by exact_mod_cast hs
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add_right hC _) (by positivity)) hh
  have hlattice : ∃ w : ℤ, ((N * t).factorial : ℝ) * x = w := by
    obtain ⟨w, hw⟩ := factorial_mul_terminal_row_integral a p y (N * t) k hdegree
      (fun i j => (hcoeff i j).imp fun _ => And.left)
    exact ⟨w, by simpa [x, aQ, yQ] using congrArg (fun q : ℚ => (q : ℝ)) hw⟩
  have hx := eq_zero_of_factorial_mul_integral hlattice
    (endpoint_factorial_bound ht (Nat.succ_pos G) (by positivity) hk.le hbudget hscale' htail')
  simpa only [x, Rat.cast_eq_zero] using hx

/-- Sufficient terminal vanishing at the minimum slope forces the terminal row to kill the
entire coefficient-orbit span. -/
theorem annihilates_orbitSpan_of_terminal_jets {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (f : κ → ι → ℚ) (b : κ → ℕ)
    (B R N t : ℕ) (hN : 0 < N) (ht : 0 < t) (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (Differential.rowForm ∘ f)) = ⊤)
    (hdeg : ∀ i, (p i).natDegree ≤ N * t)
    (hjets : ∀ j k, k < R * t * b j → Differential.rowForm (f j)
      (Differential.vectorJet a p k 0) = 0)
    (hcost : let W := Differential.orbitSpan a p
      R * filtrationCost (Differential.rowForm ∘ f) b B W = (N - 1) * Module.finrank ℚ W)
    (y : ι → ℚ) (hterminal : ∀ k < endpointMultiplier (Fintype.card ι) * t,
      Differential.rowForm y (Differential.vectorJet a p k 1) = 0) :
    ∀ w ∈ Differential.orbitSpan a p, Differential.rowForm y w = 0 := by
  let W := Differential.orbitSpan a p
  let h := Module.finrank ℚ W
  let m := Fintype.card ι
  let c := filtrationCost (Differential.rowForm ∘ f) b B W
  have hcost' : R * c = (N - 1) * h := hcost
  have hm : h ≤ m := by simpa [h, m] using W.finrank_le
  intro w hw
  by_contra hnonzero
  have hbound : R * t * c + endpointMultiplier m * t ≤ h * (N * t) + 2 * h^2 :=
    Differential.weighted_two_point_order a p f b B (R * t) (N * t)
      hb hspan hdeg hjets y _ ⟨w, hw, hnonzero⟩ hterminal
  have hRc : R * t * c = (N - 1) * h * t := by
    rw [show R * t * c = (R * c) * t by ring, hcost']
  have hNt : h * (N * t) = (N - 1) * h * t + h * t := calc
    _ = h * (((N - 1) + 1) * t) := by rw [show N - 1 + 1 = N by omega]
    _ = _ := by ring
  have hs : h + 2 * h^2 < endpointMultiplier m := by
    have hpow := Nat.pow_le_pow_left hm 2
    simp only [endpointMultiplier, Nat.pow_eq]
    omega
  have ht' : 2 * h^2 ≤ (2 * h^2) * t := by
    have ht₁ : 1 ≤ t := ht
    simpa only [mul_one] using Nat.mul_le_mul_left (2 * h^2) ht₁
  have hlt : h * t + 2 * h^2 < endpointMultiplier m * t := calc
    _ ≤ h * t + (2 * h^2) * t := Nat.add_le_add_left ht' _
    _ = (h + 2 * h^2) * t := (add_mul ..).symm
    _ < _ := Nat.mul_lt_mul_of_pos_right hs ht
  rw [hRc, hNt] at hbound
  omega

/-- The discrete box for integral rows with diagonal eigenvalues `-a i`. -/
def InDiscreteBox {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (f : κ → ι → ℤ) (b : κ → ℕ) (B R t : ℕ) (M : ℝ) (y : ι → ℤ) : Prop :=
  ∃ z : κ → ℝ,
    (∀ v : ι → ℝ, ∑ i, (y i : ℝ) * v i =
      ∑ j, z j * ∑ i, (f j i : ℝ) * (Real.exp (-(a i : ℝ)) * v i)) ∧
    ∀ j, (t : ℝ)^(R * t * B) * |z j| ≤ M * (t : ℝ)^(R * t * b j)

/-- The origin, coefficient-height, and cost conditions on a bounded auxiliary polynomial. -/
structure BoundedAuxiliary {ι κ : Type*} [Fintype ι]
    (a : ι → ℕ) (f : κ → ι → ℤ) (b : κ → ℕ) (T R N t H L : ℕ)
    (p : ι → Polynomial ℚ) : Prop where
  degree : ∀ i, (p i).natDegree ≤ N * t
  integralCoefficients : ∀ i j, ∃ v : ℤ, dividedPowerCoeff (p i) j = v ∧ |v| ≤ (H * L^t : ℕ)
  origin : ∀ j k, k < R * t * b j → Differential.rowForm (fun i => (f j i : ℚ))
    (Differential.vectorJet (fun i => -(a i : ℚ)) p k 0) = 0
  cost : let W := Differential.orbitSpan (fun i => -(a i : ℚ)) p
    R * filtrationCost (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b T W =
      (N - 1) * Module.finrank ℚ W

/-- A family of bounded auxiliaries spanning `U` gives the uniform discrete box conclusion. -/
theorem discrete_box_annihilates_of_spanning_auxiliaries {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] (a : ι → ℕ) (f : κ → ι → ℤ) (b : κ → ℕ)
    (B T G F H L num den : ℕ) (hnum : num < den * B)
    (hb : ∀ j, b j ≤ T) (hA : ∀ i, a i ≤ G) (hF : ∀ j, ∑ i, |f j i| ≤ (F : ℤ))
    (hspan : Submodule.span ℚ (Set.range (fun j => Differential.rowForm
      (fun i => (f j i : ℚ)))) = ⊤)
    (U : Submodule ℚ (ι → ℚ))
    (haux : ∀ t ≥ startingScale (Fintype.card ι),
      U ≤ ⨆ p : {p // BoundedAuxiliary a f b T (originMultiplier (Fintype.card ι) den)
        (degreeMultiplier (Fintype.card ι) num) t H L p},
        Differential.orbitSpan (fun i => -(a i : ℚ)) p.val)
    (M : ℝ) (hM : 0 ≤ M) :
    let m := Fintype.card ι
    let R := originMultiplier m den
    let N := degreeMultiplier m num
    let K := endpointMultiplier m
    let C := ⌈(Fintype.card κ : ℝ) * M * F * H⌉₊
    ∀ t ≥ endpointThreshold m N K (G + 1) L C,
      ∀ y : ι → ℤ, InDiscreteBox a f b B R t M y →
        ∀ w ∈ U, Differential.rowForm (fun i => (y i : ℚ)) w = 0 := by
  dsimp only
  let m := Fintype.card ι
  let R := originMultiplier m den
  let N := degreeMultiplier m num
  let K := endpointMultiplier m
  let C := ⌈(Fintype.card κ : ℝ) * M * F * H⌉₊
  intro t ht y hy
  change endpointThreshold m N K (G + 1) L C ≤ t at ht
  obtain ⟨z, hrepr, hsize⟩ := hy
  have ht₀ : startingScale m ≤ t := (le_max_left _ _).trans ht
  have ht₁ : 0 < t := by
    have hm : 0 < m := Fintype.card_pos
    exact (show 0 < startingScale m by simp only [startingScale, Nat.pow_eq]; positivity).trans_le ht₀
  have hfinal : U ≤ LinearMap.ker (Differential.rowForm (fun i => (y i : ℚ))) := by
    refine (haux t ht₀).trans (iSup_le fun p => ?_)
    have ha : ∀ i, |(-(a i : ℤ))| ≤ (G : ℤ) := by
      intro i
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hA i
    have hterminal : ∀ k < K * t, Differential.rowForm (fun i => (y i : ℚ))
        (Differential.vectorJet (fun i => -(a i : ℚ)) p.val k 1) = 0 := by
      simpa only [Int.cast_neg, Int.cast_natCast] using
        terminal_jets_zero_of_discrete_box (fun i => -(a i : ℤ)) p.val f y b z G F H L
          (R * t * B) (R * t) N K t C M ht₁ hM ha hF (Nat.le_ceil _) ht
          (endpoint_exponent_budget hnum) p.property.degree p.property.integralCoefficients
          (by simpa only [Int.cast_neg, Int.cast_natCast] using p.property.origin)
          (by simpa only [Int.cast_neg, Int.cast_natCast] using hrepr) hsize
    intro w hw
    exact annihilates_orbitSpan_of_terminal_jets (fun i => -(a i : ℚ)) p.val
      (fun j i => (f j i : ℚ)) b T R N t (by dsimp [N, degreeMultiplier]; omega) ht₁ hb
      hspan p.property.degree p.property.origin p.property.cost (fun i => (y i : ℚ)) hterminal w hw
  exact fun w hw => hfinal hw

namespace Differential

open Finset

/-- Bounded integral coefficient arrays give integral divided-power coefficients with a height bound. -/
theorem dividedPowerPolynomial_integralCoefficients {α : Type*} (r d E X : ℕ)
    (u : Fin r → α → ℤ) (v : Fin r × Fin (d + 1) → ℤ)
    (hu : ∀ l i, |u l i| ≤ (E : ℤ)) (hv : ∀ col, |v col| ≤ (X : ℤ)) (i : α) (j : ℕ) :
    ∃ z : ℤ,
      dividedPowerCoeff (dividedPowerPolynomial d u (fun col ↦ (v col : ℚ)) i) j = (z : ℚ) ∧
        |z| ≤ (r * E * X : ℕ) := by
  by_cases hj : j ≤ d
  · let k : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    refine ⟨∑ l, v (l, k) * u l i, ?_, ?_⟩
    · change (k.val.factorial : ℚ) *
          (dividedPowerPolynomial d u (fun col ↦ (v col : ℚ)) i).coeff k.val = _
      rw [dividedPowerPolynomial_coeff, Finset.mul_sum, Int.cast_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [Int.cast_mul]
      have hk : (k.val.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    · calc
        _ ≤ ∑ l, |v (l, k) * u l i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin r, (X : ℤ) * (E : ℤ) := by
          apply sum_le_sum
          intro l _
          rw [abs_mul]
          exact mul_le_mul (hv _) (hu _ _) (abs_nonneg _) (by positivity)
        _ = _ := by simp [mul_left_comm, mul_comm]
  · refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
    have hd := dividedPowerPolynomial_natDegree_le d u (fun col ↦ (v col : ℚ)) i
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_of_not_ge hj))
    simp [dividedPowerCoeff, hc]

/-- A single coefficient bound, raised to the scale, controls every origin matrix entry. -/
theorem originConstraint_entry_abs_le_scale {α β κ : Type*} [Fintype α]
    (d R t B G F E : ℕ) (a : α → ℤ) (u : β → α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ)
    (ht : 1 ≤ t) (hF₀ : 1 ≤ F) (hE₀ : 1 ≤ E) (hb : ∀ j, b j ≤ B)
    (hF : ∀ j, ∑ i, |f j i| ≤ (F : ℤ)) (hu : ∀ l i, |u l i| ≤ (E : ℤ))
    (hA : ∀ i, |a i| ≤ (G : ℤ))
    (row : Σ j : κ, Fin (R * t * b j)) (col : β × Fin (d + 1)) :
    |originConstraintMatrix d (R * t) a u f b row col| ≤
      ((F * E * (G + 1) ^ (R * B)) ^ t : ℕ) := by
  push_cast
  have hk : row.2.val ≤ (R * B) * t := by
    rw [show R * B * t = R * t * B by ring]
    exact row.2.isLt.le.trans (Nat.mul_le_mul_left _ (hb row.1))
  have hraw := originConstraint_entry_abs_le d (R * t) a u f b row col
    (F : ℤ) (E : ℤ) (G : ℤ) (hF row.1) (hu col.1) (by positivity) hA (by positivity)
  have hFE : (1 : ℤ) ≤ (F : ℤ) * (E : ℤ) := by exact_mod_cast Nat.mul_pos hF₀ hE₀
  have hFEP : (F : ℤ) * (E : ℤ) ≤ ((F : ℤ) * (E : ℤ)) ^ t := by
    simpa only [pow_one] using pow_le_pow_right₀ hFE ht
  let P := ((G : ℤ) + 1) ^ (R * B)
  calc
    _ ≤ (F : ℤ) * (E : ℤ) * ((G : ℤ) + 1) ^ row.2.val := hraw
    _ ≤ (F : ℤ) * (E : ℤ) * ((G : ℤ) + 1) ^ ((R * B) * t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) hk) (by positivity)
    _ = (F : ℤ) * (E : ℤ) * P ^ t := by simp [P, pow_mul]
    _ ≤ ((F : ℤ) * (E : ℤ)) ^ t * P ^ t :=
      mul_le_mul_of_nonneg_right hFEP (by dsimp [P]; positivity)
    _ = _ := (mul_pow ..).symm

end Differential

/-- Base of the coefficient height bound for the small integral auxiliary solutions. -/
def auxiliarySolutionBase (r N R G F E T : ℕ) : ℕ :=
  smallSolutionBase (2 * (2 * r * (N + 1) + 1) * (F * E * Nat.pow (G + 1) (R * T))) (r * (N - 1))

/-- At the minimum slope, the bounded auxiliary polynomials span the fixed minimizer at
every scale at least `4m²`. -/
theorem boundedAuxiliaries_span {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] (a : α → ℕ) (f : κ → α → ℤ) (b : κ → ℕ)
    (T G F E num den : ℕ) (hF₀ : 1 ≤ F) (hE : 1 ≤ E)
    (hA : ∀ i, a i ≤ G) (hF : ∀ j, ∑ i, |f j i| ≤ (F : ℤ)) (hb : ∀ j, b j ≤ T)
    (hspan : Submodule.span ℚ (Set.range fun j => Differential.rowForm
      (fun i => (f j i : ℚ))) = ⊤)
    (U : Submodule ℚ (α → ℚ)) (hU : U ≠ ⊥) (hstable : Stable (diagonal a) U)
    (hden : den = Module.finrank ℚ U)
    (hnum : num = filtrationCost (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b T U)
    (hmin : ∀ W : Submodule ℚ (α → ℚ), Stable (diagonal a) W → W ≠ ⊥ →
      (num : ℚ) / den ≤ slope (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b T W)
    (hmax : ∀ W : Submodule ℚ (α → ℚ), Stable (diagonal a) W → W ≠ ⊥ →
      slope (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b T W = (num : ℚ) / den →
      W ≤ U)
    (basis : Module.Basis (Fin (Module.finrank ℚ U)) ℚ U)
    (u : Fin (Module.finrank ℚ U) → α → ℤ)
    (hu : ∀ j i, (basis j).val i = (u j i : ℚ)) (huE : ∀ j i, |u j i| ≤ (E : ℤ)) :
    let m := Fintype.card α
    let R := originMultiplier m den
    let N := degreeMultiplier m num
    let r := Module.finrank ℚ U
    let L := auxiliarySolutionBase r N R G F E T
    ∀ t ≥ startingScale m,
      U ≤ ⨆ p : {p // BoundedAuxiliary a f b T R N t (r * E) L p},
        Differential.orbitSpan (fun i => -(a i : ℚ)) p.val := by
  classical
  let m := Fintype.card α
  let R := originMultiplier m den
  let N := degreeMultiplier m num
  let r := Module.finrank ℚ U
  let L := auxiliarySolutionBase r N R G F E T
  let C₀ := F * E * (G + 1)^(R * T)
  let aZ (i : α) : ℤ := -(a i : ℤ)
  let aQ (i : α) : ℚ := -(a i : ℚ)
  let g (j : κ) := Differential.rowForm fun i => (f j i : ℚ)
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => hU ((Submodule.finrank_eq_zero).mp h)
  have hrm : r ≤ m := by simpa [r, m] using U.finrank_le
  have hden₀ : 0 < den := by rw [hden]; exact hr
  have hdenm : den ≤ m := by rw [hden]; exact hrm
  have hN : 0 < N := Nat.succ_pos _
  have hC₀ : 1 ≤ C₀ := by
    have h : 0 < C₀ := by dsimp [C₀]; positivity
    exact h
  have hcostU : R * filtrationCost g b T U = (N - 1) * r := by
    have hnum' : filtrationCost g b T U = num := hnum.symm
    rw [hnum']
    dsimp [R, N, r, originMultiplier, degreeMultiplier]
    rw [← hden]
    ring
  dsimp only
  intro t ht
  have ht₀ : 0 < t := (show 0 < startingScale m by
    simp only [startingScale, Nat.pow_eq]
    have hm := hr.trans_le hrm
    positivity).trans_le ht
  let d := N * t
  let S := R * t
  obtain ⟨select, dual, hdual, hweightSum, hweight⟩ :=
    exists_basis_weight_eq_filtrationCost g b T hb hspan U
  let A := Differential.originConstraintMatrix d S aZ u (f ∘ select) (b ∘ select)
  let Q := LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin
  let P := Differential.dividedPowerPolynomial d u
  have humem (j : Fin r) : (fun i => (u j i : ℚ)) ∈ U := by
    have he : (fun i => (u j i : ℚ)) = (basis j).val := funext fun i => (hu j i).symm
    rw [he]
    exact (basis j).property
  have huLI : LinearIndependent ℚ (fun j i => (u j i : ℚ)) := by
    have he : (fun j i => (u j i : ℚ)) = U.subtype ∘ basis :=
      funext fun j => funext fun i => (hu j i).symm
    rw [he]
    exact basis.linearIndependent.map' U.subtype
      (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  have hmap : Q.map P ≤ Differential.originSolutionSpace d S aZ f b :=
    Differential.restricted_origin_kernel_map_le d S aZ u f b U hstable humem select dual hdual hweight
  have hconditions (v) (hv : v ∈ Q) :=
    (Differential.mem_originSolutionSpace d S aZ f b (P v)).mp (hmap ⟨v, hv, rfl⟩)
  have hcase (v) (hv : v ∈ Q) (hn : P v ≠ 0) :=
    origin_solution_at_minimal_slope a (P v) hn (fun j i => (f j i : ℚ)) b T num den t
      hden₀ hdenm ht₀ hb hspan (hconditions v hv).1
      (by simpa only [aZ, Int.cast_neg, Int.cast_natCast] using (hconditions v hv).2) U hmin hmax
  have hcols : Fintype.card (Fin r × Fin (d + 1)) = r * (N * t + 1) := by simp [d]
  have hrows : Fintype.card (Σ j : Fin (Module.finrank ℚ (Module.Dual ℚ U)),
      Fin (S * (b ∘ select) j)) = r * (N - 1) * t := by
    rw [Differential.originConstraint_rows]
    change R * t * (∑ j, b (select j)) = _
    rw [hweightSum, show R * t * filtrationCost g b T U = R * filtrationCost g b T U * t by ring,
      hcostU]
    ring
  have haZ (i : α) : |aZ i| ≤ (G : ℤ) := by
    simp only [aZ, abs_neg, Int.abs_natCast]
    exact_mod_cast hA i
  have hentry (i j) : |A i j| ≤ ((C₀^t : ℕ) : ℤ) :=
    Differential.originConstraint_entry_abs_le_scale d R t T G F E aZ u (f ∘ select) (b ∘ select)
      ht₀ hF₀ hE (fun j => hb (select j)) (fun j => hF (select j)) huE haZ i j
  have hsub (v) (hv : v ∈ Q) : Differential.orbitSpan aQ (P v) ≤ U := by
    by_cases hn : P v = 0
    · simp [hn, Differential.orbitSpan]
      exact U.zero_mem
    · exact (hcase v hv hn).1
  have heq := Differential.iSup_small_kernel_orbitSpan_eq A aQ P
    (Differential.dividedPowerPolynomial_injective _ _ huLI) U hr hrm hN ht hC₀ hcols hrows
    hentry hsub (fun v hv => (hconditions v hv).1) (fun v hv hn => (hcase v hv hn).2.1)
  refine heq.ge.trans ?_
  apply iSup_le
  intro v
  let vQ (i : Fin r × Fin (d + 1)) : ℚ := (v.val i : ℚ)
  have hv : vQ ∈ Q := Differential.integralKernel_cast_mem v.property.1
  have haux : BoundedAuxiliary a f b T R N t (r * E) L (P vQ) := by
    refine ⟨(hconditions vQ hv).1, ?_, ?_, ?_⟩
    · exact Differential.dividedPowerPolynomial_integralCoefficients r d E (L^t) u v.val huE
        v.property.2
    · simpa only [aZ, Int.cast_neg, Int.cast_natCast] using (hconditions vQ hv).2
    · by_cases hn : P vQ = 0
      · have hz : Differential.orbitSpan aQ (P vQ) = ⊥ := by
          simp [hn, Differential.orbitSpan, show (fun _ : α => (0 : ℚ)) = 0 from rfl]
        change R * filtrationCost g b T (Differential.orbitSpan aQ (P vQ)) =
          (N - 1) * Module.finrank ℚ (Differential.orbitSpan aQ (P vQ))
        simp [hz]
      · exact (hcase vQ hv hn).2.2
  exact le_iSup_of_le ⟨P vQ, haux⟩ le_rfl

/-- Height of the minimizing lattice basis recovered from the starting origin system. -/
def effectiveBoxBasisHeight (m num den G F B : ℕ) : ℕ :=
  Differential.orbitBasisHeight m
    (degreeMultiplier m num * startingScale m) (originMultiplier m den * startingScale m)
    G F (3 * B)

/-- Explicit threshold for the discrete box. The real input is used only through an
integer upper bound on its contribution. -/
noncomputable def effectiveBoxThreshold (m J num den G F B : ℕ) (M : ℝ) : ℕ :=
  let R := originMultiplier m den
  let N := degreeMultiplier m num
  let E := effectiveBoxBasisHeight m num den G F B
  let L := auxiliarySolutionBase den N R G F E (3 * B)
  endpointThreshold m N (endpointMultiplier m) (G + 1) L
    ⌈(J : ℝ) * M * F * ((den * E : ℕ) : ℝ)⌉₊

/-- Theorem 2. The effective exponential subspace box with the height and scale given by the
ambient minor construction and the small-solution fiber bound. -/
theorem effective_exponential_subspace_box {α κ : Type*} [Fintype α] [Fintype κ]
    (a : α → ℕ) (f : κ → α → ℤ) (b : κ → ℕ) (G F B : ℕ) (hF₀ : 1 ≤ F)
    (hA : ∀ i, a i ≤ G) (hF : ∀ j, ∑ i, |f j i| ≤ (F : ℤ)) (hb : ∀ j, b j ≤ 3 * B)
    (hspan : Submodule.span ℚ (Set.range (fun j => Differential.rowForm
      (fun i => (f j i : ℚ)))) = ⊤)
    (hbelow : ∃ W : Submodule ℚ (α → ℚ), Stable (diagonal a) W ∧ W ≠ ⊥ ∧
      filtrationCost (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b (3 * B) W <
        B * Module.finrank ℚ W) :
    ∃ U : Submodule ℚ (α → ℚ), Stable (diagonal a) U ∧ U ≠ ⊥ ∧
      let m := Fintype.card α
      let r := Module.finrank ℚ U
      let num := filtrationCost (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b (3 * B) U
      let R := originMultiplier m r
      let E := effectiveBoxBasisHeight m num r G F B
      num < r * B ∧
      ∃ basis : Module.Basis (Fin r) ℚ U, ∃ u : Fin r → α → ℤ,
        (∀ j i, (basis j).val i = (u j i : ℚ)) ∧ (∀ j i, |u j i| ≤ (E : ℤ)) ∧
        ∀ M ≥ (1 : ℝ), ∀ t ≥ effectiveBoxThreshold m (Fintype.card κ) num r G F B M,
          ∀ y : α → ℤ, InDiscreteBox a f b B R t M y →
            ∀ w ∈ U, Differential.rowForm (fun i => (y i : ℚ)) w = 0 := by
  classical
  let m := Fintype.card α
  let T := 3 * B
  let g (j : κ) := Differential.rowForm fun i => (f j i : ℚ)
  obtain ⟨W, hW, hW₀, hWcost⟩ := hbelow
  have htop : (⊤ : Submodule ℚ (α → ℚ)) ≠ ⊥ :=
    fun h => hW₀ (eq_bot_iff.mpr (h ▸ le_top))
  obtain ⟨U, ⟨hU, hU₀, hmin, hmax⟩, _⟩ :=
    existsUnique_maximal_minimal_slope (diagonal a) g b T htop
  let r := Module.finrank ℚ U
  let num := filtrationCost g b T U
  let R := originMultiplier m r
  let N := degreeMultiplier m num
  let t₀ := startingScale m
  let E := effectiveBoxBasisHeight m num r G F B
  let L := auxiliarySolutionBase r N R G F E T
  let aZ (i : α) : ℤ := -(a i : ℤ)
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => hU₀ ((Submodule.finrank_eq_zero).mp h)
  have hrm : r ≤ m := by simpa [r, m] using U.finrank_le
  have hNonempty : Nonempty α := Fintype.card_pos_iff.mp (hr.trans_le hrm)
  have hN : 0 < N := Nat.succ_pos _
  have hcostU : R * num = (N - 1) * r := by
    dsimp [R, N, originMultiplier, degreeMultiplier]
    ring
  have hnumB : num < r * B := by
    have hw : (0 : ℚ) < Module.finrank ℚ W := by
      exact_mod_cast (Nat.pos_of_ne_zero (fun h => hW₀ ((Submodule.finrank_eq_zero).mp h)))
    have hbelow' : slope g b T W < (B : ℚ) := (div_lt_iff₀ hw).mpr (by exact_mod_cast hWcost)
    have h : (num : ℚ) / r < B := (hmin W hW hW₀).trans_lt hbelow'
    have hr' : (0 : ℚ) < r := by exact_mod_cast hr
    have hcast := (div_lt_iff₀ hr').mp h
    rw [mul_comm] at hcast
    exact_mod_cast hcast
  have hstableZ : Stable (Differential.diagonalOperator (fun i => (aZ i : ℚ))) U := by
    have he : Differential.diagonalOperator (fun i => (aZ i : ℚ)) = diagonal a := by
      ext v i
      simp [aZ, diagonal, Differential.diagonalOperator]
    rw [he]
    exact hU
  have hA' (i) : |aZ i| ≤ (G : ℤ) := by
    simp only [aZ, abs_neg, Int.abs_natCast]
    exact_mod_cast hA i
  let Q := Differential.originSolutionSpace (N * t₀) (R * t₀) aZ f b
  have hdim : r * (t₀ + 1) ≤ Module.finrank ℚ Q :=
    Differential.originSolutionSpace_finrank_ge aZ f b T R N t₀ U hN hstableZ hb hspan hcostU
  have hOrbits : (⨆ p : Q, Differential.orbitSpan (fun i => (aZ i : ℚ)) p.val) = U := by
    simpa only [aZ, Int.cast_neg, Int.cast_natCast] using
      ambient_origin_orbits_span a f b T num r t₀ hr hrm le_rfl hb hspan U hU₀ hmin hmax hdim
  have hBasis := Differential.exists_integral_basis_originOrbit aZ f b (N * t₀) (R * t₀) G F T
    hA' hF₀ hF hb
  dsimp only at hBasis
  rw [hOrbits] at hBasis
  obtain ⟨basis, u, hu, huE⟩ := hBasis
  refine ⟨U, hU, hU₀, hnumB, basis, u, hu, huE, ?_⟩
  have hE : 1 ≤ E := by
    have h : 0 < E := by
      dsimp [E, effectiveBoxBasisHeight, Differential.orbitBasisHeight,
        Differential.originMatrixHeight, Nat.pow_eq]
      positivity
    exact h
  have hAux := boundedAuxiliaries_span a f b T G F E num r hF₀ hE hA hF hb hspan
    U hU₀ hU rfl rfl hmin hmax basis u hu huE
  intro M hM
  exact @discrete_box_annihilates_of_spanning_auxiliaries α κ _ _ hNonempty a f b B T G F (r * E) L num r
    hnumB hb hA hF hspan U hAux M (zero_le_one.trans hM)

end EffectiveEM.Subspace
