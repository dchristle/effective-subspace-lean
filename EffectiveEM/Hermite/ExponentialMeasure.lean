module

public import EffectiveEM.Hermite.HermiteAllOrder
public import EffectiveEM.Hermite.MeasureCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Effective measures using unit order steps and nonconstant height -/

public section

namespace EffectiveEM.Hermite

/-- A bound on the sum of the weighted errors suffices, with no charge at node zero. -/
theorem hermite_measure_of_errors {d n : ℕ} (hn : 0 < n) {H B : ℝ}
    (u : Fin (d+1) → ℤ) (hu : ∃ i, u i ≠ 0) (hbound : ∀ i, i ≠ 0 → |(u i : ℝ)| ≤ H)
    (hb : ∀ i : Fin (d+1), |(entry n i 0 : ℝ)| ≤ B)
    (herr : ∀ i : Fin (d+1), H * (∑ j, |(entry n i 0 : ℝ) * Real.exp 1 ^ j.val -
      entry n i j|) ≤ 1/2) :
    1 ≤ 2 * B * |∑ j, (u j : ℝ) * Real.exp 1 ^ j.val| := by
  have hex : ∃ i, (∑ j, entry n i j * u j) ≠ 0 := by
    obtain ⟨j, hj⟩ := hu
    by_contra! h
    apply hermite_det_ne_zero_all hn
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := u) _
      (mem_nonZeroDivisors_iff_ne_zero.mpr hj)
    exact funext h
  obtain ⟨i, hi⟩ := hex
  let L := ∑ j, (u j : ℝ) * Real.exp 1 ^ j.val
  let Z := ∑ j, entry n i j * u j
  let R (j : Fin (d+1)) := (entry n i 0 : ℝ) * Real.exp 1 ^ j.val - entry n i j
  have hZ : 1 ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hsum : |∑ j, (u j : ℝ) * R j| ≤ 1/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (herr i))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul]
    by_cases hj : j = 0
    · simp [hj, R]
    exact mul_le_mul_of_nonneg_right (hbound j hj) (abs_nonneg _)
  have hid : (Z : ℝ) = entry n i 0 * L - ∑ j, (u j : ℝ) * R j := by
    unfold Z L R
    rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul]
    ring
  have hmul : 1/2 ≤ |(entry n i 0 : ℝ) * L| := by
    rw [hid] at hZ
    linarith only [hZ, hsum, abs_sub ((entry n i 0 : ℝ) * L) (∑ j, (u j : ℝ) * R j)]
  rw [abs_mul] at hmul
  have hprod := hmul.trans (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg L))
  change 1 ≤ 2 * B * |L|
  linarith only [hprod]

/-- The finite-order inequality holds for any positive order meeting the factorial cutoff. -/
theorem exp_order_bound_all {d n : ℕ} (hn : 0 < n)
    {H : ℝ} (hH : 1 ≤ H) (u : Fin (d+1) → ℤ)
    (hu : ∃ i, u i ≠ 0) (hbound : ∀ i, i ≠ 0 → |(u i : ℝ)| ≤ H)
    (hf : (rowBase d : ℝ)^n * H ≤ n.factorial) :
    1 ≤ 2 * (rowBase d : ℝ)^n * (n.factorial : ℝ)^d *
      |∑ j, (u j : ℝ) * Real.exp 1 ^ j.val| := by
  rw [mul_assoc 2]
  refine hermite_measure_of_errors hn u hu hbound (entry_bound hn) ?_
  intro i
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun j _ ↦ error_bound hn i j)) (zero_le_one.trans hH)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
  field_simp
  linarith only [hf]

/-- Uniform explicit bound with exponent d + η and arbitrary real height upper bound. -/
theorem exp_measure_explicit_all {d s : ℕ}
    {η : ℝ} (hη : 0 < η) (hs : 1 ≤ (s : ℝ) * η)
    {H : ℝ} (hH : 1 ≤ H) (u : Fin (d+1) → ℤ) (hu : ∃ i, u i ≠ 0)
    (hbound : ∀ i, i ≠ 0 → |(u i : ℝ)| ≤ H) :
    1 / (expCost d 1 s : ℝ) ≤ H ^ ((d : ℝ) + η) * |∑ i, (u i : ℝ) * Real.exp 1 ^ i.val| := by
  let C := rowBase d
  let D := 2 * C
  let E := C * D^d
  have hc : 1 ≤ C := by simp only [C, rowBase, Nat.pow_eq]; exact Nat.pow_pos (by positivity)
  have hD : 1 ≤ D := Nat.mul_pos (by positivity) hc
  have hE : 1 ≤ E := Nat.mul_pos hc (Nat.pow_pos hD)
  obtain ⟨n, hn, -, hlow, hhigh⟩ := select_order (p := 1) (by decide) hc hH
  have hstep := exp_order_bound_all hn hH u hu hbound hlow
  have habsorb := absorb_order hD hE hH hη hs hhigh
  have hH' := zero_lt_one.trans_le hH
  rw [div_le_iff₀' (Nat.cast_pos.mpr (expCost_pos d 1 s)), ← mul_assoc]
  apply hstep.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ 2 * (C : ℝ)^n * ((D : ℝ)^n * H)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhigh _) (by positivity)
    _ = 2 * (E : ℝ)^n * H^d := by
      have hE' : (E : ℝ) = (C : ℝ) * (D : ℝ)^d := by exact_mod_cast (rfl : E = C * D^d)
      rw [hE', mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n d]
      ring
    _ ≤ ((cost D E s : ℝ) * H^η) * H^d :=
      mul_le_mul_of_nonneg_right habsorb (by positivity)
    _ = (expCost d 1 s : ℝ) * H ^ ((d : ℝ) + η) := by
      rw [Real.rpow_add hH', Real.rpow_natCast]
      change ((cost D E s : ℝ) * H^η) * H^d = (cost D E s : ℝ) * _
      ring

/-- The height input for bivariate separation only needs the positive powers of e. -/
theorem exp_measure_all (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : ℝ), 1 ≤ H → ∀ u : Fin (d+1) → ℤ, (∃ i, u i ≠ 0) →
      (∀ i, i ≠ 0 → |(u i : ℝ)| ≤ H) →
        c ≤ H ^ ((d : ℝ) + η) * |∑ i, (u i : ℝ) * Real.exp 1 ^ i.val| := by
  obtain ⟨s, hs⟩ := exists_nat_gt (1/η)
  exact ⟨_, one_div_pos.mpr (Nat.cast_pos.mpr (expCost_pos d 1 s)),
    fun _ hH => exp_measure_explicit_all hη ((div_lt_iff₀ hη).mp hs).le hH⟩

open Polynomial

/-- The explicit measure in terms of the coefficients of a nonzero integer polynomial. -/
theorem exp_polynomial_measure_all {d s : ℕ}
    {η : ℝ} (hη : 0 < η) (hs : 1 ≤ (s : ℝ) * η)
    {H : ℝ} (hH : 1 ≤ H) (P : Polynomial ℤ) (hP : P ≠ 0) (hdeg : P.natDegree ≤ d)
    (hbound : ∀ i, 0 < i → i ≤ d → |(P.coeff i : ℝ)| ≤ H) :
    1 / (expCost d 1 s : ℝ) ≤ H ^ ((d : ℝ) + η) * |aeval (Real.exp 1) P| := by
  rw [aeval_eq_fin P hdeg]
  exact exp_measure_explicit_all hη hs hH (fun i => P.coeff i.val)
    ⟨⟨P.natDegree, Nat.lt_succ_of_le hdeg⟩, leadingCoeff_ne_zero.mpr hP⟩
    (fun i hi => hbound i.val (Nat.pos_of_ne_zero fun h => hi (Fin.ext h)) (Nat.le_of_lt_succ i.isLt))

/-- Theorem A. The integer `expCost d 1 1` depends only on the degree bound. -/
theorem exp_polynomial_measure {d : ℕ} {H : ℝ} (hH : 1 ≤ H) (P : Polynomial ℤ)
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ d) (hbound : ∀ i ≤ d, |(P.coeff i : ℝ)| ≤ H) :
    1 / (expCost d 1 1 : ℝ) / H ^ (d + 1) ≤ |aeval (Real.exp 1) P| := by
  have h := exp_polynomial_measure_all (s := 1) (η := 1) (by norm_num) (by norm_num)
    hH P hP hdeg (fun i _ hi => hbound i hi)
  rw [← Nat.cast_succ, Real.rpow_natCast] at h
  exact (div_le_iff₀' (pow_pos (zero_lt_one.trans_le hH) _)).mpr h

end EffectiveEM.Hermite
