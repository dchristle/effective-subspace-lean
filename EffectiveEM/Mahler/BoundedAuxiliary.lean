import EffectiveEM.Mahler.IntegerFactorHeight
import EffectiveEM.Mahler.MahlerAuxiliary

/-!
# Integer heights of Mahler auxiliaries

The substitution `Y = X^(L+1)` separates coefficient blocks of any divisor
of a nonzero polynomial of bidegree at most `(L, L)`. Thus the same
univariate factor estimate applies both before and after specialization.
-/

namespace EffectiveEM.Mahler

open scoped ENat Polynomial Polynomial.Bivariate
open Polynomial

private theorem kronecker_coeff {P : ℤ[X][Y]} {L i : ℕ}
    (hP : (Bivariate.swap P).natDegree ≤ L) (hi : i ≤ L) (j : ℕ) :
    (P.eval (X ^ (L + 1))).coeff (i + (L + 1) * j) = (P.coeff j).coeff i := by
  rw [eval_eq_sum_range]
  simp only [finsetSum_coeff, ← pow_mul]
  rw [Finset.sum_eq_single j, coeff_mul_X_pow]
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with h | h
    · have hle := Nat.mul_le_mul_left (L + 1) h
      rw [Nat.mul_succ] at hle
      rw [coeff_mul_X_pow', ite_eq_left (by omega)]
      exact coeff_eq_zero_of_natDegree_lt
        (((mahlerAuxiliary_coeff_natDegree_le P k).trans hP).trans_lt (by omega))
    · have hle := Nat.mul_le_mul_left (L + 1) h
      rw [Nat.mul_succ] at hle
      rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j), zero_mul, coeff_zero]

private theorem kronecker_coeff_div {P : ℤ[X][Y]} {L : ℕ}
    (hP : (Bivariate.swap P).natDegree ≤ L) (n : ℕ) :
    (P.eval (X ^ (L + 1))).coeff n = (P.coeff (n / (L + 1))).coeff (n % (L + 1)) := by
  simpa only [Nat.mod_add_div] using kronecker_coeff hP
    (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos L))) (n / (L + 1))

private theorem kronecker_ne_zero {P : ℤ[X][Y]} {L : ℕ} (hp : P ≠ 0)
    (hP : (Bivariate.swap P).natDegree ≤ L) : P.eval (X ^ (L + 1)) ≠ 0 := by
  intro h
  apply hp
  ext j i
  rw [coeff_zero, coeff_zero]
  by_cases hi : i ≤ L
  · rw [← kronecker_coeff hP hi j, h, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt
      (((mahlerAuxiliary_coeff_natDegree_le P j).trans hP).trans_lt (by omega))

/-- Every integer factor of a polynomial of bidegree at most `(L, L)`
has controlled coefficients after Kronecker substitution. -/
theorem bivariate_factor_height_le {P A : ℤ[X][Y]} (hp : P ≠ 0) (hdiv : A ∣ P)
    {L H : ℕ} (hy : P.natDegree ≤ L) (hx : (Bivariate.swap P).natDegree ≤ L)
    (hh : ∀ j i, |(P.coeff j).coeff i| ≤ (H : ℤ)) (j i : ℕ) :
    |((A.coeff j).coeff i : ℝ)| ≤
      ((2 ^ ((L + 1) ^ 2) * ((L + 1) ^ 2 + 1) * (H + 1) : ℕ) : ℝ) := by
  have hxA : (Bivariate.swap A).natDegree ≤ L := (natDegree_le_of_dvd
    (map_dvd Bivariate.swap hdiv) ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp)).trans hx
  by_cases hi : i ≤ L
  · obtain ⟨G, he⟩ := hdiv
    have hd : (P.eval (X ^ (L + 1))).natDegree ≤ (L + 1) ^ 2 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have hj : L + 1 ≤ n / (L + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos L)]
        simpa only [pow_two] using hn.le
      rw [kronecker_coeff_div hx, coeff_eq_zero_of_natDegree_lt (by omega :
        P.natDegree < n / (L + 1)), coeff_zero]
    have hh' (n : ℕ) : |((P.eval (X ^ (L + 1))).coeff n : ℝ)| ≤ (H : ℝ) + 1 := by
      rw [kronecker_coeff_div hx]
      exact (show |(((P.coeff (n / (L + 1))).coeff (n % (L + 1))) : ℝ)| ≤ (H : ℝ) by
        exact_mod_cast hh _ _).trans (by linarith)
    rw [← kronecker_coeff hxA hi j]
    have hmul : P.eval (X ^ (L + 1)) =
        A.eval (X ^ (L + 1)) * G.eval (X ^ (L + 1)) := by rw [he, eval_mul]
    simpa using integer_factor_height_le _ hmul (kronecker_ne_zero hp hx) hd
      (by simp) hh' (i + (L + 1) * j)
  · rw [coeff_eq_zero_of_natDegree_lt
      (((mahlerAuxiliary_coeff_natDegree_le A j).trans hxA).trans_lt (by omega)),
      Int.cast_zero, abs_zero]
    positivity

/-- A degree-only bound on the coefficients of a high-contact irreducible factor. -/
def mahlerAuxHeight (d : ℕ) : ℕ :=
  let L := 2 * d + 1
  let n := Nat.pow (L + 1) 2
  Nat.pow 2 n * (n + 1) * (contactHeight L (n - 1) 1 + 1)

theorem one_le_mahlerAuxHeight (d : ℕ) : 1 ≤ mahlerAuxHeight d := by
  simp only [mahlerAuxHeight, Nat.pow_eq]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- For series of coefficient height one the contact budget can be raised
to `d + 1` with a computable bound on the irreducible auxiliary. -/
theorem exists_bounded_mahler_auxiliary (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f ≠ 0) (hb : ∀ i, |PowerSeries.coeff i f| ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : ℤ[X][Y], Irreducible A ∧ 0 < A.natDegree ∧ A.coeff 0 ≠ 0 ∧
      A.natDegree ≤ 2 * d + 1 ∧ (Bivariate.swap A).natDegree ≤ 2 * d + 1 ∧
      (∀ j i, |((A.coeff j).coeff i : ℝ)| ≤ (mahlerAuxHeight d : ℝ)) ∧
      (((d + 1) * ((Bivariate.swap A).natDegree + A.natDegree) + 1 : ℕ) : ℕ∞) ≤
        (contactEval f A).order := by
  let L := 2 * d + 1
  let N := (L + 1) ^ 2 - 1
  have hN : N < (L + 1) ^ 2 := Nat.sub_lt (by positivity) (by decide)
  obtain ⟨P, hp, hy, hx, hh, ho⟩ := exists_bounded_contact_polynomial f L N 1 hN
    (fun i _ => by simpa using hb i)
  have hN' : (d + 1) * (L + L) < N := by
    unfold N L
    rw [Nat.lt_sub_iff_add_lt]
    nlinarith
  have hs : (((d + 1) * ((Bivariate.swap P).natDegree + P.natDegree) : ℕ) : ℕ∞) <
      (contactEval f P).order :=
    (ENat.natCast_lt_natCast.mpr
      ((Nat.mul_le_mul_left (d + 1) (Nat.add_le_add hx hy)).trans_lt hN')).trans_le ho
  obtain ⟨A, hdiv, ha, hm, h₀, hord⟩ := exists_irreducible_contact_factor f hf
    (Nat.succ_pos d) hp hs
  exact ⟨A, ha, hm, h₀, (natDegree_le_of_dvd hdiv hp).trans hy,
    (natDegree_le_of_dvd (map_dvd Bivariate.swap hdiv)
      ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp)).trans hx,
    bivariate_factor_height_le hp hdiv hy hx hh, hord⟩

end EffectiveEM.Mahler
