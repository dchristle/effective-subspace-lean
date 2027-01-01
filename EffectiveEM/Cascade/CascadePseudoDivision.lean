import EffectiveEM.Cascade.CascadeHeight
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! Fraction-free reduction by a polynomial of positive degree. -/

namespace EffectiveEM.Cascade

open Polynomial
open scoped BigOperators

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}

/-- A polynomial with its coefficients indexed by a finite initial segment. -/
def fromCoefficients {n : ℕ} (c : Fin n → R) : R[X] :=
  ∑ i, monomial i.val (c i)

@[simp]
theorem fromCoefficients_eval₂ {n : ℕ} (c : Fin n → R) (f : R →+* S) (y : S) :
    (fromCoefficients c).eval₂ f y = ∑ i, f (c i) * y ^ i.val := by
  change eval₂RingHom f y (∑ i, monomial i.val (c i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact eval₂_monomial _ _

private def shift (v : Fin (d + 1) → R) : Fin (d + 1) → R :=
  Fin.cases 0 fun i => v i.castSucc

/-- Remainder coefficients for `c_last ^ a * Y ^ a` after `a` companion steps. -/
def pseudoRemainder (c : Fin (d + 2) → R) : ℕ → Fin (d + 1) → R
  | 0 => fun i => if i = 0 then 1 else 0
  | a + 1 => fun i => c (Fin.last (d + 1)) * shift (pseudoRemainder c a) i -
      pseudoRemainder c a (Fin.last d) * c i.castSucc

/-- Quotient accompanying the fraction-free companion recurrence. -/
def pseudoQuotient (c : Fin (d + 2) → R) : ℕ → R[X]
  | 0 => 0
  | a + 1 => C (c (Fin.last (d + 1))) * X * pseudoQuotient c a +
      C (pseudoRemainder c a (Fin.last d))

private theorem sum_shift_eval (v : Fin (d + 1) → R) (f : R →+* S) (y : S) :
    (∑ i, f (shift v i) * y ^ i.val) =
      y * ((∑ i, f (v i) * y ^ i.val) - f (v (Fin.last d)) * y ^ d) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => f (v i) * y ^ i.val)]
  simp only [shift, Fin.cases_zero, map_zero, zero_mul, zero_add, Fin.cases_succ, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last, add_sub_cancel_right, Finset.mul_sum, pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The quotient and remainder evaluate to the cleared monomial over any commutative ring. -/
theorem pseudoDivision_eval₂ (c : Fin (d + 2) → R) (a : ℕ) (f : R →+* S) (y : S) :
    f (c (Fin.last (d + 1))) ^ a * y ^ a =
      (pseudoQuotient c a).eval₂ f y * (fromCoefficients c).eval₂ f y +
        ∑ i, f (pseudoRemainder c a i) * y ^ i.val := by
  induction a with
  | zero =>
    simp only [pow_zero, mul_one, pseudoQuotient, eval₂_zero, zero_mul, zero_add, pseudoRemainder]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  | succ a ih =>
    simp only [pseudoQuotient, pseudoRemainder, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_sub,
      map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [sum_shift_eval]
    have hc := fromCoefficients_eval₂ c f y
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ _ d] at hc
    rw [pow_succ, pow_succ]
    linear_combination
      f (c (Fin.last (d + 1))) * y * ih - f (pseudoRemainder c a (Fin.last d)) * hc

/-- A common exponent clears the quotient and remainder for all `a ≤ D`. -/
theorem pseudoDivision_commonExponent (c : Fin (d + 2) → R) {a D : ℕ} (ha : a ≤ D)
    (f : R →+* S) (y : S) :
    f (c (Fin.last (d + 1))) ^ D * y ^ a =
      (C (c (Fin.last (d + 1)) ^ (D - a)) * pseudoQuotient c a).eval₂ f y *
        (fromCoefficients c).eval₂ f y +
      ∑ i, f (c (Fin.last (d + 1)) ^ (D - a) * pseudoRemainder c a i) * y ^ i.val := by
  have h := pseudoDivision_eval₂ c a f y
  have h' := congrArg (fun z => f (c (Fin.last (d + 1))) ^ (D - a) * z) h
  simpa only [mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha, eval₂_C, eval₂_mul,
    eval₂_pow, map_pow, map_mul, Finset.mul_sum] using h'

private theorem remainder_quotient_bounds (c : Fin (d + 2) → ℤ[X]) (l : ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hc : ∀ i, PolyBound (c i) l H) {a : ℕ} {K : ℝ}
    (hK : ((a * l + 1 : ℕ) : ℝ) ≤ K) :
    (∀ r, PolyBound (pseudoRemainder c a r) (a * l) ((2 * K * H) ^ a)) ∧
    (pseudoQuotient c a).natDegree ≤ a ∧
    ∀ j, PolyBound ((pseudoQuotient c a).coeff j) (a * l) ((2 * K * H) ^ a) := by
  have hK1 : 1 ≤ K := by
    exact le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (a * l))) hK
  induction a with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, pseudoRemainder, pseudoQuotient, natDegree_zero,
      le_refl, coeff_zero, true_and]
    refine ⟨fun r => ?_, fun _ => PolyBound.zero _ zero_le_one⟩
    split <;> first | exact PolyBound.one | exact PolyBound.zero _ zero_le_one
  | succ a ih =>
    have hKa : ((a * l + 1 : ℕ) : ℝ) ≤ K := by
      refine le_trans ?_ hK
      exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right l (Nat.le_succ a)) 1)
    obtain ⟨hr, hqdeg, hq⟩ := ih hKa
    let M := (2 * K * H) ^ a
    have hM : 0 ≤ M := by
      exact pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hK1))
        (zero_le_one.trans hH)) _
    have htotal : a * l + l = (a + 1) * l := by rw [Nat.succ_mul]
    have hK' : ((l + a * l + 1 : ℕ) : ℝ) ≤ K := by rwa [add_comm l, htotal]
    have hMle : M ≤ K * (H * M) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hM (one_le_mul_of_one_le_of_one_le hK1 hH)
    have hsum : K * (H * M) + K * (H * M) = (2 * K * H) ^ (a + 1) := by
      rw [pow_succ]
      unfold M
      ring
    have hmul (p : ℤ[X]) (hp : PolyBound p (a * l) M) (i : Fin (d + 2)) :
        PolyBound (c i * p) ((a + 1) * l) (K * (H * M)) := by
      simpa only [add_comm l, htotal] using (hc i).mul_natDegreeCap hp hK'
    refine ⟨fun r => ?_, ?_, fun j => ?_⟩
    · have hr' : PolyBound (shift (pseudoRemainder c a) r) (a * l) M := by
        refine Fin.cases ?_ (fun j => hr j.castSucc) r
        exact PolyBound.zero _ hM
      simp only [pseudoRemainder, mul_comm (pseudoRemainder c a (Fin.last d)), ← hsum]
      exact (hmul _ hr' _).sub (hmul _ (hr _) _)
    · rw [pseudoQuotient, mul_assoc]
      have h : ((C (c (Fin.last (d + 1)))) * (X * pseudoQuotient c a)).natDegree ≤ a + 1 :=
        (natDegree_C_mul_le _ _).trans (by
          exact natDegree_mul_le.trans (by simpa [Nat.add_comm] using Nat.add_le_add_left hqdeg 1))
      exact (natDegree_add_le_of_le h (by simp)).trans_eq (max_self _)
    · rw [pseudoQuotient, mul_assoc, coeff_add, coeff_C_mul, ← hsum]
      apply PolyBound.add
      · apply hmul
        cases j with
        | zero => simpa only [coeff_X_mul_zero] using PolyBound.zero (a * l) hM
        | succ j => simpa only [coeff_X_mul] using hq j
      · rw [coeff_C]
        split
        · exact (hr _).mono (by omega) hMle
        · exact PolyBound.zero _ (hM.trans hMle)

/-- The cleared remainder and each quotient coefficient have a common degree and height bound. -/
theorem pseudoDivision_coefficient_bounds (c : Fin (d + 2) → ℤ[X]) (l D : ℕ)
    {a : ℕ} (ha : a ≤ D) {H : ℝ} (hH : 1 ≤ H) (hc : ∀ i, PolyBound (c i) l H) :
    let K : ℝ := ((D * l + 1 : ℕ) : ℝ)
    let U := K * (2 * K * H) ^ D
    (∀ r, PolyBound (c (Fin.last (d + 1)) ^ (D - a) * pseudoRemainder c a r) (D * l) U) ∧
    ((C (c (Fin.last (d + 1)) ^ (D - a)) * pseudoQuotient c a).natDegree ≤ a) ∧
    ∀ j, PolyBound ((C (c (Fin.last (d + 1)) ^ (D - a)) * pseudoQuotient c a).coeff j) (D * l) U := by
  let K : ℝ := ((D * l + 1 : ℕ) : ℝ)
  have hK : 1 ≤ K := by
    dsimp [K]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (D * l)))
  have hk : ((a * l + 1 : ℕ) : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right l ha) 1
  obtain ⟨hr, hqdeg, hq⟩ := remainder_quotient_bounds c l hH hc hk
  have hK' : (((D - a) * l + 1 : ℕ) : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right l (Nat.sub_le D a)) 1
  have hc' : PolyBound (c (Fin.last (d + 1)) ^ (D - a)) ((D - a) * l) ((K * H) ^ (D - a)) := by
    simpa using PolyBound.prod (Finset.range (D - a)) (fun _ => c (Fin.last (d + 1)))
      (K := K) (by simpa using hK') (fun _ _ => hc _)
  have hsum : (D - a) * l + a * l = D * l := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  have hprod (p : ℤ[X]) (hp : PolyBound p (a * l) ((2 * K * H) ^ a)) :
      PolyBound (c (Fin.last (d + 1)) ^ (D - a) * p) (D * l) (K * (2 * K * H) ^ D) := by
    have hb := hc'.mul_natDegreeCap hp (by rw [hsum] :
      (((D - a) * l + a * l + 1 : ℕ) : ℝ) ≤ K)
    rw [hsum] at hb
    apply hb.mono le_rfl
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
    calc
      _ ≤ (2 * K * H) ^ (D - a) * (2 * K * H) ^ a := by
        have h0 := mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hH)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by positivity) _)
        apply pow_le_pow_left₀ h0 _ _
        rw [mul_assoc]
        exact le_mul_of_one_le_left h0 (by norm_num)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel ha]
  exact ⟨fun r => hprod _ (hr r), (natDegree_C_mul_le _ _).trans hqdeg,
    fun j => by simpa only [coeff_C_mul] using hprod _ (hq j)⟩

end

end EffectiveEM.Cascade
