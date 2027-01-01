module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

/-! # Bounded gaps in the choice of Hermite order -/

public section

namespace EffectiveEM.Hermite

private theorem factorial_cutoff {b t : ℕ} (hb : 1 ≤ b) (ht : 2 * b^2 ≤ t) :
    b^t ≤ t.factorial := by
  calc
    b^t ≤ b^(2 * (t - b^2)) := Nat.pow_le_pow_right hb (by omega)
    _ = (b^2)^(t - b^2) := pow_mul _ _ _
    _ ≤ (b^2).factorial * (b^2)^(t - b^2) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ t.factorial := Nat.factorial_mul_pow_sub_le_factorial (by omega)

private theorem exists_order {p C : ℕ} (hp : 0 < p) (hc : 1 ≤ C) {H : ℝ} (hH : 1 ≤ H) :
    ∃ n : ℕ, 0 < n ∧ p ∣ n ∧ (C : ℝ)^n * H ≤ n.factorial := by
  obtain ⟨h, hh⟩ := exists_nat_ge H
  have hh1 : 1 ≤ h := by exact_mod_cast hH.trans hh
  let t := 2 * (C * h)^2
  let n := p * t
  have hn : 0 < n := by unfold n t; positivity
  have ht : t ≤ n := Nat.le_mul_of_pos_left _ hp
  refine ⟨n, hn, dvd_mul_right _ _, ?_⟩
  have hu : H ≤ (h : ℝ)^n := hh.trans (le_self_pow₀ (hH.trans hh) hn.ne')
  calc
    (C : ℝ)^n * H ≤ (C : ℝ)^n * (h : ℝ)^n := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ n.factorial := by
      rw [← mul_pow]
      exact_mod_cast factorial_cutoff (Nat.mul_pos hc hh1) ht

/-- Choose a positive multiple of the fixed step with controlled factorial overshoot. -/
theorem select_order {p C : ℕ} (hp : 0 < p) (hc : 1 ≤ C) {H : ℝ} (hH : 1 ≤ H) :
    ∃ n : ℕ, 0 < n ∧ p ∣ n ∧ (C : ℝ)^n * H ≤ n.factorial ∧
      (n.factorial : ℝ) ≤ ((2^p * C : ℕ) : ℝ)^n * H := by
  classical
  have hex := exists_order hp hc hH
  let n := Nat.find hex
  obtain ⟨hn, hd, hbound⟩ := Nat.find_spec hex
  refine ⟨n, hn, hd, hbound, ?_⟩
  have hp' : p ≤ n := Nat.le_of_dvd hn hd
  have hprev : ((n-p).factorial : ℝ) ≤ (C : ℝ)^(n-p) * H := by
    rcases eq_or_lt_of_le hp' with h | h
    · simpa only [← h, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul] using hH
    · exact le_of_not_ge fun hge ↦ Nat.find_min hex (show n - p < n by omega)
        ⟨Nat.sub_pos_of_lt h, Nat.dvd_sub hd (dvd_refl _), hge⟩
  have hprev' : ((n-p).factorial : ℝ) ≤ (C : ℝ)^n * H :=
    hprev.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast hc : (1 : ℝ) ≤ C) (Nat.sub_le _ _))
      (zero_le_one.trans hH))
  have hstep : (n.descFactorial p : ℝ) ≤ ((2^p : ℕ) : ℝ)^n := by
    have hnp : n.descFactorial p ≤ (2^p)^n :=
      calc
        _ ≤ n^p := Nat.descFactorial_le_pow _ _
        _ ≤ (2^n)^p := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = (2^p)^n := by rw [← pow_mul, ← pow_mul, mul_comm n]
    exact_mod_cast hnp
  rw [← Nat.factorial_mul_descFactorial hp', Nat.cast_mul, Nat.cast_mul, mul_pow]
  calc
    _ ≤ ((C : ℝ)^n * H) * ((2^p : ℕ) : ℝ)^n := mul_le_mul hprev' hstep
      (by positivity) (mul_nonneg (by positivity) (zero_le_one.trans hH))
    _ = _ := by ring

/-- Uniform multiplier for absorbing the exponential factor at a fixed exponent loss. -/
@[expose] def cost (D E s : ℕ) := 2 * Nat.pow E (2 * Nat.pow (D * Nat.pow E s) 2)

/-- A factorial upper bound converts the exponential row cost into an arbitrary height loss. -/
theorem absorb_order {D E s n : ℕ} (hD : 1 ≤ D) (hE : 1 ≤ E) {H η : ℝ} (hH : 1 ≤ H)
    (hη : 0 < η) (hs : 1 ≤ (s : ℝ) * η)
    (hf : (n.factorial : ℝ) ≤ (D : ℝ)^n * H) :
    2 * (E : ℝ)^n ≤ (cost D E s : ℝ) * H ^ η := by
  have hEr : (1 : ℝ) ≤ E := by exact_mod_cast hE
  simp only [cost, Nat.pow_eq]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_total n (2 * (D * E^s)^2) with hn | hn
  · exact (pow_le_pow_right₀ hEr hn).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hH hη.le))
  have hcut := factorial_cutoff (Nat.mul_pos hD (Nat.pow_pos hE (n := s))) hn
  have hlarge : (D : ℝ)^n * ((E : ℝ)^n)^s ≤ n.factorial := by
    rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    exact_mod_cast hcut
  have he : ((E : ℝ)^n)^s ≤ H :=
    le_of_mul_le_mul_left (hlarge.trans hf) (by positivity)
  calc
    (E : ℝ)^n ≤ ((E : ℝ)^n) ^ ((s : ℝ) * η) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hEr (n := n)) hs
    _ = (((E : ℝ)^n)^s) ^ η := Real.rpow_natCast_mul (by positivity) _ _
    _ ≤ H ^ η := Real.rpow_le_rpow (by positivity) he hη.le
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hH) _) (one_le_pow₀ hEr)

end EffectiveEM.Hermite
