import Mathlib.Analysis.Polynomial.MahlerMeasure

namespace EffectiveEM.Mahler

open scoped BigOperators Polynomial Nat
open Polynomial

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

end EffectiveEM.Mahler
