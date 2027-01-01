module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

public section

namespace EffectiveEM.Mahler

open scoped Polynomial
open Polynomial

private theorem one_le_abs_eval₂_of_constant {P : ℤ[X]} (hne : P ≠ 0)
    (hd : P.natDegree = 0) (x : ℝ) :
    1 ≤ |P.eval₂ (Int.castRingHom ℝ) x| := by
  have hp := eq_C_of_natDegree_eq_zero hd
  have hcoeff : P.coeff 0 ≠ 0 := fun h => hne (by rw [hp, h, C_0])
  rw [hp, eval₂_C]
  change 1 ≤ |(P.coeff 0 : ℝ)|
  exact_mod_cast Int.one_le_abs hcoeff

/-- Bounds on the positive-degree irreducible factors combine with a uniform
factor-height bound to give a measure for every nonzero integer polynomial. -/
theorem integer_polynomial_measure_by_degree (d : ℕ) (x : ℕ → ℝ)
    {K : ℝ} (hK : 1 ≤ K)
    (hfactor : ∀ {P F G : ℤ[X]}, P = F * G → P ≠ 0 → P.natDegree ≤ d →
      ∀ {H : ℝ}, 1 ≤ H → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
        ∀ j, |(F.coeff j : ℝ)| ≤ K * H)
    {C : ℝ} (hC : 1 ≤ C) (a : ℕ)
    (hirr : ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], Irreducible P →
      0 < P.natDegree → P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
        (C * (B : ℝ) * H) ^ (-((a * P.natDegree : ℕ) : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (x B)|) :
    ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], P ≠ 0 →
      P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
        (C * K * (B : ℝ) * H) ^ (-((a * d : ℕ) : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (x B)| := by
  intro B hB H hH P hP hdeg hheight
  let L : ℝ := (C * K) * (B : ℝ) * H
  have hBr : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hL : 1 ≤ L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hK) hBr) hH
  have hL' : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
  have go (F : ℤ[X]) : F ≠ 0 → F ∣ P →
      L ^ (-((a * F.natDegree : ℕ) : ℤ)) ≤ |F.eval₂ (Int.castRingHom ℝ) (x B)| := by
    induction F using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit F hF =>
      intro hFne _
      have hFdeg : F.natDegree = 0 := natDegree_eq_of_degree_eq_some (degree_eq_zero_of_isUnit hF)
      simpa [hFdeg] using one_le_abs_eval₂_of_constant hFne hFdeg (x B)
    | mul F I hFne hI ih =>
      intro _ hIP
      have hFdiv : F ∣ P := dvd_trans (dvd_mul_left F I) hIP
      have hIdiv : I ∣ P := dvd_trans (dvd_mul_right I F) hIP
      have hIdeg : I.natDegree ≤ d := (natDegree_le_of_dvd hIdiv hP).trans hdeg
      have hImeasure :
          L ^ (-((a * I.natDegree : ℕ) : ℤ)) ≤ |I.eval₂ (Int.castRingHom ℝ) (x B)| := by
        by_cases hd₀ : I.natDegree = 0
        · simpa [hd₀] using one_le_abs_eval₂_of_constant hI.ne_zero hd₀ (x B)
        obtain ⟨G, hG⟩ := hIdiv
        have hH' : 1 ≤ K * H := one_le_mul_of_one_le_of_one_le hK hH
        have hH'' := hfactor hG hP hdeg hH hheight
        have hstep := hirr B hB (K * H) hH' I hI (Nat.pos_of_ne_zero hd₀) hIdeg hH''
        rw [show C * (B : ℝ) * (K * H) = L by dsimp [L]; ring] at hstep
        exact hstep
      have hFmeasure := ih hFne hFdiv
      rw [natDegree_mul hI.ne_zero hFne, eval₂_mul, abs_mul]
      rw [show -((a * (I.natDegree + F.natDegree) : ℕ) : ℤ) =
          -((a * I.natDegree : ℕ) : ℤ) + -((a * F.natDegree : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ hL']
      exact mul_le_mul hImeasure hFmeasure (zpow_nonneg (zero_le_one.trans hL) _) (abs_nonneg _)
  have hle := Nat.mul_le_mul_left a hdeg
  exact (zpow_le_zpow_right₀ hL (by
    exact neg_le_neg (by exact_mod_cast hle))).trans (go P hP dvd_rfl)

/-- Bounds on the positive-degree irreducible factors combine with a uniform
factor-height bound to give a measure for every nonzero integer polynomial. -/
theorem integer_polynomial_measure_of_irreducible (d : ℕ) (x : ℕ → ℝ)
    {K : ℝ} (hK : 1 ≤ K)
    (hfactor : ∀ {P F G : ℤ[X]}, P = F * G → P ≠ 0 → P.natDegree ≤ d →
      ∀ {H : ℝ}, 1 ≤ H → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
        ∀ j, |(F.coeff j : ℝ)| ≤ K * H)
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, 1 ≤ a ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], Irreducible P →
      0 < P.natDegree → P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
        (C * (B : ℝ) * H) ^ (-(a : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (x B)|) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, 1 ≤ a ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ P : ℤ[X], P ≠ 0 →
      P.natDegree ≤ d → (∀ j, |(P.coeff j : ℝ)| ≤ H) →
        (C * (B : ℝ) * H) ^ (-(a : ℤ)) ≤ |P.eval₂ (Int.castRingHom ℝ) (x B)| := by
  obtain ⟨C, hC, a, ha, hirr⟩ := h
  refine ⟨C * K, one_le_mul_of_one_le_of_one_le hC hK, max 1 (a * d), le_max_left .., ?_⟩
  intro B hB H hH P hP hdeg hheight
  have hBr : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hL := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hK) hBr) hH
  refine (zpow_le_zpow_right₀ hL (neg_le_neg (Int.ofNat_le.mpr (le_max_right 1 (a * d))))).trans ?_
  refine integer_polynomial_measure_by_degree d x hK hfactor hC a ?_ B hB H hH P hP hdeg hheight
  intro b hb U hU I hI hpos hd hheight'
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hL' := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hb') hU
  exact (zpow_le_zpow_right₀ hL' (neg_le_neg (Int.ofNat_le.mpr (Nat.le_mul_of_pos_right a hpos)))).trans
    (hirr b hb U hU I hI hpos hd hheight')

end EffectiveEM.Mahler
