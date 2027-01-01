import EffectiveEM.Cascade.AffineTransform
import EffectiveEM.Descent.FixedMatrixDescent
import EffectiveEM.Cascade.KernelExclusion
import EffectiveEM.Cascade.MahlerCascadeKernel
import EffectiveEM.Main.MeasureByDegree
import EffectiveEM.Main.RationalExponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace EffectiveEM

open Polynomial Mahler EffectiveEM.Subspace Cascade Descent

/-- The threshold supplied by the cascade and the fixed-matrix contradiction. -/
def HasDyadicValueThreshold (d₁ d : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ a : ℕ, 1 ≤ a ∧
    ∀ (B k : ℕ), 2 ≤ B → 1 ≤ k → ∀ U : ℝ, 1 ≤ U →
      ∀ C : Fin (d + 1) → ℤ[X], C (Fin.last d) ≠ 0 →
        (∀ r, (C r).natDegree ≤ d₁) → (∀ r i, |((C r).coeff i : ℝ)| ≤ U) →
        (K * (B : ℝ) * U) ^ a < (dyadicQ B k : ℝ) →
          ((dyadicQ B k : ℝ) ^ (4 * (16 * d)))⁻¹ <
            |∑ r, (C r).eval₂ (Int.castRingHom ℝ) (Real.exp 1) * (xi B) ^ r.val|

/-- The cascade and fixed-matrix descent give the threshold at every positive second degree. -/
theorem dyadic_value_threshold (d₁ d : ℕ) : HasDyadicValueThreshold d₁ (d + 1) := by
  classical
  let D := 16 * (d + 1)
  let ℓ := 4 * (d + 1) * D ^ 2 * d₁
  let n := (D + 1) ^ 2
  have hD : 16 ≤ D := by dsimp [D]; omega
  have hcard : Fintype.card (CascadeIndex D) = n := by simp [CascadeIndex, n, pow_two]
  choose b _ hb using uniform_kernel_exclusion D
  let Sizes := {s : Fin (n + 1) // 3 * n < 4 * s.val}
  choose A _ hdesc using (fun s : Sizes =>
    fixed_matrix_descent_contradiction (ι := CascadeIndex D) (σ := Fin s.val.val)
      (ℓ := ℓ) hD (by simpa [hcard] using s.property) b)
  let A₀ := 1 + ∑ s : Sizes, A s
  obtain ⟨K, hK, a, ha, hkernel⟩ := mahler_cascade_kernel d₁ d
  refine ⟨K, hK, a * A₀, Nat.mul_pos ha (by dsimp [A₀]; omega), ?_⟩
  intro B k hB hk H hH c hc hd hh hq
  by_contra! hval
  let T := (K * (B : ℝ) * H) ^ a
  have hker := hkernel B hB H hH c hc (fun r => ⟨hd r, hh r⟩)
  obtain ⟨hBT, s, V, free, Δ, hs, hΔ, hfree, hbound, htail⟩ := hker
  have hB₂ : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hT : 2 ≤ T := hB₂.trans hBT
  have hT₁ : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 2).trans hT
  have hsn : s ≤ n := by
    rw [← hcard, ← Fintype.card_fin s]
    exact Fintype.card_le_of_injective free free.injective
  let si : Sizes := ⟨⟨s, Nat.lt_succ_of_le hsn⟩, hs⟩
  have hAs : A si ≤ A₀ :=
    (Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ si)).trans
      (Nat.le_add_left ..)
  have hlarge : T ^ (A si) < (dyadicQ B k : ℝ) :=
    (pow_le_pow_right₀ hT₁ hAs).trans_lt (by simpa only [T, ← pow_mul] using hq)
  have hfree' : V.submatrix id free = Δ • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hfree, hij]
  have hqpos : 0 < (dyadicQ B k : ℝ) := by exact_mod_cast dyadicQ_pos (by omega : 0 < B) k
  exact hdesc si T (dyadicQ B k : ℝ) (cascadeVector D B k) V free Δ hΔ hfree'
    (fun i j => (hbound i j).1) (fun i j => (hbound i j).2) hT hlarge
    (cascadeVector_abs_le hB) (fun i => by
      have herr := (le_div_iff₀ (pow_pos hqpos _)).mp (htail k hk hval i)
      change |∑ a : CascadeIndex D, evalAtE (V i a) * (cascadeVector D B k a : ℝ)| *
        (dyadicQ B k : ℝ) ^ (2 * D) ≤ T at herr
      rw [mul_comm] at herr
      exact herr)
    (fun e v _ hq' hv hrel => hb e B k hB hk T hBT hq' v hv hrel)

/-- A dyadic value threshold yields the polynomial estimate at each exact `Y`-degree. -/
theorem polynomial_measure_of_dyadic_threshold {d₁ d : ℕ} (ht : HasDyadicValueThreshold d₁ d) :
    HasExactPolynomialMeasure (Real.exp 1) d₁ d := by
  obtain ⟨K, hK, a, ha, hthreshold⟩ := ht
  let C : ℝ := K * ((d + 1 : ℝ) * 4 ^ d) + 2
  have hC₂ : 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ K * ((d + 1 : ℝ) * 4 ^ d) by positivity]
  have hC : 1 ≤ C := by linarith
  let E := (d + 3) * a * 2
  let κ := E * (4 * (16 * d)) + d + 1
  refine ⟨C, hC, κ, by dsimp [κ]; omega, ?_⟩
  intro B hB H hH c htop hheight
  have hBr : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB₁ : (1 : ℝ) ≤ B := by linarith
  let S := C * (B : ℝ) * H
  have hCB : (B : ℝ) ≤ C * B := le_mul_of_one_le_left (by positivity) hC
  have hBS : (B : ℝ) ≤ S := hCB.trans (le_mul_of_one_le_right (by positivity) hH)
  have hHS : H ≤ S := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC hB₁)
  have hCS : C ≤ S := (le_mul_of_one_le_right (by positivity) hB₁).trans
    (le_mul_of_one_le_right (by positivity) hH)
  have hS : 1 ≤ S := hB₁.trans hBS
  let U : ℝ := (d + 1 : ℝ) * (4 * B : ℝ) ^ d * H
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (one_le_pow₀ (by linarith))) hH
  have hKBU : K * (B : ℝ) * U ≤ S ^ (d + 3) := calc
    _ = K * ((d + 1 : ℝ) * 4 ^ d) * (B : ℝ) ^ (d + 1) * H := by
      dsimp [U]
      rw [mul_pow, pow_succ]
      ring
    _ ≤ S * S ^ (d + 1) * S := by
      have hconst : K * ((d + 1 : ℝ) * 4 ^ d) ≤ C := by dsimp [C]; linarith
      gcongr
      exact hconst.trans hCS
    _ = _ := by rw [show d + 3 = (d + 1) + 1 + 1 by omega, pow_succ, pow_succ]; ring
  let t := (K * (B : ℝ) * U) ^ a
  have htB : (B : ℝ) ≤ t := by
    have hleft : (B : ℝ) ≤ K * B * U :=
      (le_mul_of_one_le_left (by positivity) hK).trans (le_mul_of_one_le_right (by positivity) hU)
    exact hleft.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (hB₁.trans hleft) ha)
  obtain ⟨k, hk, hklo, hkhi⟩ := exists_dyadicQ_between hB htB
  have hqS : (dyadicQ B k : ℝ) ≤ S ^ E := calc
    _ ≤ t ^ 2 := hkhi
    _ ≤ ((S ^ (d + 3)) ^ a) ^ 2 := by dsimp [t]; gcongr
    _ = _ := by simp [pow_mul, E]
  let A := 2 * (B - 1)
  have hA : 0 < A := by dsimp [A]; omega
  have hAV : (A : ℝ) = 2 * ((B : ℝ) - 1) := by
    simp [A, Nat.cast_sub (show 1 ≤ B by omega)]
  have hVB : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
    simp [Nat.cast_sub (show 1 ≤ B by omega)]
  have hA_le : (A : ℝ) ≤ S := by
    have ht : 2 * (B : ℝ) ≤ C * B := mul_le_mul_of_nonneg_right hC₂ (by positivity)
    rw [hAV]
    exact (show 2 * ((B : ℝ) - 1) ≤ 2 * B by linarith).trans
      (ht.trans (le_mul_of_one_le_right (by positivity) hH))
  let N := affineNumerator A B (B - 1) c
  have hNbound : ∀ r i, |((N r).coeff i : ℝ)| ≤ U := by
    intro r i
    have hh : 1 ≤ 2 * (B : ℝ) := by linarith
    have hAA : (A : ℝ) ≤ 2 * (B : ℝ) := by rw [hAV]; linarith
    have hBB : (B : ℝ) ≤ 2 * (B : ℝ) := by linarith
    have hVV : ((B - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by rw [hVB]; linarith
    simpa [U, N, show 2 * (2 * (B : ℝ)) = 4 * B by ring] using affineNumerator_height
      (zero_le_one.trans hH) hh hAA hBB hVV c hheight r i
  have hvalue := hthreshold B k hB hk U hU N (affineNumerator_top_ne_zero (by omega) c htop)
    (affineNumerator_degree A B (B - 1) c) hNbound hklo
  have hsub : ((B : ℝ) - ((B - 1 : ℕ) : ℝ) * xi B) / (A : ℝ) =
      tmSeries thueMorseBit (1 / (B : ℝ)) := by
    rw [hAV, hVB, xi_eq_tmSeries hB]
    have hn : (B : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hApos : 0 < (A : ℝ) := by exact_mod_cast hA
  rw [affineNumerator_eval hA, hsub, abs_mul, abs_of_pos (pow_pos hApos _)] at hvalue
  have hqpos : 0 < (dyadicQ B k : ℝ) := by exact_mod_cast dyadicQ_pos (by omega : 0 < B) k
  let p := |bivariateEval c (Real.exp 1) (tmSeries thueMorseBit (1 / (B : ℝ)))|
  rw [inv_eq_one_div, div_lt_iff₀ (pow_pos hqpos _)] at hvalue
  have hprod : (A : ℝ) ^ d * (dyadicQ B k : ℝ) ^ (4 * (16 * d)) ≤ S ^ κ := calc
    _ ≤ S ^ d * (S ^ E) ^ (4 * (16 * d)) := by gcongr
    _ = S ^ (E * (4 * (16 * d)) + d) := by rw [← pow_mul, mul_comm, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hS (by dsimp [κ]; omega)
  have hone : 1 ≤ p * S ^ κ := (le_of_lt (show 1 < (A : ℝ) ^ d * p *
      (dyadicQ B k : ℝ) ^ (4 * (16 * d)) from hvalue)).trans (by
    rw [mul_comm ((A : ℝ) ^ d) p, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hS) _)]
  exact hone

/-- Combine the dyadic thresholds in positive degree with the exponential measure in degree zero. -/
theorem hasPolynomialMeasure_of_dyadic_thresholds (d₁ d₂ : ℕ)
    (h : ∀ d, 1 ≤ d → d ≤ d₂ → HasDyadicValueThreshold d₁ d) :
    HasPolynomialMeasure (Real.exp 1) d₁ d₂ := by
  apply hasPolynomialMeasure_of_exact
  intro d hd
  rcases d with _ | d
  · exact hasExactPolynomialMeasure_exp_one_zero d₁
  · exact polynomial_measure_of_dyadic_threshold (h _ (by omega) hd)

private def xSquaredSubY (i : Fin 3) (j : Fin 2) : ℤ :=
  if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0

/-- The coefficient array for `X² - Y` meets the theorem's hypotheses at radix two and height one. -/
theorem polynomial_measure_x_squared_sub_y_of_measure
    (h : HasPolynomialMeasure (Real.exp 1) 2 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (C * 2) ^ (-(κ : ℤ)) ≤
      |(Real.exp 1) ^ (2 : ℕ) - tmSeries thueMorseBit (1 / (2 : ℝ))| := by
  obtain ⟨C, hC, κ, hκ, hm⟩ := h
  have hnonzero : ∃ i j, xSquaredSubY i j ≠ 0 := ⟨2, 0, by decide⟩
  have hheight (i : Fin 3) (j : Fin 2) : |(xSquaredSubY i j : ℝ)| ≤ 1 := by
    unfold xSquaredSubY
    split
    · exact_mod_cast (show |(1 : ℤ)| ≤ 1 by decide)
    · split <;> simp
  have heval (x y : ℝ) : bivariateEval xSquaredSubY x y = x ^ (2 : ℕ) - y := by
    simp [bivariateEval, xSquaredSubY, Fin.sum_univ_succ, sub_eq_add_neg, add_comm]
  refine ⟨C, hC, κ, hκ, ?_⟩
  simpa only [mul_one, heval, Nat.cast_ofNat] using hm 2 (by decide) 1 le_rfl xSquaredSubY hnonzero hheight

/-- Theorem 1, with constants uniform in the integer radix and height. -/
theorem effective_polynomial_measure_e_thueMorse (d₁ d₂ : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
        ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
          (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
              (c i j : ℝ) * (Real.exp 1) ^ (i : ℕ) *
                (tmSeries thueMorseBit (1 / (B : ℝ))) ^ (j : ℕ)| := by
  apply hasPolynomialMeasure_of_dyadic_thresholds d₁ d₂
  intro d hd _
  cases d with
  | zero => omega
  | succ d => exact dyadic_value_threshold d₁ d

/-- Corollary 1, with constants also depending on the nonzero rational exponent. -/
theorem effective_polynomial_measure_exp_rat_thueMorse (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
        ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
          (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
              (c i j : ℝ) * (Real.exp (r : ℝ)) ^ (i : ℕ) *
                (tmSeries thueMorseBit (1 / (B : ℝ))) ^ (j : ℕ)| :=
  hasPolynomialMeasure_exp_rat effective_polynomial_measure_e_thueMorse r hr d₁ d₂

/-- Theorem 1 applied to `X² - Y`, of bidegree `(2, 1)` and height one, at radix two. -/
theorem effective_polynomial_measure_x_squared_sub_y :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (C * 2) ^ (-(κ : ℤ)) ≤
      |(Real.exp 1) ^ (2 : ℕ) - tmSeries thueMorseBit (1 / (2 : ℝ))| :=
  polynomial_measure_x_squared_sub_y_of_measure (effective_polynomial_measure_e_thueMorse 2 1)

end EffectiveEM
