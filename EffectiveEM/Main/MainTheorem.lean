import EffectiveEM.Cascade.AffineTransform
import EffectiveEM.Descent.BoundedDescent
import EffectiveEM.Cascade.KernelExclusion
import EffectiveEM.Cascade.MahlerCascadeKernel
import EffectiveEM.Main.DegreeBound
import EffectiveEM.Main.MeasureByDegree
import EffectiveEM.Main.RationalExponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Uniform polynomial measures with computable constants

The cascade and kernel exclusion use a common scale. The cost of the
fixed-matrix descent enters its coefficient, leaving only the grading cutoff
in its exponent. Taking the maximum of the coefficients over the exact
second degrees gives a uniform bound for all nonzero coefficient arrays.
-/

set_option maxRecDepth 4096

namespace EffectiveEM

open scoped Matrix

open Polynomial Mahler EffectiveEM.Subspace Cascade Descent

/-- The threshold supplied by the cascade and the fixed-matrix contradiction. -/
def DyadicValueThresholdAt (d₁ d : ℕ) (K : ℝ) (a : ℕ) : Prop :=
    ∀ (B k : ℕ), 2 ≤ B → 1 ≤ k → ∀ U : ℝ, 1 ≤ U →
      ∀ C : Fin (d + 1) → ℤ[X], C (Fin.last d) ≠ 0 →
        (∀ r, (C r).natDegree ≤ d₁) → (∀ r i, |((C r).coeff i : ℝ)| ≤ U) →
        (K * (B : ℝ) * U) ^ a < (dyadicQ B k : ℝ) →
          ((dyadicQ B k : ℝ) ^ (4 * (16 * d)))⁻¹ <
            |∑ r, (C r).eval₂ (Int.castRingHom ℝ) (Real.exp 1) * (xi B) ^ r.val|

/-- Existence of a polynomial threshold, uniform in the radix. -/
def HasDyadicValueThreshold (d₁ d : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ a : ℕ, 1 ≤ a ∧ DyadicValueThresholdAt d₁ d K a

/-- A single scale suffices for both the descent and the exclusion of short relations. -/
private theorem scale_bounds {B H R K J q : ℝ} {a L e : ℕ}
    (hb : 1 ≤ B) (hh : 1 ≤ H) (hr : 1 ≤ R) (hk : 1 ≤ K) (hj : 0 ≤ J)
    (hq : ((K + R + J) * B * H) ^ ((a * L + 2) * (e + 1)) < q) :
    let V := R * ((K * B * H) ^ a) ^ L
    V < q ∧ J * B ^ e * V ^ (e + 1) < q := by
  let S := (K + R + J) * B * H
  have hs : K + R + J ≤ S :=
    (le_mul_of_one_le_right (by positivity) hb).trans (le_mul_of_one_le_right (by positivity) hh)
  have hK : K ≤ K + R + J := by linarith
  have hS := hk.trans (hK.trans hs)
  have hB : B ≤ S := (le_mul_of_one_le_left (by positivity) (hk.trans hK)).trans
    (le_mul_of_one_le_right (by positivity) hh)
  have hR : R ≤ S := (show R ≤ K + R + J by linarith).trans hs
  have hJ : J ≤ S := (show J ≤ K + R + J by linarith).trans hs
  have hT : K * B * H ≤ S := by unfold S; gcongr
  have hv : R * ((K * B * H) ^ a) ^ L ≤ S ^ (a * L + 1) := by
    rw [← pow_mul, pow_succ', mul_comm R, mul_comm S]
    gcongr
  constructor
  · exact hv.trans_lt ((pow_le_pow_right₀ hS
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos e)))).trans_lt hq)
  · refine lt_of_le_of_lt ?_ hq
    calc
      _ ≤ S * S ^ e * (S ^ (a * L + 1)) ^ (e + 1) := by gcongr
      _ = S ^ ((a * L + 2) * (e + 1)) := by
        rw [← pow_succ', ← pow_mul, ← pow_add]
        congr 1
        ring

/-- Combined coefficient of the scale threshold before the affine substitution. -/
def dyadicCost (l d : ℕ) : ℕ :=
  let D := 16 * d
  let ℓ := 4 * d * Nat.pow D 2 * l
  cascadeC0 l d + descentBound (Nat.pow (D + 1) 2) D ℓ +
    kernelCost D (mahlerC D) (mahlerExp D)

theorem one_le_dyadicCost (l d : ℕ) : 1 ≤ dyadicCost l d :=
  (one_le_cascadeC0 l d).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

private theorem cascade_contradiction {D ℓ a B k s : ℕ} {K H : ℝ}
    (hD : 16 ≤ D) (hB : 2 ≤ B) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hs : 3 * (D + 1) ^ 2 < 4 * s)
    (V : Matrix (Fin s) (CascadeIndex D) ℤ[X]) (free : Fin s ↪ CascadeIndex D) (Δ : ℤ[X])
    (hΔ : Δ ≠ 0) (hfree : V.submatrix id free = Δ • 1)
    (hdeg : ∀ i j, (V i j).natDegree ≤ ℓ)
    (hheight : ∀ i j r, |((V i j).coeff r : ℝ)| ≤ (K * B * H) ^ a)
    (hT : 2 ≤ (K * B * H) ^ a)
    (htail : ∀ i, (dyadicQ B k : ℝ) ^ (2 * D) *
      |((V.map evalAtE) *ᵥ fun j => (cascadeVector D B k j : ℝ)) i| ≤ (K * B * H) ^ a)
    (hq : let n := (D + 1) ^ 2
          let L := 18 * (n * n * (ℓ + 1) + 1)
          ((K + descentBound n D ℓ + kernelCost D (mahlerC D) (mahlerExp D)) * B * H) ^
            ((a * L + 2) * (mahlerExp D + 1)) < (dyadicQ B k : ℝ)) : False := by
  let n := (D + 1) ^ 2
  let L := 18 * (n * n * (ℓ + 1) + 1)
  have hcard : Fintype.card (CascadeIndex D) = n := by simp [CascadeIndex, n, pow_two]
  have hdesc := bounded_matrix_descent_contradiction (ι := CascadeIndex D) (σ := Fin s)
    (ℓ := ℓ) hD (by simpa only [hcard, Fintype.card_fin] using hs)
  rw [hcard] at hdesc
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hR : 1 ≤ (descentBound n D ℓ : ℝ) := by exact_mod_cast one_le_descentBound n D ℓ
  obtain ⟨hlarge, hsep⟩ := scale_bounds (a := a) (L := L) (e := mahlerExp D)
    hb hH hR hK (Nat.cast_nonneg _) hq
  have hv := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (one_le_two.trans hT) (n := L))
  exact hdesc _ _ _ V free Δ hΔ hfree hdeg hheight hT hlarge (cascadeVector_abs_le hB) htail
    (kernel_exclusion_explicit (one_le_mahlerC D)
      (mahler_transcendence_measure_explicit D (by omega)) hB hv hsep)

/-- The cascade and fixed-matrix descent at a prescribed scale. -/
theorem dyadic_value_threshold_explicit (d₁ d : ℕ) :
    DyadicValueThresholdAt d₁ (d + 1) (dyadicCost d₁ (d + 1)) (dyadicExponent d₁ (d + 1)) := by
  classical
  let D := 16 * (d + 1)
  let ℓ := 4 * (d + 1) * D ^ 2 * d₁
  let n := (D + 1) ^ 2
  let L := 18 * (n * n * (ℓ + 1) + 1)
  let a := cascadeA0 d₁ (d + 1)
  let K := cascadeC0 d₁ (d + 1)
  let J := kernelCost D (mahlerC D) (mahlerExp D)
  let R := descentBound n D ℓ
  have hD : 16 ≤ D := by dsimp [D]; omega
  obtain ⟨hK, _, hkernel⟩ := mahler_cascade_kernel_explicit d₁ d
  intro B k hB hk H hH c hc hd hh hq
  by_contra! hval
  let T := ((K : ℝ) * (B : ℝ) * H) ^ a
  have hker := hkernel B hB H hH c hc (fun r => ⟨hd r, hh r⟩)
  obtain ⟨hBT, s, V, free, Δ, hs, hΔ, hfree, hbound, htail⟩ := hker
  have hB₂ : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hT : 2 ≤ T := hB₂.trans hBT
  change (((K + R + J : ℕ) : ℝ) * B * H) ^ ((a * L + 2) * (mahlerExp D + 1)) < _ at hq
  rw [Nat.cast_add, Nat.cast_add] at hq
  have hfree' : V.submatrix id free = Δ • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hfree, hij]
  have hqpos : 0 < (dyadicQ B k : ℝ) := by exact_mod_cast dyadicQ_pos (by omega : 0 < B) k
  exact cascade_contradiction (ℓ := ℓ) (a := a) hD hB hK hH hs V free Δ hΔ hfree'
    (fun i j => (hbound i j).1) (fun i j => (hbound i j).2) hT (fun i => by
      have herr := (le_div_iff₀ (pow_pos hqpos _)).mp (htail k hk hval i)
      change |∑ a : CascadeIndex D, evalAtE (V i a) * (cascadeVector D B k a : ℝ)| *
        (dyadicQ B k : ℝ) ^ (2 * D) ≤ T at herr
      rw [mul_comm] at herr
      exact herr) hq

theorem one_le_dyadicExponent (l d : ℕ) : 1 ≤ dyadicExponent l d := by
  unfold dyadicExponent
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- The positive-degree threshold in existential form. -/
theorem dyadic_value_threshold (d₁ d : ℕ) : HasDyadicValueThreshold d₁ (d + 1) :=
  ⟨_, by exact_mod_cast one_le_dyadicCost d₁ (d + 1), _,
    one_le_dyadicExponent d₁ (d + 1), dyadic_value_threshold_explicit d₁ d⟩

/-- A dyadic value threshold yields the polynomial estimate at each exact `Y`-degree. -/
theorem exactMeasureAt_of_dyadic_threshold {d₁ d a : ℕ} {K : ℝ}
    (hK : 1 ≤ K) (ha : 1 ≤ a) (hthreshold : DyadicValueThresholdAt d₁ d K a) :
    ExactMeasureAt (Real.exp 1) d₁ d (K * ((d + 1 : ℝ) * 4 ^ d) + 2)
      ((d + 3) * a * 2 * (4 * (16 * d)) + d + 1) := by
  let C : ℝ := K * ((d + 1 : ℝ) * 4 ^ d) + 2
  have hC₂ : 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ K * ((d + 1 : ℝ) * 4 ^ d) by positivity]
  have hC : 1 ≤ C := by linarith
  let E := (d + 3) * a * 2
  let κ := E * (4 * (16 * d)) + d + 1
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

theorem polynomial_measure_of_dyadic_threshold {d₁ d : ℕ} (ht : HasDyadicValueThreshold d₁ d) :
    HasExactPolynomialMeasure (Real.exp 1) d₁ d := by
  obtain ⟨K, hK, a, ha, hthreshold⟩ := ht
  exact ⟨_, one_le_two.trans (le_add_of_nonneg_left (by positivity)), _, Nat.succ_pos _,
    exactMeasureAt_of_dyadic_threshold hK ha hthreshold⟩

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

/-- Coefficient for the transformed polynomial at a single positive second degree. -/
def affineCost (l d : ℕ) : ℕ := dyadicCost l d * ((d + 1) * Nat.pow 4 d) + 2

/-- Uniform coefficient for Theorem 1, maximized over the actual second degree. -/
def eThueMorseC (d₁ d₂ : ℕ) : ℕ :=
  Nat.rec (Hermite.expCost d₁ 1 1) (fun d prev => max prev (affineCost d₁ (d + 1))) d₂

theorem eThueMorseC_mono (l : ℕ) : Monotone (eThueMorseC l) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem one_le_eThueMorseC (d₁ d₂ : ℕ) : 1 ≤ eThueMorseC d₁ d₂ :=
  (show 1 ≤ eThueMorseC d₁ 0 from Hermite.expCost_pos ..).trans
    (eThueMorseC_mono d₁ (Nat.zero_le d₂))

private theorem exact_e_thueMorse (l d : ℕ) :
    ExactMeasureAt (Real.exp 1) l d (eThueMorseC l d) (eThueMorseKappa l d) := by
  cases d with
  | zero =>
    exact (exactMeasureAt_exp_one_zero l).mono
      (by exact_mod_cast (show 1 ≤ Hermite.expCost l 1 1 from Hermite.expCost_pos ..))
      le_rfl (by simp [eThueMorseKappa, Nat.add_comm])
  | succ d =>
    have hK : 1 ≤ (dyadicCost l (d + 1) : ℝ) := by exact_mod_cast one_le_dyadicCost l (d + 1)
    have ha := one_le_dyadicExponent l (d + 1)
    apply (exactMeasureAt_of_dyadic_threshold hK ha (dyadic_value_threshold_explicit l d)).mono
    · exact one_le_two.trans (le_add_of_nonneg_left (by positivity))
    · have h : affineCost l (d + 1) ≤ eThueMorseC l (d + 1) := le_max_right _ _
      simpa only [affineCost, Nat.pow_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
        Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
    · exact Nat.le_add_right ..

/-- Theorem 1, with constants uniform in the integer radix and height. -/
theorem effective_polynomial_measure_e_thueMorse_explicit (d₁ d₂ : ℕ) :
    ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
        ((eThueMorseC d₁ d₂ : ℝ) * (B : ℝ) * H) ^ (-(eThueMorseKappa d₁ d₂ : ℤ)) ≤
          |∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
            (c i j : ℝ) * (Real.exp 1) ^ (i : ℕ) *
              (tmSeries thueMorseBit (1 / (B : ℝ))) ^ (j : ℕ)| := by
  apply measure_of_exact_at
  intro d hd
  exact (exact_e_thueMorse d₁ d).mono (by exact_mod_cast one_le_eThueMorseC d₁ d)
    (by exact_mod_cast eThueMorseC_mono d₁ hd) (eThueMorseKappa_mono d₁ hd)

/-- Uniform coefficient for the rational-exponent measure of Corollary 1. -/
def expRatThueMorseC (r : ℚ) (d₁ d₂ : ℕ) : ℕ := rationalMeasureC eThueMorseC r d₁ d₂

/-- Uniform exponent for the rational-exponent measure of Corollary 1. -/
def expRatThueMorseKappa (r : ℚ) (d₁ d₂ : ℕ) : ℕ := rationalMeasureKappa eThueMorseKappa r d₁ d₂

theorem one_le_expRatThueMorseC (r : ℚ) (d₁ d₂ : ℕ) : 1 ≤ expRatThueMorseC r d₁ d₂ :=
  one_le_rationalMeasureC eThueMorseC one_le_eThueMorseC r d₁ d₂

theorem one_le_expRatThueMorseKappa (r : ℚ) (d₁ d₂ : ℕ) : 1 ≤ expRatThueMorseKappa r d₁ d₂ :=
  one_le_rationalMeasureKappa eThueMorseKappa r d₁ d₂

/-- Corollary 1, with constants also depending on the nonzero rational exponent. -/
theorem effective_polynomial_measure_exp_rat_thueMorse_explicit (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ) :
    ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
        ((expRatThueMorseC r d₁ d₂ : ℝ) * (B : ℝ) * H) ^ (-(expRatThueMorseKappa r d₁ d₂ : ℤ)) ≤
          |∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
            (c i j : ℝ) * (Real.exp (r : ℝ)) ^ (i : ℕ) *
              (tmSeries thueMorseBit (1 / (B : ℝ))) ^ (j : ℕ)| :=
  rationalMeasure_explicit eThueMorseC eThueMorseKappa one_le_eThueMorseC
    effective_polynomial_measure_e_thueMorse_explicit r hr d₁ d₂

/-- Theorem 1, in existential form. -/
theorem effective_polynomial_measure_e_thueMorse (d₁ d₂ : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
        ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
          (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
              (c i j : ℝ) * (Real.exp 1) ^ (i : ℕ) *
                (tmSeries thueMorseBit (1 / (B : ℝ))) ^ (j : ℕ)| :=
  ⟨_, by exact_mod_cast one_le_eThueMorseC d₁ d₂, _, one_le_eThueMorseKappa d₁ d₂,
    effective_polynomial_measure_e_thueMorse_explicit d₁ d₂⟩

/-- Corollary 1, in existential form. -/
theorem effective_polynomial_measure_exp_rat_thueMorse (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧
      ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
        ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
          (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
              (c i j : ℝ) * (Real.exp (r : ℝ)) ^ (i : ℕ) *
                (tmSeries thueMorseBit (1 / (B : ℝ))) ^ (j : ℕ)| :=
  ⟨_, by exact_mod_cast one_le_expRatThueMorseC r d₁ d₂, _, one_le_expRatThueMorseKappa r d₁ d₂,
    effective_polynomial_measure_exp_rat_thueMorse_explicit r hr d₁ d₂⟩

/-- Theorem 1 applied to `X² - Y`, of bidegree `(2, 1)` and height one, at radix two. -/
theorem effective_polynomial_measure_x_squared_sub_y :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (C * 2) ^ (-(κ : ℤ)) ≤
      |(Real.exp 1) ^ (2 : ℕ) - tmSeries thueMorseBit (1 / (2 : ℝ))| :=
  polynomial_measure_x_squared_sub_y_of_measure (effective_polynomial_measure_e_thueMorse 2 1)

end EffectiveEM
