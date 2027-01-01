module

public import EffectiveEM.Mahler.ThueMorse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Thue–Morse Mahler product -/

public section
namespace EffectiveEM.Mahler

open Finset Filter
open scoped Topology

/-- The sign corresponding to the parity of the binary digit sum. -/
@[expose] def mahlerSign (n : ℕ) : ℤ := 1 - 2 * thueMorseBit n

/-- The integral formal power series of the Mahler product. -/
@[expose] def mahlerSeries : PowerSeries ℤ := PowerSeries.mk mahlerSign

@[simp] theorem coeff_mahlerSeries (n : ℕ) : PowerSeries.coeff n mahlerSeries = mahlerSign n :=
  PowerSeries.coeff_mk n _

@[simp] theorem mahlerSign_zero : mahlerSign 0 = 1 := by
  simp [mahlerSign, thueMorseBit_spec.zero]

@[simp] theorem mahlerSign_even (n : ℕ) : mahlerSign (2 * n) = mahlerSign n := by
  simp [mahlerSign, thueMorseBit_spec.even]

@[simp] theorem mahlerSign_odd (n : ℕ) : mahlerSign (2 * n + 1) = -mahlerSign n := by
  simp only [mahlerSign, thueMorseBit_spec.odd]
  ring

theorem mahlerSign_eq_of_digits (n : ℕ) :
    mahlerSign n = (-1 : ℤ) ^ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.sum_cons, pow_add,
      ← ih (n / 2) (by omega)]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
    · conv_lhs => rw [show n = 2 * (n / 2) by omega]
      simp [h]
    · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
      simp [h]

theorem norm_mahlerSign {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    ‖(mahlerSign n : 𝕜)‖ = 1 := by
  simp [mahlerSign_eq_of_digits, norm_pow]

/-- The signed Thue–Morse generating series on the open unit ball. -/
@[expose] noncomputable def mahlerF {𝕜 : Type*} [NormedField 𝕜] (z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (mahlerSign n : 𝕜) * z ^ n

/-- The Mahler product truncated after `k` factors. -/
@[expose] def mahlerPartialProduct {R : Type*} [CommRing R] (z : R) (k : ℕ) : R :=
  ∏ j ∈ range k, (1 - z ^ (2 ^ j : ℕ))

/-- The Mahler value at the reciprocal of the integer base. -/
@[expose] noncomputable def xi (B : ℕ) : ℝ := mahlerF (1 / (B : ℝ))

section Ring

variable {R : Type*} [CommRing R]

private theorem sum_range_pairs (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, add_assoc]

private theorem mahlerPair (z : R) (n : ℕ) :
    (mahlerSign (2 * n) : R) * z ^ (2 * n) +
      (mahlerSign (2 * n + 1) : R) * z ^ (2 * n + 1) =
        (1 - z) * ((mahlerSign n : R) * (z ^ 2) ^ n) := by
  simp only [mahlerSign_even, mahlerSign_odd, Int.cast_neg, pow_succ z (2 * n), pow_mul z 2 n]
  ring

theorem mahlerPartialProduct_eq_sum (z : R) (k : ℕ) :
    mahlerPartialProduct z k = ∑ n ∈ range (2 ^ k), (mahlerSign n : R) * z ^ n := by
  induction k generalizing z with
  | zero => simp [mahlerPartialProduct]
  | succ k ih =>
    rw [pow_succ' (2 : ℕ), sum_range_pairs]
    simp_rw [mahlerPair, ← mul_sum, ← ih]
    rw [mahlerPartialProduct, prod_range_succ', mahlerPartialProduct]
    simp [pow_succ' (2 : ℕ), pow_mul, mul_comm]

end Ring

section Field

variable {𝕜 : Type*} [NormedField 𝕜]

theorem summable_mahlerF [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (mahlerSign n : 𝕜) * z ^ n) := by
  apply (summable_geometric_of_lt_one (norm_nonneg _) hz).of_norm_bounded
  intro n
  simp [norm_mul, norm_pow, norm_mahlerSign]

theorem mahlerF_functional [CompleteSpace 𝕜] (z : 𝕜) (hz : ‖z‖ < 1) :
    mahlerF z = (1 - z) * mahlerF (z ^ 2) := by
  let f (n : ℕ) := (mahlerSign n : 𝕜) * z ^ n
  have hz₂ : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have he : (fun n ↦ f (2 * n)) = fun n ↦ (mahlerSign n : 𝕜) * (z ^ 2) ^ n := by
    funext n
    simp [f, pow_mul z 2 n]
  have ho : (fun n ↦ f (2 * n + 1)) = fun n ↦ -z * ((mahlerSign n : 𝕜) * (z ^ 2) ^ n) := by
    funext n
    simp only [f, mahlerSign_odd, Int.cast_neg, pow_succ z (2 * n), pow_mul z 2 n]
    ring
  have hs := summable_mahlerF hz₂
  have hse : Summable (fun n ↦ f (2 * n)) := he ▸ hs
  have hso : Summable (fun n ↦ f (2 * n + 1)) := ho ▸ hs.mul_left (-z)
  change ∑' n, f n = _
  rw [← tsum_even_add_odd hse hso, he, ho, tsum_mul_left, ← mahlerF]
  ring

theorem mahlerF_iterate [CompleteSpace 𝕜] (z : 𝕜) (hz : ‖z‖ < 1) (k : ℕ) :
    mahlerF z = mahlerPartialProduct z k * mahlerF (z ^ (2 ^ k : ℕ)) := by
  induction k with
  | zero => simp [mahlerPartialProduct]
  | succ k ih =>
    have hk : ‖z ^ (2 ^ k : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
    rw [ih, mahlerF_functional _ hk, pow_succ (2 : ℕ), pow_mul, ← mul_assoc]
    simp [mahlerPartialProduct, prod_range_succ]

theorem tendsto_mahlerPartialProduct [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    Tendsto (mahlerPartialProduct z) atTop (𝓝 (mahlerF z)) := by
  convert (summable_mahlerF hz).hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))) using 1
  · exact funext (mahlerPartialProduct_eq_sum z)
  · rfl

theorem hasProd_mahlerF [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    HasProd (fun n : ℕ ↦ 1 - z ^ (2 ^ n : ℕ)) (mahlerF z) := by
  have hsum : Summable (fun n : ℕ ↦ ‖z ^ (2 ^ n : ℕ)‖) := by
    simp only [norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hz).comp_injective
      (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  have hprod := multipliable_one_sub_of_summable hsum
  have hlim := hprod.hasProd.tendsto_prod_nat
  have heq : (∏' n : ℕ, (1 - z ^ (2 ^ n : ℕ))) = mahlerF z :=
    tendsto_nhds_unique hlim (tendsto_mahlerPartialProduct hz)
  exact heq ▸ hprod.hasProd

theorem mahlerF_eq_tprod [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    mahlerF z = ∏' n : ℕ, (1 - z ^ (2 ^ n : ℕ)) :=
  (hasProd_mahlerF hz).tprod_eq.symm

theorem norm_mahlerF_le [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    ‖mahlerF z‖ ≤ (1 - ‖z‖)⁻¹ := by
  have heq : (fun n ↦ ‖(mahlerSign n : 𝕜) * z ^ n‖) = fun n ↦ ‖z‖ ^ n := by
    funext n
    simp [norm_mul, norm_mahlerSign, norm_pow]
  unfold mahlerF
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · rw [heq]
    exact summable_geometric_of_lt_one (norm_nonneg _) hz
  · rw [heq, tsum_geometric_of_lt_one (norm_nonneg _) hz]

theorem norm_mahlerF_sub_one_le [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    ‖mahlerF z - 1‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have heq : (fun n ↦ ‖(mahlerSign (n + 1) : 𝕜) * z ^ (n + 1)‖) =
      fun n ↦ ‖z‖ * ‖z‖ ^ n := by
    funext n
    simp [norm_mul, norm_mahlerSign, norm_pow, pow_succ']
  rw [mahlerF, (summable_mahlerF hz).tsum_eq_zero_add]
  simp only [mahlerSign_zero, Int.cast_one, pow_zero, mul_one, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · rw [heq]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left _
  · rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hz, div_eq_mul_inv]

theorem mahlerF_upper [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ ≤ 1 / 2) :
    ‖mahlerF z‖ ≤ 2 := by
  refine (norm_mahlerF_le (by linarith)).trans ?_
  exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

theorem mahlerF_lower [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ ≤ 1 / 2) :
    (0.35 : ℝ) < ‖mahlerF z‖ := by
  have hprod : mahlerPartialProduct (1 / 2 : ℝ) 4 ≤ ‖mahlerPartialProduct z 4‖ := by
    rw [mahlerPartialProduct, mahlerPartialProduct, norm_prod]
    apply Finset.prod_le_prod₀
    · intro n _
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · intro n _
      have h₁ : ‖z‖ ^ (2 ^ n : ℕ) ≤ (1 / 2 : ℝ) ^ (2 ^ n : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg z) hz _
      have h₂ : (1 : ℝ) ≤ ‖1 - z ^ (2 ^ n : ℕ)‖ + ‖z‖ ^ (2 ^ n : ℕ) := by
        rw [← norm_pow]
        calc
          1 = ‖(1 - z ^ (2 ^ n : ℕ)) + z ^ (2 ^ n : ℕ)‖ := by simp
          _ ≤ _ := norm_add_le _ _
      linarith
  have htail : (32767 / 32768 : ℝ) ≤ ‖mahlerF (z ^ (2 ^ 4 : ℕ))‖ := by
    have h₁ : ‖z ^ (2 ^ 4 : ℕ)‖ ≤ (1 / 65536 : ℝ) := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans_eq (by norm_num)
    have h₂ := norm_mahlerF_sub_one_le (h₁.trans_lt (by norm_num))
    have h₃ : ‖z ^ (2 ^ 4 : ℕ)‖ / (1 - ‖z ^ (2 ^ 4 : ℕ)‖) ≤ 1 / 32768 := by
      calc
        _ ≤ (1 / 65536) / (1 - (1 / 65536)) :=
          div_le_div₀ (by norm_num) h₁ (by norm_num) (sub_le_sub_left h₁ _)
        _ ≤ _ := by norm_num
    have h₄ : (1 : ℝ) ≤ ‖mahlerF (z ^ (2 ^ 4 : ℕ))‖ + ‖mahlerF (z ^ (2 ^ 4 : ℕ)) - 1‖ := by
      simpa only [norm_one, norm_sub_rev] using norm_le_insert (mahlerF (z ^ (2 ^ 4 : ℕ))) (1 : 𝕜)
    calc
      32767 / 32768 = 1 - 1 / 32768 := by norm_num
      _ ≤ _ := sub_le_iff_le_add.mpr (h₄.trans (add_le_add_right (h₂.trans h₃) _))
  rw [mahlerF_iterate z (by linarith) 4, norm_mul]
  refine lt_of_lt_of_le ?_ (mul_le_mul hprod htail (by norm_num) (norm_nonneg _))
  norm_num [mahlerPartialProduct, prod_range_succ]

end Field

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

theorem mahlerF_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (mahlerF : 𝕜 → 𝕜)
      (FormalMultilinearSeries.ofScalars 𝕜 fun n ↦ (mahlerSign n : 𝕜)) 0 1 := by
  let c : ℕ → 𝕜 := fun n ↦ mahlerSign n
  have hr : 1 ≤ (FormalMultilinearSeries.ofScalars 𝕜 c).radius := by
    simpa using FormalMultilinearSeries.inv_le_ofScalars_radius_of_tendsto 𝕜 c (r := 1)
      (by simp [c, norm_mahlerSign])
  have hF : FormalMultilinearSeries.ofScalarsSum c = (mahlerF : 𝕜 → 𝕜) := by
    funext z
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [c, smul_eq_mul, mahlerF]
  rw [← hF]
  exact ((FormalMultilinearSeries.ofScalars 𝕜 c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hr)).mono zero_lt_one hr

theorem mahlerF_analyticAt {z : 𝕜} (hz : ‖z‖ < 1) : AnalyticAt 𝕜 mahlerF z := by
  apply mahlerF_hasFPowerSeriesOnBall.analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (1 : ℝ)) |>.mpr hz

end Analytic

theorem mahlerPartialProduct_pos_le_one {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1) (k : ℕ) :
    0 < mahlerPartialProduct τ k ∧ mahlerPartialProduct τ k ≤ 1 := by
  unfold mahlerPartialProduct
  have hpos (j : ℕ) : 0 < 1 - τ ^ (2 ^ j : ℕ) :=
    sub_pos.mpr (pow_lt_one₀ hτ hτ' (by positivity))
  refine ⟨prod_pos (fun j _ ↦ hpos j), prod_le_one₀ (fun j _ ↦ (hpos j).le) ?_⟩
  exact fun j _ ↦ sub_le_self _ (pow_nonneg hτ _)

theorem mahlerF_near_one {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) :
    0 < mahlerF τ ∧ mahlerF τ ≤ 1 ∧ 1 - mahlerF τ ≤ τ / (1 - τ) := by
  have hnτ : ‖τ‖ = τ := Real.norm_of_nonneg hτ
  have hlt : ‖τ‖ < 1 := by rw [hnτ]; linarith
  have hlim := tendsto_mahlerPartialProduct hlt
  have hbounds (n : ℕ) := mahlerPartialProduct_pos_le_one hτ (by linarith) n
  have hnonneg := ge_of_tendsto' hlim (fun n ↦ (hbounds n).1.le)
  have habs := mahlerF_lower (show ‖τ‖ ≤ 1 / 2 by rwa [hnτ])
  rw [Real.norm_of_nonneg hnonneg] at habs
  refine ⟨by linarith, le_of_tendsto' hlim (fun n ↦ (hbounds n).2), ?_⟩
  have h := norm_mahlerF_sub_one_le hlt
  rw [hnτ, Real.norm_eq_abs, abs_le] at h
  linarith [h.1]

theorem xi_eq_tmSeries {B : ℕ} (hB : 2 ≤ B) :
    xi B = (B : ℝ) / ((B : ℝ) - 1) - 2 * tmSeries thueMorseBit (1 / (B : ℝ)) := by
  let z : ℝ := 1 / (B : ℝ)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := by
    dsimp [z]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < B)]
    linarith
  have hgeo := summable_geometric_of_lt_one hz hz'
  have ht := summable_tmTerm thueMorseBit_spec (x := z) (by rwa [abs_of_nonneg hz])
  have hterm (n : ℕ) :
      (mahlerSign n : ℝ) * z ^ n = z ^ n - 2 * ((thueMorseBit n : ℝ) * z ^ n) := by
    simp only [mahlerSign, Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
    ring
  change (∑' n : ℕ, (mahlerSign n : ℝ) * z ^ n) = _
  simp_rw [hterm]
  rw [hgeo.tsum_sub (ht.mul_left 2), tsum_mul_left, tsum_geometric_of_lt_one hz hz']
  change (1 - 1 / (B : ℝ))⁻¹ - 2 * tmSeries thueMorseBit z = _
  congr 1
  field_simp

end EffectiveEM.Mahler
