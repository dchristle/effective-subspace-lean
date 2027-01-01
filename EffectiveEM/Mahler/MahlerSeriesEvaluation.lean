module

public import EffectiveEM.Mahler.MahlerProduct
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Substitution in the Mahler series -/

public section
namespace EffectiveEM.Mahler

open Finset Polynomial

theorem mahlerSeries_functional : mahlerSeries =
    (1 - PowerSeries.X) * PowerSeries.expand 2 (by decide) mahlerSeries := by
  rw [sub_mul, one_mul]
  ext n
  rw [map_sub, coeff_mahlerSeries]
  cases n with
  | zero =>
    simp only [mahlerSign_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_expand, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mahlerSeries, mahlerSign_zero]
  | succ n =>
    rw [show PowerSeries.X * PowerSeries.expand 2 (by decide) mahlerSeries =
      PowerSeries.X ^ 1 * PowerSeries.expand 2 (by decide) mahlerSeries by rw [pow_one],
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hn | hn
    · have he : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hn
      have ho : ¬ 2 ∣ n + 1 := fun h ↦ by have := Nat.dvd_iff_mod_eq_zero.mp h; omega
      simp only [he, ho, ite_true, ite_false, coeff_mahlerSeries, zero_sub]
      conv_lhs => rw [show n + 1 = 2 * (n / 2) + 1 by omega, mahlerSign_odd]
    · have he : 2 ∣ n + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have ho : ¬ 2 ∣ n := fun h ↦ by have := Nat.dvd_iff_mod_eq_zero.mp h; omega
      simp only [he, ho, ite_true, ite_false, coeff_mahlerSeries, sub_zero]
      conv_lhs => rw [show n + 1 = 2 * ((n + 1) / 2) by omega, mahlerSign_even]

section Evaluation

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private noncomputable def seriesTerm (z : 𝕜) (S : PowerSeries ℤ) (n : ℕ) : 𝕜 :=
  ((PowerSeries.coeff n S : ℤ) : 𝕜) * z ^ n

private structure SeriesEvaluates (z : 𝕜) (S : PowerSeries ℤ) (w : 𝕜) : Prop where
  summable : Summable (fun n ↦ ‖seriesTerm z S n‖)
  hasSum : HasSum (seriesTerm z S) w

omit [CompleteSpace 𝕜] in
private theorem SeriesEvaluates.add {z x y : 𝕜} {a b : PowerSeries ℤ}
    (ha : SeriesEvaluates z a x) (hb : SeriesEvaluates z b y) :
    SeriesEvaluates z (a + b) (x + y) := by
  have ht (n : ℕ) : seriesTerm z (a + b) n = seriesTerm z a n + seriesTerm z b n := by
    simp [seriesTerm, add_mul]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (ha.1.add hb.1), ?_⟩
  · rw [ht]
    exact norm_add_le _ _
  · rw [funext ht]
    exact ha.2.add hb.2

private theorem SeriesEvaluates.mul {z x y : 𝕜} {a b : PowerSeries ℤ}
    (ha : SeriesEvaluates z a x) (hb : SeriesEvaluates z b y) :
    SeriesEvaluates z (a * b) (x * y) := by
  have ht : seriesTerm z (a * b) = fun n ↦
      ∑ ij ∈ Finset.antidiagonal n, seriesTerm z a ij.1 * seriesTerm z b ij.2 := by
    funext n
    simp only [seriesTerm, PowerSeries.coeff_mul, Int.cast_sum, sum_mul]
    refine sum_congr rfl (fun ij hij ↦ ?_)
    rw [Finset.mem_antidiagonal] at hij
    rw [← hij, pow_add, Int.cast_mul]
    ring
  have hs : Summable (fun n ↦ ‖seriesTerm z (a * b) n‖) := by
    simp only [ht]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm ha.1 hb.1
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.1 hb.1
  rw [ha.2.tsum_eq, hb.2.tsum_eq, ← ht] at he
  exact ⟨hs, he.symm ▸ hs.of_norm.hasSum⟩

omit [CompleteSpace 𝕜] in
private theorem seriesEvaluates_monomial (z : 𝕜) (n : ℕ) (c : ℤ) :
    SeriesEvaluates z (PowerSeries.monomial n c) ((c : 𝕜) * z ^ n) := by
  have ht (i : ℕ) : seriesTerm z (PowerSeries.monomial n c) i =
      if i = n then (c : 𝕜) * z ^ n else 0 := by
    by_cases hi : i = n <;> simp [seriesTerm, PowerSeries.coeff_monomial, hi]
  constructor
  · simpa only [ht, apply_ite norm, norm_zero] using
      (hasSum_ite_eq n ‖(c : 𝕜) * z ^ n‖).summable
  · rw [funext ht]
    exact hasSum_ite_eq n ((c : 𝕜) * z ^ n)

private theorem SeriesEvaluates.pow {z x : 𝕜} {a : PowerSeries ℤ}
    (ha : SeriesEvaluates z a x) (n : ℕ) : SeriesEvaluates z (a ^ n) (x ^ n) := by
  induction n with
  | zero =>
    simpa using seriesEvaluates_monomial z 0 1
  | succ n ih => simpa only [pow_succ] using ih.mul ha

omit [CompleteSpace 𝕜] in
private theorem seriesEvaluates_polynomial (z : 𝕜) (p : Polynomial ℤ) :
    SeriesEvaluates z (p : PowerSeries ℤ) (p.eval₂ (Int.castRingHom 𝕜) z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.coe_add, eval₂_add] using hp.add hq
  | monomial n c => simpa using seriesEvaluates_monomial z n c

private theorem seriesEvaluates_mahlerF {z : 𝕜} (hz : ‖z‖ < 1) :
    SeriesEvaluates z mahlerSeries (mahlerF z) := by
  refine ⟨?_, ?_⟩
  · simp only [seriesTerm, coeff_mahlerSeries, norm_mul, norm_mahlerSign, norm_pow, one_mul]
    exact summable_geometric_of_lt_one (norm_nonneg _) hz
  · exact (summable_mahlerF hz).hasSum.congr (fun n ↦ by simp [seriesTerm])

theorem mahlerF_polynomial_hasSum {z : 𝕜} (hz : ‖z‖ < 1) (A : Polynomial (Polynomial ℤ)) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n
      (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries) : ℤ) : 𝕜) * z ^ n‖) ∧
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n
      (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries) : ℤ) : 𝕜) * z ^ n)
        (A.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom 𝕜) z) (mahlerF z)) := by
  suffices h : SeriesEvaluates z (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries)
      (A.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom 𝕜) z) (mahlerF z)) from ⟨h.1, h.2⟩
  induction A using Polynomial.induction_on' with
  | add A B hA hB => simpa only [eval₂_add] using hA.add hB
  | monomial n p =>
    simpa only [eval₂_monomial, Polynomial.coe_eval₂RingHom, Polynomial.coeToPowerSeries.ringHom_apply]
      using (seriesEvaluates_polynomial z p).mul ((seriesEvaluates_mahlerF hz).pow n)

end Evaluation

/-- Vanishing integral coefficients through degree `ν - 1` give an order-`ν` bound. -/
theorem mahlerF_polynomial_order_bound (A : Polynomial (Polynomial ℤ)) (ν : ℕ)
    (hν : ∀ n < ν, PowerSeries.coeff n (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries) = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : ℝ), |z| ≤ 1 / 2 →
      |A.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) (mahlerF z)| ≤ C * |z| ^ ν := by
  let c (n : ℕ) : ℝ := ((PowerSeries.coeff n (A.eval₂ Polynomial.coeToPowerSeries.ringHom mahlerSeries) : ℤ) : ℝ)
  let g (n : ℕ) : ℝ := ‖c (n + ν) * (1 / 2 : ℝ) ^ (n + ν)‖
  let u : ℝ := (1 / 2 : ℝ) ^ ν
  have hu : 0 < u := by dsimp [u]; positivity
  have hg : Summable g :=
    (mahlerF_polynomial_hasSum (z := (1 / 2 : ℝ)) (by norm_num [Real.norm_eq_abs]) A).1.comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel h)
  refine ⟨max 1 ((∑' n, g n) / u), le_max_left _ _, fun z hz ↦ ?_⟩
  obtain ⟨_, hsum⟩ := mahlerF_polynomial_hasSum (z := z) (by rw [Real.norm_eq_abs]; linarith) A
  have hzero : (∑ n ∈ range ν, c n * z ^ n) = 0 :=
    sum_eq_zero fun n hn ↦ by simp [c, hν n (mem_range.mp hn)]
  have htail : A.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) (mahlerF z) =
      ∑' n : ℕ, c (n + ν) * z ^ (n + ν) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add ν]
    rw [show (∑ n ∈ range ν, _ * z ^ n) = 0 from hzero, zero_add]
  have hdom (n : ℕ) : ‖c (n + ν) * z ^ (n + ν)‖ ≤ |z| ^ ν / u * g n := by
    simp only [g, u, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_add]
    calc
      _ ≤ |c (n + ν)| * ((1 / 2) ^ n * |z| ^ ν) := by gcongr
      _ = _ := by field_simp
  rw [htail, ← Real.norm_eq_abs (∑' n : ℕ, c (n + ν) * z ^ (n + ν))]
  have hs := (hg.mul_left (|z| ^ ν / u))
  have hm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hs
  calc
    _ ≤ ∑' n : ℕ, ‖c (n + ν) * z ^ (n + ν)‖ := norm_tsum_le_tsum_norm hm
    _ ≤ ∑' n : ℕ, (|z| ^ ν / u) * g n := hm.tsum_le_tsum hdom hs
    _ = ((∑' n, g n) / u) * |z| ^ ν := by rw [tsum_mul_left]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) _)

end EffectiveEM.Mahler
