module

public import EffectiveEM.Main.MeasureStatement
public import EffectiveEM.Hermite.MeasureCost
public import Mathlib.Analysis.Complex.Exponential
import EffectiveEM.Hermite.ExponentialMeasure

public section

namespace EffectiveEM

open Mahler Hermite

/-- A polynomial measure restricted to arrays with a nonzero leading column. -/
@[expose] def ExactMeasureAt (x : ℝ) (d₁ d : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
    ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d + 1) → ℤ),
        (∃ i, c i (Fin.last d) ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |bivariateEval c x (tmSeries thueMorseBit (1 / (B : ℝ)))|

/-- Existence of constants at an exact second degree. -/
@[expose] def HasExactPolynomialMeasure (x : ℝ) (d₁ d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧ ExactMeasureAt x d₁ d C κ

private theorem bivariateEval_truncate {d₁ d d₂ : ℕ} (hd : d ≤ d₂)
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ)
    (hc : ∀ i (j : Fin (d₂ + 1)), d < (j : ℕ) → c i j = 0) (x y : ℝ) :
    bivariateEval (fun i j => c i (Fin.castLE (Nat.succ_le_succ hd) j)) x y =
      bivariateEval c x y := by
  classical
  let e : Fin (d + 1) ↪ Fin (d₂ + 1) := Fin.castLEEmb (Nat.succ_le_succ hd)
  unfold bivariateEval
  apply Finset.sum_congr rfl
  intro i _
  let f (j : Fin (d₂ + 1)) := (c i j : ℝ) * x ^ (i : ℕ) * y ^ (j : ℕ)
  change ∑ j : Fin (d + 1), f (e j) = ∑ j : Fin (d₂ + 1), f j
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hjd : d < (j : ℕ) := by
    by_contra! h
    exact hj (Finset.mem_map.mpr ⟨⟨(j : ℕ), Nat.lt_succ_of_le h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [f, hc i j hjd]

/-- Truncate to the leading nonzero column without changing either constant. -/
theorem measure_of_exact_at {x C : ℝ} {d₁ d₂ κ : ℕ}
    (hM : ∀ d ≤ d₂, ExactMeasureAt x d₁ d C κ) :
    ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |bivariateEval c x (tmSeries thueMorseBit (1 / (B : ℝ)))| := by
  classical
  intro B hB H hH c hc hcoeff
  let s : Finset (Fin (d₂ + 1)) := Finset.univ.filter (fun j => ∃ i, c i j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, j, hij⟩ := hc
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hij⟩⟩⟩
  let j₀ := s.max' hs
  have hj₀ : ∃ i, c i j₀ ≠ 0 := (Finset.mem_filter.1 (s.max'_mem hs)).2
  have hzero (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)) (hj : (j₀ : ℕ) < (j : ℕ)) :
      c i j = 0 := by
    by_contra hn
    have hj' : j ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hn⟩⟩
    exact (not_lt_of_ge (s.le_max' j hj')) hj
  have hd : (j₀ : ℕ) ≤ d₂ := Nat.le_of_lt_succ j₀.isLt
  let c' (i : Fin (d₁ + 1)) (j : Fin ((j₀ : ℕ) + 1)) :=
    c i (Fin.castLE (Nat.succ_le_succ hd) j)
  have hc' : ∃ i, c' i (Fin.last (j₀ : ℕ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hj₀
    exact ⟨i, by simpa only [c', show Fin.castLE _ (Fin.last (j₀ : ℕ)) = j₀ from Fin.ext rfl] using hi⟩
  have hmeasure := hM j₀ hd B hB H hH c' hc' fun i j => hcoeff i _
  change _ ≤ |bivariateEval (fun i j => c i (Fin.castLE (Nat.succ_le_succ hd) j))
    x (tmSeries thueMorseBit (1 / (B : ℝ)))| at hmeasure
  rw [bivariateEval_truncate hd c hzero] at hmeasure
  exact hmeasure

/-- Increasing either constant weakens the lower bound. -/
theorem ExactMeasureAt.mono {x C C' : ℝ} {d₁ d κ κ' : ℕ}
    (h : ExactMeasureAt x d₁ d C κ) (hC : 1 ≤ C) (hc : C ≤ C') (hk : κ ≤ κ') :
    ExactMeasureAt x d₁ d C' κ' := by
  intro B hB H hH c hn hh
  refine le_trans ?_ (h B hB H hH c hn hh)
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hbase := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hC.trans hc) hb) hH
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  refine inv_anti₀ (by positivity) ?_
  exact (pow_le_pow_left₀ (by positivity) (by gcongr) _).trans (pow_le_pow_right₀ hbase hk)

/-- A measure at every exact degree up to the degree bound gives the full measure. -/
theorem hasPolynomialMeasure_of_exact {x : ℝ} {d₁ d₂ : ℕ}
    (h : ∀ d ≤ d₂, HasExactPolynomialMeasure x d₁ d) :
    HasPolynomialMeasure x d₁ d₂ := by
  classical
  choose C hC κ hκ hM using fun d : Fin (d₂ + 1) => h d (Nat.le_of_lt_succ d.isLt)
  let C₀ : ℝ := 1 + ∑ d : Fin (d₂ + 1), C d
  let κ₀ : ℕ := 1 + ∑ d : Fin (d₂ + 1), κ d
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun d _ => zero_le_one.trans (hC d))
  have hκ₀ : 1 ≤ κ₀ := Nat.le_add_right ..
  refine ⟨C₀, hC₀, κ₀, hκ₀, ?_⟩
  apply measure_of_exact_at
  intro d hd
  let j₀ : Fin (d₂ + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
  apply (hM j₀).mono (hC j₀)
  · exact (Finset.single_le_sum (f := C) (fun d _ => zero_le_one.trans (hC d)) (Finset.mem_univ j₀)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)).trans
      (Nat.le_add_left ..)

/-- The exact degree-zero case is the one-variable exponential measure. -/
theorem exactMeasureAt_exp_one_zero (d₁ : ℕ) :
    ExactMeasureAt (Real.exp 1) d₁ 0 (expCost d₁ 1 1) (d₁ + 1) := by
  let C : ℝ := expCost d₁ 1 1
  let κ : ℕ := d₁ + 1
  have hC : 1 ≤ C := by
    change 1 ≤ (expCost d₁ 1 1 : ℝ)
    exact_mod_cast (show 1 ≤ expCost d₁ 1 1 from expCost_pos ..)
  have hκ : 1 ≤ κ := by omega
  intro B hB H hH c hc hcoeff
  let u (i : Fin (d₁ + 1)) : ℤ := c i 0
  have hcn : ∃ i, u i ≠ 0 := by simpa [u] using hc
  have h := exp_measure_explicit_all (s := 1) (η := 1) (by norm_num) (by norm_num)
    hH u hcn (fun i _ => hcoeff i 0)
  rw [← Nat.cast_add_one, Real.rpow_natCast] at h
  change 1 / C ≤ H ^ κ * |∑ i, (u i : ℝ) * Real.exp 1 ^ (i : ℕ)| at h
  have hval : bivariateEval c (Real.exp 1) (tmSeries thueMorseBit (1 / (B : ℝ))) =
      ∑ i, (u i : ℝ) * Real.exp 1 ^ (i : ℕ) := by simp [bivariateEval, u]
  rw [hval, zpow_neg, zpow_natCast, ← one_div]
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hCB : 1 ≤ C * (B : ℝ) := one_le_mul_of_one_le_of_one_le hC hB'
  have hCCB : C ≤ (C * (B : ℝ)) ^ κ :=
    (le_mul_of_one_le_right (by positivity) hB').trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hCB hκ)
  have hbound : C * H ^ κ ≤ (C * (B : ℝ) * H) ^ κ := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hCCB (by positivity)
  have hmul := (div_le_iff₀ (by positivity : 0 < C)).mp h
  exact (div_le_iff₀ (pow_pos (show 0 < C * B * H by positivity) κ)).2 (by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (show 1 ≤ C * H ^ κ * |∑ i, (u i : ℝ) * Real.exp 1 ^ (i : ℕ)| by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul).trans
        (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)))

theorem hasExactPolynomialMeasure_exp_one_zero (d₁ : ℕ) :
    HasExactPolynomialMeasure (Real.exp 1) d₁ 0 :=
  ⟨_, by exact_mod_cast (show 1 ≤ expCost d₁ 1 1 from expCost_pos ..), _, by omega,
    exactMeasureAt_exp_one_zero d₁⟩

end EffectiveEM
