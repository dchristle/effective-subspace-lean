import EffectiveEM.Mahler.MahlerTranscendenceMeasure
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace EffectiveEM.Cascade

open EffectiveEM.Mahler

open Finset Polynomial

private theorem eval_column {D : ℕ} (coeffs : Fin (D + 1) → ℤ) (u : ℝ) :
    (ofFn (D + 1) coeffs).eval₂ (Int.castRingHom ℝ) u =
      ∑ a, (coeffs a : ℝ) * u ^ a.val := by
  rw [ofFn_eq_sum_monomial]
  change eval₂RingHom (Int.castRingHom ℝ) u _ = _
  rw [map_sum]
  exact sum_congr rfl (fun i _ => eval₂_monomial (Int.castRingHom ℝ) u)

private theorem abs_column_le {D : ℕ} {H u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (c : Fin (D + 1) → ℤ) (hc : ∀ a, |(c a : ℝ)| ≤ H) :
    |(ofFn (D + 1) c).eval₂ (Int.castRingHom ℝ) u| ≤ (D + 1 : ℝ) * H := by
  rw [eval_column]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin (D + 1), H := by
      apply sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu hu')).trans (hc a)
    _ = _ := by simp [nsmul_eq_mul]

private theorem abs_column_sub_le {D : ℕ} {H u ξ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (c : Fin (D + 1) → ℤ) (hc : ∀ a, |(c a : ℝ)| ≤ H) :
    |(ofFn (D + 1) c).eval₂ (Int.castRingHom ℝ) ξ -
      (ofFn (D + 1) c).eval₂ (Int.castRingHom ℝ) u| ≤
      (D + 1 : ℝ) * H * (D * |ξ - u|) := by
  simp only [eval_column, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hmax : max |ξ| |u| ≤ 1 := by simp [abs_of_nonneg hu, abs_of_nonneg hξ, hu', hξ']
  have hH := (abs_nonneg _).trans (hc (0 : Fin (D + 1)))
  calc
    _ ≤ ∑ _a : Fin (D + 1), H * (D * |ξ - u|) := by
      apply sum_le_sum
      intro a _
      rw [abs_mul]
      refine mul_le_mul (hc a) ((abs_pow_sub_pow_le ξ u a.val).trans ?_)
        (abs_nonneg _) hH
      have ha : (a.val : ℝ) ≤ D := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
      calc
        _ ≤ |ξ - u| * (a.val : ℝ) :=
          mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hmax)
        _ ≤ (D : ℝ) * |ξ - u| := by
          rw [mul_comm (D : ℝ)]
          exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- A relation among the integral coordinates gives a nonzero column polynomial
whose value at the limiting Mahler value is small. -/
theorem cascadeVector_relation_small_value {D B k : ℕ} (hB : 2 ≤ B) {ξ H : ℝ}
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hclose : |ξ - dyadicApprox B k| ≤ 2 / dyadicQ B k)
    (v : CascadeIndex D → ℤ) (hv : v ≠ 0) (hH : 0 ≤ H)
    (hbound : ∀ i, |(v i : ℝ)| ≤ H)
    (hrel : ∑ i, v i * cascadeVector D B k i = 0) :
    ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree ≤ D ∧ (∀ i, |(F.coeff i : ℝ)| ≤ H) ∧
      |F.eval₂ (Int.castRingHom ℝ) ξ| ≤
        3 * (D + 1 : ℝ) ^ 2 * H / dyadicQ B k := by
  classical
  let u := dyadicApprox B k
  let q : ℝ := dyadicQ B k
  let τ := 1 / q
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 1 ≤ dyadicQ B k from
      (by omega : 1 ≤ B).trans (dyadicQ_base_le B k))
  have hτ : 0 < τ := one_div_pos.mpr (zero_lt_one.trans_le hq)
  have hτ' : τ ≤ 1 := (div_le_one (zero_lt_one.trans_le hq)).2 hq
  have hu := dyadicApprox_pos_le_one hB k
  let F (b : Fin (D + 1)) := ofFn (D + 1) (fun a => v (a, b))
  have hnonempty : (univ.filter (fun b => F b ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine ⟨i.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro hzero
    apply hi
    have hm := congrArg (fun p : ℤ[X] => p.coeff i.1.val) hzero
    simpa [F, ofFn_coeff_eq_val_of_lt _ i.1.isLt] using hm
  let b₀ := (univ.filter (fun b => F b ≠ 0)).min' hnonempty
  have hb₀ : F b₀ ≠ 0 := (mem_filter.mp (min'_mem _ hnonempty)).2
  have hbefore : ∀ b < b₀, F b = 0 := by
    intro b hb
    by_contra hn
    have hmem : b ∈ univ.filter (fun b => F b ≠ 0) := mem_filter.mpr ⟨mem_univ _, hn⟩
    have hmin : b₀ ≤ b := min'_le _ _ hmem
    exact (not_lt_of_ge hmin) hb
  let f := fun b => (F b).eval₂ (Int.castRingHom ℝ) u
  have hnormalized : ∑ b, f b * τ ^ b.val = 0 := by
    have heq := congrArg (fun z : ℤ => (z : ℝ)) hrel
    push_cast at heq
    simp_rw [cascadeVector_cast (by omega : 0 < B)] at heq
    rw [← univ_product_univ, sum_product, sum_comm] at heq
    have hmul : q ^ (2 * D) * (∑ b, f b * τ ^ b.val) = 0 := by
      rw [mul_sum]
      convert heq using 1
      apply sum_congr rfl
      intro b _
      rw [show f b = ∑ a : Fin (D + 1), (v (a, b) : ℝ) * u ^ a.val from eval_column _ _,
        sum_mul, mul_sum]
      apply sum_congr rfl
      intro a _
      change q ^ (2 * D) * ((v (a, b) : ℝ) * u ^ a.val * τ ^ b.val) = _
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le hq)))
  have hshift : ∑ b, f b * τ ^ (b.val - b₀.val) = 0 := by
    have hmul : τ ^ b₀.val * (∑ b, f b * τ ^ (b.val - b₀.val)) = 0 := by
      rw [← hnormalized, mul_sum]
      apply sum_congr rfl
      intro b _
      by_cases h : b < b₀
      · simp [f, hbefore _ h]
      · rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (le_of_not_gt h)]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hτ.ne')
  have ht : |f b₀| ≤ (D + 1 : ℝ) ^ 2 * H * τ := by
    rw [← (univ.sum_erase_add (fun b => f b * τ ^ (b.val - b₀.val)) (mem_univ b₀)),
      Nat.sub_self, pow_zero, mul_one, add_comm, add_eq_zero_iff_eq_neg] at hshift
    rw [hshift, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ univ.erase b₀, (D + 1 : ℝ) * H * τ := by
        apply sum_le_sum
        intro b hb
        by_cases hl : b < b₀
        · simp only [f, hbefore _ hl, eval₂_zero, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg (by positivity) hH) hτ.le
        · have hlt : b₀.val < b.val := lt_of_le_of_ne (le_of_not_gt hl) (fun he =>
            (mem_erase.mp hb).1 (Fin.ext he.symm))
          rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.le _)]
          exact mul_le_mul (abs_column_le hu.1.le hu.2 _ fun a => hbound (a, b))
            (by simpa using (pow_le_pow_of_le_one hτ.le hτ'
              (show 1 ≤ b.val - b₀.val by omega))) (by positivity) (by positivity)
      _ ≤ ∑ _b : Fin (D + 1), (D + 1 : ℝ) * H * τ :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring
  refine ⟨F b₀, hb₀, Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _), ?_, ?_⟩
  · intro i
    by_cases hi : i < D + 1
    · dsimp [F]
      rw [ofFn_coeff_eq_val_of_lt _ hi]
      exact hbound (⟨i, hi⟩, b₀)
    · dsimp [F]
      rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
      simpa using hH
  · have hdiff := abs_column_sub_le hu.1.le hu.2 hξ hξ' (fun a => v (a, b₀))
      (fun a => hbound (a, b₀))
    let y := (F b₀).eval₂ (Int.castRingHom ℝ) ξ
    calc
      |y| = |(y - f b₀) + f b₀| := by rw [sub_add_cancel]
      _ ≤ |y - f b₀| + |f b₀| := abs_add_le _ _
      _ ≤ (D + 1 : ℝ) * H * (D * |ξ - u|) + (D + 1 : ℝ) ^ 2 * H * τ := add_le_add hdiff ht
      _ ≤ (D + 1 : ℝ) * H * (D * (2 / q)) + (D + 1 : ℝ) ^ 2 * H * τ := by gcongr
      _ ≤ _ := by
        change _ ≤ 3 * (D + 1 : ℝ) ^ 2 * H / q
        have hsmall : (D : ℝ) * (2 / q) ≤ (D + 1 : ℝ) * (2 / q) := by gcongr; linarith
        have hmul : (D + 1 : ℝ) * H * (D * (2 / q)) ≤
            (D + 1 : ℝ) * H * ((D + 1 : ℝ) * (2 / q)) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        refine (add_le_add hmul le_rfl).trans_eq ?_
        dsimp [τ]
        ring

/-- A base-uniform polynomial measure and dyadic approximation bound give
a uniform exclusion threshold for all small integer relations. -/
theorem uniform_kernel_exclusion_of_measure (D a : ℕ) (ξ : ℕ → ℝ)
    (hdomain : ∀ B : ℕ, 2 ≤ B → 0 ≤ ξ B ∧ ξ B ≤ 1)
    (hclose : ∀ B k : ℕ, 2 ≤ B → 1 ≤ k →
      |ξ B - dyadicApprox B k| ≤ 2 / dyadicQ B k)
    {C : ℝ} (hC : 1 ≤ C) (e : ℕ)
    (hmeasure : ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ F : ℤ[X], F ≠ 0 → F.natDegree ≤ D → (∀ i, |(F.coeff i : ℝ)| ≤ H) →
        (C * B * H) ^ (-(e : ℤ)) ≤ |F.eval₂ (Int.castRingHom ℝ) (ξ B)|) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (B k : ℕ), 2 ≤ B → 1 ≤ k → ∀ T : ℝ, (B : ℝ) ≤ T →
      T ^ b < (dyadicQ B k : ℝ) → ∀ v : CascadeIndex D → ℤ,
        (∀ i, |(v i : ℝ)| ≤ T ^ a) → (∑ i, v i * cascadeVector D B k i = 0) → v = 0 := by
  let K : ℝ := 3 * (D + 1 : ℝ) ^ 2
  obtain ⟨m, hm⟩ := exists_nat_ge (K * C ^ e)
  have hm' : K * C ^ e ≤ (2 : ℝ) ^ (m + 1) := hm.trans (by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨m + 1 + ((a + 1) * e + a), by omega, ?_⟩
  intro B k hB hk T hBT hlarge v hv hrel
  by_contra hnv
  have hT₂ : 2 ≤ T := (show (2 : ℝ) ≤ B by exact_mod_cast hB).trans hBT
  have hT : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 2).trans hT₂
  have hTa : 1 ≤ T ^ a := one_le_pow₀ hT
  obtain ⟨F, hF, hdeg, hcoeff, hvalue⟩ := cascadeVector_relation_small_value hB
    (hdomain B hB).1 (hdomain B hB).2 (hclose B k hB hk) v hnv
    (zero_le_one.trans hTa) hv hrel
  have h := (hmeasure B hB _ hTa F hF hdeg hcoeff).trans hvalue
  have hq : 0 < (dyadicQ B k : ℝ) := by exact_mod_cast dyadicQ_pos (by omega : 0 < B) k
  have hbase : 0 < C * (B : ℝ) * T ^ a := by positivity
  rw [zpow_neg, zpow_natCast] at h
  change ((C * (B : ℝ) * T ^ a) ^ e)⁻¹ ≤ K * T ^ a / (dyadicQ B k : ℝ) at h
  have hqle : (dyadicQ B k : ℝ) ≤ K * T ^ a * (C * B * T ^ a) ^ e := by
    rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hbase _) hq] at h
    simpa using h
  have hbound : C * (B : ℝ) * T ^ a ≤ C * T ^ (a + 1) := by
    calc
      _ ≤ C * T * T ^ a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBT (by positivity)) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hcoefficient : K * C ^ e ≤ T ^ (m + 1) := hm'.trans (pow_le_pow_left₀ (by norm_num) hT₂ _)
  have hupper : (dyadicQ B k : ℝ) ≤ T ^ (m + 1 + ((a + 1) * e + a)) := calc
    _ ≤ K * T ^ a * (C * T ^ (a + 1)) ^ e := hqle.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase.le hbound _) (by positivity))
    _ = (K * C ^ e) * T ^ ((a + 1) * e + a) := by rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ _ := by
      rw [pow_add T (m + 1)]
      exact mul_le_mul_of_nonneg_right hcoefficient (by positivity)
  exact (not_lt_of_ge hupper) hlarge

/-- Apply the column argument with the real Mahler product and its dyadic approximations. -/
theorem xi_kernel_exclusion_of_measure (D a : ℕ) {C : ℝ} (hC : 1 ≤ C) (e : ℕ)
    (hmeasure : ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ F : ℤ[X], F ≠ 0 → F.natDegree ≤ D → (∀ i, |(F.coeff i : ℝ)| ≤ H) →
        (C * B * H) ^ (-(e : ℤ)) ≤ |F.eval₂ (Int.castRingHom ℝ) (xi B)|) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (B k : ℕ), 2 ≤ B → 1 ≤ k → ∀ T : ℝ, (B : ℝ) ≤ T →
      T ^ b < (dyadicQ B k : ℝ) → ∀ v : CascadeIndex D → ℤ,
        (∀ i, |(v i : ℝ)| ≤ T ^ a) → (∑ i, v i * cascadeVector D B k i = 0) → v = 0 :=
  uniform_kernel_exclusion_of_measure D a xi
    (fun _ hB => ⟨(xi_pos_le_one hB).1.le, (xi_pos_le_one hB).2⟩)
    (fun _ k hB _ => xi_sub_dyadicApprox_le hB k) hC e hmeasure

/-- Lemma 4.2. At sufficiently large dyadic scales no nonzero bounded integral
relation annihilates the cascade vector. -/
theorem uniform_kernel_exclusion (D a : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (B k : ℕ), 2 ≤ B → 1 ≤ k → ∀ T : ℝ, (B : ℝ) ≤ T →
      T ^ b < (dyadicQ B k : ℝ) → ∀ v : CascadeIndex D → ℤ,
        (∀ i, |(v i : ℝ)| ≤ T ^ a) → (∑ i, v i * cascadeVector D B k i = 0) → v = 0 := by
  obtain ⟨C, hC, e, _, hmeasure⟩ := mahler_transcendence_measure_uniform D
  exact xi_kernel_exclusion_of_measure D a hC e hmeasure

/-- Coefficient in the obstruction to a short integral relation. -/
def kernelCost (D C e : ℕ) : ℕ := 3 * Nat.pow (D + 1) 2 * Nat.pow C e

/-- Retain the coefficient separately from the powers of the radix and height. -/
theorem kernel_exclusion_explicit {D C e : ℕ} (hC : 1 ≤ C)
    (hmeasure : ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ F : ℤ[X], F ≠ 0 → F.natDegree ≤ D → (∀ i, |(F.coeff i : ℝ)| ≤ H) →
        ((C : ℝ) * B * H) ^ (-(e : ℤ)) ≤ |F.eval₂ (Int.castRingHom ℝ) (xi B)|)
    {B k : ℕ} (hB : 2 ≤ B) {H : ℝ} (hH : 1 ≤ H)
    (hq : (kernelCost D C e : ℝ) * (B : ℝ) ^ e * H ^ (e + 1) < dyadicQ B k)
    (v : CascadeIndex D → ℤ) (hv : ∀ i, |(v i : ℝ)| ≤ H)
    (hrel : ∑ i, v i * cascadeVector D B k i = 0) : v = 0 := by
  by_contra hn
  obtain ⟨F, hF, hd, hh, hp⟩ := cascadeVector_relation_small_value hB
    (xi_pos_le_one hB).1.le (xi_pos_le_one hB).2 (xi_sub_dyadicApprox_le hB k)
    v hn (zero_le_one.trans hH) hv hrel
  have h := (hmeasure B hB H hH F hF hd hh).trans hp
  have hpos : 0 < (dyadicQ B k : ℝ) := by exact_mod_cast dyadicQ_pos (by omega : 0 < B) k
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos, one_mul] at h
  apply hq.not_ge
  refine h.trans_eq ?_
  simp only [kernelCost, Nat.pow_eq]
  push_cast
  rw [pow_succ, mul_pow, mul_pow]
  ring

end EffectiveEM.Cascade
