module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace EffectiveEM.Cascade

abbrev CascadeIndex (D : ℕ) := Fin (D + 1) × Fin (D + 1)

/-- The denominator at step `k` of the Mahler equation in radix `B`. -/
def dyadicQ (B k : ℕ) : ℕ := B ^ (2 ^ k)

@[simp] theorem dyadicQ_zero (B : ℕ) : dyadicQ B 0 = B := by simp [dyadicQ]

theorem dyadicQ_succ (B k : ℕ) : dyadicQ B (k + 1) = dyadicQ B k ^ 2 := by
  simp only [dyadicQ, pow_succ (2 : ℕ), pow_mul]

theorem dyadicQ_base_le (B k : ℕ) : B ≤ dyadicQ B k := by
  exact Nat.le_self_pow (Nat.ne_of_gt (by positivity)) B

theorem dyadicQ_pos {B : ℕ} (hB : 0 < B) (k : ℕ) : 0 < dyadicQ B k := by
  exact Nat.pow_pos hB

theorem dyadicQ_strictMono {B : ℕ} (hB : 2 ≤ B) : StrictMono (dyadicQ B) := by
  intro k l hkl
  exact Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) hkl)

/-- The finite product numerator when its denominator is `dyadicQ B k`. -/
def dyadicNumerator (B : ℕ) : ℕ → ℕ
  | 0 => B
  | k + 1 => dyadicNumerator B k * (dyadicQ B k - 1)

theorem dyadicNumerator_pos_le {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    0 < dyadicNumerator B k ∧ dyadicNumerator B k ≤ dyadicQ B k := by
  induction k with
  | zero => simp [dyadicNumerator]; omega
  | succ k ih =>
    have hq : 2 ≤ dyadicQ B k := hB.trans (dyadicQ_base_le B k)
    rw [dyadicNumerator, dyadicQ_succ, pow_two]
    exact ⟨Nat.mul_pos ih.1 (by omega), Nat.mul_le_mul ih.2 (Nat.sub_le _ _)⟩

/-- The integral coordinates obtained by clearing the denominators of `u^a τ^b`. -/
def cascadeVector (D B k : ℕ) (i : CascadeIndex D) : ℤ :=
  ↑(dyadicNumerator B k ^ i.1.val * dyadicQ B k ^ (2 * D - i.1.val - i.2.val))

noncomputable def dyadicApprox (B k : ℕ) : ℝ := (dyadicNumerator B k : ℝ) / dyadicQ B k

theorem dyadicApprox_pos_le_one {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    0 < dyadicApprox B k ∧ dyadicApprox B k ≤ 1 := by
  have hq : 0 < (dyadicQ B k : ℝ) := by exact_mod_cast dyadicQ_pos (by omega : 0 < B) k
  obtain ⟨hp, hle⟩ := dyadicNumerator_pos_le hB k
  exact ⟨div_pos (by exact_mod_cast hp) hq, (div_le_one hq).mpr (by exact_mod_cast hle)⟩

theorem cascadeVector_cast {D B k : ℕ} (hB : 0 < B) (i : CascadeIndex D) :
    (cascadeVector D B k i : ℝ) =
      (dyadicQ B k : ℝ) ^ (2 * D) * dyadicApprox B k ^ i.1.val *
        (1 / (dyadicQ B k : ℝ)) ^ i.2.val := by
  have hq : (dyadicQ B k : ℝ) ≠ 0 := by
    exact_mod_cast (dyadicQ_pos hB k).ne'
  have ha : i.1.val ≤ D := Nat.lt_succ_iff.mp i.1.isLt
  have hb : i.2.val ≤ D := Nat.lt_succ_iff.mp i.2.isLt
  change (↑(↑(dyadicNumerator B k ^ i.1.val *
      dyadicQ B k ^ (2 * D - i.1.val - i.2.val)) : ℤ) : ℝ) = _
  push_cast
  rw [dyadicApprox, div_pow, div_pow, one_pow]
  field_simp
  calc
    _ = (dyadicNumerator B k : ℝ) ^ i.1.val *
      ((dyadicQ B k : ℝ) ^ (2 * D - i.1.val - i.2.val) *
        (dyadicQ B k : ℝ) ^ i.1.val * (dyadicQ B k : ℝ) ^ i.2.val) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, show
      2 * D - i.1.val - i.2.val + i.1.val + i.2.val = 2 * D by omega]

theorem cascadeVector_abs_le {D B k : ℕ} (hB : 2 ≤ B) (i : CascadeIndex D) :
    |(cascadeVector D B k i : ℝ)| ≤ (dyadicQ B k : ℝ) ^ (2 * D) := by
  have hq : 1 ≤ (dyadicQ B k : ℝ) := by
    exact_mod_cast (show 1 ≤ dyadicQ B k from
      (by omega : 1 ≤ B).trans (dyadicQ_base_le B k))
  have hu := dyadicApprox_pos_le_one hB k
  have hτ : 0 ≤ 1 / (dyadicQ B k : ℝ) := by positivity
  have hqpow := pow_nonneg (zero_le_one.trans hq) (2 * D)
  rw [cascadeVector_cast (by omega), abs_of_nonneg
    (mul_nonneg (mul_nonneg hqpow (pow_nonneg hu.1.le _)) (pow_nonneg hτ _))]
  apply (mul_le_of_le_one_right (mul_nonneg hqpow (pow_nonneg hu.1.le _))
    (pow_le_one₀ hτ ((div_le_one (zero_lt_one.trans_le hq)).mpr hq))).trans
  exact mul_le_of_le_one_right hqpow (pow_le_one₀ hu.1.le hu.2)

/-- The first dyadic denominator above a threshold is no larger than its square. -/
theorem exists_dyadicQ_between {B : ℕ} (hB : 2 ≤ B) {t : ℝ} (ht : (B : ℝ) ≤ t) :
    ∃ k : ℕ, 1 ≤ k ∧ t < (dyadicQ B k : ℝ) ∧ (dyadicQ B k : ℝ) ≤ t ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt t
  have hex : ∃ k, t < (dyadicQ B k : ℝ) := by
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast (show m ≤ dyadicQ B m from
      (Nat.lt_two_pow_self (n := m)).le.trans ((Nat.pow_le_pow_left hB m).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := m)).le)))
  have hk := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => simp [he, not_lt.mpr ht] at hk
  | succ k =>
    have hprev : (dyadicQ B k : ℝ) ≤ t := le_of_not_gt (Nat.find_min hex (by omega))
    refine ⟨k + 1, by omega, he ▸ hk, ?_⟩
    rw [dyadicQ_succ, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hprev 2

end EffectiveEM.Cascade
