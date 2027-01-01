import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity

/-! Degree and coefficient bounds for the polynomial operations in the cascade. -/

namespace EffectiveEM.Cascade

open Polynomial
open scoped BigOperators Nat

/-- Simultaneous degree and coefficient height bounds for an integer polynomial. -/
def PolyBound (p : ℤ[X]) (d : ℕ) (H : ℝ) : Prop :=
  p.natDegree ≤ d ∧ ∀ i, |(p.coeff i : ℝ)| ≤ H

namespace PolyBound

variable {p q : ℤ[X]} {d e : ℕ} {H U : ℝ}

theorem height_nonneg (hp : PolyBound p d H) : 0 ≤ H := (abs_nonneg _).trans (hp.2 0)

theorem mono (hp : PolyBound p d H) {d' : ℕ} {H' : ℝ} (hd : d ≤ d') (hH : H ≤ H') :
    PolyBound p d' H' := ⟨hp.1.trans hd, fun i => (hp.2 i).trans hH⟩

theorem zero (d : ℕ) {H : ℝ} (hH : 0 ≤ H) : PolyBound 0 d H :=
  ⟨by simp, by simpa⟩

theorem one : PolyBound 1 0 1 := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hi : i = 0 <;> simp [coeff_one, hi]

theorem neg (hp : PolyBound p d H) : PolyBound (-p) d H := by
  exact ⟨by simpa using hp.1, fun i => by simpa using hp.2 i⟩

theorem add (hp : PolyBound p d H) (hq : PolyBound q d U) : PolyBound (p + q) d (H + U) := by
  refine ⟨by simpa using natDegree_add_le_of_le hp.1 hq.1, fun i => ?_⟩
  simpa only [coeff_add, Int.cast_add] using (abs_add_le ((p.coeff i : ℝ)) (q.coeff i : ℝ)).trans
    (add_le_add (hp.2 i) (hq.2 i))

theorem sub (hp : PolyBound p d H) (hq : PolyBound q d U) : PolyBound (p - q) d (H + U) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem mul (hp : PolyBound p d H) (hq : PolyBound q e U) :
    PolyBound (p * q) (d + e) (((d + e + 1 : ℕ) : ℝ) * (H * U)) := by
  have hd : (p * q).natDegree ≤ d + e := natDegree_mul_le_of_le hp.1 hq.1
  refine ⟨hd, fun i => ?_⟩
  by_cases hi : i ≤ d + e
  · rw [coeff_mul, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.antidiagonal i, H * U := by
        apply Finset.sum_le_sum
        intro j _
        rw [Int.cast_mul, abs_mul]
        exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) hp.height_nonneg
      _ = ((i + 1 : ℕ) : ℝ) * (H * U) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi 1)
        (mul_nonneg hp.height_nonneg hq.height_nonneg)
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi)), Int.cast_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp.height_nonneg hq.height_nonneg)

theorem mul_natDegreeCap (hp : PolyBound p d H) (hq : PolyBound q e U) {K : ℝ}
    (hK : ((d + e + 1 : ℕ) : ℝ) ≤ K) : PolyBound (p * q) (d + e) (K * (H * U)) :=
  (hp.mul hq).mono le_rfl (mul_le_mul_of_nonneg_right hK
    (mul_nonneg hp.height_nonneg hq.height_nonneg))

theorem intConstant_mul (c : ℤ) (hp : PolyBound p d H) :
    PolyBound (C c * p) d (|(c : ℝ)| * H) := by
  refine ⟨(natDegree_C_mul_le c p).trans hp.1, fun i => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hp.2 i) (abs_nonneg _)

theorem sum {α : Type*} (s : Finset α) (f : α → ℤ[X])
    (hf : ∀ a ∈ s, PolyBound (f a) d H) :
    PolyBound (∑ a ∈ s, f a) d ((s.card : ℝ) * H) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (hf i hi).1, fun i => ?_⟩
  rw [finsetSum_coeff, Int.cast_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (by simpa using Finset.sum_le_sum (fun a ha => (hf a ha).2 i))

theorem prod {α : Type*} (s : Finset α) (f : α → ℤ[X]) {K : ℝ}
    (hK : ((s.card * d + 1 : ℕ) : ℝ) ≤ K) (hf : ∀ a ∈ s, PolyBound (f a) d H) :
    PolyBound (∏ a ∈ s, f a) (s.card * d) ((K * H) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    have hcard := Finset.card_insert_of_notMem ha
    have hKs : ((s.card * d + 1 : ℕ) : ℝ) ≤ K := by
      refine le_trans ?_ hK
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right d (Finset.card_le_card
        (Finset.subset_insert a s))) 1
    rw [Finset.prod_insert ha, hcard, Nat.add_mul, one_mul, add_comm (s.card * d) d, pow_succ']
    have hK' : ((d + s.card * d + 1 : ℕ) : ℝ) ≤ K := by
      simpa only [hcard, Nat.add_mul, one_mul, add_comm (s.card * d) d] using hK
    simpa only [← mul_assoc] using (hf a (Finset.mem_insert_self _ _)).mul_natDegreeCap
      (ih hKs fun b hb => hf b (Finset.mem_insert_of_mem hb)) hK'

theorem det {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ[X])
    (hM : ∀ i j, PolyBound (M i j) d H) :
    PolyBound M.det (Fintype.card α * d)
      (((Fintype.card α)! : ℝ) * ((((Fintype.card α * d + 1 : ℕ) : ℝ) * H) ^ Fintype.card α)) := by
  classical
  let K : ℝ := ((Fintype.card α * d + 1 : ℕ) : ℝ)
  rw [Matrix.det_apply']
  have h := sum (d := Fintype.card α * d) (H := (K * H) ^ Fintype.card α)
    Finset.univ (fun σ : Equiv.Perm α => ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ i, M (σ i) i) (by
    intro σ _
    have h := prod Finset.univ (fun i => M (σ i) i) (K := K) (by simp [K]) (fun i _ => hM _ _)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using h
    · simpa [hs] using h.neg)
  simpa only [Finset.card_univ, Fintype.card_perm, K] using h

/-- A coefficient bound controls evaluation on any interval of absolute value at most `R`. -/
theorem eval₂_le (hp : PolyBound p d H) {x R : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R) :
    |p.eval₂ (Int.castRingHom ℝ) x| ≤ ((d + 1 : ℕ) : ℝ) * (H * R ^ d) := by
  rw [eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hp.1)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (d + 1), H * R ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hp.2 i) ((pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_right₀ hR hid)) (pow_nonneg (abs_nonneg _) _) hp.height_nonneg
    _ = _ := by simp

end PolyBound

/-- An explicit uniform bound on the closed unit interval. -/
noncomputable def unitEvalBound (p : ℤ[X]) : ℝ :=
  ((p.natDegree + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|

theorem unitEvalBound_nonneg (p : ℤ[X]) : 0 ≤ unitEvalBound p := by
  unfold unitEvalBound
  positivity

theorem abs_eval₂_le_unitEvalBound (p : ℤ[X]) {t : ℝ} (ht : |t| ≤ 1) :
    |p.eval₂ (Int.castRingHom ℝ) t| ≤ unitEvalBound p := by
  let H := ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
  have hp : PolyBound p p.natDegree H := by
    refine ⟨le_rfl, fun i => ?_⟩
    by_cases hi : i ≤ p.natDegree
    · exact Finset.single_le_sum (fun i _ => abs_nonneg (p.coeff i : ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), Int.cast_zero, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  simpa only [one_pow, mul_one, unitEvalBound, H] using hp.eval₂_le (R := 1) le_rfl ht

end EffectiveEM.Cascade
