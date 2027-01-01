import EffectiveEM.Cascade.MahlerCascadeVector
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic specialization of auxiliary polynomials -/

namespace EffectiveEM.Mahler

open EffectiveEM.Cascade

open Polynomial Finset
open scoped Polynomial

private noncomputable def clearReciprocal (p : ℤ[X]) (l q : ℕ) : ℤ :=
  ∑ i ∈ range (l + 1), p.coeff i * (q : ℤ) ^ (l - i)

private theorem clearReciprocal_cast {F : Type*} [Field F] [CharZero F]
    (p : ℤ[X]) {l q : ℕ} (hl : p.natDegree ≤ l) (hq : 0 < q) :
    (clearReciprocal p l q : F) = (q : F) ^ l * p.eval₂ (Int.castRingHom F) (1 / (q : F)) := by
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq.ne'
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hl), mul_sum]
  simp only [clearReciprocal, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.coe_castRingHom]
  apply sum_congr rfl
  intro i hi
  have hil : i ≤ l := Nat.le_of_lt_succ (mem_range.mp hi)
  have hpow : (q : F) ^ l * (1 / (q : F)) ^ i = (q : F) ^ (l - i) := by
    rw [one_div_pow, mul_one_div]
    apply (div_eq_iff (pow_ne_zero _ hq')).mpr
    rw [← pow_add, Nat.sub_add_cancel hil]
  rw [mul_left_comm, hpow]

/-- Evaluate the coefficient variable at `1/q` and scale the second variable by
`q/u`, clearing denominators in both substitutions. -/
noncomputable def mahlerSpecialize (A : ℤ[X][X]) (l q u : ℕ) : ℤ[X] :=
  ofFn (A.natDegree + 1) fun j ↦
    clearReciprocal (A.coeff j) l q * (u : ℤ) ^ (A.natDegree - (j : ℕ)) * (q : ℤ) ^ (j : ℕ)

theorem mahlerSpecialize_natDegree_le (A : ℤ[X][X]) (l q u : ℕ) :
    (mahlerSpecialize A l q u).natDegree ≤ A.natDegree :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _)

theorem mahlerSpecialize_coeff_cast (A : ℤ[X][X]) {l q u : ℕ}
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) (hq : 0 < q) {j : ℕ} (hj : j ≤ A.natDegree) :
    ((mahlerSpecialize A l q u).coeff j : ℝ) =
      (q : ℝ) ^ l * (A.coeff j).eval₂ (Int.castRingHom ℝ) (1 / (q : ℝ)) *
        (u : ℝ) ^ (A.natDegree - j) * (q : ℝ) ^ j := by
  rw [mahlerSpecialize, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hj)]
  push_cast
  rw [clearReciprocal_cast (A.coeff j) (hl j) hq]

theorem mahlerSpecialize_natDegree (A : ℤ[X][X]) {l q u : ℕ}
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) (hq : 0 < q)
    (hlead : A.leadingCoeff.eval₂ (Int.castRingHom ℝ) (1 / (q : ℝ)) ≠ 0) :
    (mahlerSpecialize A l q u).natDegree = A.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (mahlerSpecialize_natDegree_le A l q u) (fun h ↦ ?_)
  have hcast := mahlerSpecialize_coeff_cast A (u := u) hl hq (j := A.natDegree) le_rfl
  rw [h, Int.cast_zero, coeff_natDegree, Nat.sub_self, pow_zero, mul_one] at hcast
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq') hlead) (pow_ne_zero _ hq')) hcast.symm

theorem mahlerSpecialize_eval (A : ℤ[X][X]) {l q u : ℕ}
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) (hq : 0 < q) (hu : 0 < u) (x : ℝ) :
    (mahlerSpecialize A l q u).eval₂ (Int.castRingHom ℝ) x =
      (q : ℝ) ^ l * (u : ℝ) ^ A.natDegree *
        A.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (1 / (q : ℝ))) ((q : ℝ) * x / (u : ℝ)) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (mahlerSpecialize_natDegree_le A l q u)),
    eval₂_eq_sum_range' _ (Nat.lt_succ_self A.natDegree), mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ A.natDegree := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Int.coe_castRingHom, coe_eval₂RingHom, mahlerSpecialize_coeff_cast A hl hq hj',
    div_pow, mul_pow]
  rw [show (u : ℝ) ^ A.natDegree = (u : ℝ) ^ (A.natDegree - j) * (u : ℝ) ^ j by
    rw [← pow_add, Nat.sub_add_cancel hj']]
  field_simp

private noncomputable def coefficientSum (p : ℤ[X]) (l : ℕ) : ℝ :=
  ∑ i ∈ range (l + 1), |(p.coeff i : ℝ)|

private theorem abs_eval₂_le_coefficientSum (p : ℤ[X]) {l : ℕ} (hl : p.natDegree ≤ l)
    {x : ℝ} (hx : |x| ≤ 1) : |p.eval₂ (Int.castRingHom ℝ) x| ≤ coefficientSum p l := by
  rw [coefficientSum, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hl)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [Int.coe_castRingHom, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

private theorem mahlerSpecialize_height_of_sum (A : ℤ[X][X]) (l : ℕ)
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ j, j ≤ A.natDegree → coefficientSum (A.coeff j) l ≤ C)
    (q u : ℕ) (hq : 0 < q) (hu : u ≤ q) (j : ℕ) :
    |((mahlerSpecialize A l q u).coeff j : ℝ)| ≤ C * (q : ℝ) ^ (l + A.natDegree) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hu' : (u : ℝ) ≤ q := by exact_mod_cast hu
  by_cases hj : j ≤ A.natDegree
  · have hval : |(A.coeff j).eval₂ (Int.castRingHom ℝ) (1 / (q : ℝ))| ≤ C :=
      (abs_eval₂_le_coefficientSum _ (hl j) (by
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).mpr hq')).trans (hsum j hj)
    simp only [mahlerSpecialize_coeff_cast A hl hq hj, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      abs_of_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
    calc
      _ ≤ (q : ℝ) ^ l * C * (q : ℝ) ^ (A.natDegree - j) * (q : ℝ) ^ j := by gcongr
      _ = _ := by
        rw [show (q : ℝ) ^ (l + A.natDegree) =
          (q : ℝ) ^ l * ((q : ℝ) ^ (A.natDegree - j) * (q : ℝ) ^ j) by
            rw [← pow_add, Nat.sub_add_cancel hj, pow_add]]
        ring
  · have hdeg := mahlerSpecialize_natDegree_le A l q u
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hj)), Int.cast_zero, abs_zero]
    positivity

/-- A height bound for each coefficient of a cleared dyadic specialization. -/
theorem mahlerSpecialize_height_explicit (A : ℤ[X][X]) (l : ℕ)
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) {H : ℕ}
    (hh : ∀ j i, |((A.coeff j).coeff i : ℝ)| ≤ H)
    (q u : ℕ) (hq : 0 < q) (hu : u ≤ q) (j : ℕ) :
    |((mahlerSpecialize A l q u).coeff j : ℝ)| ≤
      (((l + 1) * H : ℕ) : ℝ) * (q : ℝ) ^ (l + A.natDegree) := by
  refine mahlerSpecialize_height_of_sum A l hl (by positivity) ?_ q u hq hu j
  intro a _
  exact (sum_le_sum (s := range (l + 1)) (fun i _ => hh a i)).trans_eq (by simp)

theorem mahlerSpecialize_height (A : ℤ[X][X]) (l : ℕ) (hl : ∀ j, (A.coeff j).natDegree ≤ l) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q u : ℕ), 0 < q → u ≤ q → ∀ j : ℕ,
      |((mahlerSpecialize A l q u).coeff j : ℝ)| ≤ C * (q : ℝ) ^ (l + A.natDegree) := by
  let C : ℝ := max 1 (∑ j ∈ range (A.natDegree + 1), coefficientSum (A.coeff j) l)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, mahlerSpecialize_height_of_sum A l hl (zero_le_one.trans hC) ?_⟩
  intro j hj
  exact (single_le_sum (f := fun i ↦ coefficientSum (A.coeff i) l)
    (fun i _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)

theorem mahlerSpecialize_map (A : ℤ[X][X]) {l q u : ℕ}
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) (hq : 0 < q) (hu : 0 < u) :
    (mahlerSpecialize A l q u).map (Int.castRingHom ℝ) =
      C ((q : ℝ) ^ l * (u : ℝ) ^ A.natDegree) *
        (A.map (eval₂RingHom (Int.castRingHom ℝ) (1 / (q : ℝ)))).comp
          (C ((q : ℝ) / (u : ℝ)) * X) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  ext j
  simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul, comp_C_mul_X_coeff, coe_eval₂RingHom]
  by_cases hj : j ≤ A.natDegree
  · rw [mahlerSpecialize_coeff_cast A hl hq hj, div_pow]
    rw [show (u : ℝ) ^ A.natDegree = (u : ℝ) ^ (A.natDegree - j) * (u : ℝ) ^ j by
      rw [← pow_add, Nat.sub_add_cancel hj]]
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt ((mahlerSpecialize_natDegree_le A l q u).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj)]
    simp

/-- A nonzero evaluation of the auxiliary resultant survives clearing the
reciprocal specialization and the common nonzero scaling of the second variable. -/
theorem mahlerSpecialize_resultant_ne_zero (A A' : ℤ[X][X]) {l l' q u : ℕ}
    (hl : ∀ j, (A.coeff j).natDegree ≤ l) (hl' : ∀ j, (A'.coeff j).natDegree ≤ l')
    (hq : 0 < q) (hu : 0 < u)
    (hA : A.leadingCoeff.eval₂ (Int.castRingHom ℝ) (1 / (q : ℝ)) ≠ 0)
    (hA' : A'.leadingCoeff.eval₂ (Int.castRingHom ℝ) (1 / (q : ℝ)) ≠ 0)
    (hres : (A.resultant A' A.natDegree A'.natDegree).eval₂ (Int.castRingHom ℝ) (1 / (q : ℝ)) ≠ 0) :
    (mahlerSpecialize A l q u).resultant (mahlerSpecialize A' l' q u) A.natDegree A'.natDegree ≠ 0 := by
  let e := eval₂RingHom (Int.castRingHom ℝ) (1 / (q : ℝ))
  let Q := mahlerSpecialize A l q u
  let Q' := mahlerSpecialize A' l' q u
  have hdeg₁ : (A.map e).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hA
  have hdeg₂ : (A'.map e).natDegree = A'.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hA'
  have hr : (A.map e).resultant (A'.map e) ≠ 0 := by
    rw [hdeg₁, hdeg₂, resultant_map_map]
    exact hres
  have hco : IsCoprime (A.map e) (A'.map e) := by
    by_contra hco
    apply hr
    apply resultant_eq_zero_iff.mpr
    refine ⟨Or.inl (fun h ↦ hA ?_), hco⟩
    change e A.leadingCoeff = 0
    rw [← leadingCoeff_map_of_leadingCoeff_ne_zero e hA, h, leadingCoeff_zero]
  have hcoprime : IsCoprime (Q.map (Int.castRingHom ℝ)) (Q'.map (Int.castRingHom ℝ)) := by
    dsimp only [Q, Q']
    rw [mahlerSpecialize_map A hl hq hu, mahlerSpecialize_map A' hl' hq hu]
    rw [isCoprime_mul_units_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity)))
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity)))]
    exact hco.map (compRingHom (C ((q : ℝ) / (u : ℝ)) * X))
  have hresult := resultant_ne_zero _ _ hcoprime
  change Q.resultant Q' A.natDegree A'.natDegree ≠ 0
  rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)) Q,
    natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)) Q',
    mahlerSpecialize_natDegree A hl hq hA, mahlerSpecialize_natDegree A' hl' hq hA',
    resultant_map_map] at hresult
  exact fun h ↦ hresult (by rw [h, map_zero])

/-- The reciprocal of an integer exceeding the leading coefficient's absolute
value cannot be a root. Clearing powers of `q` proves the denominator divisibility directly. -/
theorem reciprocal_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {p : ℤ[X]} (hp : p ≠ 0) {q : ℕ} (hq : p.leadingCoeff.natAbs < q) :
    p.eval₂ (Int.castRingHom F) (1 / (q : F)) ≠ 0 := by
  intro h
  have hq₀ : 0 < q := by omega
  have hclear : clearReciprocal p p.natDegree q = 0 := by
    have hc := clearReciprocal_cast (F := F) p le_rfl hq₀
    rw [h, mul_zero] at hc
    exact Int.cast_eq_zero.mp hc
  simp only [clearReciprocal, sum_range_succ, coeff_natDegree, Nat.sub_self, pow_zero, mul_one] at hclear
  have hdiv : (q : ℤ) ∣ p.leadingCoeff := by
    rw [show p.leadingCoeff = -∑ i ∈ range p.natDegree,
        p.coeff i * (q : ℤ) ^ (p.natDegree - i) from eq_neg_of_add_eq_zero_right hclear]
    rw [dvd_neg]
    apply dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by have := mem_range.mp hi; omega)) _
  have hlead : 0 < p.leadingCoeff.natAbs := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have hdvd := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_natCast] at hdvd
  exact (not_le_of_gt hq) (Nat.le_of_dvd hlead hdvd)

theorem exists_dyadicQ_eval₂_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    ∃ k₀ : ℕ, ∀ (B : ℕ), 2 ≤ B → ∀ (k : ℕ), k₀ ≤ k →
      p.eval₂ (Int.castRingHom ℝ) (1 / (dyadicQ B k : ℝ)) ≠ 0 := by
  refine ⟨p.leadingCoeff.natAbs + 1, fun B hB k hk ↦ reciprocal_eval_ne_zero hp ?_⟩
  have h₂ : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have hB' : 2 ^ k ≤ dyadicQ B k :=
    (Nat.pow_le_pow_left hB _).trans (by unfold dyadicQ; gcongr)
  exact (Nat.lt_of_succ_le hk).trans_le (h₂.trans hB')

end EffectiveEM.Mahler
