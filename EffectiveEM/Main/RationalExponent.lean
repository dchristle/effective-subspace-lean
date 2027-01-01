import EffectiveEM.Main.MeasureStatement
import EffectiveEM.Cascade.CascadeHeight
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultant reduction for rational exponents

For a rational exponent of absolute value `a / b`, eliminate the first input
against `Z ^ b - X ^ a`. Bounding the Sylvester determinant coefficientwise
controls its bidegree and height. The complex root product then isolates the
desired evaluation, and reversing the first variable handles a negative sign.
-/

namespace EffectiveEM

open scoped Polynomial
open Polynomial Mahler Cascade

private def resultantHeightCost (a d n : ℕ) : ℕ :=
  n.factorial * Nat.pow ((n * a + 1) * (n * d + 1)) n

private def conjugateCost (a d₁ d₂ : ℕ) : ℕ :=
  (d₁ + 1) * (d₂ + 1) * Nat.pow (Nat.pow 3 a) d₁ * Nat.pow 2 d₂

/-- Base of the transferred measure, including the cost of reversing the first variable. -/
def rationalMeasureC (eC : ℕ → ℕ → ℕ) (r : ℚ) (d₁ d₂ : ℕ) : ℕ :=
  let a := r.num.natAbs
  let n := r.den + d₁
  eC (n * a) (n * d₂) * resultantHeightCost a d₂ n * conjugateCost a d₁ d₂ * Nat.pow (Nat.pow 3 a) d₁

/-- Exponent of the transferred measure, with one extra power for reversal. -/
def rationalMeasureKappa (eK : ℕ → ℕ → ℕ) (r : ℚ) (d₁ d₂ : ℕ) : ℕ :=
  let n := r.den + d₁
  (n + 1) * eK (n * r.num.natAbs) (n * d₂) + (r.den - 1) + 1

theorem one_le_rationalMeasureC (eC : ℕ → ℕ → ℕ) (heC : ∀ i j, 1 ≤ eC i j)
    (r : ℚ) (d₁ d₂ : ℕ) : 1 ≤ rationalMeasureC eC r d₁ d₂ := by
  have := heC ((r.den + d₁) * r.num.natAbs) ((r.den + d₁) * d₂)
  unfold rationalMeasureC resultantHeightCost conjugateCost
  dsimp only
  simp only [Nat.pow_eq]
  exact Nat.succ_le_of_lt (by positivity)

theorem one_le_rationalMeasureKappa (eK : ℕ → ℕ → ℕ)
    (r : ℚ) (d₁ d₂ : ℕ) : 1 ≤ rationalMeasureKappa eK r d₁ d₂ :=
  Nat.succ_le_succ (Nat.zero_le _)

noncomputable section

private theorem one_le_resultantHeightCost (a d n : ℕ) :
    1 ≤ (resultantHeightCost a d n : ℝ) := by
  exact_mod_cast (show 1 ≤ resultantHeightCost a d n by
    rw [resultantHeightCost, Nat.pow_eq]
    exact Nat.succ_le_of_lt (by positivity))

private def RectBound (p : ℤ[X][X]) (a d : ℕ) (H : ℝ) : Prop :=
  p.natDegree ≤ a ∧ ∀ i, PolyBound (p.coeff i) d H

namespace RectBound

variable {p q : ℤ[X][X]} {a b d e : ℕ} {H U : ℝ}

private theorem zero (a d : ℕ) (hH : 0 ≤ H) : RectBound 0 a d H :=
  ⟨by simp, fun i => by rw [coeff_zero]; exact PolyBound.zero _ hH⟩

private theorem one : RectBound 1 0 0 1 := by
  refine ⟨by simp, fun i => ?_⟩
  rw [coeff_one]
  split
  · exact PolyBound.one
  · exact PolyBound.zero _ zero_le_one

private theorem neg (hp : RectBound p a d H) : RectBound (-p) a d H :=
  ⟨by simpa using hp.1, fun i => by rw [coeff_neg]; exact (hp.2 i).neg⟩

private theorem sum {α : Type*} (s : Finset α) (f : α → ℤ[X][X])
    (hf : ∀ i ∈ s, RectBound (f i) a d H) : RectBound (∑ i ∈ s, f i) a d (s.card * H) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (hf i hi).1), fun j => ?_⟩
  rw [finsetSum_coeff]
  exact PolyBound.sum _ _ fun i hi => (hf i hi).2 _

private theorem mul (hp : RectBound p a d H) (hq : RectBound q b e U)
    {K : ℝ} (hK : (((a + b + 1) * (d + e + 1) : ℕ) : ℝ) ≤ K) :
    RectBound (p * q) (a + b) (d + e) (K * (H * U)) := by
  have hd := natDegree_mul_le_of_le hp.1 hq.1
  have hHU := mul_nonneg (hp.2 0).height_nonneg (hq.2 0).height_nonneg
  refine ⟨hd, fun i => ?_⟩
  by_cases hi : i ≤ a + b
  · rw [coeff_mul]
    refine (PolyBound.sum (Finset.antidiagonal i) (fun j => p.coeff j.1 * q.coeff j.2)
      (fun j _ => (hp.2 _).mul (hq.2 _))).mono le_rfl ?_
    rw [← mul_assoc, ← Nat.cast_mul, Finset.Nat.card_antidiagonal]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi))).trans hK) hHU
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi))]
    exact PolyBound.zero _ (mul_nonneg ((Nat.cast_nonneg _).trans hK) hHU)

private theorem prod {α : Type*} (s : Finset α) (f : α → ℤ[X][X]) {K : ℝ}
    (hK : (((s.card * a + 1) * (s.card * d + 1) : ℕ) : ℝ) ≤ K)
    (hf : ∀ i ∈ s, RectBound (f i) a d H) :
    RectBound (∏ i ∈ s, f i) (s.card * a) (s.card * d) ((K * H) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    have hcard := Finset.card_insert_of_notMem hi
    have hs := Finset.card_le_card (Finset.subset_insert i s)
    have hKs : (((s.card * a + 1) * (s.card * d + 1) : ℕ) : ℝ) ≤ K := by
      refine le_trans ?_ hK
      exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_right a hs))
        (Nat.succ_le_succ (Nat.mul_le_mul_right d hs)))
    rw [Finset.prod_insert hi, hcard, Nat.succ_mul, Nat.succ_mul, add_comm (s.card * a) a,
      add_comm (s.card * d) d, pow_succ']
    rw [hcard, Nat.succ_mul _ a, Nat.succ_mul _ d, add_comm (s.card * a) a, add_comm (s.card * d) d] at hK
    simpa only [← mul_assoc] using mul (hf i (Finset.mem_insert_self _ _))
      (ih hKs fun j hj => hf j (Finset.mem_insert_of_mem hj)) hK

private theorem signed {R : Type*} [CommRing R] (s : ℤˣ) (x : R) :
    (s : ℤ) * x = x ∨ (s : ℤ) * x = -x := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

private theorem det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[X][X])
    (hM : ∀ i j, RectBound (M i j) a d H) :
    RectBound M.det (n * a) (n * d) ((resultantHeightCost a d n : ℝ) * H ^ n) := by
  classical
  let K : ℝ := (((n * a + 1) * (n * d + 1) : ℕ) : ℝ)
  rw [Matrix.det_apply']
  have h := sum (a := n * a) (d := n * d) (H := (K * H) ^ n)
    Finset.univ (fun σ : Equiv.Perm (Fin n) =>
      ((Equiv.Perm.sign σ : ℤ) : ℤ[X][X]) * ∏ i, M (σ i) i) (by
    intro σ _
    have h := prod Finset.univ (fun i => M (σ i) i) (K := K) (by simp [K]) (fun i _ => hM _ _)
    rcases signed (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with hs | hs
    · rw [hs]; simpa using h
    · rw [hs]; simpa using neg h)
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, K, resultantHeightCost, Nat.pow_eq,
    Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] using h

end RectBound

private def eliminationInput {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → R) : R[X][X][X] :=
  ∑ i : Fin (d₁ + 1), monomial (i : ℕ)
    (C (∑ j : Fin (d₂ + 1), monomial (j : ℕ) (c i j)))

private def eliminationResultant {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a b : ℕ) (c : Fin (d₁ + 1) → Fin (d₂ + 1) → R) : R[X][X] :=
  ((X : R[X][X][X]) ^ b - C (X ^ a)).resultant (eliminationInput c) b d₁

private def specializeXY {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : S) : R[X][X] →+* S :=
  eval₂RingHom (eval₂RingHom φ y) x

private def specializeInput {d₁ d₂ : ℕ} (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ)
    (y : ℂ) : ℂ[X] :=
  ∑ i : Fin (d₁ + 1), monomial (i : ℕ)
    (∑ j : Fin (d₂ + 1), (c i j : ℂ) * y ^ (j : ℕ))

private theorem specializeInput_natDegree_le {d₁ d₂ : ℕ}
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) (y : ℂ) :
    (specializeInput c y).natDegree ≤ d₁ := by
  unfold specializeInput
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

private theorem specializeResultant {d₁ d₂ : ℕ} (a b : ℕ)
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) (x y : ℂ) :
    specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) =
      ((X : ℂ[X]) ^ b - C (x ^ a)).resultant (specializeInput c y) b d₁ := by
  unfold eliminationResultant
  rw [← resultant_map_map _ _ b d₁ (specializeXY (Int.castRingHom ℂ) x y)]
  congr 1
  · simp [specializeXY]
  · simp [eliminationInput, specializeXY, specializeInput, Polynomial.map_sum]

private theorem specializeResultant_eq_prod {d₁ d₂ : ℕ} (a : ℕ) {b : ℕ} (hb : b ≠ 0)
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) (x y : ℂ) :
    specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) =
      ((((X : ℂ[X]) ^ b - C (x ^ a)).roots.map (specializeInput c y).eval)).prod := by
  rw [specializeResultant]
  let f : ℂ[X] := X ^ b - C (x ^ a)
  have hdeg : f.natDegree = b := natDegree_X_pow_sub_C _
  have hm : f.Monic := monic_X_pow_sub_C _ hb
  simpa only [hdeg, hm.leadingCoeff, one_pow, one_mul] using
    resultant_eq_prod_eval f (specializeInput c y) d₁
      (specializeInput_natDegree_le c y) (IsAlgClosed.splits f)

private theorem exists_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ x, p.eval x ≠ 0 := by
  by_contra! h
  exact hp (Polynomial.funext fun x => by simpa using h x)

private theorem specializeInput_ne_zero {d₁ d₂ : ℕ}
    {c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ} (hc : ∃ i j, c i j ≠ 0) :
    ∃ y, specializeInput c y ≠ 0 := by
  classical
  obtain ⟨i, j, hij⟩ := hc
  let p : ℂ[X] := ∑ t : Fin (d₂ + 1), monomial (t : ℕ) (c i t : ℂ)
  have hp : p.coeff (j : ℕ) = (c i j : ℂ) := by
    simp only [p, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  obtain ⟨y, hy⟩ := exists_eval_ne_zero (p := p) (by
    intro h
    rw [h, coeff_zero] at hp
    exact hij (by exact_mod_cast hp.symm))
  refine ⟨y, ?_⟩
  intro h
  have hs : (specializeInput c y).coeff (i : ℕ) = p.eval y := by
    simp only [specializeInput, p, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, eval_finsetSum, eval_monomial]
  exact hy (by simpa [h] using hs.symm)

private theorem exists_specializeResultant_ne_zero {d₁ d₂ a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    {c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ} (hc : ∃ i j, c i j ≠ 0) :
    ∃ x y, specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := specializeInput_ne_zero hc
  let g := specializeInput c y
  let p : ℂ[X] := ∏ z ∈ g.roots.toFinset, (X ^ a - C (z ^ b))
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ =>
    (monic_X_pow_sub_C (z ^ b) ha).ne_zero
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hp
  refine ⟨x, y, ?_⟩
  have hprod := specializeResultant_eq_prod a hb c x y
  rw [hprod]
  let f : ℂ[X] := X ^ b - C (x ^ a)
  have hf : f ≠ 0 := (monic_X_pow_sub_C (x ^ a) hb).ne_zero
  have hnonzero : (f.roots.map g.eval).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨z, hzf, hzg⟩ := Multiset.mem_map.mp hz
    have hroot : z ^ b = x ^ a := by
      simpa [f, IsRoot.def, sub_eq_zero] using (mem_roots hf).1 hzf
    have hzg' : z ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots hy).2 hzg)
    apply hx
    rw [show p.eval x = ∏ z ∈ g.roots.toFinset, (x ^ a - z ^ b) by simp [p, eval_prod]]
    exact Finset.prod_eq_zero hzg' (sub_eq_zero.mpr hroot.symm)
  exact hnonzero

private theorem eval₂_eq_fin_sum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : S) (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    p.eval₂ φ x = ∑ i : Fin (d + 1), φ (p.coeff (i : ℕ)) * x ^ (i : ℕ) := by
  conv_lhs => rw [p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hd)]
  simp only [eval₂_finsetSum, eval₂_monomial]
  exact (Fin.sum_univ_eq_sum_range (fun i => φ (p.coeff i) * x ^ i) (d + 1)).symm

private theorem inputBound {d₁ d₂ : ℕ} (a : ℕ)
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) {H : ℝ} (hH : 1 ≤ H)
    (hcoeff : ∀ i j, |(c i j : ℝ)| ≤ H) (i : ℕ) :
    RectBound ((eliminationInput c).coeff i) a d₂ H := by
  have h0 : 0 ≤ H := zero_le_one.trans hH
  by_cases hi : i < d₁ + 1
  · let u : Fin (d₁ + 1) := ⟨i, hi⟩
    let p : ℤ[X] := ∑ j : Fin (d₂ + 1), monomial (j : ℕ) (c u j)
    have hp : PolyBound p d₂ H := by
      have hd : p.natDegree ≤ d₂ := natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
      refine ⟨hd, fun j => ?_⟩
      by_cases hj : j < d₂ + 1
      · let v : Fin (d₂ + 1) := ⟨j, hj⟩
        change |(p.coeff (v : ℕ) : ℝ)| ≤ H
        simp only [p, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        exact hcoeff u v
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)), Int.cast_zero, abs_zero]
        exact h0
    have he : (eliminationInput c).coeff (u : ℕ) = C p := by
      simp only [eliminationInput, p, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change RectBound ((eliminationInput c).coeff (u : ℕ)) a d₂ H
    rw [he]
    refine ⟨by simp, fun j => ?_⟩
    rw [coeff_C]
    split
    · exact hp
    · exact PolyBound.zero _ h0
  · have hd : (eliminationInput c).natDegree ≤ d₁ :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
    exact RectBound.zero _ _ h0

private theorem powerBound (a b d : ℕ) (hb : b ≠ 0) {H : ℝ} (hH : 1 ≤ H) (i : ℕ) :
    RectBound (((X : ℤ[X][X][X]) ^ b - C (X ^ a)).coeff i) a d H := by
  have h0 := zero_le_one.trans hH
  have hone : PolyBound 1 d H := PolyBound.one.mono (Nat.zero_le _) hH
  rw [coeff_sub, coeff_X_pow, coeff_C]
  by_cases hi : i = 0
  · subst i
    simp only [Ne.symm hb, ↓reduceIte, zero_sub]
    apply RectBound.neg
    refine ⟨by simp, fun j => ?_⟩
    rw [coeff_X_pow]
    split
    · exact hone
    · exact PolyBound.zero _ h0
  · simp only [hi, ↓reduceIte, sub_zero]
    split
    · refine ⟨by simp, fun j => ?_⟩
      rw [coeff_one]
      split
      · exact hone
      · exact PolyBound.zero _ h0
    · exact RectBound.zero _ _ h0

private theorem eliminationCoefficients {d₁ d₂ : ℕ} (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ)
    (hc : ∃ i j, c i j ≠ 0) (H : ℝ) (hH : 1 ≤ H) (hcoeff : ∀ i j, |(c i j : ℝ)| ≤ H) :
    let n := b + d₁
    ∃ E : Fin (n * a + 1) → Fin (n * d₂ + 1) → ℤ,
      (∃ i j, E i j ≠ 0) ∧
      (∀ i j, |(E i j : ℝ)| ≤ (resultantHeightCost a d₂ n : ℝ) * H ^ n) ∧
      ∀ (x y : ℂ), specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) =
        ∑ i : Fin (n * a + 1), ∑ j : Fin (n * d₂ + 1), (E i j : ℂ) * x ^ (i : ℕ) * y ^ (j : ℕ) := by
  let n := b + d₁
  let P := eliminationResultant a b c
  have hP : RectBound P (n * a) (n * d₂) ((resultantHeightCost a d₂ n : ℝ) * H ^ n) := by
    unfold P eliminationResultant resultant
    apply RectBound.det
    intro i j
    induction j using Fin.addCases with
    | left j =>
      rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact inputBound a c hH hcoeff _
      · exact RectBound.zero _ _ (by positivity)
    | right j =>
      rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact powerBound a b d₂ hb hH _
      · exact RectBound.zero _ _ (by positivity)
  let E : Fin (n * a + 1) → Fin (n * d₂ + 1) → ℤ := fun i j => (P.coeff i).coeff j
  have heval (x y : ℂ) :
      specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) =
        ∑ i : Fin (n * a + 1), ∑ j : Fin (n * d₂ + 1), (E i j : ℂ) * x ^ (i : ℕ) * y ^ (j : ℕ) := by
    change eval₂ (eval₂RingHom (Int.castRingHom ℂ) y) x P = _
    rw [eval₂_eq_fin_sum _ _ _ hP.1]
    apply Finset.sum_congr rfl
    intro i _
    change eval₂ (Int.castRingHom ℂ) y (P.coeff (i : ℕ)) * x ^ (i : ℕ) = _
    rw [eval₂_eq_fin_sum _ _ _ (hP.2 i).1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (((E i j : ℤ) : ℂ) * y ^ (j : ℕ)) * x ^ (i : ℕ) = _
    ring
  refine ⟨E, ?_, fun i j => (hP.2 i).2 j, heval⟩
  obtain ⟨x, y, hxy⟩ := exists_specializeResultant_ne_zero ha hb hc
  by_contra! hE
  exact hxy (by simp [heval, hE])

private theorem specializeInput_eval {d₁ d₂ : ℕ}
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) (z y : ℂ) :
    (specializeInput c y).eval z =
      ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), (c i j : ℂ) * z ^ (i : ℕ) * y ^ (j : ℕ) := by
  simp only [specializeInput, eval_finsetSum, eval_monomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem eliminationValueBound {a b d₁ d₂ : ℕ} (hb : b ≠ 0)
    {x y z R S H : ℝ} (hpow : z ^ b = x ^ a)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hz : |z| ≤ R) (hy : |y| ≤ S) (hH : 1 ≤ H)
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) (hc : ∀ i j, |(c i j : ℝ)| ≤ H) :
    ‖specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c)‖ ≤
      ((d₁ + 1) * (d₂ + 1) * R ^ d₁ * S ^ d₂ * H) ^ (b - 1) * |bivariateEval c z y| := by
  classical
  let f : ℂ[X] := X ^ b - C ((x : ℂ) ^ a)
  let g := specializeInput c (y : ℂ)
  let A : ℝ := (d₁ + 1) * (d₂ + 1) * R ^ d₁ * S ^ d₂ * H
  have hf : f ≠ 0 := (monic_X_pow_sub_C _ hb).ne_zero
  have hzroot : (z : ℂ) ∈ f.roots := by
    apply (mem_roots hf).2
    simpa [f, IsRoot.def, sub_eq_zero] using congrArg (fun s : ℝ => (s : ℂ)) hpow
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hzroot
  have hcard : s.card = b - 1 := by
    have h := (IsAlgClosed.splits f).natDegree_eq_card_roots
    rw [show f.natDegree = b from natDegree_X_pow_sub_C _, hs, Multiset.card_cons] at h
    omega
  have hw (w : ℂ) (hws : w ∈ s) : ‖w‖ ≤ R := by
    have hwr : w ∈ f.roots := by rw [hs]; exact Multiset.mem_cons_of_mem hws
    have hwp : w ^ b = (x : ℂ) ^ a := by
      simpa [f, IsRoot.def, sub_eq_zero] using (mem_roots hf).1 hwr
    apply (pow_le_pow_iff_left₀ (norm_nonneg w) (by positivity) hb).1
    have hzp : (z : ℂ) ^ b = (x : ℂ) ^ a := by exact_mod_cast hpow
    have he : ‖w‖ ^ b = |z| ^ b := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using
        congrArg norm (hwp.trans hzp.symm)
    exact he.le.trans (pow_le_pow_left₀ (abs_nonneg z) hz b)
  have hge (w : ℂ) (hw : ‖w‖ ≤ R) : ‖g.eval w‖ ≤ A := by
    rw [specializeInput_eval]
    calc
      _ ≤ ∑ i, ∑ j, ‖(c i j : ℂ) * w ^ (i : ℕ) * (y : ℂ) ^ (j : ℕ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _i : Fin (d₁ + 1), ∑ _j : Fin (d₂ + 1), H * R ^ d₁ * S ^ d₂ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs]
        have hwd : ‖w‖ ^ (i : ℕ) ≤ R ^ d₁ :=
          (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
            (pow_le_pow_right₀ hR (Nat.le_of_lt_succ i.isLt))
        have hyd : |y| ^ (j : ℕ) ≤ S ^ d₂ :=
          (pow_le_pow_left₀ (abs_nonneg _) hy _).trans
            (pow_le_pow_right₀ hS (Nat.le_of_lt_succ j.isLt))
        exact mul_le_mul (mul_le_mul (hc i j) hwd (by positivity) (by positivity))
          hyd (by positivity) (by positivity)
      _ = A := by simp [A]; ring
  have hnorm (t : Multiset ℂ) : ‖t.prod‖ = (t.map norm).prod := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih => simp [ih]
  have hsbound : ‖(s.map g.eval).prod‖ ≤ A ^ (b - 1) := by
    rw [hnorm, Multiset.map_map, ← hcard]
    calc
      _ ≤ (s.map fun _ => A).prod := Multiset.prod_map_le_prod_map₀ _ _
        (fun _ _ => norm_nonneg _) (fun w h => hge w (hw w h))
      _ = A ^ s.card := by simp
  have heq : g.eval (z : ℂ) = (bivariateEval c z y : ℂ) := by
    rw [specializeInput_eval]
    simp [bivariateEval]
  rw [specializeResultant_eq_prod a hb]
  change ‖(f.roots.map g.eval).prod‖ ≤ _
  rw [hs, Multiset.map_cons, Multiset.prod_cons, norm_mul, heq, Complex.norm_real,
    Real.norm_eq_abs, mul_comm (A ^ (b - 1))]
  exact mul_le_mul_of_nonneg_left hsbound (abs_nonneg _)

private theorem thueMorseValue_abs_le_two {B : ℕ} (hB : 2 ≤ B) :
    |tmSeries thueMorseBit (1 / (B : ℝ))| ≤ 2 := by
  let x : ℝ := 1 / (B : ℝ)
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hBR
  have hs := summable_tmTerm thueMorseBit_spec (x := x) (by rw [abs_of_nonneg hx0]; linarith)
  have hterm (n : ℕ) : (0 : ℝ) ≤ (thueMorseBit n : ℝ) * x ^ n :=
    mul_nonneg (by exact_mod_cast (thueMorseBit_spec.bounded n).1) (pow_nonneg hx0 n)
  rw [tmSeries, abs_of_nonneg (tsum_nonneg hterm)]
  calc
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
      hs.tsum_le_tsum (fun n => by
        have hbit : (thueMorseBit n : ℝ) ≤ 1 := by
          exact_mod_cast (thueMorseBit_spec.bounded n).2
        simpa using mul_le_mul hbit (pow_le_pow_left₀ hx0 hx n) (pow_nonneg hx0 n) zero_le_one)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private def MeasureAt (z : ℝ) (d₁ d₂ : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
  ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
    ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
      (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
        (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
          |bivariateEval c z (tmSeries thueMorseBit (1 / (B : ℝ)))|

private theorem measureAt_positive_power
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) {z : ℝ} (hz : z ^ b = (Real.exp 1) ^ a)
    (hzR : |z| ≤ (3 : ℝ) ^ a) (d₁ d₂ : ℕ) {C : ℝ} {κ : ℕ} (hC : 1 ≤ C)
    (hM : MeasureAt (Real.exp 1) ((b + d₁) * a) ((b + d₁) * d₂) C κ) :
    MeasureAt z d₁ d₂ (C * (resultantHeightCost a d₂ (b + d₁) : ℝ) *
      (conjugateCost a d₁ d₂ : ℝ)) ((b + d₁ + 1) * κ + (b - 1)) := by
  let u := b + d₁
  let e₁ := u * a
  let e₂ := u * d₂
  let K := (resultantHeightCost a d₂ u : ℝ)
  have hK : 1 ≤ K := one_le_resultantHeightCost _ _ _
  let R := (3 : ℝ) ^ a
  let L : ℝ := (d₁ + 1) * (d₂ + 1) * R ^ d₁ * 2 ^ d₂
  have hLeq : (conjugateCost a d₁ d₂ : ℝ) = L := by simp [L, R, conjugateCost, Nat.pow_eq]
  rw [hLeq]
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hL : 1 ≤ L := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d₁])
          (by linarith [Nat.cast_nonneg (α := ℝ) d₂]))
        (one_le_pow₀ hR))
      (one_le_pow₀ (by norm_num))
  let N := (u + 1) * κ + (b - 1)
  let C' := C * K * L
  intro B hB H hH c hcn hch
  let y := tmSeries thueMorseBit (1 / (B : ℝ))
  let T : ℝ := C' * (B : ℝ) * H
  let A : ℝ := C * (B : ℝ) * (K * H ^ u)
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hCB : 1 ≤ C * K * (B : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hK) hB'
  have hLH : 1 ≤ L * H := one_le_mul_of_one_le_of_one_le hL hH
  have hLHle : L * H ≤ T := by
    rw [show T = (L * H) * (C * K * (B : ℝ)) by dsimp [T, C']; ring]
    exact le_mul_of_one_le_right (by positivity) hCB
  have hCBle : C * K * (B : ℝ) ≤ T := by
    rw [show T = (C * K * (B : ℝ)) * (L * H) by dsimp [T, C']; ring]
    exact le_mul_of_one_le_right (by positivity) hLH
  have hHT : H ≤ T := (le_mul_of_one_le_left (by positivity) hL).trans hLHle
  have hA : A ≤ T ^ (u + 1) := by
    calc
      A = (C * K * (B : ℝ)) * H ^ u := by dsimp [A]; ring
      _ ≤ T * T ^ u := mul_le_mul hCBle (pow_le_pow_left₀ (by positivity) hHT u)
        (by positivity) (by positivity)
      _ = T ^ (u + 1) := by rw [pow_succ, mul_comm]
  obtain ⟨E, hEn, hEh, hEval⟩ := eliminationCoefficients a b ha hb c hcn H hH hch
  have hheight : 1 ≤ K * H ^ u := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hH)
  have hlow := hM B hB (K * H ^ u) hheight E hEn hEh
  change A ^ (-(κ : ℤ)) ≤ |bivariateEval E (Real.exp 1) y| at hlow
  have hupper := eliminationValueBound hb hz hR (by norm_num : 1 ≤ (2 : ℝ))
    hzR (thueMorseValue_abs_le_two hB) hH c hch
  have hcoe : ((bivariateEval E (Real.exp 1) y : ℝ) : ℂ) =
      ∑ i : Fin (e₁ + 1), ∑ j : Fin (e₂ + 1),
        (E i j : ℂ) * (Real.exp 1 : ℂ) ^ (i : ℕ) * (y : ℂ) ^ (j : ℕ) := by
    simp only [bivariateEval, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_pow]
    rfl
  rw [hEval, ← hcoe, Complex.norm_real, Real.norm_eq_abs] at hupper
  have hsmall : 1 / A ^ κ ≤ (L * H) ^ (b - 1) * |bivariateEval c z y| := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact hlow.trans hupper
  have hprod : 1 ≤ A ^ κ * (L * H) ^ (b - 1) * |bivariateEval c z y| := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (div_le_iff₀ (by dsimp [A]; positivity : 0 < A ^ κ)).mp hsmall
  have hbound : A ^ κ * (L * H) ^ (b - 1) ≤ T ^ N := by
    calc
      _ ≤ (T ^ (u + 1)) ^ κ * T ^ (b - 1) := by
        exact mul_le_mul (pow_le_pow_left₀ (by dsimp [A]; positivity) hA _)
          (pow_le_pow_left₀ (by positivity) hLHle _) (by positivity) (by positivity)
      _ = T ^ N := by rw [← pow_mul, ← pow_add]
  change T ^ (-(N : ℤ)) ≤ |bivariateEval c z y|
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact (div_le_iff₀ (by positivity : 0 < T ^ N)).2
    (by simpa only [mul_comm] using hprod.trans (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)))

private theorem reverse_first_variable {d₁ d₂ : ℕ}
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ) {z : ℝ} (hz : z ≠ 0) (y : ℝ) :
    bivariateEval (fun i j => c i.rev j) z y = z ^ d₁ * bivariateEval c z⁻¹ y := by
  simp only [bivariateEval, Finset.mul_sum]
  apply Finset.sum_equiv Fin.revPerm (by simp)
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hi : (i : ℕ) + (i.rev : ℕ) = d₁ := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  have hp : z ^ d₁ * z⁻¹ ^ (i.rev : ℕ) = z ^ (i : ℕ) := by
    calc
      _ = z ^ ((i : ℕ) + (i.rev : ℕ)) * (z ^ (i.rev : ℕ))⁻¹ :=
        congrArg₂ (· * ·) (congrArg (fun n : ℕ => z ^ n) hi.symm) (inv_pow z _)
      _ = _ := by rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
  change (c i.rev j : ℝ) * z ^ (i : ℕ) * y ^ (j : ℕ) =
    z ^ d₁ * ((c i.rev j : ℝ) * z⁻¹ ^ (i.rev : ℕ) * y ^ (j : ℕ))
  rw [← hp]
  ring

private theorem measureAt_of_eq_or_inv {d₁ d₂ : ℕ} {z w : ℝ} (hz : z ≠ 0)
    {C L : ℝ} {κ : ℕ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hzL : |z| ^ d₁ ≤ L)
    (hw : w = z ∨ w = z⁻¹) (hM : MeasureAt z d₁ d₂ C κ) :
    MeasureAt w d₁ d₂ (C * L) (κ + 1) := by
  intro B hB H hH c hc hcoeff
  let y := tmSeries thueMorseBit (1 / (B : ℝ))
  let A : ℝ := C * (B : ℝ) * H
  let T : ℝ := (C * L) * (B : ℝ) * H
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hB') hH
  have hT : T = A * L := by dsimp [T, A]; ring
  have hAT : A ≤ T := by rw [hT]; exact le_mul_of_one_le_right (by positivity) hL
  have hLT : L ≤ T := by rw [hT]; exact le_mul_of_one_le_left (by positivity) hA
  have hlow : A ^ (-(κ : ℤ)) ≤ L * |bivariateEval c w y| := by
    rcases hw with rfl | rfl
    · exact (hM B hB H hH c hc hcoeff).trans (le_mul_of_one_le_left (abs_nonneg _) hL)
    · let c' : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ := fun i j => c i.rev j
      have hcn : ∃ i j, c' i j ≠ 0 := by
        obtain ⟨i, j, hij⟩ := hc
        exact ⟨i.rev, j, by simpa [c'] using hij⟩
      have h := hM B hB H hH c' hcn (fun i j => hcoeff i.rev j)
      change A ^ (-(κ : ℤ)) ≤ |bivariateEval c' z y| at h
      rw [reverse_first_variable c hz, abs_mul, abs_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_right hzL (abs_nonneg _))
  rw [zpow_neg, zpow_natCast, ← one_div] at hlow
  have hprod : 1 ≤ A ^ κ * L * |bivariateEval c w y| := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (div_le_iff₀ (by positivity : 0 < A ^ κ)).mp hlow
  have hbound : A ^ κ * L ≤ T ^ (κ + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hAT _)
      hLT (by positivity) (by positivity)
  change T ^ (-((κ + 1 : ℕ) : ℤ)) ≤ |bivariateEval c w y|
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact (div_le_iff₀ (by positivity : 0 < T ^ (κ + 1))).2
    (by simpa only [mul_comm] using hprod.trans (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)))

private theorem measureAt_exp_rat (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ)
    {C : ℝ} {κ : ℕ} (hC : 1 ≤ C)
    (hM : MeasureAt (Real.exp 1) ((r.den + d₁) * r.num.natAbs) ((r.den + d₁) * d₂) C κ) :
    let a := r.num.natAbs
    let n := r.den + d₁
    let C' := C * (resultantHeightCost a d₂ n : ℝ) * (conjugateCost a d₁ d₂ : ℝ) *
      ((3 : ℝ) ^ a) ^ d₁
    1 ≤ C' ∧ MeasureAt (Real.exp (r : ℝ)) d₁ d₂ C' ((n + 1) * κ + (r.den - 1) + 1) := by
  let a := r.num.natAbs
  let b := r.den
  let z := Real.exp ((a : ℝ) / (b : ℝ))
  have ha : a ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr)
  have hb : b ≠ 0 := r.den_ne_zero
  have hpow : z ^ b = (Real.exp 1) ^ a := by
    dsimp [z]
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    field_simp
  have hzR : |z| ≤ (3 : ℝ) ^ a := by
    rw [abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le a)
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.mpr (div_le_self (by positivity)
      (by exact_mod_cast (show 1 ≤ b from Nat.one_le_iff_ne_zero.mpr hb)))
  have hz := measureAt_positive_power ha hb hpow hzR d₁ d₂ hC hM
  have hC' : 1 ≤ C * (resultantHeightCost a d₂ (b + d₁) : ℝ) * (conjugateCost a d₁ d₂ : ℝ) := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC ?_) ?_
    · exact one_le_resultantHeightCost _ _ _
    · exact_mod_cast (show 1 ≤ conjugateCost a d₁ d₂ by
        simp only [conjugateCost, Nat.pow_eq]
        exact Nat.succ_le_of_lt (by positivity))
  have hL : 1 ≤ ((3 : ℝ) ^ a) ^ d₁ := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨one_le_mul_of_one_le_of_one_le hC' hL,
    measureAt_of_eq_or_inv (Real.exp_ne_zero _) hC' hL (pow_le_pow_left₀ (abs_nonneg _) hzR _) ?_ hz⟩
  have hrabs : |(r : ℝ)| = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den), Nat.cast_natAbs,
      Int.cast_abs]
  by_cases hsign : 0 ≤ (r : ℝ)
  · have hzeq : Real.exp (r : ℝ) = z := by rw [← abs_of_nonneg hsign, hrabs]
    exact Or.inl hzeq
  · have hzeq : Real.exp (r : ℝ) = z⁻¹ := by
      have h := hrabs
      rw [abs_of_neg (lt_of_not_ge hsign)] at h
      rw [show (r : ℝ) = -((a : ℝ) / (b : ℝ)) by linarith, Real.exp_neg]
    exact Or.inr hzeq

/-- The fixed-degree measure at `e` transfers to every nonzero rational power of `e`. -/
theorem hasPolynomialMeasure_exp_rat
    (hmain : ∀ d₁ d₂, HasPolynomialMeasure (Real.exp 1) d₁ d₂)
    (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ) :
    HasPolynomialMeasure (Real.exp (r : ℝ)) d₁ d₂ := by
  obtain ⟨C, hC, κ, _, hM⟩ := hmain ((r.den + d₁) * r.num.natAbs) ((r.den + d₁) * d₂)
  obtain ⟨hC', hM'⟩ := measureAt_exp_rat r hr d₁ d₂ (κ := κ) hC hM
  exact ⟨_, hC', _, Nat.succ_le_succ (Nat.zero_le _), hM'⟩

/-- Transfer an explicit polynomial measure at `e` through rational exponentiation. -/
theorem rationalMeasure_explicit (eC eK : ℕ → ℕ → ℕ)
    (heC : ∀ i j, 1 ≤ eC i j)
    (hmain : ∀ (d₁ d₂ B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          ((eC d₁ d₂ : ℝ) * (B : ℝ) * H) ^ (-(eK d₁ d₂ : ℤ)) ≤
            |bivariateEval c (Real.exp 1) (tmSeries thueMorseBit (1 / (B : ℝ)))|)
    (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ) :
    ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          ((rationalMeasureC eC r d₁ d₂ : ℝ) * (B : ℝ) * H) ^
            (-(rationalMeasureKappa eK r d₁ d₂ : ℤ)) ≤
            |bivariateEval c (Real.exp (r : ℝ)) (tmSeries thueMorseBit (1 / (B : ℝ)))| := by
  let i := (r.den + d₁) * r.num.natAbs
  let j := (r.den + d₁) * d₂
  have hC : 1 ≤ (eC i j : ℝ) := by exact_mod_cast heC i j
  have h := (measureAt_exp_rat r hr d₁ d₂ (κ := eK i j) hC (hmain i j)).2
  change MeasureAt _ d₁ d₂ (rationalMeasureC eC r d₁ d₂ : ℝ) (rationalMeasureKappa eK r d₁ d₂)
  simp only [rationalMeasureC, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact h

end

end EffectiveEM
