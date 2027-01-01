import EffectiveEM.Subspace.SiegelSmallSolutions
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.SuccPred.ENat
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# High-contact auxiliary polynomials

Vanishing coefficients of a bivariate polynomial on a formal series are
homogeneous linear constraints. A dimension surplus gives an integral
solution whose evaluated series has high order.
-/

namespace EffectiveEM.Mahler

open scoped BigOperators ENat Polynomial Polynomial.Bivariate
open Polynomial Matrix

/-- The polynomial is viewed as a polynomial in `Y` with coefficients in `ℤ[X]`. -/
noncomputable def contactEval (f : PowerSeries ℤ) : ℤ[X][Y] →+* PowerSeries ℤ :=
  eval₂RingHom coeToPowerSeries.ringHom f

private theorem exists_bounded_kernel_vector {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ρ ι ℤ) (hcard : Fintype.card ρ < Fintype.card ι)
    {H : ℤ} (hH : 1 ≤ H) (hA : ∀ i j, |A i j| ≤ H) :
    ∃ v : ι → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 ∧
      ∀ i, |v i| ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  classical
  let L := (A.map (Int.castRingHom ℚ)).mulVecLin
  have hL : ¬ Function.Injective L := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi] at this
    exact (not_le_of_gt hcard) this
  by_contra! h
  apply hL
  apply LinearMap.ker_eq_bot.mp
  rw [show LinearMap.ker L = _ from Subspace.rational_kernel_span_bounded_integer A H hH hA]
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro v ⟨w, hw, hh, rfl⟩
  have hw0 : w = 0 := by
    by_contra hw0
    obtain ⟨i, hi⟩ := h w hw0 hw
    exact (not_lt.mpr (hh i)) hi
  simp [hw0]
  rfl

private theorem abs_power_coeff_le {f : PowerSeries ℤ} {N : ℕ} {H : ℤ}
    (hb : ∀ i < N, |PowerSeries.coeff i f| ≤ H) (j n : ℕ) (hn : n < N) :
    |PowerSeries.coeff n (f ^ j)| ≤ ((N : ℤ) * H) ^ j := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hb n hn)
  induction j generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split <;> simp
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul, pow_succ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ Finset.antidiagonal n, ((N : ℤ) * H) ^ j * H := by
        apply Finset.sum_le_sum
        intro p hp
        have h := Finset.mem_antidiagonal.mp hp
        rw [abs_mul]
        exact mul_le_mul (ih p.1 (by omega)) (hb p.2 (by omega)) (abs_nonneg _) (by positivity)
      _ = ((N : ℤ) * H) ^ j * ((n + 1 : ℤ) * H) := by simp; ring
      _ ≤ _ := by gcongr; omega

/-- Integral coefficient bound for a contact system with bidegree limit `L` and
`N` constraints, given an initial series coefficient bound `H`. -/
def contactHeight (L N H : ℕ) : ℕ :=
  let n := Nat.pow (L + 1) 2
  n.factorial * Nat.pow (Nat.pow (N * H + 1) L) n

/-- The contact conditions have a nonzero integral solution with bounded height. -/
theorem exists_bounded_contact_polynomial (f : PowerSeries ℤ) (L N H : ℕ)
    (hcount : N < (L + 1) ^ 2) (hb : ∀ i < N, |PowerSeries.coeff i f| ≤ (H : ℤ)) :
    ∃ A : ℤ[X][Y], A ≠ 0 ∧ A.natDegree ≤ L ∧ (Bivariate.swap A).natDegree ≤ L ∧
      (∀ j i, |(A.coeff j).coeff i| ≤ (contactHeight L N H : ℤ)) ∧
      (N : ℕ∞) ≤ (contactEval f A).order := by
  classical
  let ι := Fin (L + 1) × Fin (L + 1)
  let mon (i : ι) (z : ℤ) : ℤ[X][Y] := monomial i.2 (monomial i.1 z)
  let M : Matrix (Fin N) ι ℤ := fun j i => PowerSeries.coeff j (contactEval f (mon i 1))
  have hcard : Fintype.card (Fin N) < Fintype.card ι := by
    simpa [ι, pow_two] using hcount
  have hM : ∀ j i, |M j i| ≤ ((N : ℤ) * H + 1) ^ L := by
    intro j i
    simp only [M, mon, contactEval, coe_eval₂RingHom, eval₂_monomial,
      coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial, ← PowerSeries.X_pow_eq,
      PowerSeries.coeff_X_pow_mul']
    split
    · refine (abs_power_coeff_le hb i.2 _ (by omega)).trans ?_
      exact (pow_le_pow_left₀ (by positivity) (by omega : (N : ℤ) * H ≤ N * (H : ℤ) + 1) _).trans
        (pow_le_pow_right₀ (by simp; positivity) (Nat.le_of_lt_succ i.2.isLt))
    · rw [abs_zero]; positivity
  obtain ⟨v, hv0, hv, hh⟩ := exists_bounded_kernel_vector M hcard (one_le_pow₀
    (by simp; positivity)) hM
  let A := ∑ i : ι, mon i (v i)
  have hcoeff (i : ι) : (A.coeff i.2).coeff i.1 = v i := by
    simp only [A, mon, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      by_cases h₂ : (j.2 : ℕ) = i.2
      · have h₁ : (j.1 : ℕ) ≠ i.1 := fun h₁ => hji (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
        simp [coeff_monomial, h₂, Ne.symm h₁]
      · simp [coeff_monomial, Ne.symm h₂]
    · simp
  have hA : A ≠ 0 := by
    intro h
    apply hv0
    ext i
    simpa [h] using (hcoeff i).symm
  have hdeg : A.natDegree ≤ L := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.2.isLt)
  have hswap : (Bivariate.swap A).natDegree ≤ L := by
    simp only [A, map_sum, mon, Bivariate.swap_monomial_monomial]
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.1.isLt)
  refine ⟨A, hA, hdeg, hswap, ?_, PowerSeries.nat_le_order _ _ fun j hj => ?_⟩
  · intro j i
    by_cases h : j < L + 1 ∧ i < L + 1
    · let k : ι := (⟨i, h.2⟩, ⟨j, h.1⟩)
      change |(A.coeff k.2).coeff k.1| ≤ _
      rw [hcoeff]
      simpa only [contactHeight, Nat.pow_eq, ι, Fintype.card_prod, Fintype.card_fin, pow_two,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hh k
    · have hz : (A.coeff j).coeff i = 0 := by
        simp only [A, mon, finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro k _
        by_cases he : j = k.2.val
        · have hne : i ≠ k.1.val := by omega
          simp [coeff_monomial, he, hne]
        · simp [coeff_monomial, he]
      rw [hz, abs_zero]; positivity
  have hs (i : ι) : PowerSeries.coeff j (contactEval f (mon i (v i))) = M ⟨j, hj⟩ i * v i := by
    have hmon : PowerSeries.monomial i.1 (v i) =
        PowerSeries.C (v i) * PowerSeries.monomial i.1 1 := by
      rw [← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.monomial_mul_monomial,
        zero_add, mul_one]
    simp only [M, mon, contactEval, coe_eval₂RingHom, eval₂_monomial,
      coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial]
    rw [hmon, mul_assoc, PowerSeries.coeff_C_mul, mul_comm]
  simpa only [A, map_sum, hs, Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hv ⟨j, hj⟩

/-- Every formal series has a nonzero bounded-bidegree auxiliary polynomial
with any prescribed contact order below the dimension of the coefficient space. -/
theorem exists_high_contact_polynomial (f : PowerSeries ℤ) (L N : ℕ)
    (hcount : N < (L + 1) ^ 2) :
    ∃ A : ℤ[X][Y], A ≠ 0 ∧ A.natDegree ≤ L ∧ (Bivariate.swap A).natDegree ≤ L ∧
      (N : ℕ∞) ≤ (contactEval f A).order := by
  let H := ∑ i ∈ Finset.range N, (PowerSeries.coeff i f).natAbs
  have hb (i : ℕ) (hi : i < N) : |PowerSeries.coeff i f| ≤ (H : ℤ) := by
    have h : (PowerSeries.coeff i f).natAbs ≤ H :=
      Finset.single_le_sum (f := fun n => (PowerSeries.coeff n f).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    simpa using (Int.ofNat_le.mpr h)
  obtain ⟨A, ha, hd, hs, _, ho⟩ := exists_bounded_contact_polynomial f L N H hcount hb
  exact ⟨A, ha, hd, hs, ho⟩

private noncomputable def contactBudget (d : ℕ) (A : ℤ[X][Y]) : ℕ :=
  d * ((Bivariate.swap A).natDegree + A.natDegree)

private lemma contactBudget_mul (d : ℕ) {A B : ℤ[X][Y]} (hA : A ≠ 0) (hB : B ≠ 0) :
    contactBudget d (A * B) = contactBudget d A + contactBudget d B := by
  have ha : Bivariate.swap A ≠ 0 := (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hA
  have hb : Bivariate.swap B ≠ 0 := (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hB
  simp only [contactBudget, map_mul, natDegree_mul hA hB, natDegree_mul ha hb]
  ring

private lemma exists_irreducible_high_contact_factor (f : PowerSeries ℤ) (d : ℕ)
    {A : ℤ[X][Y]} (hA : A ≠ 0) (horder : (contactBudget d A : ℕ∞) < (contactEval f A).order) :
    ∃ P : ℤ[X][Y], Irreducible P ∧ P ∣ A ∧ (contactBudget d P : ℕ∞) < (contactEval f P).order := by
  revert hA horder
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro _ h
    rw [PowerSeries.order_zero_of_isUnit (hu.map (contactEval f))] at h
    exact (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ _) h).elim
  | mul A P hA hP ih =>
    intro _ h
    by_cases hp : (contactBudget d P : ℕ∞) < (contactEval f P).order
    · exact ⟨P, hP, dvd_mul_right _ _, hp⟩
    have ha : (contactBudget d A : ℕ∞) < (contactEval f A).order := by
      by_contra! ha
      rw [contactBudget_mul d hP.ne_zero hA, ENat.natCast_add, map_mul, PowerSeries.order_mul] at h
      exact (not_lt_of_ge (add_le_add (not_lt.mp hp) ha)) h
    obtain ⟨Q, hQ, hQA, hQorder⟩ := ih hA ha
    exact ⟨Q, hQ, hQA.trans (dvd_mul_left _ _), hQorder⟩

/-- Positive excess of the contact order survives passage to an irreducible divisor. -/
theorem exists_irreducible_contact_factor (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {P : ℤ[X][Y]} (hP : P ≠ 0)
    (hsurplus : ((d * ((Bivariate.swap P).natDegree + P.natDegree) : ℕ) : ℕ∞) <
      (contactEval f P).order) :
    ∃ A : ℤ[X][Y], A ∣ P ∧ Irreducible A ∧ 0 < A.natDegree ∧ A.coeff 0 ≠ 0 ∧
      ((d * ((Bivariate.swap A).natDegree + A.natDegree) + 1 : ℕ) : ℕ∞) ≤
        (contactEval f A).order := by
  obtain ⟨A, hA, hdiv, horder⟩ := exists_irreducible_high_contact_factor f d hP hsurplus
  have hm : A.natDegree > 0 := by
    by_contra! hm
    have hm' : A.natDegree = 0 := by omega
    obtain ⟨a, rfl⟩ : ∃ a : ℤ[X], A = C a := ⟨A.coeff 0, eq_C_of_natDegree_eq_zero hm'⟩
    have ha : a ≠ 0 := fun h => hA.ne_zero (by simp [h])
    have ho : (contactEval f (C a)).order ≤ (a.natDegree : ℕ∞) := by
      simp only [contactEval, coe_eval₂RingHom, eval₂_C, coeToPowerSeries.ringHom_apply]
      apply PowerSeries.order_le
      simpa only [Polynomial.coeff_coe, coeff_natDegree] using (leadingCoeff_ne_zero.mpr ha)
    have hda : a.natDegree ≤ contactBudget d (C a) := by
      simpa [contactBudget, Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
        using (Nat.le_mul_of_pos_left a.natDegree hd)
    exact (not_lt_of_ge (ho.trans (ENat.natCast_le_natCast.mpr hda))) horder
  refine ⟨A, hdiv, hA, hm, ?_, ?_⟩
  · intro ha₀
    obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr ha₀
    have hunit : IsUnit Q := (hA.isUnit_or_isUnit hQ).resolve_left not_isUnit_X
    have hz : f.order = 0 := by
      apply le_antisymm ?_ zero_le
      exact PowerSeries.order_le 0 (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hf)
    have hX : contactEval f (X : ℤ[X][Y]) = f := by simp [contactEval]
    have hzero : (contactEval f A).order = 0 := by
      rw [hQ, map_mul, PowerSeries.order_mul, hX, hz,
        PowerSeries.order_zero_of_isUnit (hunit.map (contactEval f)), add_zero]
    exact (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ _) (hzero ▸ horder)).elim
  · simpa only [contactBudget, ENat.natCast_add, Nat.cast_one] using
      (ENat.natCast_add_one_le_iff.mpr horder)

/-- The dimension surplus produces an irreducible factor with contact order
strictly larger than `d` times the sum of its two degrees. -/
theorem exists_irreducible_mahler_auxiliary (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : ℤ[X][Y], Irreducible A ∧ 0 < A.natDegree ∧ A.coeff 0 ≠ 0 ∧
      ((d * ((Bivariate.swap A).natDegree + A.natDegree) + 1 : ℕ) : ℕ∞) ≤
        (contactEval f A).order := by
  let L := 2 * d + 1
  let N := 2 * d * L + 1
  have hN : N < (L + 1) ^ 2 := by dsimp [N, L]; nlinarith
  obtain ⟨P, hP, hdeg, hswap, hord⟩ := exists_high_contact_polynomial f L N hN
  have hbudget : contactBudget d P ≤ N - 1 := by
    unfold contactBudget
    have hsum : (Bivariate.swap P).natDegree + P.natDegree ≤ 2 * L := by omega
    exact (Nat.mul_le_mul_left d hsum).trans (by simp [N]; ring_nf; omega)
  have hsurplus : (contactBudget d P : ℕ∞) < (contactEval f P).order :=
    (ENat.natCast_lt_natCast.mpr (by omega)).trans_le hord
  obtain ⟨A, _, hA⟩ := exists_irreducible_contact_factor f hf hd hP hsurplus
  exact ⟨A, hA⟩

/-- Clear the denominator of `A(X², Y/(1-X))` by multiplying by
`(1-X)^deg_Y A`. -/
noncomputable def mahlerCompanion (A : ℤ[X][Y]) : ℤ[X][Y] :=
  ofFn (A.natDegree + 1) fun j =>
    (A.coeff j).comp (X ^ 2) * (1 - X) ^ (A.natDegree - (j : ℕ))

theorem mahlerCompanion_coeff (A : ℤ[X][Y]) (j : ℕ) :
    (mahlerCompanion A).coeff j = (A.coeff j).comp (X ^ 2) * (1 - X) ^ (A.natDegree - j) := by
  by_cases hj : j < A.natDegree + 1
  · exact ofFn_coeff_eq_val_of_lt _ hj
  · rw [mahlerCompanion, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_comp, zero_mul]

private lemma square_comp_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : P.comp (X ^ 2) ≠ 0 := by
  intro h
  have hc := natDegree_comp (p := P) (q := (X : ℤ[X]) ^ 2)
  rw [h, natDegree_zero, natDegree_X_pow] at hc
  have hp0 : P.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hp0, C_comp] at h
  exact hP ((eq_C_of_natDegree_eq_zero hp0).trans h)

theorem mahlerCompanion_natDegree {A : ℤ[X][Y]} (hA : A ≠ 0) :
    (mahlerCompanion A).natDegree = A.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _)
  · rw [mahlerCompanion_coeff, Nat.sub_self, pow_zero, mul_one, coeff_natDegree]
    exact square_comp_ne_zero (leadingCoeff_ne_zero.mpr hA)

private theorem swap_coeff_coeff (A : ℤ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap A).coeff i).coeff j = (A.coeff j).coeff i := by
  classical
  have hsum : Bivariate.swap A = ∑ k ∈ Finset.range (A.natDegree + 1),
      (A.coeff k).map C * C (X ^ k) := by
    conv_lhs => rw [A.as_sum_range' (A.natDegree + 1) (Nat.lt_succ_self _)]
    simp only [map_sum, Bivariate.swap_monomial]
  rw [hsum]
  simp only [finsetSum_coeff, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j)]

/-- The degree of a coefficient polynomial in `X` is bounded by the degree
of the bivariate polynomial in `X`. -/
theorem mahlerAuxiliary_coeff_natDegree_le (A : ℤ[X][Y]) (j : ℕ) :
    (A.coeff j).natDegree ≤ (Bivariate.swap A).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

theorem mahlerCompanion_coeff_natDegree_le (A : ℤ[X][Y]) (j : ℕ) :
    ((mahlerCompanion A).coeff j).natDegree ≤ 2 * (Bivariate.swap A).natDegree + A.natDegree := by
  rw [mahlerCompanion_coeff]
  apply natDegree_mul_le.trans
  have hc : ((A.coeff j).comp (X ^ 2)).natDegree ≤ 2 * (Bivariate.swap A).natDegree := by
    rw [natDegree_comp, natDegree_X_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (mahlerAuxiliary_coeff_natDegree_le A j)
  have hpow : ((1 - X : ℤ[X]) ^ (A.natDegree - j)).natDegree ≤ A.natDegree := by
    have hd : (1 - X : ℤ[X]).natDegree ≤ 1 := by simpa using natDegree_sub_le (1 : ℤ[X]) X
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hd).trans (by simp))
  exact Nat.add_le_add hc hpow

theorem mahlerCompanion_eval {A : ℤ[X][Y]} (hA : A ≠ 0) {R : Type*} [CommRing R]
    (z u : R) :
    (mahlerCompanion A).eval₂ (eval₂RingHom (Int.castRingHom R) z) ((1 - z) * u) =
      ((1 - z) ^ A.natDegree) * A.eval₂ (eval₂RingHom (Int.castRingHom R) (z ^ 2)) u := by
  rw [eval₂_eq_sum_range, mahlerCompanion_natDegree hA, eval₂_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mahlerCompanion_coeff, map_mul, map_pow, map_sub, map_one, coe_eval₂RingHom, eval₂_X,
    eval₂_comp, eval₂_pow, eval₂_X, mul_pow]
  have hs : (1 - z) ^ (A.natDegree - j) * (1 - z) ^ j = (1 - z) ^ A.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [← hs]
  simp only [coe_eval₂RingHom]
  ring

private theorem rootMultiplicity_one_comp_sq {P : ℤ[X]} (hP : P ≠ 0) :
    rootMultiplicity 1 (P.comp (X ^ 2)) = rootMultiplicity 1 P := by
  obtain ⟨Q, hQ, hnQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 1
  have hQEval : Q.eval 1 ≠ 0 := by
    exact fun h => hnQ (dvd_iff_isRoot.mpr h)
  have hs := congrArg (fun S : ℤ[X] => S.comp (X ^ 2)) hQ
  have hfactor : ((X : ℤ[X]) ^ 2 - C 1) = (X - C 1) * (X + 1) := by
    rw [C.map_one]
    ring
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, hfactor, mul_pow] at hs
  rw [mul_assoc] at hs
  have htail : (((X : ℤ[X]) + 1) ^ P.rootMultiplicity 1 * Q.comp (X ^ 2)).eval 1 ≠ 0 := by
    simp [eval_comp, hQEval, show (2 : ℤ) ≠ 0 by decide]
  rw [hs]
  have htail0 : ((X : ℤ[X]) + 1) ^ P.rootMultiplicity 1 * Q.comp (X ^ 2) ≠ 0 := by
    intro hz
    exact htail (by simp [hz])
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) htail0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero htail, add_zero]

private theorem no_mahler_ratio {a b : ℤ[X]} (ha : a ≠ 0) (hb : b ≠ 0) {m : ℕ}
    (hm : 0 < m) :
    a * b.comp (X ^ 2) ≠ (a.comp (X ^ 2) * (1 - X) ^ m) * b := by
  intro h
  have h1 : (1 - X : ℤ[X]) ≠ 0 := by
    rw [← neg_sub]
    simpa only [neg_ne_zero, C.map_one] using (X_sub_C_ne_zero (1 : ℤ))
  have hmul : rootMultiplicity 1 ((1 - X : ℤ[X]) ^ m) = m := by
    have heq : (1 - X : ℤ[X]) ^ m = C ((-1 : ℤ) ^ m) * (X - C 1) ^ m := by
      rw [map_pow, map_neg, C.map_one, ← neg_pow, neg_sub]
    rw [heq,
      rootMultiplicity_C_mul (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ℤ) ≠ 0))),
      rootMultiplicity_X_sub_C_pow]
  have hc := congrArg (rootMultiplicity (1 : ℤ)) h
  rw [rootMultiplicity_mul (mul_ne_zero ha (square_comp_ne_zero hb)),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (square_comp_ne_zero ha) (pow_ne_zero _ h1)) hb),
    rootMultiplicity_mul (mul_ne_zero (square_comp_ne_zero ha) (pow_ne_zero _ h1)),
    rootMultiplicity_one_comp_sq ha, rootMultiplicity_one_comp_sq hb, hmul] at hc
  omega

/-- An irreducible auxiliary polynomial with a nonzero constant coefficient
has a nonzero Sylvester resultant with its squared-argument companion. -/
theorem mahlerCompanion_resultant_ne_zero {A : ℤ[X][Y]} (hA : Irreducible A)
    (hm : 0 < A.natDegree) (h0 : A.coeff 0 ≠ 0) :
    A.resultant (mahlerCompanion A) A.natDegree A.natDegree ≠ 0 := by
  let K := FractionRing (ℤ[X])
  let ι : ℤ[X] →+* K := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let P := A.map ι
  let Q := (mahlerCompanion A).map ι
  have hdP : P.natDegree = A.natDegree := natDegree_map_eq_of_injective hι _
  have hdQ : Q.natDegree = A.natDegree :=
    (natDegree_map_eq_of_injective hι _).trans (mahlerCompanion_natDegree hA.ne_zero)
  have hP : Irreducible P :=
    ((hA.isPrimitive hm.ne').irreducible_iff_irreducible_map_fraction_map (K := K)).mp hA
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdQ
    omega
  have hndvd : ¬ P ∣ Q := by
    rintro ⟨R, hR⟩
    have hR0 : R ≠ 0 := fun h => hQ (by simp [hR, h])
    have hdeg := natDegree_mul hP.ne_zero hR0
    rw [← hR, hdP, hdQ] at hdeg
    have hconst : R.natDegree = 0 := by omega
    have hcR : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hconst
    have hrel (j : ℕ) : ι ((mahlerCompanion A).coeff j) = ι (A.coeff j) * R.coeff 0 := by
      have h := congrArg (fun T : K[X] => T.coeff j) hR
      rw [hcR] at h
      simpa only [P, Q, coeff_mul_C, coeff_map, coeff_C_zero] using h
    have hc : A.coeff 0 * (mahlerCompanion A).coeff A.natDegree =
        (mahlerCompanion A).coeff 0 * A.coeff A.natDegree := by
      apply hι
      rw [map_mul, map_mul, hrel 0, hrel A.natDegree]
      ring
    rw [mahlerCompanion_coeff A 0, mahlerCompanion_coeff A A.natDegree,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one] at hc
    exact no_mahler_ratio h0 (by simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr hA.ne_zero) hm hc
  have hres := resultant_ne_zero P Q ((hP.coprime_iff_not_dvd).mpr hndvd)
  change P.resultant Q P.natDegree Q.natDegree ≠ 0 at hres
  rw [hdP, hdQ, show P = A.map ι from rfl, show Q = (mahlerCompanion A).map ι from rfl,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

private theorem coeToPowerSeries_eq_eval₂_X :
    (coeToPowerSeries.ringHom : ℤ[X] →+* PowerSeries ℤ) =
      eval₂RingHom (Int.castRingHom (PowerSeries ℤ)) PowerSeries.X := by
  apply Polynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · simp

private theorem expand_contactEval (A : ℤ[X][Y]) (f : PowerSeries ℤ) :
    PowerSeries.expand 2 (by decide) (contactEval f A) =
      A.eval₂ (eval₂RingHom (Int.castRingHom (PowerSeries ℤ)) (PowerSeries.X ^ 2))
        (PowerSeries.expand 2 (by decide) f) := by
  let E := PowerSeries.expand (R := ℤ) 2 (by decide)
  have hcomp : E.toRingHom.comp coeToPowerSeries.ringHom =
      eval₂RingHom (Int.castRingHom (PowerSeries ℤ)) (PowerSeries.X ^ 2) := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [E]
  induction A using Polynomial.induction_on' with
  | add A B hA hB => simp only [map_add, eval₂_add, hA, hB]
  | monomial j a =>
    rw [show contactEval f (monomial j a) = coeToPowerSeries.ringHom a * f ^ j by
      simp [contactEval, eval₂_monomial], map_mul, map_pow, eval₂_monomial, ← hcomp]
    rfl

/-- The functional equation doubles the formal contact of the companion,
and its nonzero resultant rules out infinite contact. -/
theorem mahlerCompanion_contact_order {A : ℤ[X][Y]} (hA : Irreducible A)
    (hm : 0 < A.natDegree) (hA0 : A.coeff 0 ≠ 0) {f : PowerSeries ℤ}
    (hf : f = (1 - PowerSeries.X) * PowerSeries.expand 2 (by decide) f) :
    (contactEval f A).order < ⊤ ∧
      (contactEval f (mahlerCompanion A)).order = 2 • (contactEval f A).order := by
  let E := PowerSeries.expand (R := ℤ) 2 (by decide)
  have hcomp : contactEval f (mahlerCompanion A) =
      (1 - PowerSeries.X) ^ A.natDegree * E (contactEval f A) := by
    rw [show contactEval f (mahlerCompanion A) =
        (mahlerCompanion A).eval₂
          (eval₂RingHom (Int.castRingHom (PowerSeries ℤ)) PowerSeries.X) f by
          rw [← coeToPowerSeries_eq_eval₂_X]; rfl]
    conv_lhs => rw [hf]
    rw [mahlerCompanion_eval hA.ne_zero, ← expand_contactEval]
  have horder : (1 - PowerSeries.X : PowerSeries ℤ).order = 0 := by
    apply le_antisymm ?_ zero_le
    apply PowerSeries.order_le
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  refine ⟨PowerSeries.order_finite_iff_ne_zero.mpr ?_, ?_⟩
  · intro hzero
    have hzero₂ : contactEval f (mahlerCompanion A) = 0 := by simp [hcomp, hzero]
    have hres := mahlerCompanion_resultant_ne_zero hA hm hA0
    obtain ⟨P, Q, _, _, hPQ⟩ := exists_mul_add_mul_eq_C_resultant A (mahlerCompanion A)
      le_rfl (mahlerCompanion_natDegree hA.ne_zero).le (Or.inl hm.ne')
    have he := congrArg (contactEval f) hPQ
    simp only [map_add, map_mul, hzero, hzero₂, zero_mul, add_zero] at he
    have hz : (A.resultant (mahlerCompanion A) A.natDegree A.natDegree : PowerSeries ℤ) = 0 := by
      rw [eq_comm] at he
      simpa [contactEval] using he
    apply hres
    ext n
    simpa only [coeff_coe, map_zero, coeff_zero] using congrArg (PowerSeries.coeff n) hz
  · rw [hcomp, PowerSeries.order_mul, PowerSeries.order_pow, horder, nsmul_zero, zero_add]
    exact PowerSeries.order_expand 2 (by decide) (contactEval f A)

end EffectiveEM.Mahler
