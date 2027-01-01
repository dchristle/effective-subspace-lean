module

public import EffectiveEM.Main.MeasureStatement
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultant reduction for rational exponents

The universal resultant bounds its specialized coefficient heights by a fixed
power of the original height. Its complex root product contains the desired
evaluation and gives a uniform bound for the remaining factors.
-/

public section

namespace EffectiveEM

open scoped Polynomial
open Polynomial
open Mahler

noncomputable section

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

private theorem map_eliminationResultant {R S : Type*} [CommRing R] [CommRing S]
    {d₁ d₂ : ℕ} (φ : R →+* S) (a b : ℕ)
    (c : Fin (d₁ + 1) → Fin (d₂ + 1) → R) :
    (eliminationResultant a b c).map (mapRingHom φ) =
      eliminationResultant a b (fun i j => φ (c i j)) := by
  unfold eliminationResultant
  change mapRingHom (mapRingHom φ) _ = _
  rw [← resultant_map_map _ _ b d₁ (mapRingHom (mapRingHom φ))]
  congr 1
  · simp
  · simp [eliminationInput, Polynomial.map_sum]

private theorem evalIntegerPolynomial_bound {ι : Type*} (p : MvPolynomial ι ℤ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ n : ℕ, ∀ (u : ι → ℤ) (H : ℝ), 1 ≤ H →
      (∀ i, |(u i : ℝ)| ≤ H) → |(MvPolynomial.eval u p : ℝ)| ≤ K * H ^ n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨max 1 |(c : ℝ)|, le_max_left .., 0, ?_⟩
    intro u H _ _
    simp
  | add p q hp hq =>
    obtain ⟨K, hK, k, hp⟩ := hp
    obtain ⟨L, hL, l, hq⟩ := hq
    refine ⟨K + L, by linarith, k + l, ?_⟩
    intro u H hH hu
    simp only [map_add, Int.cast_add]
    calc
      _ ≤ |((MvPolynomial.eval u p : ℤ) : ℝ)| + |((MvPolynomial.eval u q : ℤ) : ℝ)| :=
          abs_add_le _ _
      _ ≤ K * H ^ k + L * H ^ l := add_le_add (hp u H hH hu) (hq u H hH hu)
      _ ≤ K * H ^ (k + l) + L * H ^ (k + l) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by linarith))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by linarith))
      _ = (K + L) * H ^ (k + l) := by rw [add_mul]
  | mul_X p i hp =>
    obtain ⟨K, hK, k, hp⟩ := hp
    refine ⟨K, hK, k + 1, ?_⟩
    intro u H hH hu
    simp only [map_mul, MvPolynomial.eval_X, Int.cast_mul, abs_mul, pow_succ]
    rw [← mul_assoc]
    exact mul_le_mul (hp u H hH hu) (hu i) (abs_nonneg _) (by positivity)

private theorem eval₂_eq_fin_sum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : S) (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    p.eval₂ φ x = ∑ i : Fin (d + 1), φ (p.coeff (i : ℕ)) * x ^ (i : ℕ) := by
  conv_lhs => rw [p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hd)]
  simp only [eval₂_finsetSum, eval₂_monomial]
  exact (Fin.sum_univ_eq_sum_range (fun i => φ (p.coeff i) * x ^ i) (d + 1)).symm

private theorem eliminationCoefficients {d₁ d₂ : ℕ} (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e₁ e₂ : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∃ u : ℕ,
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → ∀ H : ℝ, 1 ≤ H → (∀ i j, |(c i j : ℝ)| ≤ H) →
        ∃ E : Fin (e₁ + 1) → Fin (e₂ + 1) → ℤ,
          (∃ i j, E i j ≠ 0) ∧ (∀ i j, |(E i j : ℝ)| ≤ K * H ^ u) ∧
          ∀ (x y : ℂ), specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) =
            ∑ i : Fin (e₁ + 1), ∑ j : Fin (e₂ + 1), (E i j : ℂ) * x ^ (i : ℕ) * y ^ (j : ℕ) := by
  classical
  let ι := Fin (d₁ + 1) × Fin (d₂ + 1)
  let U : (MvPolynomial ι ℤ)[X][X] :=
    eliminationResultant a b (fun i j => MvPolynomial.X (i, j))
  let e₁ := U.natDegree
  let e₂ := ∑ i : Fin (e₁ + 1), (U.coeff (i : ℕ)).natDegree
  let η := Fin (e₁ + 1) × Fin (e₂ + 1)
  have hU (i : Fin (e₁ + 1)) : (U.coeff (i : ℕ)).natDegree ≤ e₂ :=
    Finset.single_le_sum (f := fun i : Fin (e₁ + 1) => (U.coeff (i : ℕ)).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let F : η → MvPolynomial ι ℤ := fun ij => (U.coeff (ij.1 : ℕ)).coeff (ij.2 : ℕ)
  choose K hK n hF using fun ij => evalIntegerPolynomial_bound (F ij)
  let K₀ : ℝ := 1 + ∑ ij : η, K ij
  let n₀ : ℕ := ∑ ij : η, n ij
  have hK₀ : 1 ≤ K₀ := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun ij _ => zero_le_one.trans (hK ij))
  refine ⟨e₁, e₂, K₀, hK₀, n₀, ?_⟩
  intro c hc H hH hcoeff
  let φ := MvPolynomial.eval (fun ij : ι => c ij.1 ij.2)
  let E : Fin (e₁ + 1) → Fin (e₂ + 1) → ℤ := fun i j => φ (F (i, j))
  have hUmap : U.map (mapRingHom φ) = eliminationResultant a b c := by
    rw [map_eliminationResultant]
    congr 1
    funext i j
    exact MvPolynomial.eval_X _
  have heval (x y : ℂ) :
      specializeXY (Int.castRingHom ℂ) x y (eliminationResultant a b c) =
        ∑ i : Fin (e₁ + 1), ∑ j : Fin (e₂ + 1), (E i j : ℂ) * x ^ (i : ℕ) * y ^ (j : ℕ) := by
    rw [← hUmap]
    unfold specializeXY
    change eval₂ (eval₂RingHom (Int.castRingHom ℂ) y) x (U.map (mapRingHom φ)) = _
    rw [eval₂_map, eval₂_eq_fin_sum _ _ _ (Nat.le_refl e₁)]
    apply Finset.sum_congr rfl
    intro i _
    change eval₂ (Int.castRingHom ℂ) y ((U.coeff (i : ℕ)).map φ) * x ^ (i : ℕ) = _
    rw [eval₂_map, eval₂_eq_fin_sum _ _ _ (hU i), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (((E i j : ℤ) : ℂ) * y ^ (j : ℕ)) * x ^ (i : ℕ) = _
    ring
  refine ⟨E, ?_, ?_, heval⟩
  · obtain ⟨x, y, hxy⟩ := exists_specializeResultant_ne_zero ha hb hc
    by_contra! hE
    exact hxy (by simp [heval, hE])
  · intro i j
    have hKn : K (i, j) ≤ K₀ := by
      refine le_trans (Finset.single_le_sum ?_ (Finset.mem_univ (i, j))) ?_
      · exact fun ij _ => zero_le_one.trans (hK ij)
      · exact le_add_of_nonneg_left zero_le_one
    have hn : n (i, j) ≤ n₀ :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
    exact (hF (i, j) _ H hH (fun ij => hcoeff ij.1 ij.2)).trans
      (mul_le_mul hKn (pow_le_pow_right₀ hH hn) (by positivity) (by positivity))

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

private theorem hasPolynomialMeasure_of_positive_power
    (hmain : ∀ d₁ d₂, HasPolynomialMeasure (Real.exp 1) d₁ d₂)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) {z : ℝ} (hz : z ^ b = (Real.exp 1) ^ a)
    (d₁ d₂ : ℕ) : HasPolynomialMeasure z d₁ d₂ := by
  obtain ⟨e₁, e₂, K, hK, u, hE⟩ := eliminationCoefficients (d₁ := d₁) (d₂ := d₂) a b ha hb
  obtain ⟨C, hC, κ, hκ, hM⟩ := hmain e₁ e₂
  let R := max 1 |z|
  let L : ℝ := (d₁ + 1) * (d₂ + 1) * R ^ d₁ * 2 ^ d₂
  have hR : 1 ≤ R := le_max_left ..
  have hL : 1 ≤ L := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d₁])
          (by linarith [Nat.cast_nonneg (α := ℝ) d₂]))
        (one_le_pow₀ hR))
      (one_le_pow₀ (by norm_num))
  let N := (u + 1) * κ + (b - 1)
  have hN : 1 ≤ N := by
    have h : κ ≤ (u + 1) * κ := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right κ (Nat.succ_le_succ (Nat.zero_le u))
    exact hκ.trans (h.trans (Nat.le_add_right ..))
  let C' := C * K * L
  have hC' : 1 ≤ C' := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hK) hL
  refine ⟨C', hC', N, hN, ?_⟩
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
  obtain ⟨E, hEn, hEh, hEval⟩ := hE c hcn H hH hch
  have hheight : 1 ≤ K * H ^ u := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hH)
  have hlow := hM B hB (K * H ^ u) hheight E hEn hEh
  change A ^ (-(κ : ℤ)) ≤ |bivariateEval E (Real.exp 1) y| at hlow
  have hupper := eliminationValueBound hb hz hR (by norm_num : 1 ≤ (2 : ℝ))
    (le_max_right 1 |z|) (thueMorseValue_abs_le_two hB) hH c hch
  have hcoe : ((bivariateEval E (Real.exp 1) y : ℝ) : ℂ) =
      ∑ i : Fin (e₁ + 1), ∑ j : Fin (e₂ + 1),
        (E i j : ℂ) * (Real.exp 1 : ℂ) ^ (i : ℕ) * (y : ℂ) ^ (j : ℕ) := by
    simp only [bivariateEval, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_pow]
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

private theorem hasPolynomialMeasure_inv {d₁ d₂ : ℕ} {z : ℝ} (hz : z ≠ 0)
    (h : HasPolynomialMeasure z d₁ d₂) : HasPolynomialMeasure z⁻¹ d₁ d₂ := by
  obtain ⟨C, hC, κ, hκ, hM⟩ := h
  let L : ℝ := max 1 (|z| ^ d₁)
  have hL : 1 ≤ L := le_max_left ..
  refine ⟨C * L, one_le_mul_of_one_le_of_one_le hC hL, κ + 1, by omega, ?_⟩
  intro B hB H hH c hc hcoeff
  let y := tmSeries thueMorseBit (1 / (B : ℝ))
  let c' : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ := fun i j => c i.rev j
  let A : ℝ := C * (B : ℝ) * H
  let T : ℝ := (C * L) * (B : ℝ) * H
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hB') hH
  have hT : T = A * L := by dsimp [T, A]; ring
  have hAT : A ≤ T := by rw [hT]; exact le_mul_of_one_le_right (by positivity) hL
  have hLT : L ≤ T := by rw [hT]; exact le_mul_of_one_le_left (by positivity) hA
  have hcn : ∃ i j, c' i j ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hc
    exact ⟨i.rev, j, by simpa [c'] using hij⟩
  have hlow := hM B hB H hH c' hcn (fun i j => hcoeff i.rev j)
  change A ^ (-(κ : ℤ)) ≤ |bivariateEval c' z y| at hlow
  rw [reverse_first_variable c hz, abs_mul, abs_pow, zpow_neg, zpow_natCast, ← one_div] at hlow
  have hprod : 1 ≤ A ^ κ * |z| ^ d₁ * |bivariateEval c z⁻¹ y| := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (div_le_iff₀ (by positivity : 0 < A ^ κ)).mp hlow
  have hbound : A ^ κ * |z| ^ d₁ ≤ T ^ (κ + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hAT _)
      ((le_max_right 1 (|z| ^ d₁)).trans hLT) (by positivity) (by positivity)
  change T ^ (-((κ + 1 : ℕ) : ℤ)) ≤ |bivariateEval c z⁻¹ y|
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact (div_le_iff₀ (by positivity : 0 < T ^ (κ + 1))).2
    (by simpa only [mul_comm] using hprod.trans (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)))

/-- The fixed-degree measure at `e` transfers to every nonzero rational power of `e`. -/
theorem hasPolynomialMeasure_exp_rat
    (hmain : ∀ d₁ d₂, HasPolynomialMeasure (Real.exp 1) d₁ d₂)
    (r : ℚ) (hr : r ≠ 0) (d₁ d₂ : ℕ) :
    HasPolynomialMeasure (Real.exp (r : ℝ)) d₁ d₂ := by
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
  have hz := hasPolynomialMeasure_of_positive_power hmain ha hb hpow d₁ d₂
  have hrabs : |(r : ℝ)| = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den), Nat.cast_natAbs,
      Int.cast_abs]
  by_cases hsign : 0 ≤ (r : ℝ)
  · have hzeq : Real.exp (r : ℝ) = z := by rw [← abs_of_nonneg hsign, hrabs]
    rwa [hzeq]
  · have hzeq : Real.exp (r : ℝ) = z⁻¹ := by
      have h := hrabs
      rw [abs_of_neg (lt_of_not_ge hsign)] at h
      rw [show (r : ℝ) = -((a : ℝ) / (b : ℝ)) by linarith, Real.exp_neg]
    rw [hzeq]
    exact hasPolynomialMeasure_inv (Real.exp_ne_zero _) hz

end

end EffectiveEM
