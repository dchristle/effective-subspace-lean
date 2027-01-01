import EffectiveEM.Subspace.PolynomialMatrixLift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Exact integral reduction in a fixed quotient basis -/

open scoped BigOperators Matrix Polynomial

namespace EffectiveEM.Descent

open EffectiveEM.Subspace Matrix Module Polynomial

/-- Every finite array of rational coefficients has a common positive integral denominator. -/
theorem common_integral_denominator {γ : Type*} [Fintype γ] (a : γ → ℚ) :
    ∃ (J : ℤ) (u : γ → ℤ), 0 < J ∧ ∀ i, (u i : ℚ) = (J : ℚ) * a i := by
  classical
  let J : ℕ := ∏ i, (a i).den
  have hJ : 0 < J := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hd (i : γ) : ∃ u : ℤ, (u : ℚ) = (J : ℚ) * a i := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun t => (a t).den) (Finset.mem_univ i)
    refine ⟨(k : ℤ) * (a i).num, ?_⟩
    rw [show J = (a i).den * k from hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose u hu using hd
  exact ⟨J, u, Int.natCast_pos.mpr hJ, by exact_mod_cast hu⟩

/-- The coefficient reductions of finitely many vectors can be scaled to
integral coordinates in a basis of their quotient span. -/
theorem fixed_integral_reduction {E β γ : Type*} [AddCommGroup E] [Module ℚ E]
    [Fintype β] [Fintype γ] (I : Submodule ℚ E) (basis : β → E)
    (hind : LinearIndependent ℚ (fun t => I.mkQ (basis t))) (v : γ → E)
    (hspan : ∀ i, I.mkQ (v i) ∈ Submodule.span ℚ (Set.range fun t => I.mkQ (basis t))) :
    ∃ (J : ℤ) (C : γ → β → ℤ), 0 < J ∧
      ∀ i, ∑ t, (C i t : ℚ) • I.mkQ (basis t) = (J : ℚ) • I.mkQ (v i) := by
  classical
  let coord (i : γ) (t : β) : ℚ := (Basis.span hind).repr ⟨I.mkQ (v i), hspan i⟩ t
  obtain ⟨J, C, hJ, hC⟩ := common_integral_denominator (fun it : γ × β => coord it.1 it.2)
  refine ⟨J, fun i t => C (i, t), hJ, fun i => ?_⟩
  have hrepr := congrArg Subtype.val ((Basis.span hind).sum_repr ⟨I.mkQ (v i), hspan i⟩)
  have hcoord : ∑ t, coord i t • I.mkQ (basis t) = I.mkQ (v i) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Basis.span_apply] using hrepr
  simp_rw [hC]
  rw [← hcoord, Finset.smul_sum]
  simp_rw [smul_smul]

/-- If the coefficients below `r` vanish on a designated block, that block
can be divided by `X^r`, and the old `r`th coefficients become its constant
matrix. -/
theorem fixed_designated_block {σ : Type*} [DecidableEq σ]
    (B : Matrix σ σ ℤ[X]) (r : ℕ) (J : ℤ)
    (hzero : ∀ i j d, d < r → (B i j).coeff d = 0)
    (hlead : ∀ i j, (B i j).coeff r = if i = j then J else 0) :
    ∃ K : Matrix σ σ ℤ[X], B = (X : ℤ[X]) ^ r • K ∧
      K.map (Polynomial.evalRingHom 0) = J • 1 := by
  classical
  have hdvd (i j : σ) : (X : ℤ[X]) ^ r ∣ B i j := X_pow_dvd_iff.mpr (hzero i j)
  choose K hK using hdvd
  refine ⟨K, Matrix.ext hK, ?_⟩
  ext i j
  have he := congrArg (fun p : ℤ[X] => p.coeff r) (hK i j)
  rw [hlead] at he
  have hcoeff : (X ^ r * K i j).coeff r = (K i j).coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul (K i j) r 0
  rw [hcoeff] at he
  change Polynomial.eval 0 (K i j) = _
  simpa [← coeff_zero_eq_eval_zero, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    using he.symm

/-- Coefficientwise equalities modulo `I` give exact real equalities under
every specialization that vanishes on `I`. -/
theorem specialize_reduced_coefficients {E β γ : Type*} [AddCommGroup E] [Module ℚ E]
    [Fintype β] (I : Submodule ℚ E) (basis : β → E) (v : γ → E) (J : ℤ) (C : γ → β → ℤ)
    (hC : ∀ i, ∑ t, (C i t : ℚ) • I.mkQ (basis t) = (J : ℚ) • I.mkQ (v i))
    (ev : E →ₗ[ℚ] ℝ) (he : I ≤ ev.ker) (i : γ) :
    ∑ t, (C i t : ℝ) * ev (basis t) = (J : ℝ) * ev (v i) := by
  have h := congrArg (I.liftQ ev he) (hC i)
  simpa only [map_sum, map_smul, Submodule.liftQ_apply, Submodule.mkQ_apply,
    Rat.smul_def, Rat.cast_intCast] using h

theorem coeff_boundedPolynomial {d : ℕ} (p : Fin (d + 1) → ℤ) (k : Fin (d + 1)) :
    (boundedPolynomial p).coeff k = p k := by
  classical
  simp only [boundedPolynomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_monomial, show (j : ℕ) ≠ (k : ℕ) from fun h => hj (Fin.ext h)]
  · simp

theorem evalAtE_boundedPolynomial {d : ℕ} (p : Fin (d + 1) → ℤ) :
    evalAtE (boundedPolynomial p) = ∑ k : Fin (d + 1), (p k : ℝ) * Real.exp 1 ^ (k : ℕ) := by
  simp only [boundedPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [evalAtE, Polynomial.eval₂_monomial]

private theorem equal_quotient_coordinates {F β : Type*} [AddCommGroup F] [Module ℚ F]
    [Fintype β] {basis : β → F} (hind : LinearIndependent ℚ basis) {a b : β → ℚ}
    (h : ∑ t, a t • basis t = ∑ t, b t • basis t) : ∀ t, a t = b t := by
  have hzero : ∑ t, (a t - b t) • basis t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact fun t => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hind) _ hzero t)

/-- The designated block of the reduced matrix keeps the leading identity
of the template on the nested subset of its basis. -/
theorem reduced_designated_block {E ι σ α β : Type*} [AddCommGroup E] [Module ℚ E]
    [Fintype β] [DecidableEq σ] [DecidableEq α] {ℓ : ℕ}
    (I : Submodule ℚ E) (basis : β → E) (hind : LinearIndependent ℚ (fun t => I.mkQ (basis t)))
    (v : (σ × α) × ι × Fin (ℓ + 1) → E) (J : ℤ) (C : (σ × α) × ι × Fin (ℓ + 1) → β → ℤ)
    (hC : ∀ i, ∑ t, (C i t : ℚ) • I.mkQ (basis t) = (J : ℚ) • I.mkQ (v i))
    (free : σ ↪ ι) (nest : α ↪ β) (r : Fin (ℓ + 1))
    (hzero : ∀ (i : σ × α) k (d : Fin (ℓ + 1)), d < r → v (i, free k, d) = 0)
    (hlead : ∀ (i : σ × α) k, v (i, free k, r) = if i.1 = k then basis (nest i.2) else 0) :
    let R : Matrix (σ × α) (ι × β) ℤ[X] := Matrix.of fun i at' => boundedPolynomial fun d =>
      C (i, at'.1, d) at'.2
    ∃ K : Matrix (σ × α) (σ × α) ℤ[X],
      R.submatrix id (free.prodMap nest) = (X : ℤ[X]) ^ (r : ℕ) • K ∧
      K.map (Polynomial.evalRingHom 0) = J • 1 := by
  classical
  intro R
  apply fixed_designated_block
  · intro i k d hd
    let d' : Fin (ℓ + 1) := ⟨d, hd.trans r.isLt⟩
    have hdt : d' < r := hd
    change (boundedPolynomial (fun m => C (i, free k.1, m) (nest k.2))).coeff d' = 0
    rw [coeff_boundedPolynomial]
    have hc : ∑ t, (C (i, free k.1, d') t : ℚ) • I.mkQ (basis t) =
        ∑ t, (0 : ℚ) • I.mkQ (basis t) := by rw [hC, hzero _ _ _ hdt]; simp
    exact_mod_cast (equal_quotient_coordinates hind hc (nest k.2))
  · intro i k
    change (boundedPolynomial (fun m => C (i, free k.1, m) (nest k.2))).coeff r = _
    rw [coeff_boundedPolynomial]
    by_cases hik : i.1 = k.1
    · let b (t : β) : ℚ := if t = nest i.2 then J else 0
      have hc : ∑ t, (C (i, free k.1, r) t : ℚ) • I.mkQ (basis t) =
          ∑ t, b t • I.mkQ (basis t) := by
        rw [hC, hlead, ite_eq_left hik]
        simp [b, ite_smul]
      have hval := equal_quotient_coordinates hind hc (nest k.2)
      by_cases h₂ : i.2 = k.2
      · have h : i = k := Prod.ext hik h₂
        simp [h₂, b] at hval
        rw [ite_eq_left h]
        exact_mod_cast hval
      · have h : i ≠ k := fun h => h₂ (congrArg Prod.snd h)
        have hn : nest k.2 ≠ nest i.2 := fun hn => h₂ (nest.injective hn).symm
        simp [b, hn] at hval
        rw [ite_eq_right h]
        exact_mod_cast hval
    · have h : i ≠ k := fun h => hik (congrArg Prod.fst h)
      have hc : ∑ t, (C (i, free k.1, r) t : ℚ) • I.mkQ (basis t) =
          ∑ t, (0 : ℚ) • I.mkQ (basis t) := by rw [hC, hlead, ite_eq_right hik]; simp
      rw [ite_eq_right h]
      exact_mod_cast (equal_quotient_coordinates hind hc (nest k.2))

/-- Evaluating the reduced polynomial rows commutes with contracting the
specialized basis vector. -/
theorem specialize_reduced_rows {E ι β σ : Type*} [AddCommGroup E] [Module ℚ E]
    [Fintype ι] [Fintype β] {ℓ : ℕ} (I : Submodule ℚ E) (basis : β → E)
    (v : σ × ι × Fin (ℓ + 1) → E) (J : ℤ) (C : σ × ι × Fin (ℓ + 1) → β → ℤ)
    (hC : ∀ i, ∑ t, (C i t : ℚ) • I.mkQ (basis t) = (J : ℚ) • I.mkQ (v i))
    (ev : E →ₗ[ℚ] ℝ) (he : I ≤ ev.ker) (x : ι → ℤ) (μ : β → ℤ) (g : ℝ)
    (hμ : ∀ t, (μ t : ℝ) = g * ev (basis t)) (i : σ) :
    let R : Matrix σ (ι × β) ℤ[X] := Matrix.of fun i at' => boundedPolynomial fun d =>
      C (i, at'.1, d) at'.2
    ((R.map evalAtE) *ᵥ fun at' => ((x at'.1 * μ at'.2 : ℤ) : ℝ)) i =
      ∑ a, (x a : ℝ) * (g * J * ∑ d : Fin (ℓ + 1), ev (v (i, a, d)) * Real.exp 1 ^ (d : ℕ)) := by
  intro R
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_prod_type,
    R, Matrix.of_apply, evalAtE_boundedPolynomial, Int.cast_mul, hμ]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  calc
    (∑ t, (C (i, a, d) t : ℝ) * Real.exp 1 ^ (d : ℕ) * ((x a : ℝ) * (g * ev (basis t)))) =
        ((x a : ℝ) * (g * Real.exp 1 ^ (d : ℕ))) * ∑ t, (C (i, a, d) t : ℝ) * ev (basis t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [specialize_reduced_coefficients I basis v J C hC ev he]; ring

end EffectiveEM.Descent
