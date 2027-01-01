import EffectiveEM.Descent.FixedMatrixGrading
import EffectiveEM.Subspace.PolynomialMatrixLift

/-! # The universal coefficient template and its evaluation -/

open scoped BigOperators Matrix Polynomial

namespace EffectiveEM.Descent

open EffectiveEM.Subspace Matrix Polynomial

abbrev TemplateVariable (σ ι : Type*) (ℓ : ℕ) := σ × ι × Fin (ℓ + 1)

/-- On the designated block, coefficients below the leading degree are zero
and those at the leading degree form an identity. Every other coefficient
is represented by a parameter. -/
noncomputable def fixedTemplateCoefficient {σ ι : Type*} {ℓ : ℕ}
    (free : σ ↪ ι) (r : Fin (ℓ + 1)) (i : σ) (a : ι) (d : Fin (ℓ + 1)) :
    MvPolynomial (TemplateVariable σ ι ℓ) ℚ := by
  classical
  exact if a ∈ Set.range free ∧ d ≤ r then
    if a = free i ∧ d = r then 1 else 0 else MvPolynomial.X (i, a, d)

theorem fixed_template_degree_le {σ ι : Type*} {ℓ : ℕ} (free : σ ↪ ι) (r : Fin (ℓ + 1))
    (i : σ) (a : ι) (d : Fin (ℓ + 1)) :
    (fixedTemplateCoefficient free r i a d).totalDegree ≤ 1 := by
  classical
  unfold fixedTemplateCoefficient
  split
  · split <;> simp
  · simp

theorem fixed_template_designated_before {σ ι : Type*} {ℓ : ℕ}
    (free : σ ↪ ι) (r : Fin (ℓ + 1)) (i k : σ) (d : Fin (ℓ + 1)) (hd : d < r) :
    fixedTemplateCoefficient free r i (free k) d = 0 := by
  classical
  simp [fixedTemplateCoefficient, hd.le, hd.ne]

theorem fixed_template_designated_lead {σ ι : Type*} [DecidableEq σ] {ℓ : ℕ}
    (free : σ ↪ ι) (r : Fin (ℓ + 1)) (i k : σ) :
    fixedTemplateCoefficient free r i (free k) r = if i = k then 1 else 0 := by
  classical
  simp [fixedTemplateCoefficient, eq_comm]

/-- The coordinate parameters of a matrix normalized by its fixed leading
coefficient in the designated block. -/
noncomputable def fixedTemplatePoint {σ ι : Type*} {ℓ : ℕ}
    (V : Matrix σ ι ℤ[X]) (c : ℤ) (iad : TemplateVariable σ ι ℓ) : ℝ :=
  ((V iad.1 iad.2.1).coeff iad.2.2 : ℝ) / c

theorem fixed_template_specialize {σ ι : Type*} [DecidableEq σ] {ℓ : ℕ}
    (free : σ ↪ ι) (r : Fin (ℓ + 1)) (V : Matrix σ ι ℤ[X]) {c : ℤ} (hc : c ≠ 0)
    (hzero : ∀ i k (d : Fin (ℓ + 1)), d < r → (V i (free k)).coeff d = 0)
    (hlead : ∀ i k, (V i (free k)).coeff r = if i = k then c else 0)
    (i : σ) (a : ι) (d : Fin (ℓ + 1)) :
    MvPolynomial.aeval (fixedTemplatePoint V c) (fixedTemplateCoefficient free r i a d) =
      fixedTemplatePoint V c (i, a, d) := by
  classical
  unfold fixedTemplateCoefficient
  split
  · rename_i hh
    obtain ⟨⟨k, rfl⟩, hd⟩ := hh
    rcases hd.eq_or_lt with h | h
    · subst d
      simp only [fixedTemplatePoint, hlead]
      by_cases hik : i = k
      · subst k
        simp [show (c : ℝ) ≠ 0 by exact_mod_cast hc]
      · have hki : free k ≠ free i := fun h => hik (free.injective h).symm
        simp [hki, hik]
    · simp [h.ne, fixedTemplatePoint, hzero _ _ _ h]
  · simp

/-- Evaluation at the normalized template parameters, restricted to the
finite-dimensional space used in the descent. -/
noncomputable def descentEvaluation {μ : Type*} {L : ℕ} (z : μ → ℝ) :
    DescentSpace μ L →ₗ[ℚ] ℝ := (MvPolynomial.aeval z).toLinearMap.comp (DescentSpace μ L).subtype

theorem descent_evaluation_apply {μ : Type*} {L : ℕ} (z : μ → ℝ) (p : DescentSpace μ L) :
    descentEvaluation z p = MvPolynomial.aeval z p.val := rfl

theorem descent_evaluation_monomial {μ : Type*} [Fintype μ] {L : ℕ} (z : μ → ℝ)
    (β : DescentMonomial μ L) : descentEvaluation z (descentMonomial β) = ∏ k, z k ^ β.val k := by
  classical
  rw [descent_evaluation_apply]
  simp only [descentMonomial, MvPolynomial.aeval_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end EffectiveEM.Descent
