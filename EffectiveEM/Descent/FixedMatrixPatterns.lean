module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

public section

namespace EffectiveEM.Descent

open scoped BigOperators Matrix Polynomial
open Polynomial Matrix

/-- The first nonzero coefficient of the designated minor normalizes its free block. -/
theorem fixed_pattern_normalize {σ ι : Type*} [DecidableEq σ] [Nonempty σ] {ℓ : ℕ}
    (free : σ ↪ ι) (V : Matrix σ ι ℤ[X]) (Δ : ℤ[X]) (hΔ : Δ ≠ 0)
    (hfree : V.submatrix id free = Δ • 1)
    (hdeg : ∀ i j, (V i j).natDegree ≤ ℓ) {T : ℝ}
    (hheight : ∀ i j k, |((V i j).coeff k : ℝ)| ≤ T) :
    ∃ (r : Fin (ℓ + 1)) (c : ℤ),
      c = Δ.coeff r ∧ c ≠ 0 ∧ (∀ k < (r : ℕ), Δ.coeff k = 0) ∧ |(c : ℝ)| ≤ T ∧
      (∀ k, |(Δ.coeff k : ℝ)| ≤ T) := by
  let i : σ := Classical.choice ‹Nonempty σ›
  have hdiag : V i (free i) = Δ := by
    have h := congrArg (fun M : Matrix σ σ ℤ[X] => M i i) hfree
    simpa using h
  have hd : Δ.natDegree ≤ ℓ := hdiag ▸ hdeg i (free i)
  have ht := Δ.natTrailingDegree_le_natDegree.trans hd
  let r : Fin (ℓ + 1) := ⟨Δ.natTrailingDegree, Nat.lt_succ_of_le ht⟩
  have hh (k : ℕ) : |(Δ.coeff k : ℝ)| ≤ T := hdiag ▸ hheight i (free i) k
  exact ⟨r, Δ.coeff r, rfl, coeff_natTrailingDegree_ne_zero.mpr hΔ,
    fun _ hk => coeff_eq_zero_of_lt_natTrailingDegree hk, hh r, hh⟩

/-- A finite family of patterns with monotone thresholds has a common threshold. -/
theorem uniform_fixed_pattern_threshold {Pattern : Type*} [Fintype Pattern]
    {Input : Pattern → Type*} (Valid : (p : Pattern) → Input p → ℕ → Prop)
    (mono : ∀ p x a b, a ≤ b → Valid p x b → Valid p x a)
    (hfixed : ∀ p, ∃ A : ℕ, 1 ≤ A ∧ ∀ x, ¬ Valid p x A) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ p x, ¬ Valid p x A := by
  classical
  choose A hA hvalid using hfixed
  refine ⟨1 + ∑ p, A p, Nat.le_add_right .., ?_⟩
  intro p x h
  have hp : A p ≤ 1 + ∑ q, A q :=
    (Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (Nat.le_add_left ..)
  exact hvalid p x (mono p x (A p) _ hp h)

end EffectiveEM.Descent
