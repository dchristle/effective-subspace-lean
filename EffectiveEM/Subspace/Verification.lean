import EffectiveEM.Subspace.EffectiveBox

namespace EffectiveEM.Subspace.TwoCoordinateWitness

open Finset Module
open _root_.EffectiveEM.Subspace.Differential

/-- The absolute values of the eigenvalues and the two row weights. -/
def a (i : Fin 2) : ℕ := i.val

/-- The integral coordinate rows. -/
def f : Fin 2 → Fin 2 → ℤ := integralCoordinateColumn

/-- The slopes of the two coordinate axes are respectively zero and one. -/
def weights (j : Fin 2) : ℕ := j.val

def forms (j : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := rowForm fun i ↦ (f j i : ℚ)

/-- The zero-weight coordinate axis. -/
def axis : Submodule ℚ (Fin 2 → ℚ) := LinearMap.ker (LinearMap.proj 1)

/-- The nonzero integral form measuring the coordinate of weight one. -/
def y : Fin 2 → ℤ := f 1

@[simp] theorem forms_apply (j : Fin 2) (v : Fin 2 → ℚ) : forms j v = v j := by
  rw [forms, rowForm_apply]
  rw [sum_eq_single j]
  · simp [f, integralCoordinateColumn]
  · intro i _ hi
    simp [f, integralCoordinateColumn, hi.symm]
  · simp

theorem forms_span : Submodule.span ℚ (Set.range forms) = ⊤ := by
  have he : forms = ⇑((Pi.basisFun ℚ (Fin 2)).dualBasis) := by
    funext j
    ext v
    simp
  rw [he, Module.Basis.span_eq]

theorem diagonal_bound (i : Fin 2) : a i ≤ 1 := Nat.le_of_lt_succ i.isLt

theorem weight_bound (j : Fin 2) : weights j ≤ 3 :=
  (Nat.le_of_lt_succ j.isLt).trans (by decide)

theorem row_bound (j : Fin 2) : ∑ i, |f j i| ≤ (1 : ℤ) := by
  rw [sum_eq_single j]
  · simp [f, integralCoordinateColumn]
  · intro i _ hi
    simp [f, integralCoordinateColumn, hi.symm]
  · simp

theorem axis_ne_bot : axis ≠ ⊥ := by
  intro h
  let e : Fin 2 → ℚ := Pi.single 0 1
  have he : e ∈ axis := by simp [axis, e]
  rw [h, Submodule.mem_bot] at he
  have hz := congrFun he 0
  simp [e] at hz

theorem axis_stable : Stable (diagonal a) axis := by
  intro v hv
  have hv' : v 1 = 0 := hv
  change -(a 1 : ℚ) * v 1 = 0
  simp [hv']

private theorem axis_le_filtrationKernel (k : ℕ) : axis ≤ filtrationKernel forms weights (k + 1) := by
  intro v hv
  rw [filtrationKernel, Submodule.mem_iInf]
  intro j
  have hv' : v 1 = 0 := hv
  have hj : j.val ≠ 0 := by
    intro he
    have hh := j.property
    simp [weights, he] at hh
  have hj₁ : j.val = 1 := (show ∀ l : Fin 2, l ≠ 0 → l = 1 by decide) _ hj
  rw [LinearMap.mem_ker, forms_apply, hj₁]
  exact hv'

theorem axis_cost : filtrationCost forms weights 3 axis = 0 := by
  unfold filtrationCost
  refine sum_eq_zero fun k _ ↦ ?_
  rw [inf_eq_left.mpr (axis_le_filtrationKernel k), Nat.sub_self]

theorem axis_strict_cost : filtrationCost forms weights 3 axis < 1 * finrank ℚ axis := by
  rw [axis_cost, one_mul]
  exact Nat.pos_of_ne_zero (fun he ↦ axis_ne_bot (Submodule.finrank_eq_zero.mp he))

private theorem filtrationKernel_one_eq_axis : filtrationKernel forms weights 1 = axis := by
  refine le_antisymm ?_ (axis_le_filtrationKernel 0)
  intro v hv
  rw [filtrationKernel, Submodule.mem_iInf] at hv
  have he := hv ⟨1, by decide⟩
  simpa [axis] using he

theorem cost_zero_iff_le_axis (W : Submodule ℚ (Fin 2 → ℚ)) :
    filtrationCost forms weights 3 W = 0 ↔ W ≤ axis := by
  constructor
  · intro hz
    have hfirst : finrank ℚ W - finrank ℚ (W ⊓ axis : Submodule ℚ (Fin 2 → ℚ)) ≤
        filtrationCost forms weights 3 W := by
      rw [← filtrationKernel_one_eq_axis]
      exact single_le_sum
        (f := fun k : ℕ ↦ finrank ℚ W -
          finrank ℚ (W ⊓ filtrationKernel forms weights (k + 1) : Submodule ℚ (Fin 2 → ℚ)))
        (fun _ _ ↦ Nat.zero_le _) (show (0 : ℕ) ∈ range 3 by decide)
    rw [hz] at hfirst
    have hfin : finrank ℚ W ≤ finrank ℚ (W ⊓ axis : Submodule ℚ (Fin 2 → ℚ)) := by omega
    have he := Submodule.eq_of_le_of_finrank_le (inf_le_left : W ⊓ axis ≤ W) hfin
    exact he ▸ (inf_le_right : W ⊓ axis ≤ axis)
  · intro hW
    unfold filtrationCost
    refine sum_eq_zero fun k _ ↦ ?_
    rw [inf_eq_left.mpr (hW.trans (axis_le_filtrationKernel k)), Nat.sub_self]

theorem y_ne_zero : y ≠ 0 := by
  intro h
  have he := congrFun h 1
  norm_num [y, f, integralCoordinateColumn] at he

theorem y_annihilates_axis (v : Fin 2 → ℚ) (hv : v ∈ axis) :
    rowForm (fun i ↦ (y i : ℚ)) v = 0 := by
  change forms 1 v = 0
  rw [forms_apply]
  exact hv

/-- The nonzero row has the required exponential representation at every scale. -/
theorem y_inDiscreteBox (R t : ℕ) : InDiscreteBox a f weights 1 R t 3 y := by
  let z : Fin 2 → ℝ := fun j ↦ if j = 1 then Real.exp 1 else 0
  refine ⟨z, ?_, ?_⟩
  · intro v
    simp [z, y, a, f, integralCoordinateColumn, ← mul_assoc,
      ← Real.exp_add]
  · intro j
    by_cases hj : j = 1
    · subst j
      have hz : z 1 = Real.exp 1 := by simp [z]
      have hb : weights (1 : Fin 2) = 1 := by decide
      simp only [hz, hb, mul_one, abs_of_pos (Real.exp_pos 1)]
      rw [mul_comm ((t : ℝ) ^ (R * t))]
      exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
    · have hj₀ : j = 0 := (show ∀ l : Fin 2, l ≠ 1 → l = 0 by decide) _ hj
      subst j
      norm_num [z, weights]

/-- The full theorem applies to a box with a nonzero integral row and two distinct eigenvalues. -/
theorem effective_box_nonvacuous :
    ∃ U : Submodule ℚ (Fin 2 → ℚ), U ≠ ⊥ ∧
      ∀ v ∈ U, rowForm (fun i => (y i : ℚ)) v = 0 := by
  obtain ⟨U, _, hU, _, _, _, _, _, hbox⟩ := effective_exponential_subspace_box
    a f weights 1 1 1 (by norm_num) diagonal_bound row_bound weight_bound forms_span
    ⟨axis, axis_stable, axis_ne_bot, axis_strict_cost⟩
  refine ⟨U, hU, hbox 3 (by norm_num) _ le_rfl y ?_⟩
  exact y_inDiscreteBox _ _

end EffectiveEM.Subspace.TwoCoordinateWitness
