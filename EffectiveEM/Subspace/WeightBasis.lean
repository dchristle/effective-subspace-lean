import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

namespace EffectiveEM.Subspace.WeightBasis

open scoped BigOperators

variable {K I V : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [Fintype I] in
private theorem weighted_update {J : Type*} [Fintype J] [DecidableEq J]
    (weight : I → ℝ) (s : J → I) (j : J) (i : I) :
    (∑ k, weight (Function.update s j i k)) = (∑ k, weight (s k)) - weight (s j) + weight i := by
  classical
  have heq : (∑ k ∈ Finset.univ.erase j, weight (Function.update s j i k)) =
      ∑ k ∈ Finset.univ.erase j, weight (s k) :=
    Finset.sum_congr rfl fun _ hk => by simp [(Finset.mem_erase.mp hk).1]
  have h := Finset.sum_erase_add Finset.univ (fun k => weight (Function.update s j i k))
    (Finset.mem_univ j)
  rw [heq, Function.update_self] at h
  linarith [Finset.sum_erase_add Finset.univ (fun k => weight (s k)) (Finset.mem_univ j)]

/-- Among the coordinate selections which are bases, a maximum-weight selection has
no expansion coefficients pointing strictly downwards in weight. -/
theorem exists_weight_max_basis (image : I → V) (weight : I → ℝ)
    (hspan : Submodule.span K (Set.range image) = ⊤) :
    ∃ (select : Fin (Module.finrank K V) ↪ I)
      (basis : Module.Basis (Fin (Module.finrank K V)) K V),
      (∀ j, basis j = image (select j)) ∧
      ∀ i j, basis.repr (image i) j ≠ 0 → weight i ≤ weight (select j) := by
  classical
  let J := Fin (Module.finrank K V)
  obtain ⟨f, hf, _, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range image)
  have hc : Module.finrank K (Submodule.span K (Set.range image)) = Module.finrank K V := by
    rw [hspan, finrank_top]
  let e : J ≃ Fin (Module.finrank K (Submodule.span K (Set.range image))) := finCongr hc.symm
  have hsel (j : J) : f (e j) ∈ Set.range image := hf (e j)
  choose s hs using hsel
  have hli : LinearIndependent K (image ∘ s) := by
    convert hfi.comp e e.injective using 1
    exact funext fun j => hs j
  let choices : Finset (J → I) := Finset.univ.filter (fun t => LinearIndependent K (image ∘ t))
  have hn : choices.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩⟩
  obtain ⟨select, hsel, hmax⟩ := Finset.exists_max_image choices (fun s => ∑ j, weight (s j)) hn
  have hsel' : LinearIndependent K (image ∘ select) := (Finset.mem_filter.mp hsel).2
  let basis := basisOfLinearIndependentOfCardEqFinrank' (image ∘ select) hsel'
    (Fintype.card_fin _)
  have hb (j : J) : basis j = image (select j) := by simp [basis]
  have hinjective : Function.Injective select := by
    intro i j h
    exact hsel'.injective (congrArg image h)
  refine ⟨⟨select, hinjective⟩, basis, hb, ?_⟩
  intro i j hnz
  let replacement : J → I := Function.update select j i
  have hi : LinearIndependent K (Function.update basis j (image i)) := by
    apply basis.linearIndependent.update j
    refine ⟨1, one_mem _, basis.repr (image i), mem_nonZeroDivisors_iff_ne_zero.mpr hnz, ?_⟩
    simpa only [one_smul] using (basis.linearCombination_repr (image i)).symm
  have heq : image ∘ replacement = Function.update basis j (image i) := by
    funext k
    by_cases hk : k = j <;> simp [replacement, Function.update, hk, hb]
  have hm := hmax replacement (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hi⟩)
  change (∑ k, weight (Function.update select j i k)) ≤ ∑ k, weight (select k) at hm
  rw [weighted_update] at hm
  change weight i ≤ weight (select j)
  linarith

end EffectiveEM.Subspace.WeightBasis
