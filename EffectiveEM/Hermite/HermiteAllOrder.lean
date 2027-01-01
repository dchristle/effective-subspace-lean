module

public import EffectiveEM.Hermite.HermiteRows
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Full rank of the normalized Hermite rows at every positive order -/

public section

namespace EffectiveEM.Hermite

open Polynomial

private theorem count_node_roots {d k : ℕ} {f : ℤ[X]} (hf : f ≠ 0)
    (hdvd : nodeProduct d ^ k ∣ f)
    (hz : ∀ j : Fin (d+1), f.sumIDeriv.eval (j.val : ℤ) = 0) :
    (d+1) * (k+1) ≤ f.sumIDeriv.natDegree := by
  let F := f.sumIDeriv
  have he : F = f + derivative F := sumIDeriv_eq_self_add f
  have hF : F ≠ 0 := by
    intro h
    rw [h, map_zero, add_zero] at he
    exact hf he.symm
  let a (i : Fin (d+1)) := (i.val : ℤ)
  have hm (j : Fin (d+1)) : k+1 ≤ F.roots.count (a j) := by
    have hd : k ≤ f.rootMultiplicity (a j) := by
      rw [le_rootMultiplicity_iff hf]
      exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem
        (fun i ↦ X - C (a i)) (Finset.mem_univ j)) k).trans hdvd
    rw [count_roots]
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative hF
    intro m hmk
    induction m with
    | zero => exact hz j
    | succ m ih =>
      have hfm := isRoot_iterate_derivative_of_lt_rootMultiplicity (lt_of_lt_of_le hmk hd)
      have h := congrArg (fun p ↦ ((derivative ^ m) p).eval (a j)) he
      simp only [map_add, eval_add, pow_apply_eq_iterate, IsRoot.def.mp hfm, zero_add] at h
      rw [Function.iterate_succ_apply, IsRoot.def, ← h]
      exact ih (by omega)
  have hinj : Function.Injective a := fun i j h ↦ Fin.ext (Int.ofNat_inj.mp h)
  calc
    _ = ∑ _ : Fin (d+1), (k+1) := by simp
    _ ≤ ∑ j, F.roots.count (a j) := Finset.sum_le_sum fun j _ ↦ hm j
    _ = ∑ x ∈ Finset.univ.image a, F.roots.count x :=
      by rw [Finset.sum_image hinj.injOn]
    _ ≤ ∑ x ∈ F.roots.toFinset, F.roots.count x := by
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.succ_pos k |>.trans_le (hm j)))
    _ = F.roots.card := F.roots.toFinset_sum_count_eq
    _ ≤ _ := card_roots' F

/-- A nonzero linear combination of the omitted products survives at its own node. -/
private theorem omitted_sum_ne_zero {d : ℕ} {c : Fin (d+1) → ℤ} (hc : c ≠ 0) :
    (∑ i, C (c i) * omitted i) ≠ 0 := by
  intro h
  apply hc
  funext j
  have he := congrArg (eval (j.val : ℤ)) h
  rw [eval_finsetSum, Finset.sum_eq_single j, eval_mul, eval_C, eval_zero] at he
  · refine (mul_eq_zero.mp he).resolve_right ?_
    rw [omitted, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun hji ↦ (Finset.mem_erase.mp hi).1
      (Fin.ext (Int.ofNat_inj.mp hji.symm))
  · intro i _ hij
    rw [eval_mul, omitted, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp))
  · simp

/-- The integer Hermite evaluation matrix is nonsingular at every positive order. -/
theorem hermite_det_ne_zero_all {d n : ℕ} (hn : 0 < n) :
    (Matrix.of (entry (d := d) n)).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hnull⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let g := ∑ i, C (c i) * omitted i
  let f := nodeProduct d ^ (n-1) * g
  have hf : f ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (monic_prod_X_sub_C (fun i : Fin (d+1) ↦ (i.val : ℤ)) _).ne_zero)
    (omitted_sum_ne_zero hc)
  have hz (j : Fin (d+1)) : f.sumIDeriv.eval (j.val : ℤ) = 0 := by
    have hrow : f = ∑ i, c i • rowPoly n i := by
      unfold f g rowPoly
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_C_mul]; ring
    have hj : ∑ i, c i * entry n i j = 0 := congrFun hnull j
    rw [hrow, map_sum, eval_finsetSum]
    simp_rw [map_smul, smul_eq_C_mul, eval_mul, eval_C, entry_spec hn,
      mul_left_comm (c _)]
    rw [← Finset.mul_sum, hj, mul_zero]
  have hg : g.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [omitted, natDegree_finsetProd_X_sub_C_eq_card _ (fun a : Fin (d+1) ↦ (a.val : ℤ))]
    simp [Finset.card_erase_of_mem]
  have hdeg : f.sumIDeriv.natDegree ≤ (n-1)*(d+1) + d := by
    rw [sumIDeriv_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (natDegree_iterate_derivative f k).trans ((Nat.sub_le _ _).trans
        (natDegree_mul_le.trans (Nat.add_le_add ?_ hg)))
    rw [natDegree_pow, nodeProduct, natDegree_finsetProd_X_sub_C_eq_card _
      (fun a : Fin (d+1) ↦ (a.val : ℤ))]
    simp
  have hle := (count_node_roots hf (dvd_mul_right _ _) hz).trans hdeg
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (d+1)] at hle
  omega

end EffectiveEM.Hermite
