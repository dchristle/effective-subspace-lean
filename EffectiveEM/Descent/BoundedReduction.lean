import EffectiveEM.Descent.FixedMatrixGrading
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Cramer bounds for reduction modulo a space of integer relations -/

namespace EffectiveEM.Descent

open Matrix Module

/-- A uniform bound for minors of order at most `N` with entries of height at most `H`. -/
def reductionBound (N H : ℕ) : ℕ := N.factorial * Nat.pow H N

private theorem det_le_reductionBound {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) {N H : ℕ} (hN : Fintype.card α ≤ N) (hH : 1 ≤ H)
    (h : ∀ i j, |M i j| ≤ (H : ℤ)) : |M.det| ≤ (reductionBound N H : ℤ) := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm α, ∏ _i : α, (H : ℤ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      simp only [Int.cast_id, Equiv.Perm.sign_abs, one_mul]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h _ i)
    _ = ((Fintype.card α).factorial : ℤ) * H ^ Fintype.card α := by
      simp [Fintype.card_perm]
    _ ≤ _ := by
      exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hN) (Nat.pow_le_pow_right hH hN)

private theorem pivot_rows {α ρ : Type*} [Fintype α] [Fintype ρ] [DecidableEq α]
    (A : Matrix ρ α ℚ) (hli : LinearIndependent ℚ A.col) :
    ∃ rows : α → ρ, (A.submatrix rows id).det ≠ 0 := by
  have hrow : finrank ℚ (Submodule.span ℚ (Set.range A.row)) = Fintype.card α := by
    rw [Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_col,
      finrank_span_eq_card hli]
  obtain ⟨g, hg, _, hgLI⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.row)
  choose rows hrows using hg
  let e := Fintype.equivFinOfCardEq hrow.symm
  let B := A.submatrix (rows ∘ e) id
  have hBrow : B.row = g ∘ e := funext fun i => hrows (e i)
  have hBLI : LinearIndependent ℚ B.row := hBrow.symm ▸ hgLI.comp e e.injective
  exact ⟨rows ∘ e, ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hBLI)).ne_zero⟩

variable {E ρ β γ : Type*} [AddCommGroup E] [Module ℚ E] [Fintype ρ] [Fintype β]

/-- Coordinatewise integral representatives of bounded height. -/
def IntegralHeight (coord : E →ₗ[ℚ] (ρ → ℚ)) (H : ℕ) (x : E) : Prop :=
  ∀ r, ∃ a : ℤ, |a| ≤ (H : ℤ) ∧ coord x r = (a : ℚ)

private theorem bounded_coordinates (coord : E →ₗ[ℚ] (ρ → ℚ)) (hinj : Function.Injective coord)
    {N H : ℕ} (hN : Fintype.card ρ ≤ N) (hH : 1 ≤ H)
    (f : β → E) (hind : LinearIndependent ℚ f) (hf : ∀ i, IntegralHeight coord H (f i))
    (v : γ → E) (hv : ∀ i, IntegralHeight coord H (v i))
    (c : γ → β → ℚ) (hc : ∀ i, ∑ j, c i j • f j = v i) :
    ∃ (J : ℤ) (C : γ → β → ℤ), J ≠ 0 ∧ |J| ≤ (reductionBound N H : ℤ) ∧
      (∀ i j, |C i j| ≤ (reductionBound N H : ℤ)) ∧
      ∀ i j, (C i j : ℚ) = (J : ℚ) * c i j := by
  classical
  let A : Matrix ρ β ℚ := Matrix.of fun r j => coord (f j) r
  have hA : LinearIndependent ℚ A.col := hind.map' coord (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card β ≤ N := by
    apply le_trans _ hN
    simpa only [finrank_fintype_fun_eq_card] using hA.fintype_card_le_finrank
  obtain ⟨rows, hminor⟩ := pivot_rows A hA
  choose b hb hb' using fun j r => hf j (rows r)
  choose u hu hu' using fun i r => hv i (rows r)
  let M : Matrix β β ℤ := Matrix.of fun r j => b j r
  let φ := Int.castRingHom ℚ
  have hM : M.map φ = A.submatrix rows id := Matrix.ext fun r j => (hb' j r).symm
  have hdet (P : Matrix β β ℤ) : (P.det : ℚ) = (P.map φ).det := φ.map_det P
  refine ⟨M.det, fun i j => (M.updateCol j (u i)).det, ?_,
    det_le_reductionBound M hcard hH (fun i j => hb j i), ?_, ?_⟩
  · intro hz
    apply hminor
    rw [← hM, ← hdet, hz, Int.cast_zero]
  · intro i j
    apply det_le_reductionBound _ hcard hH
    intro r t
    rw [Matrix.updateCol_apply]
    split
    · exact hu i r
    · exact hb t r
  · intro i j
    have hcol : φ ∘ u i = fun r => ∑ t, c i t • (M.map φ) r t := by
      funext r
      change (u i r : ℚ) = _
      rw [← hu', ← hc, map_sum, Finset.sum_apply, hM]
      simp only [map_smul, Pi.smul_apply, A, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    rw [hdet, Matrix.map_updateCol, hcol, Matrix.det_updateCol_sum, hdet, smul_eq_mul, mul_comm]

/-- A relation space spanned by bounded integral vectors. -/
def BoundedSpan (coord : E →ₗ[ℚ] (ρ → ℚ)) (H : ℕ) (I : Submodule ℚ E) : Prop :=
  ∃ S : Set E, I = Submodule.span ℚ S ∧ ∀ x ∈ S, IntegralHeight coord H x

/-- A common pivot minor clears every quotient coordinate with the same height bound. -/
theorem bounded_integral_reduction [FiniteDimensional ℚ E]
    (coord : E →ₗ[ℚ] (ρ → ℚ)) (hinj : Function.Injective coord)
    {N H : ℕ} (hN : Fintype.card ρ ≤ N) (hH : 1 ≤ H)
    (I : Submodule ℚ E) (hI : BoundedSpan coord H I)
    (basis : β → E) (hind : LinearIndependent ℚ (fun t => I.mkQ (basis t)))
    (hb : ∀ t, IntegralHeight coord H (basis t))
    (v : γ → E) (hv : ∀ i, IntegralHeight coord H (v i))
    (hspan : ∀ i, I.mkQ (v i) ∈ Submodule.span ℚ (Set.range fun t => I.mkQ (basis t))) :
    ∃ (J : ℤ) (C : γ → β → ℤ), J ≠ 0 ∧ |J| ≤ (reductionBound N H : ℤ) ∧
      (∀ i j, |C i j| ≤ (reductionBound N H : ℤ)) ∧
      ∀ i, ∑ t, (C i t : ℚ) • I.mkQ (basis t) = (J : ℚ) • I.mkQ (v i) := by
  classical
  obtain ⟨S, hS, hs⟩ := hI
  obtain ⟨g, hg, hspanG, hgLI⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  let α := Fin (finrank ℚ (Submodule.span ℚ S))
  let f : β ⊕ α → E := Sum.elim basis g
  have hgzero (j : α) : I.mkQ (g j) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr
    (by rw [hS]; exact Submodule.subset_span (hg j))
  have hfLI : LinearIndependent ℚ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    rw [Fintype.sum_sum_type] at h
    have hq := congrArg I.mkQ h
    simp only [map_add, map_sum, map_smul, f, Sum.elim_inl, Sum.elim_inr, hgzero,
      smul_zero, Finset.sum_const_zero, add_zero, map_zero] at hq
    have hbzero := Fintype.linearIndependent_iff.mp hind (fun i => c (.inl i)) hq
    simp only [hbzero, zero_smul, Finset.sum_const_zero, zero_add] at h
    exact Sum.rec hbzero (Fintype.linearIndependent_iff.mp hgLI (fun j => c (.inr j)) h)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  have hmem (i : γ) : v i - ∑ t, c i t • basis t ∈ Submodule.span ℚ (Set.range g) := by
    rw [hspanG, ← hS]
    apply (Submodule.Quotient.mk_eq_zero I).mp
    change I.mkQ (_ - _) = 0
    simp only [map_sub, map_sum, map_smul, hc, sub_self]
  choose d hd using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hmem i)
  let a (i : γ) : β ⊕ α → ℚ := Sum.elim (c i) (d i)
  have ha (i : γ) : ∑ j, a i j • f j = v i := by
    rw [Fintype.sum_sum_type]
    exact (eq_sub_iff_add_eq'.mp (hd i))
  obtain ⟨J, C, hJ, hJb, hCb, hC⟩ := bounded_coordinates coord hinj hN hH f hfLI
    (Sum.rec hb (fun i => hs _ (hg i))) v hv a ha
  refine ⟨J, fun i t => C i (.inl t), hJ, hJb, fun i t => hCb i (.inl t), fun i => ?_⟩
  rw [← hc, Finset.smul_sum]
  simp only [hC, a, Sum.elim_inl, smul_smul]

end EffectiveEM.Descent
