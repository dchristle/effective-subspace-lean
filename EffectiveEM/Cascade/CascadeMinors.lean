import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing

/-! A kernel basis with a common pivot minor on the free block. -/

namespace EffectiveEM.Cascade

open Matrix Module

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

private theorem exists_pivot_block {K : Type*} [Field K] (A : Matrix ρ ι K) :
    ∃ (p : ℕ) (rows : Fin p → ρ) (cols : Fin p ↪ ι),
      p ≤ Fintype.card ρ ∧ (A.submatrix rows cols).det ≠ 0 ∧
        LinearMap.range (A.submatrix id cols).mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  let p := finrank K (Submodule.span K (Set.range A.col))
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  choose cols hcols using hf
  let P : Matrix ρ (Fin p) K := A.submatrix id cols
  have hP : P.col = f := funext hcols
  have hPli : LinearIndependent K P.col := hP.symm ▸ hli
  have hspans : LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hP, hspan]
  have hp : p ≤ Fintype.card ρ := by
    have h := hPli.fintype_card_le_finrank
    simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] using h
  have hProw : finrank K (Submodule.span K (Set.range P.row)) = p := by
    rw [Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_col,
      finrank_span_eq_card hPli, Fintype.card_fin]
  obtain ⟨g, hg, _, hgLI⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range P.row)
  choose rows hrows using hg
  let e := finCongr hProw.symm
  let B : Matrix (Fin p) (Fin p) K := A.submatrix (rows ∘ e) cols
  have hBrow : B.row = g ∘ e := funext fun i => hrows (e i)
  have hBLI : LinearIndependent K B.row := hBrow.symm ▸ hgLI.comp e e.injective
  have hBunit := Matrix.linearIndependent_row_iff_isUnit.mp hBLI
  let ce : Fin p ↪ ι := ⟨cols, fun _ _ h => hli.injective (by rw [← hP]; exact congrArg A.col h)⟩
  exact ⟨p, rows ∘ e, ce, hp, ((Matrix.isUnit_iff_isUnit_det B).mp hBunit).ne_zero, hspans⟩

/-- The transpose of a Cramer kernel matrix has an exact scalar identity on its free
columns. Every entry is zero or a signed determinant of entries of the original matrix. -/
theorem exists_cramer_kernel {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix ρ ι R) :
    ∃ (p s : ℕ) (V : Matrix (Fin s) ι R) (free : Fin s ↪ ι) (Δ : R),
      p ≤ Fintype.card ρ ∧ p + s = Fintype.card ι ∧ Δ ≠ 0 ∧ A * V.transpose = 0 ∧
      (∀ i j, V i (free j) = if i = j then Δ else 0) ∧
      (∀ i j, V i j = 0 ∨
        ∃ M : Matrix (Fin p) (Fin p) R, (∀ u v, ∃ b a, M u v = A b a) ∧
          (V i j = M.det ∨ V i j = -M.det)) := by
  classical
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  let AK := A.map f
  obtain ⟨p, rows, cols, hp, hminor, hrange⟩ := exists_pivot_block AK
  let P := A.submatrix id cols
  let B := A.submatrix rows cols
  let Arows := A.submatrix rows id
  let Δ := B.det
  let CP : Matrix (Fin p) ι R := Matrix.of fun i j => B.cramer (Arows.col j) i
  let E : Matrix ι (Fin p) R := Matrix.of fun i j => if cols j = i then 1 else 0
  let Z : Matrix ι ι R := Δ • 1 - E * CP
  have hBdet : (B.map f).det ≠ 0 := hminor
  have hΔ : Δ ≠ 0 := by
    intro he
    apply hBdet
    change (f.mapMatrix B).det = 0
    rw [← f.map_det B, show B.det = 0 from he, map_zero]
  have hBinj : Function.Injective (B.map f).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hBdet))
  have hBC : B * CP = Δ • Arows := by
    ext i j
    exact congrFun (Matrix.mulVec_cramer B (Arows.col j)) i
  have hBC_K : B.map f * CP.map f = f Δ • Arows.map f := by
    rw [← Matrix.map_mul, hBC, Matrix.map_smul' _ _ _ (map_mul f)]
  have hPC : P * CP = Δ • A := by
    ext i j
    have hj : AK.col j ∈ LinearMap.range (P.map f).mulVecLin := by
      change _ ∈ LinearMap.range (AK.submatrix id cols).mulVecLin
      rw [hrange, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨u, hu⟩ := hj
    have huRows : B.map f *ᵥ u = (Arows.map f).col j :=
      funext fun k => congrFun hu (rows k)
    have hC : (CP.map f).col j = f Δ • u := by
      apply hBinj
      rw [Matrix.mulVec_smul, huRows, ← Matrix.col_mul_eq_mulVec_col, hBC_K]
      rfl
    have hPCcol : (P.map f * CP.map f).col j = f Δ • AK.col j := by
      rw [Matrix.col_mul_eq_mulVec_col, hC, Matrix.mulVec_smul, ← Matrix.mulVecLin_apply, hu]
    rw [← Matrix.map_mul] at hPCcol
    apply hf
    change f ((P * CP) i j) = f (Δ * A i j)
    simpa only [Matrix.col_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_mul, AK] using
      congrFun hPCcol i
  have hE (k : Fin p) : E.col k = Pi.single (cols k) 1 := by
    ext i
    by_cases h : cols k = i
    · subst i
      simp [E]
    · simp [E, h]
  have hAE : A * E = P := by
    ext i k
    change ((A * E).col k) i = _
    rw [Matrix.col_mul_eq_mulVec_col, hE, Matrix.mulVec_single_one]
    rfl
  have hAZ : A * Z = 0 := by
    change A * (Δ • 1 - E * CP) = 0
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hAE, hPC, sub_self]
  let ιfree := {j : ι // j ∉ Set.range cols}
  let s := Fintype.card ιfree
  have hs : p + s = Fintype.card ι := by
    have hr : p ≤ Fintype.card ι := by simpa using Fintype.card_le_of_embedding cols
    have he : s = Fintype.card ι - p := by
      change Fintype.card {j : ι // j ∉ Set.range cols} = _
      simp only [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin]
    omega
  let e := (Fintype.equivFin ιfree).symm
  let free : Fin s ↪ ι := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hfree (i : Fin s) : free i ∉ Set.range cols := (e i).property
  let V : Matrix (Fin s) ι R := Matrix.of fun i j => Z j (free i)
  have hV (i : Fin s) (j : ι) : V i j = Δ * (1 : Matrix ι ι R) j (free i) - (E * CP) j (free i) :=
    rfl
  have hECFree (i j : ι) (hi : i ∉ Set.range cols) : (E * CP) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hi' : cols k ≠ i := fun h => hi ⟨k, h⟩
    simp [E, hi']
  have hECPivot (k : Fin p) (j : ι) : (E * CP) (cols k) j = CP k j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [E]
    · intro l _ hne
      have hne' : cols l ≠ cols k := fun heq => hne (cols.injective heq)
      simp [E, hne']
    · simp
  refine ⟨p, s, V, free, Δ, hp, hs, hΔ, ?_, ?_, ?_⟩
  · ext i j
    change (A * Z) i (free j) = 0
    rw [hAZ]
    rfl
  · intro i j
    rw [hV, hECFree _ _ (hfree j), Matrix.one_apply]
    by_cases he : i = j
    · simp [he]
    · have he' : free j ≠ free i := fun h => he (free.injective h.symm)
      simp [he, he']
  · intro i j
    by_cases hj : j ∈ Set.range cols
    · obtain ⟨k, rfl⟩ := hj
      have he : cols k ≠ free i := fun h => hfree i ⟨k, h⟩
      right
      refine ⟨B.updateCol k (Arows.col (free i)), ?_, Or.inr ?_⟩
      · intro u v
        by_cases hv : v = k
        · exact ⟨rows u, free i, by simp [hv, Arows]⟩
        · exact ⟨rows u, cols v, by simp [hv, B]⟩
      · rw [hV, hECPivot, Matrix.one_apply_ne' (Ne.symm he), mul_zero, zero_sub]
        exact congrArg Neg.neg (B.cramer_apply _ _)
    · rw [hV, hECFree _ _ hj, sub_zero, Matrix.one_apply]
      by_cases he : j = free i
      · exact Or.inr ⟨B, fun u v => ⟨rows u, cols v, rfl⟩, Or.inl (by simp [Δ, he])⟩
      · simp [he]

end EffectiveEM.Cascade
