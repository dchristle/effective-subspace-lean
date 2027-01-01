import EffectiveEM.Subspace.DifferentialWronskian
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.GCongr

open Module Matrix

namespace EffectiveEM.Subspace

/-- The scale multiplier for a candidate slope with denominator `b`. -/
def originMultiplier (m b : ℕ) : ℕ := 4 * b * Nat.pow (m + 1) 3

/-- The degree multiplier for a candidate slope with numerator `a`. -/
def degreeMultiplier (m a : ℕ) : ℕ := 4 * a * Nat.pow (m + 1) 3 + 1

/-- The number of endpoint equations per unit of scale. -/
def endpointMultiplier (m : ℕ) : ℕ := m + 2 * Nat.pow m 2 + 1

/-- The starting scale for the kernel construction. -/
def startingScale (m : ℕ) : ℕ := 4 * Nat.pow m 2

/-- The coefficient-grid bound used in the fiber argument. -/
def smallSolutionBase (C₁ u : ℕ) : ℕ := Nat.pow (2 * C₁) (2 * u + 2)

theorem degreeMultiplier_identity (m a b : ℕ) (hb : 0 < b) :
    (originMultiplier m b : ℚ) * ((a : ℚ) / b) + 1 = degreeMultiplier m a := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast [originMultiplier, degreeMultiplier, Nat.pow_eq]
  field_simp

set_option maxHeartbeats 800000 in
/-- The origin order bound puts any auxiliary polynomial below the next possible slope. -/
theorem auxiliary_slope_lt {m a b h c l t : ℕ}
    (hb : 0 < b) (hh : 0 < h) (hhm : h ≤ m) (ht : 0 < t)
    (hl : l ≤ degreeMultiplier m a * t)
    (hc : originMultiplier m b * t * c ≤ h * l + h^2) :
    (c : ℚ) / h < (a : ℚ) / b + 1 / (m : ℚ)^2 := by
  let R := originMultiplier m b
  let N := degreeMultiplier m a
  have hh' : (0 : ℚ) < h := by exact_mod_cast hh
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hm : (0 : ℚ) < m := by exact_mod_cast hh.trans_le hhm
  have hR : (0 : ℚ) < R := by dsimp [R, originMultiplier, Nat.pow_eq]; positivity
  have hl' : (l : ℚ) ≤ (N : ℚ) * t := by exact_mod_cast hl
  have hc' : (R : ℚ) * t * c ≤ (h : ℚ) * l + (h : ℚ)^2 := by exact_mod_cast hc
  have hRN : (N : ℚ) = (R : ℚ) * ((a : ℚ) / b) + 1 :=
    (degreeMultiplier_identity m a b hb).symm
  have hrank : (h : ℚ) ≤ m := by exact_mod_cast hhm
  have hRm : (1 + (m : ℚ)) * (m : ℚ)^2 < R := by
    have h : (1 : ℚ) ≤ b := by exact_mod_cast hb
    have h₁ : (m : ℚ)^2 ≤ ((m : ℚ) + 1)^2 :=
      pow_le_pow_left₀ hm.le (le_add_of_nonneg_right zero_le_one) _
    calc
      _ ≤ (1 + (m : ℚ)) * ((m : ℚ) + 1)^2 :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = ((m : ℚ) + 1)^3 := by ring
      _ < 4 * 1 * ((m : ℚ) + 1)^3 := by
        simpa only [one_mul, mul_one] using
          mul_lt_mul_of_pos_right (show (1 : ℚ) < 4 by norm_num)
            (show 0 < ((m : ℚ) + 1)^3 by positivity)
      _ ≤ R := by
        dsimp [R, originMultiplier, Nat.pow_eq]
        push_cast
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
  have ht₀ : (0 : ℚ) < t := zero_lt_one.trans_le ht'
  have hhbound : (h : ℚ) ≤ (m : ℚ) * t := hrank.trans (le_mul_of_one_le_right hm.le ht')
  have hnum : (R : ℚ) * t * c ≤ (h : ℚ) * t * ((R : ℚ) * ((a : ℚ) / b) + (1 + (m : ℚ))) := calc
    _ ≤ (h : ℚ) * l + (h : ℚ)^2 := hc'
    _ ≤ (h : ℚ) * ((N : ℚ) * t) + (h : ℚ) * ((m : ℚ) * t) := by
      rw [pow_two]
      exact add_le_add (mul_le_mul_of_nonneg_left hl' hh'.le)
        (mul_le_mul_of_nonneg_left hhbound hh'.le)
    _ = _ := by rw [hRN]; ring
  have hpart : (1 + (m : ℚ)) < (R : ℚ) * (1 / (m : ℚ)^2) := by
    rw [mul_one_div]
    exact (lt_div_iff₀ (pow_pos hm _)).mpr hRm
  have hcross : (R : ℚ) * t * c <
      ((R : ℚ) * t) * (((a : ℚ) / b + 1 / (m : ℚ)^2) * (h : ℚ)) := calc
    (R : ℚ) * t * c ≤ (h : ℚ) * t * ((R : ℚ) * ((a : ℚ) / b) + (1 + (m : ℚ))) := hnum
    _ < (h : ℚ) * t * ((R : ℚ) * ((a : ℚ) / b) + (R : ℚ) * (1 / (m : ℚ)^2)) :=
      mul_lt_mul_of_pos_left (add_lt_add_right hpart _) (mul_pos hh' ht₀)
    _ = _ := by ring
  exact (div_lt_iff₀ hh').mpr ((mul_lt_mul_iff_of_pos_left (mul_pos hR ht₀)).mp hcross)

/-- The origin estimate at the minimum slope bounds the degree of every nonzero solution. -/
theorem auxiliary_degree_ge {R N h c t l : ℕ} (hh : 0 < h)
    (hcost : R * c = (N - 1) * h) (hbound : R * t * c ≤ h * l + h^2) :
    (N - 1) * t ≤ l + h := by
  have he : R * t * c = h * ((N - 1) * t) := by
    rw [show R * t * c = R * c * t by ring, hcost]
    ring
  rw [he, pow_two, ← mul_add] at hbound
  exact Nat.le_of_mul_le_mul_left hbound hh

/-- The candidate slope bounds the slope of each coefficient orbit satisfying the origin equations. -/
theorem origin_solution_slope_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (p : ι → Polynomial ℚ) (hp : p ≠ 0)
    (f : κ → ι → ℚ) (b : κ → ℕ) (B num den t : ℕ)
    (hden : 0 < den) (hdenm : den ≤ Fintype.card ι) (ht : 0 < t)
    (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (Differential.rowForm ∘ f)) = ⊤)
    (hdeg : ∀ i, (p i).natDegree ≤ degreeMultiplier (Fintype.card ι) num * t)
    (hjets : ∀ j k, k < originMultiplier (Fintype.card ι) den * t * b j →
      Differential.rowForm (f j) (Differential.vectorJet (fun i => -(a i : ℚ)) p k 0) = 0) :
    slope (Differential.rowForm ∘ f) b B (Differential.orbitSpan (fun i => -(a i : ℚ)) p) ≤
      (num : ℚ) / den := by
  let m := Fintype.card ι
  let W := Differential.orbitSpan (fun i => -(a i : ℚ)) p
  let h := finrank ℚ W
  let c := filtrationCost (Differential.rowForm ∘ f) b B W
  have hh : 0 < h := Nat.pos_of_ne_zero fun he =>
    Differential.orbitSpan_ne_bot_of_polynomial_ne_zero hp ((Submodule.finrank_eq_zero).mp he)
  have hhm : h ≤ m := by simpa [h, m] using W.finrank_le
  have hbound := Differential.weighted_origin_order (fun i => -(a i : ℚ)) p f b B
    (originMultiplier m den * t) (degreeMultiplier m num * t) hb hspan hdeg hjets
  have hlt : (c : ℚ) / h < (num : ℚ) / den + 1 / (m : ℚ)^2 :=
    auxiliary_slope_lt hden hh hhm ht le_rfl hbound
  change (c : ℚ) / h ≤ (num : ℚ) / den
  by_contra! hlarge
  have hsep := slope_separation hden hh hdenm hhm hlarge
  linarith only [hlt, hsep]

/-- At the minimum slope, each nonzero origin solution lies in the largest minimizer and
its high-coefficient window is nonempty. -/
theorem origin_solution_at_minimal_slope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (p : ι → Polynomial ℚ) (hp : p ≠ 0)
    (f : κ → ι → ℚ) (b : κ → ℕ) (B num den t : ℕ)
    (hden : 0 < den) (hdenm : den ≤ Fintype.card ι) (ht : 0 < t)
    (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (Differential.rowForm ∘ f)) = ⊤)
    (hdeg : ∀ i, (p i).natDegree ≤ degreeMultiplier (Fintype.card ι) num * t)
    (hjets : ∀ j k, k < originMultiplier (Fintype.card ι) den * t * b j →
      Differential.rowForm (f j) (Differential.vectorJet (fun i => -(a i : ℚ)) p k 0) = 0)
    (U : Submodule ℚ (ι → ℚ))
    (hmin : ∀ W : Submodule ℚ (ι → ℚ), Stable (diagonal a) W → W ≠ ⊥ →
      (num : ℚ) / den ≤ slope (Differential.rowForm ∘ f) b B W)
    (hmax : ∀ W : Submodule ℚ (ι → ℚ), Stable (diagonal a) W → W ≠ ⊥ →
      slope (Differential.rowForm ∘ f) b B W = (num : ℚ) / den → W ≤ U) :
    let m := Fintype.card ι
    let W := Differential.orbitSpan (fun i => -(a i : ℚ)) p
    W ≤ U ∧ ((degreeMultiplier m num - 1) * t - m ≤
      Finset.univ.sup fun i => (p i).natDegree) ∧
      originMultiplier m den * filtrationCost (Differential.rowForm ∘ f) b B W =
        (degreeMultiplier m num - 1) * finrank ℚ W := by
  let m := Fintype.card ι
  let W := Differential.orbitSpan (fun i => -(a i : ℚ)) p
  let h := finrank ℚ W
  let c := filtrationCost (Differential.rowForm ∘ f) b B W
  let R := originMultiplier m den
  let N := degreeMultiplier m num
  let l := Finset.univ.sup fun i => (p i).natDegree
  have hn := Differential.orbitSpan_ne_bot_of_polynomial_ne_zero (a := fun i => -(a i : ℚ)) hp
  have hh : 0 < h := Nat.pos_of_ne_zero fun he => hn ((Submodule.finrank_eq_zero).mp he)
  have hstable : Stable (diagonal a) W := fun _ hx => Differential.diagonalOperator_mem_orbitSpan hx
  have hle := origin_solution_slope_le a p hp f b B num den t hden hdenm ht hb hspan hdeg hjets
  have hs : (c : ℚ) / h = (num : ℚ) / den := le_antisymm hle (hmin W hstable hn)
  refine ⟨hmax W hstable hn hs, ?_⟩
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hh' : (0 : ℚ) < h := by exact_mod_cast hh
  have hce := (div_eq_iff hh'.ne').mp hs
  have hcost : R * c = (N - 1) * h := by
    have he : (R : ℚ) * c = ((N : ℚ) - 1) * h := calc
      _ = ((R : ℚ) * ((num : ℚ) / den)) * h := by rw [hce]; ring
      _ = _ := by
        have hRN : (R : ℚ) * ((num : ℚ) / den) + 1 = N :=
          degreeMultiplier_identity m num den hden
        have hR' : (R : ℚ) * ((num : ℚ) / den) = (N : ℚ) - 1 := by linarith only [hRN]
        rw [hR']
    have hcast : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by simp [Nat.cast_sub hN]
    rw [← hcast] at he
    exact_mod_cast he
  have hdeg' (i : ι) : (p i).natDegree ≤ l :=
    Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hbound : R * t * c ≤ h * l + h^2 :=
    Differential.weighted_origin_order (fun i => -(a i : ℚ)) p f b B (R * t) l hb hspan hdeg' hjets
  have hlow := auxiliary_degree_ge hh hcost hbound
  have hhm : h ≤ m := by simpa [h, m] using W.finrank_le
  exact ⟨Nat.sub_le_iff_le_add.mpr (hlow.trans (Nat.add_le_add_left hhm _)), hcost⟩

/-- Even after losing half a dimension per unit of scale, the fiber count exceeds the
dimension available to auxiliary polynomials whose coefficient orbits lie in a proper subspace. -/
theorem proper_subspace_dimension_gap {r m t : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (ht : startingScale m ≤ t) :
    2 * ((r - 1) * (t + m + 1)) + t < 2 * (r * (t + 1)) := by
  have hm : 1 ≤ m := hr.trans_le hrm
  have h₁ : (r - 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
  have h₂ : r * (t + 1) = (r - 1) * (t + 1) + (t + 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [add_mul, one_mul]
  have h₃ : (r - 1) * (t + m + 1) = (r - 1) * (t + 1) + (r - 1) * m := by ring
  simp only [startingScale, Nat.pow_eq] at ht
  rw [pow_two] at ht
  omega

/-- With the prescribed grid, the squared pigeonhole comparison uses only integer powers. -/
theorem small_solution_grid_count {C₁ u n d t Q : ℕ} (hC : 1 ≤ C₁)
    (hgap : 2 * (u * t + d) + t < 2 * n)
    (hQ : 2 * Q + 1 ≤ (smallSolutionBase C₁ u ^ t + 1) * C₁^t) :
    (2 * Q + 1)^(u * t) * (smallSolutionBase C₁ u ^ t + 1)^d <
      (smallSolutionBase C₁ u ^ t + 1)^n := by
  let X := smallSolutionBase C₁ u ^ t
  let B := X + 1
  have hB : 1 < B := by
    have hX : 0 < X := by dsimp [X, smallSolutionBase, Nat.pow_eq]; positivity
    exact Nat.succ_lt_succ hX
  have hCpow : (C₁^t)^(u * t * 2) ≤ X^t := by
    change (C₁^t)^(u * t * 2) ≤ (((2 * C₁)^(2 * u + 2))^t)^t
    simp only [← pow_mul]
    apply (Nat.pow_le_pow_left (by omega : C₁ ≤ 2 * C₁) _).trans
    apply Nat.pow_le_pow_right (by omega : 0 < 2 * C₁)
    calc
      t * (u * t * 2) = (2 * u) * t * t := by ring
      _ ≤ (2 * u + 2) * t * t := by gcongr; omega
  have hsum : (2 * Q + 1)^(u * t) * B^d ≤ B^(u * t + d) * (C₁^t)^(u * t) := by
    calc
      _ ≤ (B * C₁^t)^(u * t) * B^d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ _)
      _ = _ := by rw [mul_pow, pow_add]; ac_rfl
  have hp : (B^(u * t + d) * (C₁^t)^(u * t))^2 < (B^n)^2 := by
    rw [mul_pow, ← pow_mul B (u * t + d) 2, ← pow_mul (C₁^t) (u * t) 2,
      ← pow_mul B n 2]
    calc
      _ ≤ B^((u * t + d) * 2) * B^t :=
        Nat.mul_le_mul_left _ (hCpow.trans (Nat.pow_le_pow_left (Nat.le_succ X) _))
      _ = B^((u * t + d) * 2 + t) := (pow_add ..).symm
      _ < B^(n * 2) := Nat.pow_lt_pow_right hB (by omega)
  have hlt : B^(u * t + d) * (C₁^t)^(u * t) < B^n := by
    by_contra! h
    exact (not_le_of_gt hp) (Nat.pow_le_pow_left h _)
  exact hsum.trans_lt hlt

section Projection

variable {ι : Type*} [Fintype ι]

/-- A rational subspace of dimension `d` projects injectively onto some `d` coordinates. -/
theorem exists_injective_coordinate_projection (D : Submodule ℚ (ι → ℚ)) :
    ∃ s : Fin (finrank ℚ D) ↪ ι, ∀ v ∈ D, (∀ j, v (s j) = 0) → v = 0 := by
  classical
  let coords := D.dualRestrict ∘ (Pi.basisFun ℚ ι).dualBasis
  have hspan : Submodule.span ℚ (Set.range coords) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr Subspace.dualRestrict_surjective]
  obtain ⟨s, basis, hs, _⟩ :=
    WeightBasis.exists_weight_max_basis coords (fun _ => (0 : ℝ)) hspan
  let e : Fin (finrank ℚ D) ≃ Fin (finrank ℚ (Dual ℚ D)) :=
    finCongr Subspace.dual_finrank_eq.symm
  refine ⟨e.toEmbedding.trans s, ?_⟩
  intro v hv hz
  let dv : D := ⟨v, hv⟩
  have hzero (j) : basis j dv = 0 := by
    rw [hs]
    simpa [coords, dv, Module.Basis.dualBasis_apply] using hz (e.symm j)
  have hdual (φ : Dual ℚ D) : φ dv = 0 := by
    rw [← basis.sum_repr φ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hzero, mul_zero,
      Finset.sum_const_zero]
  ext i
  simpa [coords, dv, Module.Basis.dualBasis_apply] using hdual (coords i)

end Projection

section DimensionCount

/-- The kernel on the restricted basis has room for at least `r (t+1)` dimensions. -/
theorem origin_kernel_finrank_ge {r N t : ℕ} (hN : 0 < N)
    (origin : (Fin (r * (N * t + 1)) → ℚ) →ₗ[ℚ] (Fin (r * (N - 1) * t) → ℚ)) :
    r * (t + 1) ≤ finrank ℚ origin.ker := by
  have hrange := Submodule.finrank_le (LinearMap.range origin)
  have hdim := origin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hrange hdim
  have heq : r * (N * t + 1) = r * (N - 1) * t + r * (t + 1) := by
    have hNt := congrArg (· * t) (show N = N - 1 + 1 by omega)
    rw [Nat.add_mul, one_mul] at hNt
    rw [hNt]
    ring
  omega

end DimensionCount

section Fibers

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- The integer vector corresponding to a point of the finite coefficient grid. -/
def gridPoint {X : ℕ} (v : ι → Fin (X + 1)) : ι → ℤ := fun i => (v i).val

omit [Fintype ι] in
private theorem abs_gridPoint_sub_le {X : ℕ} (v w : ι → Fin (X + 1)) (i : ι) :
    |(gridPoint v - gridPoint w) i| ≤ (X : ℤ) := by
  have hv := (v i).isLt
  have hw := (w i).isLt
  simp only [Pi.sub_apply, gridPoint, abs_le]
  omega

/-- When the pigeonhole fiber bound exceeds the number of projected input choices on `D`,
there is a small integral kernel vector outside `D`. -/
theorem exists_small_kernel_vector_outside (A : Matrix ρ ι ℤ) (D : Submodule ℚ (ι → ℚ))
    (X Q : ℕ)
    (hQ : ∀ v : ι → Fin (X + 1), ∀ i, |(A *ᵥ gridPoint v) i| ≤ (Q : ℤ))
    (hcount : (2 * Q + 1)^Fintype.card ρ * (X + 1)^finrank ℚ D <
      (X + 1)^Fintype.card ι) :
    ∃ v : ι → ℤ, A *ᵥ v = 0 ∧ (∀ i, |v i| ≤ (X : ℤ)) ∧
      (fun i => (v i : ℚ)) ∉ D := by
  classical
  let grid : Finset (ι → Fin (X + 1)) := Finset.univ
  let outputs : Finset (ρ → ℤ) := Finset.Icc (fun _ => -(Q : ℤ)) (fun _ => (Q : ℤ))
  let image (v : ι → Fin (X + 1)) := A *ᵥ gridPoint v
  have hout : ∀ v ∈ grid, image v ∈ outputs := by
    intro v _
    exact Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (hQ v i)).1, fun i => (abs_le.mp (hQ v i)).2⟩
  have hcard : outputs.card = (2 * Q + 1)^Fintype.card ρ := by
    simp only [outputs, Pi.card_Icc]
    rw [Finset.prod_congr rfl (g := fun _ => 2 * Q + 1)]
    · simp
    · intro _ _
      rw [Int.card_Icc]
      omega
  have hgrid : grid.card = (X + 1)^Fintype.card ι := by simp [grid]
  rw [← hcard, ← hgrid] at hcount
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hout hcount
  let fiber := grid.filter (fun v => image v = y)
  obtain ⟨s, hs⟩ := exists_injective_coordinate_projection D
  let project (v : ι → Fin (X + 1)) (j : Fin (finrank ℚ D)) := v (s j)
  by_contra! hnone
  have hinj : Set.InjOn project (fiber : Set (ι → Fin (X + 1))) := by
    intro v hv w hw heq
    have hv' : image v = y := (Finset.mem_filter.mp hv).2
    have hw' : image w = y := (Finset.mem_filter.mp hw).2
    let diff := gridPoint v - gridPoint w
    have hz : A *ᵥ diff = 0 := by
      change A *ᵥ (gridPoint v - gridPoint w) = 0
      rw [Matrix.mulVec_sub]
      change image v - image w = 0
      rw [hv', hw', sub_self]
    have hd : (fun i => (diff i : ℚ)) ∈ D := hnone diff hz (abs_gridPoint_sub_le v w)
    have hzero := hs _ hd (fun j => by
      have hj : v (s j) = w (s j) := congrFun heq j
      simp [diff, gridPoint, hj])
    funext i
    apply Fin.ext
    have hi : (diff i : ℚ) = (0 : ι → ℚ) i := congrFun hzero i
    simp only [Pi.zero_apply, diff, Pi.sub_apply, gridPoint] at hi
    have hdiff : ((v i).val : ℤ) - (w i).val = 0 := by exact_mod_cast hi
    exact_mod_cast sub_eq_zero.mp hdiff
  have hle := Finset.card_le_card_of_injOn project (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
  exact (Nat.not_lt_of_ge hle) hy

omit [Fintype ρ] in
/-- Uniform row bounds on the output grid from a bound on the integer matrix entries. -/
theorem matrix_grid_output_le (A : Matrix ρ ι ℤ) (H X : ℕ)
    (hA : ∀ i j, |A i j| ≤ (H : ℤ)) (v : ι → Fin (X + 1)) (i : ρ) :
    |(A *ᵥ gridPoint v) i| ≤ (Fintype.card ι * H * X : ℕ) := by
  rw [Matrix.mulVec, dotProduct, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ ∑ j, |A i j * gridPoint v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, (H : ℤ) * X := by
      apply Finset.sum_le_sum
      intro j _
      have hj : |gridPoint v j| ≤ (X : ℤ) := by
        have hlt := (v j).isLt
        simp only [gridPoint, Int.abs_natCast]
        exact_mod_cast Nat.le_of_lt_succ hlt
      rw [abs_mul]
      exact mul_le_mul (hA i j) hj (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- A sufficiently large grid gives an integral solution outside any subspace with dimension at
most the high-coefficient count of a proper orbit span. -/
theorem exists_small_kernel_vector_at_scale (A : Matrix ρ ι ℤ)
    (D : Submodule ℚ (ι → ℚ)) {r m N t C₀ : ℕ}
    (hr : 0 < r) (hrm : r ≤ m) (hN : 0 < N)
    (ht : startingScale m ≤ t) (hC : 1 ≤ C₀)
    (hn : Fintype.card ι = r * (N * t + 1))
    (hu : Fintype.card ρ = (r * (N - 1)) * t)
    (hd : finrank ℚ D ≤ (r - 1) * (t + m + 1))
    (hA : ∀ i j, |A i j| ≤ ((C₀^t : ℕ) : ℤ)) :
    ∃ v : ι → ℤ, A *ᵥ v = 0 ∧
      (∀ i, |v i| ≤ ((smallSolutionBase (2 * (2 * r * (N + 1) + 1) * C₀)
        (r * (N - 1)))^t : ℕ)) ∧ (fun i => (v i : ℚ)) ∉ D := by
  let u := r * (N - 1)
  let c := 2 * r * (N + 1) + 1
  let C₁ := 2 * c * C₀
  let X := smallSolutionBase C₁ u ^ t
  let n := Fintype.card ι
  let Q := n * C₀^t * X
  have ht' : 1 ≤ t := by
    simp only [startingScale, Nat.pow_eq] at ht
    have hm := hr.trans_le hrm
    have hm' : 0 < m^2 := by positivity
    omega
  have hQ : 2 * Q + 1 ≤ (X + 1) * C₁^t := by
    have hn' : 2 * n + 1 ≤ c * t := by
      have hrt := Nat.mul_le_mul_left (2 * r + 1) ht'
      change 2 * n + 1 ≤ (2 * r * (N + 1) + 1) * t
      dsimp [n]
      rw [hn]
      calc
        _ = 2 * r * (N * t) + (2 * r + 1) := by ring
        _ ≤ 2 * r * (N * t) + (2 * r + 1) * t := by
          simpa only [mul_one] using Nat.add_le_add_left hrt (2 * r * (N * t))
        _ = _ := by ring
    have ht2 : t ≤ 2^t := Nat.lt_two_pow_self.le
    have hc : 1 ≤ c := by simp [c]
    have hct : c ≤ c^t := by
      have h := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hc) ht'
      simpa only [pow_one] using h
    have hprod : (2 * n + 1) * C₀^t ≤ C₁^t := by
      change _ ≤ (2 * c * C₀)^t
      simp only [mul_pow]
      refine Nat.mul_le_mul_right _ (hn'.trans ?_)
      simpa only [mul_comm] using Nat.mul_le_mul hct ht2
    have hC₀t : 0 < C₀^t := by positivity
    calc
      _ = 2 * n * C₀^t * X + 1 := by dsimp [Q]; ring
      _ ≤ (X + 1) * ((2 * n + 1) * C₀^t) := by
        have hd' := Nat.mul_le_mul_right X (Nat.mul_le_mul_right (C₀^t)
          (Nat.le_succ (2 * n)))
        have he : 0 < (2 * n + 1) * C₀^t := by positivity
        rw [add_mul, one_mul, mul_comm X]
        exact Nat.add_le_add hd' he
      _ ≤ _ := Nat.mul_le_mul_left _ hprod
  have hvar : n = u * t + r * (t + 1) := by
    dsimp [n, u]
    have hNt : N * t = (N - 1) * t + t := calc
      _ = ((N - 1) + 1) * t := by congr 1; omega
      _ = _ := by rw [Nat.add_mul, one_mul]
    rw [hn, hNt]
    ring
  have hgap : 2 * (u * t + finrank ℚ D) + t < 2 * n := by
    have hg := proper_subspace_dimension_gap hr hrm ht
    rw [hvar]
    omega
  have hc : 0 < C₁ := by dsimp [C₁, c]; positivity
  have hcount := small_solution_grid_count hc hgap hQ
  apply exists_small_kernel_vector_outside A D X Q (matrix_grid_output_le A _ _ hA)
  rwa [hu]

end Fibers

namespace Differential

open Finset

variable {ι : Type*}

/-- Project onto the coefficient vectors with indices between `first` and `last`, inclusive. -/
def tailCoefficientProjection
    (Q : Submodule ℚ (ι → Polynomial ℚ)) (W : Submodule ℚ (ι → ℚ)) (first last : ℕ)
    (hW : ∀ p : Q, ∀ j, vectorCoeff p.val j ∈ W) : Q →ₗ[ℚ] (Fin (last + 1 - first) → W) where
  toFun p j := ⟨vectorCoeff p.val (first + j.val), hW p _⟩
  map_add' p q := by
    funext j
    apply Subtype.ext
    funext i
    exact Polynomial.coeff_add _ _ _
  map_smul' s p := by
    funext j
    apply Subtype.ext
    funext i
    exact AddMonoidAlgebra.coeff_smul_apply s (p.val i) _

/-- A degree gap for nonzero solutions makes the projection to high coefficients injective. -/
theorem tailCoefficientProjection_injective [Fintype ι]
    {Q : Submodule ℚ (ι → Polynomial ℚ)} {W : Submodule ℚ (ι → ℚ)} {first last : ℕ}
    (hW : ∀ p : Q, ∀ j, vectorCoeff p.val j ∈ W)
    (hupper : ∀ p : Q, ∀ i, (p.val i).natDegree ≤ last)
    (hlower : ∀ p : Q, p ≠ 0 → first ≤ univ.sup (fun i ↦ (p.val i).natDegree)) :
    Function.Injective (tailCoefficientProjection Q W first last hW) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have hcoeff (i : ι) (j : ℕ) (hj : first ≤ j) : (p.val i).coeff j = 0 := by
    by_cases hlast : j ≤ last
    · let k : Fin (last + 1 - first) := ⟨j - first, by omega⟩
      have hk := congrArg (fun w : Fin (last + 1 - first) → W ↦ (w k).val i) hp
      change (p.val i).coeff (first + (j - first)) = 0 at hk
      simpa only [Nat.add_sub_of_le hj] using hk
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hupper p i).trans_lt (Nat.lt_of_not_ge hlast))
  by_cases hfirst : first = 0
  · apply Subtype.ext
    funext i
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    simpa using hcoeff i j (by omega)
  · by_contra hnonzero
    have hbound : univ.sup (fun i ↦ (p.val i).natDegree) ≤ first - 1 := by
      apply Finset.sup_le
      intro i _
      by_contra! hn
      have hd : first ≤ (p.val i).natDegree := by omega
      have heq := hcoeff i (p.val i).natDegree hd
      have hz : p.val i = 0 :=
        Polynomial.leadingCoeff_eq_zero.mp heq
      simp [hz] at hd
      omega
    have hlo := hlower p hnonzero
    omega

/-- The high-coefficient window bounds the dimension by its length times the coefficient rank. -/
theorem finrank_le_tailCoefficientWindow [Fintype ι]
    {Q : Submodule ℚ (ι → Polynomial ℚ)} {W : Submodule ℚ (ι → ℚ)} {first last : ℕ}
    (hW : ∀ p : Q, ∀ j, vectorCoeff p.val j ∈ W)
    (hupper : ∀ p : Q, ∀ i, (p.val i).natDegree ≤ last)
    (hlower : ∀ p : Q, p ≠ 0 → first ≤ univ.sup (fun i ↦ (p.val i).natDegree)) :
    Module.finrank ℚ Q ≤ (last + 1 - first) * Module.finrank ℚ W := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (tailCoefficientProjection_injective hW hupper hlower)
  simpa [Module.finrank_pi_fintype] using h

/-- The degree gap in the effective box limits any family whose coefficient orbits lie in `W`. -/
theorem finrank_le_orbitSpan_tailWindow [Fintype ι] (a : ι → ℚ) (N t m : ℕ)
    {Q : Submodule ℚ (ι → Polynomial ℚ)} {W : Submodule ℚ (ι → ℚ)}
    (hW : ∀ p : Q, orbitSpan a p.val ≤ W)
    (hupper : ∀ p : Q, ∀ i, (p.val i).natDegree ≤ N * t)
    (hlower : ∀ p : Q, p ≠ 0 →
      (N - 1) * t - m ≤ univ.sup (fun i ↦ (p.val i).natDegree)) :
    Module.finrank ℚ Q ≤ (t + m + 1) * Module.finrank ℚ W := by
  refine (finrank_le_tailCoefficientWindow ?_ hupper hlower).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro p j
    exact hW p (vectorCoeff_mem_orbitSpan a p.val j)
  · rw [Nat.sub_mul, Nat.one_mul]
    omega

end Differential

namespace Differential

open Finset

variable {α β κ : Type*}

/-- The integral origin jet of `X^j/j!` for the scalar operator `∂+a`. -/
def originJetEntry (a : ℤ) (k j : ℕ) : ℤ :=
  if j ≤ k then (k.choose j : ℤ) * a ^ (k - j) else 0

theorem eval_origin_dividedPower (a u : ℤ) (k j : ℕ) :
    ((operator (a : ℚ))^[k]
        (Polynomial.monomial j ((u : ℚ) / (j.factorial : ℚ)))).eval 0 =
      (originJetEntry a k j : ℚ) * (u : ℚ) := by
  let c : ℚ := (u : ℚ) / (j.factorial : ℚ)
  let p : Polynomial ℚ := Polynomial.monomial j c
  change ((operator (a : ℚ))^[k] p).eval 0 = _
  have he := PowerSeries.constantCoeff_iterate_derivative (exponential (a : ℚ) * (p : Series)) k
  rw [iterate_derivative_exponential_mul, map_mul, exponential_const, one_mul,
    Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero] at he
  rw [he]
  rw [show (p : Series) = PowerSeries.C c * PowerSeries.X ^ j by
    rw [show p = Polynomial.C c * Polynomial.X ^ j from
      Polynomial.C_mul_X_pow_eq_monomial.symm, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X]]
  rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
  by_cases h : j ≤ k
  · simp only [h, ite_true, originJetEntry, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      PowerSeries.coeff_mul_C, exponential_coeff, c]
    rw [Nat.cast_choose ℚ h]
    have h₁ : (j.factorial : ℚ) ≠ 0 := by positivity
    have h₂ : ((k - j).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · simp [h, originJetEntry]

/-- The coefficient array indexes a basis vector and a divided power. -/
noncomputable def dividedPowerPolynomial [Fintype β] (d : ℕ) (u : β → α → ℤ) :
    (β × Fin (d + 1) → ℚ) →ₗ[ℚ] (α → Polynomial ℚ) :=
  ∑ column : β × Fin (d + 1), (LinearMap.proj column).smulRight
    (fun i ↦ Polynomial.monomial column.2.val ((u column.1 i : ℚ) / column.2.val.factorial))

theorem dividedPowerPolynomial_apply [Fintype β] (d : ℕ) (u : β → α → ℤ)
    (c : β × Fin (d + 1) → ℚ) (i : α) :
    dividedPowerPolynomial d u c i =
      ∑ column : β × Fin (d + 1), c column • Polynomial.monomial column.2.val
        ((u column.1 i : ℚ) / column.2.val.factorial) := by
  simp [dividedPowerPolynomial]

theorem dividedPowerPolynomial_natDegree_le [Fintype β] (d : ℕ) (u : β → α → ℤ)
    (c : β × Fin (d + 1) → ℚ) (i : α) : (dividedPowerPolynomial d u c i).natDegree ≤ d := by
  rw [dividedPowerPolynomial_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro col _
  exact (Polynomial.natDegree_smul_le (c col) _).trans
    ((Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ col.2.isLt))

theorem dividedPowerPolynomial_coeff [Fintype β] (d : ℕ) (u : β → α → ℤ)
    (c : β × Fin (d + 1) → ℚ) (j : Fin (d + 1)) (i : α) :
    (dividedPowerPolynomial d u c i).coeff j.val =
      ∑ l, c (l, j) * ((u l i : ℚ) / j.val.factorial) := by
  rw [dividedPowerPolynomial_apply, Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_eq_single j]
  · simp [Polynomial.coeff_monomial]
  · intro k hk
    have hkj : k.val ≠ j.val := fun he ↦ hk (Fin.ext he)
    simp [Polynomial.coeff_monomial, hkj]

theorem dividedPowerPolynomial_injective [Fintype β] (d : ℕ) (u : β → α → ℤ)
    (hu : LinearIndependent ℚ (fun l i ↦ (u l i : ℚ))) :
    Function.Injective (dividedPowerPolynomial d u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  funext col
  let scalars (l : β) := c (l, col.2) / (col.2.val.factorial : ℚ)
  have h : ∑ l, scalars l • (fun i ↦ (u l i : ℚ)) = 0 := by
    funext i
    have hcoeff := congrArg (fun p : α → Polynomial ℚ ↦ (p i).coeff col.2.val) hc
    rw [dividedPowerPolynomial_coeff] at hcoeff
    simp only [Pi.zero_apply, scalars]
    change (∑ l, c (l, col.2) * ((u l i : ℚ) / col.2.val.factorial)) = 0 at hcoeff
    simpa [div_mul_eq_mul_div, mul_div_assoc] using hcoeff
  have hsc := Fintype.linearIndependent_iff.mp hu scalars h col.1
  exact (div_eq_zero_iff.mp hsc).resolve_right (by positivity)

theorem vectorCoeff_dividedPowerPolynomial_mem [Fintype β] (d : ℕ) (u : β → α → ℤ)
    (c : β × Fin (d + 1) → ℚ) (W : Submodule ℚ (α → ℚ))
    (hu : ∀ l, (fun i ↦ (u l i : ℚ)) ∈ W) (j : ℕ) :
    vectorCoeff (dividedPowerPolynomial d u c) j ∈ W := by
  by_cases hj : j ≤ d
  · let k : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have he : vectorCoeff (dividedPowerPolynomial d u c) j =
        ∑ l, (c (l, k) / (j.factorial : ℚ)) • (fun i ↦ (u l i : ℚ)) := by
      funext i
      simpa [vectorCoeff, k, div_mul_eq_mul_div, mul_div_assoc] using
        (dividedPowerPolynomial_coeff d u c k i)
    rw [he]
    exact W.sum_mem fun l _ ↦ W.smul_mem _ (hu l)
  · have he : vectorCoeff (dividedPowerPolynomial d u c) j = 0 := by
      funext i
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((dividedPowerPolynomial_natDegree_le d u c i).trans_lt (Nat.lt_of_not_ge hj))
    rw [he]
    exact W.zero_mem

/-- Rows are the origin jets demanded by the weights and columns are the divided-power variables. -/
def originConstraintMatrix [Fintype α] (d S : ℕ) (a : α → ℤ) (u : β → α → ℤ)
    (f : κ → α → ℤ) (b : κ → ℕ) :
    Matrix (Σ j : κ, Fin (S * b j)) (β × Fin (d + 1)) ℤ :=
  fun row col ↦ ∑ i, f row.1 i * (originJetEntry (a i) row.2.val col.2.val * u col.1 i)

theorem originConstraint_rows [Fintype κ] (S : ℕ) (b : κ → ℕ) :
    Fintype.card (Σ j : κ, Fin (S * b j)) = S * ∑ j, b j := by
  simp [Fintype.card_sigma, mul_sum]

theorem originConstraint_columns [Fintype β] (d : ℕ) :
    Fintype.card (β × Fin (d + 1)) = Fintype.card β * (d + 1) := by simp

private noncomputable def polynomialOperatorMap (a : ℚ) : Module.End ℚ (Polynomial ℚ) :=
  Polynomial.derivative + a • 1

private theorem operator_iterate_eval_sum {γ : Type*} (a x : ℚ) (k : ℕ)
    (s : Finset γ) (c : γ → ℚ) (p : γ → Polynomial ℚ) :
    ((operator a)^[k] (∑ i ∈ s, c i • p i)).eval x =
      ∑ i ∈ s, c i * ((operator a)^[k] (p i)).eval x := by
  let D := polynomialOperatorMap a
  have hD : (D : Polynomial ℚ → Polynomial ℚ) = operator a := by
    funext q
    rfl
  simp_rw [← hD, ← pow_apply_eq_iterate, map_sum, map_smul]
  change (Polynomial.evalRingHom x) (∑ i ∈ s, c i • ((D ^ k) (p i))) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.eval_smul, smul_eq_mul]

theorem originConstraint_mulVec [Fintype α] [Fintype β] (d S : ℕ) (a : α → ℤ) (u : β → α → ℤ)
    (f : κ → α → ℤ) (b : κ → ℕ) (c : β × Fin (d + 1) → ℚ)
    (row : Σ j : κ, Fin (S * b j)) :
    ((originConstraintMatrix d S a u f b).map (Int.castRingHom ℚ)).mulVec c row =
      ∑ i, (f row.1 i : ℚ) * vectorJet (fun i ↦ (a i : ℚ))
        (dividedPowerPolynomial d u c) row.2.val 0 i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, originConstraintMatrix,
    map_sum, map_mul, sum_mul, vectorJet, vectorOperator_iterate_apply,
    dividedPowerPolynomial_apply, operator_iterate_eval_sum, eval_origin_dividedPower, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  refine sum_congr rfl fun col _ ↦ ?_
  change (f row.1 i : ℚ) * ((originJetEntry (a i) row.2.val col.2.val : ℚ) *
      (u col.1 i : ℚ)) * c col = _
  ring

/-- The rational kernel is exactly the system of origin vanishing equations. -/
theorem originConstraint_kernel_iff [Fintype α] [Fintype β] (d S : ℕ) (a : α → ℤ)
    (u : β → α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ) (c : β × Fin (d + 1) → ℚ) :
    ((originConstraintMatrix d S a u f b).map (Int.castRingHom ℚ)).mulVec c = 0 ↔
      ∀ j k, k < S * b j → ∑ i, (f j i : ℚ) *
        vectorJet (fun i ↦ (a i : ℚ)) (dividedPowerPolynomial d u c) k 0 i = 0 := by
  constructor
  · intro h j k hk
    rw [← originConstraint_mulVec d S a u f b c ⟨j, ⟨k, hk⟩⟩, h]
    rfl
  · intro h
    funext row
    rw [originConstraint_mulVec, h row.1 row.2.val row.2.isLt]
    rfl

private theorem originJetEntry_abs_le (a G : ℤ) (ha : |a| ≤ G) (k j : ℕ) :
    |originJetEntry a k j| ≤ (G + 1) ^ k := by
  have hG : 0 ≤ G := (abs_nonneg a).trans ha
  by_cases hj : j ≤ k
  · simp only [originJetEntry, hj, ite_true, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k.choose j : ℤ)), abs_pow]
    calc
      _ ≤ (k.choose j : ℤ) * G ^ (k - j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _) (by positivity)
      _ = (1 : ℤ) ^ j * G ^ (k - j) * k.choose j := by simp [mul_comm]
      _ ≤ ∑ l ∈ range (k + 1), (1 : ℤ) ^ l * G ^ (k - l) * k.choose l :=
        single_le_sum (f := fun l : ℕ ↦ (1 : ℤ) ^ l * G ^ (k - l) * k.choose l)
          (fun l _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
      _ = _ := by rw [← add_pow, add_comm]
  · simp [originJetEntry, hj, pow_nonneg (by linarith : 0 ≤ G + 1)]

/-- Entry bound from the row one-norm, basis height, and diagonal bound. -/
theorem originConstraint_entry_abs_le [Fintype α] (d S : ℕ) (a : α → ℤ)
    (u : β → α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ)
    (row : Σ j : κ, Fin (S * b j)) (col : β × Fin (d + 1)) (F E G : ℤ)
    (hF : ∑ i, |f row.1 i| ≤ F) (hE : ∀ i, |u col.1 i| ≤ E)
    (hE₀ : 0 ≤ E) (hG : ∀ i, |a i| ≤ G) (hG₀ : 0 ≤ G) :
    |originConstraintMatrix d S a u f b row col| ≤ F * E * (G + 1) ^ row.2.val := by
  let P := (G + 1) ^ row.2.val
  have hP : 0 ≤ P := pow_nonneg (by linarith) _
  calc
    _ ≤ ∑ i, |f row.1 i * (originJetEntry (a i) row.2.val col.2.val * u col.1 i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |f row.1 i| * (P * E) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (originJetEntry_abs_le _ _ (hG i) _ _) (hE i) (abs_nonneg _) hP) (abs_nonneg _)
    _ = (∑ i, |f row.1 i|) * (P * E) := by rw [sum_mul]
    _ ≤ F * (P * E) := mul_le_mul_of_nonneg_right hF (mul_nonneg hP hE₀)
    _ = _ := by dsimp [P]; ring

end Differential

namespace Differential

section OriginSpace

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]

/-- The integral coordinate columns of the ambient space. -/
def integralCoordinateColumn (i j : α) : ℤ := if i = j then 1 else 0

private theorem integralCoordinateColumn_linearIndependent :
    LinearIndependent ℚ (fun i j : α => (integralCoordinateColumn i j : ℚ)) := by
  convert (Pi.basisFun ℚ α).linearIndependent using 1
  ext i j
  simp [integralCoordinateColumn, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- All ambient auxiliary polynomials satisfying the origin conditions and the degree bound. -/
noncomputable def originSolutionSpace (d S : ℕ) (a : α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ) :
    Submodule ℚ (α → Polynomial ℚ) :=
  (LinearMap.ker ((originConstraintMatrix d S a integralCoordinateColumn f b).map
    (Int.castRingHom ℚ)).mulVecLin).map (dividedPowerPolynomial d integralCoordinateColumn)

private theorem dividedPowerPolynomial_coordinate_reconstruct (d : ℕ)
    (p : α → Polynomial ℚ) (hp : ∀ i, (p i).natDegree ≤ d) :
    dividedPowerPolynomial d integralCoordinateColumn
      (fun col : α × Fin (d + 1) => (col.2.val.factorial : ℚ) * (p col.1).coeff col.2.val) = p := by
  classical
  funext i
  ext j
  by_cases hj : j ≤ d
  · let k : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    change (dividedPowerPolynomial d integralCoordinateColumn _ i).coeff k.val = (p i).coeff k.val
    rw [dividedPowerPolynomial_coeff, Finset.sum_eq_single i]
    · simp [integralCoordinateColumn]
      field_simp
    · intro l _ hl
      simp [integralCoordinateColumn, hl]
    · simp
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt ((dividedPowerPolynomial_natDegree_le
      d integralCoordinateColumn _ i).trans_lt (Nat.lt_of_not_ge hj))).trans
      (Polynomial.coeff_eq_zero_of_natDegree_lt ((hp i).trans_lt (Nat.lt_of_not_ge hj))).symm

theorem dividedPowerPolynomial_coordinate_coeff (d : ℕ)
    (v : α × Fin (d + 1) → ℚ) (j : Fin (d + 1)) (i : α) :
    (dividedPowerPolynomial d integralCoordinateColumn v i).coeff j.val =
      v (i, j) / (j.val.factorial : ℚ) := by
  classical
  rw [dividedPowerPolynomial_coeff, Finset.sum_eq_single i]
  · simp [integralCoordinateColumn, div_eq_mul_inv]
  · intro l _ hl
    simp [integralCoordinateColumn, hl]
  · simp

omit [Fintype κ] in
theorem mem_originSolutionSpace (d S : ℕ) (a : α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ)
    (p : α → Polynomial ℚ) : p ∈ originSolutionSpace d S a f b ↔
      (∀ i, (p i).natDegree ≤ d) ∧
      ∀ j k, k < S * b j → rowForm (fun i => (f j i : ℚ))
        (vectorJet (fun i => (a i : ℚ)) p k 0) = 0 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨dividedPowerPolynomial_natDegree_le _ _ _,
      fun j k hk => by
        rw [rowForm_apply]
        exact (originConstraint_kernel_iff d S a integralCoordinateColumn f b c).mp hc j k hk⟩
  · rintro ⟨hdeg, hjet⟩
    let c : α × Fin (d + 1) → ℚ :=
      fun col => (col.2.val.factorial : ℚ) * (p col.1).coeff col.2.val
    have he := dividedPowerPolynomial_coordinate_reconstruct d p hdeg
    refine ⟨c, ?_, he⟩
    apply (originConstraint_kernel_iff d S a integralCoordinateColumn f b c).mpr
    intro j k hk
    simpa only [c, he, ← rowForm_apply] using hjet j k hk

end OriginSpace

end Differential

/-- The ambient kernel at the minimum slope recovers the full minimizer given the
dimension bound from the restricted kernel. -/
theorem ambient_origin_orbits_span {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]
    (a : α → ℕ) (f : κ → α → ℤ) (b : κ → ℕ) (B num den t : ℕ)
    (hd : 0 < den) (hdm : den ≤ Fintype.card α) (ht : startingScale (Fintype.card α) ≤ t)
    (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range fun j => Differential.rowForm
      (fun i => (f j i : ℚ))) = ⊤)
    (U : Submodule ℚ (α → ℚ)) (hU : U ≠ ⊥)
    (hmin : ∀ W : Submodule ℚ (α → ℚ), Stable (diagonal a) W → W ≠ ⊥ →
      (num : ℚ) / den ≤ slope (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b B W)
    (hmax : ∀ W : Submodule ℚ (α → ℚ), Stable (diagonal a) W → W ≠ ⊥ →
      slope (fun j => Differential.rowForm (fun i => (f j i : ℚ))) b B W = (num : ℚ) / den →
      W ≤ U) :
    let m := Fintype.card α
    let R := originMultiplier m den
    let N := degreeMultiplier m num
    let Q := Differential.originSolutionSpace (N * t) (R * t) (fun i => -(a i : ℤ)) f b
    finrank ℚ U * (t + 1) ≤ finrank ℚ Q →
      (⨆ p : Q, Differential.orbitSpan (fun i => -(a i : ℚ)) p.val) = U := by
  let m := Fintype.card α
  let R := originMultiplier m den
  let N := degreeMultiplier m num
  let Q := Differential.originSolutionSpace (N * t) (R * t) (fun i => -(a i : ℤ)) f b
  let W := ⨆ p : Q, Differential.orbitSpan (fun i => -(a i : ℚ)) p.val
  let r := finrank ℚ U
  dsimp only
  intro hdim
  change r * (t + 1) ≤ finrank ℚ Q at hdim
  change W = U
  have hm : 0 < m := lt_of_lt_of_le hd hdm
  have ht₀ : 0 < t := (show 0 < startingScale m by simp only [startingScale, Nat.pow_eq]; positivity).trans_le ht
  have hconditions (p : Q) := (Differential.mem_originSolutionSpace _ _ _ _ _ _).mp p.property
  have hcase (p : Q) (hp : p ≠ 0) :=
    origin_solution_at_minimal_slope a p.val (fun h => hp (Subtype.ext h))
      (fun j i => (f j i : ℚ)) b B num den t hd hdm ht₀ hb hspan (hconditions p).1
      (by simpa only [Int.cast_neg, Int.cast_natCast] using (hconditions p).2) U hmin hmax
  have hle : W ≤ U := by
    apply iSup_le
    intro p
    by_cases hp : p = 0
    · simp [hp, Differential.orbitSpan]
      exact U.zero_mem
    · exact (hcase p hp).1
  apply le_antisymm hle
  by_contra hnot
  have hlt : W < U := lt_of_le_not_ge hle hnot
  have hdimW : finrank ℚ W ≤ r - 1 := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hup : finrank ℚ Q ≤ (t + m + 1) * finrank ℚ W :=
    Differential.finrank_le_orbitSpan_tailWindow (fun i => -(a i : ℚ)) N t m
      (fun p => le_iSup (fun p : Q => Differential.orbitSpan (fun i => -(a i : ℚ)) p.val) p)
      (fun p => (hconditions p).1) (fun p hp => (hcase p hp).2.1)
  have hr : 0 < r := Nat.pos_of_ne_zero fun he => hU ((Submodule.finrank_eq_zero).mp he)
  have hrm : r ≤ m := by simpa [r, m] using U.finrank_le
  have hgap := proper_subspace_dimension_gap hr hrm ht
  have htotal := hdim.trans (hup.trans (Nat.mul_le_mul_left _ hdimW))
  rw [mul_comm (t + m + 1)] at htotal
  omega


open scoped BigOperators Matrix Nat
open Matrix Module

noncomputable section

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

private theorem exists_pivot_minor (A : Matrix ρ ι ℚ) :
    ∃ (r : ℕ) (rows : Fin r → ρ) (cols : Fin r → ι), Function.Injective cols ∧
      (A.submatrix rows cols).det ≠ 0 ∧
      LinearMap.range (A.submatrix id cols).mulVecLin = LinearMap.range A.mulVecLin := by
  let r := finrank ℚ (Submodule.span ℚ (Set.range A.col))
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.col)
  choose cols hcols using hf
  let P : Matrix ρ (Fin r) ℚ := A.submatrix id cols
  have hP : P.col = f := funext hcols
  have hPli : LinearIndependent ℚ P.col := hP.symm ▸ hli
  have hspans : LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hP, hspan]
  have hProw : finrank ℚ (Submodule.span ℚ (Set.range P.row)) = r := by
    rw [Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_col,
      finrank_span_eq_card hPli, Fintype.card_fin]
  obtain ⟨g, hg, _, hgLI⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range P.row)
  choose rows hrows using hg
  let e := finCongr hProw.symm
  let B : Matrix (Fin r) (Fin r) ℚ := A.submatrix (rows ∘ e) cols
  have hBrow : B.row = g ∘ e := funext fun i => hrows (e i)
  have hBLI : LinearIndependent ℚ B.row := hBrow.symm ▸ hgLI.comp e e.injective
  have hBunit := Matrix.linearIndependent_row_iff_isUnit.mp hBLI
  exact ⟨r, rows ∘ e, cols, fun _ _ h => hli.injective (by rw [← hP]; exact congrArg A.col h),
    ((Matrix.isUnit_iff_isUnit_det B).mp hBunit).ne_zero, hspans⟩

private theorem det_abs_le_entry_bound {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) {H : ℤ}
    (hB : ∀ i j, |B i j| ≤ H) : |B.det| ≤ (r ! : ℤ) * H ^ r := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), H ^ r := by
      apply Finset.sum_le_sum
      intro σ hσ
      change |(Equiv.Perm.sign σ : ℤ) * ∏ i, B (σ i) i| ≤ H ^ r
      have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> rw [h] <;> norm_num
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin r, H := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB _ _)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

private theorem cramer_abs_le_entry_bound {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℤ) {H : ℤ} (hB : ∀ i j, |B i j| ≤ H)
    (hb : ∀ i, |b i| ≤ H) (k : Fin r) : |B.cramer b k| ≤ (r ! : ℤ) * H ^ r := by
  rw [Matrix.cramer_apply]
  apply det_abs_le_entry_bound
  intro i j
  by_cases h : j = k
  · simpa [Matrix.updateCol_apply, h] using hb i
  · simpa [Matrix.updateCol_apply, h] using hB i j

/-- Rational vectors obtained from integral kernel vectors of sup height at most `E`. -/
def boundedIntegerKernel (A : Matrix ρ ι ℤ) (E : ℤ) : Set (ι → ℚ) :=
  {v | ∃ w : ι → ℤ, A *ᵥ w = 0 ∧ (∀ i, |w i| ≤ E) ∧ v = fun i => (w i : ℚ)}

local notation "rat" => Int.castRingHom ℚ

private theorem map_rat_smul {m n : Type*} (A : Matrix m n ℤ) (d : ℤ) :
    (d • A).map rat = (d : ℚ) • A.map rat := Matrix.map_smul' _ _ _ (map_mul rat)

/-- An integer matrix with entries bounded by `H` has a rational kernel spanned by integral
kernel vectors of sup height at most `n! H^n`, where `n` is the number of columns. -/
theorem rational_kernel_span_bounded_integer (A : Matrix ρ ι ℤ) (H : ℤ)
    (hH : 1 ≤ H) (hA : ∀ i j, |A i j| ≤ H) :
    LinearMap.ker (A.map rat).mulVecLin =
      Submodule.span ℚ (boundedIntegerKernel A (((Fintype.card ι)! : ℤ) * H ^ Fintype.card ι)) := by
  classical
  let AQ := A.map rat
  obtain ⟨r, rows, cols, hcols, hminor, hrange⟩ := exists_pivot_minor AQ
  let P := A.submatrix id cols
  let B := A.submatrix rows cols
  let Arows := A.submatrix rows id
  let d := B.det
  let CP : Matrix (Fin r) ι ℤ := Matrix.of fun i j => B.cramer (Arows.col j) i
  let E : Matrix ι (Fin r) ℤ := Matrix.of fun i j => if cols j = i then 1 else 0
  let Z : Matrix ι ι ℤ := d • 1 - E * CP
  have hBdet : (B.map rat).det ≠ 0 := hminor
  have hd : (d : ℚ) ≠ 0 := by
    have hmap : (d : ℚ) = (B.map rat).det := (Int.castRingHom ℚ).map_det B
    exact hmap ▸ hBdet
  have hBinj : Function.Injective (B.map rat).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hBdet))
  have hBC : B * CP = d • Arows := by
    ext i j
    exact congrFun (Matrix.mulVec_cramer B (Arows.col j)) i
  have hBCQ : B.map rat * CP.map rat = (d : ℚ) • Arows.map rat := by
    rw [← Matrix.map_mul, hBC, map_rat_smul]
  have hPC : P * CP = d • A := by
    ext i j
    have hj : AQ.col j ∈ LinearMap.range (P.map rat).mulVecLin := by
      change _ ∈ LinearMap.range (AQ.submatrix id cols).mulVecLin
      rw [hrange, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨u, hu⟩ := hj
    have huRows : B.map rat *ᵥ u = (Arows.map rat).col j :=
      funext fun k => congrFun hu (rows k)
    have hC : (CP.map rat).col j = (d : ℚ) • u := by
      apply hBinj
      rw [Matrix.mulVec_smul, huRows, ← Matrix.col_mul_eq_mulVec_col, hBCQ]
      rfl
    have hPCcol : (P.map rat * CP.map rat).col j = (d : ℚ) • AQ.col j := by
      rw [Matrix.col_mul_eq_mulVec_col, hC, Matrix.mulVec_smul, ← Matrix.mulVecLin_apply, hu]
    rw [← Matrix.map_mul] at hPCcol
    exact_mod_cast (show ((P * CP) i j : ℚ) = (d : ℚ) * (A i j : ℚ) from congrFun hPCcol i)
  have hE (k : Fin r) : E.col k = Pi.single (cols k) 1 := by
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
    change A * (d • 1 - E * CP) = 0
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hAE, hPC, sub_self]
  have hZE (k : Fin r) : Z.col (cols k) = 0 := by
    have hCP : CP.col (cols k) = Pi.single k d := Matrix.cramer_row_self _ _ k (fun _ => rfl)
    have hProd : (E * CP).col (cols k) = d • E.col k := by
      rw [Matrix.col_mul_eq_mulVec_col, hCP, Matrix.mulVec_single]
      ext i
      exact mul_comm _ _
    have hOne : (1 : Matrix ι ι ℤ).col (cols k) = E.col k := by
      rw [hE]
      ext i
      by_cases h : i = cols k <;> simp [Matrix.col_apply, h]
    ext i
    change d * (1 : Matrix ι ι ℤ) i (cols k) - (E * CP) i (cols k) = 0
    exact sub_eq_zero.mpr (congrFun (show d • (1 : Matrix ι ι ℤ).col (cols k) =
      (E * CP).col (cols k) by rw [hOne, hProd]) i)
  have hECPivot (k : Fin r) (j : ι) : (E * CP) (cols k) j = CP k j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [E]
    · intro l hl hne
      have hne' : cols l ≠ cols k := fun heq => hne (hcols heq)
      simp [E, hne']
    · simp
  have hECFree (i j : ι) (hi : i ∉ Set.range cols) : (E * CP) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hi' : cols k ≠ i := fun h => hi ⟨k, h⟩
    simp [E, hi']
  have hDB : |d| ≤ (r ! : ℤ) * H ^ r := det_abs_le_entry_bound B fun i j => hA _ _
  have hCB (k : Fin r) (j : ι) : |CP k j| ≤ (r ! : ℤ) * H ^ r :=
    cramer_abs_le_entry_bound B (Arows.col j) (fun _ _ => hA _ _) (fun _ => hA _ _) k
  have hZheight (i j : ι) : |Z i j| ≤ (r ! : ℤ) * H ^ r := by
    by_cases hj : j ∈ Set.range cols
    · obtain ⟨k, rfl⟩ := hj
      have hzij : Z i (cols k) = 0 := congrFun (hZE k) i
      rw [hzij, abs_zero]
      positivity
    · by_cases hi : i ∈ Set.range cols
      · obtain ⟨k, rfl⟩ := hi
        have hne : cols k ≠ j := fun he => hj ⟨k, he⟩
        change |d * (1 : Matrix ι ι ℤ) (cols k) j - (E * CP) (cols k) j| ≤ _
        simpa [hne, hECPivot] using hCB k j
      · rw [show Z i j = d * (1 : Matrix ι ι ℤ) i j - (E * CP) i j from rfl, hECFree i j hi]
        by_cases h : i = j
        · rw [Matrix.one_apply, ite_eq_left h, mul_one, sub_zero]
          exact hDB
        · rw [Matrix.one_apply, ite_eq_right h, mul_zero, sub_zero, abs_zero]
          positivity
  let n := Fintype.card ι
  let height : ℤ := (n ! : ℤ) * H ^ n
  have hrn : r ≤ n := by simpa [n] using Fintype.card_le_of_injective cols hcols
  have hHeight : (r ! : ℤ) * H ^ r ≤ height := by
    dsimp [height]
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hrn) (pow_le_pow_right₀ hH hrn)
      (pow_nonneg (by omega) _) (Int.natCast_nonneg _)
  let ZQ := Z.map rat
  have hZQ : ZQ = (d : ℚ) • 1 - E.map rat * CP.map rat := by
    change (d • (1 : Matrix ι ι ℤ) - E * CP).map rat = _
    rw [Matrix.map_sub _ (map_sub rat), map_rat_smul, Matrix.map_mul]
    simp
  have hZcols : Set.range ZQ.col ⊆ boundedIntegerKernel A height := by
    rintro _ ⟨j, rfl⟩
    refine ⟨Z.col j, ?_, fun i => (hZheight i j).trans hHeight, rfl⟩
    rw [← Matrix.col_mul_eq_mulVec_col, hAZ]
    rfl
  change LinearMap.ker AQ.mulVecLin = Submodule.span ℚ (boundedIntegerKernel A height)
  apply le_antisymm
  · intro v hv
    have hv0 : AQ *ᵥ v = 0 := hv
    have hCPv : CP.map rat *ᵥ v = 0 := by
      apply hBinj
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hBCQ, Matrix.smul_mulVec]
      rw [show Arows.map rat *ᵥ v = 0 from funext fun k => congrFun hv0 (rows k), smul_zero]
    have hzv : ZQ *ᵥ v = (d : ℚ) • v := by
      rw [hZQ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hCPv, Matrix.mulVec_zero, sub_zero]
    have hzmem : ZQ *ᵥ v ∈ Submodule.span ℚ (boundedIntegerKernel A height) := by
      apply Submodule.span_mono hZcols
      rw [← Matrix.range_mulVecLin]
      exact ⟨v, rfl⟩
    rw [hzv] at hzmem
    simpa [inv_smul_smul₀ hd] using
      (Submodule.span ℚ (boundedIntegerKernel A height)).smul_mem (d : ℚ)⁻¹ hzmem
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, _, rfl⟩
    change AQ *ᵥ (fun i => (w i : ℚ)) = 0
    ext i
    change (A.map rat *ᵥ (rat ∘ w)) i = 0
    rw [← (Int.castRingHom ℚ).map_mulVec A w i, hw]
    rfl

/-- The rational kernel has a basis of integral vectors attaining the same height bound. -/
theorem exists_bounded_integer_kernel_basis (A : Matrix ρ ι ℤ) (H : ℤ)
    (hH : 1 ≤ H) (hA : ∀ i j, |A i j| ≤ H) :
    let K := LinearMap.ker (A.map rat).mulVecLin
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ k,
      (b k : ι → ℚ) ∈ boundedIntegerKernel A (((Fintype.card ι)! : ℤ) * H ^ Fintype.card ι) := by
  intro K
  let S := boundedIntegerKernel A (((Fintype.card ι)! : ℤ) * H ^ Fintype.card ι)
  have hK : K = Submodule.span ℚ S := rational_kernel_span_bounded_integer A H hH hA
  obtain ⟨f, hf, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  let e := finCongr (congrArg (fun L : Submodule ℚ (ι → ℚ) => finrank ℚ L) hK)
  let g : Fin (finrank ℚ K) → K := fun k => ⟨f (e k), hK.ge (Submodule.subset_span (hf (e k)))⟩
  have hg : LinearIndependent ℚ g := LinearIndependent.of_comp K.subtype (hli.comp e e.injective)
  let b := basisOfLinearIndependentOfCardEqFinrank' g hg (Fintype.card_fin _)
  refine ⟨b, fun k => ?_⟩
  have hb : (b k : ι → ℚ) = f (e k) := by simp [b, g]
  rw [hb]
  exact hf (e k)

end

namespace Differential

open Finset

variable {α β : Type*}

@[simp] theorem diagonalOperator_pow_apply (a v : α → ℚ) (n : ℕ) (i : α) :
    ((diagonalOperator a ^ n) v) i = a i ^ n * v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change a i * ((diagonalOperator a ^ n) v) i = _
    rw [ih, pow_succ', mul_assoc]

/-- Cayley–Hamilton truncates every diagonal orbit at the ambient dimension. -/
theorem span_diagonalOrbit_eq_span_bounded [Fintype α] (a : α → ℚ) (v : β → α → ℚ) :
    Submodule.span ℚ (Set.range fun jk : β × ℕ ↦ (diagonalOperator a ^ jk.2) (v jk.1)) =
    Submodule.span ℚ (Set.range fun jk : β × Fin (Fintype.card α) ↦
      (diagonalOperator a ^ jk.2.val) (v jk.1)) := by
  classical
  let A := diagonalOperator a
  let W := Submodule.span ℚ (Set.range fun jk : β × Fin (Fintype.card α) ↦
    (A ^ jk.2.val) (v jk.1))
  apply le_antisymm
  · change Submodule.span ℚ (Set.range fun jk : β × ℕ ↦ (A ^ jk.2) (v jk.1)) ≤ W
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, k⟩, rfl⟩
    change (A ^ k) (v j) ∈ W
    by_cases ha : Fintype.card α = 0
    · let _ : IsEmpty α := Fintype.card_eq_zero_iff.mp ha
      have hzero : (A ^ k) (v j) = 0 := funext fun i ↦ isEmptyElim i
      rw [hzero]
      exact W.zero_mem
    · have hdeg : A.charpoly.natDegree = Fintype.card α := by
        rw [LinearMap.charpoly_natDegree, Module.finrank_pi]
      have hone : A.charpoly ≠ 1 := by
        intro h
        rw [h, Polynomial.natDegree_one] at hdeg
        exact ha hdeg.symm
      have hr := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k)
        A.charpoly_monic hone
      rw [hdeg] at hr
      rw [A.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hr, LinearMap.sum_apply]
      exact W.sum_mem fun l hl ↦ W.smul_mem _ (Submodule.subset_span
        ⟨(j, ⟨l, mem_range.mp hl⟩), rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, k⟩, rfl⟩
    exact Submodule.subset_span ⟨(j, k.val), rfl⟩

/-- The coefficient-orbit span needs only the first ambient-dimension-many powers. -/
theorem orbitSpan_eq_span_bounded [Fintype α] (a : α → ℚ) (p : α → Polynomial ℚ) :
    orbitSpan a p = Submodule.span ℚ (Set.range fun jk : ℕ × Fin (Fintype.card α) ↦
      (diagonalOperator a ^ jk.2.val) (vectorCoeff p jk.1)) := by
  rw [← span_diagonalOrbit_eq_span_bounded]
  unfold orbitSpan
  congr 1
  ext w
  constructor
  · rintro ⟨⟨k, j⟩, rfl⟩
    exact ⟨(j, k), by funext i; simp [vectorCoeff]⟩
  · rintro ⟨⟨j, k⟩, rfl⟩
    exact ⟨(k, j), by funext i; simp [vectorCoeff]⟩

/-- An orbit generator with integral coordinates. -/
def integerOrbit (a : α → ℤ) (v : β → α → ℤ) (j : β) (k : ℕ) : α → ℤ :=
  fun i ↦ a i ^ k * v j i

theorem integerOrbit_cast (a : α → ℤ) (v : β → α → ℤ) (j : β) (k : ℕ) :
    (fun i ↦ (integerOrbit a v j k i : ℚ)) =
      (diagonalOperator (fun i ↦ (a i : ℚ)) ^ k) (fun i ↦ (v j i : ℚ)) := by
  funext i
  simp [integerOrbit]

theorem span_integerOrbit_eq_span_bounded [Fintype α] (a : α → ℤ) (v : β → α → ℤ) :
    Submodule.span ℚ (Set.range fun jk : β × ℕ ↦ fun i ↦ (integerOrbit a v jk.1 jk.2 i : ℚ)) =
    Submodule.span ℚ (Set.range fun jk : β × Fin (Fintype.card α) ↦
      fun i ↦ (integerOrbit a v jk.1 jk.2.val i : ℚ)) := by
  have hl : (fun jk : β × ℕ ↦ fun i ↦ (integerOrbit a v jk.1 jk.2 i : ℚ)) =
      (fun jk : β × ℕ ↦ (diagonalOperator (fun i ↦ (a i : ℚ)) ^ jk.2)
        (fun i ↦ (v jk.1 i : ℚ))) := funext fun jk ↦ integerOrbit_cast a v jk.1 jk.2
  have hr : (fun jk : β × Fin (Fintype.card α) ↦ fun i ↦ (integerOrbit a v jk.1 jk.2.val i : ℚ)) =
      (fun jk : β × Fin (Fintype.card α) ↦ (diagonalOperator (fun i ↦ (a i : ℚ)) ^ jk.2.val)
        (fun i ↦ (v jk.1 i : ℚ))) := funext fun jk ↦ integerOrbit_cast a v jk.1 jk.2.val
  rw [hl, hr]
  exact span_diagonalOrbit_eq_span_bounded (fun i : α ↦ (a i : ℚ))
    (fun j : β ↦ fun i : α ↦ (v j i : ℚ))

/-- A short orbit multiplies the input height by at most `(G+1)^m`. -/
theorem integerOrbit_height_le (a : α → ℤ) (v : β → α → ℤ) (G H m : ℕ)
    (ha : ∀ i, |a i| ≤ (G : ℤ)) (hv : ∀ j i, |v j i| ≤ (H : ℤ))
    (j : β) (k : ℕ) (hk : k ≤ m) (i : α) :
    |integerOrbit a v j k i| ≤ ((G : ℤ) + 1) ^ m * (H : ℤ) := by
  rw [integerOrbit, abs_mul, abs_pow]
  have ha' : |a i| ≤ (G : ℤ) + 1 := (ha i).trans (by omega)
  have hp := (pow_le_pow_left₀ (abs_nonneg _) ha' k).trans
    (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (G : ℤ) + 1) hk)
  exact mul_le_mul hp (hv j i) (abs_nonneg _) (by positivity)

/-- A rational span of integral generators has a rational basis contained in those generators. -/
theorem exists_integral_basis_of_span [Fintype α] (v : β → α → ℤ) (H : ℤ)
    (hv : ∀ j i, |v j i| ≤ H) :
    let W := Submodule.span ℚ (Set.range fun j ↦ fun i ↦ (v j i : ℚ))
    ∃ b : Module.Basis (Fin (Module.finrank ℚ W)) ℚ W,
      ∃ u : Fin (Module.finrank ℚ W) → α → ℤ,
        (∀ j i, ((b j).val i) = (u j i : ℚ)) ∧ (∀ j i, |u j i| ≤ H) := by
  classical
  let vQ (j : β) := fun i ↦ (v j i : ℚ)
  let W := Submodule.span ℚ (Set.range vQ)
  change ∃ b : Module.Basis (Fin (Module.finrank ℚ W)) ℚ W, ∃ u : _ → α → ℤ,
    (∀ j i, ((b j).val i) = (u j i : ℚ)) ∧ (∀ j i, |u j i| ≤ H)
  let inSpan (j : β) : W := ⟨vQ j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hspan : Submodule.span ℚ (Set.range inSpan) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    rfl
  let I : Type _ := (linearIndepOn_empty ℚ (id : W → W)).extend
    (Set.empty_subset (Set.range inSpan))
  let b₀ : Module.Basis I ℚ W := Module.Basis.ofSpan hspan.ge
  let _ : Finite I := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℚ W)
  let _ : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Module.finrank ℚ W) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b := b₀.reindex e
  have hmem (j : Fin (Module.finrank ℚ W)) : ∃ k, inSpan k = b j := by
    apply Module.Basis.ofSpan_subset hspan.ge
    exact ⟨e.symm j, (Module.Basis.reindex_apply b₀ e j).symm⟩
  choose k hk using hmem
  refine ⟨b, fun j ↦ v (k j), ?_, fun j i ↦ hv _ _⟩
  intro j i
  exact congrArg (fun x : W ↦ x.val i) (hk j).symm

/-- Integral basis for the full orbit span, with the height bound for short generators. -/
theorem exists_bounded_integral_basis_integerOrbit [Fintype α] (a : α → ℤ)
    (v : β → α → ℤ) (G H : ℕ) (ha : ∀ i, |a i| ≤ (G : ℤ))
    (hv : ∀ j i, |v j i| ≤ (H : ℤ)) :
    let W := Submodule.span ℚ (Set.range fun jk : β × ℕ ↦ fun i ↦ (integerOrbit a v jk.1 jk.2 i : ℚ))
    ∃ b : Module.Basis (Fin (Module.finrank ℚ W)) ℚ W,
      ∃ u : Fin (Module.finrank ℚ W) → α → ℤ,
        (∀ j i, (b j).val i = (u j i : ℚ)) ∧
          (∀ j i, |u j i| ≤ ((G : ℤ) + 1) ^ (Fintype.card α) * (H : ℤ)) := by
  dsimp only
  rw [span_integerOrbit_eq_span_bounded]
  exact exists_integral_basis_of_span (fun jk : β × Fin (Fintype.card α) ↦
    integerOrbit a v jk.1 jk.2.val) _ fun jk i ↦
      integerOrbit_height_le a v G H _ ha hv jk.1 jk.2.val jk.2.isLt.le i

/-- The stable span generated by the coefficients of a polynomial space generated by integral
divided-power coefficient arrays. -/
theorem origin_orbits_eq_integerOrbit_span [Fintype α] [DecidableEq α]
    (a : α → ℤ) (d : ℕ) (v : β → α × Fin (d + 1) → ℤ) :
    let p (j : β) := dividedPowerPolynomial d integralCoordinateColumn (fun i => (v j i : ℚ))
    let Q := Submodule.span ℚ (Set.range p)
    (⨆ q : Q, orbitSpan (fun i => (a i : ℚ)) q.val) =
      Submodule.span ℚ (Set.range fun jk : (β × Fin (d + 1)) × ℕ =>
        fun i => (integerOrbit a (fun l i => v l.1 (i, l.2)) jk.1 jk.2 i : ℚ)) := by
  let aQ : α → ℚ := fun i => (a i : ℚ)
  let p (j : β) := dividedPowerPolynomial d integralCoordinateColumn (fun i => (v j i : ℚ))
  let Q := Submodule.span ℚ (Set.range p)
  let vec (l : β × Fin (d + 1)) (i : α) := v l.1 (i, l.2)
  let W := Submodule.span ℚ (Set.range fun jk : (β × Fin (d + 1)) × ℕ =>
    fun i => (integerOrbit a vec jk.1 jk.2 i : ℚ))
  change (⨆ q : Q, orbitSpan aQ q.val) = W
  have horbit (j : β) (k : Fin (d + 1)) (n : ℕ) :
      (fun i => (integerOrbit a vec (j, k) n i : ℚ)) =
        (k.val.factorial : ℚ) • (fun i => aQ i ^ n * (p j i).coeff k.val) := by
    funext i
    have hk : (k.val.factorial : ℚ) ≠ 0 := by positivity
    simp only [p, vec, aQ, integerOrbit, Int.cast_mul, Int.cast_pow, Pi.smul_apply, smul_eq_mul,
      dividedPowerPolynomial_coordinate_coeff]
    field_simp
  apply le_antisymm
  · have hstable (w : α → ℚ) (hw : w ∈ W) : diagonalOperator aQ w ∈ W := by
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hw
      · rintro _ ⟨⟨j, k⟩, rfl⟩
        apply Submodule.subset_span
        refine ⟨(j, k + 1), ?_⟩
        funext i
        simp only [integerOrbit, diagonalOperator, aQ, LinearMap.coe_mk, AddHom.coe_mk,
          Int.cast_mul, Int.cast_pow, pow_succ', mul_assoc]
      · intro x y _ _ hx hy
        simpa only [map_add] using W.add_mem hx hy
      · intro c x _ hx
        simpa only [map_smul] using W.smul_mem c hx
    apply iSup_le
    intro q
    apply orbitSpan_le_of_stable hstable
    intro n
    have hcoeff (q' : α → Polynomial ℚ) (hq' : q' ∈ Q) : vectorCoeff q' n ∈ W := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq'
      · rintro _ ⟨j, rfl⟩
        by_cases hn : n ≤ d
        · let k : Fin (d + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
          have hmem : (fun i => (integerOrbit a vec (j, k) 0 i : ℚ)) ∈ W :=
            Submodule.subset_span ⟨((j, k), 0), rfl⟩
          rw [horbit] at hmem
          have hs := W.smul_mem ((n.factorial : ℚ)⁻¹) hmem
          change (fun i => (p j i).coeff n) ∈ W
          simpa [k, inv_smul_smul₀ (show (n.factorial : ℚ) ≠ 0 by positivity)] using hs
        · have hz : vectorCoeff (p j) n = 0 := by
            funext i
            exact Polynomial.coeff_eq_zero_of_natDegree_lt
              ((dividedPowerPolynomial_natDegree_le _ _ _ _).trans_lt (Nat.lt_of_not_ge hn))
          simp [hz]
      · rw [show vectorCoeff (0 : α → Polynomial ℚ) n = 0 by
          funext i; simp [vectorCoeff]]
        exact W.zero_mem
      · intro x y _ _ hx hy
        rw [show vectorCoeff (x + y) n = vectorCoeff x n + vectorCoeff y n by
          funext i; simp [vectorCoeff]]
        exact W.add_mem hx hy
      · intro c x _ hx
        rw [show vectorCoeff (c • x) n = c • vectorCoeff x n by
          funext i; simp [vectorCoeff]]
        exact W.smul_mem c hx
    exact hcoeff q.val q.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨j, k⟩, n⟩, rfl⟩
    let jp : Q := ⟨p j, Submodule.subset_span ⟨j, rfl⟩⟩
    change (fun i => (integerOrbit a vec (j, k) n i : ℚ)) ∈ _
    rw [horbit]
    apply (⨆ q : Q, orbitSpan aQ q.val).smul_mem
    apply le_iSup (fun q : Q => orbitSpan aQ q.val) jp
    exact Submodule.subset_span ⟨(n, k.val), rfl⟩

/-- The ambient origin system has this uniform integer matrix entry bound. -/
def originMatrixHeight (S G F B : ℕ) : ℕ := F * Nat.pow (G + 1) (S * B)

/-- The ambient minor bound followed by the bounded diagonal orbit bound. -/
def orbitBasisHeight (m d S G F B : ℕ) : ℕ :=
  Nat.pow (G + 1) m * (m * (d + 1)).factorial * Nat.pow (originMatrixHeight S G F B) (m * (d + 1))

/-- An integral basis, with explicit height, for the orbits of the ambient origin system. -/
theorem exists_integral_basis_originOrbit [Fintype α] [DecidableEq α] {κ : Type*} [Fintype κ]
    (a : α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ) (d S G F B : ℕ)
    (hA : ∀ i, |a i| ≤ (G : ℤ)) (hF₀ : 1 ≤ F) (hF : ∀ j, ∑ i, |f j i| ≤ (F : ℤ))
    (hb : ∀ j, b j ≤ B) :
    let Q := originSolutionSpace d S a f b
    let U := ⨆ q : Q, orbitSpan (fun i => (a i : ℚ)) q.val
    ∃ basis : Basis (Fin (finrank ℚ U)) ℚ U, ∃ u : Fin (finrank ℚ U) → α → ℤ,
      (∀ j i, (basis j).val i = (u j i : ℚ)) ∧
      (∀ j i, |u j i| ≤ (orbitBasisHeight (Fintype.card α) d S G F B : ℕ)) := by
  classical
  let Q := originSolutionSpace d S a f b
  let A := originConstraintMatrix d S a integralCoordinateColumn f b
  let H := originMatrixHeight S G F B
  let n := Fintype.card (α × Fin (d + 1))
  let D := n.factorial * H^n
  have hH : 1 ≤ (H : ℤ) := by
    have h : 0 < H := by dsimp [H, originMatrixHeight, Nat.pow_eq]; positivity
    exact_mod_cast h
  have hEntry (row col) : |A row col| ≤ (H : ℤ) := by
    have hu : ∀ i j : α, |integralCoordinateColumn i j| ≤ (1 : ℤ) := by
      intro i j
      simp only [integralCoordinateColumn]
      split <;> norm_num
    have he := originConstraint_entry_abs_le d S a integralCoordinateColumn f b row col
      (F : ℤ) 1 (G : ℤ) (hF row.1) (hu col.1) zero_le_one hA (Nat.cast_nonneg _)
    have hk : row.2.val ≤ S * B := row.2.isLt.le.trans (Nat.mul_le_mul_left _ (hb row.1))
    have hpow := pow_le_pow_right₀ (show (1 : ℤ) ≤ (G : ℤ) + 1 by omega) hk
    simpa [H, originMatrixHeight, Nat.pow_eq] using he.trans
      (mul_le_mul_of_nonneg_left hpow (show (0 : ℤ) ≤ (F : ℤ) * 1 by positivity))
  let J := {v : α × Fin (d + 1) → ℤ // A.mulVec v = 0 ∧ ∀ i, |v i| ≤ (D : ℤ)}
  let v (j : J) := j.val
  have hK := rational_kernel_span_bounded_integer A (H : ℤ) hH hEntry
  have hset : boundedIntegerKernel A ((n.factorial : ℤ) * (H : ℤ)^n) =
      Set.range (fun j : J => fun i => (v j i : ℚ)) := by
    ext x
    constructor
    · rintro ⟨u, hker, hheight, rfl⟩
      exact ⟨⟨u, hker, by simpa [D] using hheight⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property.1, by simpa [D] using j.property.2, rfl⟩
  have hQ : Q = Submodule.span ℚ (Set.range fun j : J =>
      dividedPowerPolynomial d integralCoordinateColumn (fun i => (v j i : ℚ))) := by
    change (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin).map _ = _
    rw [hK, hset, Submodule.map_span, ← Set.range_comp]
    rfl
  have hOrbit := origin_orbits_eq_integerOrbit_span a d v
  dsimp only at hOrbit
  rw [← hQ] at hOrbit
  dsimp only
  rw [hOrbit]
  obtain ⟨basis, u, hu, hheight⟩ := exists_bounded_integral_basis_integerOrbit a
    (fun l : J × Fin (d + 1) => fun i => v l.1 (i, l.2)) G D hA
    (fun l i => l.1.property.2 (i, l.2))
  refine ⟨basis, u, hu, ?_⟩
  simpa [orbitBasisHeight, Nat.pow_eq, D, n, originConstraint_columns, H, mul_assoc] using hheight

end Differential


namespace Differential

open Finset Module

variable {α κ : Type*} [Fintype α]

/-- The restricted integer system on a weighted dual basis enforces all ambient origin rows. -/
theorem restricted_origin_kernel_map_le [DecidableEq α]
    {β γ : Type*} [Fintype β] [Fintype γ] (d S : ℕ) (a : α → ℤ) (u : β → α → ℤ)
    (f : κ → α → ℤ) (b : κ → ℕ) (U : Submodule ℚ (α → ℚ))
    (hstable : Stable (diagonalOperator fun i => (a i : ℚ)) U)
    (humem : ∀ j, (fun i => (u j i : ℚ)) ∈ U)
    (select : γ → κ) (dual : Basis γ ℚ (Dual ℚ U))
    (hdual : ∀ j, dual j = U.dualRestrict (rowForm (fun i => (f (select j) i : ℚ))))
    (hweight : ∀ i j, dual.repr (U.dualRestrict (rowForm (fun k => (f i k : ℚ)))) j ≠ 0 →
      b i ≤ b (select j)) :
    (LinearMap.ker ((originConstraintMatrix d S a u (f ∘ select) (b ∘ select)).map
      (Int.castRingHom ℚ)).mulVecLin).map (dividedPowerPolynomial d u) ≤ originSolutionSpace d S a f b := by
  rintro _ ⟨c, hc, rfl⟩
  let p := dividedPowerPolynomial d u c
  apply (mem_originSolutionSpace d S a f b p).mpr
  refine ⟨dividedPowerPolynomial_natDegree_le d u c, ?_⟩
  let aQ (i : α) := (a i : ℚ)
  have hU : orbitSpan aQ p ≤ U := orbitSpan_le_of_stable (fun _ h => hstable h)
    (vectorCoeff_dividedPowerPolynomial_mem d u c U humem)
  let jet (k : ℕ) : U := ⟨vectorJet aQ p k 0, hU (vectorJet_mem_orbitSpan aQ p k 0)⟩
  apply weighted_vanishing_of_basis U (fun j => rowForm (fun i => (f j i : ℚ)))
    b select dual hweight jet S
  intro j k hk
  rw [hdual j]
  change rowForm (fun i => (f (select j) i : ℚ)) (vectorJet aQ p k 0) = 0
  rw [rowForm_apply]
  exact (originConstraint_kernel_iff d S a u (f ∘ select) (b ∘ select) c).mp hc j k hk

/-- Clear a common denominator from a rational basis to obtain integral basis columns. -/
theorem exists_integral_basis_columns (U : Submodule ℚ (α → ℚ)) :
    ∃ (b : Module.Basis (Fin (finrank ℚ U)) ℚ U) (u : Fin (finrank ℚ U) → α → ℤ),
      ∀ j i, (b j).val i = (u j i : ℚ) := by
  let b₀ := Module.finBasis ℚ U
  let A : Matrix (Fin (finrank ℚ U)) α ℚ := fun j i ↦ (b₀ j).val i
  have hA : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
  let e := LinearEquiv.smulOfNeZero ℚ U (A.den : ℚ) hA
  refine ⟨b₀.map e, A.num, ?_⟩
  intro j i
  have h := (div_eq_iff hA).mp (A.num_div_den j i)
  change (A.num j i : ℚ) = A j i * (A.den : ℚ) at h
  rw [Module.Basis.map_apply, LinearEquiv.smulOfNeZero_apply]
  change (A.den : ℚ) * A j i = (A.num j i : ℚ)
  rw [h, mul_comm]

/-- At the slope parameters, the ambient origin kernel has at least `dim U * (t+1)` dimensions. -/
theorem originSolutionSpace_finrank_ge [DecidableEq α] [Fintype κ]
    (a : α → ℤ) (f : κ → α → ℤ) (b : κ → ℕ) (B R N t : ℕ)
    (U : Submodule ℚ (α → ℚ)) (hN : 0 < N)
    (hstable : Stable (diagonalOperator fun i ↦ (a i : ℚ)) U)
    (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (fun j ↦ rowForm fun i ↦ (f j i : ℚ))) = ⊤)
    (hcost : R * filtrationCost (fun j ↦ rowForm fun i ↦ (f j i : ℚ)) b B U =
      (N - 1) * finrank ℚ U) :
    finrank ℚ U * (t + 1) ≤ finrank ℚ (originSolutionSpace (N * t) (R * t) a f b) := by
  classical
  let r := finrank ℚ U
  let d := N * t
  let S := R * t
  let g (j : κ) := rowForm fun i ↦ (f j i : ℚ)
  obtain ⟨select, dual, hdual, hweightSum, hweight⟩ :=
    exists_basis_weight_eq_filtrationCost g b B hb hspan U
  obtain ⟨basis, u, hu⟩ := exists_integral_basis_columns U
  have humem (j : Fin r) : (fun i ↦ (u j i : ℚ)) ∈ U := by
    have he : (fun i ↦ (u j i : ℚ)) = (basis j).val := funext fun i ↦ (hu j i).symm
    rw [he]
    exact (basis j).property
  have huli : LinearIndependent ℚ (fun j i ↦ (u j i : ℚ)) := by
    have he : (fun j i ↦ (u j i : ℚ)) = U.subtype ∘ basis :=
      funext fun j ↦ funext fun i ↦ (hu j i).symm
    rw [he]
    exact basis.linearIndependent.map' U.subtype
      (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  let T := ((originConstraintMatrix d S a u (f ∘ select) (b ∘ select)).map
    (Int.castRingHom ℚ)).mulVecLin
  let L := dividedPowerPolynomial d u
  have himage : T.ker.map L ≤ originSolutionSpace d S a f b :=
    restricted_origin_kernel_map_le d S a u f b U hstable humem select dual hdual hweight
  have hrows : Fintype.card (Σ j : Fin (finrank ℚ (Dual ℚ U)), Fin (S * (b ∘ select) j)) =
      r * (N - 1) * t := by
    rw [originConstraint_rows S (b ∘ select)]
    change S * (∑ j, b (select j)) = _
    rw [hweightSum, show S = R * t from rfl]
    rw [show R * t * filtrationCost g b B U = R * filtrationCost g b B U * t by ring]
    rw [hcost]
    dsimp only [r]
    ring
  have hrange := Submodule.finrank_le (LinearMap.range T)
  have hrank := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hrows] at hrange
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrank
  have hcount : r * (d + 1) = r * (N - 1) * t + r * (t + 1) := by
    have hNt := congrArg (· * t) (show N = N - 1 + 1 by omega)
    rw [Nat.add_mul, one_mul] at hNt
    rw [show d = N * t from rfl, hNt]
    ring
  have hkernel : r * (t + 1) ≤ finrank ℚ T.ker := by
    change finrank ℚ T.range + finrank ℚ T.ker = r * (d + 1) at hrank
    rw [hcount] at hrank
    omega
  have heq : finrank ℚ T.ker = finrank ℚ (T.ker.map L) :=
    (Submodule.equivMapOfInjective L (dividedPowerPolynomial_injective d u huli) T.ker).finrank_eq
  have : FiniteDimensional ℚ (originSolutionSpace d S a f b) := by
    unfold originSolutionSpace
    infer_instance
  exact hkernel.trans (heq.le.trans (Submodule.finrank_mono himage))

end Differential

namespace Differential

open Module Matrix
open scoped Polynomial

private def orbitBoundedPolynomials {β : Type*} (a : β → ℚ) (W : Submodule ℚ (β → ℚ)) :
    Submodule ℚ (β → ℚ[X]) where
  carrier := {p | ∀ kj : ℕ × ℕ, (fun i => a i ^ kj.1 * (p i).coeff kj.2) ∈ W}
  zero_mem' := fun kj => by
    simp only [Pi.zero_apply, Polynomial.coeff_zero, mul_zero]
    exact W.zero_mem
  add_mem' {p q} hp hq := fun kj => by
    convert W.add_mem (hp kj) (hq kj) using 1
    ext i
    simp [mul_add]
  smul_mem' c p hp := fun kj => by
    convert W.smul_mem c (hp kj) using 1
    ext i
    simp [smul_eq_mul, mul_left_comm]

private theorem mem_orbitBoundedPolynomials {β : Type*} (a : β → ℚ)
    (W : Submodule ℚ (β → ℚ)) (p : β → ℚ[X]) :
    p ∈ orbitBoundedPolynomials a W ↔ orbitSpan a p ≤ W := by
  change (∀ kj : ℕ × ℕ, (fun i => a i ^ kj.1 * (p i).coeff kj.2) ∈ W) ↔ _
  rw [orbitSpan, Submodule.span_le]
  exact Set.range_subset_iff.symm

variable {ρ ι β : Type*} [Fintype ρ] [Fintype ι] [Fintype β]

/-- The integral kernel points with the exact coefficient bound from the fiber argument. -/
def smallIntegralSolutionsAtScale (A : Matrix ρ ι ℤ) (r N t C₀ : ℕ) : Set (ι → ℤ) :=
  {v | A *ᵥ v = 0 ∧
    ∀ i, |v i| ≤ ((smallSolutionBase (2 * (2 * r * (N + 1) + 1) * C₀) (r * (N - 1)))^t : ℕ)}

omit [Fintype ρ] in
theorem integralKernel_cast_mem {A : Matrix ρ ι ℤ} {v : ι → ℤ}
    (hv : A *ᵥ v = 0) :
    (fun i => (v i : ℚ)) ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin := by
  change A.map (Int.castRingHom ℚ) *ᵥ ((Int.castRingHom ℚ) ∘ v) = 0
  funext i
  rw [← (Int.castRingHom ℚ).map_mulVec A v i, hv]
  rfl

/-- At every admissible scale, the small integral solutions' coefficient orbits span `U`
if the rational kernel lies in `U` in orbit span and has the prescribed degree gap. -/
theorem iSup_small_kernel_orbitSpan_eq (A : Matrix ρ ι ℤ) (a : β → ℚ)
    (P : (ι → ℚ) →ₗ[ℚ] (β → ℚ[X])) (hP : Function.Injective P) (U : Submodule ℚ (β → ℚ))
    {m N t C₀ : ℕ} (hr : 0 < finrank ℚ U) (hrm : finrank ℚ U ≤ m) (hN : 0 < N)
    (ht : startingScale m ≤ t) (hC : 1 ≤ C₀)
    (hn : Fintype.card ι = finrank ℚ U * (N * t + 1))
    (hu : Fintype.card ρ = (finrank ℚ U * (N - 1)) * t)
    (hA : ∀ i j, |A i j| ≤ ((C₀^t : ℕ) : ℤ))
    (hU : ∀ v ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin, orbitSpan a (P v) ≤ U)
    (hupper : ∀ v ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin,
      ∀ i, (P v i).natDegree ≤ N * t)
    (hlower : ∀ v ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin,
      P v ≠ 0 → (N - 1) * t - m ≤ Finset.univ.sup (fun i => (P v i).natDegree)) :
    (⨆ v : smallIntegralSolutionsAtScale A (finrank ℚ U) N t C₀,
      orbitSpan a (P (fun i => (v.val i : ℚ)))) = U := by
  let S := smallIntegralSolutionsAtScale A (finrank ℚ U) N t C₀
  let W := ⨆ v : S, orbitSpan a (P (fun i => (v.val i : ℚ)))
  let K := LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin
  have hWU : W ≤ U := iSup_le fun v => hU _ (integralKernel_cast_mem v.property.1)
  change W = U
  apply le_antisymm hWU
  by_contra hUW
  have hWrank : finrank ℚ W ≤ finrank ℚ U - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hWU hUW)
    omega
  let D := K ⊓ (orbitBoundedPolynomials a W).comap P
  let Q := D.map P
  have hrepr (p : Q) : ∃ v ∈ D, P v = p.val := Submodule.mem_map.mp p.property
  have hQ : finrank ℚ Q ≤ (t + m + 1) * finrank ℚ W := by
    apply finrank_le_orbitSpan_tailWindow a N t m
    · intro p
      obtain ⟨v, hv, he⟩ := hrepr p
      rw [← he]
      exact (mem_orbitBoundedPolynomials a W (P v)).mp hv.2
    · intro p i
      obtain ⟨v, hv, he⟩ := hrepr p
      rw [← he]
      exact hupper _ hv.1 i
    · intro p hp
      obtain ⟨v, hv, he⟩ := hrepr p
      rw [← he]
      exact hlower _ hv.1 (fun hv₀ => hp (Subtype.ext (he.symm.trans hv₀)))
  have hD : finrank ℚ D ≤ (finrank ℚ U - 1) * (t + m + 1) := by
    have he : finrank ℚ D = finrank ℚ Q := (Submodule.equivMapOfInjective P hP D).finrank_eq
    rw [he, Nat.mul_comm (finrank ℚ U - 1)]
    exact hQ.trans (Nat.mul_le_mul_left _ hWrank)
  obtain ⟨v, hv, hheight, hnD⟩ := exists_small_kernel_vector_at_scale A D
    hr hrm hN ht hC hn hu hD hA
  let s : S := ⟨v, hv, hheight⟩
  exact hnD ⟨integralKernel_cast_mem hv, (mem_orbitBoundedPolynomials a W _).mpr
    (le_iSup (fun u : S => orbitSpan a (P (fun i => (u.val i : ℚ)))) s)⟩

end Differential

end EffectiveEM.Subspace
