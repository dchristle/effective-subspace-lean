import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import EffectiveEM.Subspace.SubspaceSlope

/-!
# Differential polynomials for diagonal exponential systems
-/

namespace EffectiveEM.Subspace

open Function Finset
open scoped BigOperators

namespace Differential

abbrev Series := PowerSeries ℚ

/-- The formal series for `exp (a * X)`. -/
noncomputable def exponential (a : ℚ) : Series :=
  PowerSeries.rescale a (PowerSeries.exp ℚ)

@[simp] theorem exponential_coeff (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n (exponential a) = a ^ n / (n.factorial : ℚ) := by
  simp [exponential, div_eq_mul_inv, mul_comm]

@[simp] theorem exponential_const (a : ℚ) :
    PowerSeries.constantCoeff (exponential a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exponential_coeff]
  simp

theorem isUnit_exponential (a : ℚ) : IsUnit (exponential a) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

theorem derivative_exponential (a : ℚ) :
    PowerSeries.derivative (exponential a) = a • exponential a := by
  ext n
  rw [PowerSeries.coeff_derivative, map_smul, exponential_coeff, exponential_coeff]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have h₁ : (↑n + 1 : ℚ) ≠ 0 := by positivity
  have h₂ : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- The scalar polynomial operator `∂ + a`. -/
noncomputable def operator (a : ℚ) (p : Polynomial ℚ) : Polynomial ℚ :=
  p.derivative + a • p

theorem derivative_exponential_mul (a : ℚ) (p : Polynomial ℚ) :
    PowerSeries.derivative (exponential a * (p : Series)) =
      exponential a * ((operator a p : Polynomial ℚ) : Series) := by
  rw [PowerSeries.derivative.leibniz, derivative_exponential, PowerSeries.derivative_coe]
  change exponential a * (p.derivative : Series) + (p : Series) * (a • exponential a) = _
  simp only [operator, Polynomial.coe_add, Polynomial.coe_smul]
  simp only [Algebra.smul_def]
  ring

/-- Iterated differentiation conjugates `∂ + a` by the formal exponential. -/
theorem iterate_derivative_exponential_mul (a : ℚ) (p : Polynomial ℚ) (k : ℕ) :
    PowerSeries.derivative^[k] (exponential a * (p : Series)) =
      exponential a * ((operator a)^[k] p : Series) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_exponential_mul,
      Function.iterate_succ_apply']

private noncomputable def seriesDerivative : Module.End ℚ Series :=
  PowerSeries.derivative.toLinearMap

private theorem shifted_derivative_exp_mul (a : ℚ) (p : Polynomial ℚ) :
    (seriesDerivative - a • (1 : Module.End ℚ Series))
        (exponential a * (p : Series)) =
      exponential a * (p.derivative : Series) := by
  rw [LinearMap.sub_apply]
  change PowerSeries.derivative (exponential a * (p : Series)) - _ = _
  rw [derivative_exponential_mul]
  simp only [operator, Polynomial.coe_add, Polynomial.coe_smul, LinearMap.smul_apply,
    one_apply_eq_self, mul_add, mul_smul_comm, add_sub_cancel_right]

private theorem exponential_mul_mem_genEigenspace (a : ℚ) (p : Polynomial ℚ) :
    exponential a * (p : Series) ∈
      seriesDerivative.genEigenspace a ⊤ := by
  apply Module.End.mem_genEigenspace_top.mpr
  refine ⟨p.natDegree + 1, LinearMap.mem_ker.mpr ?_⟩
  have hk (k : ℕ) :
      ((seriesDerivative - a • (1 : Module.End ℚ Series)) ^ k)
          (exponential a * (p : Series)) =
        exponential a * (Polynomial.derivative^[k] p : Series) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, shifted_derivative_exp_mul,
        Function.iterate_succ_apply']
  rw [hk, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)]
  simp

/-- Distinct rational exponential modes are linearly independent over rational polynomials. -/
theorem exponential_modes_independent {ι : Type*} [Fintype ι] (a : ι → ℚ)
    (ha : Function.Injective a) (p : ι → Polynomial ℚ)
    (h : ∑ i, exponential (a i) * (p i : Series) = 0) (i : ι) : p i = 0 := by
  classical
  have hi := (seriesDerivative.independent_genEigenspace ⊤).comp ha
  have hz : exponential (a i) * (p i : Series) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi univ _
      (fun j _ ↦ exponential_mul_mem_genEigenspace (a j) (p j)) h i (mem_univ i)
  exact Polynomial.coe_eq_zero_iff.mp <|
    (mul_eq_zero.mp hz).resolve_left (isUnit_exponential (a i)).ne_zero

/-- The operator `∂ + A` on coordinate polynomials for a diagonal `A`. -/
noncomputable def vectorOperator {ι : Type*} (a : ι → ℚ) (p : ι → Polynomial ℚ) :
    ι → Polynomial ℚ :=
  fun i ↦ operator (a i) (p i)

@[simp] theorem vectorOperator_iterate_apply {ι : Type*} (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (k : ℕ) (i : ι) :
    (vectorOperator a)^[k] p i = (operator (a i))^[k] (p i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', vectorOperator, ih]

/-- The formal differential identity in each coordinate of a diagonal system. -/
theorem iterate_derivative_diagonal_exponential {ι : Type*} (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (k : ℕ) (i : ι) :
    PowerSeries.derivative^[k] (exponential (a i) * (p i : Series)) =
      exponential (a i) * ((vectorOperator a)^[k] p i : Series) := by
  rw [vectorOperator_iterate_apply, iterate_derivative_exponential_mul]

private theorem iterate_derivative_mul (p q : Series) (n : ℕ) :
    PowerSeries.derivative^[n] (p * q) =
      ∑ k ∈ range (n + 1),
        n.choose k • (PowerSeries.derivative^[n - k] p * PowerSeries.derivative^[k] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step (r s : Series) :
        PowerSeries.derivative (r * s) =
          PowerSeries.derivative r * s + r * PowerSeries.derivative s := by
      simpa only [smul_eq_mul, mul_comm s, add_comm] using PowerSeries.derivative.leibniz r s
    calc
      PowerSeries.derivative^[n + 1] (p * q) =
          (∑ k ∈ range (n + 1),
            n.choose k •
              (PowerSeries.derivative^[n - k + 1] p * PowerSeries.derivative^[k] q)) +
          ∑ k ∈ range (n + 1),
            n.choose k •
              (PowerSeries.derivative^[n - k] p * PowerSeries.derivative^[k + 1] q) := by
        rw [Function.iterate_succ_apply', ih, map_sum]
        simp_rw [map_nsmul, step, nsmul_add, sum_add_distrib, Function.iterate_succ_apply']
      _ = (∑ k ∈ range (n + 1),
            n.choose (k + 1) •
              (PowerSeries.derivative^[n - k] p * PowerSeries.derivative^[k + 1] q)) +
          1 • PowerSeries.derivative^[n + 1] p * q +
          ∑ k ∈ range (n + 1),
            n.choose k •
              (PowerSeries.derivative^[n - k] p * PowerSeries.derivative^[k + 1] q) := by
        congr 1
        rw [sum_range_succ', sum_range_succ, Nat.choose_succ_self, zero_nsmul, add_zero]
        simp only [Nat.choose_zero_right, Nat.sub_zero, one_nsmul,
          Function.iterate_zero_apply]
        congr 1
        refine sum_congr rfl fun k hk ↦ ?_
        rw [show n - (k + 1) + 1 = n - k by have := mem_range.mp hk; omega]
      _ = (∑ k ∈ range (n + 1),
            (n + 1).choose (k + 1) •
              (PowerSeries.derivative^[n - k] p * PowerSeries.derivative^[k + 1] q)) +
          PowerSeries.derivative^[n + 1] p * q := by
        rw [one_smul, add_right_comm, ← sum_add_distrib]
        simp_rw [Nat.choose_succ_succ, add_nsmul, add_comm]
      _ = _ := by
        rw [sum_range_succ' _ (n + 1)]
        simp only [Nat.choose_zero_right, Nat.sub_zero, one_nsmul,
          Function.iterate_zero_apply, Nat.add_sub_add_right]

/-- Columns of successive derivatives of a finite family of formal series. -/
noncomputable def wronskianMatrix {n : ℕ} (f : Fin n → Series) : Matrix (Fin n) (Fin n) Series :=
  fun i j ↦ PowerSeries.derivative^[j.val] (f i)

private theorem wronskian_mul {n : ℕ} (p : Series) (f : Fin n → Series) :
    (wronskianMatrix fun i ↦ p * f i).det = (wronskianMatrix f).det * p ^ n := by
  classical
  let T : Matrix (Fin n) (Fin n) Series :=
    fun i j ↦ if i ≤ j then
      j.val.choose i.val • PowerSeries.derivative^[j.val - i.val] p else 0
  have hT : T.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [T, not_le_of_gt hij]
  have hdet : T.det = p ^ n := by
    rw [Matrix.det_of_isUpperTriangular hT]
    simp [T]
  have hM : (wronskianMatrix fun i ↦ p * f i) = wronskianMatrix f * T := by
    apply Matrix.ext
    intro i j
    simp only [wronskianMatrix, T]
    let term (k : ℕ) := j.val.choose k •
      (PowerSeries.derivative^[j.val - k] p * PowerSeries.derivative^[k] (f i))
    calc
      _ = ∑ k ∈ range (j.val + 1), term k := iterate_derivative_mul p (f i) j.val
      _ = ∑ k ∈ range (j.val + 1), if k ≤ j.val then term k else 0 := by
        exact sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hk)]
      _ = ∑ k ∈ range n, if k ≤ j.val then term k else 0 := by
        apply sum_subset (range_mono j.isLt)
        intro k _ hk
        have hk' : ¬ k ≤ j.val := fun h ↦ hk (mem_range.mpr (Nat.lt_succ_of_le h))
        simp [hk']
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun k _ ↦ ?_
        change (if k ≤ j then term k.val else 0) =
          PowerSeries.derivative^[k.val] (f i) *
          if k ≤ j then j.val.choose k.val • PowerSeries.derivative^[j.val - k.val] p else 0
        by_cases hk : k ≤ j <;> simp [hk, term, mul_comm, mul_left_comm]
  rw [hM, Matrix.det_mul, hdet]

private theorem dvd_of_order_le {p q : Series} (hp : p ≠ 0) (h : p.order ≤ q.order) :
    p ∣ q := by
  have h₀ : PowerSeries.constantCoeff p.divXPowOrder ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hp
  have hu : IsUnit p.divXPowOrder := PowerSeries.isUnit_iff_constantCoeff.mpr h₀.isUnit
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := p), hu.mul_right_dvd]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  apply PowerSeries.coeff_of_lt_order
  apply lt_of_lt_of_le _ h
  rw [← PowerSeries.coe_toNat_order hp]
  exact_mod_cast hi

private theorem derivative_linearIndependent {n : ℕ} (g : Fin (n + 1) → Series)
    (hg : LinearIndependent ℚ g) (hg₀ : g 0 = 1) :
    LinearIndependent ℚ (fun i : Fin n ↦ PowerSeries.derivative (g i.succ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let F := ∑ j, c j • g (Fin.succ j)
  have hF : PowerSeries.derivative F = 0 := by
    change seriesDerivative F = 0
    simpa only [F, map_sum, map_smul, seriesDerivative, Derivation.coeFn_coe] using hc
  let c₀ := PowerSeries.constantCoeff F
  have hFC : F = PowerSeries.C c₀ :=
    PowerSeries.derivative.ext (by simp [hF]) (by simp [c₀])
  let c' : Fin (n + 1) → ℚ := Fin.cons (-c₀) c
  have hrel : ∑ j, c' j • g j = 0 := by
    rw [Fin.sum_univ_succ, hg₀]
    change (-c₀) • (1 : Series) + F = 0
    rw [hFC, neg_smul, PowerSeries.smul_eq_C_mul, mul_one, neg_add_cancel]
  simpa [c'] using Fintype.linearIndependent_iff.mp hg _ hrel i.succ

private theorem wronskian_one_first {n : ℕ} (g : Fin (n + 1) → Series) (h : g 0 = 1) :
    (wronskianMatrix g).det =
      (wronskianMatrix fun i : Fin n ↦ PowerSeries.derivative (g i.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [wronskianMatrix, h, Function.iterate_succ_apply]
  rfl

/-- Over characteristic zero, an independent family of formal series has nonzero Wronskian. -/
theorem wronskian_ne_zero_of_linearIndependent {n : ℕ} (f : Fin n → Series)
    (hf : LinearIndependent ℚ f) : (wronskianMatrix f).det ≠ 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i ↦ (f i).order) univ_nonempty
    let swap := Equiv.swap (0 : Fin (n + 1)) i
    let f' := f ∘ swap
    let p := f i
    have hp : p ≠ 0 := hf.ne_zero i
    have hf' := hf.comp swap swap.injective
    have hdiv (j : Fin (n + 1)) : p ∣ f' j :=
      dvd_of_order_le hp (hi (swap j) (mem_univ _))
    choose g hg using hdiv
    have hg₀ : g 0 = 1 := by
      apply mul_left_cancel₀ hp
      rw [← hg 0, mul_one]
      simp [f', swap, p]
    have hgi : LinearIndependent ℚ g := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp hf' c ?_
      change ∑ j, c j • f' j = 0
      simp only [hg, ← mul_smul_comm, ← mul_sum, hc, mul_zero]
    have hd : (wronskianMatrix f').det ≠ 0 := by
      have he : f' = fun j ↦ p * g j := funext hg
      rw [he, wronskian_mul, wronskian_one_first _ hg₀]
      exact mul_ne_zero (ih _ (derivative_linearIndependent g hgi hg₀)) (pow_ne_zero _ hp)
    have he : wronskianMatrix f' = (wronskianMatrix f).submatrix swap id := rfl
    rw [he, Matrix.det_permute] at hd
    exact right_ne_zero_of_mul hd

/-- Entrywise Taylor expansion of a polynomial matrix at the point `x`. -/
noncomputable def taylorHom (x : ℚ) : Polynomial ℚ →+* Series :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.compRingHom
    (Polynomial.X + Polynomial.C x))

private theorem X_pow_dvd_wronskian {n : ℕ} (f : Fin n → Series) (r : Fin n → ℕ)
    (hr : ∀ i k, k < r i → PowerSeries.constantCoeff (PowerSeries.derivative^[k] (f i)) = 0) :
    (PowerSeries.X : Series) ^ (∑ i, (r i - n)) ∣ (wronskianMatrix f).det := by
  classical
  have hdiv (i j : Fin n) : (PowerSeries.X : Series) ^ (r i - n) ∣ wronskianMatrix f i j := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    have hz := hr i (k + j.val) (by have := j.isLt; omega)
    rw [PowerSeries.constantCoeff_iterate_derivative] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left (by positivity)
    simp [wronskianMatrix, PowerSeries.coeff_iterate_derivative, hz']
  choose g hg using hdiv
  have he : wronskianMatrix f =
      Matrix.of (fun i j ↦ PowerSeries.X ^ (r i - n) * g i j) := Matrix.ext hg
  have hdet : (Matrix.of (fun i j ↦ (PowerSeries.X : Series) ^ (r i - n) * g i j)).det =
      (∏ i, PowerSeries.X ^ (r i - n)) * (Matrix.of g).det :=
    Matrix.det_mul_column _ (Matrix.of g)
  rw [he, hdet, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- Taylor-expanding the determinant after a unit row transform preserves its root order. -/
theorem root_order_of_wronskian_jets {n : ℕ} {P : Matrix (Fin n) (Fin n) (Polynomial ℚ)}
    (hP : P.det ≠ 0) {x : ℚ} {B : Matrix (Fin n) (Fin n) Series} (hB : IsUnit B.det)
    {f : Fin n → Series} (hF : wronskianMatrix f = B * P.map (taylorHom x))
    (r : Fin n → ℕ)
    (hr : ∀ i k, k < r i → PowerSeries.constantCoeff (PowerSeries.derivative^[k] (f i)) = 0) :
    (∑ i, (r i - n)) ≤ P.det.rootMultiplicity x := by
  have hd := X_pow_dvd_wronskian f r hr
  have hm : (P.map (taylorHom x)).det = taylorHom x P.det := ((taylorHom x).map_det P).symm
  rw [hF, Matrix.det_mul, hm, hB.dvd_mul_left] at hd
  have hd' : (Polynomial.X : Polynomial ℚ) ^ (∑ i, (r i - n)) ∣
      P.det.comp (Polynomial.X + Polynomial.C x) := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    simpa [taylorHom, Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.mp hd k hk
  have hn : (P.det.comp (Polynomial.X + Polynomial.C x)) ≠ 0 :=
    fun hz ↦ hP (Polynomial.comp_X_add_C_eq_zero_iff.mp hz)
  rw [Polynomial.rootMultiplicity_eq_rootMultiplicity]
  apply (Polynomial.le_rootMultiplicity_iff hn).mpr
  simpa using hd'

/-- A polynomial determinant inherits nonvanishing from a Wronskian after Taylor expansion. -/
theorem det_ne_zero_of_wronskian {n : ℕ} {P : Matrix (Fin n) (Fin n) (Polynomial ℚ)}
    {x : ℚ} {B : Matrix (Fin n) (Fin n) Series} {f : Fin n → Series}
    (hF : wronskianMatrix f = B * P.map (taylorHom x)) (hf : LinearIndependent ℚ f) :
    P.det ≠ 0 := by
  have hn := wronskian_ne_zero_of_linearIndependent f hf
  intro hz
  apply hn
  have hm : (P.map (taylorHom x)).det = taylorHom x P.det := ((taylorHom x).map_det P).symm
  rw [hF, Matrix.det_mul, hm, hz, map_zero, mul_zero]

private theorem natDegree_det_le {n l : ℕ}
    (P : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (hP : ∀ i j, (P i j).natDegree ≤ l) :
    P.det.natDegree ≤ n * l := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ?_)
  simpa using sum_le_sum (fun i (_ : i ∈ univ) ↦ hP (σ i) i)

private theorem sum_orders_le {n : ℕ} (r : Fin n → ℕ) :
    ∑ i, r i ≤ (∑ i, (r i - n)) + n ^ 2 := by
  have h : ∑ i, r i ≤ ∑ i, (r i - n + n) := sum_le_sum (fun i _ ↦ by omega)
  simpa [sum_add_distrib, pow_two] using h

/-- A single point contributes its total vanishing order, less the derivative loss. -/
theorem one_point_wronskian_bound {n l : ℕ}
    {P : Matrix (Fin n) (Fin n) (Polynomial ℚ)}
    (hP : P.det ≠ 0) (hdegree : ∀ i j, (P i j).natDegree ≤ l)
    {x : ℚ} {B : Matrix (Fin n) (Fin n) Series} (hB : IsUnit B.det)
    {f : Fin n → Series} (hF : wronskianMatrix f = B * P.map (taylorHom x))
    (r : Fin n → ℕ)
    (hr : ∀ i k, k < r i → PowerSeries.constantCoeff (PowerSeries.derivative^[k] (f i)) = 0) :
    ∑ i, r i ≤ n * l + n ^ 2 := by
  have hm := root_order_of_wronskian_jets hP hB hF r hr
  have hd := (Polynomial.natDegree_le_of_dvd
    (Polynomial.pow_rootMultiplicity_dvd P.det x) hP)
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hd
  exact (sum_orders_le r).trans (Nat.add_le_add_right (hm.trans (hd.trans
    (natDegree_det_le P hdegree))) _)

/-- At distinct points, the two surviving multiplicities contribute to the same degree bound. -/
theorem two_point_wronskian_bound {n l : ℕ}
    {P : Matrix (Fin n) (Fin n) (Polynomial ℚ)}
    (hP : P.det ≠ 0) (hdegree : ∀ i j, (P i j).natDegree ≤ l)
    {x₀ x₁ : ℚ} (hx : x₀ ≠ x₁)
    {B₀ B₁ : Matrix (Fin n) (Fin n) Series} (hB₀ : IsUnit B₀.det) (hB₁ : IsUnit B₁.det)
    {f₀ f₁ : Fin n → Series}
    (hF₀ : wronskianMatrix f₀ = B₀ * P.map (taylorHom x₀))
    (hF₁ : wronskianMatrix f₁ = B₁ * P.map (taylorHom x₁))
    (r₀ r₁ : Fin n → ℕ)
    (hr₀ : ∀ i k, k < r₀ i → PowerSeries.constantCoeff (PowerSeries.derivative^[k] (f₀ i)) = 0)
    (hr₁ : ∀ i k, k < r₁ i → PowerSeries.constantCoeff (PowerSeries.derivative^[k] (f₁ i)) = 0) :
    (∑ i, r₀ i) + (∑ i, r₁ i) ≤ n * l + 2 * n ^ 2 := by
  have hm₀ := root_order_of_wronskian_jets hP hB₀ hF₀ r₀ hr₀
  have hm₁ := root_order_of_wronskian_jets hP hB₁ hF₁ r₁ hr₁
  have hd := Polynomial.natDegree_le_of_dvd
    ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hx).isUnit).pow.mul_dvd
      (Polynomial.pow_rootMultiplicity_dvd P.det x₀)
      (Polynomial.pow_rootMultiplicity_dvd P.det x₁)) hP
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hd
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hd
  have hl := natDegree_det_le P hdegree
  have h₀ := sum_orders_le r₀
  have h₁ := sum_orders_le r₁
  omega

/-- Applying a rational row to the formal exponential of the polynomial vector. -/
noncomputable def formSeries {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (r : ι → ℚ) : Series :=
  ∑ i, r i • (exponential (a i) * (p i : Series))

private theorem groupedPolynomial_eq_zero_of_formSeries_eq_zero {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (r : ι → ℚ)
    (h : formSeries a p r = 0) (v : ℚ) :
    (∑ i ∈ univ.filter (fun i ↦ a i = v), r i • p i) = 0 := by
  classical
  let modes : Finset ℚ := univ.image a
  let grouped (x : ℚ) := ∑ i ∈ univ.filter (fun i ↦ a i = x), r i • p i
  have hmode : ∑ x : modes, exponential x.val * (grouped x.val : Series) = 0 := by
    have ha (i : ι) (_ : i ∈ univ) : a i ∈ modes := mem_image_of_mem a (mem_univ i)
    calc
      _ = ∑ x ∈ modes, exponential x * (grouped x : Series) := by
        exact sum_attach modes (fun x ↦ exponential x * (grouped x : Series))
      _ = ∑ x ∈ modes, ∑ i ∈ univ.filter (fun i ↦ a i = x),
            r i • (exponential (a i) * (p i : Series)) := by
        refine sum_congr rfl fun x _ ↦ ?_
        change exponential x * Polynomial.coeToPowerSeries.ringHom (grouped x) = _
        rw [show grouped x = _ from rfl, map_sum, mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_smul,
          (mem_filter.mp hi).2, mul_smul_comm]
      _ = _ := (sum_fiberwise_of_maps_to ha _).trans h
  by_cases hv : v ∈ modes
  · exact exponential_modes_independent Subtype.val Subtype.val_injective
      (fun x : modes ↦ grouped x.val) hmode ⟨v, hv⟩
  · apply sum_eq_zero
    intro i hi
    exact (hv ((mem_filter.mp hi).2 ▸ mem_image_of_mem a (mem_univ i))).elim

/-- A constant linear relation on the exponential vector kills every coefficient orbit. -/
theorem formSeries_eq_zero_annihilates_orbits {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (r : ι → ℚ)
    (h : formSeries a p r = 0) (k j : ℕ) :
    (∑ i, r i * (a i ^ k * (p i).coeff j)) = 0 := by
  classical
  let modes : Finset ℚ := univ.image a
  have ha (i : ι) (_ : i ∈ univ) : a i ∈ modes := mem_image_of_mem a (mem_univ i)
  rw [← sum_fiberwise_of_maps_to ha (fun i ↦ r i * (a i ^ k * (p i).coeff j))]
  refine sum_eq_zero fun x _ ↦ ?_
  have hc : (∑ i ∈ univ.filter (fun i ↦ a i = x), r i * (p i).coeff j) = 0 := by
    have he := congrArg (Polynomial.lcoeff ℚ j)
      (groupedPolynomial_eq_zero_of_formSeries_eq_zero a p r h x)
    simpa only [map_sum, map_smul, map_zero, Polynomial.lcoeff_apply, smul_eq_mul] using he
  calc
    _ = x ^ k * ∑ i ∈ univ.filter (fun i ↦ a i = x), r i * (p i).coeff j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [(mem_filter.mp hi).2]
      ring
    _ = 0 := by rw [hc, mul_zero]

/-- Rows separating the coefficient orbits give independent formal-series coordinates. -/
theorem linearIndependent_formSeries_of_spanning_orbits {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (r : κ → ι → ℚ)
    (horbit : ∀ c : κ → ℚ,
      (∀ k j : ℕ, ∑ i, (∑ s, c s * r s i) * (a i ^ k * (p i).coeff j) = 0) → c = 0) :
    LinearIndependent ℚ (fun s ↦ formSeries a p (r s)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hform : formSeries a p (fun j ↦ ∑ s, c s * r s j) = 0 := by
    rw [← hc, formSeries]
    simp_rw [formSeries, smul_sum, smul_smul, sum_smul]
    exact sum_comm
  exact congrFun (horbit c (formSeries_eq_zero_annihilates_orbits a p _ hform)) i

/-- Application of the diagonal operator to a rational coordinate vector. -/
def diagonalOperator {ι : Type*} (a : ι → ℚ) : Module.End ℚ (ι → ℚ) where
  toFun v i := a i * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' s v := by ext i; simp [mul_left_comm]

/-- The vector of ordinary polynomial coefficients at a fixed index. -/
def vectorCoeff {ι : Type*} (p : ι → Polynomial ℚ) (j : ℕ) : ι → ℚ :=
  fun i ↦ (p i).coeff j

/-- The smallest diagonal-stable space containing the coefficient vectors. -/
def orbitSpan {ι : Type*} (a : ι → ℚ) (p : ι → Polynomial ℚ) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ (Set.range fun kj : ℕ × ℕ ↦ fun i ↦ a i ^ kj.1 * (p i).coeff kj.2)

theorem vectorCoeff_mem_orbitSpan {ι : Type*} (a : ι → ℚ) (p : ι → Polynomial ℚ) (j : ℕ) :
    vectorCoeff p j ∈ orbitSpan a p := by
  apply Submodule.subset_span
  refine ⟨(0, j), ?_⟩
  funext i
  simp [vectorCoeff]

theorem diagonalOperator_mem_orbitSpan {ι : Type*} {a : ι → ℚ} {p : ι → Polynomial ℚ}
    {v : ι → ℚ} (hv : v ∈ orbitSpan a p) : diagonalOperator a v ∈ orbitSpan a p := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hv
  · rintro v ⟨⟨k, j⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨(k + 1, j), ?_⟩
    funext i
    simp [diagonalOperator, pow_succ', mul_assoc]
  · intro v w _ _ hsv hsw
    simpa only [map_add] using (orbitSpan a p).add_mem hsv hsw
  · intro c v _ hsv
    simpa only [map_smul] using (orbitSpan a p).smul_mem c hsv

theorem orbitSpan_le_of_stable {ι : Type*} {a : ι → ℚ} {p : ι → Polynomial ℚ}
    {W : Submodule ℚ (ι → ℚ)} (hstable : ∀ v ∈ W, diagonalOperator a v ∈ W)
    (hcoeff : ∀ j, vectorCoeff p j ∈ W) : orbitSpan a p ≤ W := by
  apply Submodule.span_le.mpr
  rintro v ⟨⟨k, j⟩, rfl⟩
  induction k with
  | zero =>
    simpa [pow_zero, one_mul] using (show (fun i ↦ (p i).coeff j) ∈ W from hcoeff j)
  | succ k ih =>
    simpa [diagonalOperator, pow_succ', mul_assoc] using hstable _ ih

private theorem vectorCoeff_vectorOperator {ι : Type*} (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (j : ℕ) :
    vectorCoeff (vectorOperator a p) j =
      (j + 1 : ℚ) • vectorCoeff p (j + 1) + diagonalOperator a (vectorCoeff p j) := by
  funext i
  simp [vectorCoeff, vectorOperator, operator, diagonalOperator, Polynomial.coeff_derivative,
    mul_comm]

theorem vectorCoeff_iterate_mem_orbitSpan {ι : Type*} (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (k j : ℕ) :
    vectorCoeff ((vectorOperator a)^[k] p) j ∈ orbitSpan a p := by
  induction k generalizing j with
  | zero => exact vectorCoeff_mem_orbitSpan a p j
  | succ k ih =>
    rw [Function.iterate_succ_apply', vectorCoeff_vectorOperator]
    exact (orbitSpan a p).add_mem ((orbitSpan a p).smul_mem _ (ih _))
      (diagonalOperator_mem_orbitSpan (ih _))

/-- Evaluation of the `k`th differential polynomial at a rational point. -/
noncomputable def vectorJet {ι : Type*} (a : ι → ℚ) (p : ι → Polynomial ℚ) (k : ℕ) (x : ℚ) :
    ι → ℚ :=
  fun i ↦ ((vectorOperator a)^[k] p i).eval x

theorem operator_iterate_natDegree_le (a : ℚ) (p : Polynomial ℚ) (k : ℕ) :
    ((operator a)^[k] p).natDegree ≤ p.natDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', operator]
    simpa only [max_self] using (Polynomial.natDegree_add_le_of_le
      ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih))
      ((Polynomial.natDegree_smul_le a _).trans ih))

theorem vectorJet_mem_orbitSpan {ι : Type*} [Fintype ι] (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (k : ℕ) (x : ℚ) : vectorJet a p k x ∈ orbitSpan a p := by
  classical
  let l := univ.sup fun i ↦ (p i).natDegree
  have hdeg (i : ι) : ((vectorOperator a)^[k] p i).natDegree ≤ l := by
    rw [vectorOperator_iterate_apply]
    exact (operator_iterate_natDegree_le (a i) (p i) k).trans
      (le_sup (f := fun i ↦ (p i).natDegree) (mem_univ i))
  have he : vectorJet a p k x =
      ∑ j ∈ range (l + 1), x ^ j • vectorCoeff ((vectorOperator a)^[k] p) j := by
    funext i
    rw [vectorJet, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg i))]
    simp [vectorCoeff, mul_comm]
  rw [he]
  exact (orbitSpan a p).sum_mem (fun j _ ↦ (orbitSpan a p).smul_mem _
    (vectorCoeff_iterate_mem_orbitSpan a p k j))

private theorem operator_iterate_comp (a x : ℚ) (p : Polynomial ℚ) (k : ℕ) :
    (operator a)^[k] (p.comp (Polynomial.X + Polynomial.C x)) =
      ((operator a)^[k] p).comp (Polynomial.X + Polynomial.C x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [operator, Polynomial.derivative_comp, Polynomial.add_comp, Polynomial.smul_comp]

/-- The row series with exponential normalized to have constant term one at `x`. -/
noncomputable def formSeriesAt {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (r : ι → ℚ) (x : ℚ) : Series :=
  formSeries a (fun i ↦ (p i).comp (Polynomial.X + Polynomial.C x)) r

theorem iterate_derivative_formSeriesAt {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (r : ι → ℚ) (x : ℚ) (k : ℕ) :
    PowerSeries.derivative^[k] (formSeriesAt a p r x) =
      ∑ i, r i • (exponential (a i) * taylorHom x ((vectorOperator a)^[k] p i)) := by
  simp only [formSeriesAt, formSeries, PowerSeries.iterate_derivative_sum,
    PowerSeries.iterate_derivative_smul, iterate_derivative_exponential_mul,
    operator_iterate_comp, vectorOperator_iterate_apply]
  rfl

@[simp] theorem constantCoeff_taylorHom (x : ℚ) (p : Polynomial ℚ) :
    PowerSeries.constantCoeff (taylorHom x p) = p.eval x := by
  simp [taylorHom, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp]

theorem formSeriesAt_jet {ι : Type*} [Fintype ι] (a : ι → ℚ) (p : ι → Polynomial ℚ)
    (r : ι → ℚ) (x : ℚ) (k : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.derivative^[k] (formSeriesAt a p r x)) =
      ∑ i, r i * vectorJet a p k x i := by
  rw [iterate_derivative_formSeriesAt, map_sum]
  simp [PowerSeries.smul_eq_C_mul, vectorJet]

@[simp] theorem formSeriesAt_zero {ι : Type*} [Fintype ι] (a : ι → ℚ)
    (p : ι → Polynomial ℚ) (r : ι → ℚ) : formSeriesAt a p r 0 = formSeries a p r := by
  simp [formSeriesAt]

/-- The polynomial matrix whose columns are the first `n` differential iterates. -/
noncomputable def jetMatrix {ι : Type*} (n : ℕ) (a : ι → ℚ) (p : ι → Polynomial ℚ) :
    Matrix ι (Fin n) (Polynomial ℚ) :=
  fun i j ↦ (vectorOperator a)^[j.val] p i

/-- The row matrix after multiplying each coefficient by its coordinate exponential. -/
noncomputable def exponentialRows {ι κ : Type*} (a : ι → ℚ) (R : Matrix κ ι ℚ) :
    Matrix κ ι Series :=
  fun i j ↦ PowerSeries.C (R i j) * exponential (a j)

theorem wronskianMatrix_formSeriesAt {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (R : Matrix (Fin n) ι ℚ) (x : ℚ) :
    wronskianMatrix (fun i ↦ formSeriesAt a p (R i) x) =
      exponentialRows a R * (jetMatrix n a p).map (taylorHom x) := by
  apply Matrix.ext
  intro i j
  change PowerSeries.derivative^[j.val] (formSeriesAt a p (R i) x) = _
  rw [iterate_derivative_formSeriesAt]
  simp [exponentialRows, jetMatrix, Matrix.mul_apply, PowerSeries.smul_eq_C_mul, mul_assoc]

theorem wronskianMatrix_in_coordinates {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → ℚ) (p : ι → Polynomial ℚ) (R : Matrix (Fin n) ι ℚ)
    (E : Matrix ι (Fin n) ℚ) (P : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    (hE : jetMatrix n a p = E.map Polynomial.C * P) (x : ℚ) :
    wronskianMatrix (fun i ↦ formSeriesAt a p (R i) x) =
      (exponentialRows a R * E.map PowerSeries.C) * P.map (taylorHom x) := by
  rw [wronskianMatrix_formSeriesAt, hE]
  have hm := Matrix.map_mul (L := E.map Polynomial.C) (M := P) (f := taylorHom x)
  rw [hm, ← Matrix.mul_assoc]
  congr 2
  apply Matrix.ext
  intro i j
  simp [taylorHom]

theorem exponentialRows_mul_isUnit_det {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → ℚ) (R : Matrix (Fin n) ι ℚ) (E : Matrix ι (Fin n) ℚ)
    (h : IsUnit (R * E).det) : IsUnit (exponentialRows a R * E.map PowerSeries.C).det := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have hd : PowerSeries.constantCoeff (exponentialRows a R * E.map PowerSeries.C).det =
      ((exponentialRows a R * E.map PowerSeries.C).map PowerSeries.constantCoeff).det :=
    RingHom.map_det (PowerSeries.constantCoeff (R := ℚ)) _
  have he : ((exponentialRows a R * E.map PowerSeries.C).map PowerSeries.constantCoeff) =
      R * E := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, exponentialRows]
  rw [hd, he]
  exact h

/-- An ambient embedding of the orbit basis and its dual rows at the origin. -/
structure OrbitCoordinates {ι : Type*} [Fintype ι] (n : ℕ) (a : ι → ℚ)
    (p : ι → Polynomial ℚ) where
  embedding : Matrix ι (Fin n) ℚ
  rows : Matrix (Fin n) ι ℚ
  column_mem i : (fun j ↦ embedding j i) ∈ orbitSpan a p
  spans v : v ∈ orbitSpan a p → ∃ c, embedding.mulVec c = v
  duality : rows * embedding = 1

namespace OrbitCoordinates

variable {ι : Type*} [Fintype ι] {n : ℕ} {a : ι → ℚ} {p : ι → Polynomial ℚ}

/-- Build the ambient coordinate matrices from a dual basis on the orbit span. -/
noncomputable def ofLinearEquiv (B : orbitSpan a p ≃ₗ[ℚ] (Fin n → ℚ))
    (R : Matrix (Fin n) ι ℚ) (hR : ∀ v : orbitSpan a p, R.mulVec v.val = B v) :
    OrbitCoordinates n a p := by
  classical
  let b := (Pi.basisFun ℚ (Fin n)).map B.symm
  refine ⟨fun i j ↦ (b j).val i, R, fun j ↦ (b j).property, ?_, ?_⟩
  · intro v hv
    refine ⟨fun j ↦ b.repr ⟨v, hv⟩ j, ?_⟩
    funext i
    let eval : orbitSpan a p →ₗ[ℚ] ℚ := LinearMap.proj i ∘ₗ (orbitSpan a p).subtype
    have he := congrArg eval (b.sum_repr ⟨v, hv⟩)
    simp only [map_sum, map_smul, eval, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, smul_eq_mul] at he
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using he
  · apply Matrix.ext
    intro i j
    have he := congrFun (hR (b j)) i
    change (∑ k, R i k * (b j).val k) = _
    simpa [Matrix.mulVec, dotProduct, b, Matrix.one_apply, Pi.single_apply,
      eq_comm] using he

private theorem linearIndependent_rows (C : OrbitCoordinates n a p) :
    LinearIndependent ℚ (fun i ↦ formSeries a p (C.rows i)) := by
  apply linearIndependent_formSeries_of_spanning_orbits
  intro c hc
  let F : (ι → ℚ) →ₗ[ℚ] ℚ := ∑ j, (∑ s, c s * C.rows s j) • (LinearMap.proj j)
  have hF (v : ι → ℚ) : F v = ∑ j, (∑ s, c s * C.rows s j) * v j := by
    simp [F]
  have hvan : orbitSpan a p ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro v ⟨⟨k, j⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((hF _).trans (hc k j))
  funext i
  have hv := LinearMap.mem_ker.mp (hvan (C.column_mem i))
  rw [hF] at hv
  calc
    c i = ∑ s, c s * (C.rows * C.embedding) s i := by simp [C.duality, Matrix.one_apply]
    _ = ∑ j, (∑ s, c s * C.rows s j) * C.embedding j i := by
      simp only [Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = 0 := hv

/-- The polynomial columns expressed in the chosen orbit basis. -/
noncomputable def coordinateJets (C : OrbitCoordinates n a p) :
    Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  C.rows.map Polynomial.C * jetMatrix n a p

private theorem jetMatrix_factor (C : OrbitCoordinates n a p) :
    jetMatrix n a p = C.embedding.map Polynomial.C * C.coordinateJets := by
  apply Matrix.ext
  intro i j
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  let v := vectorCoeff ((vectorOperator a)^[j.val] p) k
  obtain ⟨u, hu⟩ := C.spans v (vectorCoeff_iterate_mem_orbitSpan a p j.val k)
  have h : C.embedding.mulVec (C.rows.mulVec v) = v := by
    rw [← hu, Matrix.mulVec_mulVec u C.rows C.embedding, C.duality, Matrix.one_mulVec]
  have h' := congrFun h i
  simpa only [Matrix.mulVec, dotProduct, v, vectorCoeff, coordinateJets, Matrix.mul_apply,
    Matrix.map_apply, jetMatrix, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] using h'.symm

private theorem degree_coordinateJets_le (C : OrbitCoordinates n a p) {l : ℕ}
    (h : ∀ i, (p i).natDegree ≤ l) (i j : Fin n) : (C.coordinateJets i j).natDegree ≤ l := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  change (Polynomial.C (C.rows i k) * ((vectorOperator a)^[j.val] p k)).natDegree ≤ l
  rw [vectorOperator_iterate_apply, ← Polynomial.smul_eq_C_mul]
  exact (Polynomial.natDegree_smul_le _ _).trans
    ((operator_iterate_natDegree_le _ _ _).trans (h k))

private theorem det_coordinateJets_ne_zero (C : OrbitCoordinates n a p) :
    C.coordinateJets.det ≠ 0 := by
  apply det_ne_zero_of_wronskian
    (wronskianMatrix_in_coordinates a p C.rows C.embedding C.coordinateJets C.jetMatrix_factor 0)
  simpa using C.linearIndependent_rows

/-- The origin order bound on the actual span of the coefficient orbits. -/
theorem one_point_order (C : OrbitCoordinates n a p) {l : ℕ}
    (h : ∀ i, (p i).natDegree ≤ l) (S : ℕ) (weights : Fin n → ℕ)
    (hjets : ∀ i k, k < S * weights i → ∑ j, C.rows i j * vectorJet a p k 0 j = 0) :
    S * (∑ i, weights i) ≤ n * l + n ^ 2 := by
  rw [mul_sum]
  refine one_point_wronskian_bound C.det_coordinateJets_ne_zero (C.degree_coordinateJets_le h)
    (exponentialRows_mul_isUnit_det a C.rows C.embedding (by simp [C.duality]))
    (wronskianMatrix_in_coordinates a p C.rows C.embedding C.coordinateJets C.jetMatrix_factor 0)
    (fun i ↦ S * weights i) ?_
  intro i k hk
  rw [formSeriesAt_jet]
  exact hjets i k hk

/-- The two-point bound using a nonzero terminal row completed to dual coordinates. -/
theorem two_point_order (C : OrbitCoordinates n a p) {l : ℕ}
    (h : ∀ i, (p i).natDegree ≤ l) (S : ℕ) (weights : Fin n → ℕ)
    (hjets : ∀ i k, k < S * weights i → ∑ j, C.rows i j * vectorJet a p k 0 j = 0)
    (R : Matrix (Fin n) ι ℚ) (hR : IsUnit (R * C.embedding).det) (row : Fin n) (L : ℕ)
    (hterminal : ∀ k < L, ∑ j, R row j * vectorJet a p k 1 j = 0) :
    S * (∑ i, weights i) + L ≤ n * l + 2 * n ^ 2 := by
  classical
  let r (i : Fin n) := if i = row then L else 0
  have hr : ∑ i, r i = L := by simp [r]
  rw [mul_sum, ← hr]
  refine two_point_wronskian_bound C.det_coordinateJets_ne_zero (C.degree_coordinateJets_le h)
    (by norm_num : (0 : ℚ) ≠ 1)
    (exponentialRows_mul_isUnit_det a C.rows C.embedding (by simp [C.duality]))
    (exponentialRows_mul_isUnit_det a R C.embedding hR)
    (wronskianMatrix_in_coordinates a p C.rows C.embedding C.coordinateJets C.jetMatrix_factor 0)
    (wronskianMatrix_in_coordinates a p R C.embedding C.coordinateJets C.jetMatrix_factor 1)
    (fun i ↦ S * weights i) r ?_ ?_
  · intro i k hk
    rw [formSeriesAt_jet]
    exact hjets i k hk
  · intro i k hk
    rw [formSeriesAt_jet]
    by_cases hi : i = row
    · subst i
      exact hterminal k (by simpa [r] using hk)
    · simp [r, hi] at hk

/-- The two-point bound when the form at one is nonzero on the coefficient orbits. -/
theorem two_point_order_of_nonzero_row (C : OrbitCoordinates n a p) {l : ℕ}
    (h : ∀ i, (p i).natDegree ≤ l) (S : ℕ) (weights : Fin n → ℕ)
    (hjets : ∀ i k, k < S * weights i → ∑ j, C.rows i j * vectorJet a p k 0 j = 0)
    (y : ι → ℚ) (hy : ∃ v ∈ orbitSpan a p, dotProduct y v ≠ 0) (L : ℕ)
    (hterminal : ∀ k < L, ∑ j, y j * vectorJet a p k 1 j = 0) :
    S * (∑ i, weights i) + L ≤ n * l + 2 * n ^ 2 := by
  classical
  let z := Matrix.vecMul y C.embedding
  have hz : z ≠ 0 := by
    obtain ⟨v, hv, hyv⟩ := hy
    obtain ⟨c, rfl⟩ := C.spans v hv
    intro hzero
    apply hyv
    rw [Matrix.dotProduct_mulVec]
    change dotProduct z c = 0
    rw [hzero, zero_dotProduct]
  obtain ⟨row, hrow⟩ : ∃ j, z j ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let R := C.rows.updateRow row y
  have hRdet : (R * C.embedding).det = z row := by
    rw [show R = C.rows.updateRow row y from rfl, Matrix.updateRow_mul, C.duality]
    change ((1 : Matrix (Fin n) (Fin n) ℚ).updateRow row z).det = z row
    have hcomb : (∑ j, z j • (1 : Matrix (Fin n) (Fin n) ℚ) j) = z := by
      funext j
      simp [Matrix.one_apply]
    simpa [hcomb] using Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℚ) row z
  refine C.two_point_order h S weights hjets R (hRdet.symm ▸ hrow.isUnit) row L ?_
  intro k hk
  simpa [R] using hterminal k hk

end OrbitCoordinates

/-- A rational row regarded as a linear form on the coordinate space. -/
def rowForm {ι : Type*} [Fintype ι] (r : ι → ℚ) : (ι → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, r i • LinearMap.proj i

@[simp] theorem rowForm_apply {ι : Type*} [Fintype ι] (r v : ι → ℚ) :
    rowForm r v = ∑ i, r i * v i := by simp [rowForm]

theorem orbitSpan_ne_bot_of_polynomial_ne_zero {ι : Type*} {a : ι → ℚ}
    {p : ι → Polynomial ℚ} (hp : p ≠ 0) : orbitSpan a p ≠ ⊥ := by
  intro h
  apply hp
  funext i
  ext j
  have hm : vectorCoeff p j ∈ orbitSpan a p := vectorCoeff_mem_orbitSpan a p j
  rw [h] at hm
  simpa [vectorCoeff] using congrFun ((Submodule.mem_bot (R := ℚ)).mp hm) i

section WeightedOrders

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem exists_weighted_coordinates (a : ι → ℚ) (p : ι → Polynomial ℚ)
    (f : κ → ι → ℚ) (b : κ → ℕ) (B : ℕ) (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (rowForm ∘ f)) = ⊤) :
    ∃ s : Fin (Module.finrank ℚ (Module.Dual ℚ (orbitSpan a p))) ↪ κ,
      ∃ C : OrbitCoordinates (Module.finrank ℚ (Module.Dual ℚ (orbitSpan a p))) a p,
        (∀ i, C.rows i = f (s i)) ∧
        ∑ i, b (s i) = filtrationCost (rowForm ∘ f) b B (orbitSpan a p) := by
  let W := orbitSpan a p
  obtain ⟨s, basis, hs, hcost, _⟩ := exists_basis_weight_eq_filtrationCost (rowForm ∘ f)
    b B hb hspan W
  let E := (Module.evalEquiv ℚ W).trans basis.dualBasis.equivFun
  let R : Matrix (Fin (Module.finrank ℚ (Module.Dual ℚ W))) ι ℚ := fun i => f (s i)
  have hR (v : W) : R.mulVec v.val = E v := by
    funext i
    change (∑ j, f (s i) j * v.val j) = basis.dualBasis.equivFun (Module.evalEquiv ℚ W v) i
    simp [Module.Basis.dualBasis_equivFun, hs, rowForm_apply]
  exact ⟨s, OrbitCoordinates.ofLinearEquiv E R hR, fun _ => rfl, hcost⟩

/-- The origin bound with the greedy filtration cost on the coefficient-orbit span. -/
theorem weighted_origin_order (a : ι → ℚ) (p : ι → Polynomial ℚ)
    (f : κ → ι → ℚ) (b : κ → ℕ) (B S l : ℕ) (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (rowForm ∘ f)) = ⊤)
    (hdeg : ∀ i, (p i).natDegree ≤ l)
    (hjets : ∀ j k, k < S * b j → rowForm (f j) (vectorJet a p k 0) = 0) :
    let W := orbitSpan a p
    let h := Module.finrank ℚ W
    S * filtrationCost (rowForm ∘ f) b B W ≤ h * l + h^2 := by
  obtain ⟨s, C, hs, hcost⟩ := exists_weighted_coordinates a p f b B hb hspan
  have h := C.one_point_order hdeg S (b ∘ s) (fun i k hk => by
    rw [hs, ← rowForm_apply]
    exact hjets (s i) k hk)
  change S * (∑ i, b (s i)) ≤ _ at h
  simpa only [hcost, Subspace.dual_finrank_eq] using h

/-- Lemma 2.1. The two-point bound with the greedy filtration cost and a nonzero terminal row. -/
theorem weighted_two_point_order (a : ι → ℚ) (p : ι → Polynomial ℚ)
    (f : κ → ι → ℚ) (b : κ → ℕ) (B S l : ℕ) (hb : ∀ j, b j ≤ B)
    (hspan : Submodule.span ℚ (Set.range (rowForm ∘ f)) = ⊤)
    (hdeg : ∀ i, (p i).natDegree ≤ l)
    (hjets : ∀ j k, k < S * b j → rowForm (f j) (vectorJet a p k 0) = 0)
    (y : ι → ℚ) (L : ℕ) (hy : ∃ v ∈ orbitSpan a p, rowForm y v ≠ 0)
    (hterminal : ∀ k < L, rowForm y (vectorJet a p k 1) = 0) :
    let W := orbitSpan a p
    let h := Module.finrank ℚ W
    S * filtrationCost (rowForm ∘ f) b B W + L ≤ h * l + 2 * h^2 := by
  obtain ⟨s, C, hs, hcost⟩ := exists_weighted_coordinates a p f b B hb hspan
  have h := C.two_point_order_of_nonzero_row hdeg S (b ∘ s) (fun i k hk => by
    rw [hs, ← rowForm_apply]
    exact hjets (s i) k hk) y
    (by simpa [rowForm_apply, dotProduct] using hy) L (fun k hk => by
      rw [← rowForm_apply]
      exact hterminal k hk)
  change S * (∑ i, b (s i)) + L ≤ _ at h
  simpa only [hcost, Subspace.dual_finrank_eq] using h

end WeightedOrders

end Differential
end EffectiveEM.Subspace
