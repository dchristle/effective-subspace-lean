import EffectiveEM.Subspace.EffectiveBox
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial matrix lift for the effective exponential subspace box -/

open scoped BigOperators Matrix Polynomial

namespace EffectiveEM.Subspace

noncomputable section

open Matrix Polynomial

variable {ι : Type*} [Fintype ι]

/-- Evaluation of an integral polynomial at Euler's number. -/
def evalAtE : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) (Real.exp 1)

/-- The coefficient of degree `k` in component `j` of `U₁ᵀ p`. -/
def matrixCoefficientRow {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X])
    (jk : ι × Fin (G + δ + 1)) (id : ι × Fin (G + 1)) : ℤ :=
  if (id.2 : ℕ) ≤ jk.2 then (U₁ id.1 jk.1).coeff (jk.2 - id.2) else 0

/-- A coefficient vector represents a polynomial of degree at most `G`. -/
def boundedPolynomial {𝕜 : Type*} [Semiring 𝕜] {G : ℕ} (p : Fin (G + 1) → 𝕜) : 𝕜[X] :=
  ∑ d : Fin (G + 1), Polynomial.monomial (d : ℕ) (p d)

theorem boundedPolynomial_natDegree_le {𝕜 : Type*} [Semiring 𝕜] {G : ℕ}
    (p : Fin (G + 1) → 𝕜) : (boundedPolynomial p).natDegree ≤ G := by
  unfold boundedPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ d.isLt)

/-- The integer row gives coefficient extraction after passing to real coefficients. -/
theorem matrixCoefficientRow_apply {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X])
    (jk : ι × Fin (G + δ + 1)) (p : ι × Fin (G + 1) → ℝ) :
    ∑ id, (matrixCoefficientRow U₁ jk id : ℝ) * p id =
      (∑ i, (U₁ i jk.1).map (Int.castRingHom ℝ) *
        boundedPolynomial (fun d => p (i, d))).coeff jk.2 := by
  rw [Fintype.sum_prod_type]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [boundedPolynomial, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hd' : (d : ℕ) ≤ (jk.2 : ℕ)
  · have h := Nat.sub_add_cancel hd'
    simp only [matrixCoefficientRow, ite_eq_left hd']
    conv_rhs => rw [← h]
    rw [Polynomial.coeff_mul_monomial, Polynomial.coeff_map]
    simp
  · simp only [matrixCoefficientRow, ite_eq_right hd', Int.cast_zero, zero_mul]
    rw [Polynomial.coeff_mul, Finset.sum_eq_zero]
    intro k hk
    have hk' := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega : k.2 ≠ (d : ℕ)), mul_zero]

/-- Exponential scaling by degree turns evaluation at `e` into evaluation at `1`. -/
theorem eval_exp_scaled_polynomial {G : ℕ} (p : Fin (G + 1) → ℝ) :
    (boundedPolynomial (fun d => Real.exp (-(d : ℝ)) * p d)).eval (Real.exp 1) =
      ∑ d, p d := by
  simp only [boundedPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  have h : (Real.exp 1) ^ (d : ℕ) = Real.exp (d : ℝ) := by
    rw [← Real.exp_natCast_mul, mul_one]
  rw [h, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem matrixCoefficientRow_exp_sum {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X])
    (hdegree : ∀ i j, (U₁ i j).natDegree ≤ δ) (j : ι) (p : ι × Fin (G + 1) → ℝ) :
    ∑ k : Fin (G + δ + 1), (Real.exp 1) ^ (k : ℕ) *
      (∑ id, (matrixCoefficientRow U₁ (j, k) id : ℝ) *
        (Real.exp (-(id.2 : ℝ)) * p id)) =
      ((U₁.map evalAtE)ᵀ *ᵥ fun i => ∑ d, p (i, d)) j := by
  let q := fun i : ι => boundedPolynomial (fun d => Real.exp (-(d : ℝ)) * p (i, d))
  let P := ∑ i, (U₁ i j).map (Int.castRingHom ℝ) * q i
  have hP : P.natDegree ≤ G + δ := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_mul_le ..).trans ?_
    calc
      _ ≤ δ + G := add_le_add ((Polynomial.natDegree_map_le ..).trans (hdegree i j))
        (boundedPolynomial_natDegree_le _)
      _ = G + δ := Nat.add_comm _ _
  calc
    _ = ∑ k : Fin (G + δ + 1), P.coeff k * (Real.exp 1) ^ (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [matrixCoefficientRow_apply, mul_comm]
    _ = P.eval (Real.exp 1) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ => P.coeff k * (Real.exp 1) ^ k) _
    _ = _ := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.map_apply, q, eval_exp_scaled_polynomial]
      simp [evalAtE, Polynomial.eval_map]

/-- Evaluation preserves the polynomial left-inverse identity. -/
theorem polynomial_left_inverse_eval {M U₁ : Matrix ι ι ℤ[X]} {a : ℤ[X]}
    [DecidableEq ι] (h : U₁ * M = a • 1) :
    U₁.map evalAtE * M.map evalAtE = evalAtE a • 1 := by
  rw [← Matrix.map_mul, h]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Expand the matrix inverse at `e` into the integral coefficient forms of the lift. -/
theorem polynomial_matrix_lift_identity {G δ : ℕ} [DecidableEq ι]
    (M U₁ : Matrix ι ι ℤ[X]) (a : ℤ[X]) (hdegree : ∀ i j, (U₁ i j).natDegree ≤ δ)
    (hleft : U₁.map evalAtE * M.map evalAtE = evalAtE a • 1) (ha : evalAtE a ≠ 0)
    (x : ι → ℤ) (p : ι × Fin (G + 1) → ℝ) :
    ∑ id, (x id.1 : ℝ) * p id =
      ∑ jk : ι × Fin (G + δ + 1),
        ((Real.exp 1) ^ (jk.2 : ℕ) * ((M.map evalAtE) *ᵥ fun i => (x i : ℝ)) jk.1 /
          evalAtE a) *
        (∑ id, (matrixCoefficientRow U₁ jk id : ℝ) * (Real.exp (-(id.2 : ℝ)) * p id)) := by
  let g : ι → ℝ := fun i => ∑ d, p (i, d)
  let xR : ι → ℝ := fun i => x i
  let Mx := (M.map evalAtE) *ᵥ xR
  have hM : (U₁.map evalAtE) *ᵥ Mx = evalAtE a • xR := by
    change (U₁.map evalAtE) *ᵥ ((M.map evalAtE) *ᵥ xR) = _
    rw [Matrix.mulVec_mulVec, hleft, Matrix.smul_mulVec, Matrix.one_mulVec]
  calc
    _ = g ⬝ᵥ xR := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, g, xR, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = (g ⬝ᵥ ((U₁.map evalAtE) *ᵥ Mx)) / evalAtE a := by
      rw [hM]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ ha]
    _ = Mx ⬝ᵥ ((U₁.map evalAtE)ᵀ *ᵥ g) / evalAtE a := by
      rw [Matrix.dotProduct_transpose_mulVec]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← matrixCoefficientRow_exp_sum U₁ hdegree j p, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Mx, xR]
      ring

/-- The loss of one weight allows passing from the real scale to an integer scale. -/
theorem successor_scale_pow_le (t v : ℕ) (ht : 4 ≤ t) (hv : 2 * v ≤ t) :
    ((t : ℝ) + 1) ^ ((t + 1) * v) ≤ (t : ℝ) ^ (t * (v + 1)) := by
  have hp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h1 : ((t : ℝ) + 1) ^ t ≤ Real.exp 1 * (t : ℝ) ^ t := by
    calc
      _ = (1 + (t : ℝ)⁻¹) ^ t * (t : ℝ) ^ t := by
        rw [← mul_pow]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (by positivity)
  have h2 : 3 * ((t : ℝ) + 1) ≤ (t : ℝ) ^ 2 := by
    have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (t : ℝ) - 4 by linarith)
      (show (0 : ℝ) ≤ (t : ℝ) + 1 by linarith)]
  have h3 : ((t : ℝ) + 1) ^ (t + 1) ≤ (t : ℝ) ^ (t + 2) := by
    calc
      _ ≤ Real.exp 1 * ((t : ℝ) + 1) * (t : ℝ) ^ t := by
        rw [pow_succ, mul_right_comm]
        gcongr
      _ ≤ 3 * ((t : ℝ) + 1) * (t : ℝ) ^ t := by gcongr; exact Real.exp_one_lt_three.le
      _ ≤ (t : ℝ) ^ (t + 2) := by rw [pow_add, mul_comm]; gcongr
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h3 v).trans ?_
  rw [← pow_mul]
  refine pow_le_pow_right₀ ?_ ?_
  · exact_mod_cast (by omega : 1 ≤ t)
  · calc
      (t + 2) * v = t * v + 2 * v := Nat.add_mul _ _ _
      _ ≤ t * v + t := Nat.add_le_add_left hv _
      _ = t * (v + 1) := by rw [Nat.mul_succ]

/-- Choose the integer scale by bracketing `q` between consecutive powers. -/
theorem exists_discrete_scale (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {q : ℝ}
    (hq : (T : ℝ) ^ (R * T) ≤ q) :
    ∃ t : ℕ, T ≤ t ∧ (t : ℝ) ^ (R * t) ≤ q ∧ q < ((t : ℝ) + 1) ^ (R * (t + 1)) := by
  have h : ∃ t : ℕ, q < ((t : ℝ) + 1) ^ (R * (t + 1)) := by
    obtain ⟨s, hs⟩ := exists_nat_gt q
    refine ⟨s, hs.trans_le ?_⟩
    calc
      (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
      _ = ((s : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((s : ℝ) + 1) ^ (R * (s + 1)) :=
        pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ s by positivity])
          (Nat.mul_pos (by omega) (Nat.succ_pos _))
  let t := Nat.find h
  have hhi : q < ((t : ℝ) + 1) ^ (R * (t + 1)) := Nat.find_spec h
  have hTt : T ≤ t := by
    by_contra! hbad
    have hle : (t : ℝ) + 1 ≤ T := by exact_mod_cast (by omega : t + 1 ≤ T)
    have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hp : ((t : ℝ) + 1) ^ (R * (t + 1)) ≤ (T : ℝ) ^ (R * T) :=
      (pow_le_pow_left₀ (by positivity) hle _).trans
        (pow_le_pow_right₀ hTreal (Nat.mul_le_mul_left R (by omega)))
    exact (not_lt_of_ge (hp.trans hq)) hhi
  have ht : 0 < t := by omega
  have hprev : ((↑(t - 1) : ℝ) + 1) ^ (R * (t - 1 + 1)) ≤ q :=
    le_of_not_gt (Nat.find_min h (show t - 1 < t by omega))
  have ht' : t - 1 + 1 = t := by omega
  have hc : ((↑(t - 1) : ℝ) + 1) = t := by exact_mod_cast ht'
  exact ⟨t, hTt, by simpa only [ht', hc] using hprev, hhi⟩

/-- The real box gives the discrete multiplier bound with weight `v + 1`. -/
theorem matrix_lift_multiplier_bound {G δ B R t v : ℕ} {a M₀ q c : ℝ}
    (ha : a ≠ 0) (hM₀ : 0 ≤ M₀) (ht : 4 ≤ t) (hv : 2 * v ≤ t)
    (hlo : (t : ℝ) ^ (R * t) ≤ q) (hhi : q < ((t : ℝ) + 1) ^ (R * (t + 1)))
    (hbox : q ^ B * |c| ≤ M₀ * q ^ v) (k : Fin (G + δ + 1)) :
    (t : ℝ) ^ (R * t * B) * |(Real.exp 1) ^ (k : ℕ) * c / a| ≤
      max 1 (M₀ * (Real.exp 1) ^ (G + δ) / |a|) * (t : ℝ) ^ (R * t * (v + 1)) := by
  have hq : 0 ≤ q := (by positivity : 0 ≤ (t : ℝ) ^ (R * t)).trans hlo
  have hpower : q ^ v ≤ (t : ℝ) ^ (R * t * (v + 1)) := by
    calc
      _ ≤ (((t : ℝ) + 1) ^ (R * (t + 1))) ^ v := pow_le_pow_left₀ hq hhi.le _
      _ = (((t : ℝ) + 1) ^ ((t + 1) * v)) ^ R := by
        simp only [← pow_mul]
        congr 1
        ring
      _ ≤ ((t : ℝ) ^ (t * (v + 1))) ^ R :=
        pow_le_pow_left₀ (by positivity) (successor_scale_pow_le t v ht hv) _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have he : (Real.exp 1) ^ (k : ℕ) ≤ (Real.exp 1) ^ (G + δ) :=
    pow_le_pow_right₀ (by simp)
      (Nat.le_of_lt_succ k.isLt)
  rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (Real.exp 1) ^ (k : ℕ) by positivity), pow_mul]
  calc
    _ = ((Real.exp 1) ^ (k : ℕ) / |a|) * (((t : ℝ) ^ (R * t)) ^ B * |c|) := by ring
    _ ≤ ((Real.exp 1) ^ (G + δ) / |a|) * (q ^ B * |c|) := by
      gcongr
    _ ≤ ((Real.exp 1) ^ (G + δ) / |a|) * (M₀ * q ^ v) := by gcongr
    _ = (M₀ * (Real.exp 1) ^ (G + δ) / |a|) * q ^ v := by ring
    _ ≤ _ := by
      have hM : 0 ≤ M₀ * (Real.exp 1) ^ (G + δ) / |a| :=
        div_nonneg (mul_nonneg hM₀ (by positivity)) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left hpower hM).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- An integral moment of the coefficient vector under the diagonal action. -/
def degreeMoment {G : ℕ} (p : ι × Fin (G + 1) → ℤ) (j : ℕ) (i : ι) : ℤ :=
  ∑ d : Fin (G + 1), (-(d : ℤ)) ^ j * p (i, d)

/-- Some moment through degree `G` of a nonzero coefficient vector is nonzero. -/
theorem exists_nonzero_degree_moment {G : ℕ} {p : ι × Fin (G + 1) → ℤ} (hp : p ≠ 0) :
    ∃ j : Fin (G + 1), degreeMoment p j ≠ 0 := by
  by_contra! h
  let nodes : Fin (G + 1) → ℚ := fun d => -(d : ℚ)
  have hinj : Function.Injective nodes := by
    intro d e heq
    apply Fin.ext
    have heq' : (d : ℚ) = (e : ℚ) := neg_injective heq
    exact_mod_cast heq'
  have hunit : IsUnit (Matrix.vandermonde nodes) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj))
  apply hp
  funext ⟨i, d⟩
  have heq : (fun e => (p (i, e) : ℚ)) ᵥ* Matrix.vandermonde nodes =
      0 ᵥ* Matrix.vandermonde nodes := by
    ext j
    have hj := congrFun (h j) i
    have hj' : (degreeMoment p j i : ℚ) = 0 := by exact_mod_cast hj
    simpa only [degreeMoment, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_natCast, Matrix.zero_vecMul, Pi.zero_apply, Matrix.vecMul, dotProduct,
      Matrix.vandermonde_apply, nodes, mul_comm, mul_zero, Finset.sum_const_zero] using hj'
  have hd := congrFun (Matrix.vecMul_injective_iff_isUnit.mpr hunit heq) d
  change (p (i, d) : ℚ) = 0 at hd
  change p (i, d) = 0
  exact_mod_cast hd

omit [Fintype ι] in
/-- The moment extraction increases height by at most `(G+1)^(G+1)`. -/
theorem degree_moment_abs_le {G : ℕ} (p : ι × Fin (G + 1) → ℤ) (E : ℤ)
    (hE : ∀ id, |p id| ≤ E) (k : Fin (G + 1)) (i : ι) :
    |degreeMoment p k i| ≤ (G + 1 : ℤ) ^ (G + 1) * E := by
  unfold degreeMoment
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _d : Fin (G + 1), (G + 1 : ℤ) ^ G * E := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' : (d : ℤ) ≤ (G + 1 : ℤ) := by exact_mod_cast d.isLt.le
      have hdp := (pow_le_pow_left₀ (show (0 : ℤ) ≤ d by positivity) hd' (k : ℕ)).trans
        (pow_le_pow_right₀ (show (1 : ℤ) ≤ (G + 1 : ℤ) by omega) (Nat.le_of_lt_succ k.isLt))
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ d)]
      exact mul_le_mul hdp (hE (i, d)) (abs_nonneg _) (by positivity)
    _ = _ := by simp [pow_succ, mul_left_comm, mul_comm]

/-- The coefficient forms and the extra coordinate forms of weight zero. -/
abbrev MatrixLiftIndex (ι : Type*) (G δ : ℕ) := (ι × Fin (G + δ + 1)) ⊕ (ι × Fin (G + 1))

def matrixLiftRow [DecidableEq ι] {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X]) :
    MatrixLiftIndex ι G δ → (ι × Fin (G + 1) → ℤ)
  | .inl jk => matrixCoefficientRow U₁ jk
  | .inr i => fun id => if i = id then 1 else 0

def matrixLiftWeight {G δ : ℕ} (v : ι → ℕ) : MatrixLiftIndex ι G δ → ℕ
  | .inl jk => v jk.1 + 1
  | .inr _ => 0

/-- The sum of all row weights bounds the cost of any subfamily of rows. -/
theorem matrix_lift_row_subfamily_weight_le {G δ : ℕ} (v : ι → ℕ)
    (rows : Finset (MatrixLiftIndex ι G δ)) :
    ∑ j ∈ rows, matrixLiftWeight v j ≤ (G + δ + 1) * ∑ i, (v i + 1) := by
  classical
  calc
    _ ≤ ∑ j : MatrixLiftIndex ι G δ, matrixLiftWeight v j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [matrixLiftWeight, Finset.mul_sum, mul_comm]

/-- Every basis drawn from the lift's rows meets the slope hypothesis under the cost bound. -/
theorem matrix_lift_cost_lt {G δ B : ℕ} (v : ι → ℕ)
    (hcost : (G + δ + 1) * ∑ i, (v i + 1) < B * (Fintype.card ι * (G + 1)))
    (rows : Finset (MatrixLiftIndex ι G δ)) :
    ∑ j ∈ rows, matrixLiftWeight v j < B * Fintype.card (ι × Fin (G + 1)) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (matrix_lift_row_subfamily_weight_le v rows).trans_lt hcost

/-- From a fixed subspace that the discrete box annihilates, show a fixed degree moment
annihilates all sufficiently large real boxes. -/
theorem polynomial_matrix_lift_fixed_normal_at {G δ B R tStar : ℕ} [DecidableEq ι]
    (M U₁ : Matrix ι ι ℤ[X]) (a : ℤ[X]) (hdegree : ∀ i j, (U₁ i j).natDegree ≤ δ)
    (hleft : U₁.map evalAtE * M.map evalAtE = evalAtE a • 1) (ha : evalAtE a ≠ 0)
    (v : ι → ℕ) (M₀ : ℝ) (hM₀ : 1 ≤ M₀) (hR : 1 ≤ R) (htStar : 4 ≤ tStar)
    (U : Submodule ℚ (ι × Fin (G + 1) → ℚ))
    (hstable : ∀ x ∈ U, (fun id => -(id.2 : ℚ) * x id) ∈ U)
    (p : ι × Fin (G + 1) → ℤ) (hpU : (fun id => (p id : ℚ)) ∈ U) (k : Fin (G + 1))
    (hbox : ∀ t ≥ tStar, ∀ y : ι × Fin (G + 1) → ℤ,
      ∀ z : MatrixLiftIndex ι G δ → ℝ,
        (∀ s : ι × Fin (G + 1) → ℝ,
          ∑ id, (y id : ℝ) * s id =
            ∑ j, z j * (∑ id, (matrixLiftRow U₁ j id : ℝ) * (Real.exp (-(id.2 : ℝ)) * s id))) →
        (∀ j, (t : ℝ) ^ (R * t * B) * |z j| ≤
          max 1 (M₀ * (Real.exp 1) ^ (G + δ) / |evalAtE a|) *
            (t : ℝ) ^ (R * t * matrixLiftWeight v j)) →
        ∀ s ∈ U, ∑ id, (y id : ℚ) * s id = 0) :
    ∀ (q : ℝ) (x : ι → ℤ),
      let T := max tStar (2 * Finset.univ.sup v)
      (T : ℝ) ^ (R * T) ≤ q →
      (∀ j, q ^ B * |((M.map evalAtE) *ᵥ fun i => (x i : ℝ)) j| ≤ M₀ * q ^ v j) →
      ∑ i, degreeMoment p k i * x i = 0 := by
  have hpow : ∀ j : ℕ, (fun id => (-(id.2 : ℚ)) ^ j * (p id : ℚ)) ∈ U := by
    intro j
    induction j with
    | zero => simpa using hpU
    | succ j ih =>
      convert hstable _ ih using 1
      ext id
      rw [pow_succ]
      ring
  intro q x T hq hreal
  have hT : 4 ≤ T := htStar.trans (le_max_left _ _)
  obtain ⟨t, hTt, hlo, hhi⟩ := exists_discrete_scale R T hR (by omega) hq
  let y := fun id : ι × Fin (G + 1) => x id.1
  let z : MatrixLiftIndex ι G δ → ℝ := Sum.elim
    (fun jk => (Real.exp 1) ^ (jk.2 : ℕ) * ((M.map evalAtE) *ᵥ fun i => (x i : ℝ)) jk.1 /
      evalAtE a) (fun _ => 0)
  have hrepr (s : ι × Fin (G + 1) → ℝ) :
      ∑ id, (y id : ℝ) * s id =
        ∑ j, z j * (∑ id, (matrixLiftRow U₁ j id : ℝ) * (Real.exp (-(id.2 : ℝ)) * s id)) := by
    rw [Fintype.sum_sum_type]
    simpa [y, z, matrixLiftRow] using polynomial_matrix_lift_identity M U₁ a hdegree hleft ha x s
  have hbound (j : MatrixLiftIndex ι G δ) :
      (t : ℝ) ^ (R * t * B) * |z j| ≤
        max 1 (M₀ * (Real.exp 1) ^ (G + δ) / |evalAtE a|) *
          (t : ℝ) ^ (R * t * matrixLiftWeight v j) := by
    cases j with
    | inl jk =>
      have htv : 2 * v jk.1 ≤ t :=
        (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ jk.1))).trans
          ((le_max_right _ _).trans hTt)
      exact matrix_lift_multiplier_bound ha (zero_le_one.trans hM₀) (hT.trans hTt) htv
        hlo hhi (hreal jk.1) jk.2
    | inr j => simp [z, matrixLiftWeight]
  have hz := hbox t ((le_max_left _ _).trans hTt) y z hrepr hbound _ (hpow k)
  rw [Fintype.sum_prod_type] at hz
  have hzR : (∑ i, ((degreeMoment p k i : ℤ) : ℚ) * (x i : ℚ)) = 0 := by
    simpa only [degreeMoment, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_natCast, Finset.sum_mul, Finset.mul_sum, y, mul_comm, mul_left_comm, mul_assoc] using hz
  exact_mod_cast hzR

theorem polynomial_matrix_lift_fixed_normal {G δ B R tStar : ℕ} [DecidableEq ι]
    (M U₁ : Matrix ι ι ℤ[X]) (a : ℤ[X]) (hdegree : ∀ i j, (U₁ i j).natDegree ≤ δ)
    (hleft : U₁.map evalAtE * M.map evalAtE = evalAtE a • 1) (ha : evalAtE a ≠ 0)
    (v : ι → ℕ) (M₀ : ℝ) (hM₀ : 1 ≤ M₀) (hR : 1 ≤ R) (htStar : 4 ≤ tStar)
    (U : Submodule ℚ (ι × Fin (G + 1) → ℚ))
    (hstable : ∀ x ∈ U, (fun id => -(id.2 : ℚ) * x id) ∈ U)
    (p : ι × Fin (G + 1) → ℤ) (hp : p ≠ 0) (hpU : (fun id => (p id : ℚ)) ∈ U)
    (hbox : ∀ t ≥ tStar, ∀ y : ι × Fin (G + 1) → ℤ,
      ∀ z : MatrixLiftIndex ι G δ → ℝ,
        (∀ s : ι × Fin (G + 1) → ℝ,
          ∑ id, (y id : ℝ) * s id =
            ∑ j, z j * (∑ id, (matrixLiftRow U₁ j id : ℝ) * (Real.exp (-(id.2 : ℝ)) * s id))) →
        (∀ j, (t : ℝ) ^ (R * t * B) * |z j| ≤
          max 1 (M₀ * (Real.exp 1) ^ (G + δ) / |evalAtE a|) *
            (t : ℝ) ^ (R * t * matrixLiftWeight v j)) →
        ∀ s ∈ U, ∑ id, (y id : ℚ) * s id = 0) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ (∃ k : Fin (G + 1), w = degreeMoment p k) ∧
      ∀ (q : ℝ) (x : ι → ℤ),
        let T := max tStar (2 * Finset.univ.sup v)
        (T : ℝ) ^ (R * T) ≤ q →
        (∀ j, q ^ B * |((M.map evalAtE) *ᵥ fun i => (x i : ℝ)) j| ≤ M₀ * q ^ v j) →
        ∑ i, w i * x i = 0 := by
  obtain ⟨k, hk⟩ := exists_nonzero_degree_moment hp
  exact ⟨degreeMoment p k, hk, ⟨k, rfl⟩,
    polynomial_matrix_lift_fixed_normal_at M U₁ a hdegree hleft ha v M₀ hM₀ hR htStar U hstable p hpU k hbox⟩

/-- A common integral row one-norm bound for the coefficient rows and coordinate rows. -/
def matrixLiftRowNormBound [DecidableEq ι] {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X]) : ℕ :=
  max 1 (Finset.univ.sup fun j : MatrixLiftIndex ι G δ =>
    ∑ i, (matrixLiftRow U₁ j i).natAbs)

theorem matrix_lift_row_norm_le [DecidableEq ι] {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X])
    (j : MatrixLiftIndex ι G δ) :
    ∑ i, |matrixLiftRow U₁ j i| ≤ (matrixLiftRowNormBound (G := G) (δ := δ) U₁ : ℤ) := by
  have h : (∑ i, (matrixLiftRow U₁ j i).natAbs) ≤ matrixLiftRowNormBound (G := G) (δ := δ) U₁ :=
    (Finset.le_sup (f := fun j' : MatrixLiftIndex ι G δ =>
      ∑ i, (matrixLiftRow U₁ j' i).natAbs) (Finset.mem_univ j)).trans (le_max_right _ _)
  have h' : ((∑ i, (matrixLiftRow U₁ j i).natAbs : ℕ) : ℤ) ≤
      (matrixLiftRowNormBound (G := G) (δ := δ) U₁ : ℤ) := by exact_mod_cast h
  simpa only [Nat.cast_sum, Int.natCast_natAbs] using h'

/-- The added coordinate rows make the lifted family span the dual space. -/
theorem matrix_lift_row_forms_span [DecidableEq ι] {G δ : ℕ} (U₁ : Matrix ι ι ℤ[X]) :
    Submodule.span ℚ (Set.range fun j : MatrixLiftIndex ι G δ =>
      Differential.rowForm (fun i => (matrixLiftRow U₁ j i : ℚ))) = ⊤ := by
  classical
  let basis := (Pi.basisFun ℚ (ι × Fin (G + 1))).dualBasis
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨Sum.inr j, ?_⟩
  apply LinearMap.ext
  intro v
  simp [basis, matrixLiftRow]

/-- Proposition 2.3. Under the lifted cost condition one fixed nonzero integral normal annihilates all
sufficiently large real-box vectors. -/
theorem polynomial_matrix_lift {G δ B : ℕ} [DecidableEq ι]
    (M U₁ : Matrix ι ι ℤ[X]) (a : ℤ[X]) (hdegree : ∀ i j, (U₁ i j).natDegree ≤ δ)
    (hleft : U₁.map evalAtE * M.map evalAtE = evalAtE a • 1) (ha : evalAtE a ≠ 0)
    (v : ι → ℕ) (hweight : ∀ j, v j + 1 ≤ 3 * B)
    (hcost : (G + δ + 1) * ∑ i, (v i + 1) < B * (Fintype.card ι * (G + 1))) :
    let m := Fintype.card (ι × Fin (G + 1))
    let F := matrixLiftRowNormBound (G := G) (δ := δ) U₁
    ∃ num r : ℕ, 0 < r ∧ r ≤ m ∧ num < r * B ∧ ∃ w : ι → ℤ, w ≠ 0 ∧
      (∀ i, |w i| ≤ (G + 1 : ℤ)^(G + 1) * (effectiveBoxBasisHeight m num r G F B : ℤ)) ∧
      ∀ (M₀ : ℝ), 1 ≤ M₀ →
        let Mstar := max 1 (M₀ * (Real.exp 1) ^ (G + δ) / |evalAtE a|)
        ∀ (q : ℝ) (x : ι → ℤ),
          let T := max (effectiveBoxThreshold m (Fintype.card (MatrixLiftIndex ι G δ))
            num r G F B Mstar) (2 * Finset.univ.sup v)
          (T : ℝ)^(originMultiplier m r * T) ≤ q →
          (∀ j, q^B * |((M.map evalAtE) *ᵥ fun i => (x i : ℝ)) j| ≤ M₀ * q^(v j)) →
          ∑ i, w i * x i = 0 := by
  classical
  let α := ι × Fin (G + 1)
  let κ := MatrixLiftIndex ι G δ
  let m := Fintype.card α
  let F := matrixLiftRowNormBound (G := G) (δ := δ) U₁
  let f : κ → α → ℤ := matrixLiftRow U₁
  let b : κ → ℕ := matrixLiftWeight v
  let g (j : κ) := Differential.rowForm fun i => (f j i : ℚ)
  let eig (i : α) : ℕ := i.2.val
  let V : Submodule ℚ (α → ℚ) := ⊤
  have hspan : Submodule.span ℚ (Set.range g) = ⊤ := matrix_lift_row_forms_span U₁
  have hb (j : κ) : b j ≤ 3 * B := by
    cases j with
    | inl jk => exact hweight jk.1
    | inr _ => exact Nat.zero_le _
  obtain ⟨select, basis, _, hsum, _⟩ :=
    exists_basis_weight_eq_filtrationCost g b (3 * B) hb hspan V
  have hsmall : filtrationCost g b (3 * B) V < B * Module.finrank ℚ V := by
    have h := matrix_lift_cost_lt v hcost (Finset.univ.map select)
    rw [Finset.sum_map] at h
    change (∑ i, b (select i)) < B * m at h
    simpa only [hsum, V, finrank_top, Module.finrank_pi] using h
  have hV : V ≠ ⊥ := by
    intro h
    have hr : Module.finrank ℚ V = 0 := (Submodule.finrank_eq_zero).mpr h
    rw [hr, mul_zero] at hsmall
    omega
  have hF₀ : 1 ≤ F := le_max_left _ _
  obtain ⟨U, hstable, hU, hnumB, basisU, u, hu, huE, hbox⟩ :=
    effective_exponential_subspace_box eig f b G F B hF₀
      (fun i => Nat.le_of_lt_succ i.2.isLt) (matrix_lift_row_norm_le U₁) hb hspan
      ⟨V, by simp [Stable, V], hV, hsmall⟩
  let r := Module.finrank ℚ U
  let num := filtrationCost g b (3 * B) U
  let R := originMultiplier m r
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => hU ((Submodule.finrank_eq_zero).mp h)
  have hrm : r ≤ m := by simpa [r, m] using U.finrank_le
  have hm : 0 < m := hr.trans_le hrm
  have hR : 1 ≤ R := by
    have h : 0 < R := by simp only [R, originMultiplier, Nat.pow_eq]; positivity
    exact h
  let i₀ : Fin r := ⟨0, hr⟩
  let p := u i₀
  have hp : p ≠ 0 := by
    intro hz
    apply basisU.ne_zero i₀
    apply Subtype.ext
    funext i
    simp [hu, show u i₀ = 0 from hz]
  have hpU : (fun i => (p i : ℚ)) ∈ U := by
    have he : (fun i => (p i : ℚ)) = (basisU i₀).val := funext fun i => (hu i₀ i).symm
    exact he ▸ (basisU i₀).property
  obtain ⟨k, hk⟩ := exists_nonzero_degree_moment hp
  refine ⟨num, r, hr, hrm, hnumB, degreeMoment p k, hk, degree_moment_abs_le p _ (huE i₀) k, ?_⟩
  intro M₀ hM₀
  let Mstar := max 1 (M₀ * (Real.exp 1) ^ (G + δ) / |evalAtE a|)
  let T := effectiveBoxThreshold m (Fintype.card κ) num r G F B Mstar
  have hT : 4 ≤ T := by
    refine (show 4 ≤ startingScale m by
      simp only [startingScale, Nat.pow_eq]
      have h : 0 < m^2 := by positivity
      omega).trans ?_
    exact le_max_left _ _
  have hdiscrete := hbox Mstar (le_max_left _ _)
  exact polynomial_matrix_lift_fixed_normal_at
    M U₁ a hdegree hleft ha v M₀ hM₀ hR hT U (fun x hx => hstable hx) p hpU k
    (fun t ht y z hrepr hsize s hs => by
      simpa only [Differential.rowForm_apply] using hdiscrete t ht y ⟨z, hrepr, hsize⟩ s hs)

end

end EffectiveEM.Subspace
