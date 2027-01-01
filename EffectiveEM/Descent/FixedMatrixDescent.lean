import EffectiveEM.Descent.FixedMatrixPatterns
import EffectiveEM.Descent.FixedMatrixReduction
import EffectiveEM.Descent.FixedMatrixTemplate
import EffectiveEM.Hermite.ExponentialMeasure

/-! # Fixed polynomial matrices for the effective Mahler measure -/

open scoped BigOperators Matrix Polynomial

namespace EffectiveEM.Descent

open EffectiveEM.Subspace Matrix Polynomial

set_option maxHeartbeats 600000 in
/-- The exponential measure implies that evaluation at `e` preserves nonzero
integer polynomials. -/
theorem evalAtE_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : evalAtE P ≠ 0 := by
  let d := P.natDegree
  let H : ℝ := 1 + ∑ i : Fin (d + 1), |(P.coeff i : ℝ)|
  have hH : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hb (i : ℕ) (hi : i ≤ d) : |(P.coeff i : ℝ)| ≤ H := by
    let j : Fin (d + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hj := Finset.single_le_sum (f := fun i : Fin (d + 1) => |(P.coeff i : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact hj.trans (le_add_of_nonneg_left zero_le_one)
  have hm := Hermite.exp_polynomial_measure hH P hP (le_refl _) hb
  intro hz
  change aeval (Real.exp 1) P = 0 at hz
  rw [hz, abs_zero] at hm
  exact (div_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Hermite.expCost_pos d 1 1)))
    (pow_pos (zero_lt_one.trans_le hH) _)).not_ge hm

private theorem exists_lift_order {ι : Type*} [Fintype ι] {δ B : ℕ} {v : ι → ℕ}
    (hcost : ∑ i, (v i + 1) < B * Fintype.card ι) :
    ∃ G : ℕ, (G + δ + 1) * ∑ i, (v i + 1) < B * (Fintype.card ι * (G + 1)) := by
  let W := ∑ i, (v i + 1)
  change W < B * Fintype.card ι at hcost
  let G := δ * W
  refine ⟨G, ?_⟩
  change (G + δ + 1) * W < B * (Fintype.card ι * (G + 1))
  calc
    (G + δ + 1) * W = (G + 1) * W + G := by dsimp [G]; ring
    _ < (G + 1) * (W + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ B * (Fintype.card ι * (G + 1)) := by
      rw [← mul_assoc, mul_comm (B * Fintype.card ι)]
      exact Nat.mul_le_mul_left _ hcost

/-- A fixed integral polynomial matrix with nonzero determinant and strictly
subcritical total weight has a fixed integral normal for all its boxes. -/
theorem fixed_box_normal {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    (M : Matrix ι ι ℤ[X]) (hM : M.det ≠ 0) (v : ι → ℕ)
    (hweight : ∀ i, v i + 1 ≤ 3 * B) (hcost : ∑ i, (v i + 1) < B * Fintype.card ι) :
    ∃ (w : ι → ℤ) (Q : ℝ), w ≠ 0 ∧ 1 ≤ Q ∧
      ∀ (q : ℝ) (x : ι → ℤ), Q ≤ q →
        (∀ i, q ^ B * |((M.map evalAtE) *ᵥ fun j => (x j : ℝ)) i| ≤ q ^ (v i)) →
        ∑ i, w i * x i = 0 := by
  classical
  let U := M.adjugate
  let δ := Finset.univ.sup fun ij : ι × ι => (U ij.1 ij.2).natDegree
  have hdeg (i j : ι) : (U i j).natDegree ≤ δ :=
    Finset.le_sup (f := fun ij : ι × ι => (U ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  have hleft : U.map evalAtE * M.map evalAtE = evalAtE M.det • 1 := by
    have h := congrArg (fun N : Matrix ι ι ℤ[X] => N.map evalAtE) (Matrix.adjugate_mul M)
    rw [← Matrix.map_mul] at ⊢
    rw [show U = M.adjugate from rfl, h]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.smul_apply, smul_eq_mul, hij]
  obtain ⟨G, hG⟩ := exists_lift_order (δ := δ) hcost
  obtain ⟨num, r, _, _, _, w, hw, _, hbox⟩ := polynomial_matrix_lift
    (G := G) (δ := δ) M U M.det hdeg hleft (evalAtE_ne_zero hM) v hweight hG
  let m := Fintype.card (ι × Fin (G + 1))
  let F := matrixLiftRowNormBound (G := G) (δ := δ) U
  let Mstar : ℝ := max 1 (1 * (Real.exp 1) ^ (G + δ) / |evalAtE M.det|)
  let T := max (effectiveBoxThreshold m (Fintype.card (MatrixLiftIndex ι G δ))
    num r G F B Mstar) (2 * Finset.univ.sup v)
  refine ⟨w, max 1 ((T : ℝ) ^ (originMultiplier m r * T)), hw, le_max_left _ _, ?_⟩
  intro q x hq hx
  exact hbox 1 le_rfl q x ((le_max_right _ _).trans hq) (fun i => by simpa using hx i)

/-- The slow rows in the fixed-matrix construction give a strict weight
surplus as soon as they account for more than three fifths of the rows. -/
theorem fixed_descent_weight_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ} (hD : 16 ≤ D)
    (slow : Finset ι) (hslow : 3 * Fintype.card ι < 5 * slow.card) :
    let v (i : ι) := if i ∈ slow then 1 else 4 * D + 1
    (∀ i, v i + 1 ≤ 3 * (2 * D)) ∧ ∑ i, (v i + 1) < (2 * D) * Fintype.card ι := by
  classical
  intro v
  constructor
  · intro i
    dsimp [v]
    split <;> omega
  · have hs : slow.card ≤ Fintype.card ι := Finset.card_le_univ _
    have hn : 0 < Fintype.card ι := by omega
    have hsum : ∑ i, (v i + 1) = 2 * Fintype.card ι + 4 * D * (Fintype.card ι - slow.card) := by
      calc
        ∑ i, (v i + 1) = ∑ i, (2 + if i ∈ slow then 0 else 4 * D) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [v]
          split <;> omega
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite]
          simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ slow),
            mul_comm]
    rw [hsum]
    have h₁ : 5 * (Fintype.card ι - slow.card) < 2 * Fintype.card ι := by omega
    have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (show 0 < 4 * D by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_right (show 10 < 2 * D by omega) hn
    nlinarith only [h₂, h₃]

/-- A bordered matrix with a pure monomial common factor in its designated
minor has nonzero determinant if the remaining leading matrix is scalar. -/
theorem fixed_descent_det_ne_zero {σ κ : Type*} [Fintype σ] [Fintype κ]
    [DecidableEq σ] [DecidableEq κ] (r : ℕ) {J : ℤ} (hJ : J ≠ 0)
    (K : Matrix σ σ ℤ[X]) (R : Matrix σ κ ℤ[X])
    (hK : K.map (Polynomial.evalRingHom 0) = J • 1) :
    (Matrix.fromBlocks ((X : ℤ[X]) ^ r • K) R (0 : Matrix κ σ ℤ[X]) 1).det ≠ 0 := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_smul]
  apply mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
  intro hz
  apply pow_ne_zero (Fintype.card σ) hJ
  calc
    J ^ Fintype.card σ = (J • (1 : Matrix σ σ ℤ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
    _ = (K.map (Polynomial.evalRingHom (0 : ℤ))).det := by rw [hK]
    _ = Polynomial.evalRingHom (0 : ℤ) K.det := by
      symm
      exact (Polynomial.evalRingHom (0 : ℤ)).map_det K
    _ = 0 := by simp [hz]

set_option maxHeartbeats 600000 in
/-- Appending coordinate rows on the complement of the designated columns
produces a fixed normal for a rectangular matrix of small linear forms. -/
theorem fixed_normal_for_rows {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 5 * Fintype.card σ)
    (R : Matrix σ ι ℤ[X]) (free : σ ↪ ι) (r : ℕ) {J : ℤ} (hJ : J ≠ 0)
    (K : Matrix σ σ ℤ[X])
    (hK : K.map (Polynomial.evalRingHom 0) = J • 1)
    (hR : R.submatrix id free = (X : ℤ[X]) ^ r • K) :
    ∃ (w : ι → ℤ) (Q : ℝ), w ≠ 0 ∧ 1 ≤ Q ∧ ∀ (q : ℝ) (x : ι → ℤ), Q ≤ q →
      (∀ i, q ^ (2 * D) * |((R.map evalAtE) *ᵥ fun j => (x j : ℝ)) i| ≤ q) →
      (∀ i, q ^ (2 * D) * |(x i : ℝ)| ≤ q ^ (4 * D + 1)) → ∑ i, w i * x i = 0 := by
  classical
  let s := Set.range free
  let κ := ↥sᶜ
  let : Fintype κ := Fintype.ofFinite κ
  let e : σ ⊕ κ ≃ ι := (Equiv.sumCongr (Equiv.ofInjective free free.injective)
    (Equiv.refl κ)).trans (Equiv.Set.sumCompl s)
  have he (i : σ) : e (.inl i) = free i := rfl
  let R' : Matrix σ κ ℤ[X] := R.submatrix id (e ∘ Sum.inr)
  let M := Matrix.fromBlocks ((X : ℤ[X]) ^ r • K) R' (0 : Matrix κ σ ℤ[X]) 1
  have hM : M.det ≠ 0 := fixed_descent_det_ne_zero r hJ K R' hK
  let slow : Finset (σ ⊕ κ) := Finset.univ.map Function.Embedding.inl
  have hslow : 3 * Fintype.card (σ ⊕ κ) < 5 * slow.card := by
    rw [Fintype.card_congr e]
    simpa [slow] using hrows
  let v (i : σ ⊕ κ) := if i ∈ slow then 1 else 4 * D + 1
  obtain ⟨hwgt, hcost⟩ := fixed_descent_weight_bounds hD slow hslow
  obtain ⟨w, Q, hw, hQ, hbox⟩ := fixed_box_normal M hM v hwgt hcost
  refine ⟨w ∘ e.symm, Q, ?_, hQ, ?_⟩
  · intro hz
    apply hw
    funext i
    simpa using congrFun hz (e i)
  · intro q x hq hs hl
    let y := x ∘ e
    have hinl (i : σ) (j : σ ⊕ κ) : M (.inl i) j = R i (e j) := by
      cases j with
      | inl j =>
        rw [he]
        exact (congr_fun₂ hR i j).symm
      | inr j => rfl
    have harg (i : σ ⊕ κ) :
        q ^ (2 * D) * |((M.map evalAtE) *ᵥ fun j => (y j : ℝ)) i| ≤ q ^ v i := by
      cases i with
      | inl i =>
        have hmul : ((M.map evalAtE) *ᵥ fun j => (y j : ℝ)) (.inl i) =
            ((R.map evalAtE) *ᵥ fun j => (x j : ℝ)) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, y, Function.comp_apply, hinl]
          exact e.sum_comp (fun j => evalAtE (R i j) * (x j : ℝ))
        have hi : Sum.inl i ∈ slow := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
        rw [hmul, show v (.inl i) = 1 by simp [v, hi], pow_one]
        exact hs i
      | inr i =>
        have hmul : ((M.map evalAtE) *ᵥ fun j => (y j : ℝ)) (.inr i) = (y (.inr i) : ℝ) := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, M,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            map_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply]
          simp
        have hi : Sum.inr i ∉ slow := by
          intro hi
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
          have hji : Sum.inl j = Sum.inr i := hj
          cases hji
        rw [hmul, show v (.inr i) = 4 * D + 1 by simp [v, hi]]
        exact hl (e (.inr i))
    have h := hbox q y hq harg
    have heq := e.sum_comp fun j => w (e.symm j) * x j
    change ∑ i, w (e.symm i) * x i = 0
    rw [← heq]
    simpa [y] using h

/-- Select the first consecutive pair of quotient dimensions with ratio at most five quarters. -/
theorem exists_slow_dimension_step (L : ℕ) (h : ℕ → ℕ) (h₀ : h 0 = 1)
    (hbound : 4 ^ L * h L < 5 ^ L) :
    ∃ j < L, 4 * h (j + 1) ≤ 5 * h j ∧ ∀ i < j, 5 * h i < 4 * h (i + 1) := by
  have hex : ∃ j, j < L ∧ 4 * h (j + 1) ≤ 5 * h j := by
    by_contra! hfast
    have hgrowth (j : ℕ) (hj : j ≤ L) : 5 ^ j ≤ 4 ^ j * h j := by
      induction j with
      | zero => simp [h₀]
      | succ j ih =>
        have hstep := Nat.mul_le_mul_left (4 ^ j) (hfast j (by omega)).le
        have hprev := Nat.mul_le_mul_right 5 (ih (by omega))
        rw [pow_succ, pow_succ]
        calc
          5 ^ j * 5 ≤ (4 ^ j * h j) * 5 := hprev
          _ = 4 ^ j * (5 * h j) := by ring
          _ ≤ 4 ^ j * (4 * h (j + 1)) := hstep
          _ = 4 ^ j * 4 * h (j + 1) := by ring
    exact (Nat.not_lt_of_ge (hgrowth L le_rfl)) hbound
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi => ?_⟩
  exact lt_of_not_ge (fun hle => Nat.find_min hex hi ⟨hi.trans (Nat.find_spec hex).1, hle⟩)

/-- Relative row density is retained after indexing the small rows by the
earlier monomial basis and the columns by its successor. -/
theorem fixed_descent_row_density {n s h₀ h₁ : ℕ} (hh₀ : 0 < h₀)
    (hrows : 3 * n < 4 * s) (hstep : 4 * h₁ ≤ 5 * h₀) :
    3 * (n * h₁) < 5 * (s * h₀) := by
  have h₁' := Nat.mul_le_mul_left (3 * n) hstep
  have h₂' := Nat.mul_lt_mul_of_pos_right hrows (show 0 < 5 * h₀ by positivity)
  nlinarith only [h₁', h₂']

/-- A strict enlargement at each nonterminal relation space yields a finite chain
and a single threshold under which specialization vanishes along the chain. -/
theorem fixed_descent_chain {E Input : Type*} [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] (one : E) (valid : Input → ℕ → Prop)
    (vanishes : Input → Submodule ℚ E → Prop)
    (hvalid : ∀ x a b, a ≤ b → valid x b → valid x a)
    (hstep : ∀ I : Submodule ℚ E, one ∉ I →
      ∃ (I' : Submodule ℚ E) (a : ℕ), I < I' ∧
        ∀ x, valid x a → vanishes x I → vanishes x I') (I : Submodule ℚ E)
    {maxSteps : ℕ} (hsteps : Module.finrank ℚ E ≤ maxSteps) :
    ∃ (steps : List (Submodule ℚ E)) (A : ℕ),
      steps.length ≤ maxSteps ∧
      (I :: steps).Pairwise (· < ·) ∧ one ∈ steps.getLastD I ∧
      ∀ x, valid x A → vanishes x I → vanishes x (steps.getLastD I) := by
  classical
  have descend (d : ℕ) : ∀ I : Submodule ℚ E,
      Module.finrank ℚ E - Module.finrank ℚ I = d →
      ∃ (steps : List (Submodule ℚ E)) (A : ℕ),
        steps.length ≤ d ∧ (I :: steps).Pairwise (· < ·) ∧ one ∈ steps.getLastD I ∧
        ∀ x, valid x A → vanishes x I → vanishes x (steps.getLastD I) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro I hI
      by_cases h : one ∈ I
      · exact ⟨[], 0, by simp, by simp, h, fun _ _ hvan => hvan⟩
      · obtain ⟨I', a, hlt, hnext⟩ := hstep I h
        have hdim := Submodule.finrank_lt_finrank_of_lt hlt
        have hdim' : Module.finrank ℚ I' ≤ Module.finrank ℚ E := I'.finrank_le
        obtain ⟨steps, b, hlength, hchain, hlast, hb⟩ := ih _ (by omega) I' rfl
        refine ⟨I' :: steps, max a b, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · refine List.pairwise_cons.mpr ⟨?_, hchain⟩
          intro J hJ
          rcases List.mem_cons.mp hJ with rfl | hJ
          · exact hlt
          · exact hlt.trans (List.pairwise_cons.mp hchain |>.1 _ hJ)
        · simpa only [List.getLastD_cons] using hlast
        · intro x hx hvan
          rw [List.getLastD_cons]
          exact hb x (hvalid x b _ (le_max_right _ _) hx)
            (hnext x (hvalid x a _ (le_max_left _ _) hx) hvan)
  obtain ⟨steps, A, hlength, hchain, hlast, hA⟩ := descend _ I rfl
  exact ⟨steps, A, hlength.trans ((Nat.sub_le _ _).trans hsteps), hchain, hlast, hA⟩

/-- The integer representative of a monomial after denominator clearing to
total degree `j`. -/
def clearedMonomial {μ : Type*} [Fintype μ] (c : ℤ) (u : μ → ℤ) (β : μ → ℕ) (j : ℕ) : ℤ :=
  c ^ (j - ∑ k, β k) * ∏ k, u k ^ β k

theorem cast_clearedMonomial {μ : Type*} [Fintype μ] {c : ℤ} {u : μ → ℤ}
    {β : μ → ℕ} {j : ℕ} {z : μ → ℝ} (hβ : ∑ k, β k ≤ j)
    (hu : ∀ k, (u k : ℝ) = (c : ℝ) * z k) :
    (clearedMonomial c u β j : ℝ) = (c : ℝ) ^ j * ∏ k, z k ^ β k := by
  simp only [clearedMonomial, Int.cast_mul, Int.cast_pow, Int.cast_prod, hu, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hβ]

theorem abs_clearedMonomial_le {μ : Type*} [Fintype μ] {c : ℤ} {u : μ → ℤ}
    {β : μ → ℕ} {j : ℕ} {T : ℝ} (hβ : ∑ k, β k ≤ j) (hT : 0 ≤ T)
    (hc : |(c : ℝ)| ≤ T) (hu : ∀ k, |(u k : ℝ)| ≤ T) :
    |(clearedMonomial c u β j : ℝ)| ≤ T ^ j := by
  simp only [clearedMonomial, Int.cast_mul, Int.cast_pow, Int.cast_prod, abs_mul,
    abs_pow, Finset.abs_prod]
  calc
    |(c : ℝ)| ^ (j - ∑ k, β k) * ∏ k, |(u k : ℝ)| ^ β k
        ≤ T ^ (j - ∑ k, β k) * ∏ k, T ^ β k := by
          gcongr
          exact hu _
    _ = T ^ j := by rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hβ]

/-- All thresholds in a fixed step are absorbed by powers of the varying
height parameter, uniformly for heights at least two. -/
theorem fixed_stage_parameters (Q J W : ℝ) (j : ℕ) (b : ℕ → ℕ) :
    ∃ a A : ℕ, 1 ≤ a ∧ ∀ T : ℝ, 2 ≤ T →
      Q ≤ T ^ A ∧ T ^ j ≤ T ^ A ∧ J * T ^ j ≤ T ^ A ∧ W * T ^ j ≤ T ^ a ∧
        T ^ (b a) ≤ T ^ A := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max Q (max J W)) (show (1 : ℝ) < 2 by norm_num)
  let a := m + j + 1
  let A := max a (b a)
  refine ⟨a, A, by dsimp [a]; omega, fun T hT => ?_⟩
  have hT₁ : 1 ≤ T := by linarith
  have hmT := hm.le.trans (pow_le_pow_left₀ (by norm_num) hT m)
  have hja : T ^ j ≤ T ^ a := pow_le_pow_right₀ hT₁ (by dsimp [a]; omega)
  have haA : T ^ a ≤ T ^ A := pow_le_pow_right₀ hT₁ (le_max_left _ _)
  have hma : T ^ m ≤ T ^ a := pow_le_pow_right₀ hT₁ (by dsimp [a]; omega)
  have hmul : ∀ u : ℝ, u ≤ max Q (max J W) → u * T ^ j ≤ T ^ a := by
    intro u hu
    exact (mul_le_mul_of_nonneg_right (hu.trans hmT) (show 0 ≤ T ^ j by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ hT₁ (Nat.le_succ _))
  exact ⟨(le_max_left _ _).trans (hmT.trans (hma.trans haA)), hja.trans haA,
    (hmul J ((le_max_left _ _).trans (le_max_right _ _))).trans haA,
    hmul W ((le_max_right _ _).trans (le_max_right _ _)),
    pow_le_pow_right₀ hT₁ (le_max_right _ _)⟩

/-- The normal in the enlarged space descends to an integral relation in
the original coordinates, with bounded coefficients. -/
theorem contract_fixed_normal {ι β : Type*} [Fintype ι] [Fintype β]
    (w : ι × β → ℤ) (x : ι → ℤ) (μ : β → ℤ) {U : ℝ} (hU : 0 ≤ U)
    (hμ : ∀ t, |(μ t : ℝ)| ≤ U) (hw : ∑ it, w it * (x it.1 * μ it.2) = 0) :
    let v (i : ι) := ∑ t, w (i, t) * μ t
    (∑ i, v i * x i = 0) ∧ ∀ i, |(v i : ℝ)| ≤ (∑ it, |(w it : ℝ)|) * U := by
  intro v
  constructor
  · rw [Fintype.sum_prod_type] at hw
    change (∑ i, (∑ t, w (i, t) * μ t) * x i) = 0
    rw [← hw]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  · intro i
    simp only [v, Int.cast_sum, Int.cast_mul]
    calc
      |∑ t, (w (i, t) : ℝ) * (μ t : ℝ)| ≤ ∑ t, |(w (i, t) : ℝ) * (μ t : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |(w (i, t) : ℝ)| * U := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hμ t) (abs_nonneg _)
      _ ≤ (∑ it, |(w it : ℝ)|) * U := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun a => ∑ t, |(w (a, t) : ℝ)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)) hU

/-- Nonzero rows of coefficients in a quotient-independent family add a
new relation to the current relation space. -/
theorem add_normal_relations_strict {E ι β : Type*} [AddCommGroup E] [Module ℚ E] [Fintype β]
    (I : Submodule ℚ E) (basis : β → E)
    (hind : LinearIndependent ℚ (fun t => I.mkQ (basis t)))
    (w : ι × β → ℤ) (hw : w ≠ 0) :
    I < I ⊔ Submodule.span ℚ (Set.range fun i => ∑ t, (w (i, t) : ℚ) • basis t) := by
  refine lt_of_le_of_ne le_sup_left ?_
  intro he
  apply hw
  funext it
  have hmem : (∑ t, (w (it.1, t) : ℚ) • basis t) ∈ I := by
    rw [he]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self it.1))
  have hz := (Submodule.Quotient.mk_eq_zero I).mpr hmem
  change I.mkQ (∑ t, (w (it.1, t) : ℚ) • basis t) = 0 at hz
  simp only [map_sum, map_smul] at hz
  have hi := (Fintype.linearIndependent_iff.mp hind) (fun t => (w (it.1, t) : ℚ)) hz it.2
  exact_mod_cast hi

set_option maxHeartbeats 600000 in
/-- Lemma 5.1. A fixed reduced matrix supplies a strict enlargement of the relation
space. At any input of sufficiently large scale, the enlarged space
vanishes under specialization whenever the preceding space does. -/
theorem fixed_descent_step_of_rows {E ι β σ : Type*} [AddCommGroup E] [Module ℚ E]
    [Fintype ι] [Fintype β] [Fintype σ] [DecidableEq σ] {D : ℕ} (hD : 16 ≤ D)
    (hrows : 3 * Fintype.card (ι × β) < 5 * Fintype.card σ)
    (R : Matrix σ (ι × β) ℤ[X]) (free : σ ↪ ι × β) (r : ℕ) {J : ℤ} (hJ : J ≠ 0)
    (K : Matrix σ σ ℤ[X])
    (hK : K.map (Polynomial.evalRingHom 0) = J • 1)
    (hR : R.submatrix id free = (X : ℤ[X]) ^ r • K)
    (I : Submodule ℚ E) (basis : β → E)
    (hind : LinearIndependent ℚ (fun t => I.mkQ (basis t))) (j : ℕ) (b : ℕ → ℕ) :
    ∃ (a A : ℕ) (I' : Submodule ℚ E), 1 ≤ a ∧ I < I' ∧
      ∀ (T q : ℝ) (x : ι → ℤ) (μ : β → ℤ) (ev : E →ₗ[ℚ] ℝ) (g : ℝ),
      2 ≤ T → T ^ A < q → g ≠ 0 → I ≤ ev.ker →
      (∀ t, |(μ t : ℝ)| ≤ T ^ j) → (∀ t, (μ t : ℝ) = g * ev (basis t)) →
      (∀ i, |(x i : ℝ)| ≤ q ^ (2 * D)) →
      (∀ i, q ^ (2 * D) * |((R.map evalAtE) *ᵥ fun t => (x t.1 * μ t.2 : ℤ)) i|
        ≤ |(J : ℝ)| * T ^ j) →
      (∀ v : ι → ℤ, T ^ (b a) < q → (∀ i, |(v i : ℝ)| ≤ T ^ a) →
        (∑ i, v i * x i) = 0 → v = 0) → I' ≤ ev.ker := by
  classical
  obtain ⟨w, Q, hw, hQ, hbox⟩ := fixed_normal_for_rows hD hrows R free r hJ K hK hR
  let W : ℝ := ∑ it, |(w it : ℝ)|
  obtain ⟨a, A, ha, hA⟩ := fixed_stage_parameters Q |(J : ℝ)| W j b
  let F (i : ι) := ∑ t, (w (i, t) : ℚ) • basis t
  refine ⟨a, A, I ⊔ Submodule.span ℚ (Set.range F), ha, add_normal_relations_strict I basis hind w hw,
    ?_⟩
  intro T q x μ ev g hT hq hg hIz hμ hμz hx hy hsep
  obtain ⟨hQA, hjA, hJA, hWa, hbA⟩ := hA T hT
  have hq₀ : 0 ≤ q := by linarith only [hQ, hQA, hq]
  have hU : 0 ≤ T ^ j := by positivity
  let y (it : ι × β) := x it.1 * μ it.2
  have hybox (it : ι × β) : q ^ (2 * D) * |(y it : ℝ)| ≤ q ^ (4 * D + 1) := by
    simp only [y, Int.cast_mul, abs_mul]
    calc
      q ^ (2 * D) * (|(x it.1 : ℝ)| * |(μ it.2 : ℝ)|) ≤
          q ^ (2 * D) * (q ^ (2 * D) * T ^ j) := by gcongr; exacts [hx _, hμ _]
      _ ≤ q ^ (2 * D) * (q ^ (2 * D) * q) := by gcongr; exact hjA.trans hq.le
      _ = q ^ (4 * D + 1) := by rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
  have hwy := hbox q y (hQA.trans hq.le) (fun i => (hy i).trans (hJA.trans hq.le)) hybox
  obtain ⟨hv, hvbound⟩ := contract_fixed_normal w x μ hU hμ hwy
  let v (i : ι) := ∑ t, w (i, t) * μ t
  have hvz : v = 0 := hsep v (hbA.trans_lt hq) (fun i => (hvbound i).trans hWa) hv
  refine sup_le hIz (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  apply LinearMap.mem_ker.mpr
  have hvzi : (v i : ℝ) = 0 := by simp [hvz]
  apply (mul_eq_zero.mp ?_).resolve_left hg
  calc
    g * ev (F i) = ∑ t, (w (i, t) : ℝ) * (g * ev (basis t)) := by
      simp only [F, map_sum, map_smul, Rat.smul_def, Rat.cast_intCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = (v i : ℝ) := by simp only [v, Int.cast_sum, Int.cast_mul, hμz]
    _ = 0 := hvzi

/-- A specialization with fixed pivot columns and leading degree, together with its size bounds. -/
structure FixedPatternInput (ι σ : Type*) [Fintype ι] [DecidableEq σ]
    (D ℓ : ℕ) (free : σ ↪ ι) (r : Fin (ℓ + 1)) (b : ℕ → ℕ) where
  T : ℝ
  q : ℝ
  x : ι → ℤ
  V : Matrix σ ι ℤ[X]
  c : ℤ
  hT : 2 ≤ T
  hc : c ≠ 0
  hcT : |(c : ℝ)| ≤ T
  hdegree : ∀ i a, (V i a).natDegree ≤ ℓ
  hheight : ∀ i a d, |((V i a).coeff d : ℝ)| ≤ T
  hzero : ∀ i k (d : Fin (ℓ + 1)), d < r → (V i (free k)).coeff d = 0
  hlead : ∀ i k, (V i (free k)).coeff r = if i = k then c else 0
  hx : ∀ a, |(x a : ℝ)| ≤ q ^ (2 * D)
  hV : ∀ i, q ^ (2 * D) * |((V.map evalAtE) *ᵥ fun a => (x a : ℝ)) i| ≤ T
  hsep : ∀ (a : ℕ) (v : ι → ℤ), 1 ≤ a → T ^ (b a) < q →
    (∀ i, |(v i : ℝ)| ≤ T ^ a) → (∑ i, v i * x i) = 0 → v = 0

set_option maxHeartbeats 1300000 in
/-- Lemma 5.2. Above a uniform threshold, specialization preserves vanishing
as the relation space strictly increases. -/
theorem fixed_pattern_step {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D ℓ L : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 4 * Fintype.card σ)
    (free : σ ↪ ι) (r : Fin (ℓ + 1)) (b : ℕ → ℕ)
    (hL : 4 ^ L * (Fintype.card (TemplateVariable σ ι ℓ) + L).choose L < 5 ^ L)
    (I : Submodule ℚ (DescentSpace (TemplateVariable σ ι ℓ) L))
    (hI : descentMonomial (⟨0, by simp⟩ : DescentMonomial (TemplateVariable σ ι ℓ) L) ∉ I) :
    ∃ (I' : Submodule ℚ (DescentSpace (TemplateVariable σ ι ℓ) L)) (A : ℕ), I < I' ∧
      ∀ p : FixedPatternInput ι σ D ℓ free r b, p.T ^ A < p.q →
      I ≤ (descentEvaluation (fixedTemplatePoint p.V p.c)).ker →
      I' ≤ (descentEvaluation (fixedTemplatePoint p.V p.c)).ker := by
  classical
  let ν := TemplateVariable σ ι ℓ
  let E := DescentSpace ν L
  obtain ⟨B, hB₀, hBn, hB⟩ := exists_descent_monomial_bases I hI
  let (d : ℕ) : Fintype (B d) := Fintype.ofFinite _
  let h (d : ℕ) := Fintype.card (B d)
  have h₀ : h 0 = 1 := by
    rw [show h 0 = Nat.card (B 0) by simp [h], hB₀]
    simp
  have hhL : h L ≤ (Fintype.card ν + L).choose L := by
    rw [← bounded_monomial_card_eq (μ := ν)]
    exact Fintype.card_le_of_injective (fun i : B L => i.val) Subtype.val_injective
  obtain ⟨j, hj, hslow, _⟩ := exists_slow_dimension_step L h h₀
    ((Nat.mul_le_mul_left (4 ^ L) hhL).trans_lt hL)
  let α := B j
  let β := B (j + 1)
  let : DecidableEq α := Classical.decEq α
  let : DecidableEq (σ × α) := @instDecidableEqProd σ α ‹DecidableEq σ› ‹DecidableEq α›
  let nest : α ↪ β := ⟨fun t => ⟨t.val, hBn (Nat.le_succ j) t.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun t : β => t.val) he)⟩
  let basis (t : β) : E := descentMonomial t.val
  have hind : LinearIndependent ℚ (fun t => I.mkQ (basis t)) := (hB _).2.1
  have hpos : 0 < h j := by
    have hmono := Fintype.card_le_of_injective
      (fun u : B 0 => (⟨u.val, hBn (Nat.zero_le j) u.property⟩ : B j))
      (fun _ _ he => Subtype.ext (congrArg (fun t : B j => t.val) he))
    change h 0 ≤ h j at hmono
    omega
  have hdensity : 3 * Fintype.card (ι × β) < 5 * Fintype.card (σ × α) := by
    simpa only [Fintype.card_prod] using fixed_descent_row_density hpos hrows hslow
  let A (i : σ) (a : ι) (d : Fin (ℓ + 1)) := fixedTemplateCoefficient free r i a d
  let v (iad : (σ × α) × ι × Fin (ℓ + 1)) : E :=
    ⟨(descentMonomial iad.1.2.val).val * A iad.1.1 iad.2.1 iad.2.2,
      MvPolynomial.restrictSupport_mono ℚ (fun _ h => Nat.le_trans h (Nat.succ_le_of_lt hj))
        (descent_monomial_mul_mem iad.1.2.val ((hB j).1 iad.1.2.property) _
          (fixed_template_degree_le free r _ _ _))⟩
  have hvspan (iad : (σ × α) × ι × Fin (ℓ + 1)) :
      I.mkQ (v iad) ∈ Submodule.span ℚ (Set.range fun t => I.mkQ (basis t)) := by
    have hm := mem_descent_monomial_span (Nat.succ_le_of_lt hj) (v iad)
      (descent_monomial_mul_mem iad.1.2.val ((hB j).1 iad.1.2.property) _
        (fixed_template_degree_le free r _ _ _))
    have hmap := Submodule.mem_map_of_mem (f := I.mkQ) hm
    rw [Submodule.map_span, Set.image_image] at hmap
    have hh := Submodule.span_le.mpr (hB (j + 1)).2.2 hmap
    have hs : (I.mkQ ∘ descentMonomial) '' B (j + 1) = Set.range (fun t => I.mkQ (basis t)) := by
      ext y
      exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩, fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩⟩
    rwa [hs] at hh
  obtain ⟨J, C, hJ, hC⟩ := fixed_integral_reduction I basis hind v hvspan
  let R : Matrix (σ × α) (ι × β) ℤ[X] := Matrix.of fun i at' => boundedPolynomial fun d =>
    C (i, at'.1, d) at'.2
  have hvzero (i : σ × α) (k : σ) (d : Fin (ℓ + 1)) (hd : d < r) : v (i, free k, d) = 0 := by
    apply Subtype.ext
    simp [v, A, fixed_template_designated_before free r i.1 k d hd]
  have hvlead (i : σ × α) (k : σ) :
      v (i, free k, r) = if i.1 = k then basis (nest i.2) else 0 := by
    by_cases hik : i.1 = k
    · rw [ite_eq_left hik]
      apply Subtype.ext
      simp [v, A, basis, fixed_template_designated_lead, hik]
      rfl
    · rw [ite_eq_right hik]
      apply Subtype.ext
      simp [v, A, fixed_template_designated_lead, hik]
  obtain ⟨K, hR, hK⟩ := reduced_designated_block I basis hind v J C hC free nest r hvzero hvlead
  obtain ⟨a, A', I', ha, hI', hstep⟩ :=
    fixed_descent_step_of_rows hD hdensity R (free.prodMap nest) r hJ.ne' K hK hR I basis hind (j + 1) b
  refine ⟨I', A', hI', ?_⟩
  intro p hq hIp
  let z : ν → ℝ := fixedTemplatePoint p.V p.c
  let ev : E →ₗ[ℚ] ℝ := descentEvaluation z
  let u (iad : ν) : ℤ := (p.V iad.1 iad.2.1).coeff iad.2.2
  have hc : (p.c : ℝ) ≠ 0 := by exact_mod_cast p.hc
  have hu (iad : ν) : (u iad : ℝ) = (p.c : ℝ) * z iad := by
    change (u iad : ℝ) = (p.c : ℝ) * ((u iad : ℝ) / (p.c : ℝ))
    field_simp
  have hclear (t : DescentMonomial ν L) (k : ℕ) (hdeg : t.val.sum (fun _ e => e) ≤ k) :
      (clearedMonomial p.c u t.val k : ℝ) = (p.c : ℝ) ^ k * ev (descentMonomial t) ∧
        |(clearedMonomial p.c u t.val k : ℝ)| ≤ p.T ^ k := by
    have hdeg' : ∑ i, t.val i ≤ k := by
      rw [Finsupp.sum_fintype t.val (fun _ e => e) (fun _ => rfl)] at hdeg
      exact hdeg
    rw [show ev (descentMonomial t) = ∏ i, z i ^ t.val i from descent_evaluation_monomial z t]
    exact ⟨cast_clearedMonomial hdeg' hu, abs_clearedMonomial_le hdeg'
      (by linarith only [p.hT]) p.hcT (fun i => p.hheight i.1 i.2.1 i.2.2)⟩
  let μ (t : β) : ℤ := clearedMonomial p.c u t.val (j + 1)
  have hμ (t : β) := hclear t.val (j + 1) ((hB _).1 t.property)
  apply hstep p.T p.q p.x μ ev ((p.c : ℝ) ^ (j + 1)) p.hT hq (pow_ne_zero _ hc) hIp
    (fun t => (hμ t).2) (fun t => (hμ t).1) p.hx _ (fun w hw => p.hsep a w ha hw)
  intro i
  have hval (a : ι) (d : Fin (ℓ + 1)) :
      ev (v (i, a, d)) = ev (descentMonomial i.2.val) * (p.V i.1 a).coeff d / (p.c : ℝ) := by
    change MvPolynomial.aeval z ((descentMonomial i.2.val).val * A i.1 a d) = _
    rw [map_mul, show MvPolynomial.aeval z (A i.1 a d) = fixedTemplatePoint p.V p.c (i.1, a, d)
      from fixed_template_specialize free r p.V p.hc p.hzero p.hlead i.1 a d]
    simp only [fixedTemplatePoint, ← mul_div_assoc]
    rfl
  have hrow (a : ι) :
      ∑ d : Fin (ℓ + 1), ev (v (i, a, d)) * Real.exp 1 ^ (d : ℕ) =
        ev (descentMonomial i.2.val) / (p.c : ℝ) * evalAtE (p.V i.1 a) := by
    change _ = _ * aeval (Real.exp 1) (p.V i.1 a)
    rw [Hermite.aeval_eq_fin (p.V i.1 a) (p.hdegree _ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [hval]
    ring
  have hrow' : ((R.map evalAtE) *ᵥ fun t => ((p.x t.1 * μ t.2 : ℤ) : ℝ)) i =
      (J : ℝ) * (p.c : ℝ) ^ j * ev (descentMonomial i.2.val) *
        ((p.V.map evalAtE) *ᵥ fun a => (p.x a : ℝ)) i.1 := by
    rw [specialize_reduced_rows I basis v J C hC ev hIp p.x μ _ (fun t => (hμ t).1)]
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hrow, Matrix.map_apply, pow_succ]
    field_simp
  have hclear' : |(p.c : ℝ) ^ j * ev (descentMonomial i.2.val)| ≤ p.T ^ j := by
    obtain ⟨heq, hbd⟩ := hclear i.2.val j ((hB _).1 i.2.property)
    rwa [heq] at hbd
  rw [hrow']
  calc
    _ = |(J : ℝ)| * |(p.c : ℝ) ^ j * ev (descentMonomial i.2.val)| *
        (p.q ^ (2 * D) * |((p.V.map evalAtE) *ᵥ fun a => (p.x a : ℝ)) i.1|) := by
      simp only [abs_mul]
      ring
    _ ≤ |(J : ℝ)| * p.T ^ j * p.T := by
      have hTpos : 0 < p.T := by linarith only [p.hT]
      have hqpos := (pow_pos hTpos _).trans hq
      exact mul_le_mul (mul_le_mul_of_nonneg_left hclear' (abs_nonneg _)) (p.hV _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_succ, mul_assoc]

private theorem fixed_pattern_excludes {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D ℓ : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 4 * Fintype.card σ)
    (free : σ ↪ ι) (r : Fin (ℓ + 1)) (b : ℕ → ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ p : FixedPatternInput ι σ D ℓ free r b, ¬ p.T ^ A < p.q := by
  classical
  let ν := TemplateVariable σ ι ℓ
  obtain ⟨L, _, hL⟩ := exists_descent_degree (Fintype.card ν)
  let one : DescentSpace ν L := descentMonomial ⟨0, by simp⟩
  let valid (p : FixedPatternInput ι σ D ℓ free r b) (A : ℕ) := p.T ^ A < p.q
  let vanishes (p : FixedPatternInput ι σ D ℓ free r b) (I : Submodule ℚ (DescentSpace ν L)) :=
    I ≤ (descentEvaluation (fixedTemplatePoint p.V p.c)).ker
  have hmono p a A (ha : a ≤ A) (hp : valid p A) : valid p a :=
    (pow_le_pow_right₀ (by linarith only [p.hT] : 1 ≤ p.T) ha).trans_lt hp
  have hterminal p I (hi : one ∈ I) (hp : vanishes p I) : False := by
    have h := (LinearMap.mem_ker.mp (hp hi))
    simp [one, descent_evaluation_apply, descent_monomial_zero] at h
  obtain ⟨_, A, _, _, hlast, hA⟩ := fixed_descent_chain one valid vanishes hmono
    (fun I hi => fixed_pattern_step hD hrows free r b hL I hi) ⊥ (descent_space_finrank_le L)
  refine ⟨max A 1, le_max_right _ _, fun p hp => hterminal p _ hlast ?_⟩
  exact hA p (hmono p A _ (le_max_left _ _) hp) bot_le

/-- A sufficiently large scale forbids a polynomial matrix with a large
designated free block from taking simultaneously small values on the input
vector. The separation hypothesis concerns bounded integer relations in the
original coordinate space. -/
theorem fixed_matrix_descent_contradiction {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D ℓ : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 4 * Fintype.card σ) (b : ℕ → ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (T q : ℝ) (x : ι → ℤ) (V : Matrix σ ι ℤ[X]) (free : σ ↪ ι) (Δ : ℤ[X]),
      Δ ≠ 0 → V.submatrix id free = Δ • 1 →
      (∀ i a, (V i a).natDegree ≤ ℓ) → (∀ i a d, |((V i a).coeff d : ℝ)| ≤ T) →
      2 ≤ T → T ^ A < q → (∀ a, |(x a : ℝ)| ≤ q ^ (2 * D)) →
      (∀ i, q ^ (2 * D) * |((V.map evalAtE) *ᵥ fun a => (x a : ℝ)) i| ≤ T) →
      (∀ (a : ℕ) (v : ι → ℤ), 1 ≤ a → T ^ (b a) < q → (∀ i, |(v i : ℝ)| ≤ T ^ a) →
        (∑ i, v i * x i) = 0 → v = 0) → False := by
  classical
  let Pattern := (σ ↪ ι) × Fin (ℓ + 1)
  let Input (p : Pattern) := FixedPatternInput ι σ D ℓ p.1 p.2 b
  let Valid (p : Pattern) (x : Input p) (A : ℕ) := x.T ^ A < x.q
  have hmono p x a A (ha : a ≤ A) (hp : Valid p x A) : Valid p x a :=
    (pow_le_pow_right₀ (by linarith only [x.hT] : 1 ≤ x.T) ha).trans_lt hp
  obtain ⟨A, hA, hall⟩ := uniform_fixed_pattern_threshold Valid hmono
    (fun p => fixed_pattern_excludes hD hrows p.1 p.2 b)
  refine ⟨A, hA, ?_⟩
  intro T q x V free Δ hΔ hfree hdeg hheight hT hq hx hV hsep
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, c, hcΔ, hc, hbefore, hcT, _⟩ := fixed_pattern_normalize free V Δ hΔ hfree hdeg hheight
  have hfree' (i k : σ) : V i (free k) = if i = k then Δ else 0 := by
    have hh := congr_fun₂ hfree i k
    by_cases hik : i = k <;> simpa [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hik] using hh
  let p : Input (free, r) := ⟨T, q, x, V, c, hT, hc, hcT, hdeg, hheight,
    fun i k d hd => by rw [hfree']; by_cases hik : i = k <;> simp [hik, hbefore _ hd],
    fun i k => by rw [hfree']; by_cases hik : i = k <;> simp [hik, hcΔ], hx, hV, hsep⟩
  exact hall (free, r) p hq

end EffectiveEM.Descent
