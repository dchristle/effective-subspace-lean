import EffectiveEM.Subspace.IntegerBounds
import EffectiveEM.Cascade.CascadeHeight

/-! # Effective normal bounds for fixed polynomial matrices -/

open scoped BigOperators Matrix Polynomial

namespace EffectiveEM.Descent

open EffectiveEM.Subspace EffectiveEM.Cascade Matrix Polynomial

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

private theorem lift_order_cost {ι : Type*} [Fintype ι] {N δ B : ℕ} {v : ι → ℕ}
    (hN : Fintype.card ι ≤ N) (hcost : ∑ i, (v i + 1) < B * Fintype.card ι) :
    let G := δ * (B * N)
    (G + δ + 1) * ∑ i, (v i + 1) < B * (Fintype.card ι * (G + 1)) := by
  intro G
  let W := ∑ i, (v i + 1)
  change W < B * Fintype.card ι at hcost
  have hg : δ * W ≤ G := Nat.mul_le_mul_left _ (hcost.le.trans (Nat.mul_le_mul_left _ hN))
  change (G + δ + 1) * W < B * (Fintype.card ι * (G + 1))
  calc
    (G + δ + 1) * W = (G + 1) * W + δ * W := by ring
    _ < (G + 1) * (W + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ B * (Fintype.card ι * (G + 1)) := by
      rw [← mul_assoc, mul_comm (B * Fintype.card ι)]
      exact Nat.mul_le_mul_left _ hcost

/-- A bound on coefficients of both the determinant and the adjugate. -/
def matrixMinorHeight (N ℓ H : ℕ) : ℕ :=
  N.factorial * Nat.pow ((N * ℓ + 1) * (H + 1)) N

private theorem det_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {N ℓ H : ℕ}
    (M : Matrix ι ι ℤ[X]) (hN : Fintype.card ι ≤ N)
    (hb : ∀ i j, PolyBound (M i j) ℓ ((H : ℝ) + 1)) :
    PolyBound M.det (N * ℓ) (matrixMinorHeight N ℓ H : ℝ) := by
  refine (PolyBound.det M hb).mono (Nat.mul_le_mul_right _ hN) ?_
  unfold matrixMinorHeight
  push_cast [Nat.pow_eq]
  have h : (1 : ℝ) ≤ ((N : ℝ) * ℓ + 1) * ((H : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (by simp)
  gcongr
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ h hN)
  gcongr

/-- A uniform bound on normal height and scale threshold for the square box. -/
def boxNormalBound (B N ℓ H : ℕ) : ℕ :=
  let δ := N * ℓ
  let G := δ * (B * N)
  let A := matrixMinorHeight N ℓ H
  max 1 (max (polyLiftNormalHeightBound N G B A) (polyLiftThresholdBound N G δ B A δ A))

/-- Every square polynomial box admits a normal with computable size and scale bounds. -/
theorem fixed_box_normal_bounded {ι : Type*} [Fintype ι] [DecidableEq ι] {B N ℓ H : ℕ}
    (M : Matrix ι ι ℤ[X]) (hM : M.det ≠ 0) (v : ι → ℕ)
    (hweight : ∀ i, v i + 1 ≤ 3 * B) (hcost : ∑ i, (v i + 1) < B * Fintype.card ι)
    (hN : Fintype.card ι ≤ N) (hb : ∀ i j, PolyBound (M i j) ℓ ((H : ℝ) + 1)) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ (∀ i, |(w i : ℝ)| ≤ (boxNormalBound B N ℓ H : ℝ)) ∧
      ∀ (q : ℝ) (x : ι → ℤ), (boxNormalBound B N ℓ H : ℝ) ≤ q →
        (∀ i, q ^ B * |((M.map evalAtE) *ᵥ fun j => (x j : ℝ)) i| ≤ q ^ (v i)) →
        ∑ i, w i * x i = 0 := by
  classical
  let U := M.adjugate
  let δ := N * ℓ
  let G := δ * (B * N)
  let A := matrixMinorHeight N ℓ H
  have hu (i j : ι) : PolyBound (U i j) δ (A : ℝ) := by
    unfold U
    rw [Matrix.adjugate_apply]
    refine det_bound _ hN fun x y => ?_
    rw [Matrix.updateRow_apply]
    split
    · simp only [Pi.single_apply]
      split
      · exact PolyBound.one.mono (Nat.zero_le _) (by simp)
      · exact PolyBound.zero _ (by positivity)
    · exact hb _ _
  have hleft : U.map evalAtE * M.map evalAtE = evalAtE M.det • 1 := by
    have h := congrArg (fun N : Matrix ι ι ℤ[X] => N.map evalAtE) (Matrix.adjugate_mul M)
    rw [← Matrix.map_mul] at ⊢
    rw [show U = M.adjugate from rfl, h]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.smul_apply, smul_eq_mul, hij]
  have hdet := det_bound M hN hb
  obtain ⟨w, hw, hwH, hbox⟩ := polynomial_matrix_lift_bounded M U M.det hN
    (fun i j => (hu i j).1) (fun i j => (hu i j).2) hdet.1 hdet.2 hleft
    (evalAtE_ne_zero hM) v hweight (lift_order_cost (δ := δ) hN hcost)
  have hle : max (polyLiftNormalHeightBound N G B A) (polyLiftThresholdBound N G δ B A δ A)
      ≤ boxNormalBound B N ℓ H := le_max_right _ _
  refine ⟨w, hw, fun i => (hwH i).trans ?_, fun q x hq => hbox q x (le_trans ?_ hq)⟩
  · exact Nat.cast_le.mpr ((le_max_left _ _).trans hle)
  · exact Nat.cast_le.mpr ((le_max_right _ _).trans hle)

private theorem matrix_bounds {σ ι : Type*} [Fintype σ] [Fintype ι] (R : Matrix σ ι ℤ[X]) :
    ∃ ℓ H : ℕ, ∀ i j, PolyBound (R i j) ℓ (H : ℝ) := by
  let ℓ := Finset.univ.sup fun ij : σ × ι => (R ij.1 ij.2).natDegree
  let h (t : σ × ι × Fin (ℓ + 1)) := ((R t.1 t.2.1).coeff t.2.2).natAbs
  refine ⟨ℓ, Finset.univ.sup h, fun i j => ?_⟩
  have hd : (R i j).natDegree ≤ ℓ :=
    Finset.le_sup (f := fun ij : σ × ι => (R ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  refine ⟨hd, fun k => ?_⟩
  by_cases hk : k ≤ ℓ
  · have hh : ((R i j).coeff k).natAbs ≤ Finset.univ.sup h :=
      Finset.le_sup (f := h) (Finset.mem_univ (i, j, ⟨k, Nat.lt_succ_of_le hk⟩))
    have hi := Int.ofNat_le.mpr hh
    rw [Int.natCast_natAbs] at hi
    exact_mod_cast hi
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk))]
    simp

/-- A fixed integral polynomial matrix with nonzero determinant and strictly
subcritical total weight has a fixed integral normal for all its boxes. -/
theorem fixed_box_normal {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    (M : Matrix ι ι ℤ[X]) (hM : M.det ≠ 0) (v : ι → ℕ)
    (hweight : ∀ i, v i + 1 ≤ 3 * B) (hcost : ∑ i, (v i + 1) < B * Fintype.card ι) :
    ∃ (w : ι → ℤ) (Q : ℝ), w ≠ 0 ∧ 1 ≤ Q ∧
      ∀ (q : ℝ) (x : ι → ℤ), Q ≤ q →
        (∀ i, q ^ B * |((M.map evalAtE) *ᵥ fun j => (x j : ℝ)) i| ≤ q ^ (v i)) →
        ∑ i, w i * x i = 0 := by
  obtain ⟨ℓ, H, hb⟩ := matrix_bounds M
  obtain ⟨w, hw, _, hbox⟩ := fixed_box_normal_bounded (H := H) M hM v hweight hcost le_rfl
    (fun i j => (hb i j).mono le_rfl (by simp))
  exact ⟨w, _, hw, Nat.one_le_cast.mpr (le_max_left _ _), hbox⟩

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

/-- A common height and scale bound for a matrix augmented by coordinate rows. -/
def rowNormalBound (D N ℓ H : ℕ) : ℕ := boxNormalBound (2 * D) N ℓ H

theorem one_le_rowNormalBound (D N ℓ H : ℕ) : 1 ≤ rowNormalBound D N ℓ H := le_max_left _ _

set_option maxHeartbeats 600000 in
/-- A rectangular matrix with enough slow rows has a normal bounded by its entry data. -/
theorem fixed_normal_for_rows_bounded {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 5 * Fintype.card σ)
    (R : Matrix σ ι ℤ[X]) (free : σ ↪ ι) (r : ℕ) {J : ℤ} (hJ : J ≠ 0)
    (K : Matrix σ σ ℤ[X])
    (hK : K.map (Polynomial.evalRingHom 0) = J • 1)
    (hR : R.submatrix id free = (X : ℤ[X]) ^ r • K)
    {N l H : ℕ} (hN : Fintype.card ι ≤ N) (hdeg : ∀ i j, (R i j).natDegree ≤ l)
    (hheight : ∀ i j k, |((R i j).coeff k : ℝ)| ≤ (H : ℝ)) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ (∀ i, |(w i : ℝ)| ≤ (rowNormalBound D N l H : ℝ)) ∧
      ∀ (q : ℝ) (x : ι → ℤ), (rowNormalBound D N l H : ℝ) ≤ q →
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
  have hinl (i : σ) (j : σ ⊕ κ) : M (.inl i) j = R i (e j) := by
    cases j with
    | inl j =>
      rw [he]
      exact (congr_fun₂ hR i j).symm
    | inr j => rfl
  have hb : ∀ i j, PolyBound (M i j) l ((H : ℝ) + 1) := by
    intro i j
    cases i with
    | inl i =>
      rw [hinl]
      exact ⟨hdeg _ _, fun k => (hheight _ _ k).trans (by simp)⟩
    | inr i =>
      cases j with
      | inl j => exact PolyBound.zero _ (by positivity)
      | inr j =>
        simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        split
        · exact PolyBound.one.mono (Nat.zero_le _) (by simp)
        · exact PolyBound.zero _ (by positivity)
  obtain ⟨w, hw, hwH, hbox⟩ := fixed_box_normal_bounded M hM v hwgt hcost
    ((Fintype.card_congr e).le.trans hN) hb
  refine ⟨w ∘ e.symm, ?_, fun i => hwH (e.symm i), ?_⟩
  · intro hz
    apply hw
    funext i
    simpa using congrFun hz (e i)
  · intro q x hq hs hl
    let y := x ∘ e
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
  obtain ⟨ℓ, H, hb⟩ := matrix_bounds R
  obtain ⟨w, hw, _, hbox⟩ := fixed_normal_for_rows_bounded hD hrows R free r hJ K hK hR
    le_rfl (fun i j => (hb i j).1) (fun i j => (hb i j).2)
  exact ⟨w, _, hw, Nat.one_le_cast.mpr (one_le_rowNormalBound ..), hbox⟩

end EffectiveEM.Descent
