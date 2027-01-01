import EffectiveEM.Subspace.PolynomialMatrixLift
import EffectiveEM.Hermite.ExponentialMeasure

/-! # Integer bounds for polynomial matrix lifts -/

namespace EffectiveEM.Subspace

open Matrix Polynomial

/-- Integer threshold obtained by majorizing the real multiplier before rounding. -/
def effectiveBoxThresholdNat (m J num den G F B Mbar : ℕ) : ℕ :=
  let R := originMultiplier m den
  let N := degreeMultiplier m num
  let E := effectiveBoxBasisHeight m num den G F B
  let L := auxiliarySolutionBase den N R G F E (3 * B)
  endpointThreshold m N (endpointMultiplier m) (G + 1) L (J * Mbar * F * (den * E))

theorem effectiveBoxBasisHeight_mono {m m' num num' den den' G F F' B : ℕ}
    (hm : m ≤ m') (hn : num ≤ num') (hd : den ≤ den') (hF : F ≤ F') (hF₀ : 1 ≤ F) :
    effectiveBoxBasisHeight m num den G F B ≤ effectiveBoxBasisHeight m' num' den' G F' B := by
  unfold effectiveBoxBasisHeight Differential.orbitBasisHeight Differential.originMatrixHeight
    degreeMultiplier originMultiplier startingScale
  simp only [Nat.pow_eq]
  have : 0 < F' := hF₀.trans hF
  gcongr
  exact Nat.succ_le_of_lt (by positivity)

theorem effectiveBoxThreshold_le_nat {m m' J J' num num' den den' G F F' B Mbar : ℕ}
    {M : ℝ} (hm : m ≤ m') (hJ : J ≤ J') (hn : num ≤ num') (hd : den ≤ den')
    (hF : F ≤ F') (hF₀ : 1 ≤ F) (hM₀ : 0 ≤ M) (hM : M ≤ Mbar) :
    effectiveBoxThreshold m J num den G F B M ≤
      effectiveBoxThresholdNat m' J' num' den' G F' B Mbar := by
  let E := effectiveBoxBasisHeight m num den G F B
  let E' := effectiveBoxBasisHeight m' num' den' G F' B
  have hE : E ≤ E' := effectiveBoxBasisHeight_mono hm hn hd hF hF₀
  have hE₀ : 0 < E := by
    unfold E effectiveBoxBasisHeight Differential.orbitBasisHeight Differential.originMatrixHeight
    simp only [Nat.pow_eq]
    positivity
  have hceil : ⌈(J : ℝ) * M * F * ((den * E : ℕ) : ℝ)⌉₊ ≤ J' * Mbar * F' * (den' * E') := by
    apply Nat.ceil_le.mpr
    push_cast
    gcongr
  have hL : auxiliarySolutionBase den (degreeMultiplier m num) (originMultiplier m den) G F E
      (3 * B) ≤ auxiliarySolutionBase den' (degreeMultiplier m' num') (originMultiplier m' den')
      G F' E' (3 * B) := by
    have : 0 < F' := hF₀.trans hF
    have : 0 < E' := hE₀.trans_le hE
    unfold auxiliarySolutionBase smallSolutionBase degreeMultiplier originMultiplier
    simp only [Nat.pow_eq]
    gcongr
    exact Nat.succ_le_of_lt (by positivity)
  have : 1 ≤ degreeMultiplier m' num' := Nat.succ_pos _
  unfold effectiveBoxThreshold effectiveBoxThresholdNat endpointThreshold
  simp only [Nat.pow_eq]
  gcongr
  all_goals
    simp only [startingScale, degreeMultiplier, endpointMultiplier, Nat.pow_eq]
    gcongr

/-- Coefficient row norm at ambient size at most `N` and coefficient height at most `H`. -/
def polyLiftRowBound (N G H : ℕ) : ℕ := 1 + N * (G + 1) * (H + 1)

/-- Uniform height of a normal, independent of the minimizing subspace. -/
def polyLiftNormalHeightBound (N G B H : ℕ) : ℕ :=
  let m := N * (G + 1)
  Nat.pow (G + 1) (G + 1) * effectiveBoxBasisHeight m (m * B) m G (polyLiftRowBound N G H) B

/-- Multiplier for the inverse of a nonzero polynomial at Euler's number. -/
def polyLiftMultiplier (G δ d H : ℕ) : ℕ :=
  max 1 (Nat.pow 3 (G + δ) * (Hermite.expCost d 1 1 * Nat.pow (H + 1) (d + 1)))

/-- Uniform real-scale threshold using bounds on the adjugate and determinant. -/
def polyLiftThresholdBound (N G δ B H d A : ℕ) : ℕ :=
  let m := N * (G + 1)
  let J := N * (G + δ + 1) + m
  let T := max (effectiveBoxThresholdNat m J (m * B) m G (polyLiftRowBound N G H) B
    (polyLiftMultiplier G δ d A)) (2 * (3 * B))
  Nat.pow (T + 1) (originMultiplier m m * T)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem matrixLiftRowNormBound_le {N H : ℕ} (G δ : ℕ) (U : Matrix ι ι ℤ[X])
    (hN : Fintype.card ι ≤ N) (hU : ∀ i j k, |((U i j).coeff k : ℝ)| ≤ (H : ℝ)) :
    matrixLiftRowNormBound (G := G) (δ := δ) U ≤ polyLiftRowBound N G H := by
  unfold matrixLiftRowNormBound polyLiftRowBound
  refine max_le (Nat.le_add_right ..) (Finset.sup_le fun j _ => ?_)
  calc
    _ ≤ ∑ _i : ι × Fin (G + 1), (H + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      cases j with
      | inl j =>
        simp only [matrixLiftRow, matrixCoefficientRow]
        split
        · have h (k : ℕ) : |(U i.1 j.1).coeff k| ≤ (H : ℤ) := by exact_mod_cast hU _ _ k
          have h' (k : ℕ) : ((U i.1 j.1).coeff k).natAbs ≤ H := by
            exact_mod_cast (by simpa only [Int.natCast_natAbs] using h k :
              (((U i.1 j.1).coeff k).natAbs : ℤ) ≤ H)
          exact le_trans (h' _) (Nat.le_succ _)
        · simp
      | inr j => simp only [matrixLiftRow]; split <;> simp
    _ = Fintype.card ι * (G + 1) * (H + 1) := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN)).trans (Nat.le_add_left ..)

private theorem polyLiftMultiplier_spec {G δ d A : ℕ} {a : ℤ[X]} (ha : a ≠ 0)
    (hdeg : a.natDegree ≤ d) (hh : ∀ k, |(a.coeff k : ℝ)| ≤ (A : ℝ)) :
    max 1 (1 * (Real.exp 1) ^ (G + δ) / |evalAtE a|) ≤ (polyLiftMultiplier G δ d A : ℝ) := by
  let C : ℝ := Hermite.expCost d 1 1
  have hC : 0 < C := Nat.cast_pos.mpr (Hermite.expCost_pos _ _ _)
  have hH : (1 : ℝ) ≤ (A : ℝ) + 1 := by simp
  have hm : 1 / C / ((A : ℝ) + 1) ^ (d + 1) ≤ |evalAtE a| :=
    Hermite.exp_polynomial_measure hH a ha hdeg (fun i _ => (hh i).trans (by simp))
  rw [div_div] at hm
  have hinv : |evalAtE a|⁻¹ ≤ C * ((A : ℝ) + 1) ^ (d + 1) := by
    rw [← one_div, div_le_iff₀ (by exact lt_of_lt_of_le (by positivity) hm)]
    rw [div_le_iff₀' (by positivity)] at hm
    simpa using hm
  unfold polyLiftMultiplier
  push_cast [Nat.pow_eq]
  rw [one_mul, div_eq_mul_inv]
  exact max_le_max le_rfl (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
    Real.exp_one_lt_three.le _) hinv (by positivity) (by positivity))

/-- Coefficient data alone bound the lifted normal and its scale threshold. -/
theorem polynomial_matrix_lift_bounded {N G δ B H d A : ℕ} (M U : Matrix ι ι ℤ[X]) (a : ℤ[X])
    (hN : Fintype.card ι ≤ N) (hdeg : ∀ i j, (U i j).natDegree ≤ δ)
    (hh : ∀ i j k, |((U i j).coeff k : ℝ)| ≤ (H : ℝ))
    (haDeg : a.natDegree ≤ d) (haH : ∀ k, |(a.coeff k : ℝ)| ≤ (A : ℝ))
    (hleft : U.map evalAtE * M.map evalAtE = evalAtE a • 1) (ha : evalAtE a ≠ 0)
    (v : ι → ℕ) (hweight : ∀ j, v j + 1 ≤ 3 * B)
    (hcost : (G + δ + 1) * ∑ i, (v i + 1) < B * (Fintype.card ι * (G + 1))) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ (∀ i, |(w i : ℝ)| ≤ (polyLiftNormalHeightBound N G B H : ℝ)) ∧
      ∀ (q : ℝ) (x : ι → ℤ), (polyLiftThresholdBound N G δ B H d A : ℝ) ≤ q →
        (∀ j, q ^ B * |((M.map evalAtE) *ᵥ fun i => (x i : ℝ)) j| ≤ q ^ (v j)) →
        ∑ i, w i * x i = 0 := by
  obtain ⟨num, r, _, hr, hn, w, hw, hb, hbox⟩ :=
    polynomial_matrix_lift M U a hdeg hleft ha v hweight hcost
  let m := Fintype.card (ι × Fin (G + 1))
  let m' := N * (G + 1)
  let F := matrixLiftRowNormBound (G := G) (δ := δ) U
  have hF₀ : 1 ≤ F := le_max_left _ _
  have hF := matrixLiftRowNormBound_le G δ U hN hh
  have hm : m ≤ m' := by simp only [m, m', Fintype.card_prod, Fintype.card_fin]; gcongr
  have hr' : r ≤ m' := hr.trans hm
  have hn' : num ≤ m' * B := hn.le.trans (Nat.mul_le_mul_right _ hr')
  refine ⟨w, hw, fun i => ?_, ?_⟩
  · have he := effectiveBoxBasisHeight_mono (G := G) (B := B) hm hn' hr' hF hF₀
    have hw' : |w i| ≤ (polyLiftNormalHeightBound N G B H : ℤ) := by
      refine (hb i).trans ?_
      unfold polyLiftNormalHeightBound
      push_cast [Nat.pow_eq]
      gcongr
    exact_mod_cast hw'
  intro q x hq hx
  let Mstar := max 1 (1 * (Real.exp 1) ^ (G + δ) / |evalAtE a|)
  let T := max (effectiveBoxThreshold m (Fintype.card (MatrixLiftIndex ι G δ)) num r G F B Mstar)
    (2 * Finset.univ.sup v)
  let J := N * (G + δ + 1) + m'
  let T' := max (effectiveBoxThresholdNat m' J (m' * B) m' G (polyLiftRowBound N G H) B
    (polyLiftMultiplier G δ d A)) (2 * (3 * B))
  have hJ : Fintype.card (MatrixLiftIndex ι G δ) ≤ J := by
    simp only [MatrixLiftIndex, J, m', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    gcongr
  have hM : Mstar ≤ (polyLiftMultiplier G δ d A : ℝ) :=
    polyLiftMultiplier_spec (fun hz => ha (by rw [hz, map_zero])) haDeg haH
  have hT : T ≤ T' := max_le_max
    (effectiveBoxThreshold_le_nat hm hJ hn' hr' hF hF₀ (zero_le_one.trans (le_max_left _ _)) hM)
    (Nat.mul_le_mul_left _ (Finset.sup_le fun i _ => (Nat.le_succ _).trans (hweight i)))
  have hscale : T ^ (originMultiplier m r * T) ≤ polyLiftThresholdBound N G δ B H d A := by
    change _ ≤ (T' + 1) ^ (originMultiplier m' m' * T')
    apply le_trans (Nat.pow_le_pow_left (hT.trans (Nat.le_succ _)) _)
    apply Nat.pow_le_pow_right (Nat.succ_pos _)
    simp only [originMultiplier, Nat.pow_eq]
    gcongr
  exact hbox 1 le_rfl q x (le_trans (by exact_mod_cast hscale :
    (T : ℝ) ^ (originMultiplier m r * T) ≤ (polyLiftThresholdBound N G δ B H d A : ℝ)) hq)
    (fun i => by simpa using hx i)

end EffectiveEM.Subspace
