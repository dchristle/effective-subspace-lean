import EffectiveEM.Cascade.CascadeMinors
import EffectiveEM.Cascade.CascadePseudoDivision
import EffectiveEM.Cascade.CascadeInverseSeries
import EffectiveEM.Mahler.MahlerDyadicProduct
import EffectiveEM.Cascade.CascadeTail
import EffectiveEM.Hermite.ExponentialMeasure
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The integer polynomial kernel for the truncated Mahler cascade. -/

namespace EffectiveEM.Cascade

open EffectiveEM.Mahler

open Polynomial Matrix
open scoped BigOperators Nat

/-- Common height and tail constant for the cascade at positive second degree `d`. -/
def cascadeC0 (l d : ℕ) : ℕ :=
  let D := 16 * d
  let W := 4 * D
  let m := d * W
  let L := D * l
  let ℓ := m * L
  let K₀ := L + 1
  let Kα := max 1 (inverseCoefficientBound D W)
  let R₀ := K₀ * Nat.pow (2 * K₀) D
  let K_V := m ! * Nat.pow ((ℓ + 1) * (Kα * R₀)) m
  let K_v := (ℓ + 1) * (K_V * Nat.pow 3 ℓ)
  let K_Q := (D + 1) * (K₀ * (R₀ * Nat.pow 3 L))
  let K_L := Nat.pow (Hermite.expCost l 1 1) D
  let K_T := Nat.pow (D + 1) 2 * K_v * (inverseTailBound D W + K_L * (W * Kα * K_Q))
  max 1 (max K_V K_T)

theorem one_le_cascadeC0 (l d : ℕ) : 1 ≤ cascadeC0 l d := le_max_left _ _

/-- Exponent of the coefficient height before the affine change of variables. -/
def cascadeA0 (l d : ℕ) : ℕ :=
  let D := 16 * d
  D * (d * (4 * D)) + ((l + 1) * D + D)

theorem one_le_cascadeA0 (l d : ℕ) : 1 ≤ cascadeA0 l (d + 1) := by
  simp only [cascadeA0]
  omega

noncomputable section

/-- The cleared remainder coefficients used in the cascade. -/
def cascadeRemainder {d D : ℕ} (c : Fin (d + 2) → ℤ[X])
    (a : Fin (D + 1)) (r : Fin (d + 1)) : ℤ[X] :=
  c (Fin.last (d + 1)) ^ (D - a.val) * pseudoRemainder c a.val r

/-- The cleared quotient used in the cascade. -/
def cascadeQuotient {d D : ℕ} (c : Fin (d + 2) → ℤ[X]) (a : Fin (D + 1)) : (ℤ[X])[X] :=
  C (c (Fin.last (d + 1)) ^ (D - a.val)) * pseudoQuotient c a.val

/-- The dimension and coefficient height of the Cramer kernel at any truncation width. -/
theorem cascade_polynomial_kernel (d l D W : ℕ) (c : Fin (d + 2) → ℤ[X])
    (α : CascadeIndex D → Fin W → ℤ) {H Kα : ℝ}
    (hH : 1 ≤ H) (hKα : 1 ≤ Kα) (hc : ∀ i, PolyBound (c i) l H)
    (hα : ∀ a j, |(α a j : ℝ)| ≤ Kα) :
    let m := (d + 1) * W
    let L := D * l
    let K₀ : ℝ := ((L + 1 : ℕ) : ℝ)
    let U := K₀ * (2 * K₀ * H) ^ D
    let K_V := (m ! : ℝ) * ((((m * L + 1 : ℕ) : ℝ) * (Kα * U)) ^ m)
    ∃ (p s : ℕ) (V : Matrix (Fin s) (CascadeIndex D) ℤ[X]) (free : Fin s ↪ CascadeIndex D)
      (Δ : ℤ[X]),
      p ≤ m ∧ p + s = (D + 1) ^ 2 ∧ Δ ≠ 0 ∧
      (∀ i j, V i (free j) = if i = j then Δ else 0) ∧
      (∀ i a, PolyBound (V i a) (m * L) K_V) ∧
      ∀ (i : Fin s) (r : Fin (d + 1)) (j : Fin W),
        ∑ a, V i a * C (α a j) * cascadeRemainder c a.1 r = 0 := by
  classical
  let m := (d + 1) * W
  let L := D * l
  let K₀ : ℝ := ((L + 1 : ℕ) : ℝ)
  let U := K₀ * (2 * K₀ * H) ^ D
  let K_V := (m ! : ℝ) * ((((m * L + 1 : ℕ) : ℝ) * (Kα * U)) ^ m)
  let N : Matrix (Fin (d + 1) × Fin W) (CascadeIndex D) ℤ[X] :=
    Matrix.of fun (r, j) a => C (α a j) * cascadeRemainder c a.1 r
  have hK₀ : 1 ≤ K₀ := by
    dsimp [K₀]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le L)
  have hU : 1 ≤ U :=
    one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hK₀) hH))
  have hN (r : Fin (d + 1) × Fin W) (a : CascadeIndex D) : PolyBound (N r a) L (Kα * U) := by
    have hr : PolyBound (cascadeRemainder c a.1 r.1) L U :=
      (pseudoDivision_coefficient_bounds c l D (Nat.lt_succ_iff.mp a.1.isLt) hH hc).1 r.1
    exact (PolyBound.intConstant_mul (α a r.2) hr).mono le_rfl
      (mul_le_mul_of_nonneg_right (hα a r.2) (zero_le_one.trans hU))
  obtain ⟨p, s, V, free, Δ, hp, hps, hΔ, hNV, hfree, hminor⟩ := exists_cramer_kernel N
  have hpm : p ≤ m := by simpa [m] using hp
  have hs : p + s = (D + 1) ^ 2 := by simpa [CascadeIndex, pow_two] using hps
  have hdegree : p * L ≤ m * L := Nat.mul_le_mul_right L hpm
  refine ⟨p, s, V, free, Δ, hpm, hs, hΔ, hfree, fun i a => ?_, fun i r j => ?_⟩
  · rcases hminor i a with hz | ⟨M, hM, he⟩
    · rw [hz]
      exact PolyBound.zero _ (by positivity)
    · have hdet := PolyBound.det M (fun u v => by
        obtain ⟨b, j, h⟩ := hM u v
        rw [h]
        exact hN b j)
      simp only [Fintype.card_fin] at hdet
      have hdet' : PolyBound M.det (m * L) K_V := by
        apply hdet.mono hdegree
        have hfac : (p ! : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hpm
        have hconst : (((p * L + 1 : ℕ) : ℝ) * (Kα * U)) ≤ ((m * L + 1 : ℕ) : ℝ) * (Kα * U) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hdegree 1)
            (mul_nonneg (zero_le_one.trans hKα) (zero_le_one.trans hU))
        have hp1 : 1 ≤ (((p * L + 1 : ℕ) : ℝ) * (Kα * U)) :=
          one_le_mul_of_one_le_of_one_le
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (p * L)))
            (one_le_mul_of_one_le_of_one_le hKα hU)
        exact mul_le_mul hfac ((pow_le_pow_left₀ (zero_le_one.trans hp1) hconst _).trans
          (pow_le_pow_right₀ (hp1.trans hconst) hpm)) (pow_nonneg (zero_le_one.trans hp1) _)
          (Nat.cast_nonneg _)
      rcases he with he | he
      · exact he ▸ hdet'
      · exact he ▸ hdet'.neg
  · have hz : ∑ a, (C (α a j) * cascadeRemainder c a.1 r) * V i a = 0 := by
      exact congrArg (fun M : Matrix (Fin (d + 1) × Fin W) (Fin s) ℤ[X] => M (r, j) i) hNV
    simpa only [mul_assoc, mul_comm (V i _)] using hz

private abbrev expEval : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) (Real.exp 1)

private theorem exp_inverse_bound {p : ℤ[X]} {l : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hp : p ≠ 0) (hb : PolyBound p l H) :
    expEval p ≠ 0 ∧ |(expEval p)⁻¹| ≤ (EffectiveEM.Hermite.expCost l 1 1 : ℝ) * H ^ (l + 1) := by
  let cost : ℝ := EffectiveEM.Hermite.expCost l 1 1
  have hcost : 0 < cost := by
    dsimp [cost]
    exact_mod_cast EffectiveEM.Hermite.expCost_pos l 1 1
  have hmeasure : 1 / cost ≤ H ^ (l + 1) * |expEval p| :=
    (div_le_iff₀' (pow_pos (zero_lt_one.trans_le hH) _)).mp
      (Hermite.exp_polynomial_measure hH p hp hb.1 (fun i _ => hb.2 i))
  have he : expEval p ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hmeasure
    exact (one_div_pos.mpr hcost).not_ge hmeasure
  refine ⟨he, ?_⟩
  rw [abs_inv, inv_eq_one_div, div_le_iff₀ (abs_pos.mpr he)]
  rw [div_le_iff₀ hcost] at hmeasure
  change 1 ≤ cost * H ^ (l + 1) * |expEval p|
  rw [mul_assoc, mul_comm cost]
  exact hmeasure

private theorem expEval_le {p : ℤ[X]} {l : ℕ} {H : ℝ} (hp : PolyBound p l H) :
    |expEval p| ≤ ((l + 1 : ℕ) : ℝ) * (H * 3 ^ l) :=
  hp.eval₂_le (by norm_num) (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_one_lt_three.le)

private theorem cascadeQuotient_eval_bound {d D l : ℕ} (c : Fin (d + 2) → ℤ[X])
    (a : Fin (D + 1)) {H y : ℝ} (hH : 1 ≤ H) (hc : ∀ i, PolyBound (c i) l H)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    let L := D * l
    let K₀ : ℝ := ((L + 1 : ℕ) : ℝ)
    let U := K₀ * (2 * K₀ * H) ^ D
    |(cascadeQuotient c a).eval₂ expEval y| ≤ ((D + 1 : ℕ) : ℝ) * (K₀ * (U * 3 ^ L)) := by
  dsimp only
  obtain ⟨-, hdeg, hcoef⟩ := pseudoDivision_coefficient_bounds c l D
    (Nat.lt_succ_iff.mp a.isLt) hH hc
  have hp : (cascadeQuotient c a).natDegree < D + 1 := hdeg.trans_lt a.isLt
  rw [eval₂_eq_sum_range' expEval hp]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (D + 1), ((D * l + 1 : ℕ) : ℝ) *
        ((((D * l + 1 : ℕ) : ℝ) * (2 * ((D * l + 1 : ℕ) : ℝ) * H) ^ D) * 3 ^ (D * l)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hy _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy hy')).trans (expEval_le (hcoef j))
    _ = _ := by simp

private theorem absorb_constant {K B H C : ℝ} {r a : ℕ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hH : 1 ≤ H) (hC : C ≤ K) (hr : r ≤ a) (ha : 1 ≤ a) :
    C * H ^ r ≤ (K * B * H) ^ a := by
  have hKB : K ≤ K * B := le_mul_of_one_le_right (zero_le_one.trans hK) hB
  have hPow : C ≤ (K * B) ^ a := hC.trans (hKB.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (hK.trans hKB) ha))
  rw [mul_pow]
  exact mul_le_mul hPow (pow_le_pow_right₀ hH hr) (pow_nonneg (zero_le_one.trans hH) _)
    (pow_nonneg (zero_le_one.trans (hK.trans hKB)) _)

private theorem dyadicQ_four_le {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) : 4 ≤ dyadicQ B k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [dyadicQ_succ]
    exact Nat.pow_le_pow_left (hB.trans (dyadicQ_base_le B k)) 2

set_option maxHeartbeats 1200000 in
/-- Lemma 4.1. At `D = 16 * (d + 1)`, the cascade has more than three quarters as many kernel
rows as columns. Both the coefficients and the row errors have a common polynomial majorant. -/
theorem mahler_cascade_kernel_explicit (l d : ℕ) :
    let D := 16 * (d + 1)
    let W := 4 * D
    let ℓ := 4 * (d + 1) * D ^ 2 * l
    let K := (cascadeC0 l (d + 1) : ℝ)
    let A := cascadeA0 l (d + 1)
    1 ≤ K ∧ 1 ≤ A ∧
    ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ c : Fin (d + 2) → ℤ[X],
      c (Fin.last (d + 1)) ≠ 0 → (∀ r, PolyBound (c r) l H) →
      let T := (K * (B : ℝ) * H) ^ A
      (B : ℝ) ≤ T ∧
      ∃ (s : ℕ) (V : Matrix (Fin s) (CascadeIndex D) ℤ[X])
        (free : Fin s ↪ CascadeIndex D) (Δ : ℤ[X]),
        3 * (D + 1) ^ 2 < 4 * s ∧ Δ ≠ 0 ∧
        (∀ i j, V i (free j) = if i = j then Δ else 0) ∧
        (∀ i a, PolyBound (V i a) ℓ T) ∧
        ∀ (k : ℕ), 1 ≤ k →
          |∑ r, expEval (c r) * (xi B) ^ r.val| ≤ ((dyadicQ B k : ℝ) ^ W)⁻¹ →
          ∀ i, |∑ a : CascadeIndex D, expEval (V i a) * (cascadeVector D B k a : ℝ)| ≤
            T / (dyadicQ B k : ℝ) ^ (2 * D) := by
  classical
  let D := 16 * (d + 1)
  let W := 4 * D
  let m := (d + 1) * W
  let L := D * l
  let ℓ := m * L
  have hℓ : ℓ = 4 * (d + 1) * D ^ 2 * l := by dsimp [ℓ, m, L, W]; ring
  let K₀ : ℝ := ((L + 1 : ℕ) : ℝ)
  let α (a : CascadeIndex D) (j : Fin W) := truncatedInvCoeff W a.1.val a.2.val j.val
  let Ktail : ℝ := inverseTailBound D W
  have hKtail : 0 ≤ Ktail := Nat.cast_nonneg _
  have htail := truncatedInvCoeff_uniform_explicit D W
  let Kα := max 1 (inverseCoefficientBound D W : ℝ)
  have hKα : 1 ≤ Kα := le_max_left _ _
  have hα (a : CascadeIndex D) (j : Fin W) : |(α a j : ℝ)| ≤ Kα :=
    (truncatedInvCoeff_le D W a.1 a.2 j).trans (le_max_right _ _)
  let R₀ := K₀ * (2 * K₀) ^ D
  let K_V := (m ! : ℝ) * ((((ℓ + 1 : ℕ) : ℝ) * (Kα * R₀)) ^ m)
  let K_v := ((ℓ + 1 : ℕ) : ℝ) * (K_V * 3 ^ ℓ)
  let K_Q := ((D + 1 : ℕ) : ℝ) * (K₀ * (R₀ * 3 ^ L))
  let K_L := (EffectiveEM.Hermite.expCost l 1 1 : ℝ) ^ D
  let K_T := (Fintype.card (CascadeIndex D) : ℝ) * K_v * (Ktail + K_L * (W * Kα * K_Q))
  let K : ℝ := cascadeC0 l (d + 1)
  let rv := D * m
  let rL := (l + 1) * D
  let rT := rv + (rL + D)
  let A := rT
  have hK₀ : 0 ≤ K₀ := Nat.cast_nonneg _
  have hKeq : K = max 1 (max K_V K_T) := by
    have hcard : Fintype.card (CascadeIndex D) = (D + 1) ^ 2 := by
      simp [CascadeIndex, pow_two]
    unfold K K_T
    rw [hcard]
    simp only [cascadeC0, K_v, K_V, K_Q, K_L, R₀, Kα, Ktail, K₀, ℓ, m, L, W, D,
      Nat.pow_eq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_max]
  have hK : 1 ≤ K := by rw [hKeq]; exact le_max_left _ _
  have hA : 1 ≤ A := one_le_cascadeA0 l d
  refine ⟨hK, hA, fun B hB H hH c hcₙ hc => ?_⟩
  let T := (K * (B : ℝ) * H) ^ A
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hT : (B : ℝ) ≤ T := by
    have hb : (B : ℝ) ≤ K * B * H :=
      (le_mul_of_one_le_left (zero_le_one.trans hB') hK).trans
        (le_mul_of_one_le_right (by positivity) hH)
    exact hb.trans (by simpa only [pow_one] using pow_le_pow_right₀ (hB'.trans hb) hA)
  have hV_le_T : K_V * H ^ rv ≤ T := absorb_constant hK hB' hH
    (by rw [hKeq]; exact (le_max_left _ _).trans (le_max_right _ _)) (Nat.le_add_right ..) hA
  have hTT : K_T * H ^ rT ≤ T := absorb_constant hK hB' hH
    (by rw [hKeq]; exact (le_max_right _ _).trans (le_max_right _ _)) le_rfl hA
  obtain ⟨p, s, V, free, Δ, hp, hs, hΔ, hfree, hV, hkernel⟩ :=
    cascade_polynomial_kernel d l D W c α hH hKα hc hα
  have hV' (i : Fin s) (a : CascadeIndex D) : PolyBound (V i a) ℓ (K_V * H ^ rv) := by
    have eqU : K₀ * (2 * K₀ * H) ^ D = R₀ * H ^ D := by rw [mul_pow]; unfold R₀; ring
    have hv := hV i a
    change PolyBound (V i a) ℓ ((m ! : ℝ) * ((((ℓ + 1 : ℕ) : ℝ) *
      (Kα * (K₀ * (2 * K₀ * H) ^ D))) ^ m)) at hv
    rw [eqU, ← mul_assoc Kα R₀, ← mul_assoc ((ℓ + 1 : ℕ) : ℝ), mul_pow, ← pow_mul, ← mul_assoc] at hv
    exact hv
  have hmargin : 3 * (D + 1) ^ 2 < 4 * s := by
    have hm : 4 * m = D ^ 2 := by dsimp [m, D, W]; ring
    have hlt : D ^ 2 < (D + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self D) (by decide)
    omega
  refine ⟨hT, s, V, free, Δ, hmargin, hΔ, hfree, fun i a => ?_, fun k hk hsmall i => ?_⟩
  · exact (hV' i a).mono hℓ.le hV_le_T
  let q : ℝ := dyadicQ B k
  let t : ℝ := 1 / q
  let y := xi B
  let Lval := (expEval (c (Fin.last (d + 1)))) ^ D
  let Cval := ∑ r, expEval (c r) * y ^ r.val
  let Kv := K_v * H ^ rv
  let KQ := K_Q * H ^ D
  let KL := K_L * H ^ rL
  have hq4 : 4 ≤ q := by
    dsimp [q]
    exact_mod_cast dyadicQ_four_le hB hk
  have hq : 0 < q := by linarith
  have ht : 0 ≤ t := (one_div_pos.mpr hq).le
  have ht' : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
  have hy := xi_pos_le_one hB
  have hCval : |Cval| ≤ t ^ W := by
    change |Cval| ≤ (q ^ W)⁻¹ at hsmall
    simpa only [t, one_div, inv_pow] using hsmall
  have hvEval (a : CascadeIndex D) : |expEval (V i a)| ≤ Kv := by
    have hv := expEval_le (hV' i a)
    exact hv.trans_eq (by unfold Kv K_v; ring)
  have hQ (a : CascadeIndex D) : |(cascadeQuotient c a.1).eval₂ expEval y| ≤ KQ := by
    have h := cascadeQuotient_eval_bound c a.1 hH hc hy.1.le hy.2
    change _ ≤ ((D + 1 : ℕ) : ℝ) * (K₀ * ((K₀ * (2 * K₀ * H) ^ D) * 3 ^ L)) at h
    exact h.trans_eq (by unfold KQ K_Q R₀; rw [mul_pow]; ring)
  obtain ⟨hL₁, hL₂⟩ := exp_inverse_bound hH hcₙ (hc _)
  have hL : Lval ≠ 0 := pow_ne_zero _ hL₁
  have hInv : |Lval⁻¹| ≤ KL := by
    dsimp only [Lval]
    rw [← inv_pow, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hL₂ D).trans_eq (by
      unfold KL K_L rL
      rw [mul_pow, ← pow_mul H (l + 1) D])
  have hdiv (a : CascadeIndex D) : Lval * y ^ a.1.val =
      (cascadeQuotient c a.1).eval₂ expEval y * Cval +
        ∑ r, expEval (cascadeRemainder c a.1 r) * y ^ r.val := by
    simpa only [cascadeRemainder, cascadeQuotient, Cval, Lval, fromCoefficients_eval₂] using
      pseudoDivision_commonExponent c (Nat.lt_succ_iff.mp a.1.isLt) expEval y
  have hker (r : Fin (d + 1)) (j : Fin W) :
      ∑ a, expEval (V i a) * (α a j : ℝ) * expEval (cascadeRemainder c a.1 r) = 0 := by
    have hv := congrArg expEval (hkernel i r j)
    simpa only [map_sum, map_mul, map_zero, show ∀ z : ℤ, expEval (C z) = (z : ℝ) from
      fun _ => eval₂_C _ _] using hv
  have hrow := cascade_row_tail (W := W) (fun a => expEval (V i a)) (fun a j => (α a j : ℝ))
    (fun a r => expEval (cascadeRemainder c a.1 r))
    (fun a => (cascadeQuotient c a.1).eval₂ expEval y) hy.1.le hy.2 ht (by linarith) hL
    hCval hvEval hα hQ hInv (zero_le_one.trans hKα) hdiv hker (fun a => htail a.1 a.2 t ht ht')
  have hu : y * (mahlerF t)⁻¹ = dyadicApprox B k := by
    have hf : mahlerF t ≠ 0 := (mahlerF_near_one ht (by linarith)).1.ne'
    have h : y = dyadicApprox B k * mahlerF t := xi_eq_dyadicApprox_mul hB k
    rw [h, mul_assoc, mul_inv_cancel₀ hf, mul_one]
  rw [hu] at hrow
  have hscale : (∑ a : CascadeIndex D, expEval (V i a) * (cascadeVector D B k a : ℝ)) =
      q ^ (2 * D) * (∑ a : CascadeIndex D, expEval (V i a) * dyadicApprox B k ^ a.1.val * t ^ a.2.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [cascadeVector_cast (by omega)]
    dsimp [q, t]
    ring
  have hT' : (Fintype.card (CascadeIndex D) : ℝ) * Kv *
      (Ktail + KL * (W * Kα * KQ)) ≤ T := by
    have hH1 : 1 ≤ H ^ (rL + D) := one_le_pow₀ hH
    have he : KL * (W * Kα * KQ) = (K_L * (W * Kα * K_Q)) * H ^ (rL + D) := by
      unfold KL KQ
      rw [pow_add]
      ring
    calc
      _ ≤ (Fintype.card (CascadeIndex D) : ℝ) * Kv *
          ((Ktail + K_L * (W * Kα * K_Q)) * H ^ (rL + D)) := by
        rw [he, add_mul]
        apply mul_le_mul_of_nonneg_left _ (by unfold Kv K_v K_V R₀; positivity)
        exact add_le_add (le_mul_of_one_le_right hKtail hH1) le_rfl
      _ = K_T * H ^ rT := by unfold Kv K_T rT; rw [pow_add]; ring
      _ ≤ T := hTT
  have hWt : q ^ (2 * D) * t ^ W = 1 / q ^ (2 * D) := by
    dsimp only [t]
    rw [show W = 2 * D + 2 * D by dsimp [W]; omega, div_pow, one_pow, pow_add]
    field_simp
  rw [hscale, abs_mul, abs_of_pos (pow_pos hq _)]
  calc
    _ ≤ q ^ (2 * D) * (T * t ^ W) := mul_le_mul_of_nonneg_left
      (hrow.trans (mul_le_mul_of_nonneg_right hT' (pow_nonneg ht _))) (pow_nonneg hq.le _)
    _ = T / q ^ (2 * D) := by rw [mul_left_comm, hWt, mul_one_div]

/-- Existence form of the uniform cascade bound. -/
theorem mahler_cascade_kernel (l d : ℕ) :
    let D := 16 * (d + 1)
    let W := 4 * D
    let ℓ := 4 * (d + 1) * D ^ 2 * l
    ∃ K : ℝ, 1 ≤ K ∧ ∃ A : ℕ, 1 ≤ A ∧
    ∀ (B : ℕ), 2 ≤ B → ∀ H : ℝ, 1 ≤ H → ∀ c : Fin (d + 2) → ℤ[X],
      c (Fin.last (d + 1)) ≠ 0 → (∀ r, PolyBound (c r) l H) →
      let T := (K * (B : ℝ) * H) ^ A
      (B : ℝ) ≤ T ∧
      ∃ (s : ℕ) (V : Matrix (Fin s) (CascadeIndex D) ℤ[X])
        (free : Fin s ↪ CascadeIndex D) (Δ : ℤ[X]),
        3 * (D + 1) ^ 2 < 4 * s ∧ Δ ≠ 0 ∧
        (∀ i j, V i (free j) = if i = j then Δ else 0) ∧
        (∀ i a, PolyBound (V i a) ℓ T) ∧
        ∀ (k : ℕ), 1 ≤ k →
          |∑ r, expEval (c r) * (xi B) ^ r.val| ≤ ((dyadicQ B k : ℝ) ^ W)⁻¹ →
          ∀ i, |∑ a : CascadeIndex D, expEval (V i a) * (cascadeVector D B k a : ℝ)| ≤
            T / (dyadicQ B k : ℝ) ^ (2 * D) := by
  obtain ⟨hK, hA, h⟩ := mahler_cascade_kernel_explicit l d
  exact ⟨_, hK, _, hA, h⟩

end

end EffectiveEM.Cascade
