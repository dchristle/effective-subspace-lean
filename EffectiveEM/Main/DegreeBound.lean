import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Polynomial dependence of the exponent on the bidegree -/

namespace EffectiveEM

/-- Exponent of the scale threshold before the affine substitution.
The ambient parameter count bounds every free-block pattern at once. -/
def dyadicExponent (l d : ℕ) : ℕ :=
  let D := 16 * d
  let n := Nat.pow (D + 1) 2
  let ℓ := 4 * d * Nat.pow D 2 * l
  let L := 18 * (n * n * (ℓ + 1) + 1)
  let a := D * (d * (4 * D)) + ((l + 1) * D + D)
  let e := 18 * Nat.pow D 2 + 8 * D
  (a * L + 2) * (e + 1)

/-- Uniform exponent for Theorem 1, including the univariate case. -/
def eThueMorseKappa (d₁ d₂ : ℕ) : ℕ :=
  (d₂ + 3) * dyadicExponent d₁ d₂ * 2 * (4 * (16 * d₂)) + d₂ + 1 + d₁

theorem one_le_eThueMorseKappa (d₁ d₂ : ℕ) : 1 ≤ eThueMorseKappa d₁ d₂ :=
  (Nat.succ_pos _).trans_le (Nat.le_add_right _ d₁)

theorem eThueMorseKappa_mono (l : ℕ) : Monotone (eThueMorseKappa l) := by
  intro d d' hd
  unfold eThueMorseKappa dyadicExponent
  simp only [Nat.pow_eq]
  gcongr

/-- Absolute coefficient in the bidegree bound of Remark 5.3. -/
def degreeBoundConstant : ℕ :=
  3 * (1056 * (18 * (289 * 289 * 1025 + 1)) + 2) * 4737 * 128 + 2

private theorem dyadicExponent_le (l d : ℕ) :
    dyadicExponent l d ≤
      (1056 * (18 * (289 * 289 * 1025 + 1)) + 2) * 4737 * (l + 1) ^ 2 * (d + 1) ^ 12 := by
  let x := l + 1
  let y := d + 1
  have hx : 1 ≤ x := Nat.succ_pos _
  have hy : 1 ≤ y := Nat.succ_pos _
  have hd : d ≤ y := Nat.le_succ _
  have hl : l ≤ x := Nat.le_succ _
  have hy₂ : y ≤ y ^ 2 := Nat.le_self_pow (by decide) _
  have hy₃ : y ≤ y ^ 3 := Nat.le_self_pow (by decide) _
  have hxy : 1 ≤ x * y ^ 3 := Nat.mul_pos hx (Nat.pow_pos hy)
  have hxy₇ : 1 ≤ x * y ^ 7 := Nat.mul_pos hx (Nat.pow_pos hy)
  have hxy₁₀ : 1 ≤ x ^ 2 * y ^ 10 := Nat.mul_pos (Nat.pow_pos hx) (Nat.pow_pos hy)
  have ha : 16 * d * (d * (4 * (16 * d))) + (x * (16 * d) + 16 * d) ≤
      1056 * x * y ^ 3 := by
    calc
      _ ≤ 16 * y * (y * (4 * (16 * y))) * x + (x * (16 * y ^ 3) + 16 * y ^ 3 * x) := by
        apply Nat.add_le_add
        · exact (Nat.le_mul_of_pos_right _ hx).trans (by gcongr)
        · apply Nat.add_le_add
          · gcongr
            exact hd.trans hy₃
          · exact (Nat.le_mul_of_pos_right _ hx).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hd.trans hy₃)))
      _ = _ := by ring
  have hn : (16 * d + 1) ^ 2 ≤ 289 * y ^ 2 := by
    calc
      _ ≤ (17 * y) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have hℓ : 4 * d * (16 * d) ^ 2 * l + 1 ≤ 1025 * x * y ^ 3 := by
    calc
      _ ≤ 4 * y * (16 * y) ^ 2 * x + x * y ^ 3 := by gcongr
      _ = _ := by ring
  have hL : 18 * ((16 * d + 1) ^ 2 * (16 * d + 1) ^ 2 *
      (4 * d * (16 * d) ^ 2 * l + 1) + 1) ≤ 18 * (289 * 289 * 1025 + 1) * x * y ^ 7 := by
    calc
      _ ≤ 18 * (289 * y ^ 2 * (289 * y ^ 2) * (1025 * x * y ^ 3) + x * y ^ 7) := by gcongr
      _ = _ := by ring
  have he : 18 * (16 * d) ^ 2 + 8 * (16 * d) + 1 ≤ 4737 * y ^ 2 := by
    calc
      _ ≤ 18 * (16 * y) ^ 2 + 8 * (16 * y ^ 2) + y ^ 2 := by
        have := hd.trans hy₂
        have := hy.trans hy₂
        gcongr
      _ = _ := by ring
  unfold dyadicExponent
  simp only [Nat.pow_eq]
  calc
    _ ≤ (1056 * x * y ^ 3 * (18 * (289 * 289 * 1025 + 1) * x * y ^ 7) +
        2 * (x ^ 2 * y ^ 10)) * (4737 * y ^ 2) :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul ha hL) (Nat.le_mul_of_pos_right _ hxy₁₀)) he
    _ = _ := by unfold x y; ring

/-- Remark 5.3. The fixed constants in the descent do not contribute to the exponent. -/
theorem eThueMorseKappa_le_poly (d₁ d₂ : ℕ) :
    eThueMorseKappa d₁ d₂ ≤ degreeBoundConstant * (d₁ + 1) ^ 2 * (d₂ + 1) ^ 14 := by
  let x := d₁ + 1
  let y := d₂ + 1
  have hx : 1 ≤ x := Nat.succ_pos _
  have hy : 1 ≤ y := Nat.succ_pos _
  have h₁ : x ≤ x ^ 2 * y ^ 14 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : y ≤ x ^ 2 * y ^ 14 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold eThueMorseKappa
  rw [show ∀ a : ℕ, a + d₂ + 1 + d₁ = a + (y + d₁) by intros; unfold y; omega]
  calc
    _ ≤ 3 * y * ((1056 * (18 * (289 * 289 * 1025 + 1)) + 2) * 4737 * x ^ 2 * y ^ 12)
        * 2 * (4 * (16 * y)) + (x ^ 2 * y ^ 14 + x ^ 2 * y ^ 14) := by
      have hd : d₂ ≤ y := Nat.le_succ _
      have h := (Nat.le_succ d₁).trans h₁
      have h' : d₂ + 3 ≤ 3 * y := by unfold y; omega
      have ha := dyadicExponent_le d₁ d₂
      gcongr
    _ = _ := by unfold degreeBoundConstant x y; ring

end EffectiveEM
