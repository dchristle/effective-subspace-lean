module

public import EffectiveEM.Mahler.ThueMorse

@[expose] public section

namespace EffectiveEM

open Mahler

/-- Evaluation of an integer coefficient array in ascending powers of each variable. -/
noncomputable def bivariateEval {d₁ d₂ : ℕ} (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ)
    (x y : ℝ) : ℝ :=
  ∑ i, ∑ j, (c i j : ℝ) * x ^ (i : ℕ) * y ^ (j : ℕ)

/-- A polynomial lower bound, uniform in the radix and coefficient height. -/
def HasPolynomialMeasure (x : ℝ) (d₁ d₂ : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℕ, 1 ≤ κ ∧
    ∀ (B : ℕ), 2 ≤ B → ∀ (H : ℝ), 1 ≤ H →
      ∀ (c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ),
        (∃ i j, c i j ≠ 0) → (∀ i j, |(c i j : ℝ)| ≤ H) →
          (C * (B : ℝ) * H) ^ (-(κ : ℤ)) ≤
            |bivariateEval c x (tmSeries thueMorseBit (1 / (B : ℝ)))|

end EffectiveEM
