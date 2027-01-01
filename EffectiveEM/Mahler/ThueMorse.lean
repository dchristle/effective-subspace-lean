module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Thue–Morse sequence and its generating series -/

public section

namespace EffectiveEM.Mahler

/-- Recursion and bounds for a `{0, 1}` Thue–Morse parity sequence `(t_n)_{n ≥ 0}`. -/
structure IsThueMorseSeq (t : ℕ → ℤ) : Prop where
  zero : t 0 = 0
  even : ∀ n : ℕ, t (2 * n) = t n
  odd : ∀ n : ℕ, t (2 * n + 1) = 1 - t n
  bounded : ∀ n : ℕ, 0 ≤ t n ∧ t n ≤ 1

/-- Generating series `T(x) = ∑_{n ≥ 0} t_n x^n` of a Thue–Morse sequence. -/
@[expose] noncomputable def tmSeries (t : ℕ → ℤ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (t n : ℝ) * x ^ n

lemma summable_tmTerm {t : ℕ → ℤ} (ht : IsThueMorseSeq t) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (t n : ℝ) * x ^ n) := by
  have hgeom : Summable (fun n : ℕ ↦ |x| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg x) hx
  refine Summable.of_norm_bounded hgeom (fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hb := ht.bounded n
  have htabs : |(t n : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast (by linarith [hb.1] : (-1 : ℤ) ≤ t n),
           by exact_mod_cast hb.2⟩
  simpa using mul_le_mul_of_nonneg_right htabs (pow_nonneg (abs_nonneg x) n)

/-- Parity of the sum of the binary digits, starting with the bit at index zero. -/
def thueMorseBit : ℕ → ℤ
  | 0 => 0
  | n+1 => if (n+1) % 2 = 0 then thueMorseBit ((n+1)/2) else 1 - thueMorseBit ((n+1)/2)

theorem thueMorseBit_spec : IsThueMorseSeq thueMorseBit where
  zero := by rw [thueMorseBit]
  even n := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [show 2 * (n+1) = (2*n+1)+1 by omega, thueMorseBit, ite_eq_left (by omega),
        show (2*n+1+1)/2 = n+1 by omega]
  odd n := by
    rw [thueMorseBit, ite_eq_right (by omega), show (2*n+1)/2 = n by omega]
  bounded n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [thueMorseBit]; norm_num
      | succ n =>
        have := ih ((n+1)/2) (by omega)
        rw [thueMorseBit]
        split <;> omega

end EffectiveEM.Mahler
