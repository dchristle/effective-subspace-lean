module

public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.Tactic.Ring

/-! # Integer Hermite rows at consecutive nodes -/

public section

namespace EffectiveEM.Hermite

open Polynomial

noncomputable section

/-- The monic polynomial with simple roots from zero through the degree bound. -/
@[expose] def nodeProduct (d : ℕ) : ℤ[X] := ∏ a : Fin (d+1), (X - C (a.val : ℤ))

/-- The product over all nodes except the distinguished one. -/
@[expose] def omitted {d : ℕ} (i : Fin (d+1)) : ℤ[X] :=
  ∏ a ∈ Finset.univ.erase i, (X - C (a.val : ℤ))

/-- For positive order, the multiplicity drops by one at the distinguished node. -/
@[expose] def rowPoly {d : ℕ} (n : ℕ) (i : Fin (d+1)) :=
  nodeProduct d ^ (n-1) * omitted i

/-- Sum of derivatives at a node, normalized by the common factorial. -/
@[expose] def entry {d : ℕ} (n : ℕ) (i j : Fin (d+1)) : ℤ :=
  (rowPoly n i).sumIDeriv.eval (j.val : ℤ) / (Nat.factorial (n-1) : ℤ)

private theorem evaluation {d n : ℕ} (hn : 0 < n) (i j : Fin (d+1)) :
    ∃ z : ℤ, (rowPoly n i).sumIDeriv.eval (j.val : ℤ) =
      (Nat.factorial (n-1) : ℤ) *
        (((omitted j) ^ (n-1) * omitted i).eval (j.val : ℤ) + n * z) := by
  have hprod : nodeProduct d = (X - C (j.val : ℤ)) * omitted j :=
    (Finset.mul_prod_erase _ (fun a : Fin (d+1) ↦ X - C (a.val : ℤ))
      (Finset.mem_univ j)).symm
  obtain ⟨g, -, hg⟩ := Polynomial.eval_sumIDeriv_of_pos (rowPoly n i) hn
  refine ⟨g.eval (j.val : ℤ), ?_⟩
  have hf : rowPoly n i = (X - C (j.val : ℤ)) ^ (n-1) *
      ((omitted j) ^ (n-1) * omitted i) := by
    rw [rowPoly, hprod, mul_pow, mul_assoc]
  have hfac : n.factorial = n * (n-1).factorial := by
    simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (n-1)
  rw [hg _ hf, hfac, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- The factorial division in each positive-order entry is exact. -/
theorem entry_spec {d n : ℕ} (hn : 0 < n) (i j : Fin (d+1)) :
    (rowPoly n i).sumIDeriv.eval (j.val : ℤ) =
      (Nat.factorial (n-1) : ℤ) * entry n i j := by
  obtain ⟨z, hz⟩ := evaluation hn i j
  unfold entry
  exact (Int.mul_ediv_cancel' ⟨_, hz⟩).symm

end
end EffectiveEM.Hermite
