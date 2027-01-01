# Computable constants and uniform measures

Import `EffectiveEM` and open the `EffectiveEM` namespace. The [theorem map](THEOREM-MAP.md) indexes the intermediate results by manuscript section.

## Theorem 1 and Corollary 1

For $B\ge 2$ an integer and $H\ge 1$ real, let $P$ have integer coefficients $c_{ij}$ indexed by $0\le i\le d_1$, $0\le j\le d_2$. At least one coefficient must be nonzero and every $|c_{ij}|$ must be at most $H$. The two results give

$$
|P(x,T_B)|\ge (CBH)^{-\kappa}.
$$

| Input $x$ | Coefficient $C$ | Exponent $\kappa$ | Theorem |
| --- | --- | --- | --- |
| $e$ | `eThueMorseC d₁ d₂` | `eThueMorseKappa d₁ d₂` | `effective_polynomial_measure_e_thueMorse_explicit` |
| $e^r$, $0\ne r\in\mathbb Q$ | `expRatThueMorseC r d₁ d₂` | `expRatThueMorseKappa r d₁ d₂` | `effective_polynomial_measure_exp_rat_thueMorse_explicit` |

All four functions return natural numbers and depend on no axioms. Their lower bounds are `one_le_eThueMorseC`, `one_le_eThueMorseKappa`, `one_le_expRatThueMorseC` and `one_le_expRatThueMorseKappa`. The original `effective_polynomial_measure_e_thueMorse` and `effective_polynomial_measure_exp_rat_thueMorse` follow by supplying these witnesses.

```lean
import EffectiveEM
open EffectiveEM

#eval eThueMorseKappa 2 1  -- 8128537106671469572
#eval degreeBoundConstant  -- 2959992348186919682
#check effective_polynomial_measure_e_thueMorse_explicit 2 1
#check effective_polynomial_measure_exp_rat_thueMorse_explicit (-1 / 2) (by norm_num) 2 1
```

## Remark 5.3

`eThueMorseKappa_le_poly` proves

$$
\kappa(d_1,d_2)\le 2959992348186919682\,(d_1+1)^2(d_2+1)^{14}.
$$

The [degree calculation](EffectiveEM/Main/DegreeBound.lean) uses one upper bound for every free-block pattern. With $l=d_1$, $d=d_2$, put $D=16d$, $n=(D+1)^2$ and $\ell=4dD^2l$. The implemented formula is

$$
\begin{aligned}
L &= 18(n^2(\ell+1)+1),\\
a &= D(4dD+l+2),\qquad e_D=18D^2+8D,\\
A &= (aL+2)(e_D+1),\\
\kappa &= 8D(d+3)A+d+1+l.
\end{aligned}
$$

The factor $d+3$ covers the affine change of variable. At $d=0$ the formula gives $l+1$, the Hermite exponent. Monotonicity covers every smaller actual second degree. The proof uses $a\le1056(l+1)(d+1)^3$, $L\le18(289^2\cdot1025+1)(l+1)(d+1)^7$ and $e_D+1\le4737(d+1)^2$.

## Computing the coefficient

The [assembly proof](EffectiveEM/Main/MainTheorem.lean) starts with `Hermite.expCost d₁ 1 1` and takes the maximum with each positive-degree `affineCost`. The result is computable, but its size makes direct evaluation impractical even at small positive degrees.

- The [Mahler auxiliary](EffectiveEM/Mahler/BoundedAuxiliary.lean) uses Kronecker substitution for factor heights. [Reciprocal specialization](EffectiveEM/Mahler/MahlerAuxiliarySpecialization.lean) rules out a zero when the denominator exceeds the absolute leading coefficient.
- The [polynomial lift](EffectiveEM/Subspace/IntegerBounds.lean) bounds the height and threshold from integer data. The [descent](EffectiveEM/Descent/BoundedDescent.lean) iterates a bound for the generators through at most $\binom{m+L}{L}$ steps, where $m=n^2(\ell+1)+1$. This iteration affects only $C$.
- The [rational transfer](EffectiveEM/Main/RationalExponent.lean) bounds the Sylvester determinant and handles negative powers by reversing the first variable. For $|r|=a/b$ in lowest terms and $s=b+d_1$, it uses the measure at degrees $(sa,sd_2)$. Its exponent is $(s+1)\kappa(sa,sd_2)+b$.
