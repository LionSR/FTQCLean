# Local codes at a small rate margin

Let $E\ge1$ be an integer, $n\ge64E$ and $n/E\le k_A,k_B\le n-n/E$. Put $a=\lceil\log_2(48E)\rceil$ and $D=24Ea$. The theorem `LinearCode.SparseScale.exists_robust` in [LogLinearRobust.lean](../../FTQCLean/Classical/TensorCodes/LogLinearRobust.lean) produces binary codes of length $n$ with **exactly** those two dimensions. Both codes and both duals have relative distance at least $\delta$. The code pair and the dual pair have product expansion at least $\rho$.

| Guarantee | `exists_linear_robust_of_le` | `SparseScale.exists_robust` |
| --- | ---: | ---: |
| Relative distance $\delta$ | $1/(1024E^2)$ | $1/D$ |
| Product expansion $\rho$ | $1/(2^{22}E^4)$ | $3/(8D^2)$ |
| $\delta$ at $E=4$ | $1/16384$ | $1/768$ |
| $\rho$ at $E=4$ | $1/1073741824$ | $1/1572864$ |

[RobustRate.lean](../../FTQCLean/Classical/TensorCodes/RobustRate.lean) verifies the numerical gains and the limits $\delta E\log_2 E\to1/24$, $\rho(E\log_2 E)^2\to1/1536$. These are guarantees supplied by the proof. Optimality is open.

Product expansion means that every array $x$ in the sum of the column and row codes can be written as $c+r$ with $c$ in the column code, $r$ in the row code and

$$\rho n\big(\text{nonzero columns of }c+\text{nonzero rows of }r\big)\ \le\ |x|.$$

This controls the cost of turning a local error into a list of faulty lines. At $E=4$, the coefficient of $|x|/n$ in that upper bound falls by a factor of $2048/3$. This does not specify decoder running time or a physical error threshold.

## Why the rate dependence changes

The counting proof of `RandomLinearRobust` uses a Hamming-ball estimate on sparse words and a second one on light arrays. [SparseBallScale.lean](../../FTQCLean/Classical/SparseBallScale.lean) proves

$$6M\le2^a,\quad 3Mad\le2n\quad\Longrightarrow\quad V_2(n,d)^M\le2^n.$$

Apply the binary weight generating function at $2^{-a}$ and use $(1+2^{-a})^{3M}\le2$. This replaces the earlier sufficient condition $8M^2d\le n$ by an order-$M\log M$ cost per unit of radius. The radius here counts words in the union bound.

Take $b=\lfloor n/D\rfloor$. Use $M=8E$ and $a$ bits for sparse words of weight at most $2b$, followed by $M=64E^2$ and $2a$ bits for arrays of weight at most $b(b+1)$. The rank and genericity counts of the existing proof then give a success fraction at least $3/4$ for the matrix pairs. The distance follows from the sparse-genericity lemma. For expansion, the estimate $3(b+1)^2\le4(b(b+1)+1)$ accounts for rounding.

The probabilistic method follows Kalachev and Panteleev, [Theorem 1](https://arxiv.org/abs/2206.09973). The interpretation as robustness is that of Dinur, Hsieh, Lin and Vidick, [`def:robust`](https://arxiv.org/abs/2206.07750). The new estimates strengthen the constants and rate dependence of this library's proof.
