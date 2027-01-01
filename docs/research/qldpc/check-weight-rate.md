# What does one more Pauli label buy?

Let a binary stabilizer code on $n$ qubits encode $k$ qubits. Suppose it has a
generating family of Pauli checks of weight at most $w\ge4$. Write $c$ for the
number of sites where **all three** of $X,Y,Z$ occur in that family. The count
is invariant under independent permutations of the axes at each site. A CSS
presentation has $c=0$. So do some presentations with both $X$ and $Z$ in a
single row. Counting $Y$ letters alone would miss this distinction.

The family may be redundant. No bound on checks per qubit or nondegeneracy
assumption is needed. In particular the distance test only requires every
undetectable Pauli of weight less than $d$ to be a stabilizer up to phase.

## Three ceilings

Set $R=\limsup k/n$ and $\delta=\limsup c/n$ along the same sequence. Both
limits here are upper limits. For fixed $w$ the following are proved.

* If $d\to\infty$, then $R\le (w-4+\delta)/w$.
  See [limsup_growing](../../../FTQCLean/Stabilizer/LDPC/GrowingRate.lean).
* If $d/\log(n+2)\to\infty$, then

  $$
  R\le\min\left\{
  \frac{(w-3)(2w-3)}{2w^2+w+4},
  \frac{(w-4)(w-2)+(w-1)\delta}{w^2+2}
  \right\}.
  $$

  See [limsup_general and limsup_labels](../../../FTQCLean/Stabilizer/LDPC/Asymptotic.lean).

For example, at $w=4$ a positive rate at growing distance requires
$\delta\ge4R$. At superlogarithmic distance it requires $\delta\ge6R$ and
$R\le1/8$. A vanishing density of three-label sites costs nothing in either limit.

| Maximum weight | General, superlogarithmic | Two labels, superlogarithmic | Two labels, growing |
| --- | ---: | ---: | ---: |
| 4 | $1/8$ | $0$ | $0$ |
| 5 | $14/59$ | $1/9$ | $1/5$ |
| 6 | $27/82$ | $4/19$ | $1/3$ |

The [CSS matrix corollaries](../../../FTQCLean/Stabilizer/LDPC/CSSRate.lean)
recover the asymptotic expressions announced as Corollary 2 and Theorem 5 in
[G. Mergen's manuscript preview, pp. 4–5](https://www.gokhanmergen.com/agentic-information-theory/papers/css-qldpc-gv-tradeoff.pdf).
The first superlogarithmic ceiling above is strictly smaller than the general
stabilizer expression $(w-3)/(w+2)$ announced there as Theorem 6. The comparison
is itself proved as `generalCeiling_lt_mergen`. The preview omits the
full proofs. This is a comparison of statements, with no priority claim.
The general $1-3/w$ bound at $d\ge4$ is already in
[Wei et al., Theorem 4](https://arxiv.org/pdf/2601.19848).

## How the counts work

Choose a basis from the original list. This preserves row weight and cannot add
a three-label site. Write $r=n-k$ for its size. At each site, the three nonzero
local errors have syndromes of weights $d_i-f_{i,a}$ where $d_i$ counts the
incident rows and $f_{i,a}$ counts occurrences of letter $a$. A unit syndrome
flips exactly one row. A short direction flips at most two.

1. **Shorten while accounting for distance.** Remove an affordable site with
   a zero-syndrome direction using its stabilizer. For unit syndromes choose
   distinct rows and sites in parallel. An error on the remaining sites can
   be lifted by correcting each removed syndrome bit at its chosen site.
   Charge that site's cost to the other sites in its row. One round multiplies
   total cost by at most $w-1$. The site and row counts decrease equally, and
   the three-label count cannot increase. See
   [Shortening](../../../FTQCLean/Stabilizer/LDPC/Shortening.lean) and
   [Cost](../../../FTQCLean/Stabilizer/LDPC/Cost.lean).
2. **Growing distance.** Away from exceptions a two-label site needs at least
   four incidences and any full site needs three. A round removes at least one
   site per $w$ unit-syndrome sites. The deficit $4n-wr-c$ increases by at least
   $w-4$ per deletion. Sum this progress over rounds, charging expensive sites
   by total cost divided by the available distance budget. See
   [deficit_bound](../../../FTQCLean/Stabilizer/LDPC/Growing.lean).
3. **Superlogarithmic distance.** Let $L$ be the sum of the dimensions of the
   short directions at the remaining sites. Choose a basis of these directions
   and take its sitewise symplectic orthogonal complement. Separately quotient
   each side by its intersection with the check space and retain only the rows
   needed to test its syndromes. Write $J$ for the number of rows retained on the
   second side and $N$ for its remaining dimension. On the first side, columns
   of weight at most two form a graph whose short cycles are excluded by the
   distance test. The [Moore count](../../../FTQCLean/Classical/LDPC/SparseColumns.lean)
   and [orthogonal rank identities](../../../FTQCLean/Stabilizer/LDPC/Split.lean)
   give $L+J\le2r$ and $2n+J\le N+2r$, up to the controlled error terms.
4. **Use the second side.** Its short-error test is injective at zero. It may
   have zero, one or two allowed directions per site. Retain the orthogonal
   information even when a site has only one direction. With $b=0$ or $1$ and
   $A=5+b$, the [local count](../../../FTQCLean/Stabilizer/LDPC/LocalCount.lean)
   and [mixed count](../../../FTQCLean/Stabilizer/LDPC/Mixed.lean) give

   $$
   An\le wr+L+bc,\qquad AN\le2(w+1)J+2bc
   $$

   to leading order. Thus $An+J\le(w+2)r+bc$ while
   $2A(n-r)\le(2w+2-A)J+2bc$. Eliminating the **same** $J$ yields the two
   ceilings. [BinaryRate](../../../FTQCLean/Stabilizer/LDPC/BinaryRate.lean)
   keeps all finite errors and pays for discarded sites. The underlying
   symplectic-array inequality only assumes the short-error test. It does
   not use commutation of the rows.

## Finite statements and limits of the result

For $(w-1)^t<d$, put $A=2w$, $a=w-4$ and
$P_t=\sum_{j=0}^{t-1}A^j(A+a)^{t-1-j}$. The theorem `growing_bound` gives

$$
A P_t\big(wk-(w-4)n-c\big)\le A^t(Ar+2n).
$$

At $w=4$ this gives $(4t+8)k\le tc+10n$ whenever $3^t<d$. Compare
[Hsieh, Li and Lin, Theorem 7.2 and Appendix A](https://arxiv.org/pdf/2510.09601)
for a CSS estimate involving the maximum qubit degree. For $w>4$ the ratio
$P_t/A^t$ grows geometrically. The exact inequality and the identity
$aP_t+A^t=(A+a)^t$ are checked in Lean.

For the superlogarithmic bounds let $q\ge1$ be an integer, $b\in\{0,1\}$,
$D=2w-3-b$, $B=(w+2)D+2(5+b)$ and
$E=20+(1+b)D+(5+b)(D+2)+4(w+2)$. Then
[logical_label_bound](../../../FTQCLean/Stabilizer/LDPC/LabelBound.lean) proves

$$
q B k \le (qD(w-3-b)+E)n+qb(D+2)c
$$

if $d>C(\lfloor\log_2(n+1)\rfloor+1)$. Here $C=(2q+1)q^2
w^{\lfloor\log_2 q\rfloor+1}(w-1)^s$. With
$u=\lfloor(w-3-b)/(1+b)\rfloor$, use
$s=\lceil w/u\rceil(\lfloor\log_2(uq+1)\rfloor+1)$ for $u>0$ and $s=wq$
otherwise. These cutoffs can be large. The [earlier single-stage bound](../../../FTQCLean/Stabilizer/LDPC/Distance.lean)
uses a smaller cutoff and also covers weight three.

The results give necessary conditions. They establish neither a family achieving
the general ceiling nor an exclusion of positive-rate general weight-four codes
at growing distance. They make no assumptions about geometry, scheduling or
circuit faults and do not imply a physical threshold for an atom array.
