# Nearly all checks in a rate-optimal basis must be long

Consider a [reliable memory](memory-direct-sum.md) at $p\downarrow0$,
with $m\ge1$ stages and whole-run risk $\epsilon<\min(1,mp)$.
Let $k>0$ be the payload, $r$ the stabilizer rank, $n=k+r$ and
$W=\sum_j \operatorname{wt}(M_j)$ the number of check-qubit
incidences in **any** generating list. Put $L=\log(1/p)$.
Logarithms without a base are natural.

## Measurement cost of high rate

The following are lower bounds. The constants are not claimed optimal.

* Whenever $r/n\sim p\log_2(1/p)$, both
  $$\frac{pW}r\longrightarrow\infty,\qquad
  \frac{W}{n\log_2(1/p)}\longrightarrow\infty.$$
  Even a bound $C/p$ on the average row weight of a basis, with
  fixed $C$, would prevent attaining the leading rate.
* Suppose $r\log 2\le np(L+a)$ for a fixed $a$, as in the
  [additive regime](memory-critical.md). For every $0<c<3/8$ and
  $0<\delta<1$, eventually at least $\delta r$ measured checks
  each have weight at least $c\log L/p$. Thus a few very long
  checks cannot account for the whole cost. In particular
  $$\frac Wr\ \ge\ (3/8-o(1))\frac{\log L}{p},\qquad
  \frac Wn\ \ge\ (3/8-o(1))\log_2(1/p)\log L.$$

The second ratio counts incidences per physical qubit.
For a basis these bounds also apply to the average check weight
and the fraction of long rows. With redundant measurements the
count of long rows still scales with the **rank**, which may be
smaller than the total number of rows.

[FT/Memory/CheckBudget/Incidences.lean](../../FTQCLean/FT/Memory/CheckBudget/Incidences.lean)
gives `ReadoutCost.of_reliable`, `long_checks`, `log_log` and
`diverges` in `StabCode.Memory`. These results do not require a
specific extraction circuit. Counting incidences alone does not
bound the gate count of a design that shares partial parities.

## Finite tail inequality

Put $x=kp$. Suppose $0<p\le1/2$, $1\le L\le x$ and
$r\log2\le(1+g)xL$ with $1/L\le g\le1$. For every $b\ge0$,
the number of rows of weight at least $u$ satisfies

$$H(u)\ \ge\ r(1-4\sqrt{g}\,e^b)
\quad\text{when}\quad
0\le u\le\frac{(3-5p)b}{4p(1+b/x)}.$$

[HeavyChecks.lean](../../FTQCLean/Stabilizer/CheckCost/Incidence/HeavyChecks.lean)
retains the full moment bound underlying the
[sphere cost](sphere-cost.md). Restrict a basis to $k$ free sites
and put $t=\lfloor x\rfloor$. Each short row contributes at least
$(t/(t+b))^t\ge e^{-b}$ to that moment. The entropy loss, the
exceptional fraction of supports and the recurrence remainder
together cost at most $4\sqrt g$ per basis row.
[FT/Memory/CheckBudget/Rows.lean](../../FTQCLean/FT/Memory/CheckBudget/Rows.lean) gives
`Reliable.rowTest` and `RowTest.quantile`.

[FT/Memory/BlockSize/Density.lean](../../FTQCLean/FT/Memory/BlockSize/Density.lean) uses
$g=r\log 2/(xL)-1$. The additive converse implies $g\ge1/L$
eventually, and attaining the leading term implies $g\to0$ and
$x/L\to\infty$. Taking $b=\alpha\log(1/g)$ for any
$0<\alpha<1/2$ loses a vanishing fraction of the rank and gives
any coefficient below $3/8$ in front of $\log(1/g)/p$. Under a
fixed additive allowance, $\log(1/g)=\log L+O(1)$.
