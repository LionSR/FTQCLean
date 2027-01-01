# Block size close to the minimum check fraction

These new bounds use the [perfect-syndrome model](memory-direct-sum.md)
with $m\ge1$ block-rounds, local-stochastic rate $p$ and whole-run
risk $0<\epsilon<\min(1,mp)$. The memory must work for every law
and every Pauli labeling. The decoder may use the whole record.
Allow any positive payload $k$, with $n=k+r$ physical qubits and
$r$ independent checks. Put

$$L=\log(1/p),\qquad Z=\log(m/\epsilon),\qquad A=1+\log 3.$$

Logs are natural. All the asymptotic statements below allow the
risk, number of stages and assignment of stages to blocks to vary
arbitrarily as $p\downarrow0$.

## Fewer check bits

For the infimum $f_*$ of $r/n$ over reliable blocks, any $a<A$
and $b>2A$ work for all sufficiently small $p$ in

$$\frac{p(L+a)}{\log 2}\le f_* \le \frac{p(L+b)}{\log 2}.$$

This is `StabCode.Memory.fraction_band` in
[FT/Memory/BlockSize/RateBand.lean](../../FTQCLean/FT/Memory/BlockSize/RateBand.lean).
The [earlier finite band](memory-rate.md) has width $16p$. The
new asymptotic width can be chosen arbitrarily close to
$p\log_2(3e)\approx3.028p$, about **81% narrower**. The lower and
upper coefficients of $p$ after the leading $p\log_2(1/p)$ are
about 3.028 and 6.055. The exact second coefficient remains open.

## How many sites does that rate require?

Cap the check fraction at $p(L+c)/\log 2$ and let $N_*(c)$ be the
smallest feasible **integer** length. For fixed $c>2A$,

$$\frac{2}{(c-A)^2}\ \le\
 \liminf \frac{N_*(c)p}{L^2 Z}\ \le\
 \limsup \frac{N_*(c)p}{L^2 Z}\ \le\ \frac{2}{(c-2A)^2}.$$

[FT/Memory/BlockSize/Critical.lean](../../FTQCLean/FT/Memory/BlockSize/Critical.lean),
`Active.critical`, states the bounds using arbitrary strict
approximations to the endpoints, and includes an attainment proof.
Thus a fixed additive check allowance above the sufficient threshold
costs $\Theta(L^2 Z/p)$ physical qubits per block. For example, at
$c=10$ the multipliers are approximately 0.0320 and 0.0594.

If $c\to\infty$ and $c/L\to0$, `Active.critical_limit` gives the
equivalent

$$N_*(c)\sim \frac{2L^2 Z}{p c^2}.$$

In particular, spending another $p\sqrt{L}/\log 2$ of the physical
sites above the leading fraction reduces the scale to $2L Z/p$.
These are block granularity results. They do not hold the payload
fixed or count the gates needed for syndrome measurement.

## A finite construction

Choose a free margin $u>0$. Define

$$g=\frac{u^2}{2+u},\qquad
 B=2+(1+u)(L+2\log3)+g.$$

If $0<p$, $p(1+u)<1$ and $pB<\log 2$, use

$$n=\left\lceil\frac{Z+\log 2}{pg}\right\rceil,\qquad
 r_{\rm budget}=\left\lfloor\frac{np B}{\log 2}\right\rfloor.$$

`Tilt.plan_works` in [FT/Memory/CheckBudget/Tilt.lean](../../FTQCLean/FT/Memory/CheckBudget/Tilt.lean)
guarantees a reliable code with at least $n-r_{\rm budget}>0$
logical qubits. For $c>2A$ the choice $u=(c-2A)/(L+2\log3+1)$
ensures $B\le L+c$. The proof bounds the exact weight tail beyond
$\lfloor np(1+u)\rfloor$ and a tilted collision sum below the
cutoff, each by $\exp(-npg)$. Counting unordered pairs pays for
the downward rounding of the check budget. Existence uses averaging
and does not give a fast code search or decoder. The exact
[truncated sum](memory-rate.md) can be tighter at finite length.

## Why shorter blocks fail

* [FT/Memory/BlockSize/RatePressure.lean](../../FTQCLean/FT/Memory/BlockSize/RatePressure.lean)
  shows that $x=kp$ satisfies $x/L\to\infty$ in every family
  attaining the leading check rate. Otherwise the attack just
  above the mean would already demand more check bits. This makes
  rounding a layer by one cost $o(x)$ in log volume.
* [FT/Memory/BlockSize/Additive.lean](../../FTQCLean/FT/Memory/BlockSize/Additive.lean)
  retains all $3^t$ Pauli labels and the binomial entropy at
  $t=\lfloor x\rfloor$. This forces $r\log2\ge np(L+A-o(1))$.
* [FT/Memory/BlockSize/Crowding.lean](../../FTQCLean/FT/Memory/BlockSize/Crowding.lean) and
  [FT/Memory/BlockSize/Probe.lean](../../FTQCLean/FT/Memory/BlockSize/Probe.lean) use
  $t=\lceil x(1+d/L)\rceil$, with $d=c-A+\eta$ for any fixed
  $\eta>0$. Eventually the $3^t\binom kt$ words on free sites
  outnumber the syndromes by at least a factor of two. At least
  half the supports have a failing labeling. For $y=t/x$ the
  [sharp count estimate](../../FTQCLean/FT/Noise/TailBounds/CountEntropy.lean)
  forces
  $$2(1-py)(Z-\log(2y))\le x(y-1)^2.$$
  It loses no polynomial factor in $n$. This gives the lower
  constant even for $Z$ as small as $L+o(1)$.
* [FT/Memory/BlockSize/Offset.lean](../../FTQCLean/FT/Memory/BlockSize/Offset.lean) bounds
  the rounded plan. `Active.window` puts it together with the
  converse for a variable positive margin over $2A$.
