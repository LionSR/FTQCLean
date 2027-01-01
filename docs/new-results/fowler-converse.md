# How small can a reset memory be?

The six- and eight-step versions of the reset memory of
[Fowler, Fig. 2](https://arxiv.org/abs/1206.0800v2) have the same
optimal leading cost at low noise. **Ordinary blossom attains it.**
We prove a lower bound for every syndrome decoder and a matching
power law for the physical output distribution. These are new results,
with no use of the uniform edge rate assumed in the paper.

## What is optimized

Take $D=T+1$ rounds, patch distance $d=m+1\ge1$ and target error
$2^{-k}$ for the logical measurement in **either chosen basis**. Faults
in different operations are independent, with mutually exclusive Pauli
outcomes within each operation. The depolarizing strength is $p$ except
at the two Hadamard steps, where it is $h$. The cases $h=p$ and $h=0$
are the eight- and six-step schedules, respectively.

`FowlerCircuit.Sizing.Attainable` asks whether some decoder in the
model meets the bound on total variation distance from the ideal
point mass. `optimalDistance` minimizes over **all** these decoders
and all positive distances, with value zero if none work. The bounds
below prove existence. Each distance uses $(2d-1)^2$ positions in
one round, including both data and ancillas. This is a count in the
circuit model, without a hardware claim about reuse.

## A finite comparison

These examples have $D=10^6$, $k=40$. The lower endpoint applies to
any syndrome decoder. The upper endpoint comes with a decoder.

| Schedule | $p$ | Distance interval | Positions per round | Decoder for upper endpoint |
| --- | ---: | ---: | ---: | --- |
| Eight steps | $10^{-3}$ | 15–129 | 841–66,049 | Integer-weight blossom |
| Six steps | $10^{-3}$ | 15–65 | 841–16,641 | Integer-weight blossom |
| Eight steps | $10^{-5}$ | 9–13 | 289–625 | Ordinary blossom |
| Any $0\le h\le p$ | $10^{-9}$ | **5** | **81** | Ordinary blossom |
| Any $0\le h\le p$ | $2^{-42}\le p\le 2^{-41}$ | **3** | **25** | Ordinary blossom |

[Tests of the converse](../../tests/FowlerConverse.lean) use integer
arithmetic for impossibility and the physical output-law theorems for
achievability. See the [first-passage note](fowler-first-passage.md)
and [sizing tests](../../tests/FowlerSizing.lean) for the first two
upper endpoints. The low rates illustrate the discrete transitions.
They are mathematical examples and make no claim about present devices.

## The power of the physical error rate

Let $j=\lceil d/2\rceil$ and $u=D(4p/3)^j$. The following two results
give the same exponent at **every** positive distance.

* `FowlerCircuit.tvDist_power_lower` gives $u/(1+2u)$ as a lower
  bound for every decoder when $0\le p\le1/2$ and $0\le h\le1$.
* `FowlerCircuit.unit_tvDist_power` gives $D(2048p)^j$ as an upper
  bound with ordinary blossom when $0\le h\le p\le 2^{-14}$.

The factor 2048 makes the sizing rule simple. At $d\ge2$ one
can instead use `unit_tvDist_interpolate`. For $0\le h\le p\le P\le1$,
$P>0$, $t\ge3$ and $352P(t+3)^2\le5$, it gives

$$
\Pr[\mathrm{failure}]\le 4(D+1)d\, t^{-d} (p/P)^j .
$$

The exponent is integral because a unit-cost matching witness of
length at least $d$ uses at least $j$ distinct faulty links. The
proof factors out $(p/P)^j$ from each term **before** summing the
first-passage estimate. The upper bound holds even when unrelated
faults occur. At distance one we instead count the eight operations
per round and prove that the unit decoder succeeds on the empty path.

For the lower bound, consider every row of data operations at step
indices 0 and 7 modulo eight, and also 1 and 6 when $h=p$. Each
induces a logical crossing in the actual matching graph. A binary
choice at each site has effective flip rate between $q=2p/3$ and
$1/2$. In a single row, the two complementary choices in each of
$\binom{d-1}{\lfloor d/2\rfloor}$ pairs have identical syndrome
and opposite logical bit. At most one can be decoded correctly.
Averaging over one row contracts the distinguishing advantage by
a factor at most $1-z$, where

$$
z=2\binom{d-1}{\lfloor d/2\rfloor}q^j(1-q)^{d-j}.
$$

The rows use disjoint operation sites. Averaging preserves the
opposition property for all remaining rows. Consequently, the
failure probability is at least $(1-(1-z)^n)/2$ with $n=2Dd$ or
$n=4Dd$ for eight steps. The proof integrates over all other
operations. For a target $2^{-k}$, $k\ge1$, this implies

$$
n\binom{d-1}{\lfloor d/2\rfloor}q^j(1-q)^{d-j}(2^k-2)\le1 .
$$

`MatchingGraph.Necessary` clears the denominators, avoiding a power
with exponent $n$ in the test. The simpler lower bound in terms of
$u$ uses $2^{d-1}\le d\binom{d-1}{\lfloor d/2\rfloor}$.

## Rounding and scaling

Write $A=D2^k$ with $k\ge2$. Under $0\le h\le p\le2^{-14}$, every
attainable patch satisfies $A p^j\le 2$ and ordinary blossom works if
$A(2048p)^j\le1$. Thus if $A p^i>2$ and $A(2048p)^{i+1}\le1$, the
optimal distance is **exactly** $2i+1$. In particular, as $p\to0$,
if $A p^i\to\infty$ and $A p^{i+1}\to0$, the optimum eventually
stays at $2i+1$, using $(4i+1)^2$ positions. This includes $i=0$.

The integer rule `optimalDistance_odd_bounds` uses
$B=\lceil\log_2 A\rceil$. For integer $a\ge3$ and
$2^{-(a+12)}\le p\le2^{-(a+11)}$, it gives

$$
2\left\lceil\frac{B-1}{a+12}\right\rceil-1
\ \le\ d_{\rm opt}\ \le\
2\left\lceil\frac{B}{a}\right\rceil-1 .
$$

For large patches `optimal_and_unit_scaling` proves the sharp leading
constants. Put $r=\log_2(1/p)$ and $N=k+\lfloor\log_2 D\rfloor$.
If $p\to0$ through positive rates, $0\le h\le p$ and $r/N\to0$,
then for both the optimum and the explicit ordinary blossom patch
`unitDistance`,

$$
\frac{r d}{N}\longrightarrow 2,
\qquad
\left(\frac rN\right)^2(2d-1)^2\longrightarrow 16 .
$$

Here `unitDistance` uses the direct exponential bound with a
logarithmic correction for the patch width. No assertion of sharp
constants at fixed nonzero $p$ is made. These proofs do not apply
to an arbitrary circuit, a no-reset schedule, correlated operation
faults, or a full logical channel in place of one chosen experiment.

## Proofs

- [IndependentAmbiguity](../../FTQCLean/FT/Noise/Risk/IndependentAmbiguity.lean)
  and [ExclusiveConverse](../../FTQCLean/FT/Counting/Peierls/ExclusiveConverse.lean)
  prove the averaging and matching-graph results.
- [CircuitConverse](../../FTQCLean/FT/Surface/FowlerCircuit/CircuitConverse.lean)
  and [CrossingResources](../../FTQCLean/FT/Counting/Peierls/CrossingResources.lean)
  give the circuit lower bounds and integer tests.
- [Interpolation](../../FTQCLean/FT/Surface/FowlerCircuit/Interpolation.lean)
  and [PowerLaw](../../FTQCLean/FT/Surface/FowlerCircuit/PowerLaw.lean)
  prove the power laws.
- [OptimalDistance](../../FTQCLean/FT/Surface/FowlerCircuit/OptimalDistance.lean),
  [OddDistance](../../FTQCLean/FT/Surface/FowlerCircuit/OddDistance.lean)
  and [SharpScaling](../../FTQCLean/FT/Surface/FowlerCircuit/SharpScaling.lean)
  give the sizing rules and limits.
