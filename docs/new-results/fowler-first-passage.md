# Smaller certificates for surface-code memories

At an operation error probability of **0.001**, an eight-step memory
can be certified at **distance 129** for a million rounds and an output
error target of $2^{-40}$. The previous rate-dependent formula in the
library first meets that target at distance 2,693. For six steps the
corresponding change is from 339 to 65. These are minima **for the
specified bounds**. The true distances needed by the hardware could
be smaller.
The [all-decoder converse](fowler-converse.md) gives necessary
distances and identifies the optimal leading cost at low noise.

The new proofs concern the logical measurement in either chosen basis
of [Fowler, Fig. 2](https://arxiv.org/abs/1206.0800v2) and the no-reset
experiment of [Wang, Fowler and Hollenberg, Fig. 1](https://arxiv.org/abs/1009.3686).
They use the existing circuit-derived line rates, including boundaries,
and the verified Edmonds matching algorithm. The
[discrepancy in Fowler's edge rates](../paper-gaps/fowler_line_rates.tex)
still applies. No result uses the paper's assumed uniform rate.

## Hardware at fixed reliability

Write $d=m+1\ge 2$ for the distance and $T+1$ for the number of rounds.
The TV distance of the noisy decoded output from the ideal point mass is
at most

$$
10(T+2)d\,t^{-d}.
$$

Every table entry uses $T=999999$. For the eight-step circuit the
depolarizing strength is $p$ at every step. The six-step version uses
$h=0$ at the two Hadamard steps, as in `RefinedThreshold`. The table
counts $d^2+(d-1)^2$ data positions and $2d(d-1)$ ancillary positions
in one round. The full reset-circuit type has $d^2+(d-1)^2+2(T+1)d(d-1)$
qubit names. For example, distance 129 has 33,025 data positions,
66,049 positions per round and 33,024,033,025 names over all rounds.
These counts leave physical scheduling and ancilla reuse open.

| Schedule and decoder | $p$ | Base $t$ | Distance | Positions per round |
| --- | ---: | ---: | ---: | ---: |
| Eight steps, earlier rate-dependent estimate | 0.001 | See below | 2,693 | 28,998,225 |
| Eight steps, costs 12–17 | 0.001 | 1.46 | 129 | 66,049 |
| Eight steps, costs 3–4 | 0.001 | 1.414 | 141 | 78,961 |
| Six steps, earlier rate-dependent estimate | 0.001 | See below | 339 | 458,329 |
| Six steps, costs 12–16 | 0.001 | 2.11 | 65 | 16,641 |
| Six steps, costs 3–4 | 0.001 | 2.11 | 65 | 16,641 |
| Six steps, ordinary blossom | 0.001 | 1.84 | 80 | 25,281 |
| Eight steps, costs 12–17 | 0.0002 | 4 | 35 | 4,761 |
| Six steps, costs 12–16 | 0.0002 | 4.7 | 31 | 3,721 |
| Eight steps, ordinary blossom, prefactor 4 | 0.0001 | 8 | 23 | 2,025 |
| Eight steps, ordinary blossom, prefactor 4 | 0.00001 | 32 | 14 | 729 |

The earlier benchmarks use $5(T+2)d\rho^d/(1-\rho)$ with
$\rho=\sqrt{960p}$ and $\sqrt{740p}$ respectively. The ratios of
one-round positions are about **439** and **27.5**. Those earlier
rate-dependent estimates allow tuning the weights to $p$. For a
same-decoder comparison the previous uniform bounds use $\rho=0.9991$
and $0.999$, giving distances 68,072 and 61,048. The table uses the
more competitive rate-dependent benchmarks.

[Comparison](../../tests/FowlerComparison.lean) proves the old minima
by bracketing each square root with rationals.
[Sizing](../../tests/FowlerSizing.lean) and
[small decoders](../../tests/FowlerSmall.lean) prove the new integer
checks and apply them to the physical output distributions. The
no-reset model at $p=0.001$ needs distance 57 under `standardRates`
or 84 with arbitrary projection/report splits and noisy preparations.

## Sufficient rates, with endpoints

The following are new lower bounds on the thresholds. They are below
the numerical estimates of order $10^{-2}$. A row applies to both
logical bases separately, with one logical measurement per experiment.
The proofs concern the models in the library. They do not give joint
quantum-channel error, a wall-clock decoder speedup, or a threshold
against general coherent or correlated hardware noise.

| Circuit | Previous | Same decoder | Smaller integer decoder |
| --- | ---: | ---: | ---: |
| Eight steps | 1/960 | 0.001082 | 0.001068 |
| Six steps | 1/740 | 0.00141 | 0.00137 |
| No reset, ideal preparation | 0.00166 | 0.00173 | 0.00168 |
| No reset, common rate including preparation | 0.0015 | 0.001589 | 0.00155 |
| No reset, balanced | 0.0017 | 0.00178 | 0.00175 |
| No reset, ion-trap ratios | 0.00216 | 0.00228 | 0.00229 |
| No reset, arbitrary wrong-report split | 0.0011 | 0.00117 | 0.00115 |

In `standardRates`, the gate, idle and projection rates are $p$ and
preparation is ideal. The common-rate model includes preparation at
$p$. In the balanced model, the idle rate is $4p/5$ and both projection
and preparation rates are $8p/15$. The ion-trap ratios are $p/1000$
and $p/100$ respectively. These four models have no wrong reports.
The final row bounds each of gate, idle, preparation and total
measurement error by the stated rate. It applies to every admissible
set of report locations and any split between projection and report
error. The new points do not replace the continuous region
`OpRates.InRegion`.

In the reset experiment, ordinary unit-weight blossom now reaches
0.0009 and 0.00124 respectively, up from $5/11616$ and $15/25168$.
The integer alternatives in the last column use costs 3 and 4 with
reset or 4 and 5 without reset. At fixed patch and duration, the number
of subdivided edges and the number of *added* internal vertices are
each at most the following fractions of the previous integer decoder's
counts.

| Previous integer decoder | Fraction |
| --- | ---: |
| Eight-step | 4/15 |
| Six-step | 2/7 |
| Repeated with ideal preparation | 5/12 |
| Repeated region, including balanced and ion-trap | 1/12 |
| Repeated with misreports | 5/14 |

[SubdivisionSize](../../FTQCLean/FT/Surface/FowlerCircuit/SubdivisionSize.lean)
proves these inequalities for the actual `SubEdge` and `SubVert` types.
For example, at 0.001 with six steps, switching from costs 12–16 to
3–4 preserves the distance 65 certificate and uses at most two sevenths
of the edges in the subdivided graph.

## How the scaling changes

A failure gives a simple path stopping on its first visit to the
opposite boundary. For each signed step, multiply the usual
$r/y+y$ by $t^{\Delta X}$, where $X$ is displacement across the patch.
The product gains at least $t^d$. A potential on the tree of simple
paths bounds the sum over first hits directly. This removes the
geometric-series factor $1/(1-\rho)$.

The potential accounts for two forbidden moves after each extension,
the immediate reversal and the return closing a triangle. An adjustment
depending on the incoming direction allocates more of the available
mass to moves that exclude more continuations. The proof checks
interior vertices, each closed side, and both open ends. All local
tests have just fourteen signed directions. Rational estimates are
candidates only. Lean checks the inequalities by kernel reduction.
Changing the auxiliary base $\alpha$ in $y=\alpha^n$ scales all costs
by the same positive number and leaves the integer decoder unchanged.

There are also continuous bounds on the original unit-weight graph.
Put $r=1088p+384h$ with $h=p$ or $0$. For $0<r\le1$ the prefactor
can be reduced to four with

$$
t=1+\sqrt{2(1/r-1)}.
$$

The relative gap $x=1/r-1$ thus yields $\log t$ of order $\sqrt x$
near the sufficient cutoff. This is a separate analytic region with
a smaller cutoff than the unit-weight endpoint tests. At low noise
let $u=\sqrt{(272p+80h)/5}$. For $0<p$, $0\le h\le p$ and $u\le1/6$,
another bound is $4(T+2)d [u/(1-3u)]^d$. Each fixed distance therefore
retains suppression at least of order $p^{d/2}$ as noise falls.

For the prefactor-ten test, set $C=10(T+2)2^k$, $g=\log t$ and
$M=\max(1,\log C-\log g)$. The minimum certified distance satisfies

$$
\max(2g,M+\log M)\le dg\le
\max(2g,M+\log M+\log 2+g).
$$

This includes the logarithmic correction to the leading distance and
controls the quadratic position count. For $t=a/b>1$ the exact test is
$C d b^d\le a^d$. After the first pass all larger distances pass, so
two adjacent integer comparisons prove minimality. The earlier
rate-dependent bounds become singular at $1/960$ and $1/740$. At
those rates the new tests still give $t=1.30$ and $1.31$.

## Lean entry points

- [FirstPassage](../../FTQCLean/FT/Decoding/Matching/FirstPassage.lean) and
  [TrianglePotential](../../FTQCLean/FT/Decoding/Matching/TrianglePotential.lean)
  prove the generic path bounds.
- [ResetThreshold](../../FTQCLean/FT/Surface/FowlerCircuit/ResetThreshold.lean),
  [RepeatedFirstPassage](../../FTQCLean/FT/Surface/FowlerCircuit/Repeated/FirstPassage.lean)
  and [SmallThreshold](../../FTQCLean/FT/Surface/FowlerCircuit/SmallThreshold.lean)
  state the output-law results. The corresponding operating-point
  files contain the rational tests.
- [UnitScaling](../../FTQCLean/FT/Surface/FowlerCircuit/UnitScaling.lean)
  contains `unit_tvDist_sqrt_gap`, `unit_tvDist_low_sqrt` and
  `unit_tvDist_of_bits`.
- [PassageSizing](../../FTQCLean/FT/Surface/FowlerCircuit/PassageSizing.lean)
  contains `FowlerCircuit.Sizing.distance`, `distance_eq`,
  `distance_bounds` and `positions_le`.
  [CircuitSizing](../../FTQCLean/FT/Surface/FowlerCircuit/CircuitSizing.lean)
  applies the integer test directly to the memory laws.
