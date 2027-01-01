# Spending a vanishing redundancy fraction to obtain linear gate count

At a [near-minimum check count](direct-scaling.md), reading a
one-error stabilizer directly needs about $(3/4)n\log_2 n$
two-qubit gates. What happens if we give up a little payload?

Here is a different regime. Write $b=2^e$ and $n=b^4$. Allow
$6b$ checks and request at least $n-6b$ logical qubits. This
redundancy fraction $6n^{-3/4}$ still tends to zero. Each site
needs only **six** data gates. Take $d=2^p$ with $3\le p\le e-2$.

| Quantity | Result |
|---|---|
| Controls $A$ | $6n/d$ |
| Minimum two-qubit depth at that budget | **Exactly** $3e-p+d$ |
| Achieved two-qubit gate count | $6n+A-6b$ |
| Data gates required at any depth | At least $6n-E$ |
| Controls required at this deadline | At least $A-\lfloor E/(d-1)\rfloor$ |
| Gates required at this deadline | At least $6n+A-6b-E-\lfloor E/(d-1)\rfloor$ |

Here $E=18b^3+9b^2+43b+2$. The relative gaps for both gates and
controls vanish uniformly over the stated range of $d$.
The control gap divided by $A$ is at most $Ed/(6n(d-1))$.
With $p=3$, the optimum is $(3/4)\log_2 n+5$ layers at
$3n/4$ controls. With $p=e-2$, we can reduce that width to
$24n^{3/4}$ and the gate count to $6n+O(n^{3/4})$ at optimal
depth $n^{1/4}/4+(\log_2 n)/2+2$.

These are new results in [FT/Readout/Latin/Powers.lean](../../FTQCLean/FT/Readout/Latin/Powers.lean),
especially `PauliReadout.Latin.six_frontier`. The optima are over
**all** codes of the given length, payload and distance at least
three in the [direct model](direct-scaling.md), including redundant
measurements and arbitrary interleaving in the converse. Connectivity
is unrestricted and extraction is ideal. The bounds do not extend
to arbitrary joint circuits or to faults in the extraction apparatus.

## Checked examples

[LatinReadout.lean](../../tests/LatinReadout.lean) checks these
finite specializations in Lean.

| Data sites | Minimum payload | Controls | Optimal layers | Achieved gates |
|---:|---:|---:|---:|---:|
| 1,048,576 | 1,048,384 | 786,432 | 20 | 7,077,696 |
| 16,777,216 | 16,776,832 | 12,582,912 | 23 | 113,245,824 |
| 16,777,216 | 16,776,832 | 6,291,456 | 30 | 106,954,368 |

For the first row any direct plan finishing within 20 ticks needs
at least 700,658 controls and 6,391,504 gates. In the last two
rows halving the controls saves 6,291,456 gates at a cost of
exactly seven extra ticks of optimal depth.

## A general family

* Choose $u\ge2$ and label the sites by $u$ pairs $(x_i,y_i)$
  from an abelian group of even order $b$. In each coordinate
  a site meets the rows indexed by $x_i$, $y_i$ and $x_i+y_i$,
  with local types X, Z and Y. An error specifies its type and
  two of those addresses, so recovers both symbols. The checks
  commute. [Stabilizer/CheckCost/LatinSquare/Checks.lean](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/Checks.lean)
  proves distance at least three without requiring $b$ a prime power.
* At $d\ge3u$ dividing $b$, use the group of order $b$ with
  factors of order $d$ and $b/d$. Assign one tick to each of the
  $3u$ row families, then cyclically shift each site's ticks by
  the sum of the first symbols projected to the clock. Even after
  fixing any one address this shift is uniform. The joint fibers of
  two addresses and the shift have even size by
  [UniformFibers.lean](../../FTQCLean/ForMathlib/GroupTheory/UniformFibers.lean).
  Thus every crossing sign vanishes. [FT/Readout/Latin/Clock.lean](../../FTQCLean/FT/Readout/Latin/Clock.lean)
  and [FT/Readout/Latin/Plan.lean](../../FTQCLean/FT/Readout/Latin/Plan.lean)
  give a circuit with $n=b^{2u}$, $r=3ub$, $c=b^{2u-1}/d$
  controls per check and $h+d$ layers where $h=\lceil\log_2 c\rceil$.
  [EvenPlan.lean](../../FTQCLean/FT/Readout/EvenPlan.lean)
  accounts for zero correction layers.
* [SparseIncidence.lean](../../FTQCLean/Stabilizer/CheckCost/Incidence/SparseIncidence.lean)
  bounds any possible improvement over $3un$ data gates by
  $E=\lfloor\sum_{j<2u}\binom rj(2u-j)/2\rfloor+3ur$.
  Use distinct syndromes on a register free of stabilizers and
  count all the light columns in the binary cube.
  [ShellCost.lean](../../FTQCLean/Binary/WeightFloor/ShellCost.lean)
  gives the exponential bound $E\le27^u n/b$ after the loss
  of at most $r$ sites is included.
* [SparseCut.lean](../../FTQCLean/FT/Readout/Bounds/SparseCut.lean)
  discards dependent rows and applies a time cut to the remaining
  basis. The discarded controls above one per removed row still
  cost copying gates. [FT/Readout/Latin/Optimum.lean](../../FTQCLean/FT/Readout/Latin/Optimum.lean)
  proves exact depth if $E+r2^h<2rc$, and a gap of at most one
  tick if $E<rc$. In particular `dyadic_frontier` proves the exact
  result also for growing $u$ when $b=2^e$, $d=2^p$, $3u\le d$
  and $p+5u\le e$.
