# A closed resource formula for unequal fanout groups

Let $w_j$ count the sites touched by row $j$, $\Delta$ the largest
number of rows touching one site, and $T$ the number of two-qubit
layers available for making copies and interacting with the data.
A check starts with one control and each new copy costs one CNOT.
Connectivity is unrestricted. The [single-site model](parallel-readout.md)
and [copy growth rules](pipelined-readout.md) apply throughout.
All bounds here count ideal operations.

## Exact number of controls

Assume integers $D\ge1$ and $h\ge0$ satisfy

$$
T=D+h,\qquad \Delta\le D,\qquad \max_j w_j\le D\,2^h .
$$

Thus one could meet the deadline by giving every check $2^h$
controls and doing fanout first. To minimize the controls, set

$$
 c(w,T) = \max\left(1,\ \max_{0\le q<T-1}
 \left\lceil\frac{(w-2^q)_+}{T-q-1}\right\rceil\right).
$$

The optimum is **exactly** $A=\sum_j c(w_j,T)$, including all
integer rounding. The same construction uses the minimum $A-r$
CNOTs, where $r$ is the number of rows. Only terms with $2^q<w$
need to be computed. No common-width or divisibility condition is
required. Outside the stated region the formula remains a lower
bound, and the row condition $w_j\le 2^{T-1}$ is also necessary
for $T>0$.

[PipelineCost.lean](../../FTQCLean/FT/Readout/Bounds/PipelineCost.lean)
proves `PauliReadout.demand_iff` and `PauliReadout.optimal_tree_gates`.
The lower bound applies to arbitrary interleavings. Each early
interaction forgoes a chance to double a copy. At most $2^q$
interactions are possible on one row through tick $q$ (counting from
zero). Thereafter the interaction count is at most the group width
per tick.

## Attaining all the individual bounds at once

For width $a>0$, double from one seed and clip the tree at $a$.
The available ports at tick $t$ number
$\min\{a,(2^{t+1}-a)_+\}$. With $q=\lceil\log_2 a\rceil$ and
$T>q$ their sum equals $2^q+(T-q-1)a$. This is exactly the upper
bound from the cut at $q$. The loss compared with having all $a$
copies from the start is between $(q-1)a$ and $qa$ ports.

[VariableSlots.lean](../../FTQCLean/FT/Readout/Clocks/VariableSlots.lean)
proves a more general scheduling result. The first $h$ ticks can have
arbitrary capacities up to the final width of each row. At an early
tick, schedule only the deficit left by later ticks. Every positive
deficit is at most a $1/D$ share of the remaining sites of its row.
Each site occurs in at most $D$ rows. A
[capacitated Hall argument](../../FTQCLean/ForMathlib/Combinatorics/DisjointQuotas.lean)
selects the required sites disjointly, after which bipartite edge
colouring finishes the full ticks. [Staggered.lean](../../FTQCLean/FT/Readout/Staggered.lean)
verifies the port assignments, disjointness and matrix commutation
with all concurrent and later CNOTs.

## Measurement phases

The deadline above excludes sign corrections. On an even clock
there are none. On any other clock at most $\binom r2$ CZ gates
on existing controls suffice, after all data interactions and before
the X measurements. If each group has at least $c\ge1$ copies these
fit in $\lceil r/c\rceil$ additional layers. If each has at least
$r-1$ copies, one extra layer always suffices. Assign the pair
$j,k$ the colour $j+k\bmod r$, batch colours by port, and use the
same tick at the two endpoints. With $r-1$ ports one may instead
give each partner a different physical copy. [PairClock.lean](../../FTQCLean/FT/Readout/Clocks/PairClock.lean)
proves these scheduling bounds. [LateSigns.lean](../../FTQCLean/FT/Readout/Clocks/LateSigns.lean)
proves unitarity and `PauliReadout.Schedule.late_extract`, the exact
output identity on arbitrary input states. The correction tail
preserves the width optimum.

## An example for every deadline

For 988 logical qubits in at most 1,000 sites take any $T\ge15$.
The [balanced presentation](light1000.md) has weights 648 and eleven
copies of 656. Even giving **all** groups the same width $c(656,T)$
costs at most eleven controls more than any competing pipelined
schedule at the same deadline, over all distance-three stabilizers
with this payload, including redundant checks.
[BalancedCost.lean](../../FTQCLean/FT/Readout/Bounds/BalancedCost.lean)
proves `Light1000.every_deadline` and `Light1000.within_eleven`.

| $T$ | Optimum for the balanced presentation | Common width total | Common width CZ layers, at most |
| ---: | ---: | ---: | ---: |
| 15 | 911 | 912 | 1 |
| 16 | 791 | 792 | 1 |
| 20 | 551 | 552 | 1 |
| 30 | 312 | 312 | 1 |
| 60 | 144 | 144 | 1 |
| 100 | 84 | 84 | 2 |
| 656 | 12 | 12 | 12 |

[Regression tests](../../tests/PipelineCost.lean) evaluate these
integers in the kernel. The different [pipelined code](pipelined-readout.md)
attains 904 controls at $T=15$ with no CZ tail. These new results
do not include routing costs or protection against readout faults.
