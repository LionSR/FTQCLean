# Optimal interaction clocks for direct Pauli readout

Each nonidentity factor of a check gets one data-control interaction.
At every step, no wire can be used twice. Each reported check $j$
has a dedicated nonempty group of $a_j$ control wires. This counts
only the data-control part of readout and assumes unrestricted
connectivity. Resource preparation, final measurements, protection
against circuit faults and decoding are separate costs.

## Exact trade-off

Write $w_j$ for the check weight and $d_i$ for the number of checks
touching data qubit $i$. For a clock of $D>0$ steps, a fixed check
list admits such a schedule with $A$ controls if and only if

$$\max_i d_i\le D,\qquad
  \sum_j\max\{1,\lceil w_j/D\rceil\}\le A.$$

`PauliReadout.fits_iff` in
[Schedule.lean](../../FTQCLean/FT/Readout/Schedule.lean) includes
necessity, sufficiency and all rounding. Partition each check's
support among the dedicated controls so no control has more than
$D$ interactions. The resulting bipartite graph admits a proper
edge coloring with $D$ colors by König's theorem. In particular,
with $W=\sum_j w_j$, the product obstruction $AD\ge W$ is sufficient
up to at most one extra wire per check if the site bound holds.
The [incidence lower bounds](memory-density.md) therefore apply
to both $AD$ and $nD$.

## Joint optimization at 988 logical qubits

Use the [balanced 1,000-qubit code](light1000.md) with 12 checks,
one of weight 648 and eleven of weight 656. Its minimum demand on
any clock $D\ge8$ is

$$\lceil648/D\rceil+11\lceil656/D\rceil.$$

Every list on every eligible block has $W\ge7864$ and $D\ge8$.
The following clocks attain $\lceil7864/D\rceil$ and hence
minimize the number of dedicated controls even when varying the
code and the list.

| Interaction steps | Minimum controls | Data + controls |
| ---: | ---: | ---: |
| 8 | 983 | 1,983 |
| 16 | 492 | 1,492 |
| 41 | 192 | 1,192 |
| 47 | 168 | 1,168 |
| 60 | 132 | 1,132 |
| 66 | 120 | 1,120 |
| 73 | 108 | 1,108 |
| 82 | 96 | 1,096 |
| 94 | 84 | 1,084 |
| 110 | 72 | 1,072 |
| 132 | 60 | 1,060 |
| 164 | 48 | 1,048 |
| 219 | 36 | 1,036 |
| 328 | 24 | 1,024 |
| 656 | 12 | 1,012 |

[Budget.lean](../../FTQCLean/FT/Readout/Bounds/Budget.lean) gives
`Light1000.direct`, `Light1000.exact_clocks` and
`StabCode.Memory.schedule_988`. The last theorem optimizes over
blocks of length at most 1,000, payload at least 988 and every
joint decoder in the perfect-syndrome model with
$m\binom{1000}2p^2\le\epsilon<\min(1,mp)$.
`StabCode.Memory.trillion_eight` specializes to $10^{12}$
block-rounds, $p=10^{-16}$ and $\epsilon=2^{-40}$.
These numbers are optimal for the interaction model above.
They are not total depths for a fault-tolerant circuit.

## Reproduce the schedules

`tools/parallel_light1000.py` works with Python's standard library.
The clock length may be any entry of the table.

```sh
lake build FTQCLean.FT.Readout.Bounds.Budget
lake env lean --run tools/export_light1000.lean > Light1000.csv
python3 tools/parallel_light1000.py 8 < Light1000.csv > clock8.csv
python3 tools/parallel_light1000.py 8 --check clock8.csv < Light1000.csv
```

Rows of the output give the tick, check index, control wire index,
data site and controlled Pauli letter. Indices start at zero.
The tool uses alternating paths to color the graph. It then swaps
ticks on disjoint sets of sites to cancel ordering phases. For
each pair of checks it counts the sites at which the letters
anticommute and one row runs first. All 66 counts must be even.
The checker re-reads the serialized output, tests the signs and
verifies all wire capacities, incidences and Pauli letters. This
concrete search and its CSV validation are external to the Lean
proof of the scheduling bounds.

The [complete readout proof](readout-circuit.md) now checks the
eight-tick timetable and all its phases in the Lean kernel.
