# A direct syndrome circuit with sharp preparation and extraction costs

The [interaction bounds](parallel-readout.md) count the controlled
Pauli letters. Here we include the coherent control preparation and
verify the complete noiseless readout. For the 988-qubit payload on
1,000 sites the minimum depth with all fanout first is **15 two-qubit
layers**. At this depth the minimum number of dedicated controls is
**983** and the minimum number of two-qubit gates is **8,835**.

| Operation | Two-qubit layers | Two-qubit gates |
| --- | ---: | ---: |
| Fan out 12 row bits to 983 controls | 7 | 971 |
| Controlled X, Y or Z at each incidence | 8 | 7,864 |
| Total | 15 | 8,835 |

There are also initial one-qubit preparations, final X measurements
and classical parities. This is an all-to-all circuit model with a
controlled Pauli letter counted as one two-qubit gate. These costs
exclude routing, verification of the controls against faults, recovery
from noisy measurement and all other circuit fault protection.

## Why the parallel clock measures the right observable

Interleaving checks changes signs. For each pair $j<k$, count the
sites where their Pauli letters anticommute and the gate of row $j$
occurs first. Write $c_{jk}$ for this count modulo two. On the branch
of the initial control word $b$, the relative order contributes

$$
  (-1)^{\sum_{j<k}c_{jk}b_j b_k}.
$$

A controlled sign on each odd pair before fanout cancels this phase.
The other phase comes from the sign of each requested generator.
[Crossings.lean](../../FTQCLean/FT/Readout/Clocks/Crossings.lean) proves
`PauliReadout.Schedule.corrected` for arbitrary interleavings.
An even timetable has all $c_{jk}=0$. For Hermitian checks it
suffices to start each group in $|+\rangle$ or $|-\rangle$ followed
by zeroes. [Preparation.lean](../../FTQCLean/FT/Readout/Preparation.lean)
proves the product form and the unitary circuit identity from that input.

With $A$ controls for $r$ checks let $\pi(x)$ be the XOR of the
individual X readouts within each group. For every raw outcome $x$,
the data operator is exactly $2^{-(A-r)/2}P_{\pi(x)}$ where $P_y$ is
the ordered product of the syndrome factors. There are $2^{A-r}$
raw words per syndrome. For commuting Hermitian checks the resulting
instrument is precisely the joint projective measurement, including
the conditional data state. [Instrument.lean](../../FTQCLean/FT/Readout/Instrument.lean)
proves `PauliReadout.Schedule.instrument_eq` as a matrix identity for
every input, allowing dependent and identity checks.

## Sharp cost for fanout before extraction

[Fanout.lean](../../FTQCLean/FT/Readout/Fanout.lean) proves a depth-$h$
program with at most $g$ disjoint-layer CNOTs exists exactly when

$$
 a_j\le 2^h\quad\text{for all }j,\qquad \sum_j a_j\le r+g .
$$

Necessity follows by following a singleton input and then the
all-ones input. The explicit doubling tree attains both bounds.
The converse permits CNOTs between groups during preparation.

For $n\le 1000$, $k\ge 988$ and distance at least three, the
[incidence bounds](light1000.md) force $d\ge 8$ interaction steps
and $656\le d2^h$. If $h+d\le15$ the only possibility is $h=7$,
$d=8$. Any independent basis extracted from the generating list
has at least 7,864 incidences, so those twelve rows alone require
at least 983 controls. This proves the gate lower bound even for
redundant measurements.

[CompleteClock.lean](../../FTQCLean/FT/Readout/Clocks/CompleteClock.lean)
contains `Light1000.two_stage_lower` and `Light1000.complete8`.
[Light1000Clock.lean](../../FTQCLean/Codes/Quantum/Small/Light1000Clock.lean)
stores the gate times as one base-eight numeral per site. The kernel
evaluates all collision, capacity and crossing tests. The generic
[soundness proof](../../FTQCLean/Cert/Timetable.lean) constructs
physical control assignments preserving those times. No search
code is trusted. These are new results in the library.
