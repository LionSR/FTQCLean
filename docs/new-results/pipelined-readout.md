# Minimum controls with overlap at depth 15

The fastest direct syndrome circuit for 988 logical qubits on at
most 1,000 data sites can save **79 controls and 79 two-qubit gates**
by sharing one layer between fanout and extraction. The following
costs are attained simultaneously and are minimal in the respective
models at the minimum two-qubit depth.

| Readout model | Layers | Controls | CNOTs for fanout | Controlled data gates | Total two-qubit gates |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Separate stages](readout-circuit.md) | 15 | 983 | 971 | 7,864 | 8,835 |
| Overlap allowed | 15 | 904 | 892 | 7,864 | 8,756 |

The second design gives up the individually optimal maximum check
weight of 656. It uses four checks of weight 646 and eight of weight
660. The site loads are still seven or eight. Total physical width
including data decreases from 1,983 to 1,904.

## A work bound that allows interleaving

Start each measured check with one bit. In a layer a live copy can
control a data interaction, make one more copy, or sit idle. If the
row has $c_t$ live controls and $u_t$ interactions at step $t$, then
$u_t\le c_t$ and $u_t+c_{t+1}\le 2c_t$. The converse needs only these
inequalities. In particular it does not require a fixed tree.

After $q$ steps, the cumulative work plus the number of live copies
is at most $2^q$ per row. Including the next step still gives at most
$2^q$ interactions. Thus for any cut with $0\le q<T$, $r$ rows, $W$
incidences, $A$ dedicated controls and $n$ sites,

$$
W \le r\,2^q+(T-q-1)\min(A,n).
$$

[Pipeline.lean](../../FTQCLean/FT/Readout/Pipeline.lean) proves
`PauliReadout.Schedule.Pipelined.cut` and supports restriction to
an independent basis. At least 7,864 incidences are needed on the
twelve independent checks alone. With $q=7$, even unlimited control
width at $T=14$ allows only $1536+6\cdot1000=7536$. At $T=15$
the bound becomes $7864\le1536+7A$, or $A\ge904$. At least 892
CNOTs are required to fan out those twelve bits. Extra trivial or
dependent checks cannot circumvent either lower bound.

## Meeting the bound

Start all controls in zeroes and apply a Hadamard to the first
wire of each group. Six CNOT layers double each group to 64
copies. In the seventh layer, groups growing to 74 use 10 pairs of
wires, leaving 54 old controls free. Groups growing to 76 use 12
pairs, leaving 52. This gives $4\cdot54+8\cdot52=632$ interactions
during the final 136 CNOTs. Each of the last eight layers uses
every one of the 904 controls, giving $632+8\cdot904=7864$.
Measure all controls in X and take one XOR per group.

[Overlap1000.lean](../../FTQCLean/Codes/Quantum/Small/Overlap1000.lean)
contains the new code and timetable. The kernel checks all slots
and relative signs. [Simultaneous.lean](../../FTQCLean/FT/Readout/Clocks/Simultaneous.lean)
proves disjointness from both endpoints of the simultaneous CNOTs
and commutation of the circuit matrices. [Overlap.lean](../../FTQCLean/FT/Readout/Overlap.lean)
proves `Overlap1000.complete9` from product inputs, together with
`Overlap1000.minimum` and `Overlap1000.gates_lower`. Both designs
use the positive Hermitian generators, so all twelve seed bits
are plus states. Each raw data branch is exactly $2^{-892/2}$
times the syndrome projector in the 904-control design.

[OverlapBudget.lean](../../FTQCLean/FT/Readout/Bounds/OverlapBudget.lean)
gives the joint memory criterion `StabCode.Memory.optimal_overlap`
for $m\binom{1000}2p^2\le\epsilon<\min(1,mp)$, including
`StabCode.Memory.trillion_fifteen` at $10^{12}$ block-rounds,
$p=10^{-16}$ and $\epsilon=2^{-40}$. The lower bound considers
any joint decoder for the stored data. These new results assume
ideal extraction, dedicated repetition groups, one controlled
letter per incidence, and unrestricted connectivity. They give no
protection against faults in the readout circuit.

## Reproduce both circuits

```sh
lake build FTQCLean.FT.Readout.Bounds.OverlapBudget
for mode in separate overlap
do
  lake env lean --run tools/export_readout.lean "$mode" sites > "$mode-sites.csv"
  lake env lean --run tools/export_readout.lean "$mode" > "$mode-gates.csv"
  python3 tools/check_readout.py "$mode-sites.csv" "$mode-gates.csv"
done
```

Steps 0 and 16 are preparation and measurement. Steps 1 through 15
are two-qubit gates. The control index always refers to an ancilla.
The target register column distinguishes ancilla and data indices.
Check and wire numbers start at zero. In the CSV the exporter numbers
available copies in ascending site order within a tick. Lean proves
the timetable has a valid assignment and that the circuit identities
hold for every such assignment. The CSV serialization and its
independent Python validation are external to the proof.
