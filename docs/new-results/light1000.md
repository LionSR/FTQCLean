# A shortest memory with optimal check support

For an ordinary binary stabilizer on 1,000 data qubits, require at least
988 logical qubits and correction of every single-site Pauli error.
A generator touches a qubit if its local Pauli operator there is
nonidentity. Count the total number of such incidences, with multiplicity
across rows.

| Budget | Minimum | Witness |
| --- | ---: | --- |
| Number of measured checks | 12 | Independent generators |
| Total check support | 7,864 | One row of weight 648 and eleven of weight 656 |
| Heaviest check | 656 | Same twelve generators |
| Most checks on a data qubit | 8 | 136 sites in seven checks and 864 in eight |

`Light1000.feasible_iff` is a joint if-and-only-if theorem. It allows
arbitrary redundant generating families in the lower bound.
[SiteCost.lean](../../FTQCLean/FT/Readout/Bounds/SiteCost.lean) proves the fourth
minimum and the stronger simultaneous result for every nondecreasing
convex site cost. For example the sum of $\binom{d_i}2$ over sites,
where $d_i$ counts checks touching site $i$, is minimized at 27,048. The distance
is exactly three, and the payload is exactly 988. These statements also
apply when only lower bounds on the payload and distance are imposed.
This is a new calculation in Lean.

## Whole-run interpretation

`StabCode.Memory.check_budget_988` proves the same optimum in the
[perfect-syndrome memory model](memory-sizing.md). With $m>0$ block-rounds,
$0\le p\le 1$, $\epsilon<1$ and

$$m\binom{1000}2 p^2\le\epsilon,\qquad \epsilon<mp,$$

every feasible memory of at most 1,000 physical qubits per block has
exactly that length and must respect all four lower bounds.
Conversely the displayed budgets suffice for the full run, even with
the local-stochastic faults allowed to be correlated between rounds.
The converse allows a joint decoder using the entire history.
`StabCode.Memory.trillion_check_budget` instantiates
$m=10^{12}$, $p=10^{-16}$ and $\epsilon=2^{-40}$.

The [direct interaction schedules](parallel-readout.md) attain
several exact control and time budgets for these generators.
It leaves open the gate count, connectivity, ancillas and depth for a
fault-tolerant implementation. Larger blocks can have different optimal
measurement costs.

## Why the last incidence is necessary

The ordinary Hamming bound forces rank at least 12. The payload forces
rank at most 12. The [all-length degeneracy bound](degenerate-hamming.md)
rules out degeneracy at this rank. The syndromes of the identity and the
3,000 single-qubit errors therefore form a set $T$ of 3,001 distinct
vectors in $\mathbb F_2^{12}$. Extract a basis first if the measured
family is redundant.

For a basis with total support $C$, summing the Hamming weights of the
syndromes gives $2C$. Each qubit contributes the three columns $a,b,a+b$.
Exactly two of the three bits are set for each incident check. For any
threshold $s$,

$$2C+\sum_{j<s}(s-j)\binom{12}j\ge 3001s.$$

At $s=7$ the sum is 5,282. The crude conclusion $C\ge7863$ would
allow $2C=15726$, just one above the layer floor of 15,725.

Commuting checks require $\sum_{x\in T}xx^\top=0$ over the binary field.
Define $\delta(x)$ to be the positive part of $\operatorname{wt}(x)-s$
inside $T$ and of $s-\operatorname{wt}(x)$ outside $T$. Its sum is the
excess. Modulo two, the vector $\sum_x\delta(x)x$ is unchanged by
replacing $T$ with the empty set, by the Gram identity including its
diagonal. Thus all its coordinates are equal by permutation symmetry.
A unit excess would single out a word of weight 6 or 8, which cannot
have all coordinates equal. This last step works in any dimension
$r>s+1$, see `F2.WeightFloor.weight_ne_succ`. It forces $C\ge7864$ and
some row of weight at least $\lceil7864/12\rceil=656$.

## Obtaining and checking the table

[Light1000.lean](../../FTQCLean/Codes/Quantum/Small/Light1000.lean) contains
1,000 packed column pairs. The search used all words of weights one
through six, 488 words of weight seven and three of weight eight.
Split the twelve bits into three groups of four, least significant first.
The initial weight-seven set uses the following triples of group weights.

```text
(1,2,4) (2,2,3) (2,3,2) (2,4,1) (3,1,3) (3,3,1) (4,1,2)
```

The weight-eight words are the unions of two groups. To fill an
eight-step clock, move twelve weight-seven entries away from bit
zero, redistributing four to each of the next three bits. These
moves go via other groups. Each exchange swaps the same two bits
on four words whose XOR is zero, preserving the binary Gram matrix.
A greedy matching and local exchanges then partition the words into
triples $a,b,a+b$ with union of supports of size seven or eight. The search and its heuristic are outside
the proof. `FTQCLean.Cert.SyndromeColumns.exists_code` converts the
checked list to a stabilizer. The exact distance follows from the pure
puncturing rule (Calderbank et al., Theorem 6(b)) and
`StabCode.hybrid_packing` at $s=t=1$.

To export the presentation from the checked Lean data, run

```sh
lake build FTQCLean.Codes.Quantum.Small.Light1000Optimal FTQCLean.FT.Memory.CheckBudget
lake env lean --run tools/export_light1000.lean > Light1000.csv
```

Each record specifies one site, zero-indexed. The two decimal masks
give the $X$ and $Z$ components of the checks at that site, with check
zero at the least significant bit. They are the single-$Z$ and single-$X$
syndromes respectively. The last twelve columns are the phase-free Pauli
letters, one per row.
