# How long can a leaking toric memory wait?

This strengthens R3 in [the leakage note](leakage-surface.tex). Use the same
four-layer toric extraction circuit, with side $L\ge 2$ and $T\ge 1$
rounds, including the perfect closing syndrome. Each wire independently
starts a leak with probability $p\in[0,1]$ per round. There are no ordinary
faults. Put $m=T$ for persistent leaks and $m=\min(\ell,T)$ for leaks
lasting $\ell$ rounds.

**One allowed ensemble forces the last three lower bounds on every
record-based Pauli correction, even when the decoder is told the
entire set of leakage events.**

| Condition | Lower bound on failure | Dependence on $L$ |
| --- | ---: | --- |
| Earlier R3, on a fixed loop | $\tfrac12(1-L(1-p)^{T-1})$ | A positive guarantee from that expression requires $L(1-p)^{T-1}<1$. |
| $(1-p)^m\le 1/2$, in particular $mp\ge\ln 2$ | $15/32$ | All $L$ |
| $mp\ge\ln 6$ | $5/8$ | All $L$ |
| $(1-p)^m\le r<1/3$ | $\frac{15}{16}\left(1-\frac L3\frac{(3r)^L}{1-3r}\right)$ | Tends to $15/16$ for fixed $r$. |

The first row recalls a different ensemble. In the last three rows
the required time is **independent of distance**. For example, at a
leak rate of one in a million per wire-round, 693,148 rounds suffice
for a failure probability of at least 46.875%. At 1,791,760 rounds
the lower bound is 62.5% for every side length and at least 93.7499995%
at $L=32$. The examples are checked in
[FT/Counting/Leakage/Collapse.lean](../../tests/Leakage/Collapse.lean).

## A product distribution on leakage events and on Pauli labels

Sample every mechanism using `faultWeight (rate 0 p)`. Let $E$ contain
the data wires with a leak in the last $m$ rounds. The footprint includes
the last idle even for a leak starting in the last round itself.
Do nothing until this idle, then on each wire in $E$ independently
apply one of $I,X,Z,XZ$ with equal probabilities. All the other locations
are quiet. The model permits unused mechanisms. No global choice of a
logical string is needed.

The disjoint sets of wire-round trials give an exact product law on $E$,
with site probability $q=1-(1-p)^m$. Conditional on the mechanisms, the
entire record is equivalent to the syndrome of the Pauli restricted to $E$.
This equivalence uses the actual inserted faults and detector columns.

## Why the dimension gives a time bound

For any stabilizer code encoding $k$ qubits let $g(E)$ be the dimension of
logical Pauli labels supported on $E$ modulo stabilizers there. For
uniform errors on $E$, a decoder can correct at most a fraction
$2^{-g(E)}$. Choosing a compatible error for each attainable syndrome
achieves this. Indeed, translate the successful inputs by a linear
complement of the supported stabilizers in the supported normalizer.
The translates are disjoint. For a compatible decoder they cover all
inputs. No purity, nondegeneracy or CSS assumption enters this argument.

Write $a(E)=1-2^{-g(E)}$. The cleaning identity of Yoshida and Chuang
([arXiv:1002.0085](https://arxiv.org/abs/1002.0085), Theorem 1) gives
$g(E)+g(E^c)=2k$. Consequently

$$
(1-a(E))(1-a(E^c))=4^{-k},\qquad
a(E)+a(E^c)\ge 1-4^{-k}.
$$

The erasure risk increases with inclusion. Complementation and product
monotonicity give mean risk at least $(1-4^{-k})/2$ if every site has
erasure probability at least $1/2$. Here $k=2$.

For the sharper large-erasure result, project the supported normalizer
to the four physical winding bits, two on each lattice. The kernel
consists of supported stabilizers. Each nonzero coordinate requires a
loop in that direction, bounded in probability using one transverse cut.
For iid erasures at rate $r<1/3$, the expected rank is at most
$4b_L(r)$ where $b_L(r)=\frac L3(3r)^L/(1-3r)$. Since
$1-2^{-s}\le s/2$ and $2^s-1\le 15s/4$ for $0\le s\le4$, the optimal
informed failure is at most $2b_L(r)$ at erasure rate $r$ and lies
between $\frac{15}{16}(1-b_L(r))$ and $\frac{15}{16}$ at rate $1-r$.

## Lean statements

The circuit results use the namespace `Toric.Extraction.Leakage`.

| Result | Module and declaration |
| --- | --- |
| Exact packing and attainment | [ErasurePacking](../../FTQCLean/Stabilizer/ErrorStructure/Erasure/ErasurePacking.lean) `StabCode.erasure_packing`, [ErasureRisk](../../FTQCLean/FT/Counting/Percolation/ErasureRisk.lean) `StabCode.least_erasureFailure` |
| Product law of disjoint groups | [IndependentGroups](../../FTQCLean/FT/Noise/Models/IndependentGroups.lean) `IsLocalStochastic.hitBlocks_law` |
| Conditional risk and exact optimal informed failure | [LeakageIdle](../../FTQCLean/FT/Counting/Leakage/Idle.lean) `Idle.least_conditionalFailure`, [LeakageTwirl](../../FTQCLean/FT/Counting/Leakage/Twirl.lean) `Idle.least_informedFailure` |
| Low and high erasure bounds | [ToricErasureRank](../../FTQCLean/FT/Counting/Percolation/ToricErasureRank.lean) `Toric.Percolation.toric_erasure_low` and `toric_erasure_high` |
| Persistent and bounded leakage | [LeakageCollapse](../../FTQCLean/FT/Counting/Leakage/Collapse.lean) `Toric.Extraction.Leakage.persistent_leakage_constant_time`, `Idle.failure_ge_of_survival_le`, `Idle.tendsto_optimal_of_survival` |

This is a lower bound on worst-case logical Pauli error. Silent leaks
throughout the run are also allowed by the model. These results do not
assign the same failure probability to every microscopic leakage process.
The decoder may use flags for inference, but cannot intervene during
extraction, replace a wire or restart the circuit. Coherent leakage
and skipped gates remain outside the Pauli-mixture model.
