# Independent noise also forces quadratic scaling near random readout

How much would the readout limit improve if all faults were independent?
In this toric memory, **the power of the readout bias stays the same**.
Set $δ=1/2-q$, where $q$ is the readout flip probability. The best
correctable independent data rate scales as $\max(1/T,δ^2)$, with explicit
finite-size conditions below. The decoder may exploit the entire
probability law and all $T$ noisy readings plus a perfect final sample.

This is a new proof in the library for the phenomenological experiment
of [Dennis, Kitaev, Landahl and Preskill, §5.3](https://arxiv.org/abs/quant-ph/0110143).
The [voting proof](readout-scaling.md) gives the sufficient side of the
comparison. Its adversarial lower bound uses correlated histories. This
note derives a separate lower bound directly on the product distribution.

## Rate and resource implications

For one sector the distribution is `faultWeight (phenomRate p q)` on data
edges and checks at each time. Write $p_*$ for the supremum of all
$p\in[0,1/2]$ at which some decoder has failure probability at most $ε$,
with failure measured modulo the Z stabilizers. For $L\ge8$, $T\ge1$,
$0\le q\le1/2$ and

$$
2 L\max(1,Tδ^2/2)\,2^{-\lceil L/2\rceil}\le ε\le 1/2,
$$

[`maxIndependentRate_bounds`](../../FTQCLean/FT/Counting/Toric/IndependentScaling.lean)
gives

$$
\boxed{\displaystyle
\max\left(\frac{1}{72T},\frac{δ^2}{10000}\right)
\le p_*\le \max\left(\frac{1}{T},64δ^2\right).}
$$

In particular, increasing the side cannot buy arbitrarily long storage
at $q=1/2$ for a fixed positive data rate. The upper bound follows from
a failure probability of at least $21/40$ above the displayed rate,
even when the lower bound's size condition fails. The lower bound comes
from an explicit recovery that also tolerates local stochastic faults.

For a physical Pauli memory, take *independent* binary X and Z histories,
each with the indicated rates. The two components can occur on the same
qubit. Their joint action is then Y up to phase. Evaluate success modulo
phase and the whole stabilizer, allowing any Pauli correction based on
the full joint record. The following Lean results hold.

| Statement | Guarantee |
| --- | --- |
| `joint_failure_ge_half` | If $p\ge64δ^2$ and $0<p\le1/2$, set $H=0.08L\,2^{1-\lfloor L/2\rfloor}$ and $m=\lfloor Tp\rfloor$. Failure is at least $1-((1+3\sqrt{H^m})/4)^2$. |
| `eventually_failure_ge` | For $p\ge\max(1/T,25δ^2)$, one-sector failure exceeds any fixed $ε<3/4$ at all sufficiently large sides. |
| `eventually_joint_failure_ge` | Under the same conditions, joint failure exceeds any fixed $ε<15/16$. The side cutoff is uniform over durations, rates and decoders. |
| `joint_failure_ge_independent` | Finite bounds also allow different X and Z rates, different check rates, and different window choices. |

These constants are sufficient for the proofs. There is still a large gap
between the certified working and impossible rates. The model here uses an
ideal terminal measurement. This product of two binary channels generally
differs from a depolarizing channel. The result does not cover correlated
X and Z components, coherent faults or a circuit with faulty CNOTs.

## Checked examples

At $T=10^9$, $q=0.499$, $L=113$ and $ε=2^{-40}$, Lean verifies
$10^{-10}\le p_*\le 1/15625$ for one sector. At the same duration and
readout rate, take $L=15$ (450 data qubits) and equal, independent X and
Z rates.

| Per-component $p$ | Physical statement | Test |
| ---: | --- | --- |
| $10^{-12}$ | The voting decoder has failure at most $2^{-40}$. | [ToricVoteSizing](../../tests/Toric/VoteSizing.lean) |
| $1/15625=0.000064$ | Every joint decoder has failure at least $937/1000$. Just four of the 64,000 available comparison windows suffice. | [ToricIndependent](../../tests/Toric/Independent.lean) |

Run the tests from the repository root.

```sh
lake build FTQCLean.FT.Counting.Toric.IndependentPauli FTQCLean.FT.Counting.Toric.VoteSizing
lake env lean -DwarningAsError=true tests/Toric/Independent.lean
lake env lean -DwarningAsError=true tests/Toric/VoteSizing.lean
```

## Why the converse works

1. **Compare the channels for prediction.** A binary logical parity
   is a sign $f$ on histories and the syndrome is an additive map.
   For record fibers with mass $a$ and signed mass $x$, sum $x^2/a$
   (zero on empty fibers). This bounds the squared correlation of any
   sign predictor. A finite quadratic inequality lets us replace a
   crossover bit of rate $s$ with a revealed erasure flag of probability
   $4s(1-s)$ and a fair bit on erasure. The comparison is iterated one
   coordinate at a time. These erasures are a proof device. They are
   never supplied to the physical decoder.
2. **Hide a logical history in a time block.** In $B$ noisy rounds keep
   a spatial edge if at least one data occurrence and every readout at
   both endpoints are erased. Choose the time of each retained error
   separately. For a closed chain the interim syndrome discrepancies
   can be hidden by the erased check bits, and its terminal syndrome
   vanishes. Toggling the resulting history pairs opposite signs at
   each syndrome, giving zero prediction advantage. If no such chain
   flips the chosen parity, the complementary dual edges wrap around
   the torus in one of the parity's nonzero directions.
3. **Bound the probability of the dual obstruction.** A wholly surviving
   data column costs $u=(1-2p)^{2B}$. A check column with any surviving
   readout costs at most $v=4Bδ^2$. Assign each data column to one of its
   endpoints. Two data columns and one check column per site give local
   stochastic site rate $ρ=2u+v$. A dual winding produces a connected
   set of marked sites meeting all transverse cuts. From one cut to its
   opposite, a shortest path has at least $\lfloor L/2\rfloor$ steps,
   with at most eight first moves and five subsequent moves. This gives
   $H=8Lρ^2(5ρ)^{\lfloor L/2\rfloor-1}$. A separate cut bound for
   $u+2v^{1/4}<1/3$ gives
   $L[3(u+2v^{1/4})]^L/(3(1-3(u+2v^{1/4})))$.
4. **Choose the time scale.** With $B=\lfloor 1/p\rfloor$ the exact
   inequality $u\le e^{-4}\le1/54$ survives rounding. Thus
   $ρ\le1/27+4δ^2/p$. This is at most $1/10$ for $p\ge64δ^2$
   and at most $133/675<1/5$ for $p\ge25δ^2$. The dual obstruction
   must occur in every disjoint window, giving a probability at most
   $H^m$ for $m$ full windows.
5. **Return to physical recovery.** The indicator of zero residual
   winding is one quarter of the sum of the constant character and the
   three nontrivial characters of the two winding bits. Each nontrivial
   expectation is at most $\sqrt{H^m}$. Nonzero residual syndrome can
   only reduce success. For two independent records, maximizing success
   separately on each record fiber gives a product upper bound on joint
   success, even for a decoder using both records together.

## Lean map

The main namespace is `Toric.Spacetime.Erased`.

| Step | Lean files |
| --- | --- |
| Finite binary experiments | [BinaryInformation](../../FTQCLean/FT/Noise/Risk/BinaryInformation.lean), [ErasureInformation](../../FTQCLean/FT/Noise/Risk/ErasureInformation.lean) |
| Site and cut bounds | [SitePaths](../../FTQCLean/FT/Counting/Percolation/SitePaths.lean), [ToricSitePercolation](../../FTQCLean/FT/Counting/Percolation/ToricSitePercolation.lean), [ToricCutPercolation](../../FTQCLean/FT/Counting/Percolation/ToricCutPercolation.lean), [BoundedReplication](../../FTQCLean/FT/Noise/TailBounds/BoundedReplication.lean) |
| Dual obstruction and time windows | [ToricPercolation](../../FTQCLean/FT/Counting/Percolation/ToricPercolation.lean), [ToricErasedPlane](../../FTQCLean/FT/Counting/Percolation/ToricErasedPlane.lean), [ToricErasureBounds](../../FTQCLean/FT/Counting/Percolation/ToricErasureBounds.lean) |
| Three parities, product law and rates | [ToricIndependentConverse](../../FTQCLean/FT/Counting/Toric/IndependentConverse.lean), [ToricIndependentScaling](../../FTQCLean/FT/Counting/Toric/IndependentScaling.lean) |
| Joint decisions and Pauli correction | [IndependentDecisions](../../FTQCLean/FT/Noise/Risk/IndependentDecisions.lean), [ToricIndependentPauli](../../FTQCLean/FT/Counting/Toric/IndependentPauli.lean) |
