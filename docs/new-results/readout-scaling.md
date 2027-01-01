# How much data noise can nearly random readouts tolerate?

For a toric memory with $T$ noisy measurements and one perfect terminal
measurement, put $δ = 1/2-q$. Close to random readout, the largest
uniformly tolerable data rate is of order
$\max(1/T,δ^2)$ under local stochastic noise. This includes $q=1/2$.

This is a new result in this library. It addresses R6 in
[the original note](leakage-surface.tex) and the unequal-rate counting problem
of [Dennis, Kitaev, Landahl and Preskill, §5.3](https://arxiv.org/abs/quant-ph/0110143).
It uses a different decoder from the weighted fine-grid decoder in that note.
Its elementary sufficient rate $δ^4/64$ becomes $δ^2/10000$ with a uniform
error exponent. The gain factor $64/(10000δ^2)$ grows without bound as
$δ$ tends to zero. For small $q$ the older fine-grid guarantees can be better.

## A hardware and graph budget

Take $T=10^9$, $q=0.499$ and a total Pauli failure target of $2^{-40}$.
The simple fourth-power sufficient rate is $1.5625\times10^{-14}$.
The new quadratic certificate permits $10^{-10}$, a factor of 6,400.
The following are sufficient sizes, with a separate matching graph in
each sector. $B$ is the vote length and $b$ counts certified bits of
suppression per two sites of side length.

| Data rate $p$ | $B$ | $b$ | Windows $M$ | Side $L$ | Data qubits $2L^2$ | Labels per graph $9ML^2$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^{-10}$ | 4,000,000 | 1 | 250 | 113 | 25,538 | 28,730,250 |
| $10^{-11}$ | 5,050,000 | 4 | 199 | 27 | 1,458 | 1,305,639 |
| $10^{-12}$ | 6,100,000 | 7 | 164 | 15 | 450 | 332,100 |

The ungrouped graph in the first row has $3TL^2=38{,}307{,}000{,}000{,}000$
fault locations per sector. The reduction in graph size does not eliminate
any of the original measurements. All data qubit counts here exclude
measurement ancillas and classical processing. For a circuit-level wire
budget in a different noise model, see [the leakage results](leakage-scaling.md).

[The regressions](../../tests/Toric/VoteSizing.lean) verify the arithmetic,
minimality of the reported sides for the given certificates, and an
instantiation of the physical Pauli bound. From the repository root run

```sh
lake build FTQCLean.FT.Counting.Toric.VoteSizing
lake env lean -DwarningAsError=true tests/Toric/VoteSizing.lean
```

## Precisely what is proved

Use $L\ge2$. In each binary sector, the probability of any specified
$d$ data faults and $r$ readout faults occurring together is bounded by
$p^d q^r$. Correlations across time, sites and sectors are allowed.
In particular, a physical Y fault contributes to both sector supports.
A decoder sees the raw record only. Success in the binary sector means
that the final error plus the correction is a Z stabilizer in that sector.
For a physical Pauli, the residual must be a stabilizer up to global phase.

In the namespace `Toric.Spacetime.Vote` set

$$
s=\max(1/T,40δ^2),\qquad H=\max(1,Tδ^2/2),\qquad d=\lceil L/2\rceil.
$$

* **Sufficiency.** For $T\ge1$, $0\le q\le1/2$, and
  $0\le p\le\max(1/(72T),δ^2/10000)$, the decoder `recover`
  has sector failure at most $2LH\,2^{-d}$. The two-sector Pauli failure
  is at most $4LH\,2^{-d}$. Each matching graph has at most $9HL^2$ labels.
  For $q<1/2$, voting alone has a positive exponential rate throughout
  $0\le p<δ^2/4913$, with a rate-dependent decay factor.
* **Necessity for joint local stochastic noise.** For $T\ge2$,
  $2/5\le q\le1/2$ and $0\le a\le1$, if $p\ge (25/8)sa$, a single allowed
  law forces every record-only recovery to have failure at least
  $\tfrac12\min(1,L\max(1,Ts/2)a^d)$. In particular, failure is at
  least $1/2$ for $p\ge\max(25/(8T),125δ^2)$. The construction uses
  correlated faults in just one sector. The result also holds against
  arbitrary joint Pauli corrections.
* **Minimax result.** Write $p_*$ for the supremum of $p\in[0,1/2]$
  for which one binary recovery succeeds with failure at most $ε$ for
  every allowed law. For $2LH\,2^{-d}\le ε<1/2$ and the converse range
  of $T,q$, the theorem `maxDataRate_bounds` gives
  $s/400000\le p_*\le(25/8)s$. The constants are deliberately loose.
  This is a finite-size statement and allows both $q$ and $T$ to depend on $L$.

## Why the exponent changes

When $72Tp\le1$, a single matching on the final syndrome is enough.
Any specified net data errors require faults on distinct qubits, so
their local stochastic rate is at most $Tp$. Otherwise, use blocks of
$B=\lceil4/δ^2\rceil$ rounds. Use a strict majority within a full block
and the perfect terminal reading for any shortened last block.

A mistaken vote has two possible causes. At least half of the readouts
in the block failed, or a data error touched the check during the block.
In the latter case shift that endpoint of the data edge to the next
time slice. One data fault can shift both endpoints of its own edge,
while still accounting for a single matching label. This is essential
for the power of $p$. The proof constructs a hidden graph chain with
exactly the observed differences and exactly the final physical data
error. The decoder never needs the hidden allocation.

Each oriented spatial edge has four choices of endpoint delays. A
vertex meets at most 18 labels. For a vote block of size $B$, the
resulting link rate is bounded by

$$
r=\max(Bp,(1-2δ^2)^B).
$$

Disjoint vote groups satisfy the joint estimate by a product moment
bound that also controls the intersection with any specified data
faults. This does not require conditional independence.
A nonzero winding needs a cycle of length at least $L$. Start the cycle
on one of two fixed winding cuts to get only $8ML$ candidate roots,
where $M=\lceil T/B\rceil$. The resulting bound for $1156r<1$ is

$$
P_{\rm sector}\le LM\frac{(1156r)^d}{1-1156r}.
$$

For the table, choose any integers $B,b\ge1$ satisfying

$$
20Bδ^2\ge73+7b,\qquad 1156Bp\,2^b\le1.
$$

Then $1156r\le2^{-b}$. To achieve $2^{-k}$ for the two sectors, the
integer test `Fits` is $L\ge2$ and $4LM2^k\le2^{bd}$. The function
`sideFor` finds the first such side for fixed $M,k,b$. With
$u=k+\lceil\log_2 M\rceil$, the proved upper bound is

$$
L\le\max\left(2,2\left\lceil
\frac{u+\lceil\log_2(u+4)\rceil+4}{b}\right\rceil-1\right).
$$

Thus the sufficient data qubit count is quadratic in the log of the
effective time and inverse target error. The search does not minimize
over all choices of $B,b$ or all possible decoders.

## Why a converse is possible

Split a logical row into two complementary subsets, each of size at most
$d$. Give each column an independent uniform time among $2n$ slots.
One history faults the first subset, the other its complement. At a
vertex their true readings differ just between the two incident times.
On that interval use complementary masks drawn from the uniform
distribution on subsets of exactly $n$ slots. The full records agree.
Their final errors differ by a logical loop.

A balanced mask covers specified slots at cost at most $(5/4)q^r$,
with one factor $5/4$ per touched vertex. Take a maximal disjoint
collection of the requested adjacent time pairs away from prescribed
data times. Each pair straddles its specified cut with probability at
most $1/2$, paying for up to three vertex factors since $(5/4)^3<2$.
A pinned time costs at most two factors. This proves the joint upper
bound for every specified fault set. Disjoint placements in the
$L$ rows and $\lfloor T/(2n)\rfloor$ temporal blocks amplify the
obstruction. The block length satisfies $1/2\le 2ns\le1$.

This construction proves a worst-case bound. A [separate product-law
proof](independent-readout.md) shows that independent data and readout
faults force the same rate scaling. The matching proof uses a terminal solution
of the verified blossom algorithm by classical choice. No end-to-end
runtime, streaming latency, hardware noise conversion, or exact critical
constant is claimed.

## Lean map

| Step | Files and statements |
| --- | --- |
| Joint votes and adaptive labels | [Majority](../../FTQCLean/FT/Noise/Models/Majority.lean) · `voteSet_noise`, `fiberWeight_of_adaptive` |
| Matching at a cut | [CutMatching](../../FTQCLean/FT/Counting/Peierls/CutMatching.lean) · `closedDecode_spec`, `prob_closedDecode_le` |
| Original record to matching links | [ToricVoteRecord](../../FTQCLean/FT/Counting/Toric/VoteRecord.lean) · `cause`, [ToricVoteRouting](../../FTQCLean/FT/Counting/Toric/VoteRouting.lean) · `routing` |
| Upper bounds | [ToricVoteThreshold](../../FTQCLean/FT/Counting/Toric/VoteThreshold.lean) · `prob_failure_le_quadratic`, [ToricTerminalMatching](../../FTQCLean/FT/Counting/Toric/TerminalMatching.lean) · `failure_terminal_le` |
| Correlated converse | [AmbiguousReadouts](../../FTQCLean/FT/Counting/Peierls/AmbiguousReadouts.lean) · `faults_le`, [ToricVoteAmbiguity](../../FTQCLean/FT/Counting/Toric/VoteAmbiguity.lean) · `record_eq`, [ToricVoteConverse](../../FTQCLean/FT/Counting/Toric/VoteConverse.lean) · `hard_scale`, `hard_half` |
| Rate and graph size | [ToricVoteResources](../../FTQCLean/FT/Counting/Toric/VoteResources.lean) · `maxDataRate_bounds`, `graphSize_le` |
| Pauli correction and sizing | [ToricVotePauli](../../FTQCLean/FT/Counting/Toric/VotePauli.lean) · `prob_fails_le_quadratic`, `Hard.pauli`, [ToricVoteSizing](../../FTQCLean/FT/Counting/Toric/VoteSizing.lean) · `prob_fails_of_fits`, `dataQubits_le` |
