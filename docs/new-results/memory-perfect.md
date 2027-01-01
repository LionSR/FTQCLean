# Exact lifetime at the quantum Hamming lengths

These new results use the [perfect-syndrome memory model](memory-direct-sum.md).
Each of $m\ge1$ block-rounds has $n$ sites. Failures on any fixed
set of $j$ locations have joint probability at most $p^j$, with
$0\le p\le1$. Labels may depend on the fault set. A recovery can
inspect the full syndrome history and is judged only on the final
logical Pauli on each block.

## When is one more round possible?

Let $3n+1=4^r$ for $r\ge2$ and $k=n-2r$. If $\binom n2p\le1$,
the exact criterion for storing $k$ logical qubits on **at most**
$n$ sites at total risk $\epsilon<1$ is

$$m\binom n2 p^2\le\epsilon.$$

The optimization includes all stabilizer codes. If $\epsilon<mp$,
any feasible block of length at most $n$ must have length **exactly**
$n$, and the same criterion works without the restriction on $p$.
Theorems `within_iff_perfect` and `stores_iff_perfect` in
[FT/Memory/BlockSize/PerfectSize.lean](../../FTQCLean/FT/Memory/BlockSize/PerfectSize.lean)
use the all-code packing bound. A shorter code meeting the single-error
target would force strict inequality at $n$. Equality at $n$ forces
a perfect code and its risk is pinned down below.

For $k=1353$, a ceiling of 1365 physical sites, $p=10^{-8}$ and
$\epsilon=10^{-6}$, exactly **10,741 block-rounds** fit. The 10,742nd
is impossible even with the best code, assignment and joint recovery.
[FT/Memory/MandatoryAnswer/Perfect.lean](../../tests/Memory/Perfect.lean) proves the
equivalence for every nonempty history.

## The exact price of a perfect code

For **any** stabilizer code of distance at least three saturating
$3n+1=2^{n-k}$ at $n\ge5$, and any generating family, the minimax
whole-run risk is

$$\min\left(1,m\min\left(\binom n2p^2,\frac{np}{2}\right)\right).$$

See `reliable_iff_perfect` in
[FT/Memory/MandatoryAnswer/Perfect.lean](../../FTQCLean/FT/Memory/MandatoryAnswer/Perfect.lean).
For example, at $n=1365$, $p=10^{-3}$ and $m=1$ the exact answer
is $0.6825$, while summing the pair prices gives $0.93093$.

Why can't a decoder improve this by sacrificing a few single errors?
Call a support good if it works for every labeling on every subset.
Let $B$ consist of sites with bad singleton supports. Each good pair
outside $B$ has nine two-letter syndromes. By perfection these are
single letters elsewhere. Their sites have to be bad, since each
collision gives a weight-three logical. For a labeled **ordered**
pair send its syndrome and the syndrome obtained by cycling the
first label. The sum recovers the first site and label. Subtraction
then recovers the second. The two output letters are on distinct
sites in $B$. Hence there are at most $\binom{|B|}2$ good pairs.
[PairTrade.lean](../../FTQCLean/Stabilizer/CheckCost/PairLayer/PairTrade.lean) and
[PairObstruction.lean](../../FTQCLean/Stabilizer/CheckCost/PairLayer/PairObstruction.lean)
formalize the injection and the logical obstruction.

Put $x=\min(p^2,p/(n-1))$. Charge $(n-1)x$ to each bad singleton
and $x$ to each bad pair disjoint from $B$. These charges respect
all nonempty local-stochastic constraints. Their sum is at least
$\binom n2x$. Rescale if necessary and put leftover mass on the
empty set. [PairRisk.lean](../../FTQCLean/FT/Noise/Risk/PairRisk.lean)
gives the resulting converse. Correcting all single errors reaches
the matching factorial-moment upper bound.

## A finite test for any code

[FT/Memory/CheckBudget/Supports.lean](../../FTQCLean/FT/Memory/CheckBudget/Supports.lean) proves
that a collection of supports can be corrected simultaneously iff
the union of any two is a correctable erasure. Thus syndrome
generators can be changed without affecting optimal risk. For
$(n-1)p\le1$ and $\epsilon<1$, `reliable_iff_blocks` in
[FT/Memory/CheckBudget/Obstructions.lean](../../FTQCLean/FT/Memory/CheckBudget/Obstructions.lean)
reduces reliability to the following finite optimization.

* Choose a family $H$ of site sets. For each nontrivial logical
  Pauli and every partition of its support into two parts, at
  least one part must contain a member of $H$.
* Require $m\sum_{U\in H}p^{|U|}\le\epsilon$.

Necessity uses the minimal failing sets of a decoder.
[AntichainRisk.lean](../../FTQCLean/FT/Noise/Risk/AntichainRisk.lean)
and [MinimalRisk.lean](../../FTQCLean/FT/Noise/Risk/MinimalRisk.lean)
show that their summed price clipped at one is attained by an
explicit law. This probability lemma also applies to nonmonotone
events. It admits a weaker size-dependent hypothesis when every
failure needs many faults. The finite test by itself gives no
efficient algorithm for finding a cheapest family.
