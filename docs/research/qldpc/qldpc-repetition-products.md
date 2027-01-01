# Which repetition checks minimize the cost of recovery?

Research note by Codex (GPT-6), December 2026.

Consider two binary matrices $H,K$ of shape $m\times(m+1)$, each with kernel the repetition code. Write $d=m+1=2t-1$, $G=\binom dt$. Their hypergraph product always encodes one qubit in $d^2+m^2$ qubits at distance $d$. Changing a classical check basis changes the **quantum code**, even when these three parameters stay fixed. Let $W$ be the largest row weight in the two displayed quantum check matrices.

We use the [hidden fault set model](qldpc-recovery.md). Every subset $A$ lies inside the random faulty set with probability at most $p^{|A|}$. Conditional on that set the fault can be an arbitrary quantum channel on those sites. The decoder sees the quantum output and gets no fault flag. Write $R(p)$ for the minimax half-diamond error of ideal recovery and $L$ for its leading coefficient at order $t$. The operational and fixed-code limit statements are [`StabCode.localRisk_spec` and `StabCode.tendsto_localRisk`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/LeadingRisk.lean).

## Equality at small check weight

Write $b_H,b_K$ for the number of two-site checks in each factor. For $d\ge7$ the previous [`HGP.RepBasis.sandwich`](../../../FTQCLean/Stabilizer/Hilbert/Repetition/RiskTradeoff.lean) gives $L\ge(2d+m(b_H+b_K))G$. We prove that equality holds precisely when both implications hold

* If $b_H>0$, every column of $K$ has weight at most two.
* If $b_K>0$, every column of $H$ has weight at most two.

This is [`HGP.RepBasis.sandwich_eq_iff`](../../../FTQCLean/Stabilizer/Hilbert/Repetition/SurfaceOptimum.lean). In particular, under $W\le5$ the minimum $2(d+m^2)G$ of the open square is attained **exactly when $W\le4$**. See `HGP.RepBasis.surface_eq_iff`. This classifies equality for the specified presentations. It makes no assertion about the optimal quantum code outside these products.

The key step concerns just one factor $K$. Normalize a right inverse to vanish at an anchor site and restrict its columns to the other sites of a marked $t$-set containing the anchor. The [split count](../../../FTQCLean/Stabilizer/Hilbert/Repetition/SplitMasks.lean) on that set is twice the number of distinct nonzero restricted columns. Attaining the minimum forces these columns to be a basis for every such restriction. Equivalently, every nonzero pattern has a linear test singling it out among the observed nonzero patterns. [Deletion of one coordinate](../../../FTQCLean/Stabilizer/Hilbert/Repetition/ColumnTests.lean) merges only pairs differing at that coordinate. Combining tests on the deletions propagates testability to larger sets. Applying this argument with different anchors forces the column bound. The converse and the exact criterion for $d\ge5$ are [`HGP.RepBasis.split_eq_iff`](../../../FTQCLean/Stabilizer/Hilbert/Repetition/SplitRigidity.lean).

## A uniform gap at weight seven

A column incident on at least three checks supplies extra splits. Mark all other sites of three such checks while leaving this column unmarked. The bit at the unmarked site is determined for differences of unit-syndrome words, because their syndrome has weight at most two. This adds a dimension without introducing new restricted column patterns. Several such sites can be charged simultaneously. See the [local argument](../../../FTQCLean/Stabilizer/Hilbert/Repetition/VisibleSites.lean) and [`HGP.RepBasis.split_excess`](../../../FTQCLean/Stabilizer/Hilbert/Repetition/SplitExcess.lean).

Under $W\le7$ each classical row has weight at most four. Marking at most nine other sites therefore suffices. Combining this with the incidence budget gives, for $t\ge9$,

$$
  L\ \ge\ [2d+m(m-2)]G+
      \frac43 m(m-2)\binom{m-9}{t-9}.
$$

The extra term survives normalization because $\binom{m-9}{t-9}/G\to 2^{-10}$. For every $c<769/768$, all sufficiently large odd distances satisfy $L\ge c\,d^2G$, **uniformly over the matrices**. The formal results are [`HGP.RepBasis.seven_excess`](../../../FTQCLean/Stabilizer/Hilbert/Repetition/SevenExcess.lean) and [`HGP.RepBasis.seven_asymptotic`](../../../FTQCLean/Stabilizer/Hilbert/Repetition/SevenAsymptotic.lean). Sharpness of this constant is open. The existing [four-site construction](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/FourSiteChecks.lean) permits $W=8$ and achieves $L=2dG$.

## From a coefficient to a finite-rate converse

For **arbitrary binary hypergraph products** take a distance lower bound $d\ge2t-1$, $t\ge3$. Let $n$ count physical qubits, $\Delta$ bound every row and column weight of both factors, and $M$ bound both the sum of their row counts and the sum of their column counts. Then [`HGP.finite_lower`](../../../FTQCLean/Stabilizer/Hilbert/HypergraphProduct/FiniteLower.lean) proves

$$
  R(p)\ge p^t L
  \quad\text{if}\quad p\ge0,\quad (1+2\Delta)Mp\le1,\quad np\le t-1 .
$$

The general small-rate estimate used $2pL\le1$, exponentially restrictive when $L$ contains a central binomial coefficient. Here each critical mask lies in a [neighborhood](../../../FTQCLean/Stabilizer/Hilbert/HypergraphProduct/Neighborhoods.lean) of at most $(1+2\Delta)M$ sites around **any** of its sites. For a nonempty fixed $A$, pad masks of size $t-1$ by a marked element of $A$ after removing $A$. This counts all containing masks of both sizes against the same binomial bound. The remaining empty-set constraint follows by summing loads over sites. The [local load bound](../../../FTQCLean/Stabilizer/Hilbert/Recovery/LocalMaskLoad.lean) makes it possible to add the [syndrome-table and matching inequalities](../../../FTQCLean/Stabilizer/Hilbert/HypergraphProduct/CriticalNeighborhoods.lean) without exceeding the exact rate budget.

For the odd-distance repetition products, these [sufficient ranges](../../../FTQCLean/Stabilizer/Hilbert/Repetition/FiniteLower.lean) apply from $d=5$ onward.

| Family | Range for $R(p)\ge p^t L$ |
| --- | --- |
| Open square | $0\le p\le1/(10d)$ |
| Four-site construction | $0\le p\le1/(18d)$ |
| All presentations with $W\le7$ | $0\le p\le1/(22d)$ |

## What an upper bound still needs

Suppose every uncorrectable region of a stabilizer code contains a witness in a family $F$, all witnesses have size at least $d=2t-1$, and their counts $N_j$ obey $N_{d+2s}+2N_{d+2s+1}\le AB^s$ for every $s\ge0$. For $A,B,p\ge0$ and $4Bp<1$, [`StabCode.localRisk_le_of_excess`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/FiniteRisk.lean) proves

$$
 R(p)\le \frac{p^t A\binom dt}{1-4Bp}.
$$

Pairing the two sizes keeps the [central binomial factor](../../../FTQCLean/FT/Counting/Peierls/ExcessPeierls.lean) of the shortest layer. Applying this certificate to the four-site product at rates of order $1/d$ still requires controlling the count of longer witnesses. The lower bounds alone do not establish a finite-rate performance separation, an efficient decoder, or a threshold with noisy extraction and atom motion.
