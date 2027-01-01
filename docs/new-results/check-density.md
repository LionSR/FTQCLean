# How many sites must a check touch?

Count a qubit once for each generator acting nontrivially on it.
Take a binary stabilizer on $n$ sites, encoding $k$ logical qubits,
with distance at least three. Write $r=n-k$ and let $w_j$ be the
weights of a generating list of $m$ rows. Natural logarithms are used
below. These are new bounds in Lean.

## A row cap for the same code

[LightBasis.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/LightBasis.lean) proves
`StabCode.exists_light_basis_all`. Changing the generating basis
alone suffices to achieve

$$\max_j w_j\le \left\lfloor\frac{3n+r+1}{4}\right\rfloor.$$

Without degeneracy the numerator improves to $3n+1$. If the code
is also perfect, every nonidentity element of the stabilizer has
weight exactly $(3n+1)/4$.

For the proof, collect the identity and one-site syndromes in $T$.
In the pure case $|T|=3n+1$. A mask $a$ selects a product of check
rows of weight $w(a)$. Its unnormalized Fourier coefficient is
$3n+1-4w(a)$, since an incident qubit flips the sign of two of
its three nonidentity labels. [PositiveSpectrum.lean](../../FTQCLean/Classical/PositiveSpectrum.lean)
proves that the masks with nonnegative coefficient span the entire
cube whenever $0\in T$. Indeed their complement cannot contain the
complement of a proper subspace. The sum over that subspace is at
most the sum over the entire cube by character orthogonality.
For a degenerate code [FreeReadout.lean](../../FTQCLean/Stabilizer/CheckCost/Priority/FreeReadout.lean)
first restricts the checks to $k$ sites free of stabilizers. Restoring
the omitted sites adds at most $r$ incidences per row.

## A converse for every generating list

With $A=3k+1$, [CheckEntropy.lean](../../FTQCLean/Stabilizer/CheckCost/Incidence/CheckEntropy.lean)
proves `StabCode.IsGeneratedBy.costFloor`,

$$\sum_j w_j\ge\frac{A}{4}\left(r-\sqrt{2r(r\log 2-\log A)}\right).$$

Replace $k$ by $n$ under purity. In fact in the pure case with $A=3n+1$,

$$\sum_{j=1}^m(A-4w_j)^2\le 2A^2(m\log 2-\log A).$$

[The entropy proof](../../FTQCLean/Binary/Boltzmann/SyndromeEntropy.lean)
charges at least $b^2/2$ nats for each output bit of signed bias $b$.
It uses the exponential moment of a uniform sign and injectivity.
The bits need not be independent. The finite bound is especially
useful for scaling. At a particular size a discrete count can be
tighter, as in the [1,000-qubit optimum](light1000.md).

## The three-quarter law

For **any** family with $n\to\infty$ and $m\sim\log_2 n$,
[CheckDensity.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/CheckDensity.lean)
proves `StabCode.NearHamming.abs_deviation` and `incidence_density`,

$$\frac{\sum_j |w_j-3n/4|}{nm}\to0,\qquad
\frac{\sum_j w_j}{nm}\to\frac34.$$

These include degenerate codes and redundant lists. In particular
all but a vanishing fraction of rows have relative weight near
three quarters. The maximum is at least the mean. The basis
construction achieves the same limiting constant for the maximum.

[DyadicChecks.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/DyadicChecks.lean)
gives an infinite family. At $n=2^s$ for every $s\ge3$, exactly
$s+2$ rows suffice and every row may simultaneously be capped at
$3n/4$. These results count support. They leave open the optimum
cost of fault-tolerant extraction, including ancillas and scheduling.
