# How much space does interleaved quantum storage require?

For distance 16, using component codes of length at most 16, a block of
65,536 physical qubits can store 38,416 logical qubits. This is **58.62%
encoded rate**. The absolute maximum is 59.67%, and attaining it needs
at least 4,294,967,296 physical qubits. The difference between the two
rates is small. The smallest blocks differ by a factor of 65,536.

The following results are new calculations for the interleaving
operation of [Yamasaki and Koashi](https://arxiv.org/abs/2207.08826v3),
Supplement, theorem labelled “general_rate” in the source. All statements concern binary CSS
codes. A component of length $m$ acts on $m$ inputs to one level.
An outer qubit can itself be encoded in a block. Thus $m$ limits the
component length, without imposing a limit on the support of a physical
check after encoding. Physical length counts data qubits. Recovery is
ideal throughout.

## Optimal rate with two size limits

Choose a maximum component length $m\ge 2$. Require X and Z distances
at least $a,b$, respectively. For ordinary quantum distance $D$ set
$a=b=D$. Write $u=\lceil\log_2 a\rceil$, $v=\lceil\log_2 b\rceil$ and
$s=u+v$, with zero cost for requirements below two.

* **Component limit alone.** The maximum encoded rate is
  $(1-1/m)^s$. The shortest block at this optimum has $m^s$ sites.
  For any $m$, take $u$ levels having one global Z check each and
  $v$ levels having one global X check each. The distances are
  $2^u,2^v$. Coprimality of $m$ and $m-1$ forces every block with
  this exact rate to have length divisible by $m^s$.
* **Also impose a total physical limit $N$.** For even $m\ge4$ and
  $N\ge m^{\max(u,v)}$, put $t=\min(s,\lfloor\log_m N\rfloor)$.
  The best rate is attained by a block with
  $$n=m^t,\qquad k=(m-2)^{s-t}(m-1)^{2t-s}.$$
  Use $s-t$ Iceberg components, $t-v$ single Z checks and $t-u$ single
  X checks. A single Iceberg component performs both checks on one block.
  This formula maximizes the ratio $k/n$ under the cap. Maximizing
  the absolute number $k$ with unused space would be a different problem.

The second theorem allows any number of layers and all smaller
component lengths in the comparison. Here is the whole rate curve
for the example above. Each row stays optimal from the indicated total
size until the next row. The last one holds without a total size limit.

| Physical qubits | Logical qubits | Iceberg levels | Single-check levels | Rate |
| ---: | ---: | ---: | ---: | ---: |
| 65,536 | 38,416 | 4 | 0 | 58.62% |
| 1,048,576 | 617,400 | 3 | 2 | 58.88% |
| 16,777,216 | 9,922,500 | 2 | 4 | 59.14% |
| 268,435,456 | 159,468,750 | 1 | 6 | 59.41% |
| 4,294,967,296 | 2,562,890,625 | 0 | 8 | 59.67% |

The rate proof is in [InterleavedCapacity](../../FTQCLean/Stabilizer/Concatenation/InterleavedCapacity.lean)
and [InterleavedFrontier](../../FTQCLean/Codes/Quantum/Hamming/InterleavedFrontier.lean).
The key theorems are `CSSCode.greatest_interleavedRate`,
`CSSCode.length_dvd_of_optimal` and `CSSCode.Width.greatest_rate`.

## What makes the converse possible?

**Exact distances.** The original product lower bound treats each
component by its smaller sector distance. In fact for every choice
of logical bases,
$$d_X=\prod_i d_{X,i},\qquad d_Z=\prod_i d_{Z,i},\qquad
d=\min(d_X,d_Z).$$
For example, alternating components with distances $(2,1)$ and
$(1,2)$ gives distance $2^j$ after $j$ pairs. Multiplying their
individual quantum distances would give only 1.

For the upper bound, tensor a pair of logical X words. The resulting
word satisfies all Z checks because the Z check space is contained
in the dual tensor code of the two Z check spaces. A tensor of the
corresponding conjugate Z words has odd pairing with this word.
Thus it remains nontrivial for *any* choice of basis. Exchange X and
Z for the second bound. This is `CSSCode.tensor_logical` and
`CSSCode.distances_iterate` in
[InterleavedTensor](../../FTQCLean/Stabilizer/Concatenation/InterleavedTensor.lean).
The [basis extension](../../FTQCLean/Stabilizer/CSSBasisExtension.lean)
also permits a prescribed minimum X word and a prescribed minimum Z
word to occur in a common logical basis, including when they commute.

**Counting checks.** On enlarging a region by one qubit, the dimension
of supported X logical classes rises by at most one. Combining this
with CSS cleaning gives $k+d_X+d_Z\le n+2$ for $k>0$ without a
nondegeneracy assumption. Then $d-1\ge\lceil\log_2 d\rceil$ for
positive integer $d$, and the two output requirements consume at
least $s$ independent checks summed over the components. See
[CSSAsymmetricSingleton](../../FTQCLean/Stabilizer/Bounds/CSSAsymmetricSingleton.lean)
and [InterleavedConverse](../../FTQCLean/Stabilizer/Concatenation/InterleavedConverse.lean).

**Where size enters.** Write $r=1-1/(m-1)$ and $p=(1-1/m)/r$.
A rank-$j$ component of length below $m$ has rate at most $r^j$,
by Bernoulli's inequality. At length $m$ it has rate at most $p r^j$.
Fewer than $m^{t+1}$ physical sites allow at most $t$ components of
full length. The resulting upper bound $p^t r^s$ agrees exactly with
the mixed construction on the indicated range. See
[InterleavedWidth](../../FTQCLean/Stabilizer/Concatenation/InterleavedWidth.lean)
and [InterleavedIceberg](../../FTQCLean/Codes/Quantum/Hamming/InterleavedIceberg.lean).

## The smallest block at fixed positive rate

Fix an integer $c\ge2$. Let $L=\lceil\log_2 D\rceil$. Among all
interleavings at distance at least $D$, encoded rate at least
$1-1/c$, and component lengths at most $2cL$, the minimum length
$N_*$ satisfies
$$\log_2 N_* \sim L\log_2 L.$$
The leading constant is exact. For example $c=2$ guarantees at
least half of the qubits are logical, with components of length
$4L$. This theorem allows $D$ to grow and fixes $c$.

The simple upper construction uses $L$ Iceberg levels of length
$2cL$. It encodes $(2cL-2)^L$ qubits in $(2cL)^L$ sites.
Bernoulli's inequality gives rate at least $1-1/c$.

For the lower bound, put $w=\lfloor\log_2 L\rfloor$ and
$v=\lceil\log_2(w+1)\rceil$. When components have length at most
$AL$ and the redundancy is at most $C$ times the number of logical
qubits, the following finite estimate holds.
$$
Lw\le \lfloor\log_2 N\rfloor + L(AC+1)(v+1).
$$
A large component of X distance at least three has at least a
logarithmic number of independent checks, by the library's degenerate
CSS Hamming bound. The proof separates such components from short
ones at a chosen scale and bounds the contribution of each to the
logarithm of the distance. The finite correction is lower order.

See `CSSCode.Length.lower`, `log_lower`, `feasible` and `minimum_scaling`
in [InterleavedLength](../../FTQCLean/Codes/Quantum/Hamming/InterleavedLength.lean),
[InterleavedScaling](../../FTQCLean/Codes/Quantum/Hamming/InterleavedScaling.lean)
and [InterleavedOptimum](../../FTQCLean/Codes/Quantum/Hamming/InterleavedOptimum.lean).

## Two comparisons with stored codes

For the specific Yamasaki–Koashi Hamming sequence with $r_i=i+3$
starting at $i=0$, the distance is exactly $3^J$ after $J$ levels.
Its rate is at most $1/7$ after the first level. At equal target
distance, its block length eventually exceeds every fixed power of
the Iceberg construction's block length. This is an asymptotic
comparison. At small $D$, an individual Hamming block can be much
smaller. The proof is in
[InterleavedHamming](../../FTQCLean/Codes/Quantum/Hamming/InterleavedHamming.lean).

A separate finite improvement replaces the first two Hamming
levels, [[105, 7, 9]], by the existing bicycle code [[90, 8, 10]].
For *every* remaining suffix of Hamming levels, physical length is
multiplied by $6/7$, logical count by $8/7$ and distance by $10/9$.
This saves **25% of physical qubits per logical qubit** at full
capacity. The individual bicycle component is larger than either of
the two components replaced. See `BinaryHamming.Bicycle.comparison`
and `overhead` in
[InterleavedBicycle](../../FTQCLean/Codes/Quantum/Hamming/InterleavedBicycle.lean).

The [Zhao Table A1 code](zhao-1152.md) gives an exact
$[[1152^j,580^j,12^j]]$ family. A full block at the shallowest
depth reaching $D\ge1$ uses between $D^\alpha$ and
$(288/145)D^\alpha$ physical qubits per logical qubit, with
$\alpha=\log_{12}(288/145)\in(0.276,0.277)$. The exact minimum
number of physical qubits for a batch of $B$ logical qubits, among
all mixtures of independent blocks of this family, is
$$1152^j\lceil B/580^j\rceil,\qquad j=\lceil\log_{12} D\rceil.$$
A deeper block uses more sites than enough shallow blocks to replace
it. For $D=144$ a full block needs 1,327,104 sites for 336,400
logical qubits. One more logical qubit doubles the cost.
[InterleavedBatch](../../FTQCLean/Stabilizer/Concatenation/InterleavedBatch.lean)
and [ApmZhaoTower](../../FTQCLean/Stabilizer/GroupAlgebra/Apm/ZhaoTower.lean)
give the converse and attainment.

## Reproduction and limits

Run the following in the repository root.

```sh
lake build FTQCLean.Codes.Quantum.Hamming.InterleavedBicycle FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoTower
lake env lean tests/InterleavedWidth.lean
lake env lean tests/InterleavedSizing.lean
```

The optima are specific to CSS interleaving with the constraints
stated above. The width formula leaves the range below
$m^{\max(u,v)}$ open. No gate schedule, decoding speed or noisy
extraction threshold follows from these ideal memory parameters.
In particular the single-check layers alone have quantum distance
one, and the Iceberg components alone have distance two.
