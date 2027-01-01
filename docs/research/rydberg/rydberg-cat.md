# Permutation cats for a CSS memory on a reconfigurable array

This note describes one construction and its noise model. The target is
an arbitrary binary CSS code specified by generator matrices $A,B$ with
$AB^{\mathsf T}=0$. Dependent generators, different weights, padding
and either number of check rows are allowed. The circuit measures both
banks in one round, with no intermediate measurement or rejection.

## What to look at first

* [The complete measurement](../../../FTQCLean/Machine/Transport/Cat/Instrument.lean)
  proves `AtomArray.Transport.Cat.Instrument.projective` for every input matrix
  and every syndrome. The underlying flat circuit and array resources are in
  [`Cat.Array`](../../../FTQCLean/Machine/Transport/Cat/Array.lean).
* [`Cat.Contacts.correct`](../../../FTQCLean/Machine/Transport/Cat/Readout.lean)
  proves exact correction on every branch of any number of noisy rounds
  with fewer than $d/2$ charged faults. $d$ is the CSS code distance.
  An ideal terminal syndrome is included in the quantum recovery.
* [`Design.threshold`](../../../FTQCLean/FT/Gadget/PermutationCat/Memory.lean) bounds the
  probability of a set of charged faults admitting **any** bad record.
  [`Execution.traceDistance_le`](../../../FTQCLean/FT/Gadget/PermutationCat/Channel.lean)
  treats coherent interference between fault sets with the same observed
  record and final bath basis state. These results use different hypotheses.
* [`Cat.Perturbations.traceDistance_le_sectors`](../../../FTQCLean/Machine/Transport/Cat/Perturbations.lean)
  proves the coherent bound for a concrete noisy circuit under local
  unitary errors. Its inputs include no global fault-path inequality.
* [`Cat.Bath.traceDistance_le_sectors`](../../../FTQCLean/Machine/Transport/Cat/BathCircuit.lean)
  allows a common environment in all gate perturbations, including
  separate noise before the contacts and after each contact matching.
* [`Timeline.Plan.traceDistance_le_sectors`](../../../FTQCLean/Machine/Transport/Cat/Budget.lean)
  covers every cell of the array during gates, moves and waits. The budget
  is the sum of the local strengths at a decoder tag in one round.
* [`Echo.Compiled.traceDistance_le_sectors`](../../../FTQCLean/Machine/Transport/Array/EchoEvolution.lean)
  treats arbitrarily large reversible transport phases, imperfect
  refocusing and a noisy return after the detector bits are recorded.
* [`Rail.Device.traceDistance_le_sectors`](../../../FTQCLean/Machine/Transport/Rail/Device.lean)
  allows different outbound and inbound common phases on each pair.
  It accounts for partner faults and reuse through the whole round.
  [`Rail.realize`](../../../FTQCLean/Machine/Transport/Rail/Scale.lean)
  supplies an array, motion plan and control code for this theorem.
  [`Rail.Compiled.fixed_local_budget`](../../../FTQCLean/Machine/Transport/Rail/Rates.lean)
  separates local errors from residual errors during long travel.
  [Coherent bath dynamics](#bath-dynamics-conditioned-on-all-pair-excitations)
  conditioned jointly on every pair excitation count are also covered.
* [`Rail.Stencil.realize`](../../../FTQCLean/Machine/Transport/Rail/Stencil.lean)
  compiles signed patterns that also cancel gradients and higher
  spatial moments. [Two constructions](#two-all-order-choices-of-seats)
  give explicit small-order patterns and near-quadratic asymptotic width.
* [`Process.destructive_distance`](../../../FTQCLean/FT/Gadget/PermutationCat/Destructive.lean)
  uses a single final measurement of each data bit and classical processing.
  It bounds logical Z readout error jointly with an entangled reference.

## Reading the fault-tolerance claim

For comparison, let $W$ bound the row weights and let $d$ be the
distance of the input CSS code. The first three rows below concern
the same seven-comparison circuit. The fourth gives a sufficient
physical condition for applying the third.

| Question | What is certified | What the statement assumes |
| --- | --- | --- |
| Can we prepare every width? | [Seven permutations](../../../FTQCLean/Classical/LDPC/PermutationExpansion.lean) suffice at every width. At least $7/8$ of ordered seven-tuples work. | The existence proof gives no efficient deterministic finder. |
| Which fault sets are correctable? | [Fewer than $d/2$ charges](../../../FTQCLean/Machine/Transport/Cat/Readout.lean) suffice, including correlated damage inside each charge. | A minimum-cost explanation of the complete record and an ideal terminal syndrome for quantum recovery. |
| What survives coherent interference? | [The trace error](#a-sharper-estimate-for-the-same-circuit) is at most $3(\exp(Mu z^d)-1)$ for $M$ spacetime nodes. | The per-tag bound on the integrated perturbations, a sector degree bound and $k=8W$ locations per node. |
| When can growing travel times fit that budget? | [Smooth collective fields](#coherent-fields-with-a-finite-spatial-scale) can be separated from the residuals with a signed row of atoms. | A bound on the spatial derivatives of the integrated field and on the remaining noncollective errors along the path. |

For a classical logical Z result the
[destructive variant](#destructive-logical-z-measurement) needs only
the X-sector distance and replaces the terminal syndrome by individual
data measurements. It does not deliver an encoded output state.

## Construction and cost

Let $W>0$ cover every row weight. At each check use $W$ Bell pairs.
One qubit of each pair is an output arm, the other a reference. Pick seven
permutations $p_j$ on the arms. Compare reference $i$ to arm $p_j(i)$
for every $j$. For the first six comparisons write both bits by CNOT
into a zero flag. Stagger the reference writes by a cyclic shift on six
indices. In each of these six layers, every output and every reference
has a distinct target. The last comparison writes directly into the
reference. The flags and final references are measured in the Z basis.

| Resource per row | Cost |
| --- | ---: |
| Output arms | $W$ |
| Additional ancillas | $7W$ |
| CNOTs through verification | $W+12W+W=14W$ |
| Two-qubit matching layers through verification | $8$ |
| Postselection | None |

The circuit proofs are [`gate_count`, `branch` and `branch_cat`](../../../FTQCLean/Machine/Transport/Cat/Circuit.lean).
The matching count excludes the data contacts, single-qubit gates and movement.
Use one distinct arm per nonzero entry of a row. For each column schedule
its nonzero entries in distinct slots, first CNOTs for $A$, then CZs
for $B$. All arms can be measured in X at the end. No conflict coloring
of the row graph is needed. Use positive column bounds $c_X,c_Z$.
For $n$ data and $m_X,m_Z$ rows the simultaneous register size and
number of matchings are

$$
N=n+8W(m_X+m_Z),\qquad S=8+c_X+c_Z.
$$

`Cat.Array.exists_plan` proves existence at all widths. `Cat.Array.realize`
takes the library's `Zoned` machine and a move allowance $v t^e$ with
positive integer $e$. For spacing parameter $u$ choose an integer
$h\ge t_{\rm move}$ with $6u\,2^{e-1}\le v h^e$.
For $N>0$ the footprint has at most $72\,4^e N$ points and all atoms
return to the given layout. With $t=e\lceil\log_{4^e}N\rceil$, the
implementation has at most $S(48(t+1)+5)+7$ machine steps and elapsed time $H$
satisfying

$$
H^{2e}\le \mathop{\rm roundScale}(\mathrm{params},e,h,S)^{2e}\,4^e N .
$$

A growing movement clock separates a threshold per charged location from
a threshold per unit time. The theorem does not assert that the error of
a long move or wait stays uniformly small.

## Why every width works

Write $R(U)=U\cup\bigcup_j p_j(U)$. The sufficient condition is

$$
 |R(U)\setminus U|\ \ge\ \min\{|U|,(W-|U|)/2\}\quad\text{for every }U.
$$

[`PermutationExpansion.seven_good_count`](../../../FTQCLean/Classical/LDPC/PermutationExpansion.lean)
proves that at least $7/8$ of ordered seven-tuples satisfy this condition
both forward and backward. The proof uses exact finite binomial ratios.
For a boundary of size $a<k=|U|$ with $2k+a\le W$, the union estimate is

$$
\binom{W-k}{a}\binom{k+a}{k}^{7}\big/\binom Wk^{6}.
$$

It suffices to consider the largest admissible $a$. At fixed $k$
the worst case is $W=3k-1,\ a=k-1$, with bound
$(3/4)^{k-1}/64$. Look backwards from the unreached points to handle
the other cuts. The expansion test is decidable by finite enumeration.
No efficient uniform certification algorithm is claimed. For bounded
check weight the choice can be made once and reused in every row and round.

## Why distance survives

A reference charge can spoil its Bell preparation and all comparisons
at that reference. Each output-side CNOT has a separate charge. Its
fault can corrupt its flag and change its control together. Consider
two computational trajectories with the same observed flags. A changed
output is paid for once. Its differing values before and after the faulty
gate also witness both sides of the comparison. When the gate leaves its
output unchanged, the same fault can instead be assigned to the faulty
comparison. [`Consistent.same_record`](../../../FTQCLean/FT/Gadget/PermutationCat/Cat.lean)
uses expansion to pay for all remaining minority outputs. The Hamming
difference modulo a global complement costs at most the size of the
**union** of the two fault sets.

The global complement acts as a stabilizer on the data. A separate
minimum-cost decision on each cat can double the cost. Retaining its
random flags and comparing histories subject to all detector constraints
avoids that loss. [`CatMeasurement`](../../../FTQCLean/Machine/Transport/Cat/Measurement.lean)
also gives the stand-alone filter result. For the quantum memory the
decoder sees the flags and row parities in every round and one terminal
syndrome. It minimizes a count of charges with this transcript in each
CSS sector, with fixed tie breaking. There is no assumption of efficient
classical decoding.

The support reduction has three parts.

1. [`Machine/Transport/Cat/Noise.lean`](../../../FTQCLean/Machine/Transport/Cat/Noise.lean) and
   [`Machine/Transport/Cat/Batch.lean`](../../../FTQCLean/Machine/Transport/Cat/Batch.lean) permit
   arbitrary joint matrices on the union of the specified faulty wires
   at each factory cut. A clean row flip symmetry is retained even if
   other rows are noisy.
2. A data charge exposes that qubit and its partner arms in both banks.
   [`Machine/Transport/Cat/Exposure.lean`](../../../FTQCLean/Machine/Transport/Cat/Exposure.lean)
   pushes interleaved contact faults to the end within this region.
   [`Machine/Transport/Cat/Readout.lean`](../../../FTQCLean/Machine/Transport/Cat/Readout.lean)
   contracts the resulting measured state. The Pauli span accounts for
   measurement toggles and data errors on the same charge.
3. [`FT/Gadget/PermutationCat/Kraus.lean`](../../../FTQCLean/FT/Gadget/PermutationCat/Kraus.lean) and
   [`FT/Gadget/PermutationCat/Memory.lean`](../../../FTQCLean/FT/Gadget/PermutationCat/Memory.lean)
   extract an actual history witnessing any violation of a linear
   constraint. On a good set, every corrected branch on the code equals
   a scalar times its projector. The scalar is independent of the
   logical input. This remains true for sums in the response subspace.

With no faults the flags fix an arm string in each row up to complement.
The virtual frame removes its Pauli byproduct and adjusts the Z reports
for the earlier X contacts. Summing the corrected raw outcomes for
syndrome $\sigma$ gives exactly $P_\sigma\rho P_\sigma$, including
the case $P_\sigma=0$. This selective identity uses completeness of the
actual measurement and holds even on inputs outside the code.

## Two noise bounds

Use $T$ rounds, $M=T(n+m_X+m_Z)$ spacetime gadgets, and let
$w,c$ bound all row and column weights in either matrix. Define

$$
 \Delta=(\lfloor wc/2\rfloor+2(w+1)-1)\max\{\lfloor wc/2\rfloor,2c,2\}.
$$

For one sector there is one vertex for each data qubit and each check
in each round. Adjacency means sharing a detector. Each detector has
at most $\lfloor wc/2\rfloor+2(w+1)$ incident gadgets, and a gadget
influences at most $\max\{\lfloor wc/2\rfloor,2c,2\}$ detectors. The
factor of two in the overlap count follows from commutation. A pair of
X and Z rows with a common qubit must have a second one. Double counting
these incidences thus bounds the number of opposite rows touching a row
by $\lfloor wc/2\rfloor$. With unequal bounds the bit sector uses
$\lfloor w_Z c_X/2\rfloor$ for the detector and
$\lfloor w_X c_Z/2\rfloor$ for the spreading gadget.
The X bank precedes the Z bank. The
time offset of a spreading check consequently differs between the two
sectors.

### Stochastic locations

Elementary faults need only satisfy a local stochastic upper bound,
allowing correlations. Map each relevant elementary fault to one charge.
The sum of rates mapping to any one charge is at most $\varepsilon$.
Each gadget has space for $K=8W$ charges. Set $L=e\Delta$,
$q=2eK\varepsilon$, with $e=\exp(1)$ here. For $d\ge1$
and $L^2 q<1$, the probability of any uncorrectable support is at most

$$
 \frac{2M}{L-1}
 \frac{L^d q^{\lceil d/2\rceil}
       +L^{d+1} q^{\lceil(d+1)/2\rceil}}{1-L^2q}.
$$

[`GadgetRecords.witness`](../../../FTQCLean/FT/Decoding/GadgetRecords.lean)
splices explanations on a connected component. A failure needs at least
$\lceil\max\{d,j\}/2\rceil$ faults among at most $Kj$ charges
on $j$ connected vertices. [`BlockPeierls`](../../../FTQCLean/FT/Counting/Peierls/BlockPeierls.lean)
counts these without making a vertex for every elementary location.
The bound vanishes when $M(L\sqrt q)^d\to0$ for fixed $L,q$.
Its constants are sufficient bounds. They should not be used as
estimates of experimental performance.

### Coherent amplitudes

Let $V_F(y)$ be a corrected vector for fault set $F$, with fixed
measurement record and final environment index $y$, for a normalized
encoded input with arbitrary finite reference. The actual reduced output
is formed by summing over $F$ coherently, then tracing out $y$.
Assume normalization and the [exact amplitude mask condition](../../../FTQCLean/FT/Noise/Models/AmplitudeMasks.lean)

$$
 \sum_y\left\|\sum_{F:F\cap S=U} V_F(y)\right\|^2
 \le \eta^{2|U|} \qquad (U\subseteq S).
$$

Here $S$ is any set of elementary locations. This is a condition on
a sum with both prescribed faults and prescribed ideal locations.
A bound only on sums over supersets would require a separate conversion.
The common final index permits memory in the bath. Support in the physical
response space and the norm bounds must still be justified for the noise
in question.

[`AmplitudeMasks.dilation`](../../../FTQCLean/FT/Noise/Models/AmplitudeChoice.lean)
gives a sufficient condition on a finite dilation. Include each elementary
location once in a fixed order. In the interaction frame let $U_i$ be
its joint unitary perturbation, with $\|U_i-I\|_{2\to 2}\le\eta$.
Use a normalized input and an isometric final decomposition into records.
In an exact restriction, each specified fault inserts $U_i-I$, each
specified healthy location inserts the identity, and all unrestricted
locations retain $U_i$. Noncommuting products and a shared bath are
allowed. This proves the norm condition independently of the support
argument, which must use the same expansion.

Take a common graph of both sectors with degree at most $D=2\Delta$.
Let $k$ bound the number of elementary locations at any one gadget
on **one** side. For $0<u<1,\ b>0,\ 0\le z<1$, if

$$
 \eta\le z b\left(\frac{u(1-u)^D}{(1+b)^{2k}}\right)^2,
$$

the recovered trace distance from the input is at most
$\exp(Mu z^d)-1$. For $D,k>0$ the choices $u=1/(D+1)$
and $b=1/(4k-1)$ maximize this sufficient budget at fixed $z$.
The power $d$ is an amplitude exponent. Comparing it to a stochastic
probability exponent requires a relation between the two noise models.

The key is to retain a **pair** of actual histories with common transcript.
For each sector the chosen explanation is no costlier on a union of active
components than either of those two histories. If the first history
disagrees logically with the decoder, the second can pay for the
decoder's share of the distance witness. This works even when both
histories have the same logical error. A centered measurement test
annihilates pairs where both operators are scalar on the code.
[`PairedRecords`](../../../FTQCLean/FT/Decoding/PairedRecords.lean)
and [`FT/Gadget/PermutationCat/Pairs.lean`](../../../FTQCLean/FT/Gadget/PermutationCat/Pairs.lean)
supply these witnesses to the library's
[`SyndromeTransfer`](../../../FTQCLean/FT/Decoding/SyndromeTransfer/LocalStochasticLaw.lean)
complex cluster sum. The proof sums all distant faults before taking the
norm, including when the measurement selects particular decoder reports.

### A sharper estimate for the same circuit

For an instrument that remains contractive on **every** input under the
mixed gate choices above, use the graph of each sector separately.
[`Process.traceDistance_le_sectors`](../../../FTQCLean/FT/Gadget/PermutationCat/Pinching.lean)
gives the following alternative. If

$$
  \eta\le z b\left(\frac{\sqrt{u(1-u)^\Delta}}{(1+b)^k}\right)^3,
$$

the trace distance is at most $3(\exp(Mu z^d)-1)$. The tradeoff is a
factor of three in the error estimate. For $\Delta,k>0$, maximizing the
two independent factors gives $u=1/(\Delta+1)$ and $b=1/(3k-1)$.
The sufficient strength thus scales as $1/(k\Delta^{3/2})$ at fixed
$0<z<1$, improving the earlier $1/(k\Delta^2)$. Both estimates are
available on the concrete circuit below.

Here is why the two decoders can be separated even for coherent amplitudes.
Label a bit string by its coset modulo the X stabilizers. In every branch
matrix, keep only entries whose row and column labels agree. This operation
is called pinching. It is used solely in the proof. A mixed instrument
remains contractive after pinching because it can be applied to each
orthogonal input slice and restricted to the corresponding output slice.

Write $W$ for the original paired test weight and $B$ for the paired
weight after pinching both amplitudes. A trajectory with correct X
decoding is unchanged by pinching. Consequently $(W-B)/2$ satisfies
the same mask estimate and vanishes unless at least one history has an
X discrepancy. A trajectory with correct Z decoding becomes scalar on
the code after pinching, so $B$ itself vanishes on a centered test
unless at least one history has a Z discrepancy. Each test now involves
just one decoder. On every union of active components both histories
separately pay for its selected corrections. This doubles the available
charge per selected vertex in the cluster estimate. Recombining the
two tests costs $2+1$ in the final bound.

### Destructive logical Z measurement

For readout in a fixed basis one can dispense with the entire ideal
terminal stabilizer measurement. Measure all data qubits in the Z basis,
obtaining $x$. Feed $Bx$ into the bit decoder as its terminal check
word. For the estimated bit displacement $\widehat e$, return the coset
of $x+\widehat e$ modulo the X stabilizer space. The full quotient
label is convenient. On codewords only cosets inside the kernel of $B$
occur, so an independent logical basis can be assigned classically.

The identity [`Design.readZ_exact`](../../../FTQCLean/FT/Gadget/PermutationCat/Destructive.lean)
holds for any state just before the final step. In a nonzero recovery
matrix entry, the column word fixes the Z syndrome and the X correction
shifts its coset by the corresponding decoded amount. Completeness of
the correctors then gives equality of the entire output state on the
classical label and the retained reference.

For encoded inputs compare a second experiment in which the label is
copied coherently *before* the noisy rounds. Both experiments have
exact amplitude masks. Paired test weights agree whenever both bit
decoders are correct, including all interference terms between such
histories. The phase decoder drops out of this comparison entirely.
[`Cat.Perturbations.destructive_distance`](../../../FTQCLean/Machine/Transport/Cat/Perturbations.lean)
therefore bounds the trace distance from the ideal joint classical and
reference output by $\exp(Mu z^{d_X})-1$ under the sharper single-sector
budget. Only the X distance $d_X$ is required. This use of the trace
distance includes changes to probabilities and to conditional reference
states with their outcome weights. The terminal bit measurements are
ideal. The result concerns a destructive readout and supplies no
remaining quantum data block.

### Shared bath

[`Process.ofMemory`](../../../FTQCLean/FT/Gadget/PermutationCat/Bath.lean) allows the
bath to stay active across rounds. The initial bath vector is fixed,
normalized and independent of the data and reference. The noisy row acts
on the data and bath together. Its matrix blocks between bath basis
states must meet the same support conditions as a row on the data alone.
Mixed substitutions must be contractive on all data-bath vectors. These
conditions give the threshold above with no dimension factor. Intermediate
bath indices appear in the proof only as sums of amplitudes. The classical
decoder receives no bath indices. The process constructor for a sequence
of fresh instruments is `Process.ofRounds`.

For each joint perturbation $U$ the [shared-bath layer](../../../FTQCLean/FT/Noise/Models/SharedBath.lean)
allows any bath contraction $A_0$ with

$$
  \|U-I\otimes A_0\|_{2\to2}\le\eta .
$$

In particular, writing $U=\sum_P P\otimes A_P$ in the Hermitian Pauli
basis, one may choose the identity coefficient. Unitarity implies
$\sum_P A_P^\dagger A_P=I$, so $A_0$ is contractive. Free bath evolution
need not be small. This is the discrete interaction model in
[Aliferis, Gottesman and Preskill, §11, Eqs. 60–61](https://arxiv.org/pdf/quant-ph/0504218).
Their Eq. 59 is the more abstract condition that only prescribes faults
on a subset. The exact-mask argument here uses the local substitutions.

### Which physical perturbations suffice

[`Machine/Transport/Cat/Amplitude.lean`](../../../FTQCLean/Machine/Transport/Cat/Amplitude.lean)
proves contraction of each substituted instrument from the elementary
operators. [`Machine/Transport/Cat/Perturbations.lean`](../../../FTQCLean/Machine/Transport/Cat/Perturbations.lean)
supplies a specific assignment. All listed errors have $\|U-I\|_{2\to2}\le\eta$.
The order inside each cut can be chosen arbitrarily and fixed. Identity
slots are allowed.

* At the Bell cut, two errors per arm may act on the output, reference
  and all flags of that reference.
* At comparison cut $j$, one error per reference can affect the reference
  and all its flags. A second can affect output $p_j(i)$ and its comparison
  flag, which is the reference itself in the final layer.
* The contact portion has one error per data qubit after the ideal
  contact gates. Its support can include all arms coupled to that qubit
  in either bank. This is an aggregate bound for the data neighborhood.
  A uniform budget for an entire neighborhood is a stronger restriction
  than the support-only condition in `Cat.Contacts.correct`.

There are at most $k=16W$ such perturbations at a spacetime gadget.
The same reference charge can represent several elementary errors.
The proof counts individual perturbations in the norm calculation.
Different rounds can use different unitaries.

The [bath circuit](../../../FTQCLean/Machine/Transport/Cat/BathCircuit.lean)
keeps the same factory cuts and replaces the aggregate data perturbation
by a sequence. One joint perturbation for each qubit (including idles)
is allowed before the first contact and after **each** contact matching.
Each can touch that qubit, its partner arms and the shared bath.
There are at most

$$
  k=\max\{16W,1+c_X+c_Z\}
$$

elementary locations per gadget. This time count affects the amplitude
budget even though multiple faults on one data qubit in one round
require a single charge at the decoder. In the model with these
locations, the local hypotheses for $U,A_0$ suffice for both the sharper
quantum memory bound and the destructive readout bound. The last
perturbation on each data qubit can include a noisy rotation or a
bath coupling immediately before the ideal basis measurement.

The proof in [CatBath](../../../FTQCLean/Machine/Transport/Cat/Bath.lean)
takes a block of the entire noisy preparation between two bath basis
states. It belongs to the span of the preparations allowed by the
marked locations. The same holds for the interleaved contacts. The
product of the two blocks is summed over the common intermediate
index, then contracted with the observed ancilla outcome. Norm control
is proved separately on the joint instrument, before expanding any
bath indices.

This version leaves data spectators noiseless during preparation and
omits further perturbations of unused arms or flags during contacts.
The following version includes these wires.

### A noisy timeline for the checked schedule

[The compiler](../../../FTQCLean/Machine/Transport/Cat/Schedule.lean)
retains a concrete list of machine operations. `Compiled.checked`
checks the whole schedule, with the moves back to the starting layout,
using the standard machine semantics. The [timeline](../../../FTQCLean/Machine/Transport/Cat/Timeline.lean)
allocates one tick for issuing each operation and one per elapsed unit.
Its length is exactly the number of operations plus the elapsed duration.
The ideal unitary action of each operation precedes its noise slots.
For the dedicated readout interval all the slots, including the
return journey, precede an ideal measurement in this noise model.
One must separately justify that convention for the hardware.

At each tick, every [cell](../../../FTQCLean/Machine/Transport/Cat/Cells.lean)
can undergo an ordered interaction with a common finite bath. All
wires are covered. In preparation, a data cell is one spectator qubit.
Ancilla cells follow the matching, with idle flags at their reference.
During contacts a data cell comprises a qubit and all its incident arms.
The remaining ancillas also have cells. These choices let a two-qubit
gate fail jointly on both endpoints. They also permit correlated
perturbations within a larger cell. The hypothesis is an operator-norm
bound for the **whole** cell interaction against a bath contraction.

Assign each elementary coupling $\ell$ a strength $w_\ell$ and one
decoder tag $f(\ell)$ in its round. All slots on a given data qubit
share one tag. A check has one tag per reference and one per output
comparison. For a budget $\eta$ assume

$$
  \max_i \sum_{\ell:\,f(\ell)=i} w_\ell \le \eta .
$$

[`Grouped.expands`](../../../FTQCLean/FT/Noise/Models/GroupedAmplitude.lean)
proves the substitution law at this scale. Subtract the all-ideal
choice at a tag from the all-actual one by telescoping over its slots.
Each summand has one normalized difference and every other slot is
actual or ideal. The coefficients after division by $\eta$ sum to at
most one, so the substitution is contractive. The ordering for this
subtraction does not reorder the physical operators. In particular
interleaved tags can use the same bath. The zero-budget case is included.

[The resulting process](../../../FTQCLean/Machine/Transport/Cat/Budget.lean)
has **exactly** the same actual branches as the original timeline.
The bounds for quantum recovery and destructive logical Z readout
apply with $k=8W$ for seven permutations. Only the number of distinct
tags at a check enters $k$. All the waiting and repeated faults on a
tag enter the integrated strength. This is a different tradeoff from
counting every coupling in $k$ and using a uniform per-coupling norm.

### Separating gates from time

[`Plan.budget`](../../../FTQCLean/Machine/Transport/Cat/Clock.lean)
provides a sufficient local rule. Put zero error allowance on a cell
with no wires. Such an interaction acts on the bath alone and can use
its entire bath unitary as the neutral factor. For each nonempty cell
at tick $j$ allow

$$
   \gamma + \epsilon\, \mathbf 1_{\{\text{gate moment at }j\}} + a_j ,
$$

where $a_j\ge0$ can charge distinguished events such as preparation
or detector errors. The profile can leave room for larger pulse errors
than errors in a wait. Nonempty cells at a fixed tick have distinct
tags. With $D$ operations, elapsed duration $H$, and $P$ nonempty gate
moments before readout the resulting sufficient condition is

$$
   (D+H)\gamma+P\epsilon+\sum_j a_j\le \eta .
$$

[The same compiled round](../../../FTQCLean/Machine/Transport/Cat/Schedule.lean)
satisfies the bounds in the construction section and
$P\le 26+3c_X+c_Z$, with at most one further readout pulse.
Indeed each routed CZ matching costs at most one nonempty moment,
each CNOT matching at most three. There are two other sets of
Hadamards. The moves themselves are silent. Thus $P$ stays bounded at
bounded column degree. For fixed hardware parameters, bounded weights
and degrees, an exposure rate of order $N^{-1/(2e)}$ with small enough
prefactor suffices alongside a fixed positive pulse allowance. This
sufficient scaling concerns operator-norm deviations in the timeline
model. It is not a statement about a measured dephasing probability.

### Refocusing a reversible but arbitrarily large field

There is a different regime in which a long journey need not use up
the norm budget. Consider one-body phase rotations on **every** atom,
including stationary spectators. On a machine move from $p$ to $q$ of
duration $t$ assign site $i$ an unknown angle
$\theta_i(p_i,q_i,t)=\theta_i(q_i,p_i,t)$. Sum these angles along a
journey. The two computational basis states acquire opposite phases.
No estimate, common value across sites or smallness bound is required.
The field must repeat on paired legs. It can change between the
preparation stages and between rounds. The contact stage and readout
use one such field per round.

[Retrace](../../../FTQCLean/Machine/Transport/Array/Retrace.lean) takes a
one-pulse route and chooses the faster of the trips from home to the
pulse site or back. It checks the reverse path, including the
noncrossing constraints, with each leg's original duration. This can
double the step count but does not increase the original travel time.
[The echo](../../../FTQCLean/Machine/Transport/Array/Echo.lean) adds a global
Raman $X$ at the remote site after the central operation, then another
at home. Write $D$ for the product of the outbound phase rotations
and $G$ for the diagonal CZ matching or a computational readout
projector. Since $XDX=D^\dagger$ and $[G,D]=0$, the net branch is

$$
X D X G D = G .
$$

The two Hadamard layers turning CZ into CNOT stay at home. The
[compiler](../../../FTQCLean/Machine/Transport/Array/EchoProgram.lean) charges
five pulses per CNOT matching, three per CZ matching and three for the
readout trip. Empty matchings can waste some of this allowance.
[The complete array result](../../../FTQCLean/Machine/Transport/Array/EchoArray.lean)
proves the same selective ideal measurement as above, on every input,
with the same footprint and at most twice the earlier step and time
bounds. More precisely, the time bound increases by
$2(S+1)t_{\rm Raman}$, and the number of pulse opportunities satisfies

$$
P_{\rm echo}\le 45 + 5c_X + 3c_Z .
$$

This cancellation survives **noisy** refocusing in the following sense.
[Product-frame conjugation](../../../FTQCLean/Machine/Transport/Array/EchoFrame.lean)
carries the actual residual perturbations to perturbations of the
unrefocused circuit, preserving support and norm allowances on the
same shared bath. The intermediate frame can be arbitrarily far from
the identity. No physical inverse of the unknown phase is required.

[The noisy evolution](../../../FTQCLean/Machine/Transport/Array/EchoEvolution.lean)
places a residual cell layer after each unitary pulse and a detector
layer immediately before projection. In particular the two final
refocusing pulses occur **after** the classical record is made.
Let $S_y$ select the ancilla word $y$, $V$ be the noisy evolution up
to projection and $K$ insert fresh zero ancillas. If the subsequent
joint evolution is $M_y$, then the branch on data and bath is

$$
  S_z M_y S_y^\dagger S_y V K .
$$

The [return channel](../../../FTQCLean/Machine/Transport/Array/ReturnChannel.lean)
retains $y$ for decoding and traces out $z$. It allows arbitrary
unitaries on the measured ancillas and bath alone at each return
pulse. Each further bounded residual can touch one data qubit,
all measured ancillas and the bath. Taking any $z,y$ block preserves
the data support. Thus disturbances to the same data qubit during
its preparation waits, partner gates and return need only one
decoder tag in [the joint process](../../../FTQCLean/Machine/Transport/Array/ReturnProcess.lean).
Stacking all outcome amplitudes into one Euclidean vector preserves
the total probability bound under grouped substitutions. No factor
for the number of readout strings appears.

The theorems `Echo.Compiled.traceDistance_le_sectors` and
`Echo.Compiled.destructive_distance` give the sharper bounds above
with $k=8W$. For example, the sufficient uniform pulse condition is
$(45+5c_X+3c_Z)\epsilon\le\eta$, using zero on empty cells.
This permits a fixed positive pulse strength at bounded weights and
degrees, even with unbounded reversible phases per journey. It still
requires bounded *residual* errors. Additional irreversible dephasing,
time asymmetry, noncommuting fields and intercell interactions need
separate estimates. The timing model retains the measured ancillas
until discard and presumes reliable storage of the classical record.
Equipment that ejects measured atoms or prevents subsequent pulses
requires a separate hardware mapping.

[Simultaneous transport and refocusing have experimental precedent](https://eapg.mit.edu/wp-content/uploads/2022/10/Q-Processor-coherent-transport-Nature-Bluvstein.pdf#page=7).
Bluvstein et al. describe composite decoupling sequences during atom
transport in their Methods. [Ng, Lidar and Preskill](https://arxiv.org/pdf/0911.3202)
analyze fault tolerance under dynamical decoupling, including finite
pulse widths and Hamiltonian estimates for residual errors.
The result here concerns a symmetric one-body phase model, gates
commuting with the travel rotations and the explicit motion,
projection and residual-noise semantics of this compiler. It does
not derive pulse errors from laboratory Hamiltonians.

### Paired transport without a time symmetry

A second construction uses a resource the echo avoids, a partner
atom for each primary during a long trip. It trades additional atoms and
local gates for a different noise assumption. On each leg the two atoms
of a pair experience the same integrated $Z$ rotation. Its angle can
be arbitrarily large and can differ across pairs, across visits and
between the two legs of a single visit. Even a spatially uniform but
time varying detuning can violate the echo assumption while meeting
this one. Pairwise agreement can fail if motion through a spatial
gradient gives the two atoms different phases.

Initialize a secondary qubit in $|1\rangle$ and apply a CNOT from
the primary. The two words $|01\rangle,|10\rangle$ acquire phase one
from $D(\theta)\otimes D(\theta)$ with
$D(\theta)=\operatorname{diag}(e^{i\theta},e^{-i\theta})$.
A CZ between two primaries is diagonal and commutes with encoding.
Uncompute after returning. [Rail.encoded_gate](../../../FTQCLean/Machine/Transport/Rail.lean)
proves the result on the complete fresh input space, including
spectators. A readout projector on the primary rails also commutes
with the encoding. The [detector proof](../../../FTQCLean/Machine/Transport/Rail/Detector.lean)
records the actual word at the turnaround. The final states of the
partners and the measured atoms go to the partial trace.

The physical challenge is leakage out of the two-dimensional space
after an imperfect encoding. For example, $|00\rangle$ acquires phase
$e^{2i\theta}$. There is no small-angle bound for this phase. The
[control argument](../../../FTQCLean/Machine/Transport/Rail/Control.lean)
first moves errors through gates on the **full** Hilbert space of
the array. Each gate preserves the algebra supported on the paid
primary cells and their assigned partners. This is true of a product
rotation even on a leaked pair. After the perturbations have moved,
the ideal sequence can be evaluated on fresh partners.

A further issue is reusing partners that can already be faulty.
The [reuse condition](../../../FTQCLean/Machine/Transport/Rail/Stock.lean)
requires that if a partner is charged in one use, its primary in every
other use is also paid. For a fixed fault set, let $Z$ consist of
all partners assigned to any paid primary. Each nonzero trajectory
of the secondary register is still fresh outside $Z$. Any word
differing from the fresh input only on $Z$ is obtained by an $X$
operator supported on $Z$, so these differences enter the same
support argument as gate faults. The trajectories are a coherent
resolution of the identity. There is no physical selection for a
successful return to the subspace.

[The assignment](../../../FTQCLean/Machine/Transport/Rail/Allocation.lean)
for seven comparisons has nine stages, eight in the factory and one
covering all contacts and readout.

| Primary | Number of partners | Use |
| --- | ---: | --- |
| Data qubit | 1 | All stages |
| Output arm | 9 | One per stage |
| Each of the seven records per arm | 2 | One when written by the arm, one otherwise |

Thus the entire register has $2n+31W(m_X+m_Z)$ atoms. There is no
partner refresh inside the round. At each tick the
[physical cells](../../../FTQCLean/Machine/Transport/Rail/Program.lean)
include the present primary wires and *all* partners of the charge,
including dormant ones. The common bath can couple to every cell.
The norm budget is for each whole cell, so adding atoms can increase
the norm even if individual atom error rates are unchanged.

[Rail.Device](../../../FTQCLean/Machine/Transport/Rail/Device.lean)
proves the same memory and destructive-readout estimates at $k=8W$
for any control sequence meeting the stage certificates in
`Rail.Program`. The sum of the strengths at a tag includes the
preparation of the partners, encoding and decoding errors, exposure
between pulses and any imperfections in the large common rotations.
The field and control sequences can change between rounds. As with
the echo results, large uncompensated errors outside the specified
intervals and a fixed nonzero residual rate over growing travel times
are outside the conclusion. Leakage here means leaving the two
dual-rail words within the qubit Hilbert space. Atom loss and population
of additional atomic levels require a further model.

### A concrete compiler and error budget for the paired array

[Rail.realize](../../../FTQCLean/Machine/Transport/Rail/Scale.lean)
constructs a single schedule that works for *every* choice of the
matched phases. It includes spectators in the collision, blockade and
motion checks. An output arm and its nine partners occupy ten
positions in a row of sixteen cells. A smaller family uses a subset.
A [local round trip](../../../FTQCLean/Machine/Transport/Rail/Layout.lean)
brings the selected partners close enough for one matching of CZs.
Two Raman layers on the targets turn it into the encoding CNOT.
Every atom returns home before the long trip.

The long trip [routes entire rows](../../../FTQCLean/Machine/Transport/Array/Rigid.lean).
The assignment never permutes the four low column bits.
[Fixed separation](../../../FTQCLean/Machine/Transport/Rail/Compiler.lean)
holds at each intermediate machine configuration, on both legs. A
[final approach](../../../FTQCLean/Machine/Transport/Rail/Matching.lean)
moves only selected primaries by two grid units. This is a short,
unprotected motion. After the primary CZ the schedule undoes the
approach, returns the rows, and uncomputes the encoding locally.
For the detector [all rows travel together](../../../FTQCLean/Machine/Transport/Array/Excursion.lean)
and only the ancillary primaries are measured. This uses the model's
ability to address a subset inside the readout region. An apparatus
that measures every atom in that region would need a different
readout route.

[Rail.Program.projective](../../../FTQCLean/Machine/Transport/Rail/Instrument.lean)
proves the exact selective map $P_\sigma \rho P_\sigma$ for any input
matrix in the absence of residual errors. It first proves a matrix
identity for each raw outcome and then sums out **both** the final
partner word and the final state of the measured register. The Pauli
frame only uses the bits recorded by the detector.

For the seven comparisons use $M=\max(64,8N)$,
$q=\lceil\log_{4^e}M\rceil$ and $t=eq$. In the same motion model the
footprint has at most $72\,4^e M$ points. The step allowance
$S(48(t+1)+5)+7$ still suffices on this **larger** grid. A long
matching saves the routing stages for four low bits. In elapsed
time units let $C$ sum the movement clocks at these four scales.
With $H_0$ the single-rail allowance [roundTime](../../../FTQCLean/Machine/Transport/Cat/Array.lean)
on that grid, the bound for elapsed time $H$ is

$$
H + (16 S - 6) C + 2 c_Z t_{\rm Raman}
\le H_0 + 2(S+1)(t_{\rm Rydberg} + 2t_{\rm Raman}).
$$

The more precise identity in `time_account` is for the allowances.
There are $80+9c_X+7c_Z$ unitary pulse slots and one detector. The
number of atoms, the grid footprint and the number of clock slots
are distinct resources.

[Rail.Compiled.fixed_local_budget](../../../FTQCLean/Machine/Transport/Rail/Rates.lean)
connects this schedule to the noisy device. Each move costs one
residual slot plus its duration in slots. Each pulse is assigned one
slot for its integrated error. There is also an
entry slot at each stage and a slot on each side of the detector.
Allow the following additive envelope for each cell.

| Where | Residual strength per slot |
| --- | ---: |
| Long flight | $\gamma / 2^q$ |
| Short motion, entry or detector | $\gamma / 2^q + \delta$ |
| Unitary pulse | $\gamma / 2^q + \delta + \epsilon$ |

A sufficient condition for the per-tag bound $\eta$ is

$$
\mathop{\rm tickScale}\gamma + \mathop{\rm localLimit}\delta
+ (80+9c_X+7c_Z)\epsilon \le \eta .
$$

Both constants are independent of $N$ for fixed machine parameters
and column bounds. The [paired field](../../../FTQCLean/Machine/Transport/Rail/Phases.lean)
can vary arbitrarily in time, independently for each pair, at no cost
in this inequality. Parked partners can also accumulate arbitrary
single-qubit $Z$ phases. A scalar convention removes the phase
of the fresh parked word on every branch. Fixed relative positions
do **not** imply equal phases. Differential dephasing, including
possible gradients along the row, is a residual error. Its permitted
strength per long slot decreases with array size.

### Bath dynamics conditioned on all pair excitations

The matched-phase assumption can be expressed without a classical
random field. For a computational word $x$ on the complete array,
write $z(0)=1,z(1)=-1$. At the current pairing, associate one charge
to each secondary atom $b$,

$$
q_b(x)=
\begin{cases}
z(x_b)+z(x_i) & b\text{ is paired with }i,\\
z(x_b) & b\text{ is dormant}.
\end{cases}
$$

During a long transfer slot allow the interaction

$$
|x\rangle\otimes|\xi\rangle
\longmapsto |x\rangle\otimes V_{q(x)}|\xi\rangle .
$$

Each $V_q$ is an arbitrary unitary on the persistent bath. It can
depend on the **entire** charge vector. The matrices for successive
slots or different vectors need not commute. The model includes a
bath storing information about leaked pairs, and phases from
interactions between charges on different rows. It excludes a bath
that can distinguish the two codewords of an intact pair, or that
flips those codewords. Such perturbations still need to be charged.

The [interpolation proof](../../../FTQCLean/Machine/Transport/Rail/Collective.lean)
uses the finite set of charge vectors realized by the register.
Characters $\exp(i t\cdot q)$ separate any two distinct vectors. A
product of normalized differences isolates each vector on this
finite set. Thus every bath matrix element lies in the span of the
old matched-phase controls, up to their scalar convention. The
expansion is only a device for the support proof. We never sum
coefficient norms.

[Rail.Device.component](../../../FTQCLean/Machine/Transport/Rail/Device.lean)
checks each term through the entire round, including a noisy
post-detection return. The permitted responses are closed under
linear combinations. The norm estimate instead uses unitarity of
the physical interaction before expansion.
[Rail.Compiled.expose](../../../FTQCLean/Machine/Transport/Rail/Rates.lean)
puts these couplings at every long flight slot of the same schedule.
The residual rates are definitionally unchanged. Hence this model
has the same two trace-distance bounds and no bath-dimension
penalty. The bath is finite, initially independent of the protected
state and may persist across all rounds.

### Canceling spatial gradients during motion

A pair removes the constant part of a longitudinal field. Four
atoms can also remove a slope. Put the primary at zero and three
partners at offsets $a,b,a+b$ with fresh bits $1,1,0$. CNOTs from
the primary prepare $|0110\rangle$ or $|1001\rangle$. For either
word the accumulated phase vanishes whenever

$$
f(0)-f(a)-f(b)+f(a+b)=0.
$$

Here $f$ is the angle in $\exp(i f Z)$ on this line of the array.
A different affine function works at every slot and on every row.
There is no cancellation requirement between the two directions of
a move. Rotation pulses, close approaches and state preparation
still count in full.

The [general construction](../../../FTQCLean/Machine/Transport/Rail/Stencil.lean)
uses $m$ partners per reuse class. For a primary with reuse class
$i$, its active partners have positive integer seats $d_{ib}$ and
fresh bits $w_b$. A stencil of order $k$ satisfies

$$
p(x)+\sum_{b=1}^m (-1)^{w_b} p(x+\delta d_{ib})=0
$$

for every real polynomial of degree below $k$. All seats of a given
primary, including seats in **different** reuse classes, must be
distinct. This keeps the noise accounting for dormant atoms intact.
The actual horizontal offsets are $3d_{ib}$ in the machine units.
`Stencil.trajectory` proves the offsets of every atom in each
intermediate configuration of both long legs, including readout.
`Stencil.polynomial` applies to those coordinates. The physical
input is a bound or a model for the integrated angles on each slot.
A sequence of configurations alone does not determine this input.

[Stack.shield](../../../FTQCLean/Machine/Transport/Rail/Stack.lean)
fans out to one secondary per primary per matching, then uncomputes
after the trip. Each partner stores either a copy of the primary bit
or its complement. All primary CZs and the primary detector commute
with this change of basis. The more general charge of an active
partner $b$ of a primary $a$ is

$$
z(x_b)-(-1)^{w_b}z(x_a).
$$

This vanishes on either encoded word. The charge of a parked
partner remains $z(x_b)$. `Stack.response` allows arbitrary coherent
bath unitaries conditioned on all these observables, even following
a fault. Matched scalar rotations are the special case in which
the angle on $a$ is minus the signed sum of the partner angles.
Only the residual angle on the primary has to be charged.
`Stencil.evolution` proves this identity on the entire Hilbert space.

### What a damaged partner can leave behind

The fixed assignment above protects every later use of a paid
partner with the same charge. To understand when that requirement
can be relaxed, resolve the partner register in computational words.
This is an identity inside the amplitude calculation. It neither
measures the register nor discards interference.

Suppose primary $i$ controls the partners $(m,e(i))$, with intended
bits $w_m$ and actual input word $x$. Set $z(b)=(-1)^b$. For one
balanced flight with angles $t$, the additional primary rotation is

$
 \theta_i = \sum_m t_{m,e(i)}
       \left[z(x_{m,e(i)})-z(w_m)\right].
$

Indeed, after fanout the secondary spin is the product of its
incoming spin and the primary spin. Subtracting the designated
response leaves the displayed coefficient of that primary spin.
[Stack.split_signal and Stack.shifts](../../../FTQCLean/Machine/Transport/Rail/Stack.lean)
prove the operator identity including the complex scalar from the
parked atoms. No bound on any angle is needed. If the active bits
are correct off $S$, then $\theta$ vanishes off $S$, even if every
parked bit is wrong.

[Shield.Shifts](../../../FTQCLean/Machine/Transport/Rail/Drift.lean)
carries this identity through a protected CZ visit or detector trip.
A Z rotation commutes back past CZs and past Hadamards on other
wires. [Compiler.drift](../../../FTQCLean/Machine/Transport/Rail/Compiler.lean)
extends this statement to any list of compiled layers whose primary
operations commute with rotations on $S$. It represents the resulting
operation by the ideal circuit with a rotation on $S$ at the input
and an overall scalar.
[Reuse.transfer](../../../FTQCLean/Machine/Transport/Rail/Stock.lean)
uses this observation together with a forward bound on possible
damaged words. Its hypotheses require a support certificate at
**each** boundary. In particular, a phase cannot in general be
pushed back through a Hadamard on its own wire. The identity alone
does not justify reusing arbitrary atoms or reducing the register
count in the table.

### Resource bounds for a signed row

[Stencil.realize](../../../FTQCLean/Machine/Transport/Rail/Stencil.lean)
uses the same decoder tags as the pair construction, so the
combinatorial factor stays at $8W$ for the seven comparisons.
If $B$ is the width in seats, set $d=\max(2,\lceil\log_2 B\rceil)$
and use the preceding footprint formula with this value of $d$.
Write $H=2(s+2+c_X)+2$, $S=s+2+c_X+c_Z$ and $U=(|J|+|K|)W$.
The physical costs of this variant include

| Resource | Count or upper bound |
| --- | ---: |
| Atoms | $N + m[\,|Q|+(3s+5)U\,]$ |
| Unitary pulses | $H+(6m+1)S+6m$ |
| Detector pulses | $1$ |
| Extra local CNOT matchings over a single partner | $2(S+1)(m-1)$ |

Each additional local matching costs at most $4d+8$ operations
and `pairTime` in [RailCompiler](../../../FTQCLean/Machine/Transport/Rail/Compiler.lean).
The comparison is on a grid of the **same** side length. Widening
the rows can increase the required side length. The [time and
step bounds](../../../FTQCLean/Machine/Transport/Rail/Scale.lean)
give linear footprint and elapsed time $O(N^{1/(2e)})$ for fixed
stencil, machine and column bounds. The local noise allowance is
independent of $N$ under the same restrictions. It can depend
substantially on the stencil.

### Two all-order choices of seats

* [Mixed differences](../../../FTQCLean/Machine/Transport/Rail/Moments.lean)
  give an explicit small-order design with $2^k$ active atoms. Put
  $n=s+3$ and take all nonempty subset sums of
  $2^j+(2^k-1)i$ for $0\le j<k$, $0\le i<n$. The fresh bit is
  the parity of the subset size. Reducing the seat minus one
  modulo $2^k-1$ identifies the subset, after which the class is
  determined. The width including the primary is
  $1+(2^k-1)(1+k(n-1))$. With $s=6$ it is 10 for a pair and
  52 for four atoms. The latter case gives $a=1+3i,b=2+3i$
  in seats in the four-atom example.
* [Separated moments](../../../FTQCLean/ForMathlib/Combinatorics/SeparatedMoments.lean)
  and [Stencil.sparse](../../../FTQCLean/Machine/Transport/Rail/Stencil.lean)
  give a shorter asymptotic alternative. For fixed $n$ the number of
  active atoms is $O(k^2\log k)$ and the width is $k^{2+o(1)}$.
  This is a finite existence proof. The search can be very large,
  and the constants in this bound make it unsuitable for small $k$.

For the second construction put $c=\lceil\log_2 n\rceil$,
$L=\lceil\log_2 k\rceil$, $r=\max(c,4+\lfloor\sqrt{2L}\rfloor)$,
and $\ell=(c+r)(r+2)$. The proven width is $n2^\ell$ with at most
$(\ell+2)k^2$ active atoms. Here is why a single set suffices for
**all** classes, including when the primary position is only
determined at the end of the search.

1. Choose $N_0=(\ell k+1)k+1$ integers below $2^\ell$ on one
   digit sphere in dimension $r+2$. Digits are below $2^r$ and
   the base is $n2^r$. The sphere has enough points by
   `SeparatedMoments.capacity` and the sum-of-squares pigeonhole
   bound in Mathlib. No two distinct points can have a weighted
   average on that sphere with positive integer weights summing
   to at most $n$. The weighted sums have no carries, and equality
   of squared norms forces the two vectors to coincide.
2. Two distinct subsets have the same first $k$ power sums,
   including the zeroth. Each sum fits in $\ell k+1$ bits. Remove
   their intersection, assign opposite signs and choose the
   smallest remaining element $a$ to have positive sign. Translation
   by $-a$ preserves every moment identity.
3. Use seats $(i+1)(x-a)$ for all other surviving points $x$.
   Any collision for two different classes would express a point
   as a forbidden weighted average of $a$ and another point.
   This proves the required separation, and dilation preserves
   the moment identities as well.

The individual ingredients are classical. The height-one polynomial
and equal-sums formulation, including the Bloch–Pólya upper bound,
appears in [Borwein and Mossinghoff, pp. 1–2](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf).
See [Shapira, Theorem 1](https://www.math.tau.ac.il/~asafico/behrend.pdf#page=2)
for weighted versions of [Behrend's argument](https://pmc.ncbi.nlm.nih.gov/articles/instance/1078964/pdf/pnas01693-0039.pdf).
[Sekatski, Wölk and Dür](https://arxiv.org/pdf/1905.06765#page=6)
use orthogonality to spatial Taylor modes in quantum sensing.
Here the canceled modes protect a temporary encoding during a
fault-tolerant measurement circuit. No priority or optimality
claim is intended.

### Residual phase of a smooth spatial profile

For any order-$k$ pattern let $B$ count seats and put
$R=3(B-1)/2$ in the machine's length units. Suppose the integrated
angle on an individual row is the restriction of a $C^k$ function
$f$ with $|f^{(k)}|\le D_k$. The absolute error angle on the
primary at each long slot is bounded by

$$
\varepsilon_{\rm row}
\le D_k\,\frac{(m+1)R^k}{k!}.
$$

[Stencil.smooth](../../../FTQCLean/Machine/Transport/Rail/Gradient.lean)
uses a common Taylor polynomial at the midpoint for the whole row.
The signed terms of lower order cancel. For the explicit subset
sums, [Stencil.mixed](../../../FTQCLean/Machine/Transport/Rail/Gradient.lean)
gives a second bound

$$
\varepsilon_{\rm row}
\le D_k\,3^k\prod_{j=0}^{k-1}\big(2^j+(2^k-1)i\big).
$$

These statements apply to arbitrary translated rows on both
directions of each long motion. The short local work does not
satisfy the same geometry. Its errors have their own budget.

### Four atoms for a linear gradient

For $n>0$ partner classes the exact minimum number of seats in a
one-sided integer row canceling constants and linear functions is

$$
B=3n+1+\left\lfloor \frac{n\bmod 4}{2}\right\rfloor.
$$

[LinearRow.pack and LinearRow.optimal](../../../FTQCLean/Machine/Transport/Rail/Linear.lean)
prove attainment and minimality, even allowing more signed
partners. Seat zero is the primary. Each class has three partners
at $a,b,a+b$ with signs $-,-,+$. The choices $a=i$, $b=n+l_i$
use disjoint pairs $(l_i,l_i+i)$ for $i=1,\ldots,n$.
[SkolemPairs](../../../FTQCLean/ForMathlib/Combinatorics/SkolemPairs.lean)
implements the tables of [Skolem, Theorem 2, p. 58](https://gdz.sub.uni-goettingen.de/download/pdf/PPN35397434X_0005/PPN35397434X_0005.pdf#page=62)
and [O’Keefe, pp. 80–81](https://journals.msp.org/mscand/article/download/2721/2720/2752).
For residue three, deleting the pair of largest difference in
Skolem’s next order gives the required endpoint bound. The pair
construction and conversion to additive triples are classical.

For the converse, constant cancellation forces odd partner count.
One partner cannot cancel a slope at a strictly positive offset.
The sum of all occupied positions must be even by linear
cancellation. If the $3n$ positive positions are completely filled,
this requires $n$ to be zero or one modulo four. The result concerns
this specific stencil definition. It gives no general lower bound on
physical area, on schemes allowing shared secondary seats, or on
layouts extending to both sides of a primary.

The residual of the four spins is a mixed second difference with
steps $3a$ and $3b$. Its sensitivity is at most $9ab$. For the
seven comparisons, the specialized table
[LinearRow.nine](../../../FTQCLean/Machine/Transport/Rail/Linear.lean)
uses 28 seats, five low bits, and gives $\kappa=882$. The simple
subset-sum layout needs 52 seats, six low bits, and its corresponding
product bound is $5850$. The new table reduces the linear term
in the padded size from $32N$ to $16N$, with unchanged active
atom count and no claim of curvature optimality. I selected the
table by a finite search. Lean checks the table directly.

### Coherent fields with a finite spatial scale

[FieldBath.field](../../../FTQCLean/Machine/Transport/Rail/FieldBath.lean)
is one unitary on the array and its bath. In bath sector $b$ it
applies the entire angle profile $\theta_b$. All sectors are kept
coherent. At the next slot the bath can be in a different basis
state or in a superposition, possibly entangled with the array.
The controlled field at each slot uses the specified register basis.
The separately budgeted interactions need not preserve this basis.

[Exposure.row](../../../FTQCLean/Machine/Transport/Rail/Process.lean)
specifies the physical operations, with raw angle
profiles on rigid flights and each residual interaction after
its control.
The return after projection may depend on the measured primary
word. For many rounds [Exposure.branch](../../../FTQCLean/Machine/Transport/Rail/Process.lean)
identifies every Kraus operator with the one entering the trace
bounds, for each partner word and final bath index. The incoming
bath state is independent of the data and reference. The bath
itself persists across rounds.

The reduction uses three facts.

1. [Stencil.factor_field](../../../FTQCLean/Machine/Transport/Rail/Exposure.lean)
   splits each controlled field exactly into a balanced response
   and one small rotation per primary controlled by the same bath.
   The scalar phases of the sectors are retained.
2. [Exposure.live_card](../../../FTQCLean/Machine/Transport/Rail/Exposure.lean)
   bills at most $D=\max(s+2,1+n_x+n_z)$ primaries to a charge.
   Away from data, the role and comparison index together with the
   billed tip identify a primary. At data, the two sets of column
   ports identify the incident active outputs.
3. [Burst.combine_actual](../../../FTQCLean/FT/Noise/Models/GroupedInteractions.lean)
   multiplies the grouped residuals in physical order, adding their
   tag budgets. It also certifies the substitutions in which a
   fault is marked, even with overlapping supports. There is no
   factor for the number of bath sectors or parked atoms.

Thus an angle defect at most $\varepsilon$ per primary costs
$D\varepsilon$ per flight slot. [Exposure.price](../../../FTQCLean/Machine/Transport/Rail/Process.lean)
charges no such term at local slots. The original error allowance
on those slots still applies.

Here is a sufficient scaling rule. Write $M$ for the padded size
argument of the compiler, $q=\lceil\log_{4^e}M\rceil$, and take an
order-$k$ stencil of sensitivity $\kappa$ as above. On every flight
slot, for every primary and every bath index, fit the angle on the
primary and its active partners by a single function of horizontal
displacement with

$$
\|f^{(k)}\|_\infty\le H/\ell^k,\qquad
\sum_{\rm active}|\theta-f|\le\mu/2^q,\qquad \ell^k\ge 2^q .
$$

The fit error includes the primary. Different primaries may have
different fits. The other partners are unrestricted.
[Stencil.smooth_sample](../../../FTQCLean/Machine/Transport/Rail/Smooth.lean)
applies at the aligned positions certified along both legs.
[Stencil.Smooth.add](../../../FTQCLean/Machine/Transport/Rail/Smooth.lean)
allows sums of samples from changing positions, adding derivative
bounds and fit errors. There is no model of continuous motion between
the machine configurations. A physical application must justify
these bounds for the integrated angles.

Use the earlier per-slot residual allowance, with baseline
$\gamma/2^q$, extra local cost $\delta$, and extra pulse cost
$\iota$. By [Exposure.Smooth.budget](../../../FTQCLean/Machine/Transport/Rail/Smooth.lean)
a sufficient condition for the same threshold with budget $\eta$ is

$$
\text{tickScale}\,[\gamma+D(\kappa H+\mu)] +
\text{localLimit}\,\delta+\text{unitaryCount}\,\iota\le\eta.
$$

For fixed code degrees, comparison count, stencil and hardware
parameters these coefficients are independent of block length.
[Stencil.scale](../../../FTQCLean/Machine/Transport/Rail/Smooth.lean)
gives the sufficient choice $\ell^{2ek}\ge 4^e M$. For example,
with displacement proportional to duration squared and linear
gradient cancellation ($e=k=2$), a spatial scale proportional to
$M^{1/8}$ suffices for fixed $H$. This is a conditional tradeoff.
Independent dephasing at a fixed rate throughout the flight does
not obey it. An arbitrarily large exactly balanced component may
coexist with these errors under the same defect bound.

## Scope and prior work

* [Kempe, Bacon, Lidar and Whaley, §§II and VI](https://arxiv.org/pdf/quant-ph/0004064)
  develop decoherence-free subspaces for collective noise, including
  the fixed-excitation construction. [Xue and Xiao, p. 2](https://arxiv.org/pdf/quant-ph/0607175#page=2)
  explicitly analyze spatially correlated dephasing of optically
  transported neutral atoms in a cavity gate proposal. Our use of
  these symmetries is confined to the long flights. The charged
  operations may leave the protected subspace and the physical
  channel proof allows arbitrary correlations through the common bath
  under the stated charge and support conditions.
* [Ouyang](https://arxiv.org/abs/2010.00538) studies concatenation
  with a dual-rail code and fault tolerance under collective rotations.
  [Lai, Liou and Ouyang](https://arxiv.org/abs/2507.10395) develop
  constant-excitation gates and modified Shor and Steane extraction,
  including simulations for a distance-three code. Here the encoding
  is temporary, protects diagonal trips and is interleaved with a
  specific all-width matching circuit. The repeated-round estimate
  includes coherent errors on the encoders and the occupied and
  dormant partner atoms. The dual-rail cancellation itself is standard.
* [Gottesman, Theorem 3](https://arxiv.org/abs/1310.2984) provides the
  connected-component argument for repeated noisy extraction. Here an
  entire private flag record stays inside its gadget. A gadget can have
  many realizations without their number entering the combinatorial count.
* [Khesin et al., SpiderCat, Table 1 and §§3–5](https://arxiv.org/html/2603.05391v1)
  already give linear-size, constant-depth fault-tolerant cats at arbitrary
  weights. Their depth-three Ramanujan construction has published CNOT and
  ancillary upper bounds of $37.4W,30.4W$ at selected widths and
  $5\cdot10^6W,4\cdot10^6W$ for all widths. The present $14W,7W$
  counts trade more layers for smaller explicit all-width bounds. Their
  recursive and fixed-fault constructions have different tradeoffs.
  The verification criterion here compares histories on **every** common
  random record. These comparisons do not establish optimality.
* [Peham, Weilandt and Wille](https://arxiv.org/abs/2601.03343) optimize
  cat wiring at bounded fault distances with at most $3W-2$ CNOTs.
  [Forlivesi et al., Theorems 1–4](https://arxiv.org/html/2604.17339v1)
  allow one cat qubit to contact two data qubits and diagnose the hooks.
  [Manes and Claes](https://arxiv.org/abs/2308.15520) give a simpler
  distance-preserving option for hypergraph product codes.
  [Nguyen et al.](https://arxiv.org/abs/2608.19917) exploit product
  structure for low-depth enumeration of parity-check circuits.
* [Han et al., Appendix C, Theorems 18–19](https://arxiv.org/html/2609.20537v1)
  treat coherent and local-channel code-capacity thresholds.
  [Zhao et al., Theorems 1–2](https://arxiv.org/html/2612.22323v1)
  treat general local circuit noise with single-shot correction under
  confinement conditions and efficient decoders for particular families.
  The construction here uses a full spacetime minimum decoder and an
  explicit repeated extraction circuit. It makes no single-shot claim.
* [Xu et al.](https://arxiv.org/abs/2308.08648) construct an array
  architecture using qLDPC product structure and simulate physical noise.
  [Pattison et al.](https://arxiv.org/abs/2303.04798) protect long
  communication by concatenating with a local inner code. The array
  construction here allows general CSS incidence matrices, but its
  threshold has a uniform charge budget as an input.

An implementation also needs fresh zeroed ancillary inputs each round,
stable classical processing of the retained record, and a justification
for mapping physical noise to the specified cuts. Loss, leakage, unintended
blockade interactions, refill duration and per-clock dephasing are not
automatically covered. The [destructive readout](../../../FTQCLean/FT/Gadget/PermutationCat/Readout.lean)
can compute the final check sum from a measured data word in one sector,
with terminal bit errors charged to data. The quantum memory theorem
uses an ideal terminal recovery. No claim of an efficient universal
logical gate architecture follows from these memory bounds.
