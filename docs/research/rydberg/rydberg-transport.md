# How much communication must a successful syndrome measurement buy?

A controller can measure part of a register, move different atoms depending
on the outcomes, reject bad histories and even choose the output carriers
at the end. Can it return a good quantum LDPC syndrome measurement cheaply
on the runs that work?

For a constant-rate, linear-distance family with bounded check weight,
fixed hardware parameters and constant test success, the finite bounds
below give two different answers.

* With perfect memory, a power-$e$ displacement law and $N=O(n)$ atoms,
  successful runs take $\Omega(n^{1/(2e)})$ time on average.
* With fixed coherence time on **moving atoms only**, successful runs
  use $\Omega(n^{3/2})$ pair operations on average, even with unlimited
  spare atoms. They use $\Omega(n/\sqrt N)$ nonempty matching pulses on
  average. At linear space and fixed positive pulse duration this implies
  $\Omega(\sqrt n)$ time, including under quadratic displacement.

These are consequences of finite inequalities. The hypotheses, constants
and meaning of success matter.

## Experiment

Take an $[[n,k,\ge d]]$ stabilizer code with $d\ge 2$. Some generating
family must have check weights at most $w+1$, with $w\ge 1$. The family
actually reported can be different and can contain redundant generators.
No bound on column weight is needed.

The register consists of $N$ atoms at distinct sites of the integer plane.
The [machine checker](../../../FTQCLean/Machine/Schedule.lean) enforces the
operation and separation rules. Additionally, each move of duration $t$
must satisfy $2u\|\Delta x_i\|_\infty\le v t^e$ for every atom, with
positive integers $u,e$ and a nonnegative integer $v$. The cases $e=1,2$ describe a speed limit and a
quadratic distance budget, respectively. This is an assumption on the
endpoints and duration. It does not model the continuous path between traps.

A [protocol](../../../FTQCLean/Machine/Transport/Adaptive/Protocol.lean) is a finite
adaptive tree. A step chooses a checked command and a trace-preserving
instrument with a [rank charge](../../../FTQCLean/Machine/Transport/Dephasing/Perform.lean)
of $r\ge 1$ bits per crossing pair on each Kraus outcome. The emitted
CZ matching has $r=1$. General two-site instruments can use $r=2$.
The next step can depend on the observed outcome. After each command
a fresh mask can dephase a random subset of the atoms completely in
the computational basis. The physical channel averages over these
masks and hides the basis outcomes. Its law can depend on the
configuration and command. Classical processing and storage are free.

Start with a Bell pair from each data input to an untouched reference.
Initialize the other atoms in a computational basis state. The controller
selects an output embedding and may use the final measurement of discarded
atoms to report a syndrome $s$ and a Pauli frame $F$. Test the joint data
and reference against the line obtained by vectorizing $F\Pi_s$, where
$\Pi_s$ projects onto the reported sector. An inconsistent report scores
zero. For a branch amplitude matrix $Y$ the raw contribution is

$$
T(Y)=\frac{|\operatorname{Tr}((F\Pi_s)^\dagger Y)|^2}{\|F\Pi_s\|_F^2}.
$$

The [normalized score and conditional mean](../../../FTQCLean/Machine/Transport/Adaptive/ProtocolMoment.lean)
are $p=\sum T(Y)/2^n$ and $\overline C=\sum C\,T(Y)/\sum T(Y)$.
The sums include all Kraus outcomes, including hidden environmental ones.
This is conditioning on passing the quantum test. A classical herald by
itself can overstate performance. At zero score the conditional mean is
defined to be zero and the inequalities are vacuous. The test checks
preservation of the reference as well as the report. It gives an
average-case necessary condition, with no worst-case error guarantee.

## Which correlations are allowed?

For each configuration and chosen command, let $O$ be the random set
of atoms whose phase survives. Write $q_i\in[0,1]$ for visibility caps.
The [joint survival condition](../../../FTQCLean/Machine/Transport/Dephasing/JointSurvival.lean)
is

$$
\Pr[S\subseteq O]\ \le\ \prod_{i\in S} q_i
\qquad\text{for every subset }S.
$$

[`SiteLaw.product`](../../../FTQCLean/Machine/Transport/Dephasing/JointLaw.lean)
realizes independent dephasing with equality. The condition allows
dependent masks. For example, in
[`UniformSurvivors.movingOnly`](../../../FTQCLean/Machine/Transport/Dephasing/FixedCount.lean)
choose exactly $\lfloor m q\rfloor$ of the $m$ movers uniformly without
replacement, with $q=\exp(-t/T_2)$. All stationary wires are perfect.
The [hypergeometric calculation](../../../FTQCLean/Machine/Transport/Dephasing/UniformSurvivors.lean)
bounds the survival of a specified set of $s$ movers by $q^s$.
With two movers and one survivor each single-site visibility is $1/2$,
while the coherence differing on both sites is zero.

[`JointLaw.channel_entry`](../../../FTQCLean/Machine/Transport/Dephasing/MaskChannel.lean)
identifies the multiplier of $\rho_{xy}$ with the survival probability
of $\{i:x_i\ne y_i\}$. In this model, joint survival can therefore be
checked on the physical map independently of its Kraus representation.
Bounding single-atom visibilities alone need not bound all these
multipliers. The product moment proof expands the pending budgets as
a sum of nonnegative coefficients times simultaneous survival indicators.
No probabilities of mixed patterns of survival and failure are needed.

## Two finite laws

Write $h=\max(r,w)$, $\ell=\lfloor\sqrt{d-1}\rfloor$ and
$s_*=\lfloor n/d\rfloor$.

**Mean gate and pulse costs.** Suppose the joint survival condition
holds with a cap on every displaced atom of at most $\exp(-t/T_2)$ on a move of duration $t$, with $T_2>0$.
Stationary atoms may be perfect. This is the
[on-movers hypothesis](../../../FTQCLean/Machine/Transport/Timing/ContactLength.lean).
Write $R_2$ for the machine's squared gate radius and define

$$
D=\frac vu\left(\frac{e T_2}{\exp(1)}\right)^e,\qquad
J=\left\lfloor\sqrt{2\max(0,R_2)}\right\rfloor+\frac32 D,\qquad
Q=4rJ+\frac h{\ln 2}.
$$

Let $B$ count launched endpoints, twice the number of pairs, and $L$
count nonempty Rydberg pulses. In the namespace
`AtomArray.Transport.PhaseNoise`, [`Protocol.extraction_mean`](../../../FTQCLean/Machine/Transport/Pricing/MeanReadout.lean)
proves

$$
p\,2^{(k-z)/(8h)}\le 1,\qquad
z=\min\left\{\frac{4rJ\overline B}{\ell},
\sqrt{576 Q^2\,\overline B\,\overline L\,s_*}\right\}.
$$

Use `Resources.active` for the realized costs. The choice
`Resources.capacity` replaces $\overline B$ by $N\overline L$.
Both means use the same test and no independence between the counts
is required. For $p>0$ each term in the minimum must pay at least
$k-8h\log_2(1/p)$. The asymptotic consequences above follow by substitution.

**Mean time with arbitrary visibility.** Suppose a nonnegative integer $R$ satisfies
$R_2\le R^2$ and $uR\le v\,t_{\rm Rydberg}^e$. The pulse must have
time to cover its own interaction radius in the chosen units. For every
real $\tau>0$ with $432r^2 nN v^2\tau^{2e}\le u^2 k^2 d$,
[`Protocol.extraction_latency`](../../../FTQCLean/Machine/Transport/Adaptive/Latency.lean)
proves

$$
p\, 2^{k(1-\overline t/\tau)/(8w)}\le 1.
$$

The clock is the sum of all machine durations. This controls the first
moment even for $e>1$. In units of $\tau$, a run of length $x\le 1$
can spend at most the fraction $x^e\le x$ of the budget. A longer run
is covered by the unit cap on the test. The resulting exponential
inequality admits a conditional Jensen argument. For sparse motion,
`Protocol.transport` keeps the realized geometric mean of total link
length and accumulated parallel span inside the expectation.

## Costs measured over all attempts

Write $\mathbb E$ for the usual Born expectation, including rejected
runs, and $a_j(p)=p(k+8j\log_2 p)$, with $a_j(0)=0$.
Under the respective hypotheses of the two finite laws,
[`Protocol.extraction_counts` and `Protocol.extraction_time`](../../../FTQCLean/Machine/Transport/Pricing/Attempt.lean)
give

$$
a_h(p)\le \min\left\{\frac{4rJ\,\mathbb E B}{\ell},
\sqrt{576 Q^2\,\mathbb E B\,\mathbb E L\,s_*}\right\},\qquad
\tau\,a_w(p)\le k\,\mathbb E t.
$$

Indeed, $p\,\overline C\le\mathbb E C$ for each nonnegative cost,
and the minimum is homogeneous of degree one in the two counts.
When $p$ is bounded below by a positive constant, the same asymptotic
penalties hold per attempt.

**How to measure the costs.** The identity
[`Protocol.expected_basis`](../../../FTQCLean/Machine/Transport/Pricing/BasisCost.lean)
allows each expectation on the right to be measured by drawing a
uniform data bit string, preparing its computational basis state
with the same ancillas and running the same controller. This holds for
every real function of the command log. It follows by summing squared
column norms separately at each leaf. It does not estimate $p$, which
still requires a test of quantum coherence.

## A mean bound from single-site visibilities

Suppose only that a displaced atom survives a move of duration $t$
with probability at most $\exp(-t/T_2)$. The mask must still be fresh
for each command. Within a command it can have **any joint law**.
For instance, [a common threshold](../../../FTQCLean/Machine/Transport/Dephasing/SharedFlags.lean)
with marginal visibilities $q_i$ makes each nonempty set $S$ survive
with probability $\min_{i\in S}q_i$. This is the classical
[comonotone coupling](https://jandhaene.org/wp-content/uploads/2025/10/2002-kaas-dhaene-vyncke-goovaerts-denuit.pdf).
Two movers with visibility $0<q<1$ keep their joint coherence with
probability $q>q^2$, outside the preceding product assumption.

Put $R=\lfloor\sqrt{2\max(0,R_2)}\rfloor$ and $\epsilon=2^{-k/(8w)}$.
The [marginal bound](../../../FTQCLean/Machine/Transport/Dephasing/MarginalReadout.lean)
is

$$
\ell\,(k-8w)_+\,(p-\epsilon)
  \ \le\ r (R+2D)\,\mathbb E B.
$$

Here $(x)_+=\max(0,x)$. This also holds with $N\,\mathbb E L$
in place of $\mathbb E B$. For example, if $k\ge 16w$ and $p\ge 1/2$,
the left side is at least $\ell k/8$. No lower bound on $d/n$ is
needed. The estimate improves the uniform-mesh coefficient of the
preceding count law at high rate, and it uses less information about
the noise. It does not condition the cost on passing.

**Where the coefficient comes from.** On one resolved history let $y$
be its normalized test score and let $W$ sum the lengths of contacts
and unbroken wires. Set $x=2rW/\ell$. Group the output cells into
$a$ classes. The cut argument gives $y\le 2^{(x-(1-2w/a)k)/a}$
for every positive integer $a$. When $k>8w$, writing $K=k-8w$,
choose $a=4w$ for $x\le K/2$ and $a=\lfloor k/2\rfloor$ for
$K/2\le x\le K$. On the first interval the endpoint bounds are
$\epsilon,1/2$, on the second $1/2,1$. By
[convexity](../../../FTQCLean/Machine/Transport/CodeTests/ScoreChord.lean),
$K(y-\epsilon)\le x$ throughout, including $x>K$ since $y\le1$.
This recovers the full coefficient of $k$ up to a loss linear in $w$.
Each gate launches two wires, and the
[additive wire budget](../../../FTQCLean/Machine/Transport/Trial/Work.lean)
charges at most $D$ in expectation per outgoing wire even with
adaptive stopping. Thus $2\,\mathbb E W\le(R+2D)\,\mathbb E B$.
The Lean proof uses a signed payoff to combine the two estimates
on the same adaptive tree.

### Spare atoms and the pulse count

Single-site caps also imply the
[mean tradeoff](../../../FTQCLean/Machine/Transport/Dephasing/MarginalReadout.lean)
proved by `Protocol.extraction_tradeoff`. Write
$G=\max\{R,D(3T_2)\}$, where $D(T_2)=D$ above. Then

$$
(k-8w)_+\,(p-\epsilon)
\ \le\ 60rG\sqrt{(n/d)\,\mathbb E B\,\mathbb E L}.
$$

In particular for $k\ge16w$ and $p\ge1/2$,

$$
k/8\ \le\ 60rG\sqrt{(n/d)N}\,\mathbb E L.
$$

At constant rate and fixed hardware parameters, the pulse count
is therefore $\Omega(\sqrt{nd/N})$. Both mean-count penalties survive
arbitrary correlations within a command. For the earlier guarantees on
the **conditional** means, the joint survival hypothesis still applies.

**Why the third moment helps.** In one resolved history let $E$ be
the multiset of contacts and intact links. For $G>0$, put
$M=\sum_{e\in E}(\mathrm{length}(e)/G)^3$. The
[cubic wire bound](../../../FTQCLean/Machine/Transport/Cubic/CubicMoment.lean)
gives $\mathbb E M\le 3\,\mathbb E B/2$ because one gate accounts
for a contact and two outgoing wires. Each wire is discounted by the
probability that it survives its time in motion. Taking a cube root
of this discount replaces $T_2$ by $3T_2$ in the displacement envelope.

Fix an outer side $K=2^t$. To charge the length $l$ at subdivision
side $h\le K$, use

$$
3K l/h\ \le\ G\left((l/G)^3+2(K/h)^{3/2}\right).
$$

The same cubic term works at every scale. Extra site charges are
needed only within squares holding at least $d$ outputs. Divide the
charge among the outputs by counting each with weight $1/d$.
[Summing the price increments](../../../FTQCLean/Machine/Transport/Cubic/CubicKernel.lean)
over the dyadic neighborhoods of one output costs at most $25K^2$
per matching. This uses that a square of side $h$ contains at most
$h^2$ occupied sites and that $3/2<2$. The final layout and the
surviving lengths can be arbitrarily dependent.

With $X=3(k-8w)_+(p-\epsilon)/(4rG)$ the resulting
[per-scale inequality](../../../FTQCLean/Machine/Transport/Cubic/CubicPrice.lean) is

$$
X \le \frac{9\,\mathbb E B}{2K}+100(n/d)K\,\mathbb E L.
$$

The last term can be dropped at $K=1$. Balancing over dyadic sides
[after taking the means](../../../FTQCLean/Machine/Transport/Cubic/CubicRate.lean)
gives the coefficient $60$, with the zero-range case by continuity.
No count of possible layouts enters this proof.

### A bound that does not use check weight

For any stabilizer code with $k>0$ define
$m=\max(1,\lfloor 2n/d\rfloor)$ and $\epsilon_d=2^{-k/m}$.
The [distance-only bound](../../../FTQCLean/Machine/Transport/Array/DistanceReadout.lean)
uses no sparse presentation of the code. Both estimates hold at once,

$$
\frac{k(p-\epsilon_d)}{1-\epsilon_d}\ \le\
\min\left\{
\frac{r(R+2D)\mathbb E B}{\ell},\
60rG\sqrt{(n/d)\,\mathbb E B\,\mathbb E L}
\right\}.
$$

The right side is called `marginalLimit` in Lean. Coarsen the light
tiles into at most $m$ correctable groups. For $j$ required crossings
the single-history bound is $y\le \min(1,2^{(rj-k)/m})$. The
[secant](../../../FTQCLean/Machine/Transport/CodeTests/ScoreChord.lean) interpolates
between $0$ and $k$ crossing bits. This charges all $k$ bits at unit
score. For example, on the $[[4,2,2]]$ code, $\epsilon_d=1/\sqrt2$.
A score of $3/4$ forces the displayed minimum to be at least $1/4$,
even though $k-8w$ is negative. For a constant-rate code with growing
distance the residual is exponentially small in the distance. The
bounded-weight form can make it exponentially small in the block size.

## Why an adaptive choice of carriers does not avoid the price

1. **From the test to cuts.** Each column of the initial Bell amplitude
   matrix is a product vector. A crossing contact multiplies Schmidt rank
   by at most $2^r$. Stabilizer cut entanglement bounds the mass the
   resulting columns can place on the reported line. A grouping argument
   for [bounded-weight checks](../../../FTQCLean/Machine/Transport/CodeTests/RankDemand.lean)
   retains half the logical demand while charging the log of the score
   only $O(w)$ times. The bound is uniform over generating families.
2. **From a channel to wires.** Decompose dephasing as keeping a wire
   or measuring it in the computational basis. [`Protocol.mass_eq`](../../../FTQCLean/Machine/Transport/Adaptive/ProtocolLaw.lean)
   preserves the expectation of quadratic tests, including tests depending
   on the schedule. In the refined experiment the controller may even
   learn the flags and use them on later steps. Only an unbroken segment
   between successive contacts can carry quantum entanglement. Its useful
   length is controlled by $D$ through the envelope of
   $(v/u)t^e\exp(-t/T_2)$.
3. **From unknown locations to a predictable price.** At most $s_*$
   disjoint dense squares are needed at the output. Record a center by
   the first launch index close enough to matter and its offset from
   that launch. A later index cannot change any price already charged.
   This makes an exponential-moment inequality valid for each
   [fixed description](../../../FTQCLean/Machine/Transport/Cubic/CenterCode.lean).
4. **Remove the deadline.** At scale $a=2^j$, sample each possible
   letter independently with odds $1/(64a^3)$. Letters past the end
   of the actual log are irrelevant and sum out. The
   [price of the visible letters](../../../FTQCLean/Machine/Transport/Cubic/CenterPrefix.lean)
   is at most $\exp((B/a+32aLs_*)/4)$ on that history. This auxiliary
   randomness is only a proof device. It gives one
   [exponential bound](../../../FTQCLean/Machine/Transport/Trial/Mixture.lean)
   for all stopping times of the finite tree. Apply Jensen and choose
   a scale using the [two conditional means](../../../FTQCLean/Machine/Transport/Pricing/MeanJoint.lean).

## What if recovery may leave faults?

The [joint recovery test](../../../FTQCLean/Machine/Transport/Pricing/JointRecovery.lean)
allows up to $a$ data Pauli errors and $b$ incorrect check bits at the
same time. It accepts their full linear span, including coherent
superpositions. This uses the
[fault window](../../../FTQCLean/Stabilizer/Hilbert/Recovery/FaultBand.lean) for
the finite check family defining the test. The reported result and
Pauli correction can depend on the record.

For a nonzero input with every column of cut rank at most $2^\beta$,
$k>0$, and $9216Q^2 N L_0^2 s_*\le k^2$, `Protocol.joint_recovery` gives

$$
\Pr[\text{pass and return by pulse }L_0]\le
2^{\beta-k/(32h)}\,[36(w+1)]^a\,12^b.
$$

This is a subspace test. It only asks whether the output lies in the
allowed band, so the bound can rule out even a weak form of recovery.
It gives no guarantee of logical fidelity for a protocol that clears it.

## How many checks must be wrong on average?

After a run, measure the commuting output checks and compare the
outcomes with any report chosen from the record. The report may be
inconsistent. Write $p_j$ for the unconditional probability of a
disagreement at check $j$, and $E=\sum_j p_j$. The
[measurement identity](../../../FTQCLean/Machine/Transport/CodeTests/SyndromeAverage.lean)
lets one estimate $E$ by measuring one check per run. The test does
not require collecting the complete syndrome in the same shot.

Use the marginal-visibility assumptions above. Write $M$ for the
minimum in the distance-only bound, $m=\max(1,\lfloor 2n/d\rfloor)$
and $W_j$ for the weight of check $j$. The input can have an arbitrary
finite reference. Each column of the nonzero input amplitude matrix
has Schmidt rank at most $2^\beta$ across every spatial cut.
[The weighted estimate](../../../FTQCLean/Machine/Transport/Pricing/WeightedEnergy.lean)
holds for $\mu,\eta\ge0$ with $e^\eta(1+e^{-\mu})^2\le2$,

$$
q\eta \ \le\ (\ln 2)(M + m\beta)
    + \mu \sum_j \min(W_j,m)\,p_j .
$$

One can always set $q=k$. If $W_j\le W$ for every check and $W>2$,
the [incidence bound](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/CutIncidence.lean)
allows $q=Wk/(W-2)$. Taking $\mu=3\ln 2$ and
$\eta=(33/50)\ln 2$ gives the
[explicit version](../../../FTQCLean/Machine/Transport/CodeTests/CheckCost.lean)

$$
\frac{33 Wk}{W-2} \ \le\ 50(M+m\beta)+150\min(W,m)E.
$$

In particular $M=\beta=0$ forces $E\ge 11k/[50(W-2)]$. For the
$[[4,2,2]]$ code with $\beta=0$ the inequality is
$66/25\le M+12E$. Thus a small mean energy requires a large physical
budget even when the probability of satisfying every check is small.

**Why a check pays only for the regions it touches.** For each
correctable region, retain a basis of original checks modulo the
kernel of restriction to that region. The
[restricted space](../../../FTQCLean/Stabilizer/CheckCost/Incidence/BlockPrice.lean) and hence
the forced cut ebits are unchanged. A retained check must touch the
region. Sum the one-cut inequalities over at most $m$ regions and each
check enters at most $\min(W_j,m)$ times. This works separately on
each resolved branch before averaging over the hidden outcomes.

### Joint data and readout costs

A measured syndrome $t$ can be explained by a Pauli on $D$ data sites
and $R'$ wrong report bits. Specifically, change at most $R'$ bits
in the report and add the syndrome of a Pauli of weight at most $D$.
The explanation may be chosen after observing $t$. The counts need
not be independent or identify the physical faults that occurred.

With checks of weight at most $w+1$, take any positive integer $a$
and $\alpha,\gamma,\eta\ge0$ satisfying
$e^\eta(1+3e^{-\alpha})^{2(w+1)}(1+e^{-\gamma})^2\le 2$.
The [joint bound](../../../FTQCLean/Machine/Transport/Pricing/FaultCost.lean) gives

$$
(1-2w/a)k\eta \ \le\ M\ln 2
  +a\big(\beta\ln 2+\alpha\,\mathbb E D+\gamma\,\mathbb E R'\big).
$$

The [moment proof](../../../FTQCLean/Stabilizer/Hilbert/Recovery/FaultMoment.lean)
sums the two-radius fault-window bound against decreasing exponentials,
then uses the exponential of the mean on each branch. It includes
the old fixed-window estimate as a special case. All costs count
every attempt. Neither energy estimate certifies that an encoded
logical state has been preserved.

## Prior results and scope

Circuit depth lower bounds for low-energy states of code Hamiltonians
are known from [Anshu and Nirkhe](https://arxiv.org/abs/2011.02044)
and [Anshu, Breuckmann and Nirkhe](https://arxiv.org/abs/2206.13228).
The estimates here price moving-array resources for adaptive
protocols with a record-dependent report and a reference.

The Bell-reference test, cut-rank argument and the square-root depth
scale have precedents. [Delfosse, Beverland and Tremblay](https://arxiv.org/abs/2109.14599)
study Clifford measurements on connectivity graphs.
[Baspin, Fawzi and Shayeghi](https://arxiv.org/abs/2302.04317) treat
low-dimensional local operations with free classical processing.
[Chu and Jiang, Corollary 15 and Appendix A.4](https://arxiv.org/html/2609.39705v3)
give a reference-test converse for approximate adaptive extraction on
a fixed graph. Their Lemma 27 also relates exact tests to Pauli frames.
[Xu et al., Fig. 2 and Methods](https://arxiv.org/html/2308.08648v1)
analyze shuttling times, including the square-root duration of a
cubic-spline move, and discuss the large-size cost of idling.

The contribution here is an explicit moving-array converse combining
random stopping, output-dependent cuts, conditional costs and a noise
assumption restricted to displaced atoms. The third-moment argument
removes the joint survival hypothesis for the two mean-count penalties
on all attempts. These hypotheses differ from
those in the fixed-graph results. The finite inequalities are proved
in Lean. Priority over the literature is not established.

The model does not charge classical communication or impose a particular
tweezer control architecture. The random-subset dephasing model
excludes general collective phase drift, leakage and a bath with memory. A full
round of reference-preserving extraction, preparing a codeword, and
maintaining an already encoded memory are distinct tasks. A fresh Bell
input cannot be assumed at every step of an ongoing storage experiment.
In particular the bounds alone imply no general noise threshold or
impossibility of fault-tolerant computation.

## Reproduce

Run from the repository root with the pinned Lean toolchain.

```sh
tools/lake.sh build FTQCLean.Machine.Transport.Pricing.Attempt FTQCLean.Machine.Transport.Pricing.BasisCost
tools/lake.sh build FTQCLean.Machine.Transport.Pricing.JointRecovery FTQCLean.Machine.Transport.Dephasing.FixedCount
tools/lake.sh build FTQCLean.Machine.Transport.Dephasing.MarginalReadout FTQCLean.Machine.Transport.Dephasing.SharedFlags
tools/lake.sh build FTQCLean.Machine.Transport.Array.DistanceReadout FTQCLean.Machine.Transport.CodeTests.CheckCost
tools/lake.sh lean tests/RydbergTransport.lean
python3 tools/check_modules.py
python3 tools/check_doc_names.py
```

The [regression](../../../tests/RydbergTransport.lean) includes an adaptive
four-atom experiment with a two-tick CZ arm and an eight-tick move arm,
a framed test on the $[[4,2,2]]$ code and a joint fault that cannot be
explained by either of the separate single-fault allowances. It also
checks the shared-threshold example and both pulse-count consequences
for arbitrary codes with $k\ge16w$, score at least $1/2$ and CZ charge.
The energy regressions include the $11/50$ deficit for a four-site
experiment that stops immediately.
