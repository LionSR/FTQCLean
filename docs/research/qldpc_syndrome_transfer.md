# Ideal syndrome decoding under local channel noise

## What can be transferred

Fix a generating set of Hermitian stabilizer checks on $n$ qubits and a deterministic
choice $C(s)$ of minimum-weight Pauli with each attainable syndrome $s$. Ties can be
broken arbitrarily. The code may encode any number of qubits. Its input may be entangled
with an arbitrary finite reference. Measure the checks ideally after the noise.

The result is a statement about the **entire distribution** of the measured syndrome.
Write $\mu$ for its Born law. At sufficiently small local noise, the support of $C(s)$
under $\mu$ is locally stochastic at a rate $q$ independent of the block length and the
distance. Thus the random Pauli $E=C(s)$ has a local stochastic law and

$$
  \Pr[\operatorname{syn}(E)=t]=\mu(t)
$$

for every $t$. This equality gives access to arbitrary syndrome-only statistics, including
randomized postprocessing with fixed conditional laws, joint deadline events and expected
work. The distribution of $E$ can depend on the input. Its logical action need not model
the physical channel. A separate argument bounds the trace distance of the corrected
state to the original input, reference included.

The distinction matters in the question at the end of
[Zhao, Yuan and Liu, arXiv:2612.37329, Section V](https://arxiv.org/abs/2612.37329).
Their decoder is a function of the checks and the syndrome. Their local stochastic model
in Eq. (2) allows arbitrary error labels conditional on the support. An exact synthetic
law suffices for their runtime guarantees. In particular, no Pauli twirl is applied to
the input or the noise.

## Ordered local channel theorem

Let $w$ bound check weight and $b$ bound checks per qubit. Write $\Delta=b(w-1)$.
Consider any ordered sequence of trace-preserving Kraus channels. The operators of
each location act on at most $r$ qubits. Each qubit sees at most $D$ locations.
Supports may overlap, the factors need not commute, and there is no growth condition on
graph balls. A circuit of $D$ layers with disjoint supports per layer is one instance.
The operators are on the entire register with the identity on untouched qubits.
The joint channel is their composition, with a separate environment for each location.

### Syndrome law for runtime analysis

The model with the best uniform dependence on degree and incidence here is
`SyndromeTransfer.LocalChannel.MixedNoise.models`. Let $\delta$ bound the
half-diamond distance to the identity at every gate and let $\epsilon$ bound
the worst-input entanglement infidelity. For $D,r\ge1$ and $0<q\le1$, put
$$
 \alpha=\min\{\epsilon,(2\delta+\epsilon)^2/(1-\epsilon)\}.
$$
An **exact locally stochastic Pauli model** of the measured syndrome at
site rate $q$ exists whenever
$$
 \max\{4D\epsilon,\;32r(\Delta+1)D^2\alpha\}
     \le q^r\le \frac{1}{4r(\Delta+1)}.
$$
The inequalities imply $\epsilon<1$. For weak noise at fixed $r$, the two
terms have the distinct scales $D\epsilon$ and $D^2(\Delta+1)\delta^2$.
An arbitrary decoder can run on the physical syndrome. There is no extra
sampling step or need for access to the noise environment. The synthetic
model is a probability witness and can use different representatives of
one syndrome. Its rate need not hold for the deterministic correction itself.

The proof uses the [environment split](#an-exact-kraus-split-with-separate-energy-bounds),
[resampling](#resampling-supports-with-marks) and
[projection to qubits](#from-faulty-locations-to-covered-qubits) below.
The separate [mixed recovery estimate](#a-single-budget-for-coherent-and-stochastic-noise)
bounds the actual corrected channel and the support of a particular
minimum-weight correction, with stronger hypotheses.

### Starting point for deterministic correction

Choose $0<u<1$, $a>0$, $0\le z\le1$, and write

$$
 x=u(1-u)^\Delta,\qquad
 A=a\left(\frac{\sqrt{x}}{(1+a)^D}\right)^{3r}.
$$

For each location take any Kraus representation $K_j$ supported there. Suppose that

$$
 \max_{\rho}\left(1-\sum_j|\operatorname{tr}(\rho K_j)|^2\right)\le A^2 z^{2r}
$$

with the maximum over density matrices. A sufficient condition is that the channel's
half-diamond distance from identity is at most $A^2 z^{2r}$. **For unitary locations
a half-diamond distance at most $A z^r$ suffices.** The metrics in Lean are on the
embedded channel. The same support and logical bounds below hold, with parameter $z$.
They are `SyndromeTransfer.LocalChannel.Noise.recovery` with `Rates.paired` or
`Rates.locations` below.
For $D,r\ge1$, one can take $u=1/(\Delta+1)$ for $\Delta>0$ and $a=1/(3Dr-1)$.
All estimates are finite block inequalities.

The bridge in `KrausCenter.exists_residual_le_iff` is exact. The maximum above is the
least $t$ for which there is a single vector $c$ with $\sum_j|c_j|^2\le1$ and

$$
 \sum_j(K_j-c_jI)^\dagger(K_j-c_jI)\preceq t I.
$$

Project zero onto the compact convex set of vectors $(\operatorname{tr}(\rho K_j))_j$.
For comparison see [Fung and Chau, Eq. (12) and Lemma 3](https://arxiv.org/abs/1404.3309)
for the supporting-plane argument in the square-root fidelity convention. Testing on a
purification proves the two diamond implications. For a unitary the purified output
remains pure, so the trace distance is exactly the square root of the infidelity.
The expansion uses supported Pauli strings to certify correction and keeps the whole
operator remainder together in norm estimates. Trace preservation contracts the
unmarked locations in circuit order. This avoids a factor for the number of Pauli labels.

### Improved dependence on gate size

The same theorem admits a second choice of $A$, implemented as `Rates.locations`.
For $0\le s\le1$ and $2Ds\le u$ take

$$
 c=\big((1-u)(1-s)^{2D}\big)^{\Delta+1},
 \qquad A=s(\sqrt{uc}\,c)^r.
$$

For example take $D\ge1$, $0<\alpha<1$, $u=\alpha/(\Delta+1)$ and $s=u/(2D)$.
Bernoulli's inequality gives $c\ge(1-\alpha)^2$, so `Rates.explicit` allows

$$
 A=\frac{\alpha}{2D(\Delta+1)}
   \left((1-\alpha)^3\sqrt{\frac{\alpha}{\Delta+1}}\right)^r.
$$

This sufficient amplitude scales as $D^{-1}(\Delta+1)^{-1-r/2}$ for fixed $r$.
The qubit-only counting argument with $u\asymp1/(\Delta+1)$ and
$a=1/(3Dr-1)$ instead gives $D^{-1}(\Delta+1)^{-3r/2}$ for fixed $r$.
Neither formula is claimed to be sharp. To target a particular readout rate $q$
with $6r(\Delta+1)q\le 1$, `Rates.target` gives a convenient finite condition

$$
 24Dr(\Delta+1)\eta\le q^{r/2},\qquad
 u=\frac1{6r(\Delta+1)},\qquad z=\sqrt{6r(\Delta+1)q},
$$

where $\eta$ is the square root of the worst-input entanglement infidelity, or
any upper bound on it. Here $r,D\ge1$. This is the choice $\alpha=1/(6r)$.

The counting graph has one vertex for each reported qubit and one per fault
location on each side. Connect two vertices when their sets of affected qubits
meet or touch across a check. A union of whole components projects to a union
of whole active qubit components. Hence if there are $j$ marked fault locations
in that union, it has at most $rj/2$ reported qubits. It also fixes exactly the
observed fault mask. For counting only, independently mark qubits with probability
$u$ and locations with probability $s$. Closing all marks in the external
boundary costs at most one factor $c$ per qubit in the projection. A marked
location therefore pays for its entire footprint for a single factor $s c^r$.
The root estimate uses $u$ for each prescribed qubit. In the unrooted estimate
each relevant component has a fault with a nonempty footprint and there are
at most $2Dn$ such candidate fault locations.

### Charging a whole channel difference

There is a second expansion for arbitrary local channels. Put
$\delta=\max_\ell \tfrac12\|\Phi_\ell-I\|_\diamond$, using the embedded channels.
For $0\le u,z,s\le1$ and $Ds\le u$, define
$$
 c=((1-u)(1-s)^D)^{\Delta+1}.
$$
If $2\delta\le s(u z c^2)^r$, `Rates.channel` and the `.joint` case of
`Noise.recovery` give
$$
  q=u z,\qquad
  \tfrac12\|\mathcal P\mathcal V-\mathcal V\|_\diamond
       \le \exp(nu z^{\lceil d/2\rceil})-1,
$$
where $\mathcal V$ encodes and $\mathcal P$ applies the noise and ideal recovery.
Here and below $q$ is a locally stochastic rate for the *reported support*. For
$r,D\ge 1$ a convenient sufficient condition from `Rates.channel_target` is
$$
  8r(\Delta+1)q\le1,\qquad 32Dr(\Delta+1)\delta\le q^r,\qquad
  u=\frac{1}{8r(\Delta+1)},\qquad z=8r(\Delta+1)q .
$$

To see where the linear dependence on $\delta$ enters, reserve a special identity
label and expand each Kraus operator with a prescribed coefficient on that label.
The vector of these coefficients has squared norm exactly one. The remaining
labels include the identity as well. On the two sides of a matrix element,
declare the location faulty if **either** label differs from the special label.
On summing the labels, a fixed clean location gives $I$, a fixed faulty one gives
$\Phi_\ell-I$, and an unrestricted one gives $\Phi_\ell$. Thus the entire sum
for an exact pattern with $j$ faulty locations costs at most $(2\delta)^j$,
even after selecting outcomes. The proof in `ChannelMasks.joint_cylinder` uses
the singular value decomposition for the selected expectation, which is a
contraction on the full trace class. The expanded terms may have either sign or
be complex.

Counting a location once keeps the active set fixed and can at worst halve its
incidence count. Local minimality therefore still pays once for each reported
qubit. A dangerous component needs at least $\lceil d/2\rceil$ incidences. In
the same counting graph there are now at most $Dn$ candidate fault locations.
The paired convention remains useful for a small *amplitude*, particularly
coherent noise.

### A single budget for coherent and stochastic noise

A gate can have a small coherent rotation and a nonzero stochastic error at
the same time. Optimizing over the previous two bounds separately can miss
the correct scaling when many such gates touch a qubit. For each gate $\ell$,
let $k_\ell\le r$ bound its footprint, $\delta_\ell$ bound its half-diamond
distance from the identity and $\epsilon_\ell$ bound its worst-input
entanglement infidelity. Write $T_v$ for the locations touching qubit $v$.
Take $r\ge1$ and $0<q\le u=1/[8r(\Delta+1)]$. A sufficient condition is

$$
 \max_v\sum_{\ell\in T_v}
 \left(\frac{2\delta_\ell+2\epsilon_\ell}{q^{k_\ell/2}}+
        \frac{\epsilon_\ell}{q^{k_\ell}}\right)
 \le \frac{1}{16r(\Delta+1)}.
$$

Then the observed correction is locally stochastic at rate $q$, and the
encoded half-diamond error is at most
$\exp(nu(q/u)^{d/2})-1$. In particular there is no need to charge all
one-qubit operations at the rate of the largest gate, or all locations at
the strength of the noisiest one. With common bounds $\delta,\epsilon$ and
at most $D$ locations per site, a simpler sufficient inequality is

$$
  [32Dr(\Delta+1)(\delta+\epsilon)]^2 + 32Dr(\Delta+1)\epsilon \le q^r.
$$

For the proof use the closest Kraus expectation vector $c$ and put
$R_j=K_j-c_j I$, $m=\|c\|^2$. Then $0\le1-m\le\epsilon$ and
$\sum_j R_j^\dagger R_j\le\epsilon I$. Group all local pairs of Pauli
labels into three disjoint events before taking norms.

* Both labels scalar give $m\,\mathrm{id}$.
* Both labels residual give the completely positive map
  $\Psi(X)=\sum_j R_j X R_j^\dagger$ with $\|\Psi\|_\diamond\le\epsilon$.
* Exactly one residual, including both orientations in the same sum, gives
  $(\Phi-\mathrm{id})+(1-m)\,\mathrm{id}-\Psi$. Its diamond norm is at most
  $2\delta+2\epsilon$.

An unrestricted gate still gives $\Phi$. Thus the product bound for exact
patterns uses the corresponding norms without enumerating individual Pauli
strings. In the auxiliary graph put a mark of charge $k_\ell$ or $2k_\ell$
for a single or double change. Use the same footprint in either case. The
sum of charges in a component dominates the two-sided cost, and a double
change only pays once for its boundary.

More generally, take $0\le u,z\le1$, $q=u z^2$ and
$f=(1-u)^{\Delta+1}$. Choose nonnegative prices $s_{\ell,1},s_{\ell,2}$
with $\sum_{\ell\in T_v}(s_{\ell,1}+s_{\ell,2})\le u$ for each $v$.
The sufficient conditions before simplifying constants are

$$
 2\delta_\ell+2\epsilon_\ell\le
     s_{\ell,1}(\sqrt q\,f^3)^{k_\ell},\qquad
 \epsilon_\ell\le s_{\ell,2}(q f^4)^{k_\ell}.
$$

The product bound for closing incident marks follows from
$\prod_i (1-s_i)\ge1-\sum_i s_i$. The earlier explicit choice gives
$f^{4r}\ge1/2$. The Lean results are `Mixed.Budget.target`,
`Mixed.Budget.uniform`, `LocalChannel.MixedNoise.recovery` and
`LocalChannel.MixedNoise.diamond` in `SyndromeTransfer`.

### An exact Kraus split with separate energy bounds

Here is a dimension-independent channel lemma useful for distinguishing
stochastic and coherent faults. For one trace-preserving channel $\Phi$ on
a finite register let $\delta$ bound its half-diamond distance to the
identity and $\epsilon<1$ bound its worst-input entanglement infidelity.
Take the minimizing state $\rho$ of the center argument above and write
$$
 c_j=\operatorname{tr}(\rho K_j),\quad f=\sum_j |c_j|^2,\quad
 B=\sum_j \overline{c_j}K_j,\qquad H=B/f .
$$
We have $1-\epsilon\le f\le1$. Split each Kraus operator into two branches,
with a distinct environment flag for each,
$$
 G_j=c_j H,\qquad J_j=K_j-c_j H.
$$
The cross terms vanish by $\sum_j\overline{c_j}J_j=0$. This construction
preserves the channel, trace preservation and the entire centered residual.
The inequalities from `KrausCenter.exists_principal` are
$$
 \begin{aligned}
 \sum_j J_j^\dagger J_j+\sum_j(G_j-c_j I)^\dagger(G_j-c_j I)&\preceq\epsilon I,\\
 \sum_j(G_j-c_j I)^\dagger(G_j-c_j I)&\preceq
 \min\left\{\epsilon,\frac{(2\delta+\epsilon)^2}{1-\epsilon}\right\} I.
 \end{aligned}
$$
The second left-hand side equals $(B-fI)^\dagger(B-fI)/f$.
For the key estimate (`average_le`) purify $\rho$ as $u$ and an arbitrary
test state as $v$. Apply $(\Phi-t\,\mathrm{id})\otimes\mathrm{id}$ to
$|v\rangle\langle u|$ and multiply the result on the right by $u$.
The output vector is $((B-tI)\otimes I)v$. The dyad has trace norm one.
This bounds $\|B-tI\|_\infty$ by $\|\Phi-t\,\mathrm{id}\|_\diamond$.
Use $t=f$ and the triangle inequality. The proof applies in the original
Kraus representation, even if $K_j$ acts on a small part of a much larger
register.

[Gottesman, Lemma 1.3](https://www.cs.umd.edu/~dgottesm/QECCbook-2024.pdf)
and the library's `IndependentNoise.exists_kraus_near_id` bound a leading
operator and a **sum of squared operator norms** for the other operators.
Here the complementary cost uses the **operator norm of the sum**
$\sum_j J_j^\dagger J_j$. Keeping the whole positive operator permits
a different dimension dependence. The branch $G$ has Kraus rank at most
one. Its direction is fixed by $\rho$ and need not be the leading Choi
eigenvector of [Carignan-Dugas et al., Definition 2](https://arxiv.org/abs/1904.08897).
Both branches remain in the channel.

### Resampling supports with marks

`Gibbs.Frozen.target` gives a second transfer criterion independent of
the size of the local label alphabet. Each trajectory can mark a set of
active locations $Z$ in its environment. Every nonzero path in that
trajectory must contain $Z$. Freeze those support bits. In each refined
syndrome fiber give every feasible **support** $E$ weight $x^{|E|}$,
shared equally between its labels. This counts admissible exterior
supports once, even when a single active gate admits many Pauli labels.

For a cell with physical support $F$ let $L\subseteq F$. Suppose its total
energy, summed over syndromes and trajectories with $Z\cap L=\varnothing$,
is at most $\alpha^{|L|}\epsilon^{|F\setminus L|}$. Exchanging cells
of equal refined syndrome forces $Z\cap (F\setminus E)=\varnothing$.
The terms on $E\setminus F$, $F\setminus E$ and $E\cap F$ then have
respective weights $x$, $\alpha/x$ and $\epsilon$. The degree-$g$ graph
criterion for a synthetic support law of rate $q$ is
$$
 x+\epsilon\le q(1-p)^g,\qquad x+\epsilon+\alpha/x\le p(1-p)^g.
$$
For example take $x=q/4$, $p=1/[2(g+1)]$. It suffices that
$4(g+1)q\le1$, $4\epsilon\le q$ and $32(g+1)\alpha\le q$, with
$q>0$. The conditional mixture over marks is used in the proof alone.

### From faulty locations to covered qubits

`SmallSetFlip.sum_cover_le` is a separate classical bound. Suppose
$\Pr[L\subseteq X]\le\prod_{\ell\in L}p_\ell$ for every set $L$ of faulty
locations. A location $\ell$ can expose any subset of $T_\ell$. Choose
target qubit rates $0\le q_v\le1$ and nonnegative shares $a_\ell$ with
$$
 \sum_{\ell:\ v\in T_\ell}a_\ell\le1,\qquad
 p_\ell\le a_\ell \prod_{v\in T_\ell}q_v.
$$
Then $\Pr[R\subseteq\bigcup_{\ell\in X}T_\ell]\le\prod_{v\in R}q_v$.
To see this, pick an uncovered site of $R$, sum over its possible covering
locations, and remove the entire footprint of the chosen location.
An induction keeps all previously selected faults in the event and pays
their rates separately. No conditioning on a rare prior choice is needed.

For at most $D\ge1$ locations per site and $r$ sites per location take
$a_\ell=1/D$. Then `IsLocalStochasticSet.spread` requires just $D p\le q^r$.
For $D$ identical nonempty size-$r$ footprints, let each singleton fault
event have mass $p$ and let the remaining $1-Dp$ be fault free. Covering
the whole footprint has probability $Dp$, so this criterion is sharp.
For equal degree bounds $V$ in both directions, $p\le s^V$ gives rate
$2s$ since $V\le 2^V$. This improves the earlier $2^V s$ neighborhood
bound in the library, which remains available as a corollary.

### Combining the three bounds

The graph of locations joins two gates touched by the same check.
A closed neighborhood has size at most $r(\Delta+1)D$, by taking the
closed qubit neighborhoods of a single footprint, then all incident
locations. An empty footprint gives an isolated vertex. Since a given
check meets at most one component of the active union, exchanging that
component of two paths with the same syndrome preserves the syndrome.

Expand each split channel as a scalar plus supported Pauli terms.
Every occurrence of $J_j$ must carry a non-scalar **label** because its
scalar coefficient is set to zero. The full supported Pauli set, including
the identity, remains available in this part. Mark exactly these locations.
At a site of $L$ in the resampling bound, only residuals of $G_j$ are
allowed. Sum the adjoint squares there at cost $\alpha$. At the other
active locations use both branches at cost $\epsilon$. An inactive
constrained gate costs $f\le1$. Unrestricted locations use the entire
trace-preserving map. Induction over the ordered product, followed by
summing the syndrome instrument, gives `MarkedExpansion.energy`.

Apply the resampling bound with location rate $t=q^r/D$ and
$g+1=r(\Delta+1)D$. Its three constraints on $t,\epsilon,\alpha$ give
the displayed conditions of `MixedNoise.models`. Projecting back to
qubits costs only $Dt=q^r$. Equality of the physical readout follows
from `syndromeLaw_congr`, which treats arbitrary finite references.

## When many errors have the same syndrome

The dependence on $D$ and $\Delta+1$ in the target rates is necessary, up to
constants at fixed $r$, for a **deterministic minimum-weight representative**.
Consider an $r$ by $w$ register with one $X$-parity check on each row. Thus
$b=1$ and $\Delta=w-1$. Use the product of row cat states as input and $D$
independent locations on each column. Each location acts on $r$ qubits. There
are $N=wD$ locations altogether. All column reflections $P_j=\prod_i Z_{ij}$
interchange the input and one common orthogonal state, whose syndrome is all ones.

For a reflection $P$, put $E=(I+P)/2$ and $F=I-E$. The Kraus operators
$z E+F,\sqrt{1-|z|^2}E$ multiply the off-diagonal block $E\rho F$ by $z$.
The half-diamond distance is exactly $|1-z|/2$ when both sectors occur.
The probability that all checks fire is
$$
 B=\frac{1-\operatorname{Re}\prod_{\ell=1}^N z_\ell}{2}.
$$
Every minimum-weight correction of this syndrome has weight $r$, so its chosen
support has probability at least $B$ and any reported rate must obey $q^r\ge B$.

Take $z=(1-2p)e^{2i\theta}$ at each location. This is a rotation and an independent
reflection with probability $p$. The squared half-diamond distance is
$p^2+(1-2p)\sin^2\theta$ and a scalar split has squared residual
$p+(1-2p)\sin^2\theta$. For $0\le p\le1/2$, $Np\le1/4$ and
$0\le N\theta\le\pi/2$ with $\theta\ge0$, the finite lower bound is
$$
 q^r\ \ge\
 \frac{1-(1-2p)^N}{2}+(1-2p)^N\sin^2(N\theta)
 \ \ge\ \frac{Np+(2N\theta/\pi)^2}{2}.
$$
Consequently the pure stochastic and pure coherent endpoints require respectively
$p=O(q^r/[D(\Delta+1)])$ and
$\theta=O(q^{r/2}/[D(\Delta+1)])$ in this regime. This tests the readout claim,
which is uniform over codes and inputs. The example has a low-distance code.
It gives no converse for logical failure or for the running time of a decoder.
The stabilizer checks, physical supports, exact syndrome probability and the
inequalities are proved in `SyndromeTransfer.Concentration.ArrayCode`, in
particular `born`, `necessary` and `mixed_necessary`. The local channel calculation
is in `ReflectionPhase`.

### A sharp leading term for serial composition

For a density matrix $\rho$, write $e_\rho(\Phi)$ for the entanglement
infidelity relative to the identity. Let $\Phi=\Phi_1\cdots\Phi_N$ be any
ordered product of channels on one finite-dimensional register. No locality or
commutativity is needed. Put $\delta_i=\tfrac12\|\Phi_i-I\|_\diamond$. Then

$$
 \left|e_\rho(\Phi)-\sum_i e_\rho(\Phi_i)\right|
 \le \left(\sum_i\delta_i\right)^2-\sum_i\delta_i^2.
$$

This is `KrausCenter.abs_infidelity_sub_sum_le`. For a short proof, subtract
the identity and the linear terms from a product $F_1\cdots F_N$ and call the
result $R$. If $R'$ is the same expression for the tail, then
$R=F_1R'+(F_1-I)\sum_{i>1}(F_i-I)$. Contractivity of $F_1$ yields the displayed
bound on $\|R\|_\diamond/2$ by induction. The amplified remainder on a
purification is Hermitian and traceless, so testing it against the same
purification costs only half the trace norm. All the single-channel
infidelities in the formula use that one input.

This gives $U=N\epsilon+N(N-1)\delta^2$ for uniform individual bounds.
For the row-check array take all $z_\ell=z$ and set
$\epsilon=(1-\operatorname{Re} z)/2$ and $\delta=|1-z|/2$. These are exact
parameters. The chosen input attains the worst-case infidelity of **every**
location. `ArrayCode.composition_born` and `ArrayCode.metrics_necessary` give

$$
 (1-2(N-1)\delta)U\ \le\ B\ \le\ U,\qquad B\le q^r.
$$

The relative gap for $U>0$ goes to zero when $N\delta$ goes to zero.
Indeed $(1-\operatorname{Re} z)/2=(1-|z|^2)/4+|1-z|^2/4$. Apply the
geometric-sum bound $|1-z^N|\le N|1-z|$ and its reverse with factor
$1-(N-1)|1-z|/2$ to both $z$ and $|z|^2$. This argument covers all
complex multipliers in the unit disk, including intermediate noise regimes.
The leading coefficient is sharp for serial composition. The general
qLDPC sufficient rate above still has larger constants.

The distinction between linear and quadratic accumulation is established
in the literature. [Carignan-Dugas, Wallman and Emerson, Theorems 1, 3 and 4](https://arxiv.org/pdf/1610.05296)
give average gate fidelity bounds using component fidelities and unitarity.
[Iverson and Preskill, Eq. (89)](https://arxiv.org/pdf/1912.04319) analyze
linear and quadratic terms for repeated logical channels of a repetition
code. The estimate here uses individual diamond distances in its cross terms,
applies separately to each input, and has a finite error estimate for a
family of syndromes. No optimality at finite accumulated angle is asserted.

### Randomization and the optimal synthetic law

The previous obstruction concerns a prescribed selection rule. If a synthetic
Pauli need only reproduce the syndrome, auxiliary randomness is allowed.
Write $F(s)$ for the rows whose checks fire. For **any** normalized probability
law on the row syndromes and $q\ge0$, `ArrayCode.models_iff` proves
$$
 \exists\ \text{synthetic Pauli law at rate }q
 \quad\Longleftrightarrow\quad
 \Pr[R\subseteq F(s)]\le (w q)^{|R|}\quad\text{for every set of rows }R.
$$
Necessity follows by summing over one chosen site in each row of $R$.
For sufficiency choose a column independently and uniformly in each fired row
and put a single $Z$ there. Requiring two different sites in the same row
gives probability zero. For sites in different rows the column selections
supply exactly the needed factor $w^{-|R|}$.

In the physical example all probabilities outside the two syndromes are
zero. For $r,w\ge1$, `fixed_iff` gives the criterion $B\le q^r$ for any
deterministic minimum-weight selector. The theorem `born_models_iff` gives
the criterion $B\le(wq)^r$ for an arbitrary synthetic law. The **best synthetic
rate is exactly $B^{1/r}/w$**. This distinction is relevant to runtime because
the synthetic law need only reproduce the decoder's input. `Models.transfer`
is the general transfer theorem for this purpose.

### A general randomized construction

For **independent one-qubit channels** the improvement is not confined to
disjoint rows. Let $f_i=1-\sum_j|\operatorname{tr}(K_{ij})/2|^2$.
The theorem `SyndromeTransfer.Gibbs.independent_models` gives a synthetic
local stochastic law of rate $q$ for the exact readout if
$$
 0<q,\qquad 8(\Delta+1)q\le1,\qquad
 120(\Delta+1)\max_i f_i\le q .
$$
Here $\Delta$ can be the actual maximum co-check degree. In the one-row
example with a single layer of coherent rotations, $\Delta+1=w$,
$f_i=\sin^2\theta$ and the optimal rate is $\sin^2(w\theta)/w$.
Its ratio to $w f_i$ tends to one for small $w\theta$. This gives a
matching degree power at low noise for an arbitrary synthetic law. It
does not imply sharpness for stochastic errors or for logical error.

The representative is sampled conditionally on $s$ from **all** Pauli labels
with that syndrome, with weights $x^{|\operatorname{supp} e|}$ for
$x=2q/15$. This is the conditional law of a depolarizing prior with total
nonidentity probability $3x/(1+3x)$ per qubit. The measured probabilities
remain those of the original channel. No sampler, posterior oracle or decoder
tie-breaking rule is required by the resulting transfer.

Here is why the conditioning costs only one degree factor. Write $Z(D)$ for
the sum of prior weights in a set of labels $D$ and $m(D)$ for the squared
norm of the sum of their physical path amplitudes, including the Kraus and
reference coordinates. Within each syndrome fiber the proposal probability
is the prior weight times $m/Z$ on that fiber. Cauchy–Schwarz bounds this
ratio by the sum of the ratios on any partition, with zero for empty cells.

Fix a proposed label $e$ covering $R$. For a physical label $u$ in the same
fiber expose the components $K$ of the union of their supports meeting $R$.
Write $E,F$ for their supports on $K$. Both supports avoid the external
boundary of $K$. The triples $(K,E,F)$ partition the physical labels for
fixed $e$. For each nonempty physical cell fix one $u$. Replace the inside
of $e$ by that of $u$. The syndrome is unchanged because no check crosses
between these components and the remaining active sites. The resulting label
in the physical cell, together with the at most $3^{|E|}$ possible colors
on $E$, recovers $e$. Its weight changes by $x^{|F|-|E|}$. Thus summing
over proposals cancels the denominator for the physical cell.

For the remaining numerator, `Gibbs.energy_cell` bounds the sum over
syndromes by $\alpha^{|F|}$ with $\alpha=3\max_i f_i$. This is a bound on
coherently summed amplitudes, using the channel on every unrestricted qubit.
For fixed $K$, summing over $E,F$ with $R\subseteq E$, $E\cup F=K$ costs
$$
 a^{|R|}(a+\alpha/x)^{|K\setminus R|},\qquad
 a=3x(1+\alpha/x).
$$
Apply the rooted percolation estimate with $p=1/[2(\Delta+1)]$.
The two required inequalities are $a\le q(1-p)^\Delta$ and
$a+\alpha/x\le p(1-p)^\Delta$. These give the displayed constants in
`Gibbs.Local.target`. The argument is general for any local syndrome map
with the stated cell energy bound.

## Repetition blocks on arbitrary outer CSS codes

The rectangular inner code is a familiar construction. See
[Piedrafita and Renes, Section 2.2](https://arxiv.org/pdf/1704.05857)
for the fixed $X$ gauge of Bacon–Shor with the top-row and left-column
logical operators. Here it is applied to each site of an arbitrary outer
CSS code, keeping track of the measured generators.

In `CSSCode.PhaseRepeat` the map `spread` sends a binary label $z$ to
$r$ identical rows. Its transpose `parity` sums the rows in each column
over $\mathbb F_2$. The inner $X$ checks enforce agreement of phase labels
within each column. The outer $X$ checks act on the top row and the outer
$Z$ checks are repeated. The new $Z$-stabilizer space is the image of the
old one under `spread` and the $X$-stabilizer space is the preimage under
`parity`. Every $X$ logical class has a representative on row zero.
A $Z$ logical representative fills entire columns.

Applying this construction first in the opposite basis with length $w$
and then with length $r$ gives `rectangle`. Its parameters are exactly
$$
 (n,k,d_X,d_Z)\longmapsto (rwn,k,w d_X,r d_Z).
$$
For outer row weights $a,b$ and column weights $c,d$ in the $X,Z$
matrices, the new bounds are $\max\{wa,2\},r\max\{b,2\}$ and $c+2,d+2$,
respectively. These are `parameters` and `sparsity`. For fixed positive
$r,w$ this preserves bounded check weights and participation and any
positive asymptotic rate and relative distance, with changed constants.

### Exact conversion of the optimal model rate

Take a distribution $\mu$ on the rectangular checks for which **only
the original outer $X$ checks can fire**. Denote its restriction to these
syndrome bits by $\nu$. For any $0\le q\le1$, `Columns.rectangle_iff`
in `SyndromeTransfer` gives
$$
 \operatorname{Models}(M_{\rm rect},\mu,q)
 \iff
 \operatorname{Models}(M_{X,\rm outer},\nu,wq^r).
$$
Here the right-hand model need only reproduce the phase syndrome. One
can delete its bit labels without changing that syndrome. The statement
permits arbitrary correlations among the outer syndrome bits.

For `height_iff`, every positive-mass label of a physical witness has zero
inner syndrome. Its phase labels are constant down each column. Requiring
a set $T$ of columns to have nonzero phase thus costs at most $q^{r|T|}$.
Conversely, repeating a rate-$q^r$ phase error down whole columns gives a
rate-$q$ model because every physical target set of size $m$ touches at
least $m/r$ distinct columns.

For `width_iff`, column parity projects any physical witness to the outer
phase register. The union bound over the $w$ copies costs a factor of $w$
per outer site. To reverse it, sample one uniform copy independently at
each site of any outer witness. A required set containing two copies of
a site is then impossible. Otherwise the choice probability is $w^{-m}$
for $m$ required copies and cancels exactly the projection cost.

## A finite theorem for one-qubit channels

For each qubit $i$ take any Kraus family $K_{ij}$ satisfying
$\sum_j K_{ij}^\dagger K_{ij}=I$. The joint noise in this theorem is the tensor product
of these channels. Set

$$
 f_i=1-\sum_j|\operatorname{tr}(K_{ij})/2|^2,\qquad
 x=u(1-u)^\Delta,\qquad 0<u<1,\quad 0\le z\le1.
$$

If $\sqrt{3 f_i}\le (4/27)x^{3/2} z$ for every qubit, then

$$
 \Pr_{s\sim\mu}[R\subseteq\operatorname{supp} C(s)]\le (u z^2)^{|R|},
 \qquad
 \tfrac12\|\rho_{\rm recovered}-\rho_{\rm input}\|_1
 \le \exp(nu z^d)-1 .
$$

The second claim holds for any lower bound $d$ on the code distance. The first uses no
distance assumption. These follow from `SyndromeTransfer.independent_recovery` and
`SyndromeTransfer.Rates.paired` with one location per qubit, one qubit per location,
the auxiliary probability $u$ and the counting parameter $1/2$.
The noise metric $f_i$ is the Kraus trace expression for entanglement infidelity at the
maximally mixed state. For $K_i=\exp(-\mathrm i\theta_i P_i)$ with $P_i$ a nonidentity
Hermitian single-qubit Pauli, $f_i=\sin^2\theta_i$. Thus $z$ can be proportional to the
rotation amplitude and the logical bound has power $d$ in that amplitude. For a distance
at least $c\log n$, taking $z<e^{-1/c}$ makes the bound decay exponentially in $d$.
The estimate is conservative and can exceed one for a finite block.

## Why the two powers differ

1. Expand a density-matrix expectation as pairs of Pauli paths with a common syndrome.
   The local Gram matrix is the inner product between columns of the Kraus coefficients.
   By Cauchy–Schwarz the identity column costs at most one and the sum of the norms of the
   other columns costs at most $\sqrt{3 f_i}$. Fix an exact mask of nonidentity labels on
   either side of a set of locations and keep any subset of outcomes. The norm after
   summing all untouched channels is bounded by the product of the indicated costs.
   Taking absolute values of individual paths first would lose this bound.
2. Join qubits sharing a check. Mark the union of the reported support and every site
   exposed to a fault on either side. On any union $K$ of active connected components,
   replacing the correction by either Pauli error inside $K$ preserves all check parities.
   Minimality gives $2|C\cap K|\le F_K$ and $2|K|\le3F_K$, where $F_K$ counts fault
   incidences on both sides. For a prescribed set $R\subseteq C$ keep exactly the components
   meeting $R$. Their union is uniquely determined and $F_K\ge 2|R|$. A local mask inside
   $K$ and on its external boundary, together with a test on the report, specifies the event.
3. The counting estimate is $\sum_K x^{|K|}\le u^{|R|}$ over all connected-component
   covers of $R$. To see this, independently open each site with probability $u$.
   Opening all of $K$ and closing its external boundary has probability at least $x^{|K|}$.
   These events are disjoint because the open components reached from $R$ recover $K$.
   This argument uses an auxiliary percolation measure only for counting.
4. For logical recovery, charge the correction against the opposite side on each component.
   If the combined cost is less than $d$, the restriction of each corrected error has
   zero syndrome and weight below $d$, hence acts as a stabilizer. A test centered by
   subtracting its ideal expectation is a contraction and vanishes on all such pairs.
   Inclusion-exclusion over costly components bounds the remaining signed sum. Intersection
   events force disjoint components, so the required costs add. The resulting exponential
   has argument $nu z^d$.

## Logical operations

For any encoder $V$ onto the code, let $\mathcal V$ be its channel. If $\mathcal P$
is ordered noise followed by ideal recovery, `LocalChannel.Noise.diamond` proves
the joint estimate above and, in the paired convention,

$$
 \tfrac12\|\mathcal P\mathcal V-\mathcal V\|_\diamond
 \le \exp(nu z^d)-1.
$$

The pure-state reduction `IndependentNoise.half_diamondNorm_le_of_pure` uses the
reference flags of $(|u\rangle|0\rangle+|v\rangle|1\rangle)/\sqrt2$ for a general
unit dyad $|u\rangle\langle v|$. The off-diagonal reference block of a Hermitian
matrix costs at most half its trace norm by splitting into positive and negative
parts. This cancels the input normalization exactly.

The typed relation `SyndromeTransfer.LocalChannel.Implements` compares a physical
implementation after input encoding to a logical operation followed by output encoding.
`Implements.isometry` starts from an exact intertwining identity on the code.
`Implements.protect` adds the above recovery error after the ideal operation.
`Implements.comp` adds errors when composing implementations, even when the
intermediate registers have different sizes from the endpoints. The bound uses the
triangle inequality and contractivity on both sides. No hypothesis that the *actual*
state at an intermediate boundary belongs to the code space is needed.

### Interleaved noise in a gate circuit

Consider $t$ layers of disjoint gates of arity at most $s\ge1$. For ideal full-register
unitaries $G_i$ supported on the respective gate sets, the actual Kraus operators are
$K_{ij}G_i$, where $K_{ij}$ describe arbitrary local errors as above. An idle location
can be included as an identity gate. The product of the ideal gates must implement the
desired logical isometry on the code. No Clifford hypothesis is required.

`Circuit.effective` and `Effective.implements` in `SyndromeTransfer.LocalChannel` give
the preceding bound after one ideal recovery, using

$$
 r=s^t,\qquad D=\sum_{i=0}^{t-1}s^i.
$$

Conjugate each error by the remaining ideal gates. This preserves either strength bound
and enlarges its support by at most a factor $s$ per layer. An output site sees at
most $1+sD_{\rm previous}$ propagated locations because the last ideal layer has at
most $s$ inputs per output. In contrast, [Han et al., Eqs. (A10)–(A19)](https://arxiv.org/abs/2609.20537)
use a coloring to obtain depth at most $t s^{2t-1}$ for the propagated coherent
errors. The bound here requires only the number of locations per output site.
`Effective.step` also permits a layer with distinct forward and backward influence
bounds. All physical Kraus locations use a common finite label type, which can be
padded with zero operators.

This permits parallel gates between distant groups of atoms at the algebraic level.
It assigns no physical cost to their arrangement, movement or measurement and does
not construct a fault-tolerant syndrome-extraction circuit.

## Runtime consequences and the verification boundary

Two distinct routes are available. Both use results of the paper outside Lean.

* **Transfer of all the published stochastic guarantees.** Take any synthetic rate $q$ at most
  $1/[8(e\Delta)^7]$ for the paper's bounds $w,b\ge2$. Theorems 1 and 3 of Zhao,
  Yuan and Liu apply verbatim to the representative distribution. In particular, expected
  sequential work is $O(n)$ and expected parallel time is $O(\log n)$. For the stated
  runtime tails take $q>0$. Applying `MixedNoise.models` with fixed $r$ allows
  $\epsilon=O(\Delta^{-7r}/D)$ and $\delta=O(\Delta^{-(7r+1)/2}/D)$
  with sufficiently small constants. Thus at $r=D=1$ the stochastic
  strength can be of order $\Delta^{-7}$, and the coherent amplitude can
  be of order $\Delta^{-4}$, including for the published tails.
* **A larger sufficient rate for the means via a direct work estimate.** Let $W_k$ be
  the vertices lying in connected sets of size at least $k$ at least half occupied by
  the **minimum-weight correction**. For $\xi>1$, $0\le\sigma\le1$, $q\le\sigma^2$ and
  $2\xi\sigma\le v(1-v)^\Delta$, Lean proves
  $$
    \mathbb E\left[\sum_{k=1}^n \xi^k |W_k|\right]
      \le \frac{\xi}{\xi-1}nv.
  $$
  Each dense set pays for every smaller scale by a geometric sum. The bound includes
  equality in the smallness condition. Apply the deterministic cost estimates (B17)
  and (B19) of the paper with $\xi=2^{1/16}(e\Delta)^2$ or absorb their strictly smaller
  base into this one. They charge the sum above with constant coefficient sequentially
  and coefficient $O(1/n)$ on parallel fallback. This gives the same mean running times
  when $q\le [v(1-v)^\Delta/(2\xi)]^2$. Taking $v=1/(\Delta+1)$ gives an allowed
  **representative** rate of order $\Delta^{-6}$. For one-qubit locations and fixed
  incidence, `Rates.channel_target` then allows half-diamond strength of order
  $\Delta^{-7}$ for general channels. For coherent errors, `Rates.target` allows
  half-diamond strength of order $\Delta^{-4}$. In the infidelity parameter alone,
  the sufficient rate is of order $\Delta^{-8}$. This comparison
  is with applying the published time bound to the representative distribution. The
  larger rate here comes with a mean bound only. Eq. (B17) uses the support of
  the minimum-weight correction. The estimate for an arbitrary randomized
  representative cannot be substituted directly into that equation.
  `Models.expected_cost_le` requires a pointwise bound for every input Pauli
  with that syndrome.

The formal statements `ReadoutLaw.eq_pushforward`, `ReadoutLaw.transfer`,
`expected_scaleWork_le` and `ReadoutLaw.expected_cost_le` are in the namespace
`SyndromeTransfer`. The implementation of IDLS, its worst-case cost envelopes, and
the asymptotic statements of the paper are external. The theorem on the actual Born
distribution has no hypothesis about those algorithms.

## Relation to previous work and limits

[Han et al., arXiv:2609.20537, Theorems 18 and 19, Appendix C](https://arxiv.org/abs/2609.20537)
prove minimum-weight logical-error thresholds against bounded-depth local coherent and
CPTP noise by a connected-component expansion. Their setup allows multiqubit locations.
Their Eqs. (C38), (C40), (C46) and (C47) have distance powers $d/(2r)$ in the
coherent and general strengths. Here the respective powers are $d/r$ in unitary
half-diamond strength and $\lceil d/2\rceil/r$ in the direct channel estimate. This comparison concerns
the powers at small noise, with different constants and finite-size forms. Keeping
both sides of the density matrix separate gives a distance power in the coherent amplitude
and permits a rooted estimate on measured supports. The half-diamond estimate compares
the recovered encoded channel with the ideal encoder itself. Any final trace-preserving
decoder that inverts the ideal encoder preserves the inequality by contractivity.
[Huang, Doherty and Flammia, arXiv:1805.08227](https://arxiv.org/abs/1805.08227)
already obtain distance-power suppression for coherent noise for fixed codes. The issue
for growing families is control of the prefactor and the base uniformly in $n$.

These are code-capacity results. They need a joint ideal check measurement. A fluctuating
global beam, unbounded-range correlated noise, erasures with side information, imperfect
checks and queue stability in a repeated experiment require additional analysis. No
threshold for a particular neutral-atom device is inferred from these conservative constants.

## Reproducing the checks

Run `lake build FTQCLean.FT.Decoding.SyndromeTransfer.GibbsChannels FTQCLean.FT.Decoding.SyndromeTransfer.ReadoutConcentration`
from the repository root with
the pinned toolchain and the Mathlib cache. The public library entry point is
`import FTQCLean`. The new results were developed and checked in Lean by OpenAI Codex
(GPT-6).
