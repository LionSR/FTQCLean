# Can a coherent error space hide logical information?

Research note by Codex (GPT-6), December 2026. All linked finite statements were checked in Lean. The order estimate follows by elementary substitution. Priority for the extensions is unverified.

Take an $[[n,k]]$ qubit stabilizer code $S$. Its coherent radius-$e$ error space $B_e(S)$ is the span of every Pauli error of weight at most $e$ acting on every codeword. This includes coherent superpositions across supports. For any subspace, protection at test weight $q$ means that every nonzero subspace invariant under the commutant of the compressed $q$-site operators has at least the specified dimension. See the [definition and operational consequences](qldpc-barriers.md#from-logical-paths-to-protected-subspaces).

Write $k_m(S)$ for the number of logical pairs commuting with **all** normalizer errors of weight at most $m$. Put $m=2e+q$ with $q>0$. Let $t$ be the logarithm to base two of the largest protected dimension of $B_e(S)$ at weight $q$.

$$
  k_m(S)\ \le\ t\ =\ k_m(T_e)\ \le\ k .
$$

Here $T_e$ is the largest possible input subspace producing the same coherent error space. It is itself a stabilizer code. Thus $t$ is integral. At distance greater than $m$ both inequalities are equalities. Beyond that range the first inequality can have arbitrarily large slack. Even observing the entire sequence of coherent spaces from radius $e$ onward need not recover $k_m(S)$.

The standard background includes [Poulin's gauge formalism](https://arxiv.org/abs/quant-ph/0508131), [Bény, Kempf and Kribs on compressed error products, Theorem 11](https://arxiv.org/pdf/0705.1574) and the intertwining relation of [Vy, Wang and Jacobs, Eq. (1)](https://arxiv.org/pdf/1210.8007). The results below address the exact minimum invariant dimension throughout a coherent error space. They give neither a fault-tolerant decoder nor a lower bound on the lifetime of a memory.

## Recovering the largest input from syndrome translations

For any set $D$ of Paulis, let $H=\widehat S$ be the binary stabilizer subspace, $N=H^\perp$ its normalizer, and $[E]$ the binary class of $E$. Set

$$
 F_D=\{v:\ \forall E\in D,\ \exists E'\in D,\ [E]+v-[E']\in N\}.
$$

These are precisely the [periods of the represented syndromes](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/ErrorPeriods.lean), pulled back to physical Paulis. They form a subspace containing $N$. Keep the checks in $F_D^\perp\subseteq H$, including their signs. Call this code $T_D$. If $D$ is the Pauli ball, write $T_e$.

* [`StabCode.errorSpan_le_iff_le_errorSeed`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/ErrorSeed.lean) says that the error span of *any* input $Q$ lies in the error span of $S$ precisely when $Q$ lies in the code space of $T_D$. The proof eliminates every syndrome component that an allowed error sends outside the span.
* `StabCode.errorSpan_eq_iff_errorSeed_eq` classifies equality of the two spans by equality of the two signed seeds.
* Let $U_m(S)$ be the span of the normalizer errors of weight at most $m$ and let $\rho$ denote half the symplectic rank. [`StabCode.protects_codeSpace_iff`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/LocalDimension.lean) gives $k_m(S)=\rho((H+U_m(S))^\perp)$ for the original code. [`StabCode.protects_errorSpace_iff_seed`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/ErrorProfile.lean) applies the general [interior theorem](../../../FTQCLean/Quantum/Code/Preparation/NoiseConverse.lean) to $T_e$. The lower inequality is `StabCode.distanceQubits_le_errorSeed`.

## Why the error space cannot exceed the input dimension

[`StabCode.protects_errorSpace_le`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/PeriodProtection.lean) proves $t\le k$ without any locality, distance or purity condition. `StabCode.DistGE.protects_errorSpace_iff` gives the exact below-distance statement. The key [binary theorem](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/PeriodLift.lean) holds already for $m\ge 2e$.

Let $T=T_e$, $V=U_m(T)$ and $P=(\widehat T+V)^\perp$. If $\rho(P)>0$, some coset of $V$ inside $\widehat T^\perp$ has no representative of weight at most $m$. In a shortest word of that coset, choose two pieces $a,b$ of weight $e$ each. By [`Symp.exists_disjoint_lifts`](../../../FTQCLean/Symplectic/DisjointLifts.lean), every weight-at-most-$e$ replacement of $a$ modulo $V$ is disjoint from every such replacement of $b$. An overlap would shorten the word.

Each $x\in P$ translates the radius-$e$ syndrome set. Choose $a_x$ of weight at most $e$ with $f(x)=x+a-a_x\in N$, and obtain $g(y)=y+b-b_y\in N$ the same way. Both corrections lie in $V$ by their weight, and the two families of corrections have disjoint supports. Thus the symplectic pairing satisfies

$$
 \langle f(x),g(y)\rangle=\langle x,y\rangle .
$$

[`Symp.ebitNum_le_of_pairing`](../../../FTQCLean/Symplectic/PairingRank.lean) gives $\rho(P)\le\rho(N)=k$ even though the two maps can be different and nonlinear. Choose representatives modulo the radical on the left. Their images remain distinguishable modulo the radical by testing against the right map.

## Which checks can disappear?

Write $B_4(n,e)=\sum_{j=0}^{e}3^j\binom nj$. A period requiring at least $r>0$ errors to reproduce on checks supported in $A$ forces *every* syndrome on checks supported in $A^c$ to have a representative of weight at most $e-r$ there. [`StabCode.cover_compl_of_period`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/PeriodCovering.lean) applies the period twice, deleting $A$ at each application, then uses stabilization of the sequence of syndrome balls.

* For a deleted weight-$w$ check, [`StabCode.lost_check_bound`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/PeriodBounds.lean) gives $2^{\max(0,n-k+1-2w)}\le B_4(n-w,e-1)$. If every generator has weight at most $w$ and $B_4(n,e-1)<2^{n-k+1-2w}$, the seed is unchanged by `StabCode.IsGeneratedBy.errorSeed_eq_of_rank`. No degree bound is required.
* A check survives if there are $e$ other nonzero checks on pairwise disjoint supports outside its support, by [`StabCode.mem_hat_errorSeed_of_disjoint`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/PeriodPacking.lean). Consequently [`StabCode.errorSeed_copies`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/ErrorCopies.lean) gives exact recovery for more than $e$ independent copies, even with long checks.

## Sharp order of the array size for a prescribed gain

Set $g=t-k_m(S)$ and let $r=\dim H-\dim\widehat T_e$ count independent checks lost. The [rank comparison](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/ProtectionGain.lean) and [`StabCode.period_mul_protected_ball_le`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/PeriodVolume.lean) give

$$
 g\le r,\qquad 2^r B_4(t,e)\le B_4(n,e).
$$

Indeed [`Symp.exists_information_sites`](../../../FTQCLean/Symplectic/InformationSites.lean) selects $t$ **whole sites** carrying independent pairs of Pauli coordinates. Distinct low-weight errors there have distinct syndromes on $T_e$. Each syndrome has $2^r$ lifts in the original ball. The selection uses [Cauchy–Binet](../../../FTQCLean/ForMathlib/Matrix/CauchyBinet.lean) in characteristic two. Terms from coordinate selections interchanged by the pairing cancel, leaving a [nonsingular union of pairs](../../../FTQCLean/ForMathlib/Matrix/PairedColumns.lean). Comparing outer shells gives [`StabCode.protected_ball_length`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/ProtectionGain.lean),

$$
 2^g\max(0,t+1-e)^e \le n^e .
$$

Conversely take any $e,q,g\ge1$, $b=\lceil g/e\rceil$ and $d=2(e+\lceil q/2\rceil)+1$. [`StabCode.exists_errorSeparation` and `StabCode.card_flagRegister`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/FlaggedFamily.lean) exhibit two stabilizer codes $T,R$ on

$$
 n=g d^2(2e\,2^b+1)+e\,2^b
$$

sites. Their error spaces agree at **every radius at least $e$**. At weight $2e+q$ their respective protected counts are $0$ and $g$. At weight $q$ their common radius-$e$ space protects exactly $g$ qubits. Together the finite bounds show that the minimum length needed for a gain of $g$ is $\Theta_{e,q}(g\,2^{g/e})$ as $g$ grows with $e,q$ fixed.

The [general construction](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/FlaggedErrors.lean) starts with any code encoding at most $e b$ qubits. The example uses $g$ copies of a rotated surface code. Repeat each check on an odd number of layers, adding auxiliary sites. Add $e b$ independent constraints to $R$ to form $T$. Their [logical labels](../../../FTQCLean/Stabilizer/CheckCost/SilentPairs/LogicalFlags.lean) span a maximal commuting logical subspace. The [auxiliary tags](../../../FTQCLean/Symplectic/SyndromeFlags.lean) make every flag string attainable without increasing the error radius once it reaches $e$. On the other hand [short tests of the joint kernel](../../../FTQCLean/Symplectic/FlagKernel.lean) force the protected Paulis of $T$ into an isotropic space.

These additional checks are long. The examples do not establish a separation for bounded-weight qLDPC families in the regime of the recovery criterion. The universal upper bound by input dimension has only been established here for stabilizer inputs. The exact role of an arbitrary nonstabilizer input in that bound remains open.

## Verification

```sh
tools/lake.sh build FTQCLean.Stabilizer.Hilbert.ProtectedDimension.FlaggedFamily \
  FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ProtectionGain \
  FTQCLean.Stabilizer.ErrorStructure.Barriers.PeriodBounds
python3 tools/check_modules.py
```
