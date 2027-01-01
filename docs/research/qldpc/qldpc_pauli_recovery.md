# One syndrome decoder for many Pauli laws

A recovery theorem often assumes a known noise distribution. A local
stochastic bound usually specifies a whole set of distributions, and an
array can change its error correlations across a run. What is lost by
choosing a syndrome decoder once and using it for every allowed law?

## A distribution-free comparison

Fix a finite qubit stabilizer code and any isometric encoder $U$ onto
its code space. Let $\mathcal A$ be **any** set of Pauli probability
laws on the physical sites. Assign a target error $\epsilon(p)$ to
each $p\in\mathcal A$. The following requirements are equivalent.

1. One quantum recovery, an arbitrary trace-preserving Kraus family
   from the physical system to the logical register, has entanglement
   infidelity at most $\epsilon(p)$ under every $p\in\mathcal A$.
   The input for this test is maximally mixed on the logical register.
2. One quantum recovery has half diamond distance to the logical
   identity at most $\epsilon(p)$ under every $p\in\mathcal A$.
3. One probability distribution on syndrome correction tables has
   failure probability at most $\epsilon(p)$ under every $p\in\mathcal A$.
   A table succeeds when its correction and the actual error belong
   to the same stabilizer coset up to phase.

See [`PauliRecovery.lean`](../../../FTQCLean/Stabilizer/Decoding/PauliRecovery.lean),
`StabCode.PauliRecovery.Model.robust_iff` and
`Capacity.one_sub_entFidelity_le_half_diamondNorm`. Any loss lying
between the two quantum losses has the same feasible targets. The
feasibility claim permits different recoveries for different metrics.
In fact, the construction from a randomized table meets its targets
simultaneously in both metrics. No convexity of $\mathcal A$ is needed.

The interface takes a finite abelian error label group $V$, physical
Paulis $P(v)$, a syndrome map $\sigma$ and a subgroup $T\le V$.
It requires equality of syndromes to mean that $P(v)^{-1}P(u)$ is in
the normalizer, and $u-v\in T$ to mean that this product is a stabilizer
up to phase. `full` verifies these conditions for all binary symplectic
labels with any generating set. `phase` verifies them for phase errors on
a CSS code with any complete bit-check matrix, including redundant rows.

## Why a single table distribution suffices

Fix a quantum recovery $D$. For each error label $v$ let $f(v)$ be
the entanglement fidelity of the composite channel with that particular
error. Pick any distinct cosets with a common syndrome, represented by
$P_i$. Then

$$
   \sum_i f(v_i)\le1.
$$

To see this, choose an anchor $P_0$. The relative errors $P_0^{-1}P_i$
act on the code by Hilbert–Schmidt orthogonal logical unitaries $L_i$.
If $K_a$ are the Kraus operators of the recovered anchor branch,
Bessel's inequality bounds the sum of $|\operatorname{Tr}(K_a L_i)|^2$
over $i$ by $d\operatorname{Tr}(K_a^\dagger K_a)$, with logical
dimension $d$. Sum over $a$ and divide by $d^2$. See `sum_score_le` and
[`Capacity.sum_entFidelity_precomp_le`](../../../FTQCLean/Quantum/Channel/Recovery/ErasedSymmetries.lean).

In each coset choose a representative maximizing $f$. The bound makes
its score an affordable probability of choosing that correction in
its syndrome row. Allocate any leftover probability arbitrarily.
Sampling rows independently gives a table whose success on **each
individual error** is at least $f(v)$. Linearity gives this dominance
for all mixtures at once (`Model.dominating`, `CosetDecoding.Dominates.bound`).

In the other direction, fix a deterministic table. Two of the errors
that it corrects are either in distinct syndrome sectors or in the
same stabilizer coset. Knill–Laflamme gives a single quantum recovery
that inverts every successful branch, including on entangled inputs.
Averaging over tables is a physical mixture of Kraus families.
Convexity of the half diamond distance bounds the result by the
failure probability, since a successful branch costs zero and any
channel costs at most one (`Model.realize`, `randomized`, `implement`).

## Known prior and limitations

For a given $p$, the [existing maximum-likelihood construction](../../../FTQCLean/Stabilizer/Decoding/MLDecoding.lean)
chooses the heaviest stabilizer coset in each syndrome. Write $s$ for
its success probability. The chain of bounds is tight, with one
recovery attaining $F_e=s$ and $\tfrac12\|\Phi-\mathrm{id}\|_\diamond=1-s$
(`Model.optimal`).

Optimal entanglement fidelity for a known Pauli channel is
[Fletcher, Section 2.7, Theorem 1](https://arxiv.org/pdf/0706.3400).
See also [Balló and Gurin, Eq. (7) and the discussion after Eq. (8)](https://arxiv.org/pdf/0905.3838)
for the likelihood formula and channel uncertainty. Here the proof
works pointwise in the error and compares the two error criteria.
No priority claim is intended.

The tables may be exponentially large. There is no assertion of
efficient maximum-likelihood optimization, sampling, or implementation.
This result uses a fixed encoder, ideal syndrome access and a Pauli
mixture with no additional side information. Coherent superpositions
of Pauli errors need a different argument. For a constructive
sufficient condition in that setting see
[syndrome transfer](qldpc_syndrome_transfer.md).

## Verification

```sh
lake build FTQCLean.Stabilizer.Decoding.PauliRecovery
```

The Lean development is by OpenAI Codex (GPT-6).
