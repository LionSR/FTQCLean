# How often can the detector miss a leak?

The [perfect-report result](leakage-flags.md) reduces the optimal
leading wire count by a factor of four. The amount retained under
incomplete reporting depends on **how the miss probability scales
with the physical leakage rate**.

Let $p$ be the independent start probability on each wire and round
and $\mu$ the probability of missing an actual start. Set
$m=\min(\ell,T)\ge2$, $\delta=mp$ and $N=k+\lceil\log_2\lceil T/m\rceil\rceil$.
Use the four-layer toric circuit, perfect closing syndrome and target
$2^{-k}$ with $k\ge2$. The labels of all covered sites may be arbitrarily
correlated. There are no ordinary faults in the optimality statements.

## The wire-cost curve

As $\delta\to0$ through positive values and $\log_2(1/\delta)=o(N)$, put

$$
z=\max\{\delta,\sqrt{\delta\mu}\},\qquad b=\log_2(1/z).
$$

The optimum side is asymptotic to $2N/b$ and the optimum number of
wires to $16(N/b)^2$. The upper bound uses one reported bit per spatial
group of four wires and $m$-round window. The lower bound lets a decoder
see every individual successful report. The same limits hold for both.

Write $A$ for the number of wires at either optimum or in the explicit
construction, and $B$ for the record-only optimum. In Lean, `Cost.curve`
and `Cost.ratio_iff` give

$$
a=\frac{\log(\max(\delta,\mu))}{\log\delta},\qquad
(1+a)^2\,A/B\to1,\qquad
A/B\to\frac{1}{(1+\alpha)^2}\iff a\to\alpha \quad(\alpha\ge0).
$$

The first limit permits arbitrarily varying miss probabilities, including
exactly zero. Some consequences are

| Detector miss probability | Limiting fraction $A/B$ |
| --- | ---: |
| Any fixed positive value, however small | $1$ |
| $\delta^{1/4}$ | $16/25$ |
| $\sqrt\delta$ | $4/9$ |
| $\delta$ or smaller | $1/4$ |

These are leading limits. A fixed miss probability can still save
substantial resources in a finite design.

## Finite designs

For ten million rounds, lifetime ten and target $2^{-40}$, the following
sizes pass the rational test in [LeakageMisses.lean](../../tests/Leakage/Misses.lean).

| Start probability | Miss probability | Sufficient side | Wires |
| ---: | ---: | ---: | ---: |
| $10^{-7}$ | $10^{-2}$ | 33 | 4,356 |
| $10^{-7}$ | $10^{-3}$ | 21 | 1,764 |
| $10^{-7}$ | $10^{-4}$ | 17 | 1,156 |
| $10^{-7}$ | $10^{-6}$ | 13 | 676 |
| $10^{-7}$ | $10^{-7}$ | 11 | 484 |
| $10^{-10}$ | $10^{-6}$ | 7 | 196 |
| $10^{-10}$ | $10^{-9}$ | 5 | 100 |

The last row is optimal even with uncompressed reports. The last two
rows both beat the record-only lower bound of 324 wires from
[FT/Counting/Leakage/Optimum.lean](../../tests/Leakage/Optimum.lean). The other
sufficient sides need not be optimal.

## Why the square root is necessary

The proof uses independent visible and hidden layers of rates

$$
v=p(1-\mu),\qquad h=\frac{p\mu}{1-v}.
$$

A physical start is their union. Given a visible start, the hidden mark
has no extra effect. `detection_law` verifies for the entire physical
set $U$ and reports $V\subseteq U$ the joint mass
$\Pr_p(U)(1-\mu)^{|V|}\mu^{|U\setminus V|}$. Invalid pairs have zero
mass. The reports involve no false positives in this model.

A fixed decoder's worst risk is exactly the probability of sets on
which some legal assignment defeats it. Choose a visible set of minimum
conditional risk and keep that input fixed. This yields a record-only
decoder for the hidden layer. Ignoring the hidden faults also gives
a fully informed decoder for the visible layer. Both single-layer
converses therefore apply. The hidden rate contributes its square root
at the two-column exponent, which explains the crossover at $\mu=mp$.

For the upper bound the same coarse decoder handles even joint
local-stochastic layers, with an extra ordinary fault rate $p_o$.
The geometric ratio in [the flag estimate](leakage-flags.md) becomes

$$
74e\left(4mv+2\sqrt{(16m+2)p_o+4mh}\right).
$$

The optimum statements assume independent physical starts and independent
per-start misses. They do not cover a detector with false positives,
delayed reports inaccessible to the decoder, or a general coherent
leakage process. No cost of implementing the detector is assumed.

## Lean map

The namespace is `Toric.Extraction.Leakage.Partial` under `FT/Counting/`.

| File | Theorem |
| --- | --- |
| `FT/Counting/Leakage/Partial.lean` | `failure_le`, the joint upper bound |
| `FT/Counting/Leakage/Decision.lean` | `Leakage.worst_iff`, exact risk from legal labels |
| `FT/Counting/Leakage/Information.lean` | `Reliable.hidden`, `Reliable.reported`, `reliable_of_fits` |
| `FT/Counting/Leakage/Detection.lean` | `detection_law`, `active_law` |
| `FT/Counting/Leakage/MissBudget.lean` | `Reliable.demand_le`, `sized_works` |
| `FT/Counting/Leakage/MissScaling.lean` | `optimal_and_recommended` |
| `FT/Counting/Leakage/Savings.lean` | `Cost.curve`, `Cost.ratio_iff`, `power_saving`, `fixed_misses` |
