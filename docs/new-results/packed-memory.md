# Exact lifetime with seven spare syndromes

Let $n\ge40$ and $2^r=3n+1$ or $3n+8$. The first case fills
the syndrome space with the empty error and all labelled single
faults. The second leaves seven addresses. In **both** cases the
exact minimax probability of failure at payload $k=n-r$ on at
most $n$ data sites is

$$\mathcal R(n,J,p)=\min\left(1,J\min\left\{\binom n2p^2,\frac{np}2\right\}\right).$$

This statement is for all $0\le p\le1$ and any nonempty schedule
of $J$ block-rounds in the [ideal memory model](memory-direct-sum.md).
Any fixed set of $s$ locations has joint fault probability at most
$p^s$. Errors can be correlated and labels may depend on the support.
The decoder sees ideal syndrome increments, may process them jointly
and must answer. The optimization includes all stabilizer codes at
the specified payload. The converse does not assume distance three.

This result extends the [perfect-length analysis](memory-perfect.md)
to all physical rates in this length range and to odd ranks.
See `near_schedule_iff` and `within_near_iff` in
[FT/Memory/MandatoryAnswer/Near.lean](../../FTQCLean/FT/Memory/MandatoryAnswer/Near.lean). With $p>0$
and $0\le\varepsilon<1$ the exact lifetime is

$$J_{\max}=\left\lfloor\frac{\varepsilon}
{\min\{\binom n2p^2,np/2\}}\right\rfloor.$$

For instance, on 40 data sites storing 33 logical qubits the best
one-step risk is $39/80$ at $p=1/40$ and $5/8$ at $p=1/32$. The
crossover is at $p=1/39$. Keeping only a pair union bound would
overprice the second case.

## Why the seven extra addresses fail to buy time

Consider the family of supports corrected with every labelling.
Suppose the empty support and the singletons on $n-a$ sites are
correctable. Among those sites at most $\binom a2$ **pairs** can
also be correctable. See `CorrectsFamily.seven_trade` in
[SevenHoles.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SevenHoles.lean).

The case $a=1$ explains the obstruction. There are enough
addresses for all nine labels of one pair. But fitting that pair
would leave just **one** empty address. At this size a collision
between correctable labels would require a short stabilizer that
itself costs too much space. With all labels distinct the xor
of the used addresses vanishes, so a single missing nonzero
address is impossible. See [OneHole.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/OneHole.lean).
The other cases use short-stabilizer packing or a direct count.
The trade feeds the [pair lower bound](../../FTQCLean/FT/Memory/FailurePrice/PairGraph.lean).
Conversely a distance-three code corrects every single fault,
and the probability of at least two faults obeys both the pair
bound and the first-moment bound $np/2$.

## One plan meets both budgets

For $r\ge16$ impose controls, gates and depth caps on each
[direct extraction](packed-readout.md). Every maximum-payload
distance-three code in the two families achieves the optimal
memory price for every generating list. Thus one plan can attain
the fastest feasible extraction **and** the longest feasible
lifetime. The two tests are independent. This statement, including
the possibility of using fewer data sites, is
`direct_lifetime_iff` in [FT/Memory/CheckBudget/PackedPlan.lean](../../FTQCLean/FT/Memory/CheckBudget/PackedPlan.lean).

At $n=699{,}048$, $k=699{,}027$, $p=10^{-10}$ and
$\varepsilon=0.01$, a million wires leave 300,952 controls.

| Per-readout gate cap | Minimum layers | Controls used | Gates used | Maximum block-rounds |
|---:|---:|---:|---:|---:|
| 12,000,000 | 51 | 296,289 | 11,306,274 | 4,092,763 |
| 11,200,000 | 72 | 187,131 | 11,197,116 | 4,092,763 |

[PackedPlans.lean](../../tests/PackedPlans.lean) proves the two
equivalences for arbitrary nonempty schedules, including one step
or one layer past feasibility. [SingleNear.lean](../../tests/SingleNear.lean)
checks both branches of the probability formula.
[FT/Memory/MandatoryAnswer/NearPrice.lean](../../FTQCLean/FT/Memory/MandatoryAnswer/NearPrice.lean)
connects exact rational arithmetic to the real-valued risk criterion.

```sh
lake build FTQCLean.FT.Memory.CheckBudget.PackedPlan FTQCLean.FT.Readout.Bounds.WireTime FTQCLean.Stabilizer.CheckCost.Redundancy.SingleDensity
lake env lean --run tools/single_budget.lean risk 699048 1000000 1 10000000000
lake env lean --run tools/single_budget.lean lifetime 699048 1 10000000000 1 100
lake env lean --run tools/single_budget.lean joint 699048 300952 12000000 1 10000000000 1 100
lake env lean --run tools/single_budget.lean joint 699048 300952 11200000 1 10000000000 1 100
```

The error rate is per stored data location per block-round.
The model charges gates and layers for extraction but assumes
perfect extraction. No inference about noisy gates, measurement
errors, decoder runtime or wall-clock lifetime follows.
