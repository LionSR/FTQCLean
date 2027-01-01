# What a deadline costs at fixed logical payload

In the [direct readout model](readout-circuit.md) let $G_T$ be the fewest
two-qubit gates at depth at most $T$, with at least $k$ logical qubits,
$n$ physical sites and at most $A$ control wires. Write $e_T=G_T-n-2k$.
The optimum includes the data interactions, fanout and sign gates.

**Result.** With enough space and $A\ge n-k$,

$$e_T=\Theta(\sqrt{k}+k/T).$$

This holds uniformly in $T\ge 34$ as $k$ grows. The lower estimates apply
to all feasible widths, even unlimited fanout. The [static square-root
price](ancilla-cost.md) is attainable up to a constant at depth $O(\sqrt{k})$.
At smaller deadlines the $k/T$ term dominates. The required extra space
in this construction has the same order.

## Finite estimates

Let $t=\lfloor\sqrt{k}\rfloor$ and $s=\lfloor\sqrt{2t}\rfloor$.
For $T\ge18$ it suffices to take

$$n-k\ \ge\ \left\lfloor\frac{9k}{T-17}\right\rfloor+3t+5s+14.$$

Then

$$225 k\le4e_T^2+600e_T,\qquad
 12k\le(T+30)e_T,\qquad
 e_T\le\left\lfloor\frac{24k}{T-17}\right\rfloor+8t+12s+30.$$

At $T=3(t+4)$ the two floor fractions in the space and gate upper
bounds can both be dropped. These are finite sufficient budgets.
The optimum space needed to meet each deadline is a separate question.

For one million logical qubits, 1,031,248 sites and 31,248 controls,
the following are checked in [tests/DeadlineCost.lean](../../tests/DeadlineCost.lean).

| Layers | Lower bound on gates | Sufficient gates | Square orders |
|---:|---:|---:|---|
| 3,006 | 3,038,674 | 3,039,550 | 1001, 33, 5 |
| 300 | 3,067,612 | 3,114,214 | 105 copies of 99, then 44 and 10 |

[Sharing checks between squares](shared-checks.md) lowers the 300-layer
upper bound at these same register sizes to **3,083,052**. It also
determines the exact leading constants for short deadlines.

The short deadline forces at least **28,062 additional gates** at every
control budget of 31,248 or more. The longer schedule can also use as
few as 1,003,118 physical sites, 3,118 controls and 3,011,420 gates.

## Proof outline

* All sites touched at most twice form a **jointly correctable erasure**.
  To see this, correct single-site errors with singleton syndromes linearly.
  At each nonfixed site of degree two, two such errors span both axes. On
  a fixed site the restriction of every normalizer word is a stabilizer.
  Thus any normalizer word supported on those sites is a stabilizer. In
  particular, their total number is at most the check rank.
* Write $R$ for rank beyond singly touched sites and $H$ for excess
  incidences above three on rows visible off these sites. Let $B$ be the
  copying cost. The previous count yields $H+R+B\le e_T$. The corner
  moment gives $9k\le (T+21)H+27R$. The active checks alone must
  satisfy $3k\le T(R+B)+3R$. Adding gives the displayed obstruction.
* Three batches suffice for a Latin square of order $b$. Assign $b+1$
  slots in each batch by bipartite edge coloring. The rows in a batch
  commute on every site. Rows of distinct batches have a uniform order
  across sites, so their global commutation cancels the signs.
* Put many full squares in parallel and use at most two smaller ones for
  the remainder. Discard redundant rows and pad unused space at one gate
  per qubit. This construction has no fanout or sign gates.

These are new estimates for all-to-all, ideal direct circuits reporting
a distance-three stabilizer syndrome. The cost excludes single-qubit
operations. The proof does not model propagation of circuit faults.

## Lean statements

* [DoubleErasure](../../FTQCLean/Stabilizer/ErrorStructure/Erasure/DoubleErasure.lean) and
  [ActiveControls](../../FTQCLean/FT/Readout/ActiveControls.lean) prove
  `StabCode.IsGeneratedBy.corrects_double` and `PauliReadout.Direct.copy_charge`.
* [PeakPremium](../../FTQCLean/Stabilizer/CheckCost/Corners/PeakPremium.lean) proves
  `StabCode.IsGeneratedBy.peak_premium`.
* [DeadlineBlocks](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/DeadlineBlocks.lean) gives
  `StabCode.Batched.Fits.fill` with exact remainder accounting.
* [BatchClock](../../FTQCLean/FT/Readout/Clocks/BatchClock.lean) proves
  `PauliReadout.batch_clock` and `Direct.of_batches`.
* [DeadlineCost](../../FTQCLean/FT/Readout/Bounds/DeadlineCost.lean) proves
  `PauliReadout.deadline_bounds`, `deadline_order` and `square_deadline`.
