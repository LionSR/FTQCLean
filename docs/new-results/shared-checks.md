# Sharp gate and control costs for short deadlines

In the [direct readout model](readout-circuit.md), take at least $k$ logical
qubits, distance at least three and a deadline of $T$ two-qubit layers.
Let $W_*(k,T)$ be the least possible number of controls and $E_*(k,T)$
the least possible gate excess $G-n-2k$. Each minimum ranges over
physical lengths $n$.

**Result.** For $T\to\infty$ with $T^2/k\to0$,

$$W_*(k,T)\sim3k/T,\qquad E_*(k,T)\sim12k/T.$$

A single circuit achieves both leading prices with $n-k=o(k/T)$.
The two separate minima need not have the same finite optimizer.
For prescribed registers, the minimum gate excess still has leading
term $12k/T$ whenever eventually $n-k\ge\delta k/T$ and
$A\ge n-k+(3+\delta)k/T$, for any fixed positive $\delta$.
These estimates sharpen the [uniform deadline bounds](deadline-cost.md)
in their short-deadline regime.

## One million logical qubits

Each row below is a **sufficient** budget certified in Lean.
The first row is the previous three-batch design.

| Design | Layers | Spare sites | Controls | Gate excess | Gates |
|---|---:|---:|---:|---:|---:|
| Separate squares | 300 | 31,248 | 31,248 | 82,966 | 3,114,214 |
| Shared, same physical and control budgets | 300 | 31,248 | 31,248 | 51,804 | 3,083,052 |
| Shared, one control per check | 300 | 10,476 | 10,476 | 51,804 | 3,062,280 |
| Shared, two fanout layers | 299 | 5,129 | 10,421 | 46,465 | 3,051,594 |
| Shared, fewest sites in this table | 251 | 3,315 | 13,260 | 53,556 | 3,056,871 |

At fixed registers the new schedule saves **31,162** gates in the
certified upper bound. The mixed 299-layer design cuts the earlier
spare-site budget by 83.6% and the gate excess by 44.0%. At its
register sizes the true minimum lies between **3,041,604 and 3,051,594**
gates. At any length a 299-layer solution needs at least 9,934 controls.
The smaller of the two fanout designs by site count takes only 251
layers before optional idle slots.

[ShortPrices tests](../../tests/ShortPrices.lean) check the individual
blocks, their joint clocks, the lower bounds and both end points of
the gate interval. [DeadlineCost tests](../../tests/DeadlineCost.lean)
give the baseline.

## Finite estimates

All plans satisfy
$$3k\le(T+3)A,\qquad 12k\le(T+30)(G-n-2k).$$

For any $h+30\le T$ and $1\le z\le 2^h$, put
$d=T-h-8$, $b=\lfloor(T-h)/3\rfloor-1$, $s=\lfloor\sqrt{k}\rfloor$.
There is a simultaneous choice of spare sites $R$, extra copies $C$
and gate excess $e$ with

$$R\le \frac{3k}{zd}+3s+22b,\qquad
  R+C\le \frac{3k}{d}+8s+23b,$$
$$e\le \left(12+\frac3z\right)\frac{k}{d}+12s+54b.$$

These suffice for every $n\ge k+R$ with $A\ge n-k+C$. One may take
$h$ fixed for each desired accuracy. For an explicit guarantee let
$q\ge1$ be integral and $h=\lceil\log_2(12q)\rceil$. If

$$T\ge\max((32q+1)(h+8),360q),\qquad k\ge(60qT)^2,$$

there is one circuit within $k/(qT)$ of both leading prices, using
at most $k/(qT)$ spare sites. The same error applies to both minima.
These thresholds are conservative. The table uses the sharper integer
costs of the actual selections.

## Construction

An augmented Latin square of order $b$ has $b^2+1$ sites, with $3b$
checks in three colors and a single common corner. Share these rows
among many squares. Let $M$ be the least odd integer at least $3z$.
Index a square by a slope $a\in[0,3z)$ and a translate $i\bmod M$.
Assign the three colors to groups $i,i+a,i+2a\bmod M$. Any two of
these addresses recover the square because doubling is invertible.
Every syndrome sees two colors, so single-site errors still separate.
Each individual square already commutes. We may choose **any subset**
of the $3zM$ squares.

* A selection of $l$ squares has $n=l(b^2+1)$ sites, at most $r=3Mb$
  checks, and accommodates $n-r$ logical qubits whenever $n\ge r$.
  The extra copies cost at most $r(z-1)$ gates. The certified premium
  is $3l(b-1)+r+rz$.
* Write the slope as a phase in three colors and a copy index in
  $[0,z)$. Rotate the three color windows by the phase. Within a
  window, each check reserves its own index for the corner and uses
  a second Latin address to number the other slots. The schedule is
  collision-free. Two colors may exchange order between squares.
  The crossing signs cancel **within each square**, so the circuit
  needs no sign gates.
* Use full blocks up to the payload, then select only the squares
  needed in a final, possibly narrower block. At most $b^2$ logical
  qubits remain for ordinary three-batch blocks. All clocks survive
  extracting a basis, running blocks in parallel and padding either
  time window.

These are new results for ideal all-to-all direct circuits. Only
two-qubit gates count. Neither fault propagation through the
measurement gadget nor geometric routing is included.

## Lean statements

* [LatinSharing](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/Sharing.lean) and
  [SharingClock](../../FTQCLean/FT/Readout/Latin/SharingClock.lean) give
  `Symp.Checks.Latin.Sharing.separate` and `clock`.
* [SharedBlock](../../FTQCLean/FT/Readout/Latin/SharedBlock.lean) and
  [SharedSizing](../../FTQCLean/FT/Readout/Latin/SharedSizing.lean) give
  `PauliReadout.Shared.selection`, `one_batch` and `pack`.
* [ShortDeadline](../../FTQCLean/FT/Readout/ShortDeadline.lean) proves
  `Shared.deadline`, `Shared.near` and `Shared.minimum`.
* [ShortPrices](../../FTQCLean/FT/Readout/Bounds/ShortPrices.lean) proves
  `PauliReadout.short_prices`, `ShortRegime.prices` and `ShortRegime.fixed_price`.
