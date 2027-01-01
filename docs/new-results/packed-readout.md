# All direct readout budgets at maximum payload

For each rank $r\ge16$, use the longest distance-three binary
stabilizer block with at most $r$ independent checks. Keep its full
logical payload $k=n-r$. Write $\ell(x)=\lceil\log_2 x\rceil$.
[PackedLength.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/PackedLength.lean)
and [the one-error classification](single-exact.md) give

$$n=\begin{cases}(2^r-1)/3&r\text{ even},\\
(2^r-8)/3&r\text{ odd}.\end{cases}$$

This is also the shortest one-error block for that payload. The
following readout prices are results of this library. They concern
[direct plans](../../FTQCLean/FT/Readout/DirectPlan.lean) with
all-to-all two-qubit gates. Each measured generator has its own
control group, grown by a doubling tree from a product input.
Data operations can overlap this growth. Every qubit can take part
in at most one two-qubit gate per tick. Sign corrections count for
both depth and gates. The converse allows redundant checks and any
choice of code. The construction implements the joint syndrome
measurement, including its phases.

## Three tests decide feasibility

Let $w=\lfloor(3n+1)/4\rfloor$, $d=2\lfloor r/2\rfloor$ and
$q=r-2-\ell(d)$. The first possible readout takes $L=q+d$ ticks.
For a deadline $T\ge L$ compute

$$c=\max\left(\{1\}\cup
\left\{\left\lceil\frac{w-2^j}{T-1-j}\right\rceil
\mathrel{\Big|}0\le j<\min(T-1,\ell(w))\right\}\right).$$

A budget of $A$ control wires **in addition to** the $n$ data wires
and $G$ two-qubit gates is sufficient exactly when

$$ T\ge L,\qquad A\ge rc,\qquad G\ge r(w+c-1). $$

The two minima at fixed $T$ are simultaneous. Every extra control
beyond the $r$ seeds costs exactly one extra gate in an optimal
schedule. See `exact_budgets` and `exact_prices` in
[ExactClocks.lean](../../FTQCLean/FT/Readout/Clocks/ExactClocks.lean).

For the reverse calculation, $A<r$ or $G<rw$ rules out every
deadline. Otherwise put

$$a=\min\left(\lfloor A/r\rfloor,\lfloor G/r\rfloor-w+1,2^{q+1}\right),
\qquad j=\ell(a).$$

The fastest clock is
$\max(L,j+1+\lceil(w-2^j)/a\rceil)$.
[InverseClock.lean](../../FTQCLean/FT/Readout/Clocks/InverseClock.lean)
proves this inversion, including both endpoints. It needs no search
over deadlines or codes.

## What an extra layer buys

Here $r=21$, $k=699{,}027$, $n=699{,}048$ and $w=524{,}286$.
Even with unlimited controls the first 33 layers cannot suffice.

| Layers | Fewest controls | Total wires | Fewest two-qubit gates |
|---:|---:|---:|---:|
| 34 | 573,447 | 1,272,495 | 11,583,432 |
| 35 | 543,270 | 1,242,318 | 11,553,255 |
| 40 | 430,080 | 1,129,128 | 11,440,065 |
| 50 | 304,752 | 1,003,800 | 11,314,737 |
| 51 | 296,289 | 995,337 | 11,306,274 |
| 72 | 187,131 | 886,179 | 11,197,116 |
| 100 | 126,042 | 825,090 | 11,136,027 |
| 1,000 | 11,130 | 710,178 | 11,021,115 |
| 524,286 | 21 | 699,069 | 11,010,006 |

In particular a million wires suffice at 51 ticks and fail at
50. With the same wires and 11.2 million gates the optimum is
72 ticks. The [joint memory theorem](packed-memory.md) gives
these statements together with the maximum storage lifetime.

`tools/single_budget.lean` uses arbitrary-precision integers and
prints CSV. The following commands also test the even ranks.

```sh
lake build FTQCLean.FT.Memory.CheckBudget.PackedPlan FTQCLean.FT.Readout.Bounds.WireTime FTQCLean.Stabilizer.CheckCost.Redundancy.SingleDensity
lake env lean --run tools/single_budget.lean rank 16 21 22 63 64 65
lake env lean --run tools/single_budget.lean deadline 699048 33 34 35 50 51 72
lake env lean --run tools/single_budget.lean hardware 699048 300952 11200000
```

## Scaling with the deadline

Let $A_*,G_*$ denote the two minima. If $T/r\to a$ is finite
along feasible deadlines, then $a\ge2$ and

$$\frac{A_*}{n},\quad\frac{G_*-rw}{n}
\ \longrightarrow\ \frac{3}{4(a-1)}.$$

At the fastest deadline $L/r\to2$, so controls and extra gates
each cost $3n/4+o(n)$. At $3r$ ticks both leading costs halve.
For faster-growing deadlines define
$E=T-\max(0,r-2-\ell(T))$. At every feasible clock

$$(E-2)(A_*-r)\le rw\le(E+1)A_*,
\qquad G_*=rw+A_*-r.$$

Consequently if $T=o(n)$ then both $EA_* /(rn)$ and
$E(G_*-rw)/(rn)$ tend to $3/4$. The finite inequalities still
apply at the serial endpoint where the two costs separate. See
[Productive.lean](../../FTQCLean/FT/Readout/Productive.lean)
and [PackedCurve.lean](../../FTQCLean/FT/Readout/Bounds/PackedCurve.lean).

## Pricing a fixed machine

Let $b=\min(\lfloor A/r\rfloor,\lfloor G/r\rfloor-w+1)\ge1$.
The fastest depth is either
$\max(L,\ell(\min(b,w))+\lceil w/b\rceil)$ or one tick less.
If $rb/n\to s$ for any finite $s\ge0$, the optimum $T_*$ satisfies

$$\frac{T_*b}{n}\longrightarrow\max(2s,s+3/4).$$

This includes the serial case and all intermediate sublinear
allocations. In particular if $A/n\to u$ and $(G-rw)/n\to v$
are positive and finite, $s=\min(u,v)$ and

$$T_*/r\longrightarrow\max(2,1+3/(4s)).$$

Thus the smaller budget determines the leading depth until both
reach three quarters of the data size. Further hardware cannot
improve that coefficient. See [HardwareEnvelope.lean](../../FTQCLean/FT/Readout/Bounds/HardwareEnvelope.lean)
and [HardwareCurve.lean](../../FTQCLean/FT/Readout/Bounds/HardwareCurve.lean).

## The cheapest wire-time is at the first clock

Charge all allocated wires for every two-qubit layer, including
time when a data qubit is idle. Put

$$C=\left\lceil\frac{w-2^{q+1}}{d-2}\right\rceil,\quad
V_*=(n+rC)L,\qquad m=n-rC-rL.$$

At the fastest clock the row price is exactly $C$. For **every**
feasible pair of controls and layers, with no gate cap,

$$(n+A)T\ge V_*+m(T-L),\qquad m\ge n/32.$$

Hence $V_*$ is the exact minimum. Equality with $V_*$ requires
both $T=L$ and $A=rC$. At 699,048 sites, this is 43,264,830
wire-layers with a penalty of at least 124,887 per tick of delay
relative to the optimum. As $r$ grows, $V_*/(rn)\to 7/2$.
These are allocated qubit-layers, separate from the gate count.

The proof keeps the same cut $q+1$ in the copy tree even when
time increases. It gives
$(d-2)(C-1)<(d-2+T-L)c$ at the later minimum $c$.
Using $L\le 2(d-2)$ bounds the total savings in control time.
See [FirstWidth.lean](../../FTQCLean/FT/Readout/Bounds/FirstWidth.lean),
[WireTime.lean](../../FTQCLean/FT/Readout/Bounds/WireTime.lean)
and [the tests](../../tests/WireTime.lean). The `rank` command
reports the exact minimum and the lower bound $m$.

## Why independent row costs are attainable

1. **Lower bounds.** Every basis row has weight at least $w$,
   and some data site has at least $d$ incidences. The latter
   follows by counting a whole weight layer of syndrome labels.
   At deadlines earlier than $q+d$, the inequality
   $(d-1)2^q<w$ forces every busy check to use enough copies
   that tree growth blocks its early interactions. The site then
   cannot finish. At a feasible deadline the separate copy bound
   for each row gives $c$. See
   [PackedPeak.lean](../../FTQCLean/FT/Readout/Bounds/PackedPeak.lean)
   and [FirstClock.lean](../../FTQCLean/FT/Readout/Clocks/FirstClock.lean).
2. **Checks.** Normalized words over four symbols give a family
   with both row and site bounds attained. A change of basis keeps
   the number of maximally busy sites small enough for the last
   doubling tick. The odd case uses eight tags and seven missing
   syndromes. See [PivotPerfect.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/PivotPerfect.lean)
   and [PivotCode.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/PivotCode.lean).
3. **Simultaneous scheduling.** Reserve required interactions
   that can exchange order to remove each unwanted sign. Near
   the fastest clock, match the exact row demands while serving
   every maximally busy site. After each such tick the peak drops,
   leaving an ordinary bipartite edge coloring for the middle.
   [SwitchPlan.lean](../../FTQCLean/FT/Readout/Clocks/SwitchPlan.lean)
   and [TightSites.lean](../../FTQCLean/FT/Readout/Bounds/TightSites.lean)
   handle the two constraints together. For $16\le r<64$
   [FiniteClocks.lean](../../FTQCLean/FT/Readout/Clocks/FiniteClocks.lean)
   checks scalar inequalities on the first four clocks per rank.
   A uniform estimate covers $r\ge64$, and monotonicity handles
   later clocks.

This does not optimize arbitrary syndrome circuits, routing, noisy
extraction or fault-tolerant ancilla verification. The first-clock
lower bound uses the tree condition in `Plan`. The earlier
[high-rate scaling law](direct-scaling.md) permits more redundancy
and therefore describes a different optimum.
