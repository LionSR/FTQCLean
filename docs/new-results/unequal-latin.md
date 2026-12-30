# A thirty-second-root gate gap at shorter deadlines

Save a fixed positive number $\rho$ of layers from
$3\lfloor\sqrt k\rfloor+1$ in [direct stabilizer readout](readout-circuit.md)
at distance three. Save that many spare sites and controls at the
same time. Write $E$ for the premium of the construction and $e_*$
for the minimum premium under just the deadline, allowing all
register lengths and control counts. The premium is the number
of two-qubit gates above $n+2k$.

$$\boxed{0\le E-e_*=O(k^{1/32}).}$$

The same error bound holds when just the spare sites or just
the controls are limited at any compatible fixed length with
at least one control per spare site. It improves on the
[$O(k^{1/16})$ gap with equal outer classes](paired-latin.md#a-sixteenth-root-error-at-shorter-deadlines).
The leading correction above $(23/3)\sqrt k$ still has order
$k^{1/4}$. The smaller exponent concerns the remaining uncertainty
about the optimum.

## A budget for any positive saving

Set $t=\lfloor\sqrt k\rfloor$, $s=3t+1-\rho$ and suppose
$t\ge65536+5500\rho$. Use the [reduced board](paired-latin.md#reducing-the-batch-count-at-fixed-depth)
with

$$j=\left\lfloor\frac{2\rho-1-\lfloor 2\rho^2/t\rfloor}{7}\right\rfloor,
\qquad b=t-\rho+2j,\qquad r=\rho-3j.$$

Its effective width is $B=(1+3r)b$. Put
$p=\lfloor B^{1/8}\rfloor$, $v=\lfloor\sqrt p\rfloor$ and

$$D_\rho=63(k-t^2)+(56+42\rho)t,\qquad
V'=D_\rho+21\rho^2+70\rho-168\rho j+252j^2-266j.$$

When $\lfloor\sqrt{V'}\rfloor\ge4096$, the new sufficient premium is

$$E=\left\lfloor\frac{23t+\lfloor\sqrt{V'}\rfloor+60v+172-5\rho-8j}3\right\rfloor.$$

Below the cutoff we keep the previous sufficient premium $E'$.
Above it the saving from $E'$ is **exactly** $20(p-v)+4$ gates.
The cutoff always holds when $t\ge172000$. In that range a
relaxed competitor with just one of depth, controls or spare
sites at most $s$ has premium $e$ satisfying

$$E-e\le 20v+77+\lfloor23\rho/40\rfloor.$$

The circuit uses $n=k+s$, $s$ controls, at most $s$ layers and
at most $3k+s+E$ gates. The proof also works at any $n\ge k+s$
with $n-k$ controls and the corresponding budget $n+2k+E$.
The bound $v^{32}\le(1+3\rho)^2 k$ gives the claimed exponent.

| Payload | Saving $\rho$ | Equal budget $E'$ | Unequal budget $E$ | Gates saved |
| ---: | ---: | ---: | ---: | ---: |
| $10^{12}$ | 12 | 7,674,728 | 7,674,624 | 104 |
| $10^{24}$ | 1,000 | 7,666,735,024,173 | 7,666,735,022,989 | 1,184 |
| $10^{24}$ | 1,000,000 | 7,668,824,489,514 | 7,668,824,486,570 | 2,944 |

## Two roundings at the same price

The [partial shifts](paired-latin.md#rounding-at-constant-cost)
use a panel of class sizes $x,x,2a+1$, with $x=2l$.
Move $2h$ vertices from the first class to the second. The
panel still has $2x+2a+1$ vertices and the same $x$ endpoints
per side. Its first rectangle has lost $4h^2$ edges, and
the other two rectangles together have the same area.

Pair vertices within each class, leaving one unpaired center.
Each pair of pairs in different classes gives a tile with four
edges. Choose $q$ cells of an $(l-h)\times\min(l+h,a)$ Latin
rectangle, using cyclic addition modulo $l+h$. A cell selects
one pair from each class, with no two cells selecting the same
two pairs. The four even-parity choices of copy bits give four
internal triangles which use all twelve edges of the three
tiles. Every unused tile splits into two matchings, and the
unpaired center compensates for each additional endpoint. Thus
the two lists have exactly

$$x(l+2a+1)-6q-2h^2$$

entries each. The coefficient $2$ of $h^2$ gives the second
rounding step.

On the translated board set $7F=V'$ and $R=\lfloor\sqrt{7F}\rfloor$.
Choose $Y$ between $R+19$ and $R+24$ with $Y+1\equiv4B\bmod 6$.
Let $z=\lfloor\sqrt{Y^2+2541-7F}\rfloor$. Choose even $x$ with
$B+x\equiv0\bmod 3$ so that $z-41\le d=Y-7x\le z$.
This makes $5x+6a=Y+1$ possible with integral $a$. Now

$$7(3x^2+12xa-2x)=Y^2-d^2.$$

Choose $h=1+\lfloor\sqrt{\lfloor(Y^2+2541-7F-d^2)/84\rfloor}\rfloor$.
The remaining area then satisfies

$$363\le F+2x+12h^2-3x^2-12xa\le363+24h.$$

The margin $2x+15h+9\le6a$ guarantees that the smaller class
still fits the internal triangles, even at the transition between
the two price formulas. After fixing the payload residue modulo
four, each list has between 29 and $60+4h$ positions to fill.
Since $h\le5p+6$, the two small rectangles cost $O(\sqrt p)$
vertices. The parity correction and at most three small squares
cost a bounded number of vertices.

## Exact resource minima

Suppose $t\ge172000$ and $t\ge65536+5500(\rho+1)$. Set

$$Z=60v+243+\lfloor173\rho/100\rfloor.$$

If $\lfloor\sqrt{D_\rho}\rfloor+Z\le\lfloor\sqrt{D_{\rho+1}}\rfloor$,
then at premium $E$ or $E+1$ the exact minimum of each resource
is $s$. One schedule attains them together. The least premium
at deadline $s-1$ is at least $E+2$.

For a uniform test put $u=\rho+5$. It suffices to have $t\ge172000$
and

$$t\ge8192u^{9/7},\qquad
204^2 t\ge u(24300+173\rho)^2.$$

Indeed $2v^{16}\le3ut$. The first inequality pays for the
panel and the second for the linear error, giving $2uZ^2\le21t$.
Completing a square with weight $2\rho+9$ then bounds
$Z(2\lfloor\sqrt{D_\rho}\rfloor+Z)$ by the demand increment $42t$.

At $k=10^{12}$ the uniform test certifies $\rho=36$. The
integer test certifies $\rho=50$ at premium 7,682,120. At
$k=10^{24}$ the integer test certifies $\rho=14,894$.
These are sufficient conditions. They do not assert that
the price $E$ is itself optimal for the deadline.

## Total gates at variable length

Let $W_R(k,s)$ be the [least total gate count](total-gates.md)
subject to $R(n-k,A,T)\le ws$, where $A$ is the number of controls,
$T$ is the depth and $w>0$. It suffices that
$w\min(b,a,t)\le R(b,a,t)$ and $R(s,s,s)\le ws$ for all inputs.
This includes a single limit, the maximum of the three resources
and every nonzero sum with nonnegative integer weights.

In the same range $t\ge\max(172000,65536+5500\rho)$,

$$0\le3k+s+E-W_R(k,s)\le20v+77+\lfloor23\rho/40\rfloor.$$

The proof charges a shorter register for the extra premium it can
afford and uses the resulting peak bound at total cost $3k+s+e$.
Thus, for fixed positive $\rho$, imposing all three limits instead
of just one costs at most $O(k^{1/32})$ extra gates. The integer and
uniform step tests above imply $W_R(k,s)\le3k+s+E<W_R(k,s-1)$
and certify all three resource minima at total budget $3k+s+E$.

## When the weights give exactly the same price

At a total budget where one circuit attains the three individual
minima $s$, choose integer weights $u,v,z\ge0$. Give the circuit a
budget of $(u+v+z)s+d$ for spare sites, controls and layers together,
where $d\ge0$ is smaller than each positive weight. For an optimal
gate count each positively priced resource must equal $s$. Indeed
the simultaneous circuit is affordable, so the optimizer needs
at least $s$ of each resource. Increasing a priced resource by
even one would exceed the budget.

Thus the optimal gate count depends only on **which weights are
positive**. If all three are positive, it equals the minimum with
$n=k+s$, $A=s$ and $T=s$ exactly. For each fixed $\rho>0$ the
panel step test proves this for all sufficiently large $k$, with
a threshold independent of the weights.

Even with only one resource capped, every relaxed competitor at
$G\le 3k+s+E$ gates obeys, under the integer step test,

$$0\le n-(k+s)\le20v_{\rm panel}+77+\lfloor23\rho/40\rfloor
 -(3k+s+E-G),$$

where $v_{\rm panel}=\lfloor B^{1/16}\rfloor$. This restricts
the search to $O(k^{1/32})$ register lengths for fixed $\rho$.
Each gate saved removes one more length from the upper bound.

## Smaller explicit circuits

At $k=10^{12}$, search for the integer class sizes directly
and verify each complete layout in Lean. These examples use
$s$ spare sites, $s$ controls and $s$ layers.

| $s$ | Board width | Batches per side | Outer classes | Total gates |
| ---: | ---: | ---: | ---: | ---: |
| 3,000,001 | 1,000,000 | 0 | 986, 1,130 | 3,000,010,669,172 |
| 3,000,000 | 999,999 | 1 | 1,362, 1,374 | 3,000,010,669,965 |
| 2,999,989 | 999,994 | 3 | 3,286, 3,546 | 3,000,010,674,520 |
| 2,999,876 | 999,947 | 17 | 10,140, 10,328 | 3,000,010,690,521 |
| 2,999,733 | 999,890 | 31 | 14,716, 14,884 | 3,000,010,701,210 |

At every budget from 3,000,010,690,521 through 3,000,010,690,525
gates the exact minimum of each resource is 2,999,876, even
when the other two are unlimited. The fourth row attains all
three minima simultaneously. Under just one of these limits,
at most **88** register lengths can match or beat that circuit's
gate count, from 1,000,002,999,876 through 1,000,002,999,963.

The last row saves 256 layers, 9,255 spare sites, 9,255 controls
and 36 gates over the [paired example](paired-latin.md#finite-budgets-including-small-payloads).
The model assumes all-to-all interactions and ideal gates.
These estimates exclude routing, decoding and noisy operations.

## Lean entry points

| Result | Theorems |
| --- | --- |
| Edge partition | `Symp.Checks.TripartiteLatin.Component.unequal` |
| Rounding and capacity | `UnequalRound.choose`, `UnequalRound.fit`, `Range.assemble_unequal` |
| Budget comparison | `unequalPrice_saving`, `panelPrice_le`, `panelPrice_saving`, `panelPrice_bound` |
| Finite guarantees | `PauliReadout.Direct.panel`, `Relaxed.panel_gap`, `Relaxed.unequal_gap` |
| Asymptotic gap | `panel_power`, `PauliReadout.freeExcess_panel_rate`, `deadlineGates_panel_rate` |
| Exact minima | `PanelStep.split_bound`, `PanelStep.uniform`, `PauliReadout.panel_exact_at`, `panel_exact` |
| Next deadline | `PauliReadout.ResourceCost.panel_exact`, `freeExcess_panel_step` |
| Total gate comparison | `PauliReadout.Direct.panel_total`, `Relaxed.total_panel_gap`, `ResourceCost.panel_bounds`, `panel_rate`, `cap_spread` |
| Total gate steps | `PauliReadout.GateStep.of_panel`, `panel_uniform`, `ResourceCost.panel_total`, `panel_step` |
| Fixed priced resources | `PauliReadout.Direct.weighted_cap_iff`, `weighted_support`, `weighted_deadline` |
| Lengths and weights | `PauliReadout.GateStep.panel_length`, `panel_weights`, `positive_weights_eventually` |
| Certificates | [UnequalLatin.lean](../../tests/UnequalLatin.lean) |
