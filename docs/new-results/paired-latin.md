# The sharp gate premium at distance three

How much does a direct syndrome measurement cost when a block can
have more sites than the shortest possible code? Let $n$ count data sites
and $k$ the required logical qubits. In the [direct model](readout-circuit.md),
a check pays for each data interaction. Fanout and sign corrections also
count toward the total number of two-qubit gates.

Write $e(k)$ for the least possible excess over $n+2k$, optimizing over
all lengths. The [affine price law](ancilla-cost.md) identifies this
quantity with a minimum over stabilizer bases. The following results
for this model are new in this library.

$$\boxed{\displaystyle e(k)=\frac{23}{3}\sqrt k+\Theta(k^{1/4}).}$$

The second term is positive for all sufficiently large payloads.
One direct circuit uses at most $3\lfloor\sqrt k\rfloor+1$ spare sites,
controls and layers simultaneously. Allowing another three of each
improves the worst-case gate bound.

The best universal lower coefficient of the second term is exact.

$$\boxed{\displaystyle \liminf_{k\to\infty}
\frac{e(k)-(23/3)\sqrt{k}}{k^{1/4}}=\frac{\sqrt{14}}3.}$$

The single-panel family is [within 64 gates](readout-position.md#finite-prices)
of the optimum from parameter 23 onward.
The correction [oscillates even without resource caps](#oscillation-with-all-resources-free).
At the other end of the range,

$$\frac{\sqrt{98}}6\le\limsup_{k\to\infty}
\frac{e(k)-(23/3)\sqrt{k}}{k^{1/4}}
\le \frac{29\sqrt6}{18}\simeq 3.946.$$

**Both results hold with fixed resources.** Replace $e(k)$ by the
minimum excess for a given $n$, control budget $A$ and deadline $T$
as long as $n-k,T\ge 3\lfloor\sqrt k\rfloor+4$ and $A\ge n-k$.
They also hold with just the deadline and free choice of length
and controls. The exact limit superior is open.

The leading coefficient closes the interval $[7.5,8]$ left by the second
moment and the trimmed Latin square. The leading saving relative to
the trimmed square is $1/24$ of the premium. The terms $n+2k$ are
unchanged.

If the gate budget stays fixed as the length varies, the
[minimum total cost](total-gates.md) is
$3k+(32/3)\sqrt k+\Theta(k^{1/4})$. The same bounds on the
two envelopes hold for its normalized correction.

## Simultaneous budgets for large payloads

Let $t=\lfloor\sqrt k\rfloor$, $u=\lfloor\sqrt t\rfloor$ and
$p=\lfloor\sqrt u\rfloor$. For **every $k\ge2^{32}$**, take the same
budget $s$ for spare sites, controls and layers. The last column
bounds the limit superior for the resulting premium. The
[three-batch refinement](#why-the-fourth-root-coefficient-oscillates)
sharpens the first coefficient to $\sqrt{182}/3$.

| $s$ | Upper bound on three times the premium | Fourth-root coefficient |
| ---: | ---: | ---: |
| $3t+1$ | $23t+14u+72p+387$ | $37\sqrt{30}/45$ |
| $3t+4$ | $23t+12u+72p+494$ | $29\sqrt6/18$ |

For a fixed positive number of layers saved from the first row,
the [unequal-panel construction](unequal-latin.md) gets within
$O(k^{1/32})$ gates of the optimum premium with that deadline
while saving the same number of spare sites and controls. It
uses a second square-root rounding after the [partial shifts](#a-sixteenth-root-error-at-shorter-deadlines).

Each row gives a direct readout with length $k+s$ and at most
$2s$ total wires above the payload. The ceiling on the premium
also works at larger lengths with one control per spare site.
For the second row the real-valued upper bound on the premium is

$$\frac{23}3\sqrt{k}+\frac{29\sqrt6}{18}k^{1/4}
       +24k^{1/8}+166.$$

For example, at 4,295,098,368 logical qubits, one below the next
square, using the precise formulas below gives 196,609 layers
and 12,885,995,820 gates. Three more of each resource save 503
gates. The earlier paired construction below has a fourth-root
coefficient $9\sqrt{13}\simeq32.45$ in its uniform premium bound
and requires a fourth-root allowance in the spare-site budget.

## Finite budgets including small payloads

Set $t=\lfloor\sqrt k\rfloor$, $s=\lfloor\sqrt{13t}\rfloor$,
$v=\lfloor\sqrt{2s}\rfloor$. For every $k$ put

$$R=3t+3s+5v+15,\qquad E=\lfloor23t/3\rfloor+9s+12v+39.$$

* Every feasible direct circuit obeys $G\ge n+2k+e(k)$, with
  $529k\le9(e(k)+3)^2+1564e(k)$ and $23t\le3e(k)+270$.
  This includes degenerate codes, redundant checks and arbitrarily
  many copies of their control wires. The additional inequality
  $23t+\lceil\sqrt{14t}\rceil\le3e(k)+514$ holds even with arbitrary
  interleaving and free sign corrections.
* At $n\ge k+R$ with at most $n-k$ controls, $G\le n+2k+E$ suffices.
  The number of two-qubit layers is at most $3t+1$ for $t\ge1536$
  and at most $3t+12$ otherwise. No fanout or sign correction is needed.

Individual panel dimensions often give smaller budgets. In the table,
the first gate column is necessary at the stated length even with
unlimited time and control wires. The last one is sufficient at the
stated deadline using at most one control per spare site.

| Payload | Spare sites | Layers | Gates necessary | Gates sufficient |
| ---: | ---: | ---: | ---: | ---: |
| 1,027,521 | 3,043 | 3,043 | 3,093,289 | 3,093,429 |
| 1,000,000,000,000 | 3,008,988 | 2,999,989 | 3,000,010,676,842 | 3,000,010,701,246 |

At a trillion logical qubits the [position bound](readout-position.md)
raises the necessary premium from 7,667,743 to 7,667,854. The
linear inequality alone gives 7,666,577.

The [Lean examples](../../tests/PairedLatin.lean) give a single $26\times26$
panel for the first line. The second uses half-dimensions $(394,423)$
and $(2,2)$, with a remainder of 8,666,646 logical qubits served by
trimmed squares of orders 2,945, 51 and 4. At the second length the
general two-square bound is 3,000,011,025,986 gates. The new certificate
saves 324,740 gates relative to that bound.

At this trillion-qubit payload, the moment inequality bounds the
excess off the peak by 88,903 and forces at least 2,998,652 layers
at the paired premium of 7,692,258 above each circuit's own $n+2k$.
The sharper [edge test](#the-cost-of-one-fewer-layer) and the
following constructions narrow that 1,337-layer gap to one.

## Reusing the same checks at one trillion logical qubits

The [tripartite tests](../../tests/TripartiteLatin.lean) give five
more choices. For each row the spare-site count, control budget and
layer budget all equal the first number. The premium is the gate
budget less $n+2k$ at the indicated length.

| Spare sites, controls and layers | Premium | Total gates |
| ---: | ---: | ---: |
| 3,000,001 | 7,669,175 | 3,000,010,669,176 |
| 2,999,989 | 7,674,543 | 3,000,010,674,532 |
| 2,999,866 | 7,691,799 | 3,000,010,691,665 |
| 2,999,859 | 7,692,215 | 3,000,010,692,074 |
| 2,999,858 | 7,692,291 | 3,000,010,692,149 |

At the same deadline as the earlier paired example, the second
row saves **8,999 spare sites, 8,999 controls and 26,714 gates**.
At the original physical length the gate saving is 17,715. The
fourth row saves another 130 layers within the earlier premium.
The last row saves 131 layers within the earlier total gate budget.
Optimizing for [that total budget](total-gates.md#one-trillion-logical-qubits)
saves 256 layers.

For every premium from 7,692,215 to 7,692,262, including the
paired budget, **the minimum depth is 2,999,858 or 2,999,859**.
The same interval holds for spare sites. Every circuit needs at
least 2,999,858 controls, and the fourth row uses at most
2,999,859. The wire minimum above payload is between 5,999,716
and 5,999,718. Physical length is free in all these comparisons.

The first row places the all-length optimal premium in the interval
**7,667,854 to 7,669,175**. The [unequal panel](unequal-latin.md)
lowers the upper endpoint to 7,669,171. Fix the first length, or cap any
one of spare sites, controls and layers at 3,000,001. The
necessary premium rises to 7,669,147. At the first length the
gate interval is now **3,000,010,669,148 to 3,000,010,669,176**,
a gap of 28 gates.

At a premium of 7,669,175, **the minima are exact**. They are
3,000,001 spare sites, 3,000,001 controls, 3,000,001 layers and
6,000,002 total wires above the payload. Each minimum allows
the other resources to vary freely. One circuit attains all
of them. Even a relaxed circuit with 3,000,000 layers would
need a premium of at least 7,669,948. At the second row's price,
the same argument gives exact minima of 2,999,989 for each
individual resource and 5,999,978 for their combined wire count.

With no deadline, 3,002,567 spare
sites and one control per spare site suffice to reach the exact
affine price.

## Minimum time, space and total wires

The real limits also hold for optima taken over all physical lengths.
At the paired gate budget $E$, the fastest depth is
$3\sqrt{k}+O(1)$. At any budget between the exact optimum $e(k)$
and $E$, the minimum total number of wires is
$k+(6+o(1))\sqrt{k}$ when the deadline is unrestricted. This counts
the spare code sites and all control wires together.

For a finite version, put $D=3e+360-23t$ at a feasible premium $e$
and $u=\min(T,A,n-k)$ for the layer and control budgets $T,A$.
If $11D\le t$, then

$$3t\le u+D,\qquad 9k\le u^2+9D^2+24e,\qquad
5t\max(0,3t-u)\le9D^2+24e.$$

A fourth-root bound on $D$ therefore limits the possible saving
in layers to a constant. The proof first restricts to a basis,
then deletes fixed sites without increasing any of the charges.
The same restricted-list obstruction thus applies to the original
clock. The last two bounds use the concentration of the work
at one site.

## How much time and hardware a gate budget buys

At a [fourth-root surcharge](critical-readout.md), whole-unit
savings have an exact limiting distribution. Larger surcharges
lead to the following continuous scaling law.

Give a circuit of length $n$ a gate budget $n+2k+e(k)$.
Write $g=e(k)-(23/3)\sqrt k$. Suppose
$g/k^{1/4}\to+\infty$ and $g/\sqrt k\to0$. In this range the
inverse law has a **sharp coefficient**. Let $S$ denote the
least possible depth over all physical lengths. Then

$$3\sqrt k-S\sim\frac{3}{14}\frac{g^2}{\sqrt k}.$$

The same law holds if $S$ is the least number of spare sites,
the least number of control wires, or the least **common cap**
on all three. In particular a single circuit achieves the leading
saving simultaneously. For the minimum total number $W$ of wires
above the payload, counting spare sites and controls, the saving is

$$6\sqrt k-W\sim\frac{3}{7}\frac{g^2}{\sqrt k}.$$

More generally let $R(b,A,T)$ be a natural-valued cost of $b$
spare sites, $A$ controls and $T$ layers. Suppose $R(s,s,s)=ws$
and $R(b,A,T)\ge w\min(b,A,T)$ for some positive integer $w$.
This covers every nonzero weighted sum with nonnegative integer
weights, taking $w$ to be their sum. For the minimum $R_*$,

$$3w\sqrt k-R_*\sim\frac{3w}{14}\frac{g^2}{\sqrt k}.$$

To see the threshold, test a saving of
$\lfloor a g^2/\sqrt k\rfloor$ from $3\lfloor\sqrt k\rfloor$
for fixed $a>0$. Both ends of the
[price interval](#growing-savings-and-fixed-savings), after
subtracting $(23/3)\sqrt k$ and dividing by $g$, tend to
$\sqrt{42a}/3$. For $a<3/14$ the explicit circuit eventually
fits the budget. For $a>3/14$ the lower bound eventually rules
out that saving on even one resource, including for relaxed
circuits. Squeezing between these trials gives the limits.

For $1/4<\alpha<1/2$ and $c>0$, the integer premium
$\lfloor(23/3)\sqrt k+c k^\alpha\rfloor$ therefore buys a
common saving of

$$\left(\frac{3c^2}{14}+o(1)\right) k^{2\alpha-1/2}.$$

For instance the surcharge $2 k^{3/8}$ saves
$(6/7+o(1))k^{1/4}$ layers, spare sites and controls.
These statements optimize at a premium relative to each
circuit's own length. Changing $n$ also changes the total gate
budget by the same amount.

## The cost of one fewer layer

For $k\ge2^{32}$, suppose **any one** of spare sites, control wires
or layers is at most $3t+w$ with $w=0$ or $1$. Write

$$D_w=63(k-t^2)+(98-42w)t.$$

For $w=0$ assume $t\ge71036$. Every direct circuit with premium $e$ must satisfy

$$23t+\left\lceil\sqrt{D_w}\right\rceil\le3e+58-10w.$$

This also holds with arbitrary interleaving and free sign repairs.
The lower bound sees the position between squares. At $k=t^2$,
removing a single layer from the tight budget raises the square
root from $\sqrt{56t}$ to $\sqrt{98t}$.

For the first line of the large-payload table take the precise
premium from [the panel formula](#choosing-the-panel-for-any-large-payload)
with $b=t$. Once $k\ge60^8$, this price is strictly too small for
$3t$ layers. In fact **$3t+1$ is the exact minimum** of each of
depth, controls and spare sites, and the minimum total wires above
the payload is $6t+2$. This statement fixes the premium to the
specified sufficient value. It does not identify the least premium.
The same comparison can certify a particular smaller instance,
as at one trillion above.

The proof uses three facts.

1. Restrict to a basis, remove fixed sites and minimize the work
   among presentations obtained by replacing generators only with
   words of weight at most two. At a concentrated peak no new row
   is present. Its load $\ell$ therefore respects any original cap.
   This lets the separation argument below work also at fixed time.
2. Count the distinct edges contributed by ordinary doubles and
   triangles. Charge the exceptional sites for both their edges
   and their share of the payload. With $J$ the off-peak charge
   defined below, $r$ the remaining redundancy and
   $X=J+6(r-\ell)$, the resulting inequality is

$$252k+1848\ell\le28\ell^2+X^2+36X+672e+8668.$$

3. Project away the doubles and stars, and choose a basis of
   the restrictions. Two distinct active checks at the peak have
   a common neighbor in a third class, even after excluding
   exceptional edges. That neighbor gives two distinct syndrome
   labels that the basis would identify if it omitted both checks.
   Hence the projected rank is at least $\ell-1$. The unit cut
   at the largest class then controls $X$. For a cap $U=3t+1-\rho$
   write $t+\delta$ for the proposed upper bound on the largest
   class at $\ell=U$. The cut allows it to grow by at most
   $U-\ell$. Thus with $Y=6e+22+2(t+\delta)-16U$,
   one has $X\le Y+18(U-\ell)$. The edge count is strongest
   for the circuit at $\ell=U$. Substituting $U,Y$ for $\ell,X$
   gives a necessary inequality on the two budgets.

For the fourth row at one trillion, testing $\rho=144$ and
$e=7{,}692{,}262$ gives $\delta=147$ and $Y=156{,}176$.
The edge count fails, so any such circuit needs at least
2,999,858 units of each resource.

In general, for $t\ge65536+5500\rho$ put
$c=8+\lfloor3\rho^2/(2t)\rfloor$ and use $\delta=\rho+c$.
For $D=63(k-t^2)+(56+42\rho)t$ the same argument gives

$$D\le7\rho^2+(3e+40+9\rho+c-23t)^2,\qquad 23t\le3e.$$

A simpler consequence is $23t+\lceil\sqrt D\rceil\le3e+48+10\rho$.

The comparison with the panel formula uses
$15(U-1)^2\le15D_1+8t$ for $b=t$. The gap $D_0-D_1=42t$
absorbs the entire eighth-root remainder for the stated threshold.

## Why the fourth-root coefficient oscillates

Let $f(k)$ be the least premium over all lengths at deadline
$3t+1$, and put $z_k=(f(k)-(23/3)\sqrt k)/k^{1/4}$. The normalized
price **does not converge**. In fact

$$\liminf z_k=\frac{\sqrt{56}}3,\qquad
  \limsup z_k=\frac{\sqrt{182}}3.$$

At squares the lower bound $D_1=56t$ agrees with the panel formula
up to lower order terms. Just before a square $D_1=182t$. Three
batches of extra edges per side attain this second coefficient.
These two subsequences realize the two envelopes. Raising the deadline by
three layers changes the lower limit from $\sqrt{56}/3$ to
$\sqrt{14}/3$, exactly half. These results also hold at fixed
lengths with one control per spare site if the spare-site and
layer budgets both meet the indicated threshold and, for the
oscillation result, at least one equals $3t+1$.

Throughout $3k\le3t^2+2t$ and $t\ge65536$, the price of the
tight design is within $24p+145$ gates of the optimum under
that deadline. More precisely,

$$\frac{\sqrt{D_1}}3-115\le f(k)-\frac{23}3\sqrt k
 \le\frac{\sqrt{D_1}}3+24k^{1/8}+129.$$

At the opposite end, $3k\ge 3t^2+4t$ and $t\ge262144$, the
three-batch design gives

$$3f(k)\le 23t+\lfloor\sqrt{D_1}\rfloor+144p+468.$$

To see why this suffices for the exact upper limit, take the
original board for $3k<3t^2+4t$. There $U\le12u$ by the tariff
estimate below and $12u\le\sqrt{182t}$. In the last third
$D_1\le182t$, with equality at $k=(t+1)^2-1$.

## Oscillation with all resources free

The first peak suffices for the limit superior bound. Keeping
track of the endpoints in the cut gives [three peaks](readout-position.md)
and a lower density bound for every threshold between $\sqrt{14}/3$
and $\sqrt{98}/6$.

Write $t=\lfloor\sqrt k\rfloor$, $v=k-t^2$ and
$\sigma=3e(k)+360-23t$. For $t\ge2^{21}$ Lean gives

$$\min\{56t+252v,\ 112t-84v\}\le 4\sigma^2.$$

If at most $3t+2$ rows touch the busiest site, use the edge
count as in the deadline converse. Otherwise at least one
of its three Pauli classes contains $t+2$ rows. Indeed the
classes cannot all have size $t+1$ because some vertex has
odd degree at that site.

Separate the largest class from the rest. Give crossing
edges weight $1$ and the others weight $-1$. Each triangle
contributes at most $1$. A double contributes at most $-1$
plus twice its number of endpoints in this class. Since the
endpoints are distinct, a class of size $a$ can contribute
at most $2a$ in those credits. Its own cut score is at least
$2az-z^2$, where $z$ is a lower bound on all class sizes.
The resulting inequality supplies the second term in the
minimum. This argument counts the payload in the triangle
bound, including when the physical length is unconstrained.

The two terms agree at $k=(6j)^2+j$. On this sequence

$$e(k)\ge\frac{23}3\sqrt k+\frac{\sqrt{98}}6\,k^{1/4}-130.$$

Thus the upper limit is strictly greater than $\sqrt{14}/3$.
Moreover, **every value between the two limits is a subsequential
limit**. A circuit serving $k+1$ qubits can serve $k$, so
$e(k)\le e(k+1)+2$. After normalization the overshoot at a downward
crossing tends to zero. In particular every coefficient between
$\sqrt{14}/3$ and $\sqrt{98}/6$ occurs along some sequence of
optimal unrestricted designs.

## Where the coefficient comes from

**Construction.** Use a $3u$ by $3u$ board and $3u+1$ symbols. The
row, column and symbol checks all touch a common site, in three distinct
Pauli classes. A square normally gives a triangle of three checks at
each cell. Here $2u$ cells carry just the row and column checks. An
extended Latin coloring prevents repeated pairs and leaves prescribed
omissions of symbols. These omissions are filled by further two-check
sites, triangles and stars. At a star, two leaves carry identical
local Pauli values and the center carries a different one.

The extra panels are disjoint rectangles of even side lengths $2a_j,2b_j$,
each at least four. Put $u=2\sum_j a_jb_j$ and $h=2\sum_j(a_j+b_j)$.
For $u\ge 4h+4$, the prescribed coloring exists. The proof selects
matchings for the heavily constrained symbols, then partitions the
residual edges with degree quotas and factors the resulting regular
bipartite graphs. The panel sites supply the remaining pairs of
anticommuting rows. Every required pair is accounted for twice.
The one-error syndromes are nonzero and distinct.

For $J$ panels, the simultaneous counts are

$$n=9u^2+7u+1+J,\quad k=9u^2-2u+J,\quad G\le27u^2+26u+1+h.$$

Thus $G-n-2k\le23u+h-3J$. One nearly square rectangle and one
small correction rectangle make $h=O(\sqrt u)$ for every sufficiently
large even $u$. The uneven end of a payload takes only two more
trimmed blocks of total payload $O(\sqrt k)$.

**Clock.** The common site requires $9u+1$ distinct interaction
times for the full list. Numbering the checks and using modular slots
for the cells leaves intervals for the omitted symbols and panels.
At each site, interacting pairs with nonzero local commutator appear
in the same relative order. Global commutation cancels the resulting
signs. The clock attains $9u+1$ layers when $u\ge10$. Passing to a
basis preserves the upper bound. This exact obstruction belongs to the
specified list of rows. A different basis need not share it.

**Converse.** Take a basis realizing the minimum. Delete singly
touched sites and write $r$ for physical redundancy on the remaining
register. Project off the doubly touched sites and stars, retaining
$q$ rows independent on the complement. Let $L$ be their largest site
load and $z$ the smallest of the three nonidentity Pauli classes there.
Let $B$ sum the positive parts of the original loads minus three
at every other site. Then $3z\le L\le q\le r$. With $e=e(k)$,

$$\begin{aligned}
 2r+q+2(L+B)&\le 2(e+3),\\
 6r+4q+5L+2B+z&\le 6(e+3),\\
 6k&\le q^2+6e,\\
 9k&\le L^2+\min(B^2,LB)+24e,\\
 6k&\le 3z(L-z)+2B^2+36e.
\end{aligned}$$

The second inequality counts odd degrees in the local anticommutation
graphs. Every row that has odd degree at one site must have odd degree
elsewhere. In the last inequality each triangle covered by the peak
uses two edges crossing the cut at its smallest Pauli class. When
$5B\le L$, weighting the moment and cut bounds in proportions $21:2$
cancels the first-order loss from unequal classes. For larger $B$ the
capacity and capped moment suffice. Keeping $r$ separate gives a second
useful quadratic inequality,

$$784k\le36(e+3-r)^2+2464e.$$

Consequently, given **any** upper bound $e\le E$, the unconstrained
minimum is exactly $n+2k+e(k)$ as soon as $A\ge n-k$ controls are
available and the spare sites number at least

$$\min\left(2E,\ E+3-\left\lceil
\frac{\lfloor\sqrt{\max(0,784k-2464E)}\rfloor}{6}\right\rceil\right).$$

This sufficient allowance has leading coefficient three when
$E=(23/3)\sqrt k+O(k^{1/4})$. In particular $E=8302$ at a million
logical qubits gives 3,699 spare sites, down from 16,604. No particular
deadline is imposed on a circuit attaining the exact minimum.

The *least* spare space from which that price law holds is
asymptotic to $3\sqrt k$. Its lower bound follows from the same
concentrated peak. The allowance above proves the upper bound.

## Why the fourth root cannot disappear

Write $D=3e(k)+360-23t$. At optimum, choose a basis after deleting
fixed sites. If a stabilizer of weight at most two used a heavier
basis row, exchanging that row would lower the gate cost. Hence
coincident single-site syndromes can occur only on the supports of
rows of weight at most two. Such a row cannot touch a concentrated
peak. Its other site would need to contain every row anticommuting
with it at the peak.

Away from the exceptional sites and the peak, the local
anticommutation graphs are single edges, triangles or two-edge stars.
Each edge of the first two kinds gives a two-bit syndrome, so no pair
appears twice among them. The endpoints of single edges and the star
centers are all distinct because each gives a singleton syndrome.
At each row the overall degree is even by commutation.

For $11D\le t$, the odd-degree rows of the peak form two of the
three Pauli classes. Write $a,b$ for their sizes and $c$ for the third.
Both $a$ and $b$ differ from $c$, since a row in the first class
has odd degree $b+c$, and similarly for the second.

At a site of load $l$ with $o$ odd vertices, let its charge be
$\max(0,6\max(0,l-3)-o)$. Write $J$ for the sum of these charges
off the peak. In the second resource inequality above we can replace
$2B$ by $J\ge 2B$. A second bound controls the number of edges that
can be paid for at this price. For three classes of sizes $x,y,z$,

$$
(5x+5y+6z)^2-84(xy+yz+zx)=21(x-y)^2+4(x+y-3z)^2.
$$

Choosing $x,y$ to be the odd classes makes $5x+5y+6z$ at most
the site's charge plus 18. Equality in the quadratic inequality
occurs in proportions $3:3:2$. This is why the number of odd
vertices enters the price.

Two signed counts now suffice. Give the odd classes separate colors.
Off these classes, distinguish the endpoints of single edges from
all other rows.

* If $c$ is smallest, give weight 2 to the pair of odd colors and
  to the pair of remaining colors. Give weight $-4$ to a same-color
  pair and $-1$ to every other pair. Stars outside the odd set
  with both leaves among the endpoints can be counted on the same
  side as the peak. Their edges are distinct from each other and
  from all peak edges.
* Otherwise use a cut separating the largest class from the other
  two. Crossing edges have weight 2 and all other edges have weight
  $-4$. If $c$ is largest, parity bounds the number of endpoints on
  the outside of the odd set. If $c$ is in the middle, the largest
  class exceeds the smallest by at least two.

In both tests every triangle scores at most zero. Each ordering gives
the same leading bound $56t\le J^2+1200D+220J$. When
$(D+154)^2\le14t$, the moment and cut inequalities applied twice
give $J+103\le2D$. These estimates imply $14t\le(D+154)^2$ for all
payloads, hence the displayed integer bound. In real units,

$$
e(k)\ge\frac{23}{3}\sqrt{k}+\frac{\sqrt{14}}{3}k^{1/4}-181.
$$

## Attaining the fourth-root lower envelope

The equality case $3:3:2$ suggests using a single complete tripartite
graph for the extra site. An odd degree there can replace an endpoint
elsewhere. To exploit this, take $s$ stars and $x$ extra endpoints on
each side. Put $w=s+x$ and use a square of width $b=2w+s$. Delete
$w+s$ diagonal cells. Of the $b+1$ symbols, $3s$ belong to stars,
$2x$ are extra endpoints and one is left over.

The graph has $2w$ edges. Split them between rows and columns so
that each vertex has the same number of omissions on both sides,
including its possible extra endpoint. Finite matchings then fill the
other cells. Every deleted diagonal supplies a two-check site and each
edge of the graph gets a triangle. The inventory has $3w+s$ two-check
sites, $b^2+w+s$ triangles and $s$ stars. These match all required
anticommutations one for one. Distinct nonempty error labels give
distance at least three.

More generally, let $j$ panels of total load $p$ supply the $2w$
edges and the edges of $r$ additional triangles on their own
vertices. Each such triangle increases payload and length by one,
and its three gates pay exactly the increase of $n+2k$. Thus

$$
k=b^2-2w+j+r,\qquad n=k+3b+1,\qquad e(k)\le 8b-w+p-3j.
$$

The construction has a direct clock using at most $3b+1$ controls
and $3b+1$ layers. Each panel vertex reserves three windows indexed by
its neighbors. An edge determines a unique triangle, so the index
of a neighbor and the position in that triangle give conflict-free
times. On a panel itself the time is an offset plus the sum of
the vertex and panel indices. All these times are available during
the column sweep under the size conditions in `Design`.

For an integer $v\ge1$ use one site with parts of sizes $6v,6v,4v+1$.
Pair the vertices in each part, leaving one vertex in the third part.
Between two pairs, put the two parallel edges on one side and the
two crossed edges on the other. The leftover vertex sends all edges
to the first part on one side and all edges to the second on the
other. The $12v$ vertices of odd degree then take their extra
endpoint on the side with fewer incident edges.

Here $x=6v$, $s=42v^2$, $b=126v^2+12v$ and $p=16v+1$. The premium
bound becomes $23b/3+14v-2$. In fact for $v\ge3$ it is at most

$$
\frac{23}{3}\sqrt k+\frac{\sqrt{14}}{3}k^{1/4}.
$$

Together with the converse this proves the lower envelope. The
integer bounds differ by at most 176 gates for every $v\ge1$.
The [stronger converse](readout-position.md#finite-prices) reduces
this to 64 gates for every $v\ge23$.
For [the instance $v=89$](../../tests/TripartiteLatin.lean), the
payload is 998,228,118,565 and the optimal premium lies between
7,661,054 and 7,661,118. There is a direct readout with
2,997,343 spare sites, at most as many controls and layers, and at
most 2,994,695,014,156 gates.

## Sharing the panel with the remainder

Take a panel with parts of sizes $2l,2l,2a+1$. The first two
are indexed by a bit and a residue modulo $l$. Select
$z=\min(l,a)$ pairs from the third part. Each selected pair
gets its own cyclic shift $i\mapsto i+j$. At every position
$(i,j)$ the three pairs of vertices support four triangles,
with copy bits $\alpha,\alpha\oplus\beta,\beta$.

Choose any $q$ positions out of the $lz$ available. Keep
their $4q$ triangles. At every other position put each edge
in the list indexed by the copy bit of the missing part.
For each type of edge both lists meet each endpoint once,
so this preserves the incidence balance. The six returned
edges per side increase each list length to
$2l(l+2a+1)-6q$. The panel still costs $4l+2a+1$.

At one trillion logical qubits take $l=523$, $a=376$ and
$q=166{,}839$. The two lists now have 333,662 edges each.
Rectangles of sizes $4\times4$ and $4\times6$ add 20 edges
per list. A square of order 2 adds four internal triangles.
The resulting design has $w=333{,}682$, $b=10^6$, $j=4$
and $r=667{,}360$. The finer choice of $q$ saves 24 gates
at this length. At 2,999,989 layers, changing the board width to
999,994 and using three batches saves 108 gates compared with
whole shifts on the board of width 999,988.

Two small integer constructions make the design flexible.

* For an odd residual list length, remove two disjoint triangles
  from the panel with parts $2,2,2$. The other six edges form
  a cycle. Its alternating edges give two lists of length three.
* Every increment $d\ge48$ fits on existing symbols once enough
  centers are reserved. Use a square of order
  $\lfloor\sqrt{d-44}\rfloor$ and apply Lagrange's four-square
  theorem to the small remainder. Omit orders zero and one,
  then finish exactly with increments $5,17,26$. The number of
  centers needed is at most $3\sqrt d+6\sqrt{2\sqrt d}+59$.

## Choosing the panel for any large payload

For the first resource budget take $b=t$. For the second take
$b=t+1$ when $3k>3t^2+4t$, and $b=t$ otherwise. Write

$$Q=3k+4b-3b^2,\qquad F=3Q-4b,\qquad
  y=\lfloor\sqrt{Q/3}\rfloor.$$

The following bounds include the dependence on the position
between successive squares. Put

$$
U=\begin{cases}
\lfloor\sqrt{7F}\rfloor & Q\le 6b,\\
8y-\lfloor 2b/y\rfloor & Q>6b.
\end{cases}
$$

A sufficient gate premium at width $b$ is

$$\left\lfloor\frac{23b+U}{3}\right\rfloor+
     24\left\lfloor\sqrt{\lfloor\sqrt b\rfloor}\right\rfloor+129.$$

To see where the two cases come from, choose the even size
$x=2l$ of each of the first two classes. Round the smaller of
$y$ and $\lfloor\sqrt{F/7}\rfloor$ down by six to eleven to
make $w=(b+x)/3$ integral. Divide $k+2w-b^2-54$ by $2x$
to get $z$ pairs of centers for the internal triangles.
This leaves

$$54\le g=k+2w-b^2-2xz\le 2x+53.$$

Choose the number $c$ of extra center pairs as large as possible
while keeping $d=w-x(l-z+2c+1)\ge515$. Each such pair absorbs
$2x$ positions, so $d\le2x+514$. The exact identity

$$3x^2+12x(z+c)+6d+9g=F+2x$$

bounds the contribution $5x+6(z+c)$ in three times the premium
by $U+109$. The first case keeps the proportions near $3:3:2$.
In the second case more centers are needed to serve the internal
triangles. The remaining edges and payload fit using at most
$24\lfloor\sqrt{\lfloor\sqrt b\rfloor}\rfloor+94$ additional
centers. These are among the existing checks, so the clock
still needs only $3b+1$ layers.

## Saving checks and layers with extra edge batches

Fix a reference width $a$ in the same range as the ordinary
construction, $3a^2-2a-1\le 3k\le 3a^2+6a$.
Choose $\rho\ge1$ with $65536(\rho+1)\le a$. Set

$$b=a-\rho,\quad B=(1+3\rho)b,\qquad
  V=63(k-a^2)+(56+42\rho)a+21\rho^2+70\rho.$$

There is a [direct circuit](../../FTQCLean/FT/Readout/TripartiteLatin/Saving.lean)
with **$3a+1-\rho$ spare sites, controls and layers** and premium
at most

$$\left\lfloor\frac{23a+\lfloor\sqrt V\rfloor-5\rho}3\right\rfloor
  +24\left\lfloor\sqrt{\lfloor\sqrt B\rfloor}\right\rfloor+129.$$

For the last third of the interval above use $a=t+1$ and $\rho=3$.
This leaves $3t+1$ checks and gives $V=D_1+518$.
The finite examples also use the direct layout certificate when
the sufficient size hypothesis on $a$ fails.

The peak has classes of sizes $b,b,b+1+2\rho$. Keep the original
doubles and stars. Each additional pair of symbols requires one
extra edge per line, so the two lists have $w+\rho b$ entries
each. To place them, reserve $\rho$ slots on every line. A swap
argument permutes the slots until all their endpoints are
distinct on each line and disjoint from the existing omissions.
The [packing lemma](../../FTQCLean/ForMathlib/Combinatorics/DisjointBatches.lean)
only needs a bound on the multiplicity of each endpoint, which follows
from simplicity of the edge lists.

The first axis handles the additional contacts just after its
grid window and the second just before its own. Shift the panel
reservations by $\rho$ ticks. The common site still gives the
clock length, $3b+1+2\rho$. With $j$ panels of total load $P$
and $r$ internal triangles the accounting becomes

$$k+2w+2\rho=b^2+2\rho b+j+r,\qquad e\le8b+6\rho-w+P-3j.$$

Since $3(w+\rho b)=B+x$, the old division algorithm applies
with width $B$ and payload $K=B^2+k+2\rho-b^2-4\rho b$.
These satisfy $Q(K,B)\le6B$ and $7F(K,B)=V$. This explains
why the balanced price applies even at the end of the interval.

## A sixteenth-root error at shorter deadlines

Write $t=\lfloor\sqrt k\rfloor$ and save $\rho$ units from the
budget $3t+1$. Assume $t\ge65536(\rho+1)$. The following bounds
apply throughout every interval between squares for $\rho\ge1$.
They also apply at $\rho=0$ when $3k\le3t^2+2t$.

Set $s=3t+1-\rho$, $B=(1+3\rho)(t-\rho)$ and
$p=\lfloor B^{1/8}\rfloor$. Write

$$D=63(k-t^2)+(56+42\rho)t,\qquad V=D+21\rho^2+70\rho.$$

A direct circuit uses at most $s$ spare sites, controls and layers
with premium

$$E=\left\lfloor\frac{23t+\lfloor\sqrt V\rfloor+60p+184-5\rho}{3}\right\rfloor.$$

Even when a competing circuit caps just **one** of the three
resources at $s$, its premium $e$ must satisfy

$$E-e\le 20p+2\rho+77.$$

This applies also to relaxed circuits. Indeed $\lfloor\sqrt V\rfloor
\le\lfloor\sqrt D\rfloor+\rho$ under the size hypothesis. Combine
this with $23t+\lceil\sqrt D\rceil\le3e+48+10\rho$.
For each fixed positive saving this reduces the guaranteed gap
from $O(k^{1/8})$ to **$O(k^{1/16})$**. The leading fourth-root
term retains the full variation in $k-t^2$.

| Logical qubits | Saving $\rho$ | Previous uniform premium | New uniform premium | Reduction |
| ---: | ---: | ---: | ---: | ---: |
| $2^{32}$ | 0 | 503,594 | 503,222 | 372 |
| $10^{12}$ | 12 | 7,676,511 | 7,674,756 | 1,755 |
| $10^{24}$ | 1,000 | 7,666,735,201,284 | 7,666,735,025,313 | 175,971 |

The [individual panels](#reusing-the-same-checks-at-one-trillion-logical-qubits)
give still smaller prices for specific inputs. All entries compare
sufficient budgets at identical register length and deadline.

### Reducing the batch count at fixed depth

For positive savings the board can be wider. This also extends
the range of the upper bound to **$t\ge65536+5500\rho$**, the
same size hypothesis as in the converse. Take

$$j=\left\lfloor\frac{2\rho-1-\lfloor 2\rho^2/t\rfloor}{7}\right\rfloor,
\qquad b=t-\rho+2j,\qquad r=\rho-3j.$$

Use a board of width $b$ and $r$ batches per side. Its check
count $3b+2r+1$ is still $s$. The inequality
$j+1+\lfloor 2\rho^2/t\rfloor\le 2r$ leaves enough space for the
triangles even at $k=t^2+2t$. Put $B'=(1+3r)b$,
$p'=\lfloor (B')^{1/8}\rfloor$ and

$$V'=V-168\rho j+252j^2-266j.$$

Applying the same panel calculation at $t-j$ with $r$ batches
gives the sufficient premium

$$E'=\left\lfloor\frac{23t+\lfloor\sqrt{V'}\rfloor+60p'+184-5\rho-8j}{3}\right\rfloor.$$

Both $B'\le B$ and $V'\le V$. Thus $E'+\lfloor 8j/3\rfloor\le E$,
a strict improvement for $\rho\ge4$. For any competitor
satisfying just one resource cap, the new estimate is

$$E'-e\le20p'+81+\lfloor 23\rho/40\rfloor.$$

Indeed $V'\le D+154\rho$ and $\lfloor\sqrt D\rfloor\ge480\rho$.
This puts $\lfloor\sqrt{V'}\rfloor$ at most one above
$\lfloor\sqrt D\rfloor$. On the lower side the squared peak test
gives $23t+\lfloor\sqrt D\rfloor\le3e+48+9\rho+\lfloor\rho/132\rfloor$.
For $60p'+194\le\rho$, three times the optimal premium falls
below $23t+\lfloor\sqrt D\rfloor$ by at least $6\rho$.

| Logical qubits | Saving $\rho$ | Batches per side $r$ | Premium $E'$ | Reduction from $E$ |
| ---: | ---: | ---: | ---: | ---: |
| $10^{12}$ | 12 | 3 | 7,674,728 | 28 |
| $10^{24}$ | 1,000 | 145 | 7,666,735,024,173 | 1,140 |
| $10^{24}$ | 1,000,000 | 142,861 | 7,668,824,489,514 | 763,507 |

The [Lean tests](../../tests/TripartiteLatin.lean) check the
first and last comparisons and a deadline of 2,999,832 layers
for $10^{12}$ logical qubits outside the previous range.

### Rounding at constant cost

On the translated board let $F=9K+8B-9B^2$ with $7F=V$.
The main panel has parts $x,x,2a+1$. Fix $Y=5x+6a-1$ and use

$$7(3x^2+12xa-2x)=Y^2-(Y-7x)^2.$$

Put $R=\lfloor\sqrt{7F}\rfloor$. Choose $R<Y\le R+6$ with
$Y+1\equiv4B\bmod6$. Set $z=\lfloor\sqrt{Y^2+2541-7F}\rfloor$.
Take the largest even $x$ with $B+x\equiv0\bmod3$ and
$7x+z+1\le Y$. Thus $z+1\le Y-7x\le z+42$ and $a$ is integral.
The identity gives

$$363\le F+2x-3x^2-12xa\le615+12z.$$

The middle expression is $6d+9g$ where $d$ counts residual
edge positions per list and $g$ is the residual payload including
all panel sites. With $W=(B+x)/3$, reserve
$g=3+3(W\bmod2)+5n$ for $0\le n\le3$, choosing the unique
$n$ for which $K+2W-B^2-g$ is divisible by four. This is where
[partial shifts](#sharing-the-panel-with-the-remainder) matter.
Lean checks that the quotient fits the panel, including at
$Q=6B$. It also proves $29\le d\le98+2z$ and $d\equiv W\bmod2$.

Two rectangles handle the even part, a six-cycle handles odd
parity, and $n$ squares of order two finish the payload. The
remaining length is $O(B^{1/4})$, so the extra vertices cost
only $O(B^{1/8})$. No additional checks are needed.

### Exact resource minima at the smaller price

Under the same position condition, assume

$$t\ge\max\{65536(\rho+2)^2,\ 49(\rho+2)^3\}.$$

At premium $E$ each individual resource has minimum $s$ and
the minimum wire count above payload is $2s$. Reducing the
deadline by one strictly increases the optimal premium across
all lengths and the optimal gate count at each compatible
fixed length. For $s=3t$ the new sufficient threshold on $t$
is 589,824, down from 78,675,968 for the earlier formula.

For a numerical instance, put $L=60p+242+6\rho$. The weaker
size condition $t\ge65536(\rho+2)$ suffices when
$L(2\lfloor\sqrt D\rfloor+L)<42t$. The right side is precisely
the increment of $D$ for the next deadline. In particular
this test succeeds at $k=10^{12}$ and $\rho=12$.

## Price of a shorter deadline

Let $m\ge0$, $t=\lfloor\sqrt k\rfloor$ and $s=3t-m$. Write

$$D=63(k-t^2)+(98+42m)t.$$

For $t\ge65536(m+2)$, capping **any one** of spare sites,
control count or depth at $s$ forces

$$23t+\lceil\sqrt D\rceil\le3e+58+10m.$$

This follows from the [unit cut and edge count](#the-cost-of-one-fewer-layer).
Taking $\rho=m+1$ in the construction above
meets **all three** caps with

$$3e\le23t+\lfloor\sqrt D\rfloor+5m+72\lfloor\sqrt[4]D\rfloor+392.$$

Consequently the batched price exceeds the minimum premium by at
most $5m+24\lfloor\sqrt[4]D\rfloor+150$ gates. This applies both
with unrestricted physical length and at fixed length $n\ge k+s$
with at least $n-k$ controls and deadline $s$. For the second
trillion-qubit example $m=11$, so the lower bound of 7,674,505
puts the explicit premium within 38 gates of the optimum.

### Growing savings and fixed savings

Write $f(k)$ for the least premium under this deadline. The
bounds on $D$ and the explicit error give

$$
(98+42m)t\le D\le(224+42m)t,\qquad
\left|f(k)-\frac{23}{3}\sqrt k-\frac{\sqrt D}{3}\right|
   \le24\sqrt[4]D+4m+131.
$$

If $m=o(t)$ the error divided by $\sqrt D$ tends to zero.
There are two regimes.

* When $m\to\infty$, $D/(m\sqrt k)\to42$. Thus

$$\lim_{k\to\infty}\frac{f(k)-(23/3)\sqrt k}{\sqrt m\,k^{1/4}}
=\frac{\sqrt{42}}{3}.$$

  Saving $\lfloor k^{1/4}\rfloor$ layers, for example, costs
  a correction of order $k^{3/8}$ with this coefficient.

* At fixed $m$, every coefficient from $\sqrt{98+42m}/3$ to
  $\sqrt{224+42m}/3$ occurs as a subsequential limit of the
  correction divided by $k^{1/4}$. Take $k=t^2+\lfloor\alpha t\rfloor$
  with $0\le\alpha\le2$. The limit there is
  $\sqrt{98+42m+63\alpha}/3$. The bounds on $D$ exclude any
  further limit points.

### Exact minima for a growing range of deadlines

Whenever $56^8(m+2)^6\le k$, the explicit price at $s=3t-m$
layers is strictly below the minimum price at $s-1$ layers.
The same obstruction applies to reducing spare sites or controls
even when the other two budgets are unlimited. Thus at this
price the minimum depth, controls and spare sites are all $s$,
and the minimum total wires above payload is $2s$.

To see the strict separation put $p=\lfloor\sqrt[4]{(m+2)t}\rfloor$.
The hypothesis gives $p\ge56(m+2)$. The combined errors in
the two integer bounds fit inside $102p$, and

$$(\lfloor\sqrt D\rfloor+102p)^2<D+42t.$$

The right side is exactly the demand for one fewer layer.
This gives a range of order $k^{1/6}$ consecutive strict increases
in the minimum premium as the deadline decreases.

## Lean entry points

* [Plan](../../FTQCLean/Stabilizer/CheckCost/PairedLatin/Plan.lean) and
  [Budget](../../FTQCLean/Stabilizer/CheckCost/PairedLatin/Budget.lean) give the
  integer designs, including `Symp.Checks.PairedLatin.Plan.two` and
  `StabCode.Work.Fits.paired`.
* [Certificate](../../FTQCLean/FT/Readout/PairedLatin/Certificate.lean),
  [timing budgets](../../FTQCLean/FT/Readout/PairedLatin/Budget.lean)
  and [prices](../../FTQCLean/FT/Readout/PairedLatin/Prices.lean)
  prove `PauliReadout.PairedLatin.common_obstruction`,
  `PauliReadout.Direct.paired`, `paired_prices` and `leastGates_compressed`.
* [Converse](../../FTQCLean/Stabilizer/CheckCost/CornerParity/Converse.lean),
  [Rigidity](../../FTQCLean/Stabilizer/CheckCost/CornerParity/Rigidity.lean) and
  [Compression](../../FTQCLean/Stabilizer/CheckCost/CornerParity/Compression.lean)
  prove `StabCode.Work.premium_parity`, `CoreProfile.rigidity`,
  `CoreProfile.compression` and `iff_of_allowance`.
* [Signed counts](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Pricing.lean),
  [integer converse](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Lower.lean),
  [second term](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Rates.lean) and
  [clocked version](../../FTQCLean/FT/Readout/Bounds/FourthRoot.lean) prove
  `StabCode.Work.premium_fourth_lower`, `premium_fourth_theta`,
  `PauliReadout.Relaxed.fourth_lower`, `freeExcess_fourth` and
  `deadlineGates_fourth`.
* [Unit cut](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/UnitCut.lean),
  [position bound](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Position.lean),
  [unrestricted prices](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Unrestricted.lean)
  and [cluster interval](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Cluster.lean)
  give `StabCode.Work.premium_position`, `premium_oscillation`,
  `premium_fourth_no_limit`, `premium_spectrum` and `premium_cluster`.

* [Panel splitting](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Split.lean),
  [designs](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Design.lean) and
  [lower envelope](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Envelope.lean)
  prove `Symp.Checks.TripartiteLatin.Sharp.design`, `Sharp.gap`,
  `StabCode.Work.scaled_single` and `premium_fourth_liminf`.
* [Shifts](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Concentrated.lean),
  [parity](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Construction/Parity.lean) and
  [increments](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Construction/Increments.lean)
  give `Component.bulk`, `Component.correct` and `Increment.cover`.
* [Partial shifts](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Partial.lean),
  [edge exchange](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Construction/Exchange.lean)
  and [flexible panels](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Flexible.lean)
  give `Layout.exchange` and `Component.flexible`.
* [Tripartite clock](../../FTQCLean/FT/Readout/TripartiteLatin/Certificate.lean)
  proves `PauliReadout.Paced.of_tripartite` and `Direct.of_tripartite`.
* [Uniform design](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Uniform.lean),
  [integer budgets](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Budget.lean)
  and [rates](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Rates.lean)
  give `Range.design`, `Design.tight`, `Design.economy`,
  `StabCode.Work.premium_shared` and `premium_fourth_limsup`.
* [Edge count](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Census.lean),
  [profile](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Profile.lean)
  and [cap](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Cap.lean) prove
  `StabCode.Work.capped_profile` and `demand_lower`. The
  [circuit converse](../../FTQCLean/FT/Readout/Bounds/PeakCap.lean)
  and [exact minima](../../FTQCLean/FT/Readout/TripartiteLatin/Optimal.lean)
  give `PauliReadout.Relaxed.cap_lower`, `exact_minima` and `tight_exact`.

* [Circuit budgets](../../FTQCLean/FT/Readout/TripartiteLatin/Budget.lean)
  and [limits](../../FTQCLean/FT/Readout/TripartiteLatin/Limits.lean)
  give `PauliReadout.simultaneous`, `deadlineGates_tight`,
  `freeExcess_envelope` and `deadlineGates_envelope`.

* [Change of width](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Rebase.lean),
  [saving checks](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Saving.lean)
  and [circuit](../../FTQCLean/FT/Readout/TripartiteLatin/Saving.lean)
  give `Saving.design`, `PauliReadout.Paced.saving` and `Direct.saving`.
* [Position in the interval](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Window.lean)
  and [oscillation](../../FTQCLean/FT/Readout/TripartiteLatin/Oscillation.lean)
  give `Window.gap`, `PauliReadout.freeExcess_no_limit`,
  `freeExcess_oscillation` and `deadlineGates_oscillation`.

* [Common neighbors](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Common.lean),
  [projected rank](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/VisibleRank.lean),
  [edge test](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/PeakTest.lean),
  [sharper price](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/SharpCap.lean)
  and [resource minima](../../FTQCLean/FT/Readout/Bounds/PeakPrice.lean)
  prove `SitePartition.visible_rank`, `StabCode.Work.peak_lower`,
  `PauliReadout.Relaxed.peak_price` and `exact_at_price`.
  The [numerical test](../../FTQCLean/FT/Readout/Bounds/EdgeTest.lean)
  gives `Relaxed.gates_of_failed_test` and `near_minima`.
* [Constant-cost rounding](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Contour.lean),
  [triangle capacity](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Construction/Fit.lean)
  and [small corrections](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Trim.lean)
  give `Range.contour`, `Contour.fit` and `Component.trim`.
* [Panel assembly](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Assembly.lean),
  [budget](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/FinePrice.lean)
  and [interval](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/FineWindow.lean)
  give `Fit.assemble`, `Balanced.design` and `FineWindow.gap`.
* [Direct circuits](../../FTQCLean/FT/Readout/TripartiteLatin/FinePrice.lean)
  and [separation](../../FTQCLean/FT/Readout/TripartiteLatin/FineStep.lean)
  prove `PauliReadout.Direct.fine`, `freeExcess_fine`, `deadlineGates_fine`,
  `fine_exact`, `freeExcess_fine_step` and `deadlineGates_fine_step`.
* [Changing the board](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Offset.lean),
  [translation](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Repriced.lean),
  [price comparison](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Panels/Reduced.lean),
  [gap](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/ReducedWindow.lean)
  and [readout](../../FTQCLean/FT/Readout/TripartiteLatin/Reduced.lean)
  give `Offset.design`, `Offset.improves`, `ReducedWindow.saving_bounds`,
  `PauliReadout.Direct.reduced`, `Relaxed.reduced_gap`, `freeExcess_reduced`,
  `deadlineGates_reduced` and `reduced_exact`.
* [Faster converse](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Faster.lean),
  [price interval](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/FastWindow.lean)
  and [schedules](../../FTQCLean/FT/Readout/TripartiteLatin/Faster.lean)
  give `PauliReadout.Relaxed.faster_lower`, `Direct.faster`,
  `freeExcess_faster` and `deadlineGates_faster`.

* [Moving deadline](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/FastRates.lean),
  [limit points](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/FastSpectrum.lean)
  and [circuit prices](../../FTQCLean/FT/Readout/TripartiteLatin/Savings.lean)
  give `FastWindow.price`, `FastWindow.at_position`,
  `PauliReadout.freeExcess_growing`, `deadlineGates_growing`,
  `freeExcess_spectrum` and `deadlineGates_spectrum`.
* [Inverse scale](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/InverseScale.lean)
  and [threshold](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/Crossing.lean)
  give `IntermediateBudget.price`, `affordable`, `excluded` and `squeeze`.
* [Resource costs](../../FTQCLean/FT/Readout/TripartiteLatin/Resources.lean),
  [inverse law](../../FTQCLean/FT/Readout/TripartiteLatin/Inverse.lean)
  and [limits](../../FTQCLean/FT/Readout/TripartiteLatin/InverseLimits.lean)
  give `ResourceCost.weighted`, `PauliReadout.resourceAtPremium_limit`,
  `depthAtPremium_inverse`, `spare_inverse`, `controls_inverse`,
  `wiresAtPremium_inverse` and `simultaneous_inverse`.
* [Power budgets](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/PowerBudget.lean)
  and [savings exponents](../../FTQCLean/FT/Readout/TripartiteLatin/PowerBudget.lean)
  give `PowerBudget.intermediate`, `PauliReadout.resourceAtPremium_power`,
  `depthAtPremium_power` and `simultaneous_power`.
* [Separation](../../FTQCLean/Stabilizer/CheckCost/TripartiteLatin/Premium/FastSeparation.lean)
  and [optimal resources](../../FTQCLean/FT/Readout/TripartiteLatin/FastOptimal.lean)
  prove `PauliReadout.fast_exact` and `freeExcess_step`.

* [Rates](../../FTQCLean/Stabilizer/CheckCost/PairedLatin/Rates.lean) and
  [Limits](../../FTQCLean/FT/Readout/PairedLatin/Limits.lean) give
  `StabCode.Work.premium_limit`, `onset_limit`, `depthAtPremium_band`,
  `wiresAtPremium_limit`, `freeExcess_limit` and `deadlineGates_limit`.
  The finite converse in [Obstruction](../../FTQCLean/FT/Readout/PairedLatin/Obstruction.lean)
  includes `PauliReadout.Relaxed.resources_ge`.

The design is an existence proof using finite matchings. The estimates
assume ideal all-to-all operations and concern two-qubit gates. They
exclude geometric routing, noisy extraction and decoder latency. The exact
finite optimum is not computed for arbitrary payloads.
