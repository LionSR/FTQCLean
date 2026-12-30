# Whole layers saved by a fourth-root gate budget

For $k$ logical qubits put $t=\lfloor\sqrt k\rfloor$. Start with
$3t+1$ layers, controls and spare sites. How much can a gate budget
save on these three resources? At $k=10^{12}$, adding 5,000 gates
to the leading price saves **exactly four of each**. One circuit
attains all three minima. The answer changes with the position
of $k$ between consecutive squares.

The [inverse law for larger surcharges](total-gates.md#what-an-extra-gate-budget-buys)
gives a saving asymptotic to $(3/14)g^2/\sqrt k$ for
$k^{1/4}=o(g)$ and $g=o(\sqrt k)$. At $g=c k^{1/4}$ the saving
is bounded, and whole units matter. This note gives its exact
limiting distribution and mean.

## Two ways to set the budget

Use the ideal all-to-all model of [direct syndrome readout](readout-circuit.md)
at distance three. For any fixed real $c\ge0$ set

$$E_c(k)=\left\lfloor\frac{23}{3}\sqrt k+c k^{1/4}\right\rfloor,\qquad
G_c(k)=\left\lfloor3k+\frac{32}{3}\sqrt k+c k^{1/4}\right\rfloor.$$

A premium budget allows $n+2k+E_c(k)$ gates for a register of
length $n$. A total budget allows $G_c(k)$ gates at every length.
The reference prices are the leading terms. At this scale the
fourth-root correction to the finite optimum itself can consume
a fixed fraction of the surcharge.

For a fixed positive integer saving $\rho$, write $s=3t+1-\rho$.
Consider two tests, each requiring $\rho\le3t+1$.

* **Joint** asks for one direct circuit at $n=k+s$, with at most
  $s$ layers and $s$ controls, satisfying both budgets.
* **Possible** lets a relaxed circuit at any length meet either
  budget while saving at least $\rho$ on any one resource.
  Sign repairs are free in this test.

The fraction of $0\le k<N$ passing either test tends to the same
number, with error $O(N^{-7/32})$.

$$\boxed{p_\rho(c)=\min\!\left(1,\max\!\left(0,
\frac{9c^2-56-42\rho}{126}\right)\right).}$$

Every test between these two has the same limit and error rate.
For example, saving a layer with unlimited controls and length and
saving one unit of all three resources together have the same
limiting frequency. The equality allows exceptional payloads.

## Exact minima

The event that the joint test passes at $\rho$ and even the weak
test fails at $\rho+1$ has limiting frequency
$p_\rho(c)-p_{\rho+1}(c)$, again with error $O(N^{-7/32})$.
On this event one circuit attains the three individual minima under
either budget. More generally, a resource cost $R(b,a,d)$ on spare
sites, controls and layers may have any integer unit price $w$ with

$$w\min(b,a,d)\le R(b,a,d),\qquad R(s,s,s)\le ws$$

for all inputs. Then the minimum cost is exactly $ws$ under each
budget. This includes every nonnegative integer weighted sum and
the maximum of the three inputs.

For any integer $q\ge1$, take $c=\sqrt{182+42q}/3$. The savings
$q,q+1,q+2$ are each exact on a set of density **one third**.
Their union has density one. For $q=1$ this gives $c=\sqrt{224}/3$.
A small change to $c=5$ brings a fourth possibility into range.

| Saving $\rho$ at $c=5$ | At least $\rho$ | Exactly $\rho$ |
| ---: | ---: | ---: |
| 1 | $1$ | $41/126$ |
| 2 | $85/126$ | $1/3$ |
| 3 | $43/126$ | $1/3$ |
| 4 | $1/126$ | $1/126$ |
| 5 | $0$ | $0$ |

## Mean positive saving

For $w>0$, divide the optimum resource cost by $w$ and round
up to a whole unit. Subtract from $3t+1$, counting infeasibility
or a negative saving as zero. The average over $0\le k<N$
under either budget tends to

$$\boxed{\frac{(9c^2-98)_++(9c^2-140)_++(9c^2-182)_+}{126},}
\qquad x_+=\max(0,x).$$

The error is $O(N^{-7/32})$. For $9c^2\ge182$ the mean simplifies
to $3c^2/14-10/3$. At $c=5$ it is $85/42$ units. The same result
applies to optimizing a single resource or all three at once.

To see why only three terms appear, set $F(r)=(9c^2-56-42r)_+$.
Then $126p_r=F(r)-F(r+3)$. The sum over positive integers telescopes.
The proof first bounds the savings uniformly in $k$ for fixed $c$,
so passing from tail probabilities to the mean uses only a finite sum.

## Finite examples at coefficient five

All four rows share $t=10^6$. Each row gives a [verified circuit](../../tests/CriticalReadout.lean)
and the exact minimum of each resource under either budget, even if
the other two resources are free. The premium column is a sufficient
price for the circuit.

| Logical qubits | Premium | Saving | Minimum layers, controls and spare sites |
| ---: | ---: | ---: | ---: |
| 1,000,000,000,000 | 7,671,657 | 4 | 2,999,997 |
| 1,000,000,333,333 | 7,671,416 | 3 | 2,999,998 |
| 1,000,001,000,000 | 7,671,425 | 2 | 2,999,999 |
| 1,000,001,666,666 | 7,671,421 | 1 | 3,000,000 |

In the first row $E_5=7{,}671{,}666$ and $G_5=3{,}000{,}010{,}671{,}666$.
The uniform [unequal-panel price](unequal-latin.md) at this cap is
7,671,743. Choosing outer half-widths 1,022 and 1,088 with 737 pairs
of centers, retaining 667,018 groups of four triangles and adding
one $4\times10$ rectangle saves **86 gates** at the same deadline.
The circuit costs at most 3,000,010,671,654 gates. The respective
margins are nine premium gates and twelve total gates.

## Why the frequency is linear in the squared budget

Write $v=k-t^2$. The demand for a saving $\rho$ is

$$D=(56+42\rho)t+63v.$$

In three times the premium, the construction gives a correction
at most $\sqrt D+60p+181$ above $23t$, where
$p^{32}\le(1+3\rho)^2 k$. For the relaxed test a necessary
condition is $\sqrt D\le 3c\sqrt t+80+13\rho+3c$. These inequalities
also account for the change in register length under the total budget.

Ignoring the rounding terms places the boundary at
$63v=(9c^2-56-42\rho)t$. The offset ranges from zero to $2t$.
Squaring with the rounding terms moves the boundary by at most
$O(N^{1/4+1/32})$ for $k<N$. There are at most $\sqrt N$ complete
square intervals, and the last partial interval costs only
$O(\sqrt N)$ in the count. Dividing by $N$ gives the stated error.

These frequency and mean limits are for fixed coefficients and
fixed positive saving thresholds. They do not determine the exact
minimum gate price at every payload. The circuit model excludes
routing, noise and decoding costs.

## Lean entry points

All declarations are in `PauliReadout.Critical`.

| Result | Main declarations |
| --- | --- |
| Finite tests | [`Joint`, `Possible`, `ExactSaving.of_price`, `ExactSaving.optimal`](../../FTQCLean/FT/Readout/TotalGates/Critical.lean) |
| Position and rounding | [`joint_of_offset`, `Possible.offset`](../../FTQCLean/FT/Readout/TotalGates/Boundary.lean), [`strip`](../../FTQCLean/FT/Readout/TotalGates/Strip.lean) |
| Counting and rate | [`Prefix.fraction_bound`](../../FTQCLean/FT/Readout/TotalGates/Prefix.lean), [`rate`, `density`, `ExactSaving.rate`, `ExactSaving.density`](../../FTQCLean/FT/Readout/TotalGates/Frequency.lean) |
| Three equal frequencies | [`density_third`, `density_three`](../../FTQCLean/FT/Readout/TotalGates/ThreeSavings.lean) |
| Optimal savings | [`premium_savings`, `gate_savings`, `Savings.density`](../../FTQCLean/FT/Readout/TotalGates/Returns.lean) |
| Mean | [`Savings.average_limit`, `Savings.average_rate`, `meanSaving_eq`](../../FTQCLean/FT/Readout/TotalGates/Mean.lean) |
