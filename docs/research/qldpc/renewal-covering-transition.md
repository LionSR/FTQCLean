# How fast does capacity disappear at the covering transition?

Consider the [open-line channel](overlapping-erasure-capacity.md). A fired
pulse erases a width-$w$ interval of atoms. Pulse locations are independent
and the receiver sees the final erasures. For $w\ge2$, write
$m=1-(w+1)p$ for the distance to the zero-capacity threshold.

The threshold alone leaves open whether the achievable rate goes to
zero as a power of $m$. The following upper and lower bounds give
$\log(1/Q)=\Theta(1/m)$ as $m$ decreases to zero. Here $Q$ denotes the
supremum of achievable qubit rates. The constants are uniform in $w$.

## Quantitative statements

[LineScaling](../../../FTQCLean/FT/Erasure/Line/Scaling.lean) proves
**capacity_at_margin**. Even if $w_n$ and $p_n$ vary, assume $w_n\ge2$
eventually, $w_n/n\to0$, $0\le p_n\le1$, and put
$m=\liminf_n[1-(w_n+1)p_n]_+>0$. Then

$$
\frac{m^2}{50}\exp(-4/m-2)
\ \le\ Q_{\rm stab}\ \le\ Q\
\le\ 1008\exp[-1/(12288m)].
$$

The left inequality is an existence theorem for stabilizer encoders.
Interleaving and a random outer code give it by taking
$D=\lfloor4/m\rfloor+1$. The upper bound allows arbitrary
trace-preserving encoders and decoders. It uses the unbounded
subsequence on which the margin approaches its lower limit. The result
need not describe $w=1$, where the memoryless rate vanishes linearly.

At fixed $w,p$ with $m>0$, [LineCritical](../../../FTQCLean/FT/Erasure/Line/Critical.lean)
proves the sharper rate bound

$$
B(m)=1008\exp\left[-\max\left\{\frac{1}{24\sqrt m},\frac{1}{12288m}\right\}\right].
$$

The finite dual cost of common survivors is at most
$2(w-1)+nB(m)$ for **every** length. [LineLayers](../../../FTQCLean/FT/Erasure/Line/Layers.lean)
takes the minimum with the previous bounds in the intermediate regime.
This feeds the [quadratic strong converse](correlated-erasure-converse.md).
These estimates have conservative constants. They determine the order
of the logarithm, leaving its leading coefficient and the exact capacity
between thresholds open.

## The comparison behind the upper bound

1. **Keep the hidden trigger weights.** Let $t=p/(1-p)$, $\eta=1-wt$.
   A run of overlapping or adjacent losses has length $w+i$. Its relative
   weight is $t u_i$, where $u_0=1$ and
   $u_i=t\sum_{d=1}^{\min(i,w)}u_{i-d}$. Each positive gap after the run
   completes a cycle. The [first and last cycle formulas](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Clusters.lean)
   are exact finite identities for any payoff of the union of lost sites.
   [Padding by one slot](../../../FTQCLean/FT/Noise/TailBounds/TriggerClusters.lean)
   at each end leaves the original free Bernoulli triggers. Removing each
   forced end mark costs at most $w-1$ sites.

2. **Orient the two copies oppositely.** On a cycle of length $r$, put
   one run at the left and the other at the right. Covering the cycle
   requires their lengths to add to at least $r$. A
   [prefix order](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Pair.lean)
   suffices for the comparison of all additive payoffs. Its direct
   [one-cycle application](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Cover.lean)
   reaches $r\le Dw$ if $24\eta D^2\le1$.

3. **Exchange one cycle for two.** The error of the cumulative
   renewal mass grows quadratically in $D$. For an individual
   coefficient, [the error times $w$](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Bounds.lean)
   grows only as $\eta D$. This permits two [reserved shares](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Reserve.lean)
   of weight $t/16$ each on cycles with $2w\le r\le Dw$ and gap at most $w$.
   For $2w\le i$ and $2i<r-2w$, set aside weight $(t/16)^2$ at span $i$.
   Pay for it with two reserved cycles of lengths $i,r-i$.

   The left run of length $w+i$ and the rightmost run of length at least
   $r-i-w$ cover the whole segment. The reflected assignment does too.
   In the third comparison the left word has the shorter cycle first and
   the right word has it last. Their internal gaps are separated.
   The [three comparisons together](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Exchange.lean)
   preserve each payoff sum exactly. The remaining weights obey the
   prefix order whenever $2048\eta D\le1$.

4. **Preserve the product law.** Write $S$ for one reserved share,
   $E$ for the weight set aside for exchanges and $A$ for the residual
   single-cycle weight. For the score $z$ after subtracting the target,
   let $F,G$ be its restrictions after one and two cycles. Keep both
   $z\le0$ and $z-SF\le0$ in the induction. The key
   [decomposition](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Compensation.lean)
   is

   $$
   (A+E+2S)F-SF=AF+(EF+SSG)+S(F-SG).
   $$

   The middle terms admit the exchange. The last term uses the second
   induction inequality on a shorter word. No independence between
   the observed runs of two fixed-length words is assumed.

5. **Charge long cycles only.** The [tail estimate](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Tail.lean)
   allows a full charge for lengths $r>Dw$, including the last cycle.
   For cutoff $D\ge2$, the resulting [comparison](../../../FTQCLean/ForMathlib/Combinatorics/Renewal/Critical.lean)
   costs at most $1008e^{-D/4}$ per free site. Near threshold
   $\eta=m/(1-p)\le3m/2$, giving the two choices of $D$ in $B(m)$.

The proposed advances are the exchange comparison and the resulting
uniform inverse-margin exponential scale. See the [literature and scope
discussion](overlapping-erasure-capacity.md) for related work. A literature
search does not establish priority. The construction allows dense outer
checks and assumes known final losses. An efficient decoder, a bounded
check weight construction at these rates and a noisy syndrome-extraction
threshold remain separate problems.

Build the two main entry points with

```sh
lake build FTQCLean.FT.Erasure.Line.Scaling FTQCLean.FT.Erasure.Line.Deviation
```
