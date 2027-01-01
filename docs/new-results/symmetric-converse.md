# A strong converse from two compatible receivers

Suppose a use of $A$ can be realized by a channel $\Gamma$ with two outputs whose individual marginals both equal $A$. The two outputs may be correlated. Consider $N=tG+(1-t)A$ where $G$ is any other channel with the same input and output spaces. Write $d$ for the common output dimension and let $0\le t\le1$.

[SymmetricStrongConverse.lean](../../FTQCLean/Quantum/Channel/Capacity/SymmetricStrongConverse.lean) proves the following uniform bounds for unassisted quantum communication under independent channel uses. They strengthen capacity upper bounds to statements about individual codes.

* `Capacity.strong_converse_of_mix` gives, for each fixed $R>t\log_2 d$, constants $b,D>0$ such that every code on $n$ uses carrying a system of dimension $M\ge2^{nR}$ has entanglement fidelity at most $D\exp(-bn)$.
* `Capacity.IsSymmExt.strong_converse` gives the same conclusion at every positive rate for $A$. The earlier two-receiver inequality alone gives an upper bound on fidelity tending to $1/2$.
* `Capacity.depolarizingChannel_strong_converse` applies for every $R>\max(0,1-4p)$ to qubit depolarizing noise with total nonidentity Pauli probability $p$. Above and including $p=1/4$ the capacity is zero. Below $1/4$ this result leaves the exact capacity open.

For example `Capacity.depolarizingChannel_five` proves that at $p=1/5$, sending $k$ qubits with a fixed positive lower bound on fidelity requires asymptotically at least $5k$ uses. Here the interpretation of the rate bound is a limit inferior of at least five uses per qubit. The theorem supplies no matching construction at that rate.

## Proof

Expand the channel into patterns $S$ of uses of $G$. Condition on a fixed pattern. Keep the output of each site in $S$ and pad with a fixed second output. Off $S$, use $\Gamma$ and independently choose one of its two systems to keep. Every selection implements **the same conditional channel**, including on inputs entangled across sites. This is a matrix-unit computation in [AccessSelection.lean](../../FTQCLean/Quantum/Channel/Recovery/AccessSelection.lean).

Pair two strings of choices by using complementary fair coins. On these strings only the $|S|$ fixed outputs are common to both receivers. For general strings $x,y$, the dimension accessible in common is at most

$$d^{|S|+\#\{i:x_i=y_i\}}.$$

Fix $t\log d<g<R\log 2$. When $|S|\log d\le ng$, use per-site cost $g+\mathbf 1_{x_i=y_i}\log d$. Its mean under complementary choices is $g$. The [recovery-vector and product-coupling argument](erasure-strong.md) now gives a uniform exponential bound on the fidelity averaged over fair choices. That average equals the original conditional fidelity. See [SelectionConverse.lean](../../FTQCLean/Quantum/Channel/Control/SelectionConverse.lean). The independent-letter [Chernoff estimate](../../FTQCLean/ForMathlib/Analysis/FiniteChernoff.lean) bounds the mass of the remaining patterns exponentially. The actual decoder gets only the channel output.

For $p\le1/4$ use the identity with weight $1-4p$ and the symmetric cloner marginal with weight $4p$. Above this point use the existing symmetric extension directly. Both reductions are already formalized in `FlaggedMixtureConverse` and `NoCloningCapacity`. The new argument needs no restriction on the encoder or decoder beyond the trace-preserving Kraus model.
