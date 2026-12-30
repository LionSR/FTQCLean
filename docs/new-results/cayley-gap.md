# Fixed-degree Cayley families without a spectral assumption

Let $c>0$. For every sufficiently large $k$, take $\Delta=13^k$. The theorem `SLThree.fixed_degree` in [FixedDegreeCayley.lean](../../FTQCLean/ForMathlib/GroupTheory/FixedDegreeCayley.lean) gives groups $G_m$ of strictly increasing orders, $|G_{m+1}|\le512|G_m|$, and **sets** $S_m\subset G_m$ of exactly $\Delta$ elements. On functions of sum zero,

$$\left\|\sum_{s\in S_m} f(\,\cdot\, s)\right\|_2,\quad
\left\|\sum_{s\in S_m} f(s\,\cdot\,)\right\|_2\ \le\ c\Delta\|f\|_2.$$

The same guarantee holds for inverse sets. The degree depends on $c$ and is fixed before $m$ grows. There are no parallel copies in either direction. The sets need not be inverse closed. The proof gives a singular-value estimate, the form used for the bipartite layers of quantum Tanner codes.

This solves the graph part of the **linear robustness route** in the [expander note](../paper-gaps/lz22_expander_hypothesis.tex). The stronger inequality $\lambda^2\le4\Delta$ of the earlier `QuantumTannerExpanders` structure is still open. The degrees certified here can be extremely large.

## A uniform gap for the 13 labels

The proof uses the relative property (T) and bounded generation method of Y. Shalom, *Bounded generation and Kazhdan's property (T)*, Publ. Math. IHÉS 90 (1999), in the special case of the finite quotients $\mathrm{SL}_3(\mathbb F_p)$. All estimates are finite sums. The following gives the constants of the formalization.

Write $E(x)=\sum_g(f(gx)-f(g))^2$. For translations $\tau(u,v)$ of a plane in the group and shears $s,t$ adding four times one coordinate to the other, [PlaneRelativeGap.lean](../../FTQCLean/ForMathlib/GroupTheory/PlaneRelativeGap.lean) gives

$$E(\tau(u,v))\le256(E(\tau(1,0))+E(\tau(0,1)))+48(E(s)+E(t)).$$

The proof takes the Fourier transform on the plane, at every base point in the group. At frequency $(a,b)$ write $h(a)=|\exp(2\pi i a/p)-1|$. A unit translation in the first direction charges the squared Fourier coefficient by $h(a)^2$. This controls the part with $h(a)>1/4$, and likewise for $b$. The remaining nonzero frequencies lie in two sectors. The maps $(a,b)\mapsto(a,b\pm4a)$ send the sector $0<h(a)\le1/4$, $h(b)\le h(a)$ into disjoint parts of $h(a)<h(b)$. The inequalities $h(4a),h(8a)>2h(a)$ follow by doubling chords. Applying the same estimate with the axes exchanged bounds the remaining mass by the cost of the two shears. See `FinitePlaneEnergy`, `PlaneTranslations` and `PlaneSectors`.

Let $B$ bound $E$ at the six elementary unit steps. Two translations in a common matrix column form the required plane. Four unit steps realize a shear at cost at most $16B$, so every elementary row addition costs at most $2048B$. By [SLThreeElimination.lean](../../FTQCLean/ForMathlib/GroupTheory/SLThreeElimination.lean), **ten row additions** suffice over any field. Every group element thus costs at most $204800B$. For mean-zero $f$, the average of $E(x)$ over $x$ is $2\|f\|_2^2$.

Take the twelve elementary steps of signs $\pm1$ and the identity, with adjacency sum $A$. The variance of the labels bounds each displacement by $2(169\|f\|_2^2-\|Af\|_2^2)/13$. Consequently

$$\|Af\|_2^2\le L\|f\|_2^2,\qquad L=169-13/204800.$$

[SLThreeGap.lean](../../FTQCLean/ForMathlib/GroupTheory/SLThreeGap.lean) proves this for every prime, including two with repeated labels. It gives the earlier labelled family construction unconditionally.

## Removing repetitions during amplification

The following additional argument preserves the ordinary product bound $L^k$ for the squared norm. At each stage let $B$ be the set built so far, and let $U$ be the 13 generators at an odd prime. Use products $bgu$ with a fixed $g$ chosen at this stage.

If $bgu=b'gu'$ with $u\ne u'$, then $g(uu'^{-1})g^{-1}=b^{-1}b'$. A nontrivial quotient has a nonzero off-diagonal entry. Two independent elementary conjugations change two entries injectively, giving at least $p^2$ conjugates. For each fixed pair of products at most $|G|/p^2$ translations can therefore cause a collision. Fewer than $|G|$ translations are forbidden when $p>\Delta$. Translation is an isometry preserving the mean, so the spectral bounds still multiply. See [CayleySeparation.lean](../../FTQCLean/ForMathlib/GroupTheory/CayleySeparation.lean) and [SLThreeDistinct.lean](../../FTQCLean/ForMathlib/GroupTheory/SLThreeDistinct.lean).

Finally take primes larger than $\Delta$ with successive ratios at most two by Bertrand's postulate. The existing `SLThreeCard` inequalities give the stated bound on jumps. Inversion gives the adjoint on the right and conjugates that adjoint to the left operator.
