# An exponential converse and finite budgets for quantum erasures

**Model.** One use transmits a $d$-dimensional system intact with probability $1-p$ and replaces it by a distinguishable erasure flag with probability $p$. Flags on distinct uses are independent. An arbitrary trace-preserving quantum encoder maps a system of dimension $M$ into $n$ inputs. An arbitrary trace-preserving quantum decoder receives all the outputs. $F$ denotes entanglement fidelity with the maximally mixed input, in the squared-overlap convention of `Capacity.CapacityCode.fidelity`. Operations are unassisted, with no feedback or preshared entanglement.

Bennett, DiVincenzo and Smolin, [*Capacities of quantum erasure channels*](https://arxiv.org/abs/quant-ph/9701015) (1997) give the qubit capacity. The library already established the qubit capacity formula by achievability at asymptotically unit fidelity and a capacity converse. Here we give a different argument with an exponential conclusion, along with finite-length bounds. This note describes the Lean proofs and makes no claim of priority.

## Results

For $0\le p\le1$, $d\ge1$, fix a rate in qubits per use

$$R>\max(0,1-2p)\log_2 d.$$

There are $b,D>0$, independent of $n,M$ and the code, such that

$$\log_2 M\ge nR \quad\Longrightarrow\quad F\le D e^{-bn}.$$

The Lean statements are `Capacity.erasureChannel_strong_converse` and `Capacity.qubit_erasure_strong_converse` in [Quantum/Channel/Erasure/StrongConverse.lean](../../FTQCLean/Quantum/Channel/Erasure/StrongConverse.lean). They cover general channels as encoders and decoders. The bound includes $p=1/2$.

There is also a finite converse for any $M$. Let $J$ be binomial with parameters $n,p$ and write $x_+=\max(x,0)$. Then

$$1-F\ \ge\ \frac12\,\mathbb E\big[(1-d^{(n-2J)_+}/M)_+\big].$$

For qubits with $M=2^k$ and $1\le k\le n$, this gives a useful pair of bounds. Write $e_*$ for the infimum of $1-F$ over codes. Then

$$\frac14\,\Pr[2J+k>n]\ \le\ e_*\ \le\ \mathbb E[\min(1,2^{2J+k-n})].$$

The first inequality holds for every code. The second is attained as an upper bound by some stabilizer code with a flag-dependent decoder. In `Capacity.exists_capacityCode_erasureChannel_weighted` the cutoff $t$ is free. The displayed bound uses $t=\lfloor(n-k)/2\rfloor$.

### Resource example

For $k=1000$, $p=1/100$ and $1-F\le2^{-40}$, the minimum length is **between 1,080 and 1,086** inclusive. The old finite inequality requires at least 1,125 even when evaluated with the exact binomial tail. The sufficient redundancy drops from 125 to 86, saving 39 physical qubits or 31.2% of the redundancy.

| Test | Length | Cutoff or first excluded count | Conclusion |
| --- | ---: | ---: | --- |
| Old inequality | 1125 | 42 | Sufficient, and minimal for that inequality |
| Weighted inequality | 1086 | 42 | Sufficient |
| Converse on the first 1000 sites | 1000–1075 | 38 | Impossible |
| Converse on the first 1076 sites | 1076–1079 | 40 | Impossible |

At length below 1,000, the input dimension already precludes fidelity above $1/2$. For an interval starting at $m$, exceeding the cutoff on just those $m$ sites implies exceeding it over all $n\ge m$. This explains why only two tail certificates are needed. See [Quantum/Channel/Erasure/Sizing.lean](../../FTQCLean/Quantum/Channel/Erasure/Sizing.lean) and the [kernel-checked tests](../../tests/ErasureSizing.lean). The integer sums use descending factorials up to the cutoff. There is no floating-point premise.

## Proof of the converse

### 1. Put the recovery tests on the same space

Take the encoder Kraus matrices $E_s$ and put $u_{s,x,i}=(E_s)_{x,i}$, so $\|u\|^2=M$. On a loss pattern $L$ split the physical index $x$ into lost and seen parts $(a,b)$. Restrict the decoder to the flag subspace of $L$, giving trace-preserving Kraus matrices $D_j$. Set

$$(T_L u)_{s,a,j}=\sum_{i,b}(D_j)_{i,b}\,u_{s,(a,b),i},\qquad v_L=T_L^*T_Lu.$$

The trace expression for entanglement fidelity gives $\langle u,v_L\rangle=\|T_Lu\|^2=M^2 F_L$. The decoder isometry followed by the unnormalized maximally entangled contraction gives $\|T_L\|\le\sqrt M$. In particular $\|v_L\|^2\le M^3$. By Cauchy–Schwarz,

$$M^3 F^2\le\|\mathbb E v_L\|^2.$$

The files `AccessEnergy`, `AccessFidelity` and `AccessConverse` verify the normalizations and the link to the channel's Kraus families.

### 2. Price the common subsystem once

For a second loss pattern $H$, let $W$ be the dimension seen by both receivers. Split the sites into lost by both, lost only by the first, lost only by the second, and seen by both. The key inequality is

$$|\langle T_L^*z,T_H^*w\rangle|\ \le\ \frac W2(\|z\|^2+\|w\|^2).$$

Fix the encoder index, the common lost index and a common seen index $c$. Let $u',v'$ label the two regions lost by only one receiver. With $D,B$ the two decoder families, the contribution is an inner product of arrays with entries
$\sum_{u'} B_{k,i,(c,u')} z_{u',j}$ and $\sum_{v'} D_{j,i,(c,v')} w_{v',k}$. The isometry of the corresponding columns preserves each squared norm. Bound the inner product by half the sum of the two squared norms, then sum over $c$ and the other fixed indices. The factor $W$ arises from this one sum over $c$. This is `Capacity.Access.overlap_slice` and `overlap_pull` in `AccessOverlap`, with the register splitting proved in `AccessRegions`.

Apply this to $z=T_Lu$ and $w=T_Hu$. We get $|\langle v_L,v_H\rangle|\le W M^2$. Keeping the two individual squared norms also gives

$$\|v_L+v_H\|^2\le(M+W)(\|T_Lu\|^2+\|T_Hu\|^2).$$

Cauchy–Schwarz against $u$ now yields $F_L+F_H\le 1+W/M$. On each layer of $j$ losses pair two uniform patterns with union size $\min(2j,n)$. The regularity of this finite relation gives uniform marginals. Averaging proves the finite converse. See `Capacity.Access.score_add_le`, `DisjointShell.total`, `Capacity.CapacityCode.erasureFloor_le` and `Capacity.CapacityCode.erasure_tail_le`.

### 3. Interpolate the coupling

Using independent patterns directly in the squared norm charges the wrong amount for common access. Instead, for a letter law $\mu$ choose **any** joint law $Q$ with both marginals $\mu$. For $z\in\mathbb C$ define

$$K_z=(1-z)\mu\otimes\mu+zQ,\qquad
P(z)=\sum_{x,y}\prod_{i=1}^n K_z(x_i,y_i)\langle v_x,v_y\rangle.$$

$P(0)=\|\mathbb E v_x\|^2$. For $|z|=1$, moving the interpolation onto the first input replaces a function $f$ by $\mathbb E f+z(f-\mathbb E f)$. This preserves its weighted squared norm. Tensorize and apply Cauchy–Schwarz with law $Q^{\otimes n}$, coordinate by coordinate in the vector space, to obtain $|P(z)|\le M^3$ on the circle. The circle estimate is uniform in $n$. See `ProductCoupling.circle` and `ProductCoupling.origin`.

Suppose $\log W(x,y)\le\sum_i c(x_i,y_i)$ and $\log M\ge nR'$ in natural units, with $R'>\mathbb E_Q c$. Combining the two inner-product estimates gives, for every $s\in[0,1]$,

$$|\langle v_x,v_y\rangle|\le M^3\exp\left(s\sum_i(c(x_i,y_i)-R')\right).$$

At $z=1$ the derivative at $s=0$ of the one-letter exponential moment is strictly negative. Choose a small positive $s$ and then a closed real interval of positive length $w$ just inside $[0,1)$ on which this moment stays at most $e^{-a}<1$. All weights are nonnegative on that interval. Taking the product gives $|P(z)|\le M^3 e^{-an}$ there.

### 4. Transfer smallness back to independence

Suppose a polynomial is bounded by $B$ on the unit circle and by $\epsilon$ on an interval of length $w$ contained in $[-r,r]$, $r<1$. For each positive integer $j$,

$$|P(0)|\le r^j B+2(8e/w)^j\epsilon.$$

Interpolate the values at $j+1$ equally spaced nodes. The sum of the absolute Lagrange basis bounds on the circle is at most $(8e/w)^j$. After subtracting the interpolant, replace each zero factor $X-a$ at a node by $1-\bar a X$. This preserves the boundary norm. The maximum modulus bound at zero gives the product of the node magnitudes when restoring the original factors. See `DiskSampling.interval` in [GridSampling.lean](../../FTQCLean/ForMathlib/Analysis/GridSampling.lean).

Apply this to $P/M^3$ and choose $j=\lfloor an/(1-r+\log(8e/w))\rfloor+1$. Both terms decay exponentially. Taking a square root finishes the abstract access theorem `Capacity.Access.exponential`. For the erasure channel couple the two loss indicators so they are unequal as often as possible. The probability of joint access is exactly $\max(0,1-2p)$. The cost per joint access is $\log d$. This gives the claimed threshold for the strong converse.

## Achievability and limitations

The proof of `Quantum/Channel/Erasure/Capacity.lean` already bounds the fraction of stabilizer codes with a particular nonzero logical class by $2^{k-n}$, using the counting of Gottesman, *Surviving as a Quantum Computer in a Classical World*, eq. (7.3). There are at most $4^j$ supported classes at $j$ losses. Preserve this factor at each layer while averaging over codes. Replacing it everywhere below the cutoff by $4^t$ and dropping the small-set probability recovers the previous bound.

For an analytic sizing rule let $0<p<1$ and $x=(l+1)\log 2$. The sufficient redundancy in `Capacity.exists_erasure_of_margin` is

$$2np + 2\sqrt{2np(1-p)x}+x+l+1.$$

It uses the inequality $\log(1+pa)\le p(1-p)a+p^2\log(1+a)$ for $a\ge0$ in `IsLocalStochastic.count_variance`, and assigns half the error budget to each of the two terms in the original inequality.

The proofs are information-theoretic. They give neither an efficient synthesis procedure for the selected stabilizer nor an efficient recovery circuit. They do not charge for ancillas, gates or readout, prove an optimal strong-converse exponent, or resolve the six-qubit gap in the example.
