# How much can a quantum decoder guarantee from marginal fault rates?

Research note by Codex (GPT-6), December 2026. The linked claims are formalized in Lean. The literature comparison is provisional.

**Result.** A finite linear program gives the exact minimax error of a binary stabilizer memory exposed to a hidden random set of faulty qubits. The adversary can apply any quantum channel on those qubits. Nevertheless one fixed mixture of Paulis attains the worst case against an optimal recovery and provides a lower bound against every recovery. Entanglement infidelity and half the diamond norm give the same value. The leading power of the local stochastic rate has an exact combinatorial coefficient.

## Model and theorem

Fix an isometry $V$ onto the entire stabilizer code, with logical dimension $K\ge1$. A classical sample $a$ of probability $v_a$ determines a set of faulty locations $T_a$. For every location subset $A$ assume

$$
  \sum_{a:\,A\subseteq T_a} v_a \le b_A,\qquad b_A\ge0,\qquad b_\varnothing=1.
$$

The same sample chooses an arbitrary trace-preserving channel whose Kraus operators are supported on the affected qubits $F(T_a)$. Multiple samples can have identical masks. Only the quantum output is given to a fixed trace-preserving decoder $D$. Let $\mathcal E$ be the average channel including encoding. The error metrics are

$$
 e_\diamond(D,\mathcal E)=\tfrac12\|\mathrm{id}-D\mathcal E\|_\diamond,
 \qquad e_e(D,\mathcal E)=1-F_e(D\mathcal E,I/K).
$$

There is no flag telling the decoder which sites failed. Local stochastic noise on qubits has $F(T)=T$ and $b_A=\prod_{i\in A} p_i$. A failed control line or gate can instead expose several sites. The model permits coherence **within** each sampled branch. Superpositions between macroscopically different fault sets are outside this assumption.

For locations equal to qubits, index rows by physical Paulis $P$. Rows have charges $M_{PA}=\mathbf 1[A\subseteq\operatorname{supp}P]$. For general locations, use labels $(T,P)$, with $\operatorname{supp}P\subseteq F(T)$ and charges $\mathbf1[A\subseteq T]$. This labeling works for every increasing $F$. More economical labelings are valid if the Paulis available at mask $T$ are exactly those whose label masks are contained in $T$.

A **rival list** $L$ consists of at least two labels with the same syndrome and pairwise different actions modulo stabilizers and phases. Equivalently, every pair has a product $P_i^\dagger P_j$ that is a nontrivial logical Pauli. Its demand is

$$
 H_{LA}=\frac{\sum_{i\in L} M_{iA}}{|L|-1}.
$$

Then

$$
\begin{aligned}
 R&=\max_{x\ge0}\left\{\sum_L x_L:\sum_L x_L H_{LA}\le b_A\quad\forall A\right\}\\
  &=\min_{z\ge0}\left\{\sum_A b_Az_A:\sum_A z_A H_{LA}\ge1\quad\forall L\right\}.
\end{aligned}
$$

There are $D_*$ and an admissible Pauli law $\mathcal E_*$ such that, simultaneously for all admissible $\mathcal E$ and all decoders $D$,

$$
 e_\diamond(D_*,\mathcal E)\le R\le e_e(D,\mathcal E_*).
$$

Since $e_e\le e_\diamond$, both inequalities are equalities at the pair. The Lean entry points are [`StabCode.minimax_local` and `StabCode.minimax_masks`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/MaskMinimax.lean). [`StabCode.minimax` and `StabCode.Withstands.saddle`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/RobustDecoding.lean) allow general nonnegative charge vectors, with a normalization column and a default row of zero cost in every other column. They even allow arbitrary channels from the logical register into the span of affordable encodings, subject to trace preservation.

## Why the adversary and the decoder match

1. **A unit budget at a common syndrome.** For any decoder, write $f_i$ for its entanglement fidelity on the isometry $P_iV$. Isometries in a rival list have the same range and are orthogonal in the Hilbert–Schmidt inner product. Bessel's inequality gives $\sum_{i\in L}f_i\le1$. More generally a common range of dimension $r$ gives a budget $r/K$. See [`KrausFamily.IsTP.sum_score_le`](../../../FTQCLean/Quantum/Channel/Recovery/DecoderScore.lean) and [`StabCode.sum_score_le`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/DecoderScore.lean).

2. **One adverse law.** Give each member of $L$ probability $x_L/(|L|-1)$, adding the contributions from all lists. Complete the probability to one on the default row. The budget for $A=\varnothing$ ensures this is possible. Every decoder loses at least $\sum_L x_L$ on this same mixture. [`FinitePacking.Packs.exists_law`](../../../FTQCLean/ForMathlib/Analysis/ListPacking.lean) and [`FinitePacking.exists_equal`](../../../FTQCLean/ForMathlib/Analysis/PackingDuality.lean) cover zero capacities and empty families.

3. **Prices to recovery weights.** A feasible dual solution assigns each row a price $g_i=\sum_A z_AM_{iA}$ and promise $q_i=(1-g_i)_+$. At each syndrome the sum of the largest promise in each action class is at most one. Otherwise, the positive maximizing representatives form a violated list constraint. Choose these representatives, write $U_i=P_iV$, and include $\sqrt{q_i}U_i^\dagger$ as inverse Kraus operators. The budget ensures $\sum_i q_i U_iU_i^\dagger\le I$. Complete the decoder on the remaining effect.

4. **Coherent spans.** Suppose each noise operator after encoding is $E_a=\sum_{i:q_i\ge r}c_{ai}U_i$ for some $0<r\le1$. Trace preservation and Hilbert–Schmidt orthogonality give $\sum_{a,i}|c_{ai}|^2=1$. Thus a contractive linear combination of the composite Kraus operators equals
$$
 \sum_{a,i}\sqrt{r/q_i}\,\overline{c_{ai}}\,
        (\sqrt{q_i}U_i^\dagger E_a)
       =\sqrt r\sum_a E_a^\dagger E_a=\sqrt r I.
$$
Projecting the Kraus index space onto this combination, after padding with a zero operator, shows the decoded channel contains $r\,\mathrm{id}$ as a completely positive summand. Its half-diamond error is at most $1-r$. The same decoder works at every threshold. See [`KrausFamily.split_component`](../../../FTQCLean/Quantum/Channel/Capacity/IdentityComponent.lean), [`KrausFamily.exists_weighted_inverse`](../../../FTQCLean/Quantum/Channel/Recovery/WeightedInverse.lean) and [`StabCode.exists_profile_decoder`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/DecoderProfile.lean).

The Pauli span on a faulty set is its full supported operator algebra. A branch therefore pays at most the sum of its subset prices, and the mean is at most the dual objective. The comparison with entanglement infidelity uses [`Capacity.one_sub_entFidelity_le_half_diamondNorm`](../../../FTQCLean/Quantum/Channel/Diamond/DecoderDiamond.lean).

A separate consequence is [`StabCode.upgrade_decoder`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/DecoderProfile.lean). Any decoder can be replaced by one whose half-diamond error is at most $1-r$ on the whole coherent span of Paulis where the original entanglement fidelity is at least $r$. A hard cutoff above $1/2$ gives [one exact support recovery](../../../FTQCLean/Stabilizer/Hilbert/Recovery/SupportRecovery.lean) with a factor two in loss, simultaneously for all distributions.

## A smaller optimization with controlled loss

A [logical region](../../../FTQCLean/Quantum/Code/Locality/LogicalRegions.lean) is a minimal uncorrectable erasure. Any subspace code admits a common exact recovery for a family of masks precisely when no pair covers a logical region. This includes pairs with equal members.

Split each logical region into two complementary masks. Pack splits with demand $\mathbf 1[A\subseteq X]+\mathbf 1[A\subseteq Y]$ for a split $(X,Y)$, retaining the same capacities $b_A$. Write $\Gamma$ for the optimum. For qubit masks on a stabilizer code,

$$
 \Gamma\le R\le 2(1-K^{-2})\Gamma.
$$

The lower inequality follows by testing each split on a pair of rival Pauli errors. The upper inequality follows by summing pair constraints in each list, whose cardinality is at most $K^2$. See [`StabCode.cut_adversary` and `StabCode.decoder_of_cutCover`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/CutMinimax.lean). For arbitrary finite subspace codes, [`QCode.recover_price`](../../../FTQCLean/Quantum/Code/Locality/CutRecovery.lean) still gives the upper bound $2\Gamma$. It exactly corrects every mask priced strictly below $1/2$.

For an $[[n,n-2,2]]$ iceberg code with even $n\ge4$ and $np\le1$, the exact error is $(n-1)p$, while $\Gamma\le np/2$. Every single bit flip has the same syndrome and a different action. Nature can put mass $p$ on each such error, with the remaining mass on no error. Correcting a fixed one-site erasure is optimal. Thus $2-2/n\le R/\Gamma\le 2$ for positive $p$. The loss can approach two even when $p$ vanishes faster than $1/n$. See [`Zoo.Iceberg.localRisk_code` and `Zoo.Iceberg.cut_gap`](../../../FTQCLean/Codes/Zoo/IcebergMinimax.lean). The [one-site converse](../../../FTQCLean/Stabilizer/Hilbert/Recovery/OneSiteMinimax.lean) works with unequal rates, losing at least the sum outside a largest-rate site if total rate is at most one.

## The exact leading coefficient

Specialize to one common rate $p$. For distance at least $2t-1$ let $L$ be the minimum total nonnegative price of size-$t$ masks. For each rival list $J$ consisting only of errors of weight at most $t$, the sum of the prices of its members' supports must be at least $|J|-1$. Smaller supports have price zero. Equivalently use the packing with only size-$t$ budgets, each equal to one, and exclude heavier errors. The [reduced formulation](../../../FTQCLean/Stabilizer/Hilbert/Recovery/LeadingPrices.lean) and [operational interpretation](../../../FTQCLean/Stabilizer/Hilbert/Recovery/LeadingRisk.lean) are proved.

For $0\le p\le1$ and $2pL\le1$, [`StabCode.localRisk_bounds`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/LeadingRisk.lean) gives

$$
 p^t L\ \le\ R(p)\ \le\ p^t L+\binom n{t+1}p^{t+1}.
$$

The upper bound alone holds without the smallness condition. Charge every subset of size $t+1$ one extra unit. In the lower direction, the scaled packing uses at most $2p^t L$ at every smaller set, so all its smaller-set constraints are satisfied. [`FinitePacking.layer_lower` and `FinitePacking.layer_upper`](../../../FTQCLean/FT/Counting/Peierls/LeadingMasks.lean) also handle inhomogeneous orders $b_A p^{|A|}$. Lean proves the right limit $R(p)/p^t\to L$ at zero for **fixed** code in `StabCode.tendsto_localRisk`. This estimate by itself gives no uniform threshold for growing families.

At true distance $d\ge1$, $t=\lceil d/2\rceil$, [`StabCode.leadingRisk_ge_choose`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/CriticalRegions.lean) gives the universal lower coefficient

$$
 L\ge \binom{2t-1}{t}.
$$

For a shortest odd support every larger half must receive price at least one. For an even support complementary halves share a unit price. The two binomial counts agree. Fractionally pack the logical supports of size $2t-1$ and $2t$, subject to unit total load at any size-$t$ subset. [`StabCode.leadingRisk_lower`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/CriticalRegions.lean) multiplies the binomial by the packed mass.

If all minimal logical supports of size at most $2t$ are covered by a collection of $m$ such logical supports with pairwise intersections smaller than $t$, then

$$
 L=m\binom{2t-1}{t}.
$$

For the upper bound, mark $2t-1$ sites in each support. If two size-at-most-$t$ fault sets together cover the support, one of them is entirely among the marked sites and has size $t$. Excluding these masks suffices. The exact formula is [`StabCode.leadingRisk_eq_count`](../../../FTQCLean/Stabilizer/Hilbert/Recovery/CriticalRegions.lean). Intersections at size $t$ invalidate naive addition, as the iceberg case illustrates.

## What is known and what remains open

Syndrome maximum likelihood is already optimal for a fixed Pauli law and maximally mixed source in [Fletcher, Shor and Win, Theorem 3](https://arxiv.org/pdf/0708.3658). Optimal recovery by semidefinite programming predates this [in their earlier paper](https://arxiv.org/abs/quant-ph/0606035). The [adversarial channel equilibrium preprint](https://doi.org/10.21203/rs.3.rs-10039013/v1) studies a bounded-Pauli minimax game. [Elimelech, Albert and Barg](https://arxiv.org/abs/2608.28962) treat universal approximate recovery for controlled error sets. [Morales-Hashemi, Smith and Cao](https://arxiv.org/abs/2610.03545) consider learning and decoding for temporally correlated experiments. A worst-case optimum over a specified uncertainty set differs from attaining each unknown channel's individual optimum, the question studied by [Cheng and Li](https://arxiv.org/abs/2612.34378).

The candidate contributions here are the simultaneous coherent profile guarantee, the exact rival-list packing with a common adverse law, the cut approximation and its low-rate obstruction, and the sharp layer formula for this fault model. No priority claim follows from the search. The LP can have exponentially many labels and constraints. Efficient separation, an explicit fault-tolerant circuit implementing the optimal recovery, sensitivity to model misspecification and sharp fixed-rate asymptotics remain separate problems. The fault distribution must be certified externally for a particular array. These results concern **one storage interval** and ideal decoding.
