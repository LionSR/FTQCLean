# Unfinished work on longer logical witnesses

**Archive only.** Codex (GPT-6) wrote these drafts during the research that led to [PR #305](https://github.com/LionSR/FTQCLean/pull/305) and earlier results. This directory preserves the unfinished argument and auxiliary work. It adds no compiled theorem. All three patches are unapplied.

## The missing estimate

Use the [hidden local-stochastic fault model and the conditional upper bound](../qldpc-repetition-products.md). The decoder has no fault flag. Every subset of sites $U$ is contained in the faulty set with probability at most $p^{|U|}$. The channel within that set may be arbitrary. Write $R(p)$ for the minimax half-diamond error of ideal recovery.

Take $m=d-1$ and odd $d=2t-1\ge5$. Start with two binary $m\times d$ matrices $H,K$, each with kernel spanned by the all-ones vector. For the proposed count, specialize both factors to the [four consecutive sites construction](../../../FTQCLean/Stabilizer/Hilbert/FourSiteChecks.lean), with cyclic data coordinates and $m$ check positions.

Let $N_j$ count distinct witness supports of size $j$ in the union of the two orientations. The intended family covers every uncorrectable region and has no member smaller than $d$. **The unproved target** for an absolute constant $C>0$ was

$$
 N_{d+2s}+2N_{d+2s+1}\le 2d(Cd)^s \qquad(s\ge0).
$$

If these hypotheses hold, [`StabCode.localRisk_le_of_excess`](../../../FTQCLean/Stabilizer/Hilbert/FiniteRisk.lean) gives

$$
 R(p)\le \frac{2d\binom dt p^t}{1-4Cdp},\qquad p\ge0,\quad 4Cdp<1.
$$

The code's known leading coefficient is $2d\binom dt$. The estimate above would control the cost of longer witnesses at rates of order $1/d$. The archived material does **not** prove this estimate or a finite-rate separation from weight-seven products.

## Recovered Lean files

[`longer-witnesses.patch`](longer-witnesses.patch) restores two files under `FTQCLean/Stabilizer/Hilbert/`. They were written against [the head of #305](https://github.com/LionSR/FTQCLean/commit/9a5c76e3e4f4fcb48e3efec4a3e6015e34699dd7). The patch does not register imports in the library entry point.

* **`RepetitionMinimalCycles.lean`** passed a single-file Lean check in the earlier isolated dependency snapshot. It introduces `HGP.RepBasis.Reduced` for a pair of binary blocks $A$ of size $d\times d$ and $B$ of size $m\times m$. The equations are $AK^\mathsf{T}=H^\mathsf{T}B$ and $\mathbf1^\mathsf{T}A\ne0$. Inclusion-minimality is imposed within one orientation. Contraction forces $\mathbf1^\mathsf{T}A=\mathbf1^\mathsf{T}$, so every data column has odd weight. The file reduces coverage to these minimal supports and the transposed supports for the exchanged factors. This snapshot was never integrated into the library.
* **`RepetitionCycleRows.lean`** failed its earlier Lean check. The diagnostics include the equality orientation at line 48, a matrix-product goal at line 65, row rewriting at lines 74 and 94, and an unknown empty-subset lemma at line 78. The intended fixed-support count `fiber_witnesses` is **unverified**. These diagnostics do not certify any of the later declarations.

## Counting sketch preserved from the working notes

The following steps record the proposed argument. They remain proof obligations, including the boundary cases and uniform constants.

1. **Separate the lines.** Write $b=|B|$, $e=|A|-d\ge0$ and $r=b+e$ for the excess weight. Here $|\cdot|$ counts occupied cells. With $B=0$, a minimal charged cycle should be a single full data row. At excess one, the proposed exclusion uses the absence of weight-two check rows. Recovering exactly the desired $s=0$ count requires treating both orientations.
2. **Fix the check block.** Each data row has prescribed $K$ syndrome, hence at most two choices differing by complementation. An untouched row would have zero syndrome. A nonzero such row would contain a full logical line, contrary to minimality when $B\ne0$. At most $4b$ data rows meet the used checks. Encoding their entries in one column should leave at most $2^{4b}$ choices of $A$ per $B$. A crude count of $m^{2b}$ choices of $B$ loses too many powers of $d$.
3. **Localize the active rows.** Join used rows of $B$ when their $H$ checks overlap. The proposed connectivity proof restricts the cycle to each connected part and argues that one part retains a nonzero contraction. This needs a proof that the restrictions respect the cycle equation. For the four-site checks, connected rows should lie within a cyclic interval of length $O(b)$ after choosing one of $d$ anchors.
4. **Charge isolated cells.** On the occupied cells $(i,j)$ of $B$, join distinct cells if their row checks overlap and their check-column indices differ by at most one. Consecutive windows give
   $H^\mathsf{T}(B_j+B_{j+1})=A_j+A_{j+4}$ for $0\le j\le m-2$, with subscripts denoting columns and data indices taken modulo $d$. If $h>0$ isolated cells in these two check columns contribute disjoint four-site checks without cancellation, then
   $4h\le 2+e_j+e_{j+4}$, where $e_j=|A_j|-1$. The planned sum uses $2h\le e_j+e_{j+4}$, coverage of each isolated cell and multiplicity at most two for each data-column excess. It would bound the number of isolated cells by $e$ and the number of connected components by $\lfloor r/2\rfloor$.
5. **Count roots and shapes.** Choose one root per component from $O(bd)$ possible cells and count the shapes by a bounded-degree connected-set estimate. With $c$ components, the working target was $(C_1bd)^c/c!\le C_2^b d^c$ for absolute constants. The intended bound including the row anchor was $d\,C_3^r d^{\lfloor r/2\rfloor}$. The missing work includes the encoding, summing over admissible values of $b,c$, incorporating the data rows, and deriving the paired count for every $s$. The [cluster-cover library](../../../FTQCLean/ForMathlib/Combinatorics/ConnectedSetCount.lean) was identified as relevant.

## Other recovered work

[`period-alternative.patch`](period-alternative.patch) is an earlier, **superseded** approach to coherent stabilizer error balls. Its historical base is [`19faceba`](https://github.com/LionSR/FTQCLean/commit/19facebad0319b87a81c0d20da66b642474ecc3c). It contains an alternative detector and centralizer-rank argument, including the attempted bound for test weight $2e+q$, $q>0$, under isotropy of the short normalizer at weight $2e+1$. The archived combination has no end-to-end validation. It overlaps files that have since changed and must be read against that older base. The later [disjoint-lift proof](../../../FTQCLean/Stabilizer/PeriodLift.lean) already gives the stronger logical-count bound at any test weight at least $2e$ without that isotropy condition.

[`exploratory-scripts.patch`](exploratory-scripts.patch) preserves four original source files under `scratch/qldpc-probes/`, with no binaries. `open_patch.py` explores open-square and rectangular bend matchings. `d5_check.py` investigates shared vertices in a distance-five example. `check_x_likelihood.cpp` groups low-weight bit flips by syndrome and logical bit for distances three through seven. `thermal_mix.py` samples mixed thermal weights on binary subspaces containing the all-ones word. The only surviving thermal outputs are the count lines `7 2825 121 877` and `8 29212 248 4140`, each followed by `done`. The columns give size, total subspaces, the restricted single-group count and the partition count. The trial and batch settings are unavailable. These logs do not establish an extremality statement. The scripts are exploratory and provide no additional Lean verification.

## Archive checks

Temporary Git indices recovered the two witness files and four scripts byte for byte on the #305 head and on the archive base [`93f75190`](https://github.com/LionSR/FTQCLean/commit/93f75190546acd004d69063b83523b3e23a9af24). The period patch has normalized whitespace in blank context and hunk headers. It produces the same Git tree as the original patch on its historical base. No Lean build or numerical experiment was run for this archive.
