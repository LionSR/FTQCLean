# Coverage of Breuckmann and Eberhardt, "Quantum low-density parity-check codes"

**Status.** Working ledger for the formalization of N. P. Breuckmann and J. N. Eberhardt,
*Quantum low-density parity-check codes*, PRX Quantum 2 (2021) 040101, arXiv:2103.06309.
Source version audited: the arXiv TeX source of **v2** (`https://arxiv.org/src/2103.06309v2`,
archive dated 26 October 2021), mirrored locally in `References/arXiv/2103.06309v2/`
(git-ignored); the text is `main.tex`, and "L" numbers below are its line numbers. The figure
sources `shorcodetannertikz.tex` and `shorcodesimplicialtikz.tex` were also read. Primary sources
were consulted only for the abstracts and bibliography entries named below.

Audit revision: `203bc03` (HEAD at the time of writing, 2026-12-08; the audit started at
`187416e`). Other work was being merged during the audit, so later revisions may have moved
declarations; names below were read at the revision stated.

Status values: **done** (Lean declaration and file named, statement read), **restricted**
(a narrower or differently phrased Lean statement exists; the restriction is named),
**open** (with the unit of work that covers it), **excluded** (reason given).

The paper is a review. Most of its quantitative content is quoted from other papers, and most
of those results rest on random constructions, Riemannian geometry or Ramanujan graphs and
complexes; these are excluded below as full theorems. The review's own mathematical content is
§2 (stabilizer and CSS codes, chain complexes, Tanner graphs, cellulations), the examples, and
the appendix (double complexes, tensor products, fiber bundle, lifted and balanced products).

## Section-by-section status

### §1 Introduction, notation, Table 1

| Item | Status | Library / reason |
|---|---|---|
| L85–88: surface codes, `k = 1`, `d ∝ √n` | **done** | `Stabilizer/ProductCodes/HGP.lean`: `surfaceCode`, `card_qubits_surfaceCode`, `numLogical_surfaceCode`, `distance_surfaceCode` (`[[(m+1)² + m², 1, m+1]]`). |
| L91–92: good (non-LDPC) quantum codes exist (Calderbank–Shor, Ashikhmin et al.) | **done** (stabilizer form) | `Stabilizer/Bounds/CodeCounting.lean`: `StabCode.exists_distGE_of_gilbertVarshamov_entropy` (quantum Gilbert–Varshamov, every length). A CSS-specific version is not needed by the review. |
| L109: random sparse classical codes are good with high probability | **excluded** | Probabilistic, quoted. The library reaches good LDPC codes explicitly: `Classical/LDPC/GoodExpanderCodes.lean`, `LinearCode.exists_good_tannerCode` (the expander graph is a hypothesis). |
| L112: surface and color codes have `k = O(1)`, `d = O(√n)` at best | **excluded** | Informal survey statement; the quantitative content is the Bravyi–Poulin–Terhal bound, §3.4 below. |
| L137–146: asymptotic notation | **excluded** | Notation. |
| Table 1 (L149–177) | — | Each row is treated in its section. Row "Lifted product codes" is misprinted (E3). |

### §2.1 Quantum codes

| Item | Status | Library / reason |
|---|---|---|
| L191–195: stabilizer code (abelian, `−I ∉ S`), `n − k` generators, logical operators, distance | **done** | `Stabilizer/Basic.lean`: `StabCode` (field `neg_one_notMem'`†), `StabCode.numLogical` (`card − rank`); `Stabilizer/Distance.lean`: `StabCode.DistGE`, `StabCode.distance`. |
| L197: subsystem codes, gauge qubits | **done** | `Stabilizer/CodeFamilies/Subsystem.lean`: `SubsystemCode`, `numGauge`, `numLogical`, `dressedDistance`, `bareDistance`. |
| L200–206: CSS code from `C_X ⊂ C_Z^⊥`; eq. (1) `H_Z H_Xᵀ = 0` | **done** | `Stabilizer/CSS.lean`: `CSSCode`, `CSSCode.ofCheck` (hypothesis `HX * HZᵀ = 0`); the equivalence is `LinearCode.ofGenerator_le_ofCheck_iff` (`Classical/Linear.lean`). |
| L208: every `[[n, k, d]]` stabilizer code maps to a `[[4n, 2k, 2d]]` CSS code (Bravyi–Terhal–Leemhuis) | **done** | `Stabilizer/CodeFamilies/MajoranaCSS.lean`: `MajoranaCSS.css`, `card_qubits`, `numLogical_css`, `distance_css`, `parameters` (no hypotheses on the code). |
| L215–219: LDPC families (bounded row and column weights) | **done** | `Stabilizer/ProductCodes/HGP.lean`: `Matrix.RowWeightLe`, `Matrix.ColWeightLe`; for families, `GoodLDPCFamily` (`FT/ConstantOverhead/Protocol/Theorem.lean`, fields `hrow`, `hcol`). LDPC codes defined by commuting projectors (L218) are only mentioned; excluded. |
| L221–226: "good" means `k, d ∈ Θ(n)`; two random sparse matrices violate eq. (1); history | **excluded** | Heuristic and historical. |

### §2.2 Perspectives on CSS codes

| Item | Status | Library / reason |
|---|---|---|
| L235–245: chain complexes, cycles, boundaries, homology, cohomology | **done** | `Stabilizer/ProductCodes/Homological/ChainComplexGeneral.lean`: `F2ChainComplex`, `cycles`, `boundaries`, `Homology`, `cocycles`, `coboundaries`, `Cohomology`; `Stabilizer/ProductCodes/Homological.lean`: `BasedComplex`, `betti`. |
| L248: a classical code is a complex of length two | **done** | `BasedComplex.ofMatrix`; `F2Complex` one-step case and `cokerEquivOfCheckTranspose` (`Stabilizer/ProductCodes/Homological/ChainComplex.lean`). |
| L248–254: CSS code of `C₂ → C₁ → C₀` with `∂₂ = H_Zᵀ`, `∂₁ = H_X`; `H₁ ≅` logical `Z`, `H¹ ≅` logical `X`; `k = dim H₁ = dim H¹` | **done** | `Stabilizer/ProductCodes/Homological/ChainComplex.lean`: `F2Complex.toCSS`, `homologyEquivLogicalZ`, `cohomologyEquivLogicalX`, `finrank_homology`, `finrank_cohomology`; any length: `F2ChainComplex.toCSS`, `F2ChainComplex.finrank_homology`, `F2ChainComplex.finrank_cohomology`; `BasedComplex.numLogical_css_eq_betti`. |
| L255–256: `d_Z`, `d_X` are the least weights of nontrivial homology and cohomology classes | **done** | Definitional: `CSSCode.zDistance` is the infimum over `C_X^⊥ \ C_Z` (`Stabilizer/CSS.lean`), and for `toCSS`, `C_X^⊥ = ker ∂₁` (`LinearCode.dual_ofGenerator`, `Classical/Dual.lean`) and `C_Z = im ∂₂` (`toCSS_C_Z`). |
| L257: any two consecutive boundary maps give a CSS code | **done** | `BasedComplex.css`, `F2ChainComplex.toCSS`. |
| L263–265: Tanner graph of a classical code | **done** | `Stabilizer/ProductCodes/HGP/TannerGraph.lean`: `tannerGraph`. |
| L273–282: three-layer Tanner graph of a CSS code; eq. (1) holds iff every `X`-check and `Z`-check share an even number of qubits | **done** | `Stabilizer/ProductCodes/HGP/Parameters.lean`: `mul_transpose_apply_eq_card_inter`, `mul_transpose_eq_zero_iff_even_tannerGraph`. |
| Fig. 2, Fig. 3 (Tanner graphs of the `[7,4,3]` Hamming and the Shor code) | **excluded** | Figures. |
| L286–288: toric code from the square tessellation of the torus | **done** | `toricCode`, `card_qubits_toricCode`, `numLogical_toricCode`, `distance_toricCode` (`Stabilizer/ProductCodes/HGP.lean`, `[[2L², 2, L]]`); `CombinatorialMap.torus1` (`Codes/Quantum/Surface/ClosedCodes.lean`). |
| L290–295, Fig. 4: Shor's `[[9,1,3]]` code from a cellulation of the real projective plane (3 vertices, 9 edges, 7 faces) | **done** | `Codes/Quantum/Surface/ShorProjectivePlane.lean`: `card_cells`, `eulerChar`, `card_faces_weight_two`, `code_eq_shor`, `numLogical_code`, `distance_code`. The printed face count is wrong (E1). The analogous hemicube cellulation of `ℝP²` is `SurfaceCode.Hemicube` (`numLogical_code = 1`). |
| L298–304: codes from cellulations of `D`-manifolds; the cellular chain complex | **restricted** | Closed orientable surfaces: `CombinatorialMap.code`, `CombinatorialMap.complex` (`Codes/Quantum/Surface/ClosedCodes.lean`); surfaces with boundary: `BoundedSurface.Cellulation.code` (`Codes/Quantum/Surface/BoundedCodes.lean`); any cell complex given by its boundary matrices: `BasedComplex.css`. Manifolds as such are not formalized. Missing, exactly: a notion of cellulation of a topological `D`-manifold whose cellular chain complex is a `BasedComplex` (CW structures are not in Mathlib); every combinatorial statement of the review is covered by the based complexes. |
| L307–309: distance and the `i`-systole | **restricted** | Combinatorial systole on surfaces: `CombinatorialMap.distance_eq_min_systole`, `Cellulation.distance_eq`. Riemannian systoles: excluded. Missing, exactly: the comparison of the combinatorial `i`-systole of a cellulation with the Riemannian `i`-systole of the manifold (bounded geometry), which needs Riemannian manifolds and their homology, not in Mathlib. |

### §3 Geometrical constructions

| Item | Status | Library / reason |
|---|---|---|
| L329–332: Gauss–Bonnet–Chern gives `dim H_i` linear in volume | **excluded** | Riemannian geometry. Its combinatorial form on surfaces, `k = 2 − χ`, is done: `CombinatorialMap.natCast_numLogical`, `numLogical_eq_two_mul_genus`; non-orientable example `SurfaceCode.Hemicube.numLogical_code`. |
| L334–336: toric code has two minimal logical classes; the 4D toric code has six (2-tori) |
    **done** | Counts: `numLogical_toricCode` (= 2), `BasedComplex.numLogical_toric4D_css` (= 6),
    `betti_toricComplex` (`D.choose k`). Distance: `Stabilizer/ProductCodes/Homological/KunnethSystole.lean` proves once,
    for any tensor product of based complexes, the systole lower bound by slant products against
    disjoint cohomologous representatives (`BasedComplex.sysGE_tensor`,
    dually `cosysGE_tensor`) and the upper bound by cross products (`HasSysLE.tensor`,
    `HasCosysLE.tensor`), with the identification of `X`- and `Z`-distances of `css i`
    (`le_zDistance_css`, `zDistance_css_le`, `le_xDistance_css`,
    `xDistance_css_le`). `Stabilizer/ProductCodes/Homological/ToricDistance.lean` instantiates it for the `D`-torus:
    `zDistance_toricComplex_css` (`L^(i+1)`), `xDistance_toricComplex_css` (`L^(D-(i+1))`),
    `distance_toricComplex_css`, and for `D = 4`, `i = 1`: `card_qubits_toric4D` (`6L⁴`),
    `distance_toric4D_css` (`L²`), `toric4D_css_parameters` (`[[6L⁴, 6, L²]]`), all for `2 ≤ L`. |
| L343: for a regular `{r, s}` cellulation, `k = (1 − 2/r − 2/s) n + 2` | **done** | `Codes/Quantum/Surface/RegularCodes.lean`: `CombinatorialMap.numLogical_eq_of_isRegular` (connected orientable maps), `SurfaceCode.mul_numLogical_of_regular` (cellulations without loops). `Codes/Quantum/Surface/RegularLoops.lean`: `SurfaceCode.mul_numLogical_of_regular_incidence` for cellulations given by natural-number incidence multiplicities (a loop counts twice at its vertex, an edge twice on a face), orientable or not, with `rs · k = (rs − 2r − 2s) n + 2rs`; connectedness of the surface enters as the hypothesis that the only vectors annihilated by the boundary maps are `0` and `1`. `Codes/Quantum/Surface/RegularConnected.lean` derives that hypothesis from connectivity of the 1-skeleton and of the dual graph (`SurfaceCode.incidenceGraph`, `SurfaceCode.vecMul_eq_zero_iff_of_connected`: column sums `2` and a connected incidence graph give `a N = 0 ↔ a = 0 ∨ a = 1`), and states the count with those graph hypotheses: `SurfaceCode.mul_numLogical_of_regular_incidence_of_connected`. Instances on the projective plane: `SurfaceCode.RP2Loop` (one vertex, one loop, one face; `numLogical_code = 1`, `distance_code = 1`) and `SurfaceCode.HemiCube` (`{4, 3}`, `[[6, 1, 2]]`: `numLogical_code`, `xDistance_code = 2`, `zDistance_code = 3`, `distance_code`). "s polygons meeting at each edge" is a slip (E2). |
| L344: check weights `r` (`Z`) and `s` (`X`) | **done** | `CombinatorialMap.hammingNorm_faceCheck_of_isRegular`, `hammingNorm_starCheck_of_isRegular` (`Codes/Quantum/Surface/RegularCodes.lean`). |
| L345: hyperbolic surface codes with check weights 4 and 5 exist | **done** | `Codes/Quantum/Surface/KleinQuartic.lean`: `SurfaceCode.BringSurface.map` (a connected `{5,4}` map on `120` darts, the regular action of `S₅`), `map_isRegular`, `card_edge` (`n = 60`), `numLogical_code` (`k = 8`), `hammingNorm_faceCheck` (`Z`-checks of weight 5), `hammingNorm_starCheck` (`X`-checks of weight 4); `Codes/Quantum/Surface/HyperbolicDistance.lean`: `BringSurface.zDistance_code` (`d_Z = 6`), `xDistance_code` (`d_X = 4`), `distance_code` (`[[60, 8, 4]]`), lower bounds by the potential certificate `CombinatorialMap.le_zDistance_of_dartPotential` (`Codes/Quantum/Surface/Systole.lean`, BE-13). |
| L350–357: logarithmic distance, threshold for minimum-weight decoding (Kovalev–Pryadko), decoders, numerics, schedules, weight-3 subsystem version, hyperbolic color codes | **excluded** | Quoted; geometric, probabilistic or numerical. |
| Fig. 5: Klein quartic code, `n = 84`, `k = 6`, `d_X = 4`, `d_Z = 8` | **done** | `Codes/Quantum/Surface/KleinQuartic.lean`: `SurfaceCode.KleinQuartic.map` (a connected `{7,3}` map on `168` darts, the regular action of `PSL(2, 7)`), `map_connected`, `map_isRegular`, `card_edge` (`n = 84`), `numLogical_code` (`k = 6`); `Codes/Quantum/Surface/HyperbolicDistance.lean`: `KleinQuartic.zDistance_code` (`d_Z = 8`), `xDistance_code` (`d_X = 4`), `distance_code` (`d = 4`); upper bounds from a cycle and a dual cycle meeting once, lower bounds from cocycles detecting homology and local potentials checked by kernel decision (BE-13). |
| L375–386: 4D hyperbolic codes (Guth–Lubotzky `α > 0.1`, `α < 0.3` arithmetic; Hastings decoder; Londe–Leverrier `R ≥ 17/360`; Breuckmann–Londe `R ≥ 13/72`) | **excluded** | Hyperbolic 4-manifolds; quoted. |
| §3.2 L390–411: Freedman–Meyer–Luo `[[n, 2, Ω(log^{1/4} n · √n)]]` | **excluded** | Riemannian geometry and surgery; quoted. |
| §3.3 L428–438: Haah's cubic code, `k` depends on `L`, `Ω(n^{1/3}) ≤ d ≤ O(n^{2/3})`; self-correction | **excluded** | Quoted; the distance is an open problem in the review. |
| L449: Fetaya, `d² ≤ O(n)` for surface codes | **restricted** | `Codes/Quantum/Surface/Tradeoff.lean` (unit BE-19), connected closed orientable surfaces given by combinatorial maps: `CombinatorialMap.sq_le_of_systolicProductLe` (`d² ≤ c n` for every `d` at most the distance), from the combinatorial Loewner inequality `sys(G) · sys(G*) ≤ c n` taken as the hypothesis `CombinatorialMap.SystolicProductLe c`; the systoles are the two distances (`zDistance_eq_systole`, `xDistance_eq_systole_dual`). The systolic inequality itself is not proved (**Scope restriction**). Missing, exactly: `∃ c, ∀ M : CombinatorialMap, M.connected → M.genus ≥ 1 → M.SystolicProductLe c`, whose known proofs use that balls of radius below `sys/2` in a surface graph are planar discs; the library has no planarity of balls. |
| L450: Delfosse, `k d² ≤ O(log²(k) n)` for surface codes | **restricted** | `Codes/Quantum/Surface/Tradeoff.lean` (unit BE-19): `CombinatorialMap.numLogical_mul_sq_le_of_gromovSystolicLe` (`k d² ≤ 2c (log k)² n` for a connected map, `c ≥ 0`), from the combinatorial Gromov inequality `g · sys(G) · sys(G*) ≤ c (log g)² n` taken as the hypothesis `CombinatorialMap.GromovSystolicLe c`, with `k = 2g`. The systolic inequality itself is not proved (**Scope restriction**). Missing, exactly: `∃ c, ∀ M, M.connected → M.GromovSystolicLe c`, proved in the source by the exponential growth of balls of radius below `sys/2` (again the planarity of such balls). |
| L452: Bravyi–Poulin–Terhal, `k d^{2/(D−1)} ≤ O(n)` on a `D`-dimensional lattice | **done** | Every `D ≥ 2`, stabilizer codes on `[L]^D` with open boundary and generators of extent less than `w` in each coordinate: `StabCode.numLogical_pow_mul_sq_le` (`k^{D−1} d² ≤ (2Dw)² (324 D² w² L^D)^{D−1}`, i.e. `k d^{2/(D−1)} ≤ c_D(w) n`), `Stabilizer/TopologicalCodes/BPT/LatticeDTradeoff.lean`; `D = 2` with a better constant: `StabCode.numLogical_mul_sq_le` (`k d² ≤ 5184 w⁴ n`, `Stabilizer/TopologicalCodes/BPT/Lattice.lean`); the distance bound `StabCode.le_mul_pow_of_isLocal` (`d ≤ w L^{D−1}`, `Stabilizer/TopologicalCodes/BPT/LatticeD.lean`). |
| L453, L455: hyperbolic codes violate the bound in `D = 2`; Devakul–Williamson | **excluded** | Remark following from L343 and L350; conjecture. |

### §4 Product constructions

| Item | Status | Library / reason |
|---|---|---|
| L478–487: history of product constructions | **excluded** | Historical. |
| L497–499: tensor product of chain complexes | **done** | `BasedComplex.tensor` (`Stabilizer/ProductCodes/Homological.lean`). |
| L502: hypergraph product of `[n_i, k_i, d_i]` codes with `r_i` independent checks is `[[n₁n₂ + r₁r₂, k₁k₂, min{d₁, d₂}]]` | **done** (in pieces) | `CSSCode.hgp` (qubits `(n₁ × n₂) ⊕ (r₁ × r₂)`), `CSSCode.numLogical_hgp` (`k₁k₂ + k₁ᵀk₂ᵀ`), `CSSCode.ofCheck_transpose_eq_bot` (independent rows give `kᵢᵀ = 0`, `Stabilizer/Expander/QuantumExpander.lean`), `CSSCode.min_minDist_le_distance_hgp`, upper bounds `CSSCode.xDistance_hgp_le_right`, `CSSCode.zDistance_hgp_le_left` (need `kᵢ ≥ 1`). Packaged only for `H₁ = H₂`: `CSSCode.hgp_self_of_linearIndependent`. Packaging for two codes: `CSSCode.hgp_parameters`, `CSSCode.distance_hgp_of_linearIndependent` (`Stabilizer/ProductCodes/HGP/Parameters.lean`). The equality `d = min{d₁, d₂}` needs `k₁, k₂ ≥ 1` (E4). |
| L503: hypergraph products of LDPC codes: constant rate, `d ∈ Θ(√n)` | **done** (graph as hypothesis) | `CSSCode.exists_hgp_tannerCode` (`Stabilizer/Expander/QuantumExpander.lean`): `n² + (n−k)²` qubits, `k²` logical qubits, distance linear in `n`, bounded weights, for the Tanner code of any regular spectral expander. Existence of Ramanujan graphs is quoted. |
| L504: quantum expander codes (Leverrier–Tillich–Zémor; Fawzi–Grospellier–Leverrier) | **done** | Construction and a decoder from the classical bit-flip decoder: `CSSCode.exists_hgp_tannerCode_bitFlipCorrection` (`Stabilizer/Expander/QuantumExpanderDecoder.lean`). Small-set-flip decoder against adversarial errors: `CSSCode.add_ssfDecoder_hgp` (`Z`-errors), `CSSCode.add_ssfDecoderX_hgp` (`X`-errors), `CSSCode.add_ssfDecoder_hgp_both` (unit BE-17). Against random noise with a perfect syndrome (unit BE-17): the connected-set count `SimpleGraph.card_connectedFinset_mem_le` (`≤ (eD)^(m−1)` sets of size `m` through a vertex, `ForMathlib/Combinatorics/Walks/ConnectedSetCount.lean`); the cluster theorem `SmallSetFlip.add_decoder_mem_of_sparse` (`Stabilizer/Expander/SmallSetFlip/Clusters.lean`: the decoder corrects every error supported in a fault set `Φ` containing no connected set `C` of at least `d` qubits with `\|C\| ≤ (1 + MΔ)\|C ∩ Φ\|`, `d` one more than the adversarial radius; no hypothesis beyond the adversarial ones); the threshold theorems `SmallSetFlip.sum_decoder_fail_le` and `CSSCode.sum_ssfDecoder_hgp_fail_le` (`Stabilizer/Expander/SmallSetFlip/Stochastic.lean`: under local stochastic noise of rate `p` with `2eD p^{1/k} < 1`, `k = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`, `D` the degree of the qubit adjacency graph, the probability that the residual `Z`-error is not a stabilizer is at most `n/(eD) · (2eD p^{1/k})^{min(m₁,m₂)+1}/(1 − 2eD p^{1/k})`). The constants are those of the cluster argument, not FGL's (**Scope restriction**, BE-17). Syndrome noise is row L724. |
| L505: Kovalev–Pryadko improvements; Zeng–Pryadko higher-dimensional products | **excluded** | Cited only. Iterated products are `BasedComplex.tensor` (`toricComplex`). |
| L507–508: the hypergraph product is the tensor product of the two complexes (Bravyi–Hastings, Audoux–Couvreur) | **done** | `tensor_twoTerm_css_C_X`, `tensor_twoTerm_css_C_Z`, `tensor_twoTerm_css_numLogical`, `tensor_twoTerm_css_distance` (`Homological.lean`); `F2Complex.toCSS_product` (`ChainComplex.lean`). |
| L510: distance balancing (Hastings; Evra–Kaufman–Zémor), `[[nm + r_X r, kl, d_X, d_Z d]]` | **done** (corrected, E5) | `Stabilizer/ProductCodes/Homological/DistanceBalancing.lean`: `DistanceBalancing.code` (CSS code at degree 1 of `C ⊗ A`, `A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`), `card_qubits` (`nm + r_X r`); `numLogical_code_eq_tensor` (the code is the CSS code of `C ⊗ A`), `numLogical_code` (`k' = kl + (r_X − rank H_X)(r − rank H)`), `numLogical_code_of_rank` (`k' = kl` for independent classical checks); `xDistGE_code`, `le_xDistance_code` (`d_X' ≥ d_X d` for independent classical checks, EKZ Thm `thm:product`); `zDistGE_code`, `zDistance_code_le`, `zDistance_code` (`d_Z' = d_Z` for independent checks and `l ≥ 1`); weights `rowWeightLe_checkX`, `rowWeightLe_checkZ`, `colWeightLe_checkX`, `colWeightLe_checkZ` (sums of the weights of `C` and `H`). The orientation is corrected (E5). |
| L512–514: Ramanujan complexes, `d_X ∈ Θ(log n)`, `d_Z ∈ Θ(n)`; EKZ codes with `d ≈ √n log n` | **excluded** | Ramanujan complexes; quoted. "`O`" should be "`Ω`" (E6). |
| L516: Kaufman–Tessler, `d ≈ √n logᵐ n` | **excluded** | Quoted (E6). |
| L523–526, App. L1018–1029: fiber bundle codes (twisted boundary maps) | **done** | `Stabilizer/ProductCodes/BalancedProduct/FiberBundle.lean`: `FiberBundle.Twist`† (chain maps of the fibre), `d0`, `d1`, `complex`, `d0_mul_d1` (`∂² = 0`), `css_trivialTwist` (trivial twist = `CSSCode.hgp`). Printed boundary map corrected (E10). |
| L528: twisted toric code | **done** | `Codes/Quantum/TwistedToricBundle.lean`: `TwistedToricBundle.complex` (bundle over the 2-cycle with fibre the 3-cycle, one twist by the cyclic shift), `code_eq_reindex` (equal to `TwistedToric.code` up to relabelling qubits), `numLogical_code` (= 2), `distance_code` (= 3). |
| L541–542: Hastings–Haah–O'Donnell `k ∈ Θ(n^{3/5}/polylog n)`, `d ∈ Ω(n^{3/5}/polylog n)` | **excluded** | Random base code and random twists. Only the construction and the dimension statement (BE-9) are proposed; the distance proof is probabilistic and large. |
| L550–554, App. L1042–1052: lifted product from block matrices with commuting blocks; it is a CSS code | **done** | `Stabilizer/GroupAlgebra/PermLift.lean`: `lpHX`, `lpHZ`, `lpHX_mul_lpHZ_transpose` (blocks of `A` commute with blocks of `B`), `CSSCode.liftedProduct`; over a group algebra, `CSSCode.groupLiftedProduct`; hypergraph product at trivial lift: `lpHX_unit_eq_submatrix_hgpHX`, `CSSCode.numLogical_liftedProduct_unit`. The library follows Panteleev–Kalachev; the review's formulas and "collapse" description are wrong (E7, E8). |
| L555: the lifted product has `ℓ` times fewer physical qubits than the hypergraph product | **done** | `card_liftedProduct` (`(\|nA\|\|mB\| + \|mA\|\|nB\|)·\|G\|`, against `ℓ²` times the same for the hypergraph product of the expanded matrices). The appendix's extension of the claim to logical qubits is false (E9). |
| L557–558, App. L1066–1067: Panteleev–Kalachev codes: cyclic `ℓ`-lift of an `s`-regular graph with a local code, lifted with `1 + x` | **restricted** | `Stabilizer/Expander/LiftedExpander.lean` (unit BE-15), for any finite group `G` generated by `s` (cyclic `ℤ_ℓ` included) and any voltage graph: `LiftedExpander.tannerLift` (the Tanner check matrix of the lift over `F₂[G]`), `pkCode` (lifted product with `1 + s`), `card_qubits_pkCode`, the exact count `numLogical_pkCode_eq` (`k = dim ker T + dim ker Tᵀ`, `T` the Tanner matrix of the base graph; generally `CSSCode.numLogical_groupLiftedProduct_onePlus`), `card_sub_le_numLogical_pkCode`, the weights `rowWeightLe_pkCode_X`, `rowWeightLe_pkCode_Z`, `colWeightLe_pkCode_X`, `colWeightLe_pkCode_Z`. Distance, upper half of PK's `d = Θ(ℓ)` (`Stabilizer/Expander/LiftedExpander/Distance.lean`): `CSSCode.xDistance_groupLiftedProduct_onePlus_le` (`d_X ≤ \|G\|` if `ker A(1) ≠ 0`), `CSSCode.zDistance_groupLiftedProduct_onePlus_le` (`d_Z ≤ \|G\|` if `ker A(1)ᵀ ≠ 0`), `CSSCode.distance_groupLiftedProduct_onePlus_le` (`d ≤ \|G\|` if `k ≥ 1`), `LiftedExpander.pkCode_distance_le` (base Tanner code nonzero). Distance, lower half (`Stabilizer/Expander/LiftedExpander/LowerBound.lean`): PK Proposition 2, part 1, `CSSCode.le_distance_groupLiftedProduct_onePlus` (`d ≥ ⌈γℓ⌉`, `γ = min(α/2, αβ/4, α min(β,1)/(4w))`, if `s` generates `G`, the block matrix `B(A)` is `w`-limited and `B(A)`, `B(A)ᵀ` are `(α, β)`-expanding, `α, β > 0`), with the one-sided `CSSCode.le_zDistance_groupLiftedProduct_onePlus` and `CSSCode.le_xDistance_groupLiftedProduct_onePlus` (these need `α ≤ 1`). Parts 2–3 (`Stabilizer/Expander/LiftedExpander/FullRank.lean`): `CSSCode.pk_prop2_part2` (`d_Z ≥ ⌈γℓn⌉` if `ker A(1)ᵀ = 0`) and `CSSCode.pk_prop2_part3` (`d_X ≥ ⌈γℓm⌉` if `ker A(1) = 0`), with PK's hypotheses as printed; sharper forms `CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose`, `CSSCode.le_xDistance_groupLiftedProduct_onePlus_of_ker` (constant `min(α/2, αβ/4)`, only `β > 0`, one-sided expansion and the kernel condition; no `α ≤ 1`). Missing: the random existence of `w`-limited `A` with `B(A)`, `B(A)ᵀ` expanding (PK Prop. 1, Thm. 1: random lifts of a random local code, a probabilistic argument not in the library) (**Scope restriction**). Exact absent ingredient: a first-moment count over the `ℓ^{\|E\|}` voltage assignments `σ` (or over random column-regular binary matrices) showing that the number of `σ` for which some `x` with `\|x\| ≤ α ℓ n` has `\|B(A_σ) x\| < β \|x\|` is less than the total; not attempted for lifts (the binomial tail estimates over the shifts are not in the library in the required form). The count itself for random column-regular binary matrices (`Stabilizer/Expander/LiftedExpander/Random.lean`): `LiftedExpanderBound.two_mul_card_nbhd_le` (unique neighbours, `2\|N(S)\| ≤ \|Hx\| + w\|S\|`) and `LiftedExpanderBound.exists_isExpanding_of_sum_lt` (if `Σ_{s=1}^{⌊αn⌋} C(n,s) C(m,k_s) C(k_s,w)^s C(m,w)^{n−s} < C(m,w)^n`, `k_s = min(⌊(w+β)s/2⌋, m)`, some matrix with `w` ones per column is `(α, β)`-expanding); not covered: the lifted model `B(A_σ)`, the transpose, and the asymptotic estimate of the sum. Over a Cayley base graph with a spectral bound the expansion is now proved (`Stabilizer/ProductCodes/BalancedProduct/Expansion.lean`, row L584–585). "adjacency matrix of the cycle graph" should be its incidence matrix (E19, **Local fix**). |
| L561–563: Panteleev–Kalachev parameters | **excluded** (full) | Random graph, cover and local code. Construction and parameters under an expansion hypothesis: unit BE-15. Printed parameters wrong (E3). |
| App. L1064: lifted product as tensor product over `R` | **done** | `Stabilizer/ProductCodes/BalancedProduct/Lifted.lean`: `BalancedLifted.balancedProduct_d_zero`, `balancedProduct_d_one`, `balancedProductCSS_eq_groupLiftedProduct` (the balanced product over `G` of the expanded matrices is `CSSCode.groupLiftedProduct` up to relabelling), `numLogical_balancedProductCSS`, `distance_balancedProductCSS`; collapse `u ⊗ v ↦ uv` (`collapse_eq_iff`, E7). |
| L573–574: quotient of a classical code by a group acting on bits and checks | **done** | `Stabilizer/ProductCodes/BalancedProduct.lean`: `BasedComplex.IsAction`, `BasedComplex.IsAction.quotient` (cells the orbits, `quotient_d_mk`, `proj_mul_d`, `quotientD_sq`), `card_cell_eq_card_orbit_mul` (free actions), `BasedComplex.IsAction.ofMatrix` (the classical code). |
| L575–576, App. L1076–1078: balanced product `C ⊗_H D` of codes and of complexes | **done** | `BasedComplex.IsAction.tensor` (diagonal action), `BasedComplex.IsAction.balancedProduct`, `balancedProductCSS` (`Stabilizer/ProductCodes/BalancedProduct.lean`). |
| L578–580, Fig. 6: balanced product of the 3- and 6-cycles over `ℤ₃` is a `[[12, 2, 3]]` twisted toric code | **done** | `Codes/Quantum/TwistedToric.lean`: `TwistedToric.code` (lifted product), `card_qubits`, `numLogical`, `distance`, comparison `twistedToric_vs_hgpCycles` (E9); identification with the balanced product: `TwistedToric.balancedProductCSS_eq_code`, `numLogical_balancedProductCSS`, `distance_balancedProductCSS` (`Stabilizer/ProductCodes/BalancedProduct/Lifted.lean`). Checked by machine during the audit: the lifted product over `F₂[ℤ₃]` of `A = (1 + x)` and `B = [[1, x], [1, 1]]` (Panteleev–Kalachev form) has `n = 12`, `k = 2`, `d_X = d_Z = 3`. |
| Fig. 6 caption: the same code is a fiber bundle code and a lifted product of the two boundary maps | **done** | Lifted product and balanced product: `TwistedToric.balancedProductCSS_eq_code` (BE-8). Fibre bundle over the 2-cycle with fibre the 3-cycle: `TwistedToricBundle.code_eq_reindex` (`Codes/Quantum/TwistedToricBundle.lean`, BE-9). |
| L584–585: Breuckmann–Eberhardt codes, `k ∈ Θ(n^{4/5})`, `d ∈ Ω(n^{3/5})`, explicit | **restricted** | `Stabilizer/ProductCodes/BalancedProduct/Codes.lean` (unit BE-16), for any finite group `G`, generators `t : J → G` and a subgroup `H` generated by `s`: the quotient voltage graph of the Cayley graph (`quotEdge`, `quotVoltage`, `liftA_tannerLift_quot`), `beCode` with `beCode_eq_balancedProduct` (it is the balanced product over `H` with the cyclic repetition code), `card_qubits_beCode` (`n = (\|J\| + r)\|G\|`), `card_sub_mul_card_le_numLogical_beCode` and `numLogical_beCode_mul_card_le` (`k ∈ Θ(n/\|H\|)`), `rowWeightLe_beCode_X`, `rowWeightLe_beCode_Z`. Distance in conditional form (`Stabilizer/ProductCodes/BalancedProduct/Distance.lean`): `BalancedProductCodes.le_distance_beCode` gives `⌈min(α/2, αβ/4, α min(β,1)/(4w)) \|H\|⌉ ≤ d` when the Tanner matrix `T` of the Cayley multigraph has row and column weights at most `w` and `T` and `Tᵀ` are `(α, β)`-small-set expanding (`LiftedExpanderBound.IsExpanding`), via `blockMatrix_tannerLift_quot` (the lifted voltage matrix is `T` reindexed along `cosetProdEquiv`) and `IsExpanding.submatrix_equiv`; the bound is in `\|H\|`, the size of the lift, not `\|G\|`. Expander mixing for regular multigraphs given by a symmetric real matrix with a spectral bound on the complement of the constants (`ForMathlib/Combinatorics/Graphs/ExpanderMixingMatrix.lean`: `Matrix.IsSpectralBound`, `IsSpectralBound.sum_within_le_sharp`, `IsSpectralBound.le_sum_boundary`), with the Cayley multigraph `Matrix.cayleyAdj` (`cayleyAdj_transpose`, `cayleyAdj_mulVec_one`: `2\|J\|`-regular) and the simple-graph statement recovered (`SimpleGraph.IsSpectralExpander.isSpectralBound`†, `card_adj_within_le_sharp_of_matrix`†). Distance from a spectral bound (`Stabilizer/ProductCodes/BalancedProduct/Expansion.lean`): the Sipser–Spielman argument over the half-edges of the Cayley multigraph gives `isExpanding_tannerMatrix_cayley` (`T` is `(α, (d − λ − αΔ²/d)/d²)`-expanding when `cayleyAdj t` has spectral bound `λ ≥ 0` and the local code `ker h` has distance `d ≥ 1`, `Δ = 2\|J\|`) and `isExpanding_tannerMatrix_cayley_transpose` (`Tᵀ` is `(α, (d' − λ − αΔr)/r)`-expanding when `hᵀ z` has weight `≥ d'` for `z ≠ 0`), with the weights `rowWeightLe_tannerMatrix` (`2\|J\|`) and `colWeightLe_tannerMatrix_cayley` (`2r`); combined, `le_distance_beCode_of_isSpectralBound` (`d ≥ ⌈γ\|H\|⌉` with explicit `γ(α, β, w)` when `λ + αΔ²/d < d`, `λ + αΔr < d'`, `r ≥ 1`) and `le_distance_beCode_of_isSpectralBound'` (`α = cayleyTannerAlpha Δ λ d d' r`, so `γ > 0` depends only on `Δ, λ, d, d', r` whenever `λ < min(d, d')`). The exponents (`Stabilizer/ProductCodes/BalancedProduct/Parameters.lean`), following arXiv:2012.09271v3 (Thm. `thm:distho`, Cors. `cor:distanceboundssybsystemcode`, `cor:explicitfamily`): the bound `d ≥ γ\|H\|` alone cannot give them (the code itself has `d ≤ \|H\|` and `k ∈ Θ(n/\|H\|)`, so `kd = O(n)`); the source distance-balances. `le_hammingNorm_of_horizontal` (PK case 1 as printed: a `Z`-logical with nonzero horizontal part has weight `≥ min(α/2, αβ/4)\|J\|\|G\|`); `le_zDistance_beCode_of_ker` (`d_Z ≥ ⌈min(α/2, αβ/4)\|J\|\|G\|⌉` when the quotient Tanner code has independent checks, `ker T(X/H)ᵀ = 0`, so no vertical classes); `beComplex`, `beBalanced` (EKZ distance balancing with a classical code `ker H_c`), `numLogical_beBalanced`, `le_xDistance_beBalanced` (`⌈γ\|H\|⌉ d_c`), `le_zDistance_beBalanced`, `parameters_beBalanced` (`N`, `K`, `D` explicitly) and `scaling_beBalanced` (with `\|G\| ≍ \|H\|³`, classical length `≍ \|H\|²`, rate and relative distance bounded below: `K⁵ ≳ N⁴`, `K⁵ ≲ N⁴`, `D⁵ ≳ N³` as polynomial inequalities with explicit constants), so `K ∈ Θ(N^{4/5})`, `D ∈ Ω(N^{3/5})` for the distance-balanced code, which the review does not distinguish from the balanced product code. Without the hypothesis on the quotient checks, for the source's subsystem code (`Stabilizer/ProductCodes/BalancedProduct/Subsystem.lean`, Cor. `cor:distanceboundssybsystemcode`): `CSSCode.HorizontalSplit` (abstract horizontal split; `subsystem`, `stabX_eq`, `numLogical_add`, `dressedDistGE`), `liftedSplit` and `numLogical_liftedSplit` (for `\|G\|` odd the vertical classes are gauge qubits and `K = dim ker A(1)`), `beSubsystem`, `parameters_beSubsystem` (`K = dim ker T(X/H)`, `(\|J\| − r)\|G\| ≤ K\|H\| ≤ (\|J\| + r)\|G\|`, dressed distance `≥ min(⌈γ\|H\|⌉, ⌈min(α/2, αβ/4)\|J\|\|G\|⌉)`); and the source's unproved claim that distance balancing respects the splitting (`sec_explicit.tex`, line 6), proved in `Stabilizer/ProductCodes/BalancedProduct/SubsystemBalancing.lean`: `DistanceBalancing.add_sum_tensorVec_mem` (`x + Σᵢ κ_{gᵢ}(x) ⊗ eᵢ ∈ C_Z'` for every cycle), `DistanceBalancing.balancedSplit`, `dressedZ_balancedSplit`, `numLogical_mul_finrank_le_balanced` (`K' ≥ K l`), `dressedDistGE_balancedSplit` (`min(d_X d_c, d_Z)`), and `BalancedProductCodes.parameters_beBalancedSubsystem`, `scaling_beBalancedSubsystem` (`K⁵ ≳ N⁴`, `K⁵ ≲ N⁴`, dressed `D⁵ ≳ N³` for the balanced subsystem code with `\|H\|` odd, the source's standing assumption). **Scope restriction** (BE-16): (a) `\|H\|` odd for the subsystem code (the source's `ℓ` odd), independent quotient checks for the stabilizer code; (b) the Ramanujan property of the LPS graphs (quoted, excluded), which is the hypothesis `(cayleyAdj t).IsSpectralBound λ` with `λ = 2√(Δ − 1)`, the good classical codes and the size relations are hypotheses. |
| L601–602: abelian twists are "in some sense" optimal (PK §IV C) | **excluded** | Informal. |
| L605–607: non-abelian balanced products give linear rate | **done** | `BalancedProductCodes.card_mul_le_numLogical_cayleyBalanced`: the balanced product over any finite group `G` of the Tanner codes of two Cayley graphs (local codes with `r`, `r'` checks on `2\|J\|`, `2\|J'\|` edges) has `k ≥ (\|J\| − r)(\|J'\| − r')\|G\|`, linear in `n`; generally `CSSCode.card_le_numLogical_groupLiftedProduct` (`Stabilizer/ProductCodes/BalancedProduct/Codes.lean`). |
| L609: open problem (good codes from balanced products of Cayley-graph expander codes) | **excluded** | Open problem. |
| L611–612: balanced products are symmetric in their factors, so codes isomorphic to their duals arise | **done** | `ComplexAction.balancedProductComm`† (a cellular isomorphism `C ⊗_G D ≅ D ⊗_G C`), `css_balancedProduct_comm`, `betti_balancedProduct_comm` (`Stabilizer/ProductCodes/BalancedProduct.lean`). |
| App. L1081–1082: Künneth formula for `C ⊗_G D` when `\|G\|` is odd | **done** | `Stabilizer/ProductCodes/BalancedProduct/Kunneth.lean`: `BasedComplex.IsAction.betti_quotient`, `BasedComplex.IsAction.betti_balancedProduct` (for `\|G\|` odd, `b_n(C ⊗_G D) = dim (Z_n ∩ (C ⊗ D)_n^G) − dim (B_n ∩ (C ⊗ D)_n^G)`, the invariant homology of `C ⊗ D`), via `map_pullback_cycles`, `map_pullback_boundaries`. Oddness is needed: `BasedComplex.IsAction.OrderTwo.betti_quotient_ne` (the swap on the code with check matrix all ones, `\|G\| = 2`). `Stabilizer/ProductCodes/BalancedProduct/KunnethInvariant.lean`: the cycles with invariant homology class are the invariant cycles plus the boundaries (`BasedComplex.IsAction.invariantClasses_eq`), so `b_n(C ⊗_G D) = dim H_n(C ⊗ D)^G` (`betti_quotient_eq_invariant`, `betti_balancedProduct_eq_invariant`). Second step (`Stabilizer/ProductCodes/Homological/KunnethCross.lean`, `Stabilizer/ProductCodes/Homological/KunnethHomology.lean`, `Stabilizer/ProductCodes/BalancedProduct/KunnethFormula.lean`): the Künneth isomorphism for based complexes of any length, `BasedComplex.kunnethEquiv` (`⊕_{p+q=n} H_p(C) ⊗ H_q(D) ≅ H_n(C ⊗ D)` by the cross product), equivariant (`BasedComplex.IsAction.kunnethMap_tprod`); invariants and coinvariants have equal dimension for `\|G\|` odd (`Representation.finrank_coinvariants_eq_finrank_invariants`); hence `BasedComplex.IsAction.betti_balancedProduct_eq_sum` (`b_n(C ⊗_G D) = Σ_{p+q=n} dim (H_p(C) ⊗_{F₂[G]} H_q(D))`, the tensor over `F₂[G]` as the coinvariants of `H_p(C) ⊗ H_q(D)`), `BasedComplex.IsAction.numLogical_balancedProductCSS`, and the isomorphism `BasedComplex.IsAction.nonempty_homology_balancedProduct_equiv`. No freeness hypothesis. The natural map (`Stabilizer/ProductCodes/BalancedProduct/KunnethNatural.lean`): `BasedComplex.IsAction.quotientHomologyEquiv` (`H_n(C/G) ≅ H_n(C)^G`, `[y] ↦ [pullback y]`), `balancedProductHomologyEquiv`, and the composite with `balancedKunnethEquiv`, `ComplexAction.balancedKunnethHomologyEquiv hG n : H_n(C ⊗_G D) ≃ₗ[F₂] Π_{p+q=n} (H_p(C) ⊗ H_q(D))_G` (`balancedKunnethHomologyEquiv_mk`, `balancedKunnethHomologyEquiv_symm_apply`). |
| App. L1083: abelian group acting freely: balanced product = lifted product | **done** | `BalancedLifted.balancedProductCSS_eq_groupLiftedProduct`, for any finite group (`Stabilizer/ProductCodes/BalancedProduct/Lifted.lean`). |
| App. L1085: Cayley graphs of `PGL(2, q)` | **restricted** | The construction is stated for any finite group with a subgroup acting freely by right translation (`BalancedProductCodes.beCode`, unit BE-16), which is all it uses (E12, **Local fix**); the LPS graphs themselves are not constructed. Missing: the LPS Cayley graphs of `PGL(2, q)` and their Ramanujan property (quaternion arithmetic and the Ramanujan–Petersson bound, not in Mathlib); exactly, the statement `(cayleyAdj t).IsSpectralBound (2 √p)` for `t` one generator from each inverse pair of the `p + 1` LPS generators (so `Δ = 2\|J\| = p + 1`), which is the one hypothesis left in `le_distance_beCode_of_isSpectralBound'`. |
| L617–620: XYZ product of three classical codes (Leverrier–Apers–Vuillot) | **done** | `Stabilizer/ProductCodes/Homological/XYZProduct.lean`: `XYZProduct.Qubit` (even cells of `(n₁ ⊕ m₁) × (n₂ ⊕ m₂) × (n₃ ⊕ m₃)`), `gen` (one generator per odd cell), `form_gen` (the generators commute), `code` (`StabCode.ofSigns`), `card_qubit` (`n₁n₂n₃ + n₁m₂m₃ + m₁n₂m₃ + m₁m₂n₃`), `numLogical_code_add` (`k` = qubits − rank of the generators). E20 for the author name. |
| L621–622: distance possibly `Θ(n^{2/3})`; no lower bounds known | **excluded** | Conjecture. |
| L623: Chamon code (XYZ product of three repetition codes) encodes `4 gcd(n₁, n₂, n₃)` qubits | **done** | `Stabilizer/TopologicalCodes/ChamonCount.lean`: `XYZProduct.numLogical_chamon` (`k = 4 gcd(L₁, L₂, L₃)` for the XYZ product of the cyclic repetition codes of lengths `L_i ≥ 2`, the `2L₁ × 2L₂ × 2L₃` torus of Bravyi–Leemhuis–Terhal). Reduction to the relations (`Stabilizer/ProductCodes/Homological/XYZProductRelations.lean`): `XYZProduct.numLogical_chamon_eq_finrank_relations` (`k = dim R`). Relations = odd solutions of `X r = Y r = Z r` on the torus (`XYZProduct.map_ker_genMap`, via `CycleTransfer.axisEquiv`, the Tanner cycle as `ℤ_{2L}`); half of all solutions (`CycleTransfer.finrank_oddSol`); all solutions `8 gcd` (`CycleTransfer.finrank_torusSol`, `Stabilizer/TopologicalCodes/ChamonTransfer.lean`) by transfer along a cycle with Dickson polynomials (`CycleTransfer.finrank_perSol`: `dim = 2 dim (W ∩ ker D_L(ψ))`) and the periods of functions on `ℤ_{2L}` (`CycleTransfer.finrank_perFun`, Bézout).
| L624: XZZX code under biased noise | **excluded** | Numerical. |

### §5 Other constructions

| Item | Status | Library / reason |
|---|---|---|
| L637–641: Bravyi–Hastings random homological products, `[[n, Θ(n), Θ(n)]]` with weights `Θ(√n)` | **excluded** | Probabilistic. Additivity of weights under products (L641) is done: `hammingNorm_row_hgpHX`, `rowWeightLe_hgpHX` (`HGP.lean`). |
| L644: Hastings, codes from a geometric conjecture | **excluded** | Conditional on a conjecture. |
| L652–655: Bravyi–Bacon–Shor codes from a binary matrix `A` | **done** | `Stabilizer/CodeFamilies/BravyiBaconShor.lean`: `BravyiBaconShor.Qubit`, `gaugeX`, `gaugeZ`, `code` (`SubsystemCode.ofCSS`), `card_qubit` (`n = \|A\|`). The case `A` = all ones is `SubsystemCode.baconShor` (`[[mn, 1, min m n]]`, `Stabilizer/CodeFamilies/Subsystem.lean`). |
| L656: `k = rank A`, `d` = least weight of a nonzero vector in the row or column space of `A` | **done** | `BravyiBaconShor.numLogical_code`, `dressedDistGE_code_iff`, `dressedDistance_code` (`Stabilizer/CodeFamilies/BravyiBaconShor.lean`). |
| L658–659: Yoder, `A = G₁ᵀ Q G₂`: `k`, `d = min{d₁, d₂}`, number of qubits | **done** | `BravyiBaconShor.yoder_numLogical`, `yoder_dressedDistance`, `card_qubit_le` (`≤ n₁n₂`), `supportCard_mul_le_card`, `yoder_max_le_card_qubits`, `yoder_min_le_card_qubits` (printed bound for codes of full support). The printed lower bound is false in general: `printed_qubit_bound_false` (E13). |
| L660–661: optimal scaling for 2D subsystem codes; inherited decoder | **excluded** | Quoted. |
| §5.3 L668–680: Bacon–Flammia–Harrow–Shi subsystem codes from circuits | **excluded** | Quoted; large. |
| §5.4 L687–701: Bohdanowicz et al. approximate codes; Movassagh–Ouyang | **excluded** | Non-stabilizer, Hamiltonian spectral gaps; quoted. |

### §6 Challenges and opportunities

| Item | Status | Library / reason |
|---|---|---|
| L712: threshold theorem with polylogarithmic overhead | **restricted** | `exists_level_tvDist_le_and_card_le`† (`FT/Gadget/GenericThreshold.lean`): for a tower of levels each reducing the rate `q ↦ c q^{t+1}`, accuracy `ε` with overhead polylogarithmic in `T/ε`. The level-reduction property is a hypothesis there. Missing: the level reduction for a concrete concatenated scheme; the file lies under `FT/`, outside this audit's write scope. |
| L716–719: Gottesman's constant-overhead theorem (a)–(c) | **restricted** | `gottesman_constant_overhead_threshold`, `gottesman_asymptotic_overhead_threshold` (`FT/ConstantOverhead/Protocol/Theorem.lean`): for a `GoodLDPCFamily` (rate `R > 0`, row and column weights bounded, super-logarithmic distance, `n(m+1) ≤ γ n(m)` instead of (b)), under local stochastic noise below `(2eΔ)⁻²`, overhead `2κ/R`, or `(1+η)κ/R`. The decoder is minimum weight, analysed by a Peierls argument, not an efficient decoder as in (c); circuit-level extraction in `FT/ConstantOverhead/Protocol/Circuit.lean`. The rate is misprinted (E14). Missing: an efficient decoder for (c) and the exact growth condition (b); the files lie under `FT/`, outside this audit's write scope. |
| L724: Fawzi–Grospellier–Leverrier, quantum expander codes satisfy Gottesman's hypotheses | **restricted** | Adversarial part: the small-set-flip decoder corrects every `Z`-error of weight at most `min(m₁, m₂)/(1 + 3 max(Δ₁, Δ₂))` (`CSSCode.add_ssfDecoder_hgp`) and, under the hypotheses for the exchanged factors, every `X`-error (`CSSCode.add_ssfDecoderX_hgp`) (unit BE-17). Local stochastic noise with a perfect syndrome: a threshold `p₀ = (2eD)^{−k}` and failure probability exponentially small in the adversarial radius (`CSSCode.sum_ssfDecoder_hgp_fail_le`, `SmallSetFlip.sum_decoder_fail_le`, row L504). Syndrome errors, deterministic core (`Stabilizer/Expander/SmallSetFlip/NoisyClusters.lean`): `SmallSetFlip.exists_add_decoder_noisy_of_sparse` (data error in `Φ`, syndrome error in a set `Ψ` of checks whose qubits lie in `Φ`, `Φ` sparse at density `1/(1 + MΔ)`: the residual after one round is equivalent modulo `S` to a vector supported on connected sets `C` with `\|C\| < d`, `\|C\| ≤ (1 + MΔ)\|C ∩ Φ\|`, each acted on by a check of `Ψ`) and the quantum expander instance `CSSCode.exists_ssfDecoder_hgp_noisy_of_sparse`; the adversarial noisy statement is `CSSCode.exists_residual_hgp` (`Stabilizer/Expander/SmallSetFlip/Noisy.lean`). Single-shot, by the witnessed regions of FGL Lemmas 18–19 and Theorem 6 (`FT/Decoding/SmallSetFlip/Witness*.lean`): `SmallSetFlip.residual_rounds_witnessed` (`T` rounds, rates `p_d` for data, `p_q` for the qubits of faulty checks and `p_s ≤ σ^c` for faulty checks, no independence between rounds: failure probability at most the initial failure plus `T` Peierls bounds, last residual region of rate `e 2^b σ`, no hypothesis involving the radius `d`), with the witness property of one round for `hgp H₁ H₂` at `δ < 1/16` (`CSSCode.hasWitnessedRounds_hgp`, `CSSCode.hasWitnessedRoundsX_hgp`), from `IsLocalStochasticSet.union` (rate `√a + √b`, no independence; `Stabilizer/Expander/SmallSetFlip/LocalStochasticSet.lean`) (**Scope restriction**, BE-17). Missing: the linear running time; the concatenation with Gottesman's scheme is recorded in `docs/coverage/hgp_constant_overhead.md`. |
| L725–729, L733–735: open problems, remarks | **excluded** | Not statements. |
| L737–739: Bravyi–König (2D local codes have only Clifford constant-depth gates) | **excluded** | Quoted; would need the cleaning lemma in `D` dimensions and a model of local circuits. |
| L744–749: code deformation (hyperbolic, Krishna–Poulin), Burton–Browne, Jochym-O'Connor | **excluded** | Quoted. |
| L753: Iyer–Poulin, optimal decoding is #P-complete | **excluded** | Complexity theory. |
| L754–772: MWPM, belief propagation, BP+OSD, numerics | **excluded** | Heuristic and numerical. |
| L774: Sipser–Spielman greedy decoding of expander codes | **done** | `LinearCode.isSyndromeDecoder_bitFlipSyndromeDecoder` (`Stabilizer/Expander/QuantumExpanderDecoder.lean`, with `Classical/LDPC/TannerDecoding.lean`). |
| L776: Leverrier–Tillich–Zémor small-set-flip decoder | **done** | `SmallSetFlip.decoder` (`Stabilizer/Expander/SmallSetFlip.lean`), `CSSCode.hgpFlips`, `CSSCode.add_ssfDecoder_hgp` (`Stabilizer/Expander/SmallSetFlip/HGP.lean`): for the hypergraph product of two codes whose Tanner graphs expand (`SmallSetFlip.IsLTZExpanding`, `δ < 1/6`), every `Z`-error `e` with `(1 + 3 max(Δ₁, Δ₂))\|e\| ≤ min(m₁, m₂)` is corrected up to a stabilizer; `X`-errors by exchanging the factors (`Stabilizer/Expander/SmallSetFlip/HGPDual.lean`: `SmallSetFlip.robust_submatrix`, `CSSCode.hgpFlipsX`, `CSSCode.add_ssfDecoderX_hgp`, `CSSCode.add_ssfDecoder_hgp_both`). With LTZ's convention `Δ_A ≤ Δ_B` their bound `\|e\| < min(γ_A n_A, γ_B n_B)/(3(1+Δ_B))` implies this one, so LTZ Thm 1 is the case `H₁ = H₂`. |
| L777–786: Hastings' local decoder, union-find (Delfosse et al.), Delfosse–Hastings, Kovalev et al. | **excluded** | Quoted; numerical bounds. |
| L788–792: single-shot decoding | **excluded** | The review reports numerics only. The library has Campbell's framework (`IsSound`, `singleShotDecode`, `Homological.lean`). |
| §6.4 L797–830: hardware, weight reduction, book embeddings, schedules | **excluded** | Engineering; quoted graph theory. |

### §7 Applications outside quantum error correction

| Item | Status | Library / reason |
|---|---|---|
| L839–850: QMA, local Hamiltonian problem, quantum PCP, NLTS, Anshu–Nirkhe | **excluded** | Complexity theory; quoted (E15). |
| L857–859: Freedman–Hastings manifolds from codes | **excluded** | Geometry; quoted. |

### Appendix A: constructions for chain complexes

| Item | Status | Library / reason |
|---|---|---|
| L891–898: chain complex | **done** | `F2ChainComplex`, `BasedComplex` (E16 for the printed identity). |
| L900–906: `Z_i`, `B_i`, `H_i` | **done** | `F2ChainComplex.cycles`, `boundaries`, `Homology`; `cycles_eq_ker`, `boundaries_eq_range`. |
| L908–915: cochains, `Z^i`, `B^i`, `H^i` | **done** | `F2ChainComplex.cocycles`, `coboundaries`, `Cohomology`; `dualHomologyEquiv`. |
| L916–917: `B^i = Z_i^⊥`, nondegenerate pairing of `H_i` and `H^i`, `dim H_i = dim H^i` | **done** | `Stabilizer/ProductCodes/Homological/HomologyPairing.lean`, every degree of a based complex: `BasedComplex.coboundaries_eq_dual` (`B^i = Z_i^⊥`), `cocycles_eq_dual` (`Z^i = B_i^⊥`), the pairing `BasedComplex.homologyPairing` (`homologyPairing_mk`: `⟨[ζ], [z]⟩ = ζ · z`), nondegenerate on both sides (`homologyPairing_left_nondegenerate`, `homologyPairing_right_nondegenerate`), `finrank_cohomology_eq_finrank_homology`, `finrank_cohomology` (`dim H^i = b_i`). Earlier: `LinearCode.dual_ofGenerator` / `dual_ofCheck` (`Classical/Dual.lean`), `F2ChainComplex.finrank_homology`, `finrank_cohomology`. |
| L919–921: a CSS code at every degree | **done** | `F2ChainComplex.toCSS`, `BasedComplex.css` (E17 for the printed degrees). |
| L925–954: double complexes and their total complex | **done** | `Stabilizer/ProductCodes/Homological/DoubleComplex.lean`: `DoubleComplex`, `DoubleComplex.tot`, `card_cell_tot`. |
| L971–976: `C ⊗ D = Tot(C ⊠ D)`, length `n + m − 1` | **done** | `DoubleComplex.boxTensor`, `tot_boxTensor_d`, `totBoxTensorEquiv`, `betti_tot_boxTensor` (`Stabilizer/ProductCodes/Homological/DoubleComplex.lean`; E18 for the printed definition). |
| L978–991: tensor product of two complexes of length two | **done** | `F2Complex.product` (`ChainComplex.lean`: `∂₂ = [I ⊗ ∂_B; ∂_A ⊗ I]`, `∂₁ = [∂_A ⊗ I, I ⊗ ∂_B]`). |
| L993–1000: hypergraph product check matrices | **done** | `hgpHX`, `hgpHZ`; `tensor_twoTerm_d0`, `tensor_twoTerm_d1_transpose`. The review's matrices are these with the qubit blocks in the other order. |
| L1002–1004: Künneth formula | **done** | Dimensions, any length: `BasedComplex.betti_tensor_eq`; isomorphisms for two one-step complexes: `F2Complex.homologyProductEquiv`, `cohomologyProductEquiv`. |
| L1006, Fig. 8: iterated tensor products | **done** | `BasedComplex.toricComplex`, `betti_toricComplex`, `toric3D`, `toric4D`. |
| L1013, L1070–1072, L1089–1094: topological fiber bundles, balanced products of spaces, the Klein bottle | **excluded** | Topology; the review uses them as motivation. |
| L1018–1033: fiber bundle codes and `H¹(B ⊗_φ F) = H¹(B)` | **done** | `FiberBundle.complex`, `d0_mul_d1` (E10); `FiberBundle.betti_one_complex`, `numLogical_css_complex` (`k = dim ker ∂^B` for a surjective base boundary and a fibre with one-dimensional homology at both ends fixed by the twists), `betti_one_complex_ringRepCheck` (cyclic fibre, permutation twists); the "technical conditions" are made explicit (E11). |
| L1042–1062: lifted product | see §4 | Done in PK's form (E7, E8, E9). |
| L1076–1085: tensor product over `G`, balanced product complexes, Künneth for odd `\|G\|`, relation to lifted products, `PGL(2, q)` | see §4 | Units BE-7, BE-8, BE-11, BE-16. |

### Summary counts

Counting the table rows above (a "see §4" row is not counted again; Table 1 is not counted):
**done 60** (four of them qualified: "stabilizer form", "in pieces", "graph as hypothesis" or "corrected"), **restricted 10**, **open 0**,
**excluded 37**; 107 rows. Errors found: 21 (E1–E21). Units of work: 19.

## Errors and imprecisions in the source found by the audit

| # | Place | Printed | Correct |
|---|---|---|---|
| E1 | §2.2.3, L293 (Fig. 4) | "Four of the faces are adjacent to two edges" | Six. The cellulation has 7 faces: six of weight 2 and one of weight 6 (`6·2 + 6 = 18 = 2·9`, each edge on two faces); the Tanner graph source `shorcodetannertikz.tex` has six weight-2 `Z`-checks and one of weight 6. |
| E2 | §3.1.1, L343 | "`s` polygons meeting at each edge" | At each vertex (two polygons meet at each edge). Then `rF = sV = 2n` and `k = 2 − χ = (1 − 2/r − 2/s) n + 2`; this holds for every connected closed surface, orientable or not, since `k = dim H₁(Σ; F₂) = 2 − χ`. |
| E3 | §4.3, L562 and L602; Table 1, L168 | `d ∈ Ω(n^{1−α/2} log n)` (text), `Ω(n^{1−α}/log n)` (table) | `k ∈ Θ(n^α log n)`, `d ∈ Ω(n^{1−α/2}/log n)`, `0 ≤ α < 1` (arXiv:2012.04068, abstract; `α = 0` gives the "almost linear" `Θ(n/log n)`). |
| E4 | §4.1, L502 | `[[n₁n₂ + r₁r₂, k₁k₂, min{d₁, d₂}]]` | Correct as a lower bound `d ≥ min{d₁, d₂}` always; equality needs `k₁, k₂ ≥ 1` (if `k₁ = 0` the code encodes nothing). |
| E5 | §4.1, L510 | quantum `[[n, k, d_X, d_Z]]` with `r_X` `X`-checks ⊗ classical `[m, l, d]` with `r` checks is `[[nm + r_X r, kl, d_X, d_Z d]]` | With the qubits `C₁ ⊗ bits ⊕ C₀ ⊗ checks` that the count `nm + r_X r` fixes, Künneth gives `k' = kl + (r_X − rank H_X)(r − rank H)`, which is `kl` only when the `X`-checks or the classical checks are independent; and it is the cohomology (logical `X`) classes that contain `x ⊗ c` with `c` a classical codeword, so the multiplied distance is `d_X`: `d_X' ≥ d_X d`, `d_Z' = d_Z`. This orientation is also the one the next paragraph needs (L513–514: `d_X ∈ Θ(log n)` is the distance to be raised). Checked against EKZ (arXiv:2004.07935) and formalized in unit BE-10 (`DistanceBalancing.numLogical_code`, `le_xDistance_code`, `zDistance_code`). |
| E6 | §4.1, L514, L516 | `d ∈ O(√n log n)`, `d ∈ O(√n log(n)^m)` | `Ω` (these are distance records; Kaufman–Tessler's title has `Ω(√n logᵏ n)`). |
| E7 | §4.3, L551–552; App. A.5, L1054–1060 | the lifted product collapses each `ℓ² × ℓ²` block of the hypergraph product to `ℓ × ℓ` "by adding all of its `ℓ × ℓ` submatrices" | For a block `u ⊗ v` (Kronecker product of `ℓ × ℓ` matrices) the sum of its `ℓ × ℓ` subblocks is `\|u\| · v` (mod 2), where `\|u\|` is the number of ones of `u`: for `I ⊗ b` it is `ℓ b`, zero for even `ℓ`, and for `a ⊗ I` it forgets `a`. The correct collapse is the quotient by the diagonal `ℤ_ℓ`-action, `u ⊗ v ↦ u v` (so `x^a ⊗ x^b ↦ x^{a+b}`). |
| E8 | App. A.5, L1047–1052 | `H_X = (I_m ⊗_R B, A ⊗_R I_l)`, `H_Z = (A ⊗_R I_k, I_n ⊗_R B)` | The two blocks of `H_X` have `mk` and `nl` rows, which differ in general, and there is no conjugate transpose, so `H_X H_Zᵀ ≠ 0` in general. Panteleev–Kalachev: for `A ∈ R^{m_A × n_A}`, `B ∈ R^{m_B × n_B}`, `H_X = [A ⊗ I_{m_B} \| I_{m_A} ⊗ B]`, `H_Z = [I_{n_A} ⊗ B* \| A* ⊗ I_{n_B}]`, `M*` the conjugate transpose (the transpose of the expanded binary matrix). This is `lpHX`, `lpHZ`. |
| E9 | App. A.5, L1062 | the numbers of `X`-checks, `Z`-checks and logical qubits are smaller by a factor `ℓ` | True for checks and physical qubits, false for logical qubits: the review's own Fig. 6 code is `[[12, 2, 3]]`, while the hypergraph product of the 3- and 6-cycles is the `3 × 6` toric code `[[36, 2, 3]]`. |
| E10 | App. A.4, L1023 | second boundary map `(∂_φ, ∂^B_1 ⊗ id_{F₀})` | `(id_{B₀} ⊗ ∂^F_1, ∂_φ)` on `B₀ ⊗ F₁ ⊕ B₁ ⊗ F₀`: `∂_φ` is defined on `B₁ ⊗ F`, and it replaces `∂^B ⊗ id`. For `∂² = 0` each `φ(b¹, b⁰)` must be a chain automorphism of `F` (commute with `∂^F`). |
| E11 | App. A.4, L1031–1033 | `H¹(B ⊗_φ F) = H¹(B)` when `∂^B_1` is surjective "and technical conditions" | Even with trivial twist, Künneth gives `H¹(B ⊗ F) ≅ H¹(B) ⊗ H⁰(F)` when `∂^B` is surjective; the stated form presumes `H⁰(F) ≅ F₂` (the cyclic repetition fiber of HHO) and twists acting trivially on `H⁰(F)`. |
| E12 | App. A.6, L1085; §4.4, L584 | Cayley graphs of `PGL(2, q)`, "whose automorphism[s] are exactly this group"; §4.4 says `PSL(2, q)` | The LPS graphs are Cayley graphs of `PSL(2, q)` or `PGL(2, q)` according to a Legendre symbol. The automorphism group of a Cayley graph contains the group acting freely by translations, but is in general larger; the construction needs only the free action. |
| E13 | §5.2, L659 | the code has between `min{n₁d₂, d₁n₂}` and n₁n₂ physical qubits | Every nonzero row of `A = G₁ᵀ Q G₂` is a nonzero codeword of `C₂` and there are `s₁` such rows (`s₁` = support size of `C₁`), so `\|A\| ≥ max{s₁d₂, s₂d₁}`, which is `max{n₁d₂, n₂d₁}` when no coordinate of `C₁`, `C₂` is identically zero. Without that assumption the printed bound fails: `C₁ = C₂ = span{110}` gives `A` with 4 ones and `min{n₁d₂, d₁n₂} = 6`. |
| E14 | §6.1, L717 | constant rate `liminf n_i/k_i = R > 0` | `liminf k_i/n_i = R > 0` (the bound `ηk/R` on physical qubits uses `R` as a rate). |
| E15 | §7.1, L845 | NLTS: "the energy of any trivial state is below a universal constant" | Every trivial state has energy at least a universal constant (times the number of qubits, above the ground energy). |
| E16 | App. A.1, L897 | `∂_{i+1} ∂_i = 0` | `∂_i ∂_{i+1} = 0` (as in §2.2.1, L241). |
| E17 | App. A.1, L920 | `X`-checks, qubits, `Z`-checks correspond to `(i+1)`-, `i`-, `(i−1)`-cells | `(i−1)`-, `i`-, `(i+1)`-cells, since `H_X = ∂_i : C_i → C_{i−1}` (consistent with L300). |
| E18 | App. A.3, L974–975 | `(C ⊠ D)_{p,q} = C_p ⊗ C_q`, `∂^v = ∂^C ⊗ id`, `∂^h = id ⊗ ∂^D` | `C_p ⊗ D_q`; with `∂^v : E_{p,q} → E_{p,q−1}` (L929), `∂^v = id ⊗ ∂^D` and `∂^h = ∂^C ⊗ id`. |
| E19 | §4.3, L558 | lifted product with "the adjacency matrix of the cycle graph of size `ℓ`" | The incidence (boundary) matrix `1 + x`, the check matrix of the cyclic repetition code (as in App. L1067); the adjacency matrix is `x + x⁻¹`. |
| E20 | §4.6, L617 | Leverrier–Alpers–Vuillot | Leverrier–Apers–Vuillot (arXiv:2011.09746; the review's own bibliography has "Apers"). |
| E21 | L244, L1089, L1087 | `H^i(X)`; `X/H`; families "described in §4.1" | `H^i(C)`; `X/G`; §§4.2–4.4. Typos. |

No paper-gap notes exist yet for these; a unit that formalizes a corrected statement should add
one under `docs/paper-gaps/` (`be21_<topic>.tex`) and a **Local fix** marker on the declaration.

## Units of work

Ordered by value per cost. Sizes: S (one file, under ~300 lines), M (~300–1000), L (more, or
needs new infrastructure). "Full proof" means the source theorem with its own hypotheses; where
only a construction and its parameters under a hypothesis are feasible, the hypothesis is named.

### BE-1. Hypergraph product parameters for two codes; Tanner graph of a CSS code (S)

* **Statements.** (a) If `H₁ : 𝔽₂^{r₁×n₁}`, `H₂ : 𝔽₂^{r₂×n₂}` have linearly independent rows
  and `kᵢ = dim ker Hᵢ ≥ 1`, `dᵢ = d(ker Hᵢ)`, then `CSSCode.hgp H₁ H₂` has `n₁n₂ + r₁r₂` qubits,
  `numLogical = k₁k₂`, `xDistance = d₂`, `zDistance = d₁`, `distance = min{d₁, d₂}`; without
  `kᵢ ≥ 1` the lower bound `min{d₁, d₂} ≤ distance` still holds. (b) For `HX`, `HZ`,
  `(HX HZᵀ)_{ij} = |N(i) ∩ N(j)| mod 2`, so `HX HZᵀ = 0` iff every `X`-check and `Z`-check share
  an even number of qubits (three-layer Tanner graph).
* **Source.** §4.1, L502; §2.2.2, L273–282. Primary: Tillich–Zémor arXiv:0903.0566, Thm 15.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/HGP/Parameters.lean`.
* **Builds on.** `CSSCode.numLogical_hgp`, `CSSCode.ofCheck_transpose_eq_bot`,
  `CSSCode.min_minDist_le_xDistance_hgp`, `min_minDist_le_zDistance_hgp`,
  `xDistance_hgp_le_right`, `zDistance_hgp_le_left`, `tannerGraph`.
* **Depends on.** —

### BE-2. The `[[12, 2, 3]]` twisted toric code (S)

* **Statements.** Over `G = ℤ₃` with circulants, the lifted product of `A = (1 + x)` (`1 × 1`,
  the 3-cycle) and `B = [[1, x], [1, 1]]` (`2 × 2`, the 6-cycle with `ℤ₃` acting by rotation by
  two steps) has 12 qubits, `numLogical = 2`, `xDistance = zDistance = 3`. The hypergraph product
  of the 3-cycle and the 6-cycle (`ringRepCheck 3`, `ringRepCheck 6`) has 36 qubits and
  `numLogical = 2` (the witness for E9).
* **Source.** §4.4, L578–580 and Fig. 6; App. L1062.
* **Target.** `FTQCLean/Codes/Quantum/TwistedToric.lean`.
* **Builds on.** `CSSCode.liftedProduct` / `CSSCode.groupLiftedProduct`, `card_liftedProduct`,
  `circMatrix` (`BivariateBicycle.lean`), `CSSCode.numLogical_hgp`, `finrank_ofCheck_ringRepCheck`,
  `finrank_ofCheck_ringRepCheck_transpose`; distances by decision on 12 bits.
* **Depends on.** — (BE-7, BE-8, BE-9 later identify it as a balanced product and a fiber bundle).

### BE-3. Shor's code on the real projective plane (S)

* **Statements.** A cellulation of `ℝP²` with 3 vertices, 9 edges, 7 faces (six faces of two
  edges, one of six; each edge on exactly two faces; `χ = 1`), `∂₁∂₂ = 0`; its code (vertex
  `X`-checks, face `Z`-checks) has the same `C_X`, `C_Z` as `Shor913.code` under the
  identification of edges with `Fin 3 × Fin 3`; `numLogical = 1`, `distance = 3`.
* **Source.** §2.2.3, L290–295, Fig. 4 (E1). Primary: Freedman–Meyer, quant-ph/9810055.
* **Target.** `FTQCLean/Codes/Quantum/Surface/ShorProjectivePlane.lean`.
* **Builds on.** `SurfaceCode.twoComplex`, the `SurfaceCode.Hemicube` pattern
  (`Codes/Quantum/Surface/ClosedCodes.lean`), `Shor913.code`.
* **Depends on.** —

### BE-4. Regular cellulations: `k = (1 − 2/r − 2/s) n + 2` (S)

* **Statements.** For a connected combinatorial map whose faces all have `r` darts and vertices
  `s` darts: `r|F| = s|V| = 2n` and `r s · numLogical = (rs − 2r − 2s) n + 2rs`; if no edge
  occurs twice on a face or at a vertex, every `Z`-check has weight `r` and every `X`-check
  weight `s`. Same count for the non-orientable `twoComplex` case with `k = 2 − χ`.
* **Source.** §3.1.1, L343–344 (E2).
* **Target.** `FTQCLean/Codes/Quantum/Surface/RegularCodes.lean`.
* **Builds on.** `CombinatorialMap.natCast_numLogical`, `numLogical_eq_two_mul_genus`,
  `card_darts`, `card_orbits`.
* **Depends on.** —

### BE-5. Double complexes and total complexes (S–M)

* **Statements.** A double complex over `F₂` (finite bases `E p q`, `∂^v`, `∂^h` with
  `(∂^v)² = (∂^h)² = 0`, `∂^v∂^h = ∂^h∂^v`); `Tot E` as a `BasedComplex`, `∂² = 0`; the tensor
  double complex `C ⊠ D` with `(C ⊠ D)_{p,q} = C_p ⊗ D_q`; `BasedComplex.tensor C D ≅ Tot(C ⊠ D)`
  (isomorphism of based complexes).
* **Source.** App. A.2–A.3, L925–976 (E18).
* **Target.** `FTQCLean/Stabilizer/ProductCodes/Homological/DoubleComplex.lean`.
* **Builds on.** `BasedComplex`, `BasedComplex.tensor`, `tensorBlock`, `BasedComplex.ChainEquiv`.
* **Depends on.** —

### BE-6. Stabilizer codes to CSS codes: `[[n, k, d]] ↦ [[4n, 2k, 2d]]` (M)

* **Statements.** Send a one-qubit Pauli to `𝔽₂⁴` by `X ↦ 1100`, `Z ↦ 0110`, `Y ↦ 1010`
  (linear: `(x, z) ↦ (x, x + z, z, 0)`), blockwise on `n` qubits; the dot product of images is
  the symplectic form. For a stabilizer `S` let `C` be the span of the images of `S` and of the
  `n` block vectors `1111`; then `C` is weakly self-dual, `dim C = 2n − k`, the CSS code
  `CSSCode.ofWeaklySelfDual C` has `4n` qubits, `numLogical = 2k`, and distance `2 d(S)`
  (a vector of `C^⊥` is even on every block, hence the image of a Pauli of at most half its
  weight, and it lies in `C` iff that Pauli is in `S`).
* **Source.** §2.1.1, L208. Primary: Bravyi–Terhal–Leemhuis, arXiv:1004.3791. Full proof feasible.
* **Target.** `FTQCLean/Stabilizer/CodeFamilies/MajoranaCSS.lean`.
* **Builds on.** `CSSCode.ofWeaklySelfDual`, `CSSCode.numLogical_ofWeaklySelfDual_add`,
  `StabCode` (`hat`, `rank`, `DistGE`), `Symp.form`.
* **Depends on.** —

### BE-7. Group actions on complexes, quotient codes, balanced products (M)

* **Statements.** A finite group `G` acting on a `BasedComplex` by permutations of the cells
  commuting with the boundary matrices; the quotient complex `C/G` (cells the orbits,
  `∂̄([a], [b]) = Σ_{a' ∈ [a]} ∂(a', b)`, independent of `b`), `∂̄² = 0`, and the projection is a
  chain map; for a free action `|cells_i(C/G)| = |cells_i(C)|/|G|`. The classical quotient code
  is the case of length two. The balanced product `C ⊗_G D := (C ⊗ D)/G` for the diagonal
  action `(c, d) ↦ (c g⁻¹, g d)`; its CSS code; `C ⊗_G D ≅ D' ⊗_G C'` for the opposite actions
  (the symmetry of L611–612).
* **Source.** §4.4, L573–576, L611–612; App. A.6, L1076–1078. Primary: Breuckmann–Eberhardt,
  arXiv:2012.09271, §III.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/BalancedProduct.lean`.
* **Builds on.** `BasedComplex`, `BasedComplex.tensor`, `BasedComplex.css`.
* **Depends on.** BE-5 (optional).
* **Status.** Done: `Stabilizer/ProductCodes/BalancedProduct.lean` (builds).

### BE-8. Balanced product equals lifted product (M)

* **Statements.** For a finite group `G` and matrices `A`, `B` over `F₂[G]`, read as length-two
  complexes with free right and left `G`-actions, the CSS code of their balanced product equals
  `CSSCode.groupLiftedProduct` up to a relabelling of qubits and checks; for abelian `G` it is
  `CSSCode.liftedProduct` with circulant blocks, and the collapse map is `u ⊗ v ↦ u v` (E7). The
  hypergraph product is the case `G = 1`. Instance: the BE-2 code is the balanced product of the
  3- and 6-cycles over `ℤ₃`.
* **Source.** §4.3, L550–555; App. L1064, L1083; Fig. 6 caption.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/BalancedProduct/Lifted.lean`.
* **Builds on.** `CSSCode.groupLiftedProduct`, `leftRegMatrix`, `rightRegMatrix`,
  `leftRegMatrix_mul_rightRegMatrix`, `lpHX_unit_eq_submatrix_hgpHX`.
* **Depends on.** BE-7; BE-2 for the instance.
* **Status.** Done: `Stabilizer/ProductCodes/BalancedProduct/Lifted.lean` (builds), including the Fig. 6 instance `TwistedToric.balancedProductCSS_eq_code`. The abelian circulant form `CSSCode.liftedProduct` and the case `G = 1` are not stated separately.

### BE-9. Fiber bundle codes (M)

* **Statements.** For one-step complexes `B` (base) and `F` (fiber) and a twist `φ` assigning to
  each incident pair `(b¹, b⁰)` a chain automorphism of `F`, the complex `B ⊗_φ F` with
  `∂₂ = (∂_φ; id ⊗ ∂^F)`, `∂₁ = (id ⊗ ∂^F, ∂_φ)` (E10); `∂² = 0`; `φ = 1` gives
  `BasedComplex.tensor`. If `∂^B` is surjective, `F` is the cycle complex and every twist is a
  cyclic shift, then `dim H¹(B ⊗_φ F) = dim H¹(B)` (E11). Twisted toric codes as instances,
  including the BE-2 code as a bundle over the 2-cycle with fiber the 3-cycle.
* **Source.** §4.2, L523–530; App. A.4, L1018–1033. Primary: Hastings–Haah–O'Donnell,
  arXiv:2009.03921 (construction and the homology lemma). Their distance bound is
  probabilistic and is not proposed.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/BalancedProduct/FiberBundle.lean`.
* **Builds on.** `BasedComplex`, `BasedComplex.circleComplex`, `betti_tensor_eq`.
* **Depends on.** BE-5.
* **Status.** Done: `Stabilizer/ProductCodes/BalancedProduct/FiberBundle.lean` (builds). Twists are chain maps given by matrices. `φ = 1` is compared with `CSSCode.hgp` (`css_trivialTwist`) and with `BasedComplex.tensor` (`numLogical_css_trivialTwist_eq_tensor`, `xDistance_css_trivialTwist_eq_tensor`, `zDistance_css_trivialTwist_eq_tensor`, Künneth count `betti_one_complex_trivialTwist`). The BE-2 code as a bundle over the 2-cycle with fibre the 3-cycle: `Codes/Quantum/TwistedToricBundle.lean` (builds), `TwistedToricBundle.code_eq_reindex`, `numLogical_code`, `distance_code`.

### BE-10. Distance balancing (M–L)

* **Statements.** For the complex `C₂ → C₁ → C₀` of a CSS code `[[n, k, d_X, d_Z]]` (`r_X = |C₀|`)
  and a classical code with check matrix `H : 𝔽₂^{r×m}`, `dim ker H = l`, distance `d`, the CSS
  code at degree 1 of `C ⊗ A`, `A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`, has `nm + r_X r` qubits,
  `k' = kl + (r_X − rank H_X)(r − rank H)`, `d_X' ≥ d_X d` and `d_Z' = d_Z` (when `l ≥ 1`), with
  the orientation fixed against the primary source (E5); LDPC weights bounded by sums.
* **Source.** §4.1, L510. Primary: Evra–Kaufman–Zémor, arXiv:2004.07935 (tensoring with a
  classical code); Hastings, arXiv:1611.03790. Full proof feasible.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/Homological/DistanceBalancing.lean`.
* **Builds on.** `BasedComplex.tensor`, `betti_tensor_eq`, `numLogical_css_eq_betti`, the
  projection argument of `CSSCode.min_minDist_le_xDistance_hgp`.
* **Depends on.** —
* **Status.** Done: `Stabilizer/ProductCodes/Homological/DistanceBalancing.lean` (builds). Code and qubit count; identification with the CSS code of `C ⊗ A` (`tensor_d_zero`, `tensor_d_one_transpose`, `numLogical_code_eq_tensor`); `k'` in general (`numLogical_code`) and `k' = kl` for `rank H = r` (`numLogical_code_of_rank`); `d_X' ≥ d_X d` for `rank H = r` (EKZ's hypothesis); `d_Z' = d_Z` for `rank H = r` and `l ≥ 1` (`zDistance_code`); LDPC weights (`rowWeightLe_checkX`, `rowWeightLe_checkZ`, `colWeightLe_checkX`, `colWeightLe_checkZ`).

### BE-11. Künneth formula for balanced products of odd order (M–L)

* **Statements.** If `|G|` is odd and `G` acts freely on `C` (right) and `D` (left), then
  `dim H_n(C ⊗_G D) = Σ_{p+q=n} dim (H_p(C) ⊗_{F₂[G]} H_q(D))`; optionally the isomorphism, and
  an example with `|G| = 2` where the formula fails.
* **Source.** App. A.6, L1081–1082. Primary: Breuckmann–Eberhardt, arXiv:2012.09271.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/BalancedProduct/Kunneth.lean`.
* **Builds on.** BE-7; Mathlib's Maschke theorem (`Mathlib/RepresentationTheory/Maschke.lean`).
* **Depends on.** BE-7.
* **Status.** Done: `Stabilizer/ProductCodes/BalancedProduct/Kunneth.lean` and `Stabilizer/ProductCodes/BalancedProduct/KunnethInvariant.lean` (both build). For `|G|` odd (no freeness needed), the pullback along the orbit map is an injective chain map onto the invariant chains (`d_mulVec_pullback`, `range_pullback`), so `b_n(C/G)` is the dimension of the invariant homology (`betti_quotient`), and for the diagonal action `b_n(C ⊗_G D)` is that of `C ⊗ D` (`betti_balancedProduct`). Averaging over the group, the cycles whose homology class is `G`-invariant are the invariant cycles plus the boundaries (`invariantClasses_eq`), so `b_n(C ⊗_G D) = dim H_n(C ⊗ D)^G` (`betti_quotient_eq_invariant`, `betti_balancedProduct_eq_invariant`): the first step of the balanced Künneth formula. The `|G| = 2` counterexample is formal (`BasedComplex.IsAction.OrderTwo`: the swap on the code with check matrix all ones; `betti_zero_quotient` gives `b_0 = 1` for the quotient, `betti_quotient_ne` shows it differs from the invariant homology). Second step done: `Stabilizer/ProductCodes/Homological/KunnethCross.lean` (the cross product of chains, `BasedComplex.cross`, a chain map in each variable, and the product pairing `cross_dotProduct_cross`), `Stabilizer/ProductCodes/Homological/KunnethHomology.lean` (homology as a quotient, `BasedComplex.Homology`, `finrank_homology`; the Künneth map `kunnethMap`, injective by pairing with cross products of cocycles, bijective by `betti_tensor_eq`: `kunnethEquiv`), `Stabilizer/ProductCodes/BalancedProduct/KunnethFormula.lean` (the action on homology `BasedComplex.IsAction.homologyRep`, equivariance `kunnethMap_tprod`, `finrank_invariants_homologyRep_tensor`; for `\|G\|` odd `Representation.finrank_coinvariants_eq_finrank_invariants`; the formula `BasedComplex.IsAction.betti_balancedProduct_eq_sum`, `numLogical_balancedProductCSS`, `nonempty_homology_balancedProduct_equiv`). Freeness is not needed. The isomorphism is stated as existence (from the dimension count); the natural map through `H_n(C ⊗ D)^G` is packaged in `Stabilizer/ProductCodes/BalancedProduct/KunnethEquiv.lean` as one linear equivalence `ComplexAction.balancedKunnethEquiv hG n : H_n(C ⊗ D)^G ≃ₗ[F₂] Π_{p+q=n} (H_p(C) ⊗ H_q(D))_G` (`kunnethEquiv` restricted to invariants, `BasedComplex.IsAction.invariantsKunnethEquiv`, composed with `Representation.invariantsEquivCoinvariants`, the class of an invariant vector among the coinvariants, bijective for `\|G\|` odd), with `balancedKunnethEquiv_invariantsKunnethEquiv` computing it; the identification of `H_n(C ⊗_G D)` with `H_n(C ⊗ D)^G` is the natural map `[y] ↦ [pullback y]` (`Stabilizer/ProductCodes/BalancedProduct/KunnethNatural.lean`, builds: `BasedComplex.IsAction.pullbackHomology`, `quotientHomologyMap_injective`, `quotientHomologyEquiv`, `balancedProductHomologyEquiv`), and the whole formula is one linear equivalence `ComplexAction.balancedKunnethHomologyEquiv hG n : H_n(C ⊗_G D) ≃ₗ[F₂] Π_{p+q=n} (H_p(C) ⊗ H_q(D))_G`. Done.

### BE-12. Bravyi–Bacon–Shor codes (M)

* **Statements.** For `A ∈ 𝔽₂^{m₁×m₂}`, qubits at the ones of `A`, gauge group generated by `XX`
  on consecutive qubits of a column and `ZZ` on consecutive qubits of a row
  (`SubsystemCode.ofCSS`): `n = |A|`, `numLogical = rank A`, `dressedDistance` = least weight of a
  nonzero vector of the column space or the row space of `A`. Corollary (Yoder): for generator
  matrices `G₁ : k × n₁`, `G₂ : k × n₂` of full rank and invertible `Q`, `A = G₁ᵀ Q G₂` gives
  `k` logical qubits, distance `min{d₁, d₂}`, and `max{s₁d₂, s₂d₁} ≤ |A| ≤ n₁n₂` (E13, with the
  counterexample). Consistency: `A` all ones is `SubsystemCode.baconShor`.
* **Source.** §5.2, L652–659. Primary: Bravyi, arXiv:1008.1029; Yoder, arXiv:1901.06319. Full
  proof feasible.
* **Target.** `FTQCLean/Stabilizer/CodeFamilies/BravyiBaconShor.lean`.
* **Builds on.** `SubsystemCode.ofCSS`, `SubsystemCode.numLogical`, `dressedDistance`,
  `SubsystemCode.baconShor`.
* **Depends on.** —
* **Status.** Done: `Stabilizer/CodeFamilies/BravyiBaconShor.lean` (builds), with the counterexample `printed_qubit_bound_false` (E13).

### BE-13. Klein quartic code and a `{5,4}` code (M)

* **Statements.** A connected combinatorial map of type `{7,3}` on 168 darts (the Klein
  quartic): `n = 84`, `k = 6`; `zDistance = 8`, `xDistance = 4` through
  `distance_eq_min_systole` and a finite search; one regular `{5,4}` map with its parameters.
* **Source.** §3.1.1, L345, Fig. 5.
* **Target.** `FTQCLean/Codes/Quantum/Surface/KleinQuartic.lean`.
* **Builds on.** `CombinatorialMap`, `zDistance_eq_iInf_simpleLoop`,
  `xDistance_eq_iInf_dualSimpleLoop`.
* **Depends on.** BE-4.
* **Status.** Done: `Codes/Quantum/Surface/KleinQuartic.lean`, `Codes/Quantum/Surface/Systole.lean`, `Codes/Quantum/Surface/HyperbolicDistance.lean` (all build). Both maps are given by dart tables (faces numbered consecutively, `CombinatorialMap.ofFaceEdge`); connectivity, regularity, `n`, `k` and check weights are proved by kernel decision against generic certificates (`card_fiber_of_period`, `connected_of_tree`, `numLogical_code_eq`), and the distance upper bounds by an explicit cycle and cocycle with odd overlap (`distance_certificate`). Lower bounds, generic: a dual basis of cocycles detects homology (`CSSCode.mem_C_Z_of_dotProduct_eq_zero`); a simple loop of length `ℓ` through `a` has every edge `uw` with `t_a(u) + t_a(w) + 1 ≤ ℓ` for any `t_a` vanishing at `a` and 1-Lipschitz (`LabelledCycles.walk_potential_bound`, `exists_potential_bound_of_isSimpleLoop`); so local potentials of the cocycles give `L ≤ d_Z` (`le_zDistance_of_potential`, dart-level `le_zDistance_of_dartPotential`), and `d_X` through the dual map. Instances (breadth-first distances and potentials as tables, `decide +kernel`, about 90 s for the module): Klein quartic `d_Z = 8`, `d_X = 4`, `d = 4` (`KleinQuartic.zDistance_code`, `xDistance_code`, `distance_code`); `{5,4}` map `d_Z = 6`, `d_X = 4`, `d = 4` (`BringSurface.*`).

### BE-14. XYZ product codes and the Chamon code (M–L)

* **Statements.** The XYZ product of three check matrices as a stabilizer (non-CSS) code: the
  generators commute, qubit count; the Chamon code as the XYZ product of three cyclic
  repetition codes, and its number of logical qubits `4 gcd(·,·,·)` in the lattice convention of
  the primary source (on the `2d_x × 2d_y × 2d_z` lattice, `4 gcd(d_x, d_y, d_z)`; the review's
  "block lengths `n₁, n₂, n₃`" must be matched to it).
* **Source.** §4.6, L617–623. Primary: Leverrier–Apers–Vuillot, arXiv:2011.09746;
  Bravyi–Leemhuis–Terhal, arXiv:1006.4871. Full proof feasible; the gcd count is the large part.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/Homological/XYZProduct.lean`.
* **Builds on.** `StabCode`, `Pauli`, `ringRepCheck`.
* **Depends on.** —
* **Status.** Done: `Stabilizer/ProductCodes/Homological/XYZProduct.lean`, `Stabilizer/ProductCodes/Homological/XYZProductRelations.lean`, `Stabilizer/TopologicalCodes/ChamonTransfer.lean`, `Stabilizer/TopologicalCodes/ChamonCount.lean` (all build). The XYZ product of any three check matrices: qubits, generators, commutation (`form_gen`, from the symmetry of the pairwise overlaps `overlap₁₂`, `overlap₁₃`, `overlap₂₃`), the stabilizer code (`code`) and the count `numLogical_code_add`; the Chamon code `chamon` with `card_qubit_chamon`. The generator map `genMap` and the count of odd cells (`card_check`) give `k + #checks = #qubits + dim R`, `R` the relations among the generators (`numLogical_code_add_card_check`), hence `k = dim R` for the Chamon code (`numLogical_chamon_eq_finrank_relations`). The count `k = 4 gcd(L₁, L₂, L₃)` (`XYZProduct.numLogical_chamon`, hypotheses `L_i ≥ 2` only): the Tanner graph of the cyclic repetition code of length `L` is the cycle `ℤ_{2L}` (`CycleTransfer.axisEquiv`, `sum_adj_mul`), so the relations are the solutions of `X r = Y r = Z r` on the `2L₁ × 2L₂ × 2L₃` torus supported on the odd sites (`XYZProduct.mem_ker_genMap_iff`, `map_ker_genMap`). Generic transfer lemma (`CycleTransfer.finrank_perSol`): for an operator `ψ` and a `ψ`-invariant subspace `W`, the solutions on `ℤ_{2L}` of `r(j+1) + r(j−1) = ψ r(j)` with values in `W` have dimension `2 dim (W ∩ ker D_L(ψ))`, `D_n` the Dickson polynomial of `𝔽₂` (`D_n(x + x⁻¹) = xⁿ + x⁻ⁿ`; `chebD_apply_of_recurrence`). Applied along axes 1 and 2 (on planar solutions `Y = Z` pointwise, `planeSol_inf_ker`), then the kernels of `D_a(Z)` on `ℤ_{2L₃}` are the functions of period `2a`, which meet in those of period `2 gcd` (Bézout, `ker_chebD_inf_ker_chebD`; `finrank_perFun`): `8 gcd` solutions (`finrank_torusSol`). Translation along an axis exchanges the parities, so the odd solutions are half (`finrank_oddSol`). The argument works in characteristic 2 without semisimplicity; it replaces the "propagation along the diagonal" of Bravyi–Leemhuis–Terhal. The **Scope restriction** markers in the docstrings of `XYZProduct.lean` and `XYZProductRelations.lean` predate this count and are superseded by `numLogical_chamon` (those files were not edited).

### BE-15. Panteleev–Kalachev lifted products of expander codes (L)

* **Statements.** Cyclic `ℓ`-lift of a `Δ`-regular graph by a voltage assignment, Tanner code of
  the lift with a local code as a matrix over `F₂[ℤ_ℓ]`, lifted product with `1 + x`: CSS code,
  length, LDPC weights, the lower bound on `k`; distance bounds under the hypothesis that the
  lifted Tanner code and its dual are expanding in PK's sense. The random existence (and hence
  the parameters of E3) is excluded.
* **Source.** §4.3, L557–563; App. L1066–1067. Primary: arXiv:2012.04068, §IV.
* **Target.** `FTQCLean/Stabilizer/Expander/LiftedExpander.lean`.
* **Builds on.** `CSSCode.liftedProduct`, `LinearCode.tannerCode`,
  `SimpleGraph.IsSpectralExpander` (`ForMathlib/Combinatorics/Graphs/ExpanderMixing.lean`).
* **Depends on.** BE-8 (optional).
* **Status.** Partly done: `Stabilizer/Expander/LiftedExpander.lean` (builds). For a finite group `G` generated by one element `s` and any matrix `A` over `F₂[G]`, the lifted product of `A` with `1 + s` has exactly `k = dim ker A(1) + dim ker A(1)ᵀ` logical qubits, `A(1)` the augmentation (`CSSCode.numLogical_groupLiftedProduct_onePlus_eq`): the left kernels of the lifted check matrices are the vectors constant along `G`. Instance: the Tanner check matrix of a `G`-voltage graph with a local code (`tannerLift`, `pkCode`), with `n`, `k`, `k ≥ \|E\| − r\|V\|` and the row and column weights. Distance: `Stabilizer/Expander/LiftedExpander/Distance.lean` (builds) proves the upper half `d ≤ \|G\|` of PK's `d = Θ(ℓ)` (`CSSCode.xDistance_groupLiftedProduct_onePlus_le`, `CSSCode.zDistance_groupLiftedProduct_onePlus_le`, `CSSCode.distance_groupLiftedProduct_onePlus_le`, `LiftedExpander.pkCode_distance_le`): the vector `1` on one row of either block, constant along `G`, is a nontrivial logical operator of weight `\|G\|`. Lower half: `Stabilizer/Expander/LiftedExpander/LowerBound.lean` (builds) proves PK Proposition 2, part 1 (arXiv:2012.04068v2, §V): if `s` generates `G`, `B(A)` is `w`-limited and `B(A)` and `B(A)ᵀ` are `(α, β)`-expanding with `α, β > 0`, then `⌈γℓ⌉ ≤ d`, `γ = min(α/2, αβ/4, α min(β,1)/(4w))` (`CSSCode.le_distance_groupLiftedProduct_onePlus`; core `LiftedExpanderBound.le_hammingNorm_add`, PK Lemma 5 `exists_le_hammingNorm_add_rt`). PK's proof uses `α < 1`; for `α > 1` the code has no logicals, so the two-sided statement needs no such hypothesis, but the one-sided `d_Z`, `d_X` bounds (`CSSCode.le_zDistance_groupLiftedProduct_onePlus`, `CSSCode.le_xDistance_groupLiftedProduct_onePlus`) assume `α ≤ 1`, which is necessary for them. Parts 2–3 of Proposition 2: `Stabilizer/Expander/LiftedExpander/FullRank.lean` (builds), `CSSCode.pk_prop2_part2` (`d_Z ≥ ⌈γℓn⌉` when `ker A(1)ᵀ = 0`), `CSSCode.pk_prop2_part3` (`d_X ≥ ⌈γℓm⌉` when `ker A(1) = 0`), as printed; they follow from the sharper `CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose` and `CSSCode.le_xDistance_groupLiftedProduct_onePlus_of_ker` (constant `min(α/2, αβ/4)`, `β > 0` and one-sided expansion only): when the kernel is trivial every `G`-constant vector is the image of a constant vector, so PK's case 2 cannot occur (`LiftedExpanderBound.le_hammingNorm_add_of_const`). Not formalized: the existence of expanding `A` (PK Prop. 1, Thm. 1). The module docstring of `Stabilizer/Expander/LiftedExpander/Distance.lean` predates this and is superseded. **Scope restriction** and the **Local fix** E19 recorded in `docs/paper-gaps/be21_errata.tex`.

### BE-16. Breuckmann–Eberhardt balanced product codes (L)

* **Statements.** Tanner code on a Cayley graph of a finite group with a cyclic subgroup acting
  freely, balanced product with a cyclic repetition code: length, LDPC weights,
  `k ∈ Θ(n^{4/5})`, `d ∈ Ω(n^{3/5})`, under the hypothesis that the Cayley graphs form a
  spectral-expander family (the LPS Ramanujan property is quoted); the dimension count for the
  non-abelian balanced product of two Tanner codes (`k ∈ Θ(n)`, L605–607).
* **Source.** §4.4, L584–585, L605–607; App. L1085. Primary: arXiv:2012.09271, §§IV–VI.
* **Target.** `FTQCLean/Stabilizer/ProductCodes/BalancedProduct/Codes.lean`.
* **Builds on.** BE-7, BE-8, `LinearCode.tannerCode`, `LeftRightCayley.lean`,
  `ExpanderMixing.lean`.
* **Depends on.** BE-7, BE-8 (BE-11 if the dimension count uses it).
* **Status.** Partly done: `Stabilizer/ProductCodes/BalancedProduct/Codes.lean` (builds). Gross–Tucker in coset coordinates: the quotient of the Cayley graph of `(G, t)` by `H` is a voltage graph whose lift is the Cayley graph (`liftA_tannerLift_quot`); the code `beCode` equals the balanced product over `H` with the cyclic repetition code (`beCode_eq_balancedProduct`), with `n = (\|J\| + r)\|G\|`, `(\|J\| − r)\|G\| ≤ k\|H\| ≤ (\|J\| + r)\|G\|` and bounded weights; the balanced product of two Cayley Tanner codes has `k ≥ (\|J\| − r)(\|J'\| − r')\|G\|` (`card_mul_le_numLogical_cayleyBalanced`). Distance in conditional form: `le_distance_beCode` (`Stabilizer/ProductCodes/BalancedProduct/Distance.lean`, builds), `d ≥ γ\|H\|` from small-set expansion of the Cayley Tanner matrix and its transpose; expander mixing for the Cayley multigraph (`ForMathlib/Combinatorics/Graphs/ExpanderMixingMatrix.lean`, builds). The step from the spectral bound to that small-set expansion: `Stabilizer/ProductCodes/BalancedProduct/Expansion.lean` (builds), `isExpanding_tannerMatrix_cayley`, `isExpanding_tannerMatrix_cayley_transpose`, `le_distance_beCode_of_isSpectralBound`, `le_distance_beCode_of_isSpectralBound'` (`d ≥ γ(Δ, λ, d, d', r)\|H\|`). The exponents `K ∈ Θ(N^{4/5})`, `D ∈ Ω(N^{3/5})` for the source's distance-balanced code: `Stabilizer/ProductCodes/BalancedProduct/Parameters.lean` (builds), `le_hammingNorm_of_horizontal`, `le_zDistance_beCode_of_ker`, `parameters_beBalanced`, `scaling_beBalanced`, assuming independent checks of the quotient Tanner code. The source's subsystem construction for general quotient checks with `\|H\|` odd, and the claim that distance balancing respects it: `Stabilizer/ProductCodes/BalancedProduct/Subsystem.lean` and `Stabilizer/ProductCodes/BalancedProduct/SubsystemBalancing.lean` (both build), `parameters_beSubsystem`, `balancedSplit`, `parameters_beBalancedSubsystem`, `scaling_beBalancedSubsystem`. Not formalized: the LPS Ramanujan property (the spectral bound stays a hypothesis). **Scope restriction** and the **Local fix** E12 recorded in `docs/paper-gaps/be21_errata.tex`.

### BE-17. Small-set-flip decoder for quantum expander codes (L)

* **Statements.** For the hypergraph product of two codes whose Tanner graphs are left and right
  vertex expanders with the constants of the primary source, the small-set-flip decoder
  corrects every error of weight at most `c · min(n_A, n_B)` (adversarial). The local stochastic
  analysis of Fawzi–Grospellier–Leverrier is excluded.
* **Source.** §4.1, L504; §6.3, L776; §6.1, L724. Primary: Leverrier–Tillich–Zémor,
  arXiv:1504.00822, Thm 2; Fawzi–Grospellier–Leverrier, arXiv:1808.03821.
* **Target.** `FTQCLean/Stabilizer/Expander/SmallSetFlip.lean`.
* **Builds on.** `CSSCode.hgp`, `hgpHX_ne_zero_iff_adj`, `tannerGraph`, `CSSCode.hgpSyndrome_eq`.
* **Depends on.** BE-1.
* **Status.** Done (adversarial part): `Stabilizer/Expander/SmallSetFlip.lean`, `Stabilizer/Expander/SmallSetFlip/Local.lean`,
  `Stabilizer/Expander/SmallSetFlip/HGP.lean` (all build). Generic: `SmallSetFlip.decoder` (repeatedly apply the flip of
  a family `𝓕` with the best ratio of syndrome decrease to weight) and
  `add_decoder_mem_of_robust_of_colWeight` (if every error of weight `≤ W` with nonzero syndrome
  has a flip with `\|F\| + c\|H(ε+F)\| ≤ c\|Hε\|`, and every such error with zero syndrome lies in
  `S`, then errors with `(1 + cΔ)\|e\| ≤ W` are corrected into `S`). Expansion: unique neighbours
  (`exists_card_uniqueNbr_ge`, LTZ Lemma 2), distance (`eq_zero_of_mulVec_eq_zero`, LTZ Prop. 3),
  critical generator (`exists_critical_left`, `exists_critical_right`, LTZ Lemma 4), local flip
  (`exists_local_flip`, LTZ Lemma 5, App. B), robustness (`CSSCode.exists_flip_hgp`) and the
  theorem `CSSCode.add_ssfDecoder_hgp`. Stated for two matrices `H₁`, `H₂` (LTZ take one graph
  and its transpose). `X`-errors by exchanging the factors (`Stabilizer/Expander/SmallSetFlip/HGPDual.lean`,
  builds): robustness transfers along relabellings of checks and qubits
  (`SmallSetFlip.robust_submatrix`), the `Z`-check matrix of `hgp H₁ H₂` is the relabelled
  `X`-check matrix of `hgp H₂ H₁` (`CSSCode.hgpHZ_mulVec_eq`), giving `CSSCode.exists_flipX_hgp`
  and `CSSCode.add_ssfDecoderX_hgp` under `IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁`, and both
  error types at once (`CSSCode.add_ssfDecoder_hgp_both`).
  LTZ's Theorem 1 (`\|e\| < w₀`, `Δ_A ≤ Δ_B`) is the case `H₁ = H₂`; the form of the hypotheses
  is recorded in `docs/paper-gaps/be21_errata.tex`. Local stochastic noise with
  a perfect syndrome (`Stabilizer/Expander/SmallSetFlip/Clusters.lean`, `Stabilizer/Expander/SmallSetFlip/Stochastic.lean`, both
  build): `SmallSetFlip.run`, `decoder_eq_sum_run`, the cluster theorem
  `add_decoder_mem_of_sparse`, the graph `checkGraph` and its degree bound, and the threshold
  theorems `SmallSetFlip.sum_decoder_fail_le`, `CSSCode.sum_ssfDecoder_hgp_fail_le`.
  Syndrome errors, deterministic core (`Stabilizer/Expander/SmallSetFlip/NoisyClusters.lean`, builds):
  `SmallSetFlip.exists_add_decoder_noisy_of_sparse`,
  `CSSCode.exists_ssfDecoder_hgp_noisy_of_sparse` (the residual after one round lies, up to a
  stabilizer, on small dense clusters touched by the syndrome errors). Single-shot
  (`FT/Decoding/SmallSetFlip/Witness*.lean`, builds): the witnessed regions of FGL Lemmas 18–19, local
  stochastic of a rate independent of the radius, and the iteration over rounds,
  `SmallSetFlip.residual_rounds_witnessed` (**Scope restriction**).
  Not formalized: the running time.

### BE-18. Bravyi–Poulin–Terhal in `D` dimensions (L)

* **Statements.** Stabilizer codes on `[L]^D` with generators in cubes of side `w`:
  `d ≤ w L^{D−1}` and `k d^{2/(D−1)} ≤ c_D(w) n`.
* **Source.** §3.4, L452. Primary: Bravyi–Poulin–Terhal arXiv:0909.5200; Bravyi–Terhal
  arXiv:0810.1983. Full proof feasible.
* **Target.** `FTQCLean/Stabilizer/TopologicalCodes/BPT/LatticeD.lean`.
* **Builds on.** `Stabilizer/TopologicalCodes/BPT/Correctable.lean`, `Cleaning.lean`, `Tradeoff.lean`,
  `Lattice.lean`.
* **Depends on.** —
* **Status.** Done: `Stabilizer/TopologicalCodes/BPT/LatticeD.lean` and `Stabilizer/TopologicalCodes/BPT/LatticeDTradeoff.lean` (both build). `StabCode.IsLocal` (every generator has support of extent less than `w` in each coordinate), `StabCode.le_mul_pow_of_isLocal` (Bravyi–Terhal: `d ≤ w L^D` on `[L]^{D+1}` when `k ≥ 1`), and `StabCode.numLogical_pow_mul_sq_le` (for `D ≥ 2`: `k^{D−1} d² ≤ (2Dw)² (324 D² w² L^D)^{D−1}`), from correctable cubes of side `2wt` grown while `D·2w(2w(t+1))^{D−1} < d`, two unions of cubes and a remainder of bands. The constant is explicit and not optimized.

### BE-19. Tradeoffs for surface codes (L)

* **Statements.** For the code of a connected combinatorial map (and of bounded cellulations):
  `d² ≤ C n` (Fetaya) and `k d² ≤ C (log k)² n` (Delfosse), with explicit constants.
* **Source.** §3.4, L449–450. Primary: Delfosse arXiv:1301.6588; Fetaya, J. Math. Phys. 53
  (2012) 062202. Full proof feasible (combinatorial).
* **Target.** `FTQCLean/Codes/Quantum/Surface/Tradeoff.lean`.
* **Builds on.** `CombinatorialMap.distance_eq_min_systole`, `numLogical_eq_two_mul_genus`,
  `BoundedSurface.Cellulation.distance_eq`.
* **Depends on.** BE-4 (optional).
* **Status.** Partly done: `Codes/Quantum/Surface/Tradeoff.lean` (builds). The combinatorial systole `CombinatorialMap.systole` equals `d_Z`, and that of the dual map `d_X` (`zDistance_eq_systole`, `xDistance_eq_systole_dual`), so `d = min(sys(G), sys(G*))`. Under the combinatorial Loewner inequality `SystolicProductLe c` (`sys(G) sys(G*) ≤ c n`), `d² ≤ c n` (`sq_le_of_systolicProductLe`, Fetaya); under the combinatorial Gromov inequality `GromovSystolicLe c` (`g sys(G) sys(G*) ≤ c (log g)² n`), `k d² ≤ 2c (log k)² n` (`numLogical_mul_sq_le_of_gromovSystolicLe`, Delfosse). Not formalized: the two systolic inequalities, which are hypotheses (**Scope restriction** recorded in `docs/paper-gaps/be21_errata.tex`); bounded cellulations are not treated. The feasibility estimate "full proof feasible (combinatorial)" was not borne out here: Delfosse's and Fetaya's arguments use the planarity of balls below half the systole, which the library does not have.

### Dependencies

BE-4 → BE-13; BE-5 → BE-7 (optional), BE-9; BE-7 → BE-8, BE-11, BE-16; BE-8 → BE-15
(optional), BE-16; BE-1 → BE-17; BE-2 is identified with a balanced product in BE-8 and a
fiber bundle in BE-9. All other units are independent.

### Feasibility of the cited results

| Result | Full proof | Proposed |
|---|---|---|
| Distance balancing (Hastings; EKZ) | feasible | full (BE-10) |
| Bravyi–Terhal–Leemhuis `[[4n, 2k, 2d]]` | feasible | full (BE-6) |
| Bravyi, Yoder (BBS) | feasible | full (BE-12) |
| Balanced product construction, Künneth for odd `\|G\|` (BE) | feasible | full (BE-7, BE-11) |
| BE codes `Θ(n^{4/5})`, `Ω(n^{3/5})` | needs the LPS Ramanujan property (deep) | construction + parameters under a spectral hypothesis; exponents after distance balancing, for the stabilizer code with independent quotient checks and for the source's subsystem code with `\|H\|` odd (BE-16) |
| Panteleev–Kalachev almost linear distance | random lifts | construction + parameters under PK's expansion hypothesis (BE-15) |
| Hastings–Haah–O'Donnell | random twists | construction + homology only (BE-9) |
| Leverrier–Tillich–Zémor small-set-flip | feasible | adversarial theorem; threshold with a perfect syndrome; single-shot residual law and rounds, crude constants (BE-17) |
| Bravyi–Poulin–Terhal, any `D` | feasible | full (BE-18) |
| Fetaya, Delfosse | feasible | consequences of systolic inequalities taken as hypotheses (BE-19) |
| Chamon `k = 4 gcd` | feasible | full (BE-14) |
| EKZ / Kaufman–Tessler Ramanujan complexes, Guth–Lubotzky, FML, Haah | no (deep geometry or open) | excluded |
| Bravyi–Hastings random products, Bohdanowicz et al., Bacon et al. | no (probabilistic, large) | excluded |
