# Coverage of Trivedi's course notes

**Status.** Working ledger for the formalization of R. Trivedi's notes (NAT3045, Summer 2026:
Preliminaries and Parts 1–3; NAT3045, Summer 2025: the two sets of notes the 2026 course
dropped; NAT7038: Recap, hypergraph product codes, quantum Tanner codes). Sources are in
`References/Trivedi/`. The audit of 2026-12-08 compared every numbered item and every
substantive remark of the notes with the library, by reading the Lean statements. Items not
listed here were found covered, usually in a more general form.

Status values: **open**, **done** (declaration named), **excluded** (reason given).

## Errors in the notes found by the audit

| Place | Printed | Correct | Library | Note |
|---|---|---|---|---|
| Part 1, Thm 2.5 | degenerate iff the matrix `C` has full rank | degenerate iff `rank C < m` | `QCode.isDegenerate_iff_rank_lt` | — |
| Part 1, Prop 3.9 | Hamming code is `[2^r−1, 2^r−r−1, 3]` for all `r` | needs `r ≥ 2` | `binaryHammingCode_hasParams` | — |
| Part 1, Thm 4.3(a) | `−I ∉ S(C)` | fails for `C = 0` | `neg_one_mem_pauliStabilizer_iff` | — |
| Part 1, proof of Thm 4.12 | `|Z(S)| = 4·2^(2n+r)` | `4·2^(n+k)` | `card_normalizer` | — |
| Part 2, §3 | concatenated distance `> d₁d₂` | `≥ d₁d₂` | `StabCode.DistGE.concat` | — |
| Part 2, Thm 6.7 | check weight ≤ max of the classical weights | ≤ sum of a row and a column weight | `rowWeightLe_hgpHX` and its three companions | `trivedi_hgp_check_weight.tex` |
| Part 2, §6.4 | `n_Q = 2n(n−k)` | `n_Q = n² + (n−k)²` | `hgp_self_of_linearIndependent` | `trivedi_hgp_transpose_choice.tex` |
| Part 1, Thm 2.10 | any two codewords | normalized codewords (the proof uses unit norm) | `QCode.DistGE.regionMatrix_eq_of_card_le` | `trivedi_local_indistinguishability_normalization.tex` |
| Part 2, §2.3 | every syndrome has a preimage of weight `≤ d/2` | false in general; a decoder returning a word no heavier than the error suffices | `CSSCode.exists_toMatrix_mulVec_eq_of_two_mul_lt` | `trivedi_css_low_weight_preimage.tex` |
| Part 2, §4.1 | the classical toric codes have distance 4 | `min(4, L)` (only the upper bound is formalized) | `minDist_ofCheck_starCheck_le` | `trivedi_classical_toric_distance.tex` |
| Part 2, §5.6 | rotated code before boundary checks has `d = 2` | `d = 1` (a corner qubit lies in one face) | `distance_rotatedBulkCode` | `trivedi_rotated_bulk_distance.tex` |
| Part 2, Thm 6.7 | `k = k_A k_B + k_Aᵀ k_Bᵀ` | `k_A k_Bᵀ + k_Aᵀ k_B` | `numLogical_toCSS_product` | `trivedi_hgp_logical_count.tex` |
| Part 3, §2 | outcome `−1` of the `ZZ`-measurement protocol gives `R_θ|ψ⟩` | `e^{iθ} R_{−θ}|ψ⟩` | `zz_teleportation_one` | `trivedi_zz_teleportation_phase.tex` |
| Recap, (3.2) | `k/n > 1 − (log₂ Vol − 1)/n` | `k ≥ n − 1 − log₂ Vol` | `LinearCode.varshamov_clog` | `trivedi_varshamov_form.tex` |
| HGP notes, (2.6) | `C₁ ⊗ C₂` as the set of pure tensors | their span | `LinearCode.productCode` | `trivedi_product_code_span.tex` |
| HGP notes, §3.1 | `C_B = Cᵀ` with `k_Q = k²` | `C_B = Cᵀ` gives `k_Q = 0`; `k²` holds for `C_B = C` | `numLogical_hgp_transpose_eq_zero`, `hgp_self_of_linearIndependent` | `trivedi_hgp_transpose_choice.tex` |
| HGP notes, Lemma 3.1 proof | `H = [A Q]`, `P` of size `n × r` | after a column permutation; `P` is `n × (n−r)` | `add_hgpZDecoder_mem_C_Z` | `trivedi_hgp_decoder_matrices.tex` |
| Quantum Tanner notes, §1 | B-edges `((g,10),(gb,11))` | `((g,01),(gb,11))` | `LeftRightCayley.edgesB` | `trivedi_left_right_cayley_edges.tex` |
| Part 3, §1.3 | `(t+1)^L ≥ log T / log(p/p_th)`, `n^{(t+1)^L}` qubits | `(t+1)^L ≥ log(T p_th/ε) / log(p_th/p)`; `n^L` qubits per logical qubit, polylogarithmic overhead | `tvDist_le_of_pow_ge`, `exists_level_tvDist_le_and_card_le` | `trivedi_concatenation_levels.tex` |
| Preliminaries, Def 1.3 | `P_i P_j = δ_ij I`, "positive-definite" | `δ_ij P_i`, positive semidefinite | — | — |
| Preliminaries, Def 1.7 | fidelity as `min |⟨ψ_ρ|ψ_σ⟩|²` over purifications | `max`, unsquared (to agree with Thm 1.8) | — | — |

These are typos or slips with an evident correction; each is handled as a local fix in the
docstring of the declaration concerned. Where the formal statement differs from the printed one,
the note in `docs/paper-gaps/` records the deviation. A row without a note is either a slip in a
proof that no statement inherits, a printed claim whose formal statement follows Gottesman's
book (and carries the book's own erratum, if any), or a Preliminaries item that belongs in
QICLean. Part 3 §2.3, transversal `V` on codes of length `7 (mod 8)`, is recorded in
`trivedi_transversal_v.tex`.

## Units of work

| Unit | Source | Content | Target file | Status |
|---|---|---|---|---|
| T-EXP | NAT7038 Recap §2 (Lemma 2.2); Part 2 Thm 6.9 | spectral expanders, expander mixing lemma, edge count of subgraphs with large minimum degree | `ForMathlib/Combinatorics/ExpanderMixing.lean` | done |
| T-TAN | NAT7038 Recap Def 2.1, Lemma 2.3; Part 2 Def 6.8, Thm 6.10 | Tanner codes, rate bound `r ≥ 2 r_B − 1`, distance bound | `Classical/Tanner.lean` | done |
| P1-A | Part 1 §1, §2 | three-qubit bit-flip code (codewords, encoder, corrects one `X`, fails on `Z₁` and `X₁X₂`, nondegenerate); explicit Shor codewords and their span; Shor corrects single-qubit errors and the channels they span, as named theorems; Thm 2.10 (local indistinguishability) | `Codes/Quantum/Repetition.lean`, `Codes/Quantum/ShorStates.lean`, `Quantum/Code/LocalIndistinguishability.lean` | done |
| P1-B | Part 1 §3, §4 | the `2m`-bit code with `k = 2`, `d = m`; rates of repetition and Hamming codes; classical code as a `Z`-type stabilizer code; GHZ as a stabilizer state; Def 4.6 in multiplicative form; Shor weight-9 logical operators and the syndrome examples | `Codes/Classical/DoubledRepetition.lean`, `Codes/Classical/Rate.lean`, `Stabilizer/OfClassical.lean` (on `CSSCode.zType`), `Stabilizer/GeneratorsMul.lean`, `Codes/Quantum/GHZ.lean` (`GHZ.stab` is `Gadget.catStab`), `Codes/Quantum/ShorLogicals.lean` | done |
| P2-A | Part 2 §1–§3 | additive-not-linear example; quantum Hamming family (Thm 1.8) for all `r`; `StabCode.IsCSS` and "the five-qubit code is not CSS"; Thm 2.4 (CSS correction of `X` and `Z` parts separately); CSS-type logical frame; Hadamard-basis codewords; Shor code as a concatenation | `Codes/Quantum/HammingFamily.lean`, `Stabilizer/CSSGenerators.lean`, `Stabilizer/CSSCorrection.lean`, `Stabilizer/CSSLogical.lean`, `Codes/Quantum/CSSExamples.lean` | done |
| P2-B | Part 2 §4–§5 | toric code on lattice coordinates and its identification with the product form; the classical codes `[2L², L²+1, 4]`; rectangular planar code `[[2L², 1, L]]`; all-smooth lattice has `k = 0`; holes give `k = m + 1`; rotated code `[[L², 1, L]]` and the `k = 2L − 1`, `d = 2` code before the boundary checks | `Codes/Quantum/CSSReindex.lean`, `Codes/Quantum/ToricLattice.lean`, `Codes/Quantum/Planar.lean`, `Codes/Quantum/Rotated.lean` | done |
| P2-C | Part 2 §6.1–§6.2 | chain complexes over `F₂`, homology and cohomology, `H₁ ≅` logical `Z`, the product complex and Thm 6.6 as an isomorphism; product code `C₁ ⊗ C₂` and identity (2.8) of the NAT7038 notes | `Stabilizer/ChainComplex.lean` (bridged to `BasedComplex` of `Stabilizer/Homological.lean`: `BasedComplex.toF2Complex`, `BasedComplex.betti_succ_eq_finrank_homology`), `Classical/ProductCode.lean` | done |
| HR-A | NAT7038 Recap §3–§5; Part 2 §6.3–§6.4 | bit-flip decoder and Thm 5.1 (parallel decoding); Varshamov form of the Gilbert–Varshamov bound; good LDPC codes from a Ramanujan family (hypothesis: Lemma 3.1, stated in the notes without proof); the final code `[[n², k², ≥ d]]` with bounded check weight | `Classical/Varshamov.lean`, `Classical/GoodLDPC.lean`, `Classical/TannerDecoding.lean`, `Stabilizer/QuantumExpander.lean` | done |
| HR-B | NAT7038 HGP notes §3 | Lemma 3.1: a decoder for the hypergraph product from a classical decoder | `Stabilizer/HGPDecoder.lean`, `Stabilizer/QuantumExpanderDecoder.lean`, `Stabilizer/HGPTannerGraph.lean` | done |
| HR-C | NAT7038 quantum Tanner notes | left–right Cayley complex, `|Q(v)| = |A||B|`, the code, Thm 1.1 (the construction is a CSS code), the rate bound (2.2); the notes' sections on distance and decoding are unwritten | `ForMathlib/Combinatorics/LeftRightCayley.lean`, `Stabilizer/QuantumTanner.lean` | done |
| P3-A | Part 3 §2; 2025 notes on magic states | `e^{iθ} I` is Clifford; `eᵀe = 1` for self-dual `k = 1` and transversal `H` as logical `H`; `[[4,2,2]]`: `H^{⊗4}` is `SWAP ∘ H ⊗ H`; one-ancilla Pauli measurement; cat state, its stabilizer, cat-state measurement identity, effect of `X`, `Y`, `Z` errors on the cat; `[[5,1,3]]` syndrome example; `ZZ`-measurement teleportation of `R_θ`; the state `|M⟩` and `V = e^{−iπ/4} S X` | `FT/CatState.lean`, `FT/PauliMeasurement.lean`, `FT/TransversalExtras.lean`, `FT/MagicM.lean`, `FT/FiveQubitSyndrome.lean`; global phases are `Universality.phase_mem_clifford` (`FT/UniversalityGeneral.lean`) | done |
| P3-B | Part 3 §1.2–§1.3, §2.2–§2.4 | fault-tolerance conditions for gate, preparation, measurement and error-correction gadgets; good extended rectangle ⇒ correct rectangle; passage from the ideal to the unitary decoder; Shor error correction for `t = 1`; Steane error correction for CSS codes; choice of level and overhead for general `t` | `FT/Gadget/Conditions.lean`, `ExRec.lean`, `UnitaryDecoder.lean`, `ShorEC.lean`; Steane error correction is `Gadget.SteaneEC` (`FT/Gadgets.lean`); level and overhead in `FT/GenericThreshold.lean` | done (see open items) |
| BPT | Part 2 §6 intro (quoted); Bravyi–Poulin–Terhal, arXiv:0909.5200; Bravyi–Terhal, arXiv:0810.1983 | correctable regions, cleaning lemma, union and expansion lemmas, `k ≤ |C|`, and for stabilizer codes on the `L × L` grid with generators in `w × w` squares: `k d² ≤ 5184 w⁴ n` and `d ≤ w L` | `Stabilizer/BPT/Correctable.lean`, `Cleaning.lean`, `Tradeoff.lean`, `Lattice.lean` | done (stabilizer codes, two dimensions, open boundary) |
| UNIV | Part 3 (quoted); Gottesman Thm 6.9; Nielsen–Chuang §4.5 | every unitary on `n` qubits is a limit of phases times products of `H`, `S`, `CNOT`, `T`; `SU(2ⁿ)` lies in the closure of any closed group containing the Clifford group and `T` | `FT/Universality.lean`, `FT/UniversalityGeneral.lean`; registers of any dimension in `FT/UniversalityQudit.lean` | done for `T`, and Thm 6.9 when the extra gate acts on one qubit; Thm 6.9 for a multi-qubit extra gate and Solovay–Kitaev are open |
| QI | Preliminaries | belongs in QICLean: Uhlmann (vector form, and the upper bound in Thm 1.8), properties of fidelity, Thm 1.9, Fuchs–van de Graaf, classical Holevo–Helstrom, Thm 1.13 assembled, induced trace norm of channels, diamond norm and its properties, the telescoping bound | QICLean: `Channel/Distance/InducedTraceNorm.lean`, `DiamondNorm.lean`, `Fidelity.lean`, `PositiveInducedTraceNorm.lean`, `DiamondNormTensor.lean`, `DiamondNormHermitian.lean`, `Channel/POVM/Helstrom.lean`, `PVM.lean`, `FuchsCaves.lean` | done (see open items) |

## Excluded

| Item | Reason |
|---|---|
| Part 1 §1.1–1.2 explicit recovery circuits `U`, `E_X`, `E_Z` with ancillas | The library states recovery by Kraus families; the circuit pictures carry no further statement. Reconsider when a circuit layer exists |
| Part 2 §5.5 topological rules (i)–(iv) | Stated informally in the notes, without a definition of the class of lattices they apply to |
| Part 2 §6.3 and Recap §4, random regular graphs have `λ₂ ≲ 2√(Δ−1)`; Recap Lemma 3.1, Ramanujan graphs exist | Quoted without proof; enters as a hypothesis |
| Part 3 remark, Clifford circuits of `O(n²/log n)` gates | Quoted without proof |

## Left open inside finished units

| Item | State |
|---|---|
| Part 2 §5.5: distance of planar codes with holes | single removed face: exact `X`, `Z` and code distance (`PlanarHole.distance_planarHoleCode_singleton`); rectangular hole `planarRectHoleCode` (Fig. 5): logical pair and upper bounds `d_X ≤ min (a₀ + 1) (m − a₀ − a_x)`, `d_Z ≤ 2(a_x + 1) + 2(a_y + 1)`; `k = 2` and exact distances `d_X = min (a₀ + 1) (m − a₀ − a_x)`, `d_Z = min (n + 1) zLoopMin` with the loop opened onto a nearby smooth boundary (`PlanarHole.RectHole.distance_planarRectHoleCode`, `FTQCLean/Codes/Quantum/PlanarHoles.lean`); open: several holes (`k = m + 1`, §5.3) |
| Part 2 Def 6.1: complexes of general dimension | done in `FTQCLean/Stabilizer/ChainComplexGeneral.lean` (`F2ChainComplex`: homology, cohomology, dual complex with `dualHomologyEquiv`, CSS code `toCSS` of three consecutive terms, `F2Complex.toChainComplex`); bridged by `F2ChainComplex.toBasedComplex`; double dual as an isomorphism of complexes `F2ChainComplex.dualDualIso` (not an equality, since `Fin.rev_rev` is propositional), compatible with `dualHomologyEquiv` (`F2ChainComplex.dualDualIso_homologyEquiv_trans`, naturality `F2ChainComplex.Iso.dualHomologyEquiv_trans`); open: one universe for all terms |
| Part 3 §2.3: transversal `V` as logical `V` | done in `FTQCLean/FT/TransversalV.lean`: on doubly even CSS codes `V^{⊗n}` is `V_L` for `n ≡ 1 (mod 8)` and `V̄_L = e^{iπ/4} S_L† X_L` for `n ≡ 7 (mod 8)`; on the Steane code `V^{⊗7}` acts as `V̄_L` and `V̄^{⊗7}` as `V_L` (Local fix in the module docstring) |
| Part 3 §1.3: simulation of the encoded circuit by the effective one | in the Kraus-family model, hypothesis `sim` of `LevelReduction.ofExRec`; at circuit level, derived from the fault-free logical action of the fragments (`FTQCLean.Tower.Gadgets.IsLogical.simRel`, `FT/Tower/Noiseless/`) |
| Part 3 §2.2: Shor error correction for non-Pauli faults | done at gate level in Hilbert space: the Shor EC circuit (cat-state measurements of generators, `(t + 1)²` rounds, transversal correction), with trace-preserving CP faults at every location including the cat preparation and the same faults for all records, is a trace-preserving gadget over all records of the cat readouts (`PauliFrame.AncCircuit.isTPGadget_shor`, `shorGadget_tp`) satisfying `FT.IsFTEC t` for the code register of every frame of least weight (`PauliFrame.AncCircuit.shorGadget_isFTEC`, `FTQCLean/FT/HilbertShorECGadget.lean`), from the branchwise conditions through `FT.isFTEC_of_isFTECH` (`FTQCLean/FT/Gadget/BranchwiseEC.lean`); unconditional for every stabilizer code with normalized ideal cats (`exists_shorGadget_isFTEC`); the round-level `FT.ShorEC.isFTEC` (`FTQCLean/FT/Gadget/ShorTP.lean`) remains for Pauli faults; open: the cat preparation must be trace preserving, so a cat verified by postselection enters only through its frame realization, not as a postselected gadget |
| Part 3 §2.3: preparation as an `IsFTPrep` instance | done: `FT.ShorPrep.isFTPrep` (`FTQCLean/FT/Gadget/ShorTP.lean`) is the full `IsFTPrep 1`, for Pauli faults at the level of rounds; the stabilizer of `\|0̄⟩` with a frame exists for every code (`StabCode.Frame.exists_prepStab`); postselection: `FT.IsFTPrepPost` (`FTQCLean/FT/Gadget/PostselectedPrep.lean`) states the conditions conditioned on acceptance, implied by `IsFTPrep` for a trace-preserving decoder and a unit ideal state (`FT.IsFTPrep.isFTPrepPost`), with the conditioned correct rectangle `FT.IsFTPrepPost.rec_correct`; the verified cat state is an instance in the frame model with `t = 1` (`FT.CatCheck.isFTPrepPost`); open: the verified cat under gate-level CP faults, and level reduction (exRec counting, threshold) with postselected gadgets, whose acceptance probability must be renormalized |
| Part 3 §1.3 and §2.1–2.3: one level for a distance-3 code | done for chains of transversal gates (`FTQCLean/FT/Gadget/DistThreeChain.lean`, `SteaneChain.lean`): stabilizer register with unitary decoder (`StabCode.Frame.unitaryReg`), transversal gates `IsFTGate 1` (`FT.IsTransversalGate.isFTGate`), transversal measurement `IsFTMeas 1` given a classical decoder correcting one error (`FT.isFTMeas_transversalMeasGadget`), assembled into `FT.distThreeGadgets` and `FT.distThree_levelReduces` (rate `C(A, 2) p²`); on the Steane code with no remaining hypothesis (`Steane713.levelReduces`, `levelReduces_clifford` for transversal `H`, `S`, `totalVariationDistance_out_ideal_le`); open: two-block gates (`CNOT`) need a chain on several blocks (`CodeReg.pi`), and non-Clifford gates need magic-state gadgets |
| Part 3 §1.3: the threshold for `k` levels on concatenated codes | done at circuit level for `t = 1`: `FTQCLean.Tower.Gadgets.toleratesRate_iterate` and `totalVariationDistance_out_ideal_le_iterate` (`FT/Tower/Threshold.lean`) hold for every well-formed circuit and every level, under six hypotheses on the fixed fragments (`IsWellFormed`, `IsFT`, `IsFrameLogical`, `IsTracked`, `IsLogical`, `IsLogical.SupportedIn`); all six are proved for the Steane gadgets of `FT/Tower/Steane/`, giving `FTQCLean.Tower.Steane.steane_toleratesRate` for every rate `p < 1/183921` and `totalVariationDistance_out_ideal_le` with bound `|C₀| p (183921 p)^(2^l − 1)`, with no remaining hypothesis; open: general `t`, other codes. The level count and overhead for a tower of reducing levels are `tvDist_le_of_pow_ge` and `exists_level_tvDist_le_and_card_le` (`FT/GenericThreshold.lean`) |
