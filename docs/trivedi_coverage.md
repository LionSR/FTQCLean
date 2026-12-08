# Coverage of Trivedi's course notes

**Status.** Working ledger for the formalization of R. Trivedi's notes (NAT3045, Summer 2026:
Preliminaries and Parts 1–3; NAT3045, Summer 2025: the two sets of notes the 2026 course
dropped; NAT7038: Recap, hypergraph product codes, quantum Tanner codes). Sources are in
`References/Trivedi/`. The audit of 2026-12-08 compared every numbered item and every
substantive remark of the notes with the library, by reading the Lean statements. Items not
listed here were found covered, usually in a more general form.

Status values: **open**, **done** (declaration named), **excluded** (reason given).

## Errors in the notes found by the audit

| Place | Printed | Correct | Library |
|---|---|---|---|
| Part 1, Thm 2.5 | degenerate iff the matrix `C` has full rank | degenerate iff `rank C < m` | `QCode.isDegenerate_iff_rank_lt` |
| Part 1, Prop 3.9 | Hamming code is `[2^r−1, 2^r−r−1, 3]` for all `r` | needs `r ≥ 2` | `binaryHammingCode_hasParams` |
| Part 1, Thm 4.3(a) | `−I ∉ S(C)` | fails for `C = 0` | `neg_one_mem_pauliStabilizer_iff` |
| Part 1, proof of Thm 4.12 | `|Z(S)| = 4·2^(2n+r)` | `4·2^(n+k)` | `card_normalizer` |
| Part 2, §3 | concatenated distance `> d₁d₂` | `≥ d₁d₂` | `StabCode.DistGE.concat` |
| Part 2, Thm 6.7 | check weight ≤ max of the classical weights | ≤ sum of a row and a column weight | `rowWeightLe_hgpHX` and its three companions |
| Part 2, §6.4 | `n_Q = 2n(n−k)` | `n_Q = n² + (n−k)²` | — |
| Preliminaries, Def 1.3 | `P_i P_j = δ_ij I`, "positive-definite" | `δ_ij P_i`, positive semidefinite | — |
| Preliminaries, Def 1.7 | fidelity as `min |⟨ψ_ρ|ψ_σ⟩|²` over purifications | `max`, unsquared (to agree with Thm 1.8) | — |

These are typos or slips with an evident correction; each is handled as a local fix in the
docstring of the declaration concerned.

## Units of work

| Unit | Source | Content | Target file | Status |
|---|---|---|---|---|
| T-EXP | NAT7038 Recap §2 (Lemma 2.2); Part 2 Thm 6.9 | spectral expanders, expander mixing lemma, edge count of subgraphs with large minimum degree | `ForMathlib/Combinatorics/ExpanderMixing.lean` | done |
| T-TAN | NAT7038 Recap Def 2.1, Lemma 2.3; Part 2 Def 6.8, Thm 6.10 | Tanner codes, rate bound `r ≥ 2 r_B − 1`, distance bound | `Classical/Tanner.lean` | done |
| P1-A | Part 1 §1, §2 | three-qubit bit-flip code (codewords, encoder, corrects one `X`, fails on `Z₁` and `X₁X₂`, nondegenerate); explicit Shor codewords and their span; Shor corrects single-qubit errors and the channels they span, as named theorems; Thm 2.10 (local indistinguishability) | `Codes/Quantum/Repetition.lean`, `Codes/Quantum/ShorStates.lean`, `Quantum/Code/LocalIndistinguishability.lean` | open |
| P1-B | Part 1 §3, §4 | the `2m`-bit code with `k = 2`, `d = m`; rates of repetition and Hamming codes; classical code as a `Z`-type stabilizer code; GHZ as a stabilizer state; Def 4.6 in multiplicative form; Shor weight-9 logical operators and the syndrome examples | `Codes/Classical/DoubledRepetition.lean`, `Stabilizer/OfClassical.lean`, `Stabilizer/GeneratorsMul.lean` | open |
| P2-A | Part 2 §1–§3 | additive-not-linear example; quantum Hamming family (Thm 1.8) for all `r`; `StabCode.IsCSS` and "the five-qubit code is not CSS"; Thm 2.4 (CSS correction of `X` and `Z` parts separately); CSS-type logical frame; Hadamard-basis codewords; Shor code as a concatenation | `Codes/Quantum/Hamming.lean`, `Stabilizer/CSSCorrection.lean`, `Stabilizer/CSSLogical.lean` | open |
| P2-B | Part 2 §4–§5 | toric code on lattice coordinates and its identification with the product form; the classical codes `[2L², L²+1, 4]`; rectangular planar code `[[2L², 1, L]]`; all-smooth lattice has `k = 0`; holes give `k = m + 1`; rotated code `[[L², 1, L]]` and the `k = 2L − 1`, `d = 2` code before the boundary checks | `Codes/Quantum/ToricLattice.lean`, `Codes/Quantum/Planar.lean`, `Codes/Quantum/Rotated.lean` | open |
| P2-C | Part 2 §6.1–§6.2 | chain complexes over `F₂`, homology and cohomology, `H₁ ≅` logical `Z`, the product complex and Thm 6.6 as an isomorphism; product code `C₁ ⊗ C₂` and identity (2.8) of the NAT7038 notes | `Stabilizer/ChainComplex.lean`, `Classical/ProductCode.lean` | open |
| HR-A | NAT7038 Recap §3–§5; Part 2 §6.3–§6.4 | bit-flip decoder and Thm 5.1 (parallel decoding); Varshamov form of the Gilbert–Varshamov bound; good LDPC codes from a Ramanujan family (hypothesis: Lemma 3.1, stated in the notes without proof); the final code `[[n², k², ≥ d]]` with bounded check weight | `Classical/TannerDecoding.lean`, `Classical/GoodLDPC.lean`, `Stabilizer/QuantumExpander.lean` | open |
| HR-B | NAT7038 HGP notes §3 | Lemma 3.1: a decoder for the hypergraph product from a classical decoder | `Stabilizer/HGPDecoder.lean` | open |
| HR-C | NAT7038 quantum Tanner notes | Cayley graphs, left–right Cayley complex, `|Q(v)| = Δ²`, the code, Thm 1.1, the rate bound | `Stabilizer/QuantumTanner.lean` | open |
| P3-A | Part 3 §2; 2025 notes on magic states | `e^{iθ} I` is Clifford; `eᵀe = 1` for self-dual `k = 1` and transversal `H` as logical `H`; `[[4,2,2]]`: `H^{⊗4}` is `SWAP ∘ H ⊗ H`; one-ancilla Pauli measurement; cat state, its stabilizer, cat-state measurement identity, effect of `X`, `Y`, `Z` errors on the cat; `[[5,1,3]]` syndrome example; `ZZ`-measurement teleportation of `R_θ`; the state `|M⟩` and `V = e^{−iπ/4} S X` | `FT/CatState.lean`, `FT/PauliMeasurement.lean`, `FT/TransversalExtras.lean`, `FT/MagicM.lean` | open |
| P3-B | Part 3 §1.2–§1.3, §2.2–§2.4 | fault-tolerance conditions for gate, preparation, measurement and error-correction gadgets; good extended rectangle ⇒ correct rectangle; passage from the ideal to the unitary decoder; Shor error correction for `t = 1`; Steane error correction for CSS codes; choice of level and overhead for general `t` | `FT/Gadget/*.lean` | open |
| QI | Preliminaries | belongs in QICLean: Uhlmann (vector form, and the upper bound in Thm 1.8), properties of fidelity, Thm 1.9, Fuchs–van de Graaf, classical Holevo–Helstrom, Thm 1.13 assembled, induced trace norm of channels, diamond norm and its properties, the telescoping bound | QICLean | open |

## Excluded

| Item | Reason |
|---|---|
| Part 1 §1.1–1.2 explicit recovery circuits `U`, `E_X`, `E_Z` with ancillas | The library states recovery by Kraus families; the circuit pictures carry no further statement. Reconsider when a circuit layer exists |
| Part 2 §5.5 topological rules (i)–(iv) | Stated informally in the notes, without a definition of the class of lattices they apply to |
| Part 2 §6 intro, `k d² = O(n)` | Quoted without proof (Bravyi–Poulin–Terhal); separate target with the paper as source |
| Part 2 §6.3 and Recap §4, random regular graphs have `λ₂ ≲ 2√(Δ−1)`; Recap Lemma 3.1, Ramanujan graphs exist | Quoted without proof; enters as a hypothesis |
| Part 3 remark, Clifford circuits of `O(n²/log n)` gates | Quoted without proof |
| Part 3, universality of `{H, S, CNOT, R_{π/4}}` | Quoted without proof; Gottesman §15.1 (Solovay–Kitaev) is the source to follow |
