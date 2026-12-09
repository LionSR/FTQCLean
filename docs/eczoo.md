# FTQCLean and the Error Correction Zoo

This file is generated from `docs/eczoo_links.yml` by
`python3 tools/eczoo_check.py <eczoo_data checkout> --write-md`; edit the YAML, not this
file. It links the code definitions of the library to entries of Victor V. Albert's
[Error Correction Zoo](https://errorcorrectionzoo.org). Only the Zoo identifier, the entry
name and its URL are used here; the Zoo text itself is licensed CC BY-SA and is not copied.

Relation of the Lean definition to the Zoo entry: **same** (the same code), **equivalent**
(a different presentation, proved equivalent to the Zoo code by an explicit Clifford map),
**instance** (one member of the Zoo family), **family** (the Lean family is the Zoo family),
**special-case** (a proper subfamily), **generalization** (the Lean family contains the Zoo
code or family).
*Docstring* says whether the docstring of the Lean definition carries the Zoo link already
(`edited`) or not yet (`pending`: the file is shared with ongoing work or imported by many
modules).

118 links to 87 Zoo entries: 27 same, 1 equivalent, 25 instance, 48 family, 14 special-case, 3 generalization.

## Linked entries

### Small quantum codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [[[7,1,3]] Steane code](https://errorcorrectionzoo.org/c/steane) (`steane`) | same | `Steane713.code`<br>Codes/Quantum/Small.lean | parameters [[7,1,3]]: `Steane713.numLogical_code`, `Steane713.distance_code`<br>self-dual CSS: `Steane713.isSelfDual`<br>transversal H, S and CNOT: `Steane713.map_codeSpace_transversalH`, `Steane713.map_codeSpace_transversalS`, `Steane713.map_codeSpace_transversalCNOT` | pending |
| [[[7,1,3]] Steane code](https://errorcorrectionzoo.org/c/steane) (`steane`) | same | `ColorCode2D.tri7`<br>Stabilizer/ColorCode.lean | the triangular 4.8.8/6.6.6 color code with 7 qubits is the Steane code: `ColorCode2D.tri7_toCSSCode_eq_steane`<br>parameters [[7,1,3]]: `ColorCode2D.tri7_card`, `ColorCode2D.tri7_numLogical`, `ColorCode2D.tri7_distance`<br>transversal H and S: `ColorCode2D.tri7_transversalH`, `ColorCode2D.tri7_transversalS` | pending |
| [[[9,1,3]] Shor code](https://errorcorrectionzoo.org/c/shor_nine) (`shor_nine`) | same | `Shor913.code`<br>Codes/Quantum/Small.lean | parameters [[9,1,3]]: `Shor913.numLogical_code`, `Shor913.distance_code`<br>corrects every single-qubit Pauli error (Hilbert-space form): `Shor913.corrects_pauli_weight_le_one` | pending |
| [Projective-plane surface code](https://errorcorrectionzoo.org/c/real_projective_plane) (`real_projective_plane`) | instance | `ShorProjectivePlane.code`<br>Codes/Quantum/ShorProjectivePlane.lean | the Shor code as a surface code on a cellulation of the projective plane: `ShorProjectivePlane.code_eq_shor`<br>k = 1, d = 3: `ShorProjectivePlane.numLogical_code`, `ShorProjectivePlane.distance_code` | edited |
| [[[4,2,2]] Four-qubit code](https://errorcorrectionzoo.org/c/stab_4_2_2) (`stab_4_2_2`) | same | `Code422.code`<br>Codes/Quantum/Small.lean | parameters [[4,2,2]]: `Code422.numLogical_code`, `Code422.distance_code`<br>transversal H and CNOT preserve the code space: `Code422.map_codeSpace_transversalH`, `Code422.map_codeSpace_transversalCNOT` | pending |
| [[[5,1,3]] Five-qubit perfect code](https://errorcorrectionzoo.org/c/stab_5_1_3) (`stab_5_1_3`) | same | `FiveQubit513.cyclic`<br>Codes/Quantum/Small.lean | parameters [[5,1,3]] of the cyclic presentation XZZXI: `FiveQubit513.numLogical_cyclic`, `FiveQubit513.distance_cyclic` | pending |
| [[[5,1,3]] Five-qubit perfect code](https://errorcorrectionzoo.org/c/stab_5_1_3) (`stab_5_1_3`) | equivalent | `FiveQubit513.ofGF4`<br>Codes/Quantum/Small.lean | parameters [[5,1,3]] of the GF(4) presentation: `FiveQubit513.numLogical_ofGF4`, `FiveQubit513.distance_ofGF4`<br>a different stabilizer group from the cyclic one, carried onto it by swapping qubits 2 and 3 and applying S H on both: `FiveQubit513.hat_ofGF4_ne_hat_cyclic`, `FiveQubit513.hat_map_equivalenceAut`, `FiveQubit513.isEquivalent_ofGF4_cyclic` | pending |
| [[[6,2,2]] C\_6 code](https://errorcorrectionzoo.org/c/stab_6_2_2) (`stab_6_2_2`) | same | `KnillC6.code`<br>Codes/Quantum/KnillC4C6.lean | parameters [[6,2,2]]: `KnillC6.numLogical_code`, `KnillC6.distance_code` | edited |
| [Quantum repetition code](https://errorcorrectionzoo.org/c/quantum_repetition) (`quantum_repetition`) | instance | `BitFlip3.stab`<br>Codes/Quantum/Repetition.lean | one logical qubit: `BitFlip3.numLogical_stab`<br>corrects single bit flips; majority-vote recovery: `BitFlip3.corrects_bitFlipErrors`, `BitFlip3.isQECCWith_majorityDecoder` | pending |
| [Quantum repetition code](https://errorcorrectionzoo.org/c/quantum_repetition) (`quantum_repetition`) | instance | `BitFlip3.code`<br>Stabilizer/ConcatDecoding.lean | three-qubit bit-flip and phase-flip codes, one logical qubit each: `BitFlip3.numLogical_code`, `PhaseFlip3.numLogical_code`<br>distance 1 as stabilizer codes; correct single X (resp. Z) errors: `BitFlip3.distance_code`, `BitFlip3.correctsPaulis_singleX`, `PhaseFlip3.correctsPaulis_singleZ`<br>the bit-flip code is the Z-type CSS code of the classical repetition code; the phase-flip code is its dual: `CodeRelations.bitFlip3_css_eq_zType_repetitionCode`, `CodeRelations.bitFlip3_code_eq_toStabCode_zType_repetitionCode`, `CodeRelations.phaseFlip3_css_eq_dual_zType_repetitionCode` | pending |
| [((5,6,2)) qubit code](https://errorcorrectionzoo.org/c/qubit_5_6_2) (`qubit_5_6_2`) | same | `Code562.code`<br>Stabilizer/CWS.lean | parameters ((5,6,2)): `Code562.hasParams`, `Code562.distance_eq_two` | edited |
| [[[3, 1, 3;2]] EA code](https://errorcorrectionzoo.org/c/ea_3_1_3-2) (`ea_3_1_3-2`) | same | `EA3132.code`<br>Stabilizer/EAQECC.lean | parameters [[3,1,3;2]]: `EA3132.numLogical_code`, `EA3132.ebits_code`, `EA3132.distance_code` | edited |

### Concatenated codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Concatenated qubit code](https://errorcorrectionzoo.org/c/qubit_concatenated) (`qubit_concatenated`) | family | `StabCode.concat`<br>Stabilizer/Concatenation.lean | number of logical qubits of a concatenation: `StabCode.numLogical_concat`<br>distance at least the product of the distances: `StabCode.mul_distance_le_distance_concat` | pending |
| [Concatenated qubit code](https://errorcorrectionzoo.org/c/qubit_concatenated) (`qubit_concatenated`) | instance | `FiveQubit513.code125`<br>Stabilizer/ConcatFiveQubit.lean | the five-qubit code concatenated two and three times: [[25,1,9]] and [[125,1,27]]: `FiveQubit513.distance_code25`, `FiveQubit513.numLogical_code125`, `FiveQubit513.distance_code125` | edited |
| [Concatenated qubit code](https://errorcorrectionzoo.org/c/qubit_concatenated) (`qubit_concatenated`) | instance | `KnillC4C6.code`<br>Codes/Quantum/KnillC4C6.lean | Knill's C4/C6 concatenated code: two logical qubits, distance 4: `KnillC4C6.numLogical_code`, `KnillC4C6.distance_code` | edited |
| [Concatenated qubit code](https://errorcorrectionzoo.org/c/qubit_concatenated) (`qubit_concatenated`) | instance | `BinaryHamming.ykCode`<br>Codes/Quantum/BinaryHamming.lean | Yamasaki-Koashi concatenated quantum Hamming codes: logical qubits and distance >= 3^L: `BinaryHamming.numLogical_ykCode`, `BinaryHamming.distGE_ykCode` | edited |

### Quantum Hamming codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [[[2^r-1, 2^r-2r-1, 3]] quantum Hamming code](https://errorcorrectionzoo.org/c/quantum_hamming_css) (`quantum_hamming_css`) | family | `BinaryHamming.css`<br>Codes/Quantum/BinaryHamming.lean | parameters [[2^r-1, 2^r-2r-1, 3]]: `BinaryHamming.numLogical_css`, `BinaryHamming.distance_css`<br>transversal H: `BinaryHamming.mapAut_transversalH` | edited |
| [[[15, 7, 3]] quantum Hamming code](https://errorcorrectionzoo.org/c/stab_15_7_3) (`stab_15_7_3`) | same | `FTQCLean.Tower.Hamming.Q15.code`<br>FT/Tower/Hamming/Q15Code.lean | the [[15,7,3]] member r = 4 with an explicit logical basis (via BinaryHamming.css): `BinaryHamming.numLogical_css`, `BinaryHamming.distance_css` | pending |
| [Perfect quantum code](https://errorcorrectionzoo.org/c/quantum_perfect) (`quantum_perfect`) | special-case | `Matrix.IsHammingMatrix.quantumHamming`<br>Codes/Quantum/HammingFamily.lean | GF(4) quantum Hamming codes [[(4^r-1)/3, (4^r-1)/3-2r, 3]]: `Matrix.IsHammingMatrix.numLogical_quantumHamming_add`, `Matrix.IsHammingMatrix.distance_quantumHamming` | edited |
| [Perfect quantum code](https://errorcorrectionzoo.org/c/quantum_perfect) (`quantum_perfect`) | special-case | `GF4Hamming.code`<br>Stabilizer/PrimePower.lean | GF(4) quantum Hamming codes [[(4^r-1)/3, (4^r-1)/3-2r, 3]], nondegenerate: `GF4Hamming.hasParams_code`, `GF4Hamming.not_isDegenerate_code` | edited |

### Quantum Reed-Muller and triorthogonal codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Quantum Reed-Muller (RM) code](https://errorcorrectionzoo.org/c/quantum_reed_muller) (`quantum_reed_muller`) | family | `quantumReedMuller`<br>Codes/Quantum/ReedMuller.lean | number of logical qubits of QRM(r1, r2, m): `numLogical_quantumReedMuller_add`<br>distance min(2^(r1+1), 2^(r2+1)), exact when r1 + r2 + 1 < m: `distance_quantumReedMuller_ge`, `distance_quantumReedMuller` | pending |
| [[[15,1,3]] quantum RM code](https://errorcorrectionzoo.org/c/stab_15_1_3) (`stab_15_1_3`) | same | `QRM15`<br>Codes/Quantum/ReedMuller.lean | parameters [[15,1,3]] (X-distance 7, Z-distance 3): `QRM15.numLogical_eq`, `QRM15.distance_eq`, `QRM15.xDistance_eq`, `QRM15.zDistance_eq`<br>transversal T and CCZ: `QRM15.map_codeSpace_transversalT`, `QRM15.transversalCCZ_logical`<br>the CSS code of a triorthogonal matrix (all-ones row and four coordinate rows): `CodeRelations.qrm15Triorthogonal_toCSSCode`<br>15-to-1 distillation threshold in (0.141, 0.142): `BravyiKitaevThresholds.bk15Threshold_mem`, `BravyiKitaevThresholds.distill15Step_bk15Threshold` | pending |
| [[[15,1,3]] quantum RM code](https://errorcorrectionzoo.org/c/stab_15_1_3) (`stab_15_1_3`) | same | `ColorCode3D.tetra15`<br>Stabilizer/ColorCode.lean | the tetrahedral 3D color code with 15 qubits is QRM15: `ColorCode3D.tetra15_toCSSCode_eq_QRM15`<br>parameters [[15,1,3]]; transversal T: `ColorCode3D.tetra15_numLogical`, `ColorCode3D.tetra15_distance`, `ColorCode3D.tetra15_map_codeSpace_transversalT` | pending |
| [[[8,3,2]] Smallest interesting color code](https://errorcorrectionzoo.org/c/stab_8_3_2) (`stab_8_3_2`) | same | `quantumReedMuller_0_1_3`<br>Codes/Quantum/ReedMuller.lean | parameters [[8,3,2]]: `numLogical_quantumReedMuller_0_1_3`, `distance_quantumReedMuller_0_1_3`<br>transversal alternating T (logical CCZ): `Cube832.map_codeSpace_transversalAltT` | pending |
| [[[8,3,2]] Smallest interesting color code](https://errorcorrectionzoo.org/c/stab_8_3_2) (`stab_8_3_2`) | same | `ColorCode3D.cube8`<br>Stabilizer/ColorCode.lean | the cube 3D color code is QRM(0,1,3): `ColorCode3D.cube8_toCSSCode_eq_quantumReedMuller`<br>parameters [[8,3,2]]; transversal alternating T: `ColorCode3D.cube8_numLogical`, `ColorCode3D.cube8_distance`, `ColorCode3D.cube8_map_codeSpace_transversalAltT` | pending |
| [[[16,6,4]] Tesseract color code](https://errorcorrectionzoo.org/c/stab_16_6_4) (`stab_16_6_4`) | same | `quantumReedMuller_1_1_4`<br>Codes/Quantum/ReedMuller.lean | parameters [[16,6,4]]: `numLogical_quantumReedMuller_1_1_4`, `distance_quantumReedMuller_1_1_4` | pending |
| [Triorthogonal code](https://errorcorrectionzoo.org/c/quantum_triorthogonal) (`quantum_triorthogonal`) | family | `TriorthogonalMatrix.toCSSCode`<br>Codes/Quantum/MagicFactories.lean | number of logical qubits: `TriorthogonalMatrix.numLogical_eq`<br>transversal T up to Clifford corrections: `TriorthogonalMatrix.map_codeSpace_transversalSignedT`, `TriorthogonalMatrix.transversalT_logical` | pending |
| [Triorthogonal code](https://errorcorrectionzoo.org/c/quantum_triorthogonal) (`quantum_triorthogonal`) | instance | `CodeRelations.qrm15Triorthogonal`<br>Codes/Relations/TriorthogonalQRM15.lean | the 5 x 15 triorthogonal matrix whose CSS code is the [[15,1,3]] code QRM15: `CodeRelations.qrm15Triorthogonal_toCSSCode` | edited |
| [[[3k + 8, k, 2]] triorthogonal code](https://errorcorrectionzoo.org/c/small_triorthogonal) (`small_triorthogonal`) | family | `bravyiHaah`<br>Codes/Quantum/MagicFactories.lean | parameters [[6m+8, 2m, 2]] (the Zoo's [[3k+8, k, 2]] with k = 2m): `bravyiHaah_card`, `bravyiHaah_numLogical`, `bravyiHaah_distance`<br>transversal T: `bravyiHaah_transversalT_logical` | pending |
| [[[3k + 8, k, 2]] triorthogonal code](https://errorcorrectionzoo.org/c/small_triorthogonal) (`small_triorthogonal`) | instance | `BH14.code`<br>Codes/Quantum/MagicFactories.lean | parameters [[14,2,2]]; transversal T: `BH14.card`, `BH14.numLogical_eq`, `BH14.distance_eq`, `BH14.map_codeSpace_transversalT` | pending |
| [[[3k + 8, k, 2]] triorthogonal code](https://errorcorrectionzoo.org/c/small_triorthogonal) (`small_triorthogonal`) | instance | `BH20.code`<br>Codes/Quantum/MagicFactories.lean | parameters [[20,4,2]]; transversal T: `BH20.card`, `BH20.numLogical_eq`, `BH20.distance_eq`, `BH20.map_codeSpace_transversalT` | pending |
| [[[3k + 8, k, 2]] triorthogonal code](https://errorcorrectionzoo.org/c/small_triorthogonal) (`small_triorthogonal`) | instance | `BH26.code`<br>Codes/Quantum/MagicFactories.lean | parameters [[26,6,2]]; transversal T: `BH26.card`, `BH26.numLogical_eq`, `BH26.distance_eq`, `BH26.map_codeSpace_transversalT` | pending |
| [[[49,1,5]] triorthogonal code](https://errorcorrectionzoo.org/c/stab_49_1_5) (`stab_49_1_5`) | same | `BH49.bh49`<br>Codes/Quantum/BH49.lean | one logical qubit; Z-distance exactly 5 (X-distance not stated): `BH49.bh49_numLogical`, `BH49.bh49_zDistGE_five`, `BH49.bh49_exists_logical_weight_five`<br>transversal T is the logical T: `BH49.bh49_transversalT_logical` | edited |

### Color codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [2D color code](https://errorcorrectionzoo.org/c/2d_color) (`2d_color`) | family | `ColorComplex2D.toCSSCode`<br>Stabilizer/ColorCode.lean | transversal H, S and CNOT for doubly even face sets: `ColorComplex2D.transversalH_preserves_codeSpace`, `ColorComplex2D.transversalS_preserves_codeSpace`, `ColorComplex2D.transversalCNOT_preserves_codeSpace` | pending |
| [[[17,1,5]] 4.8.8 color code](https://errorcorrectionzoo.org/c/stab_17_1_5) (`stab_17_1_5`) | same | `ColorCode2D.tri17`<br>Stabilizer/ColorCode.lean | parameters [[17,1,5]]: `ColorCode2D.tri17_card`, `ColorCode2D.tri17_numLogical`, `ColorCode2D.tri17_distance`<br>transversal S: `ColorCode2D.tri17_transversalS`<br>syndrome-table decoder correcting two errors: `FTQCLean.Tower.D5.isWordDecoder_synDec`, `FTQCLean.Tower.D5.distGE_five` | pending |
| [Honeycomb (6.6.6) color code](https://errorcorrectionzoo.org/c/triangular_color) (`triangular_color`) | instance | `ColorCode2D.tri19`<br>Stabilizer/ColorCode.lean | the distance-5 triangular 6.6.6 color code [[19,1,5]]: `ColorCode2D.tri19_card`, `ColorCode2D.tri19_numLogical`, `ColorCode2D.tri19_distance`<br>transversal alternating S: `ColorCode2D.tri19_transversalAltS` | pending |
| [2D color code](https://errorcorrectionzoo.org/c/2d_color) (`2d_color`) | special-case | `ColorCode2D.hex666`<br>Stabilizer/ColorCode.lean | the 6.6.6 color code on a 3m x 3n torus encodes four logical qubits: `ColorCode2D.hex666_numLogical_eq_four`<br>transversal H: `ColorCode2D.hex666_transversalH` | pending |
| [[[18,4,4]] 6.6.6 color code](https://errorcorrectionzoo.org/c/stab_18_4_4) (`stab_18_4_4`) | generalization | `ColorCode2D.hex666`<br>Stabilizer/ColorCode.lean | the smallest member hex666 1 1 has parameters [[18,4,4]]: `ColorCode2D.hex666_1_1_card`, `ColorCode2D.hex666_1_1_numLogical`, `ColorCode2D.hex666_1_1_distance`<br>hex666 1 1 is the bivariate bicycle code BB18.css under an explicit qubit bijection: `CodeRelations.hex666_one_one_eq_reindex_bb18` | pending |
| [3D color code](https://errorcorrectionzoo.org/c/3d_color) (`3d_color`) | family | `ColorComplex3D.toCSSCode`<br>Stabilizer/ColorCode.lean | 3D color codes from 3D color complexes; transversal T on the tetrahedral member: `ColorCode3D.tetra15_map_codeSpace_transversalT` | pending |
| [Honeycomb Floquet code](https://errorcorrectionzoo.org/c/honeycomb_floquet) (`honeycomb_floquet`) | same | `Floquet.isg`<br>Stabilizer/Floquet.lean | the instantaneous stabilizer groups of the honeycomb schedule encode two qubits: `Floquet.isg_numLogical_eq_two`, `Floquet.isgWithOutcome_numLogical_eq_two` | edited |

### Toric and surface codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Toric code](https://errorcorrectionzoo.org/c/toric) (`toric`) | family | `toricCode`<br>Stabilizer/HGP.lean | parameters [[2L^2, 2, L]]: `card_qubits_toricCode`, `numLogical_toricCode`, `distance_toricCode`<br>minimum-weight and matching decoders correct the correctable errors: `Toric.minCorrection_corrects`, `Toric.decodeMatching_corrects`, `Toric.corrects_of_weight_le`<br>code-capacity threshold of minimum-weight decoding, p < 0.0286 (DKLP Peierls count): `Toric.prob_minWeight_failure_le`<br>phenomenological threshold p, q <= 0.0101 (DKLP, crude walk count): `Toric.Spacetime.prob_logicalFailure_le_of_polygonCount_five` | pending |
| [Toric code](https://errorcorrectionzoo.org/c/toric) (`toric`) | family | `ToricLattice.toricLatticeCode`<br>Codes/Quantum/ToricLattice.lean | the toric code on the L x L lattice, [[2L^2, 2, L]]: `ToricLattice.card_edge`, `ToricLattice.numLogical_toricLatticeCode`, `ToricLattice.distance_toricLatticeCode` | edited |
| [Toric code](https://errorcorrectionzoo.org/c/toric) (`toric`) | family | `BasedComplex.toric2D`<br>Stabilizer/Homological.lean | the toric code as the homological code of the 2D toric complex: `BasedComplex.card_qubits_toric2D`, `BasedComplex.numLogical_toric2D_css` | pending |
| [Lifted-product (LP) code](https://errorcorrectionzoo.org/c/lifted_product) (`lifted_product`) | instance | `TwistedToric.code`<br>Codes/Quantum/TwistedToric.lean | the [[12,2,3]] twisted toric code as a lifted product over Z_3: `TwistedToric.card_qubits`, `TwistedToric.numLogical`, `TwistedToric.distance` | edited |
| [Fiber-bundle code](https://errorcorrectionzoo.org/c/fiber_bundle) (`fiber_bundle`) | instance | `TwistedToricBundle.code`<br>Codes/Quantum/TwistedToricBundle.lean | the twisted toric code as a fibre bundle code, with its parameters: `TwistedToricBundle.code_eq_reindex`, `TwistedToricBundle.numLogical_code`, `TwistedToricBundle.distance_code` | edited |
| [Kitaev surface code](https://errorcorrectionzoo.org/c/surface) (`surface`) | special-case | `surfaceCode`<br>Stabilizer/HGP.lean | planar surface code [[(m+1)^2 + m^2, 1, m+1]] as a hypergraph product: `card_qubits_surfaceCode`, `numLogical_surfaceCode`, `distance_surfaceCode`<br>Fowler's matching threshold, p < 5/6776 (about 7.379e-4): `Fowler.threshold_exact`, `Fowler.exact_threshold_tight_bounds`, `Fowler.rounded_74e_neg4_exceeds_threshold` | pending |
| [Kitaev surface code](https://errorcorrectionzoo.org/c/surface) (`surface`) | special-case | `planarCode`<br>Codes/Quantum/Planar.lean | rectangular planar code, distance min(m+1, n+1): `card_qubits_planarCode`, `numLogical_planarCode`, `distance_planarCode`<br>phenomenological-noise failure bound of minimum-cost decoding: `PlanarSpacetime.prob_logicalFailure_le` | edited |
| [Kitaev surface code](https://errorcorrectionzoo.org/c/surface) (`surface`) | special-case | `SurfaceCode.CombinatorialMap.code`<br>Codes/Quantum/ClosedSurfaceCodes.lean | surface codes of closed orientable surfaces encode 2g qubits: `SurfaceCode.CombinatorialMap.numLogical_eq_two_mul_genus`<br>distance is the minimum of the systole and the dual systole: `SurfaceCode.CombinatorialMap.distance_eq_min_systole`, `SurfaceCode.CombinatorialMap.numLogical_mul_sq_le_of_gromovSystolicLe` | edited |
| [Kitaev surface code](https://errorcorrectionzoo.org/c/surface) (`surface`) | special-case | `BoundedSurface.Cellulation.code`<br>Codes/Quantum/BoundedSurfaceCodes.lean | surface codes of cellulations with rough and smooth boundaries: `BoundedSurface.Cellulation.numLogical_add`, `BoundedSurface.Cellulation.distance_eq` | edited |
| [Kitaev surface code](https://errorcorrectionzoo.org/c/surface) (`surface`) | instance | `PlanarHole.planarRectHoleCode`<br>Codes/Quantum/PlanarHoles.lean | planar code with a rectangular hole, logical qubits and distance: `PlanarHole.RectHole.numLogical_planarRectHoleCode`, `PlanarHole.RectHole.distance_planarRectHoleCode` | edited |
| [Rotated surface code](https://errorcorrectionzoo.org/c/rotated_surface) (`rotated_surface`) | family | `rotatedSurfaceCode`<br>Codes/Quantum/SurfaceCodes.lean | rotated surface code [[(2m+1)^2, 1, 2m+1]] (odd distance): `rotatedSurfaceCode_numLogical`, `rotatedSurfaceCode_distance`<br>equal to Rotated.rotatedCode (2m+1) after transposing the qubit coordinates: `CodeRelations.rotatedSurfaceCode_eq_reindex_rotatedCode` | edited |
| [Rotated surface code](https://errorcorrectionzoo.org/c/rotated_surface) (`rotated_surface`) | family | `Rotated.rotatedCode`<br>Codes/Quantum/Rotated.lean | rotated surface code [[L^2, 1, L]] for every L >= 1: `Rotated.numLogical_rotatedCode`, `Rotated.distance_rotatedCode`<br>for odd L, equal to rotatedSurfaceCode after transposing the qubit coordinates: `CodeRelations.rotatedSurfaceCode_eq_reindex_rotatedCode` | edited |
| [XZZX surface code](https://errorcorrectionzoo.org/c/xzzx) (`xzzx`) | special-case | `xzzxSurfaceCode`<br>Codes/Quantum/SurfaceCodes.lean | planar XZZX code, equivalent to the rotated surface code, distance 2m+1: `xzzxSurfaceCode_numLogical`, `xzzxSurfaceCode_distance` | edited |
| [Hurwitz surface code](https://errorcorrectionzoo.org/c/hurwitz_surface) (`hurwitz_surface`) | instance | `SurfaceCode.KleinQuartic.map`<br>Codes/Quantum/KleinQuartic.lean | 84 qubits, 6 logical qubits, d_X = 4, d_Z = 8, d = 4: `SurfaceCode.KleinQuartic.numLogical_code`, `SurfaceCode.KleinQuartic.xDistance_code`, `SurfaceCode.KleinQuartic.zDistance_code`, `SurfaceCode.KleinQuartic.distance_code` | edited |
| [Hyperbolic surface code](https://errorcorrectionzoo.org/c/hyperbolic_surface) (`hyperbolic_surface`) | instance | `SurfaceCode.BringSurface.map`<br>Codes/Quantum/KleinQuartic.lean | the {5,4} surface code on Bring's surface: 8 logical qubits, distance 4: `SurfaceCode.BringSurface.numLogical_code`, `SurfaceCode.BringSurface.distance_code` | edited |
| [Projective-plane surface code](https://errorcorrectionzoo.org/c/real_projective_plane) (`real_projective_plane`) | instance | `SurfaceCode.HemiCube.code`<br>Codes/Quantum/RegularSurfaceLoops.lean | surface code of the hemicube on the projective plane: k = 1, d = 2: `SurfaceCode.HemiCube.numLogical_code`, `SurfaceCode.HemiCube.distance_code` | edited |
| [Projective-plane surface code](https://errorcorrectionzoo.org/c/real_projective_plane) (`real_projective_plane`) | instance | `SurfaceCode.RP2Loop.code`<br>Codes/Quantum/RegularSurfaceLoops.lean | a one-face cellulation of the projective plane: k = 1, d = 1: `SurfaceCode.RP2Loop.numLogical_code`, `SurfaceCode.RP2Loop.distance_code` | edited |
| [3D surface code](https://errorcorrectionzoo.org/c/3d_surface) (`3d_surface`) | special-case | `BasedComplex.toric3D`<br>Stabilizer/Homological.lean | the 3D toric code encodes three logical qubits: `BasedComplex.card_qubits_toric3D`, `BasedComplex.numLogical_toric3D_css` | pending |
| [(2,2) Loop toric code](https://errorcorrectionzoo.org/c/4d_surface) (`4d_surface`) | family | `BasedComplex.toric4D`<br>Stabilizer/Homological.lean | the (2,2) 4D toric code [[6L^4, 6, L^2]]: `BasedComplex.toric4D_css_parameters`, `BasedComplex.distance_toric4D_css` | pending |
| [Homological code](https://errorcorrectionzoo.org/c/higher_dimensional_surface) (`higher_dimensional_surface`) | special-case | `BasedComplex.toricComplex`<br>Stabilizer/Homological.lean | D-dimensional toric codes: logical qubits (binomial) and distance: `BasedComplex.numLogical_toricComplex_css`, `BasedComplex.distance_toricComplex_css` | pending |

### Subsystem codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Bacon-Shor code](https://errorcorrectionzoo.org/c/bacon_shor) (`bacon_shor`) | family | `SubsystemCode.baconShor`<br>Stabilizer/Subsystem.lean | m x n Bacon-Shor code: one logical qubit, (m-1)(n-1) gauge qubits: `SubsystemCode.baconShor_numLogical`, `SubsystemCode.baconShor_numGauge`<br>dressed distance min(m, n); bare distance: `SubsystemCode.baconShor_dressedDistance`, `SubsystemCode.baconShor_bareDistance`<br>correction from row and column gauge measurements: `BaconShorExtraction.baconShor_correctsPaulis_rowColErrors`<br>its gauge codes are those of the Bravyi-Bacon-Shor code of the all-ones matrix: `CodeRelations.gaugeX_allOnes_eq_comap_baconShorGX`, `CodeRelations.gaugeZ_allOnes_eq_comap_baconShorGZ` | edited |
| [[[9,1,4,3]] Nine-qubit Bacon-Shor code](https://errorcorrectionzoo.org/c/bacon_shor_9) (`bacon_shor_9`) | same | `SubsystemCode.baconShor33`<br>Stabilizer/Subsystem.lean | nine-qubit Bacon-Shor code: one logical qubit, dressed distance 3: `SubsystemCode.baconShor33_numLogical`, `SubsystemCode.baconShor33_dressedDistance`, `SubsystemCode.baconShor_numGauge`<br>fixing its Z gauge operators gives Shor's code: `CodeRelations.shor913_reindex_C_X`, `CodeRelations.shor913_reindex_C_Z` | edited |
| [Bravyi-Bacon-Shor (BBS) code](https://errorcorrectionzoo.org/c/bravyi_bacon_shor) (`bravyi_bacon_shor`) | family | `BravyiBaconShor.code`<br>Stabilizer/BravyiBaconShor.lean | k = rank A; dressed distance the smaller of the row- and column-code distances: `BravyiBaconShor.numLogical_code`, `BravyiBaconShor.dressedDistance_code` | edited |
| [Subsystem qubit stabilizer code](https://errorcorrectionzoo.org/c/qubit_subsystem_stabilizer) (`qubit_subsystem_stabilizer`) | family | `SubsystemCode`<br>Stabilizer/Subsystem.lean | n = s + g + k for stabilizer, gauge and logical qubits: `SubsystemCode.rank_add_numGauge_add_numLogical`<br>dressed distance and error correction: `SubsystemCode.dressedDistGE_iff_correctsPaulis` | edited |

### Product and quantum LDPC codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Hypergraph product (HGP) code](https://errorcorrectionzoo.org/c/hypergraph_product) (`hypergraph_product`) | family | `CSSCode.hgp`<br>Stabilizer/HGP.lean | number of logical qubits of the hypergraph product: `CSSCode.numLogical_hgp`, `CSSCode.hgp_parameters`<br>distance lower bound from the classical distances (exact for independent checks): `CSSCode.min_minDist_le_distance_hgp`, `CSSCode.distance_hgp_of_linearIndependent`<br>decoders from classical decoders: `CSSCode.exists_hgp_decoders` | pending |
| [Quantum expander code](https://errorcorrectionzoo.org/c/quantum_expander) (`quantum_expander`) | family | `ConstantOverhead.ClassicalExpanderFamily.hgpCode`<br>FT/ConstantOverhead.lean | constant rate, distance of order sqrt(n): `ConstantOverhead.ClassicalExpanderFamily.hgp_rate_ge`, `ConstantOverhead.ClassicalExpanderFamily.hgp_distance_ge`, `ConstantOverhead.ClassicalExpanderFamily.hgp_sqrt_distance`<br>constant-overhead threshold theorem (Gottesman): `ConstantOverhead.hgp_constant_overhead_threshold`<br>[[n^2 + (n-k)^2, k^2, >= d]] from good LDPC codes: `CSSCode.hgp_self_of_linearIndependent`, `CSSCode.exists_hgp_tannerCode` | edited |
| [Lifted-product (LP) code](https://errorcorrectionzoo.org/c/lifted_product) (`lifted_product`) | family | `CSSCode.liftedProduct`<br>Stabilizer/PermLift.lean | reduces to the hypergraph product at the trivial lift: `CSSCode.numLogical_liftedProduct_unit`<br>logical qubits of LP(A, 1 + s); distance bounds: `CSSCode.numLogical_groupLiftedProduct_onePlus`, `CSSCode.le_distance_groupLiftedProduct_onePlus`, `CSSCode.distance_groupLiftedProduct_onePlus_le` | edited |
| [Lifted-product (LP) code](https://errorcorrectionzoo.org/c/lifted_product) (`lifted_product`) | special-case | `LiftedExpander.pkCode`<br>Stabilizer/LiftedExpander.lean | Panteleev-Kalachev codes LP(A, 1 + x): qubits and exact logical count: `LiftedExpander.card_qubits_pkCode`, `LiftedExpander.numLogical_pkCode`<br>distance upper bound by the lift size: `LiftedExpander.pkCode_distance_le` | edited |
| [Kasai code](https://errorcorrectionzoo.org/c/kasai) (`kasai`) | family | `CSSCode.kasaiApm`<br>Stabilizer/PermLift.lean | lower bound on the logical qubits of Kasai's APM codes: `CSSCode.numLogical_kasaiApm_ge`<br>a 64-qubit instance with its exact parameters: `ApmSmall64.card_qubits`, `ApmSmall64.numLogical`, `ApmSmall64.distance` | edited |
| [[[1152,580,<= 12]] co-designed Kasai code](https://errorcorrectionzoo.org/c/kasai_1152) (`kasai_1152`) | same | `ApmZhao1152.css`<br>Stabilizer/PermLift.lean | 1152 qubits, at least 580 logical qubits, distance at least 4: `ApmZhao1152.card_qubits`, `ApmZhao1152.numLogical_ge`, `ApmZhao1152.four_le_distance` | edited |
| [Balanced product (BP) code](https://errorcorrectionzoo.org/c/balanced_product) (`balanced_product`) | family | `ComplexAction.balancedProductCSS`<br>Stabilizer/BalancedProduct.lean | balanced product equals the lifted product for the regular action: `BalancedLifted.numLogical_balancedProductCSS`, `BalancedLifted.distance_balancedProductCSS` | pending |
| [Balanced product (BP) code](https://errorcorrectionzoo.org/c/balanced_product) (`balanced_product`) | instance | `BalancedProductCodes.beBalanced`<br>Stabilizer/BalancedProductParameters.lean | Breuckmann-Eberhardt balanced product codes, parameters and distance bound: `BalancedProductCodes.parameters_beBalanced`, `BalancedProductCodes.le_distance_beCode`<br>K in Theta(N^{4/5}), D in Omega(N^{3/5}) scaling: `BalancedProductCodes.scaling_rate`, `BalancedProductCodes.scaling_distance` | pending |
| [Bivariate bicycle (BB) code](https://errorcorrectionzoo.org/c/qcga) (`qcga`) | family | `CSSCode.bivariateBicycle`<br>Stabilizer/BivariateBicycle.lean | k = 2 dim(ker A cap ker B); d = d_X = d_Z: `CSSCode.numLogical_bivariateBicycle`, `CSSCode.xDistance_eq_zDistance_bivariateBicycle`, `CSSCode.distance_bivariateBicycle` | edited |
| [[[144,12,12]] gross code](https://errorcorrectionzoo.org/c/gross) (`gross`) | same | `GrossCode.css`<br>Stabilizer/BivariateBicycle.lean | 144 qubits, 12 logical qubits, distance at most 12 (lower bound not proved): `GrossCode.card_qubits`, `GrossCode.numLogical`, `GrossCode.distance_le_twelve` | edited |
| [[[18,4,4]] 6.6.6 color code](https://errorcorrectionzoo.org/c/stab_18_4_4) (`stab_18_4_4`) | same | `BB18.css`<br>Stabilizer/BivariateBicycle.lean | the [[18,4,4]] bivariate bicycle code, self-dual: `BB18.card_qubits`, `BB18.numLogical`, `BB18.distance`, `BB18.isSelfDual`<br>equal, under an explicit qubit bijection, to the 6.6.6 color code hex666 1 1: `CodeRelations.hex666_one_one_eq_reindex_bb18` | edited |
| [Two-block group-algebra (2BGA) codes](https://errorcorrectionzoo.org/c/2bga) (`2bga`) | family | `CSSCode.twoBlockGroupAlgebra`<br>Stabilizer/BivariateBicycle.lean | logical qubits of two-block group-algebra codes over any finite group: `CSSCode.numLogical_twoBlockGroupAlgebra` | edited |
| [Abelian two-block group-algebra code](https://errorcorrectionzoo.org/c/abelian_2bga) (`abelian_2bga`) | family | `CSSCode.abelianTwoBlock`<br>Stabilizer/BivariateBicycle.lean | k = 2 dim(ker A cap ker B) and d_X = d_Z for abelian groups: `CSSCode.numLogical_abelianTwoBlock`, `CSSCode.xDistance_eq_zDistance_abelianTwoBlock`, `CSSCode.distance_abelianTwoBlock` | edited |
| [Two-block CSS code](https://errorcorrectionzoo.org/c/two_block_quantum) (`two_block_quantum`) | family | `CSSCode.ofCommuting`<br>Stabilizer/BivariateBicycle.lean | logical qubits of the two-block code of commuting matrices: `CSSCode.numLogical_ofCommuting` | edited |
| [Tricycle code](https://errorcorrectionzoo.org/c/tricycle) (`tricycle`) | family | `Tricycle.code`<br>Stabilizer/TricycleCode.lean | number of qubits; the check matrices commute (metachecks included): `Tricycle.card_qubits`, `Tricycle.hX_mul_hZ_transpose`, `Tricycle.meta_mul_hZ` | edited |
| [XYZ product code](https://errorcorrectionzoo.org/c/xyz_product) (`xyz_product`) | family | `XYZProduct.code`<br>Stabilizer/XYZProduct.lean | qubit count and a logical-qubit formula: `XYZProduct.card_qubit`, `XYZProduct.numLogical_code_add`, `XYZProduct.numLogical_code_add_card_check` | edited |
| [Chamon model code](https://errorcorrectionzoo.org/c/chamon) (`chamon`) | same | `XYZProduct.chamon`<br>Stabilizer/XYZProduct.lean | the Chamon code as an XYZ product of cyclic repetition codes; qubits and logical qubits: `XYZProduct.card_qubit_chamon`, `XYZProduct.numLogical_chamon` | edited |
| [Quantum Tanner code](https://errorcorrectionzoo.org/c/quantum_tanner) (`quantum_tanner`) | family | `QuantumTanner.code`<br>Stabilizer/QuantumTanner.lean | n = \|G\|\|A\|\|B\| and a lower bound on the logical qubits: `QuantumTanner.card_qubits`, `QuantumTanner.card_le_numLogical_add` | edited |
| [Distance-balanced code](https://errorcorrectionzoo.org/c/distance_balanced) (`distance_balanced`) | family | `DistanceBalancing.code`<br>Stabilizer/DistanceBalancing.lean | Evra-Kaufman-Zemor distance balancing, qubits, logical qubits and distances: `DistanceBalancing.card_qubits`, `DistanceBalancing.numLogical_code`, `DistanceBalancing.le_xDistance_code`, `DistanceBalancing.zDistance_code` | edited |
| [Fiber-bundle code](https://errorcorrectionzoo.org/c/fiber_bundle) (`fiber_bundle`) | family | `FiberBundle.complex`<br>Stabilizer/FiberBundle.lean | trivial twist gives the hypergraph product; logical qubits for cyclic fibres: `FiberBundle.css_trivialTwist`, `FiberBundle.numLogical_css_complex`, `FiberBundle.betti_one_complex` | edited |

### Qudit and Galois-qudit codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Modular-qudit stabilizer code](https://errorcorrectionzoo.org/c/qudit_stabilizer) (`qudit_stabilizer`) | special-case | `QuditStabCode`<br>Stabilizer/Qudit.lean | prime-dimension qudit stabilizer codes: n = s + k, distance and correction: `QuditStabCode.rank_add_numLogical`, `QuditStabCode.distGE_iff_correctsPaulis`, `QuditStabCode.hasParams_codeSpace` | pending |
| [[[3,1,2]]\_3 Three-qutrit code](https://errorcorrectionzoo.org/c/stab_3_1_2) (`stab_3_1_2`) | same | `Qutrit312.code`<br>Stabilizer/Qudit.lean | parameters [[3,1,2]]_3: `Qutrit312.numLogical_code`, `Qutrit312.distance_code` | pending |
| [[[5,1,3]]\_{Z\_q} modular-qudit code](https://errorcorrectionzoo.org/c/qudit_5_1_3) (`qudit_5_1_3`) | special-case | `FiveQudit513.code`<br>Stabilizer/Qudit.lean | parameters [[5,1,3]]_p for every prime p: `FiveQudit513.numLogical_code`, `FiveQudit513.distance_code` | pending |
| [Galois-qudit stabilizer code](https://errorcorrectionzoo.org/c/galois_stabilizer) (`galois_stabilizer`) | family | `FieldStabCode`<br>Stabilizer/PrimePower.lean | GF(q) stabilizer codes, n = s + k over GF(q); distance in symplectic form: `FieldStabCode.rankF_add_numLogicalF`, `FieldStabCode.distGE_iff_symp`<br>quantum Gilbert-Varshamov bound: `FieldStabCode.exists_hasParams_of_gilbertVarshamov` | edited |
| [Galois-qudit RS code](https://errorcorrectionzoo.org/c/galois_polynomial) (`galois_polynomial`) | family | `FieldStabCode.polynomialCode`<br>Stabilizer/PrimePower.lean | polynomial (quantum Reed-Solomon) codes, parameters and distance: `FieldStabCode.hasParams_codeSpace_polynomialCode`, `FieldStabCode.distance_polynomialCode`, `FieldStabCode.not_isDegenerate_polynomialCode` | edited |
| [Galois-qudit RS code](https://errorcorrectionzoo.org/c/galois_polynomial) (`galois_polynomial`) | special-case | `FTQCLean.AharonovBenOr.polynomialCSS`<br>FT/AharonovBenOr/PolynomialCSS.lean | Aharonov-Ben-Or polynomial CSS codes, logical qudits, distance, correction: `FTQCLean.AharonovBenOr.polynomialCSS_numLogical`, `FTQCLean.AharonovBenOr.polynomialCSS_distance`, `FTQCLean.AharonovBenOr.polynomialCSS_corrects_siteErrors` | pending |
| [[[5,1,3]]\_q Galois-qudit code](https://errorcorrectionzoo.org/c/galois_5_1_3) (`galois_5_1_3`) | instance | `FieldStabCode.polynomialFive`<br>Stabilizer/PrimePowerCodes.lean | the q = 5 polynomial code [[5,1,3]]_5: `FieldStabCode.hasParams_codeSpace_polynomialFive`, `FieldStabCode.distance_polynomialFive` | edited |

### General frameworks

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [Qubit stabilizer code](https://errorcorrectionzoo.org/c/qubit_stabilizer) (`qubit_stabilizer`) | family | `StabCode`<br>Stabilizer/Basic.lean | distance and error correction; code space of dimension 2^k: `StabCode.distGE_iff_correctsPaulis`, `StabCode.finrank_codeSpace` | pending |
| [Qubit CSS code](https://errorcorrectionzoo.org/c/qubit_css) (`qubit_css`) | family | `CSSCode`<br>Stabilizer/CSS.lean | k = n - dim C_X - dim C_Z; d = min(d_X, d_Z) >= classical dual distances: `CSSCode.numLogical_toStabCode_add`, `CSSCode.distance_toStabCode`, `CSSCode.min_minDist_le_distance` | pending |
| [Hermitian qubit code](https://errorcorrectionzoo.org/c/stabilizer_over_gf4) (`stabilizer_over_gf4`) | same | `StabCode.ofAdditiveGF4`<br>Stabilizer/GF4.lean | stabilizer codes from additive trace-Hermitian self-orthogonal GF(4) codes: `StabCode.numLogical_ofAdditiveGF4_add`, `StabCode.distGE_ofAdditiveGF4_iff`, `StabCode.minDist_traceHermDual_le_distance` | pending |
| [Cluster-state code](https://errorcorrectionzoo.org/c/cluster_state) (`cluster_state`) | family | `StabCode.ofGraph`<br>Stabilizer/GraphState.lean | graph-state stabilizers, zero logical qubits (a one-dimensional code space): `StabCode.numLogical_ofGraph`, `StabCode.finrank_codeSpace_ofGraph` | edited |
| [Codeword stabilized (CWS) code](https://errorcorrectionzoo.org/c/cws) (`cws`) | family | `CWS.cwsCode`<br>Stabilizer/CWS.lean | dimension and the classical distance criterion of CWS codes: `CWS.finrank_cwsCode`, `CWS.cwsCode_distGE_iff` | edited |
| [EA qubit stabilizer code](https://errorcorrectionzoo.org/c/eastab) (`eastab`) | family | `EAQECC`<br>Stabilizer/EAQECC.lean | n = s + e + k accounting with ebits; distance and correction: `EAQECC.numLogical_add_isoRank_add_ebits`, `EAQECC.distGE_iff_correctsPaulis` | edited |
| [Quantum convolutional code](https://errorcorrectionzoo.org/c/quantum_convolutional) (`quantum_convolutional`) | family | `Convolutional.QConvCode`<br>Stabilizer/Convolutional.lean | tail-biting truncations, logical qubits: `Convolutional.QConvCode.numLogical_tailBiting`<br>Viterbi decoding is minimum weight and non-catastrophic: `Convolutional.QConvCode.viterbiDecoder_isValid_isMinWeight`, `Convolutional.QConvCode.viterbiDecoder_not_isCatastrophic` | edited |

### Classical codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [[2^r-1,2^r-r-1,3] Hamming code](https://errorcorrectionzoo.org/c/hamming) (`hamming`) | family | `binaryHammingCode`<br>Classical/HammingCode.lean | parameters [2^r-1, 2^r-r-1, 3]; the dual is the simplex code: `binaryHammingCode_hasParams`, `hasParams_dual_binaryHammingCode` | pending |
| [[7,4,3] Hamming code](https://errorcorrectionzoo.org/c/hamming743) (`hamming743`) | same | `Hamming743.code`<br>Codes/Classical/Hamming743.lean | parameters [7,4,3]; syndrome decoder: `Hamming743.hasParams`, `Hamming743.isSyndromeDecoder_decoder` | pending |
| [[8,4,4] extended Hamming code](https://errorcorrectionzoo.org/c/hamming844) (`hamming844`) | same | `ExtendedHamming844.code`<br>Codes/Classical/Small.lean | parameters [8,4,4]; self-dual: `ExtendedHamming844.hasParams`, `ExtendedHamming844.isSelfDual_code` | pending |
| [q-ary Hamming code](https://errorcorrectionzoo.org/c/q-ary_hamming) (`q-ary_hamming`) | instance | `HammingGF4.code`<br>Codes/Classical/HammingGF4.lean | a GF(4) Hamming code with parameters and syndrome decoder: `HammingGF4.hasParams`, `HammingGF4.isSyndromeDecoder_decoder` | pending |
| [[2^m-1,m,2^{m-1}] simplex code](https://errorcorrectionzoo.org/c/simplex) (`simplex`) | family | `BinaryHamming.simplex`<br>Codes/Quantum/BinaryHamming.lean | dimension r: `BinaryHamming.finrank_simplex` | edited |
| [Repetition code](https://errorcorrectionzoo.org/c/repetition) (`repetition`) | instance | `Repetition3.code`<br>Codes/Classical/Small.lean | parameters [3,1,3]; syndrome decoder: `Repetition3.hasParams`, `Repetition3.isSyndromeDecoder_decoder` | pending |
| [q-ary repetition code](https://errorcorrectionzoo.org/c/q-ary_repetition) (`q-ary_repetition`) | family | `LinearCode.repetitionCode`<br>Classical/Singleton.lean | parameters [n, 1, n] over any field: `LinearCode.finrank_repetitionCode`, `LinearCode.minDist_repetitionCode` | pending |
| [Reed-Muller (RM) code](https://errorcorrectionzoo.org/c/reed_muller) (`reed_muller`) | family | `reedMuller`<br>Classical/ReedMuller/Basic.lean | parameters [2^m, sum_{i<=r} C(m,i), 2^(m-r)]: `finrank_reedMuller`, `minDist_reedMuller`, `reedMuller_hasParams` | pending |
| [[4,3,2] single parity-check (SPC) code](https://errorcorrectionzoo.org/c/spc_4_3_2) (`spc_4_3_2`) | same | `ReedMuller12.code`<br>Codes/Classical/Small.lean | R(1,2) has parameters [4,3,2]: `ReedMuller12.hasParams` | pending |
| [[n,n-1,2] Single parity-check (SPC) code](https://errorcorrectionzoo.org/c/parity_check) (`parity_check`) | instance | `ReedMuller23.code`<br>Codes/Classical/Small.lean | R(2,3) has parameters [8,7,2]: `ReedMuller23.hasParams` | pending |
| [Reed-Solomon (RS) code](https://errorcorrectionzoo.org/c/reed_solomon) (`reed_solomon`) | family | `reedSolomon`<br>Classical/ReedSolomon.lean | parameters [n, k, n-k+1] (MDS): `finrank_reedSolomon`, `minDist_reedSolomon`, `reedSolomon_hasParams` | pending |
| [Tanner code](https://errorcorrectionzoo.org/c/tanner) (`tanner`) | family | `LinearCode.tannerCode`<br>Classical/Tanner.lean | dimension lower bound of Tanner codes: `LinearCode.card_edgeSet_le_finrank_tannerCode_add`, `LinearCode.mul_card_le_two_mul_finrank_tannerCode_add`<br>iterative bit-flip decoding: `LinearCode.hammingDist_bitFlipStep_iterate_le` | edited |
| [Expander code](https://errorcorrectionzoo.org/c/expander) (`expander`) | generalization | `LinearCode.tannerCode`<br>Classical/Tanner.lean | Tanner codes of spectral expanders are good LDPC codes: `LinearCode.exists_check_tannerCode`, `LinearCode.exists_good_tannerCode`<br>bit-flip syndrome decoding: `LinearCode.isSyndromeDecoder_bitFlipSyndromeDecoder` | edited |
| [Tensor-product code](https://errorcorrectionzoo.org/c/tensor) (`tensor`) | family | `LinearCode.productCode`<br>Classical/ProductCode.lean | dimension of the product code: `LinearCode.finrank_productCode` | edited |
| [Convolutional code](https://errorcorrectionzoo.org/c/convolutional) (`convolutional`) | family | `Convolutional.ofGenerator`<br>Classical/Convolutional.lean | free distance bounds the distance of terminated codes: `Convolutional.freeDist_le_minDist_terminated`, `Convolutional.iInf_minDist_terminated`<br>Viterbi decoding: `Convolutional.viterbiDecode_spec`, `Viterbi.Trellis.decode_maximizes_likelihood` | edited |

### Phantom codes

| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |
|---|---|---|---|---|
| [[[2^D,D,2]] hypercube quantum code](https://errorcorrectionzoo.org/c/hypercube_quantum) (`hypercube_quantum`) | family | `CSSCode.hypercubeCode`<br>Codes/PhantomCodes.lean | the hypercube code on 2^(m+2) qubits encodes m + 2 qubits: `CSSCode.numLogical_hypercubeCode` | pending |
| [[[7,3,2]] punctured hypercube code](https://errorcorrectionzoo.org/c/xz_7_3_2) (`xz_7_3_2`) | generalization | `CSSCode.puncturedHypercubeCode`<br>Codes/PhantomPuncturedHypercube.lean | punctured hypercube codes [[2^(m+2)-1, m+2, 2]]; m = 1 is [[7,3,2]]: `CSSCode.numLogical_puncturedHypercubeCode`, `CSSCode.distance_puncturedHypercubeCode` | pending |
| [Phantom code](https://errorcorrectionzoo.org/c/phantom) (`phantom`) | instance | `CSSCode.phantomQRM64`<br>Codes/PhantomQRM.lean | a [[64,4,8]] phantom quantum Reed-Muller code: `CSSCode.numLogical_phantomQRM64`, `CSSCode.distance_phantomQRM64` | pending |
| [Phantom code](https://errorcorrectionzoo.org/c/phantom) (`phantom`) | instance | `CSSCode.balancedQRM64`<br>Codes/PhantomBalanced64.lean | a balanced [[64,4,8]] phantom code: `CSSCode.numLogical_balancedQRM64`, `CSSCode.distance_balancedQRM64` | pending |
| [Phantom code](https://errorcorrectionzoo.org/c/phantom) (`phantom`) | family | `CSSCode.IsPhantom`<br>Codes/PhantomCodes.lean | definition only | pending |

## Zoo entries without a Lean counterpart yet

Entries closely tied to the sources this library follows that no Lean definition
formalizes yet (a short selection, not the whole Zoo):

* [`stab_8_3_3`](https://errorcorrectionzoo.org/c/stab_8_3_3): Gottesman's [[8,3,3]] code (Gottesman, Ch. 3 and 5).
* [`quantum_hamming`](https://errorcorrectionzoo.org/c/quantum_hamming): Gottesman codes [[2^r, 2^r-r-2, 3]].
* [`stab_6_1_3`](https://errorcorrectionzoo.org/c/stab_6_1_3): six-qubit [[6,1,3]] code.
* [`qubit_golay`](https://errorcorrectionzoo.org/c/qubit_golay): quantum Golay code [[23,1,7]].
* [`golay`](https://errorcorrectionzoo.org/c/golay): classical Golay code [23,12,7].
* [`extended_golay`](https://errorcorrectionzoo.org/c/extended_golay): extended Golay code [24,12,8].
* [`bch`](https://errorcorrectionzoo.org/c/bch): classical BCH codes (Gottesman, Ch. 4).
* [`quantum_bch`](https://errorcorrectionzoo.org/c/quantum_bch): quantum BCH codes.
* [`concatenated_steane`](https://errorcorrectionzoo.org/c/concatenated_steane): concatenated Steane code (AGP, Steane towers).
* [`surface-17`](https://errorcorrectionzoo.org/c/surface-17): surface-17 layout of the distance-3 rotated code.
* [`stab_5_1_2`](https://errorcorrectionzoo.org/c/stab_5_1_2): [[5,1,2]] rotated surface code.
* [`3d_bacon_shor`](https://errorcorrectionzoo.org/c/3d_bacon_shor): 3D Bacon-Shor code.
* [`subsystem_color`](https://errorcorrectionzoo.org/c/subsystem_color): subsystem color codes.
* [`488_color`](https://errorcorrectionzoo.org/c/488_color): square-octagon 4.8.8 color code family.
* [`haah_cubic`](https://errorcorrectionzoo.org/c/haah_cubic): Haah's cubic code (Breuckmann-Eberhardt, fracton examples).
* [`good_qldpc`](https://errorcorrectionzoo.org/c/good_qldpc): good quantum LDPC codes (Breuckmann-Eberhardt, Section 4).
* [`expander_lifted_product`](https://errorcorrectionzoo.org/c/expander_lifted_product): asymptotically good expander lifted-product codes.
* [`homological_product`](https://errorcorrectionzoo.org/c/homological_product): homological product codes.
* [`generalized_bicycle`](https://errorcorrectionzoo.org/c/generalized_bicycle): generalized bicycle codes.
* [`two_dimensional_hyperbolic_surface`](https://errorcorrectionzoo.org/c/two_dimensional_hyperbolic_surface): 2D hyperbolic surface code families.
* [`stellated_dodecahedron_css`](https://errorcorrectionzoo.org/c/stellated_dodecahedron_css): Bring code [[30,8,3]].
* [`twist_defect_surface`](https://errorcorrectionzoo.org/c/twist_defect_surface): twist-defect surface codes (lattice surgery and code deformation).
* [`yoked_surface`](https://errorcorrectionzoo.org/c/yoked_surface): yoked surface codes.
* [`floquet_color`](https://errorcorrectionzoo.org/c/floquet_color): Floquet color code.
* [`gkp`](https://errorcorrectionzoo.org/c/gkp): GKP code (Gottesman, bosonic chapters).
* [`cat_concatenated`](https://errorcorrectionzoo.org/c/cat_concatenated): concatenated cat codes.

## Parameter cross-check

Parameters stated in the Zoo entry name, compared with the parameters the Lean theorems
state (`params` in the YAML; `[[n,k,d]]`, `[[n,k,g,d]]` for subsystem codes, `[n,k,d]`
classical, `((n,K,d))` non-additive, `[[n,k,d;c]]` entanglement-assisted).

| Zoo entry | Zoo name parameters | Lean parameters | Verdict |
|---|---|---|---|
| `steane` (Steane713.code) | [[7,1,3]] | [[7,1,3]] | agree |
| `steane` (ColorCode2D.tri7) | [[7,1,3]] | [[7,1,3]] | agree |
| `shor_nine` (Shor913.code) | [[9,1,3]] | [[9,1,3]] | agree |
| `stab_4_2_2` (Code422.code) | [[4,2,2]] | [[4,2,2]] | agree |
| `stab_5_1_3` (FiveQubit513.cyclic) | [[5,1,3]] | [[5,1,3]] | agree |
| `stab_5_1_3` (FiveQubit513.ofGF4) | [[5,1,3]] | [[5,1,3]] | agree |
| `stab_6_2_2` (KnillC6.code) | [[6,2,2]] | [[6,2,2]] | agree |
| `qubit_5_6_2` (Code562.code) | ((5,6,2)) | ((5,6,2)) | agree |
| `ea_3_1_3-2` (EA3132.code) | [[3, 1, 3;2]] | [[3,1,3;2]] | agree |
| `stab_15_7_3` (FTQCLean.Tower.Hamming.Q15.code) | [[15, 7, 3]] | [[15,7,3]] | agree |
| `stab_15_1_3` (QRM15) | [[15,1,3]] | [[15,1,3]] | agree |
| `stab_15_1_3` (ColorCode3D.tetra15) | [[15,1,3]] | [[15,1,3]] | agree |
| `stab_8_3_2` (quantumReedMuller_0_1_3) | [[8,3,2]] | [[8,3,2]] | agree |
| `stab_8_3_2` (ColorCode3D.cube8) | [[8,3,2]] | [[8,3,2]] | agree |
| `stab_16_6_4` (quantumReedMuller_1_1_4) | [[16,6,4]] | [[16,6,4]] | agree |
| `stab_49_1_5` (BH49.bh49) | [[49,1,5]] | see note | partial: n = 49, k = 1 and d_Z = 5 proved; d_X, hence d = 5, not stated |
| `stab_17_1_5` (ColorCode2D.tri17) | [[17,1,5]] | [[17,1,5]] | agree |
| `stab_18_4_4` (ColorCode2D.hex666) | [[18,4,4]] | [[18,4,4]] | agree |
| `bacon_shor_9` (SubsystemCode.baconShor33) | [[9,1,4,3]] | [[9,1,4,3]] | agree |
| `gross` (GrossCode.css) | [[144,12,12]] | see note | partial: n = 144, k = 12 and d <= 12 proved; d >= 12 not proved |
| `stab_18_4_4` (BB18.css) | [[18,4,4]] | [[18,4,4]] | agree |
| `stab_3_1_2` (Qutrit312.code) | [[3,1,2]] | [[3,1,2]] | agree |
| `qudit_5_1_3` (FiveQudit513.code) | [[5,1,3]] | [[5,1,3]] | agree |
| `galois_5_1_3` (FieldStabCode.polynomialFive) | [[5,1,3]] | [[5,1,3]] | agree |
| `hamming743` (Hamming743.code) | [7,4,3] | [7,4,3] | agree |
| `hamming844` (ExtendedHamming844.code) | [8,4,4] | [8,4,4] | agree |
| `spc_4_3_2` (ReedMuller12.code) | [4,3,2] | [4,3,2] | agree |
| `xz_7_3_2` (CSSCode.puncturedHypercubeCode) | [[7,3,2]] | [[7,3,2]] | agree: m = 1 member is [[7,3,2]] |

Entries whose Zoo name gives symbolic parameters, or none:

* `quantum_hamming_css` (BinaryHamming.css): Zoo [[2^r-1, 2^r-2r-1, 3]]; Lean the same; agree
* `quantum_perfect` (GF4Hamming.code): Lean [[(4^r-1)/3, (4^r-1)/3-2r, 3]] is perfect (quantum Hamming bound with equality); agree
* `small_triorthogonal` (bravyiHaah): Zoo [[3k+8, k, 2]]; Lean [[6m+8, 2m, 2]], the even k = 2m only; agree
* `small_triorthogonal` (BH14.code): [[14,2,2]] is the Zoo family at k = 2; agree
* `toric` (toricCode): Lean [[2L^2, 2, L]]; agrees with the Zoo family
* `hurwitz_surface` (SurfaceCode.KleinQuartic.map): Klein quartic {7,3} code: Lean [[84,6,4]] (d_X = 4, d_Z = 8); the Zoo gives no numbers for the family
* `hyperbolic_surface` (SurfaceCode.BringSurface.map): Lean {5,4} code on Bring's surface: [[60,8,4]]; differs from the Zoo [[30,8,3]] Bring code (stellated_dodecahedron_css, the {5,5/2} tiling), which is not formalized
* `kasai_1152` (ApmZhao1152.css): n = 1152 and k >= 580 proved (Zoo: k = 580); d >= 4 proved, Zoo: d <= 12; consistent
* `hamming` (binaryHammingCode): Zoo [2^r-1, 2^r-r-1, 3]; Lean the same; agree
* `simplex` (BinaryHamming.simplex): Zoo [2^m-1, m, 2^(m-1)]; Lean proves the length and dimension m; distance not stated
* `hypercube_quantum` (CSSCode.hypercubeCode): Zoo [[2^D, D, 2]]; Lean n = 2^D and k = D (D = m+2); distance not proved

### Thresholds

| Zoo entry | Zoo value | Lean statement | Verdict |
|---|---|---|---|
| `stab_15_1_3` | no distillation threshold stated in the entry | 15-to-1 distillation fixed point in (0.141, 0.142) | Lean: 15-to-1 distillation fixed point in (0.141, 0.142) (Bravyi-Kitaev value about 0.141); nothing to compare |
| `toric` | MWPM code capacity p_X = 10.31% (numerical) | code capacity p < 0.0286 (minimum weight); phenomenological p, q <= 0.0101 | consistent: Lean proves rigorous lower bounds p < 0.0286 (code capacity, minimum weight) and p, q <= 0.0101 (phenomenological), below the numerical value |
| `surface` | rigorous circuit-noise threshold p < 7.4e-4 (arXiv:1206.0800) | p < 5/6776 (Fowler matching bound) | **disagree (rounding)**: Lean proves p < 5/6776 = 7.3790e-4, and Fowler.rounded_74e_neg4_exceeds_threshold shows that 7.4e-4 exceeds 5/6776; the printed value is rounded up |
