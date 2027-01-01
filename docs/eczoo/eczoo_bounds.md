# Bounds on codes and the codes that saturate them

This file maps the bounds on classical and quantum codes proved in FTQCLean to their
Lean theorems and to related entries of Victor V. Albert's
[Error Correction Zoo](https://errorcorrectionzoo.org). Only Zoo identifiers and URLs are
used; no Zoo text is copied (the Zoo is licensed CC BY-SA). Zoo URLs have the form
`https://errorcorrectionzoo.org/c/<id>`.

Notation: `n` is the length, `k` the dimension (or number of logical qubits), `q` the
alphabet size, `d` a lower bound on the minimum distance, and `V_q(n, t) = ∑_{j ≤ t}
(n choose j) (q - 1)^j` (`hammingBallCard q n t`).

## Classical bounds

| Bound | Statement | Generality | Lean theorem | File | Zoo ids |
|---|---|---|---|---|---|
| Singleton | `|C| ≤ q^(n - d + 1)` | any code over a finite alphabet | `ClassicalCode.singleton_bound` | `Classical/Bounds/Singleton.lean` | mds |
| Singleton (linear) | `k + d ≤ n + 1` | linear, any field | `LinearCode.singleton_bound` | `Classical/Bounds/Singleton.lean` | mds |
| Hamming | `|C| V_q(n, t) ≤ q^n` for `d ≥ 2t + 1` | any finite alphabet | `ClassicalCode.hamming_bound`, `hamming_bound_entropy` | `Classical/Bounds/HammingAndGilbertVarshamov.lean` | `perfect`, perfect_binary |
| Gilbert–Varshamov | a code of distance `≥ d + 1` with `|C| V_q(n, d) ≥ q^n` exists | any finite alphabet | `ClassicalCode.gilbert_varshamov`, `gilbert_varshamov_entropy` | `Classical/Bounds/HammingAndGilbertVarshamov.lean` | |
| Gilbert–Varshamov (linear) | linear code with given `k` and `d` exists under the GV inequality | linear, finite field | `LinearCode.gilbert_varshamov` | `Classical/Bounds/HammingAndGilbertVarshamov.lean` | |
| Varshamov | `V_q(n-1, d-2) < q^(n-k)` gives an `[n, k, ≥ d]` code | linear, finite field | `LinearCode.varshamov`, `varshamov_clog` | `Classical/Bounds/Varshamov.lean` | |
| Plotkin (new) | `q d (|C| - 1) ≤ (q - 1) n |C|` | any code over a finite alphabet | `ClassicalCode.plotkin_bound`, `plotkin_bound_finset` | `Classical/Bounds/Plotkin.lean` | |
| Plotkin, size form (new) | `|C| (q d - (q - 1) n) ≤ q d` | as above | `ClassicalCode.ncard_mul_le_of_plotkin` | `Classical/Bounds/Plotkin.lean` | |
| Griesmer (new) | `∑_{i < k} ⌈d / q^i⌉ ≤ n` | linear, finite field | `LinearCode.griesmer_bound` | `Classical/Bounds/Griesmer.lean` | griesmer |
| MacWilliams | weight enumerator of `C^⊥` from that of `C` | linear, finite field; additive pairing form | `LinearCode.macWilliams`, `ClassicalCode.macWilliams_pairing` | `Classical/Weights/MacWilliams.lean` | |
| Delsarte LP (new) | `|C| f(0) ≤ ∑_j f_j K_j(0)` for every feasible `f` | linear, finite field | `LinearCode.delsarte_bound`, `sum_weightCount_mul_krawtchouk_nonneg` | `Classical/Weights/DelsarteLP.lean` | delsarte_optimal (related) |

## Quantum bounds

| Bound | Statement | Generality | Lean theorem | File | Zoo ids |
|---|---|---|---|---|---|
| Quantum Singleton | `K q^(2δ) ≤ q^n` for distance `≥ δ + 1`, `K ≥ 2` | any code subspace, local dimension `q` | `QCode.singleton_bound`, `singleton_bound_pow` | `Quantum/Code/Enumerators/Singleton.lean` | quantum_mds |
| Quantum Singleton (stabilizer) | `k + 2(d - 1) ≤ n` | qubit stabilizer, `k ≥ 1` | `StabCode.singleton_bound` | `Stabilizer/Hilbert/Detection.lean` | quantum_mds |
| EA quantum Singleton | `k + 2(d - 1) ≤ n + c` | entanglement-assisted, `2(d - 1) ≤ n` | `EAQECC.singleton_bound` | `Stabilizer/CodeFamilies/EAQECC.lean` | |
| Quantum Hamming | `K ∑_{j ≤ t} (n choose j)(q² - 1)^j ≤ q^n` | any code subspace, nondegenerate | `QCode.hamming_bound` | `Quantum/Code/Bounds.lean` | quantum_perfect |
| Quantum Hamming (stabilizer) | `(∑_{j ≤ t} (n choose j) 3^j) 2^k ≤ 2^n` | qubit stabilizer, nondegenerate | `StabCode.hamming_bound` | `Stabilizer/Bounds/Counting.lean` | quantum_perfect |
| Stabilizer GV | `2^k ∑_{j < d} (n choose j) 3^j ≤ 2^n` gives `[[n, k, ≥ d]]` | qubit stabilizer | `StabCode.exists_distGE_of_gilbertVarshamov` | `Stabilizer/Bounds/Counting.lean` | |
| Stabilizer GV, sharp and entropy forms | as above, sharp count and rate form | qubit stabilizer | `exists_distGE_of_gilbertVarshamov_sharp`, `exists_distGE_of_gilbertVarshamov_entropy` | `Stabilizer/Bounds/CodeCounting.lean` | |
| Qudit GV | `p^k ∑_{j < d} (n choose j)(p² - 1)^j ≤ p^n` | odd prime `p`; prime powers `GF(q)` | `exists_distGE_of_gilbertVarshamov`, `exists_isTrue_distGE_of_gilbertVarshamov`, `exists_hasParams_of_gilbertVarshamov` | `Stabilizer/Qudit/CodeFamilies.lean`, `Stabilizer/Qudit/PrimePowerCodes.lean` | |
| CSS GV (new) | `((∑_{j<d} (n choose j)) - 1)((2^(n-b) - 1) + (2^(n-a) - 1)) < 2^n - 1` gives a CSS code with `dim C_X = a`, `dim C_Z = b`, `k = n - a - b`, distance `≥ d` | qubit CSS | `CSSCode.exists_distGE_of_gilbertVarshamov`, `exists_distGE_of_gilbertVarshamov'` | `Codes/Bounds/CSSGilbertVarshamov.lean` | `css` |
| Quantum MacWilliams and LP | MacWilliams identities, shadow, LP bound | stabilizer, general codes, qudits | see `Stabilizer/Bounds/MacWilliams.lean`, `Quantum/Code/Enumerators/WeightEnumerator.lean`, `Quantum/Code/Enumerators/LinearProgramming.lean`, `Quantum/Code/Enumerators/QuditEnumerator.lean`, `Quantum/Code/Enumerators/QuditLinearProgramming.lean` | | |
| Phantom-code Hamming | CSS phantom-code Hamming bound | Local fix on sector nondegeneracy | | `Codes/Phantom/HammingBound.lean` | |

## Saturation predicates

| Predicate | Meaning | File | Zoo id |
|---|---|---|---|
| `ClassicalCode.IsPerfect C t` | distance `≥ 2t + 1` and the Hamming bound holds with equality | `Classical/Bounds/HammingAndGilbertVarshamov.lean` | `perfect` |
| `ClassicalCode.IsMDS`, `LinearCode.IsMDS` | Singleton bound with equality | `Classical/Bounds/Singleton.lean` | mds |
| `LinearCode.MeetsGriesmer C` (new) | `∃ d, minDist C = d ∧ griesmerSum q k d = n` | `Codes/Bounds/ClassicalSaturation.lean` | griesmer |
| `QCode.IsQuantumMDS`, `StabCode.IsQuantumMDS` (new) | quantum Singleton bound with equality (`K ≥ 2`, resp. `k ≥ 1`) | `Codes/Bounds/QuantumMDS.lean` | quantum_mds |
| `QCode.IsQuantumPerfect`, `StabCode.IsQuantumPerfect` (new) | distance `≥ 2t + 1` and the quantum Hamming bound with equality | `Codes/Bounds/QuantumMDS.lean` | quantum_perfect |

The stabilizer and Hilbert-space forms agree: `StabCode.isQuantumMDS_codeSpace_iff`,
`StabCode.isQuantumPerfect_codeSpace_iff`. An MDS or perfect code has exactly the
saturating distance: `IsQuantumMDS.distance_eq`, and the `isQuantumPerfect_iff_le` lemmas
turn the inequality direction into an equality.

## Saturating codes

All in `Codes/Bounds/ClassicalSaturation.lean` or `Codes/Bounds/QuantumSaturation.lean`
unless stated.

| Code | Bound saturated | Lean theorem | Zoo ids |
|---|---|---|---|
| binary Hamming codes `[2^r - 1, 2^r - r - 1, 3]` | Hamming (perfect) | `isPerfect_binaryHammingCode`; any Hamming matrix: `Matrix.IsHammingMatrix.isPerfect` | hamming, perfect_binary |
| `[7, 4, 3]` Hamming code | Hamming, Griesmer | `Hamming743.meetsGriesmer` | hamming743 |
| binary repetition code of odd length `2t + 1` | Hamming (perfect) | `LinearCode.isPerfect_repetitionCode` | `repetition`, perfect_binary |
| repetition code (any field) | Singleton (MDS), Griesmer, Plotkin | `isMDS_repetitionCode`, `meetsGriesmer_repetitionCode`, `plotkin_eq_repetitionCode` | `repetition`, `q-ary_repetition` |
| parity-check codes (duals of repetition, `n ≥ 2`) | Singleton (MDS) | `LinearCode.isMDS_dual_repetitionCode` | parity_check, `q-ary_parity_check` |
| simplex codes `[2^r - 1, r, 2^(r-1)]` | Griesmer, Plotkin | `meetsGriesmer_dual_binaryHammingCode`, `plotkin_eq_dual_binaryHammingCode`, `Hamming743.meetsGriesmer_dual` | `simplex` |
| Reed–Solomon codes, `1 ≤ k ≤ n ≤ q` | Singleton (MDS), Griesmer | `isMDS_reedSolomon`, `meetsGriesmer_reedSolomon`; general: `LinearCode.IsMDS.meetsGriesmer` | reed_solomon, mds |
| `[[5, 1, 3]]` code | quantum Hamming (perfect) and quantum Singleton (MDS) | `FiveQubit513.isQuantumPerfect_cyclic`, `isQuantumMDS_cyclic`, the `ofGF4` and `codeSpace` versions | stab_5_1_3, quantum_perfect, quantum_mds |
| `[[4, 2, 2]]` code | quantum Singleton (MDS) | `Code422.isQuantumMDS_code` | stab_4_2_2, quantum_mds |
| `[[n, n - 2, 2]]` codes, `n` even, `n ≥ 4` | quantum Singleton (MDS) | `EvenQubitDistTwo.isQuantumMDS_code` | iceberg, quantum_mds |
| GF(4) quantum Hamming codes `[[(4^r - 1)/3, n - 2r, 3]]` | quantum Hamming (perfect) | `GF4Hamming.isQuantumPerfect_code` | quantum_perfect |

Codes shown not to saturate:

| Code | Lean theorem | Zoo id |
|---|---|---|
| `[[7, 1, 3]]` Steane code: not quantum perfect, not quantum MDS | `Steane713.not_isQuantumPerfect`, `Steane713.not_isQuantumMDS` | `steane` |
| `[[9, 1, 3]]` Shor code: not quantum perfect, not quantum MDS | `Shor913.not_isQuantumPerfect`, `Shor913.not_isQuantumMDS` | shor_nine |

## Not done

- **Golay codes** (Zoo golay, extended_golay, qubit_golay): the codes and their parameters
  are in `Codes/Zoo/ClassicalSmall.lean` and `Codes/Zoo/QuantumGolay.lean`; their saturation
  of the Hamming bound (the binary Golay code is perfect) is not stated.
- **Delsarte LP for nonlinear codes**: needs the distance distribution of an arbitrary code
  and its Krawtchouk nonnegativity; only the linear case is proved.
- The Zoo entry quantum_hamming is the Gottesman `[[2^r, 2^r - r - 2, 3]]` family
  (`Codes/Families/Gottesman.lean`); these codes do not saturate the quantum Hamming bound and
  are not listed above. The GF(4) family above is linked to quantum_perfect only.
- The new modules under `Codes/Bounds/` and `Classical/{Bounds/Plotkin,Bounds/Griesmer,Weights/DelsarteLP}.lean`
  are not yet imported by the root `FTQCLean.lean`; regenerate it with `tools/gen_root.sh`.
