# Coverage of Crépeau, Gottesman and Smith on multiparty quantum computation

**Source.** C. Crépeau, D. Gottesman and A. Smith, *Secure multi-party quantum computation*,
STOC 2002, arXiv:quant-ph/0206138. Read in full from the TeX source, December 2026.

**Statuses.** *proved*: a Lean theorem states the assertion. *narrower*: a Lean theorem states a
part of it; the part is named. *missing*: a mathematical assertion with no Lean theorem. *source*:
the assertion is wrong or imprecise as printed; the correction is given.

**In short.** The codes, the gates on shares and the soundness of the checks are proved for a fixed
set of cheaters. The two security theorems, 3.4 and 5.4, are not: the library has no model of a
protocol with an adversary who acts in every round, and no ideal model to compare with.

The library writes thresholds `k = δ + 1` in place of degrees `δ`.

## Section 1.3: codes and gates

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| The Reed–Solomon code `V^δ` has distance `n - δ` | proved | `LinearCode.card_lt_hammingNorm_add_of_mem_reedSolomon` |
| The dual of `V^δ` is `V₀^δ'` rescaled, `δ' = n - δ - 1` | proved | `PolynomialSharing.exists_isShare_of_dualMoment_eq_zero`, with the weights `PolynomialSharing.nodeWeight` |
| `C^δ` encodes one qupit and has distance `δ + 1` for `δ < n/2` | proved | `FieldStabCode.finrank_codeSpace_polynomialCode`, `FieldStabCode.distGE_polynomialCode` |
| Errors are corrected efficiently from the syndrome | narrower | A decoder exists: `QCode.exists_decoder_doubled`. Its running time is missing |
| The gates (1) to (6) are universal | proved | `FTQCLean.AharonovBenOr.PrimeGates.theorem10`, for primes `p > 3`, up to phases |
| `X^c`, SUM, `S_c`, `Z^c` are transversal | proved | `PolynomialSharing.shift_mul_encoder`, `PolynomialSharing.transversal_sumGate_mulVec`, `PolynomialSharing.transversal_mulGate_mulVec`, `PolynomialSharing.transversalPhase_mul_encoder`, for these codes. The assertion for every CSS code is missing |
| Measurement of every share tolerates `δ/2` false outcomes | proved | `PolynomialSharing.IsShare.eq_of_agree_off` |
| The transversal Fourier transform maps `C^δ` to `C^δ'` | proved | `PolynomialSharing.transversalFourier_mulVec_shareState` |
| For `n = 2δ + 1` it is the logical Fourier transform on the same code | proved | `PolynomialSharing.blockOp_transversalFourier_mul_encoder` |
| For `n = 3δ + 1` the Toffoli gate is transversal up to degree reduction | proved | `PolynomialSharing.permMatrix_transversalToffoli_mul_encoderMixed`, into a block of degree `δ' ≥ 2δ` |
| Degree reduction by the circuit of Gottesman and Bennett | proved | `PolynomialSharing.degreeReduction`, for every outcome and for data entangled with other systems. With at most `t` false outcomes the correction is the same if `n ≥ δ' + 1 + 2t`: `PolynomialSharing.existsUnique_outcome` |

## Section 2: neighbourhoods

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| `N_B ⊊ ST_B ⊊ C_B`, and only `C_B` is always a subspace | missing | `N_B` and `ST_B` are not defined |
| Lemma 2.1: a state in `C_B` is a mixture of combinations of `E_j φ_j`, with `E_j` on `B` and `φ_j` in the code | proved | `VQSS.consistentProj_mulVec_mem_errorSpace`, for the vectors of the mixture |
| Proposition 2.2: the decoder and the ideal recovery agree on `C_B` | proved | `VQSS.map_eq_map_of_consistent`, for any two channels that correct the errors on `B` |
| The conditions `d > 2t + 1` and weight less than `t` before Proposition 2.2 | source | Should be `d ≥ 2t + 1` and weight at most `t`. See `docs/paper-gaps/cgs_vqss_corrections.tex` |

## Section 3: verifiable quantum secret sharing

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Definition 1, 2-GOOD trees, with the sets `B` and `B_i` found during the protocol | narrower | `VQSS.AgreesOn` with a set of cheaters that is fixed in advance. The sets found in the protocol are missing |
| Protocols 1 and 2 | narrower | `VQSS.afterRounds`: the checks with random coefficients in both bases, on all `n²` shares. The order differs: all data and phase ancillas are checked in one step. The dealing by the players is missing |
| Lemma 3.1: the dealer is caught, or the tree is 2-GOOD in both bases | narrower | `VQSS.average_afterRounds_consistent`, with error `\|F\|^(-m) + \|F\|^(-k)`, for the schedule and the fixed set above |
| Lemma 3.2: ideal recovery and decoder agree on 2-GOOD trees, and the cheaters cannot change the result | proved | `QCode.exists_decoder_doubled_binding`, `FieldStabCode.exists_vqss_binding`, for the fixed set above |
| Lemma 3.3: an honest dealer's secret is restored | narrower | Exactly, after any operation of `t` cheaters on the finished sharing: `FieldStabCode.exists_vqss`. An honest dealer passes: `VQSS.multiBitPasses_of_mem`. Cheaters who act during the protocol are missing |
| Theorem 3.4: the protocols are statistically secure for `t < n/4` | narrower | `FieldStabCode.vqss_doubled_schedule` proves binding and recovery, `QCode.learnsNothing_doubled` proves that the cheaters learn nothing from the finished sharing. The simulation is missing |
| Three rounds, `O(n + log 1/ε)` qubits for each player | missing | Needs a model of rounds and communication |
| Linear gates and the Fourier transform on sharings of one dealer | narrower | On sharings of one level: `PolynomialSharing.circuit_mul_encoder` and the Fourier theorem above |
| The dealer can prove that the secret is `\|0⟩` or `∑ₐ \|a⟩` | missing | `PolynomialSharing.magicTest_mulVec_eq_self_iff` is a test of this kind, for the magic state |

## Section 4: the lower bound

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Lemma 4.1: no scheme for 4 players tolerates one cheater | proved | `QCode.four_mul_lt_card_players` with `t = 1`, for the state after the sharing phase, also when systems were discarded |
| Theorem 4.2: no scheme for `n` players tolerates every set of `⌈n/4⌉` cheaters | proved | `QCode.not_corrects_ceil_players`, in the same sense, for exact reconstruction |
| The same for approximate reconstruction | missing | Needs an approximate Singleton bound |

## Section 5: multiparty computation

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Protocol 3 and Lemma 5.1, Lemma 5.2: sharing with one qupit for each player | missing | The encoder as a circuit on shares, and its verification |
| Lemma 5.3: computing on states in `C_C` and decoding is the same as decoding and applying `U` | narrower | For honest sharings: linear and phase gates `PolynomialSharing.circuit_mulVec_encoder`, the Toffoli gate and degree reduction above. Against `t` cheaters: a Toffoli gate by a magic state, `PolynomialSharing.toffoli_decoded_cheaters`. A circuit of all gates with cheaters is missing |
| Theorem 5.4: Protocol 4 is statistically secure for `t < n/6` | missing | Needs the simulation and the protocol |
