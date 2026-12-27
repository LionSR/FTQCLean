# Coverage of Fowler's proof of a threshold for matching

**Source.** A. G. Fowler, *Proof of finite surface code threshold for matching*,
arXiv:1206.0800v2, Phys. Rev. Lett. 109, 180502 (2012). Read in full from the TeX source,
December 2026.

**Statuses.** *proved*: a Lean theorem states the assertion. *narrower*: a Lean theorem states a
part of it; the part is named. *missing*: a mathematical assertion with no Lean theorem. *source*:
the assertion is wrong or imprecise as printed; the correction is given. Statements about
experiments, and thresholds quoted from other papers, have no row.

## Errors and circuits

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| All operators `M_i` commute | proved | `Planar.patch` is a CSS code, for a patch of any size |
| A general error on a qubit is a combination of `I`, `X`, `XZ`, `Z` | proved | `Fowler.eq_pauli_combination` |
| The next check measurements project the error to one of the four, and the outcomes tell which | proved | `Fowler.checkProj_mulVec_error`, for one check of each type. The other two checks next to the qubit give the same outcomes |
| A CNOT gate copies `X` from the control to the target and `Z` from the target to the control | proved | `PauliAut.cnot_X_control`, `PauliAut.cnot_Z_target` |
| The circuits of Fig. 2 run in parallel on a patch of any size | proved | `FowlerCircuit.circuit`; every qubit has one operation in each step: `FowlerCircuit.existsUnique_op` |
| Noise of strength `p` on every preparation, gate, waiting step and measurement | proved | `TimedCircuit.depolWeight`, the definition of the noise; it is a probability distribution with independent faults |

## The matching graph

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Every single error flips the detectors at the ends of one line, or of a line to a boundary | proved | `FowlerCircuit.matchingGraph`, for both types of checks |
| Every dot has at most 12 neighbours | proved | `FowlerCircuit.card_directions_le`; for the graph as a cubic lattice `Fowler.degree_surfaceMatchingGraph_le_twelve` |
| The probability of a line is a polynomial in `p`, linear for small `p` | narrower | Linear upper bounds: `FowlerCircuit.rate_le`. The exact polynomial is missing |
| The likeliest line has `ε < 14p/5` | source | False for the circuits of Fig. 2, where it is `72p/15` away from the boundaries and larger on them. See `docs/paper-gaps/fowler_line_rates.tex` |
| A minimum-weight matching with weight 1 for each line exists | proved | `FowlerCircuit.exists_isUnitMatchingDecoder` |
| Edmonds' algorithm finds it | proved | `Blossom.algorithm_correct`, for matchings of maximum weight. For any `MatchingGraph` with injective detector positions (including patches with boundaries), `MatchingGraph.isMinCost_blossomDecoder` and `MatchingGraph.isMinCost_linkCost_weightedBlossomDecoder` wrap `MatchingDecoder.chainOf_blossom_minimum` (using edge subdivision for positive integer weights); `FowlerCircuit.isUnitMatchingDecoder_blossomDecoder`, `FowlerCircuit.isMinWeightMatching_blossomDecoder`, `FowlerCircuit.isMinWeightMatching_repeatedBlossomDecoder`, and the concrete weighted blossom decoders (`eightStepBlossomDecoder`, `sixStepBlossomDecoder`, `repeatedWeightedBlossomDecoder`, `repeatedRegionBlossomDecoder`, `repeatedMisreportBlossomDecoder`) instantiate it directly (and `Toric.decode_via_maxWeight` covers the toric code) |
| The algorithm is efficient, so the classical overhead is modest | missing | Only termination is proved |

## The threshold

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| If matching fails, a path between opposite boundaries has errors on at least half of its lines | proved | `MatchingGraph.exists_halfFaulty_path` |
| A path between opposite boundaries has at least `n + 1` lines | proved | `Fowler.length_ge_of_crossing`; on the circuit it is part of `FowlerCircuit.unitWeight_logicalFail_le` |
| At most `3n² 11^(m-1)` paths of length `m` | proved | `Fowler.card_nonBacktrackingWalk_surfaceBoundary_le` |
| The probability that half of `m` given lines have errors is at most `2^m ε^⌈m/2⌉` | proved | Inside `Fowler.prob_logicalFail_le_general` |
| The bound on the logical error rate, the last displayed equation | proved | `Fowler.prob_logicalFail_le_surface` |
| It tends to 0 for `ε < 1/484` | proved | `Fowler.tendsto_zero_surface` |
| Logical errors are exponentially suppressed with the distance | proved | `FowlerCircuit.eightStep_unitWeight_logicalFail_le`, with the factor `ρ^d` |
| The threshold is at least `7.4·10⁻⁴` | source | Rests on `ε < 14p/5`, and `5/6776` is rounded up. With weight 1 the proof gives `5/11616 ≈ 4.30·10⁻⁴` for the circuits of Fig. 2 (`FowlerCircuit.eightStep_unitWeight_logicalFail_le`, `FowlerCircuit.eightStep_blossom_tvDist_memoryLaw_le`) and `15/25168 ≈ 5.96·10⁻⁴` for six steps (`FowlerCircuit.sixStep_unitWeight_logicalFail_le`, `FowlerCircuit.sixStep_blossom_tvDist_memoryLaw_le`). With weighted matching the library proves `1/980` and `1/760` (`FowlerCircuit.eightStep_logicalFail_le`, `FowlerCircuit.sixStep_logicalFail_le`), improved with boundary-aware time-edge rates to `1/960 > 1.04·10⁻³` and `1/740 > 1.35·10⁻³` (`FowlerCircuit.eightStep_tvDist_memoryLaw_le_of_side`, `FowlerCircuit.sixStep_tvDist_memoryLaw_le_of_side`), and directly with fixed `p`-independent integer-weighted Edmonds' blossom decoders (`FowlerCircuit.eightStep_weightedBlossom_tvDist_memoryLaw_le`, `FowlerCircuit.sixStep_weightedBlossom_tvDist_memoryLaw_le`). On the repeated-measurement circuit without ancilla reset (`1009.3686`, Fig. 1), the library proves `1.5·10⁻³` with unweighted Edmonds' blossom (`FowlerCircuit.tvDist_repeatedLaw_blossom_le`), `1.66·10⁻³` with weighted matching and weighted Edmonds' blossom (`FowlerCircuit.tvDist_repeatedLaw_weighted_le`, `FowlerCircuit.tvDist_repeatedLaw_weightedBlossom_le`), the full threshold region up to `2.16·10⁻³` with weighted Edmonds' blossom (`FowlerCircuit.OpRates.InRegion.tvDist_repeatedLaw_le`, `FowlerCircuit.OpRates.InRegion.tvDist_repeatedLaw_blossom_le`), and `1.1·10⁻³` under arbitrary projection/report splits with weighted Edmonds' blossom (`FowlerCircuit.tvDist_repeatedLaw_le_of_misreport`, `FowlerCircuit.tvDist_repeatedLaw_misreportBlossom_le`) |
| Arbitrarily reliable quantum computation is possible below the threshold | narrower | For a memory, as in the proof of the paper: `FowlerCircuit.eightStep_unitWeight_tvDist_memoryLaw_le` bounds the error of the measured logical operator. The paper has no logical gates. Lattice surgery is in other files, with other thresholds |
