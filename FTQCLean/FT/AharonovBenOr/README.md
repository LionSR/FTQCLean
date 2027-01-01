# Aharonov–Ben-Or: source guide

D. Aharonov, M. Ben-Or, *Fault-tolerant quantum computation with constant error rate*,
SIAM J. Comput. **38** (2008) 1207–1282, [arXiv:quant-ph/9906129](https://arxiv.org/abs/quant-ph/9906129).

Module names follow directories; namespaces do not (they start with `FTQCLean.AharonovBenOr`).

## Layers

A module may import only from its own directory's layer or from layers above it in this table.
Subdirectories do not import each other in a cycle either. Keep both properties when you add a file.

A module covers one topic, in about 300 to 1000 lines and never more than 1500. Its docstring says what
it proves, and its `##` headings divide it into parts. Put a new lemma in the module on its topic; do not
start a module for one lemma.

| Directory | Content | Specific to the paper? |
|---|---|---|
| `Foundation/` | Recursive majority, hierarchically sparse sets, bad-rectangle counting, supported channels, signed fault expansions | no |
| `Network/` | Timed noisy circuits as finite networks: substitution, channels and pullbacks, level reduction, responses to faults, implementation by another gate set | no |
| `Gadget/` | Gadgets for CSS and polynomial codes: syndromes, cats, recovery, verified ancilla factories, targets, native rectangles, repetition codes | partly |
| `PolynomialMachine/` | The timed gate library of the polynomial code, from primitive programs to its thresholds | yes |
| `CSSMachine/` | The gate library of the CSS codes from punctured doubly-even self-dual codes (Theorem 5) | yes |
| `Codes/` | From basic errors to general errors, and the codes of cosets of linear codes (Theorems 2, 3 and 4); one fault in the arXiv version's preparation of the encoded zero | no |
| `Compiler/` | Finite-precision Solovay–Kitaev, dilation and compilation of a circuit gate by gate | no |
| `Hardware/` | Change of local dimension; compilation to any finite universal gate set; universality of a gate set with one Fourier gate | no |
| `Gates/` | Universality of the paper's CSS and prime-field gate sets (Theorems 10 and 11, Lemmas 6 to 8); effectivity of gate descriptions | yes |
| `Threshold/` | Thresholds for stochastic and general local noise on one circuit, with repeated classical inputs | yes |
| `BitMachine/` | Integer and matrix arithmetic in polynomial time, and a machine for the compiler | no |
| `Numbers/` | Polynomial-time computable and algebraic matrix entries, and printing of approximating circuits (Theorems 7 and 8) | no |
| `Printer/` | Polynomial-time machines that print the fault-tolerant circuit, and the reader of the printed file | yes |
| `Computation/` | Quantum computation codes (Definitions 17 and 20) and the theorems for a supplied code (Theorems 12–14) | yes |
| `Lattice/` | Routing by SWAP gates, and the threshold on a lattice (Theorem 15) | partly |

The density of gate sets does not belong to this paper alone and is in `FTQCLean/FT/Synthesis/Universality`: a
criterion for a dense subgroup of the unitary group, projective universality and Solovay–Kitaev up to
a phase, universality on larger registers (Theorem 9), and subgroups which contain the unitary groups
of subspaces (Lemmas 2 to 5). The closure properties of polynomial-time functions on Turing machines are
in `FTQCLean/ForMathlib/Computability`.

## Inside `Computation/`

From the bottom up:

| Directories | Content |
|---|---|
| `Post`, `Code`, `Procedure` | The definition of a computation code; correction, spread, and the noisy one-pass rectangle |
| `Book`, `Response`, `Run`, `Input` | Recursive substitution of the procedures, responses to sparse faults, one timed run, raw classical inputs |
| `Layout` | Circuits laid out on a set of sites; the layers of a circuit of `QICLean` as timed circuits |
| `Reserve`, `Supply`, `Radius`, `Seam` | Procedures of larger spread, and the padding needed at their joins |
| `Charge`, `Memory`, `Pulse`, `Exposure` | Signed fault weights at spread two, and noisy readout |
| `Quantum`, `Reference`, `Coding`, `Digits`, `Interface` | Encoded inputs, reference systems, digit readout and quantum interfaces |
| `Printer`, `Selector`, `Selection`, `Bank` | Circuits chosen by the classical input, and their machines |
| `Press`, `Bridge`, `DigitPress`, `Recast` | The final resource statements: polynomial time, input width, and codes given over another gate set |
| `Concatenation` | A computation code from a one-level book by concatenation (see below); `Base` has the one-level data of the polynomial code over a universal gate set |
| `Direct` | The polynomial and CSS codes of the paper as computation codes, with spread one |

The main theorems:

| Theorem | Module |
|---|---|
| Theorems 12 and 13 at unit spread | `Run/UnitSpread` |
| Repeated classical inputs; larger spread; spread two | `Input/Threshold`; `Radius/Threshold`; `Charge/SignedWeights` |
| Inputs selected by a classical word, without a logical control | `Selection/Threshold`, `Bank/Threshold` |
| Another universal hardware | `Digits/Threshold`, `Supply/Hardware`, `Bridge/Threshold` |
| Open circuits and quantum inputs | `Quantum/EncodedInput`, `Reference/ReferenceSystem`, `Coding/OpenCompiler`, `Interface/OpenHardware` |
| Polynomial-time compilation | `Press/Compiler`, `DigitPress/Compiler`, `Printer/OpenCompiler`, `Recast/ChangeOfGates` |

Theorem 6, the fault-tolerant procedures for polynomial codes of degree at least two, is in
`PolynomialMachine/Library/Procedures.lean`: `gate_procedure`, `encode_procedure`,
`decode_procedure`, `repair_procedure` and `repair_channel`. The statement they share is
`FaultTolerant` in `PolynomialMachine/Program/Simulation.lean`: an error is a combination of
operators on one letter of every block.

Theorem 5, the same for the CSS codes of Section 4 with distance at least three, is in
`CSSMachine/Procedures.lean`, under the same names. One fault affects one bit of every block; the paper
allows four. The two theorems share the general part of `PolynomialMachine/Library/Procedures.lean`
(`gate_procedures`), which takes the encoder of any block code. The construction of the ancilla for the
Toffoli gate differs from the paper: see `docs/paper-gaps/abo08_css_ancilla.tex`. So does the
preparation of the encoded zero: `StatePreparation.preparation_fault` and
`docs/paper-gaps/abo08_state_preparation.tex` show that the one in the arXiv version does not tolerate
one fault.

Theorem 14 without a code among the hypotheses is in
`Computation/Concatenation/Threshold.lean` (`theorem14`, `theorem14_programs`).
The output of the noisy circuit is read by a recursive vote that is fixed before the circuit
(`VotingRule` in `Hardware/Dimension/VotingRule.lean`). `Computation/Concatenation/SharedNoise.lean` has the version
for exponentially decaying correlations (`theorem14_decaying`), with the same threshold. It follows from
`CorrelatedNoise.statDist_out_le` in `FT/Threshold/Noise/CorrelatedNoise.lean`, which applies to every noisy circuit of the
library; for the lattice it is `Lattice.Simulates.statDist_correlatedNoise`, and for a protocol family
`ProtocolFamily.Tolerates.correlated`.
In these theorems the noise of a fault path is a `Rows.Adversary`: blank environment wires that
persist through the computation, and in every time step one channel on them and the struck wires
(`Network/Response/Environment.lean`).
`Threshold/Replay/SharedNoise.lean` connects this to the noise model of the rest of
the library: the noisy circuit is a `NoisyCircuit`, and the noise is any local stochastic `AdvNoise`
(`Rows.Accurate.statDist_advNoise`). `theorem14_advNoise` and `Lattice.Simulates.statDist_advNoise` are
Theorems 14 and 15 in it. `Definition20.theorem12_threshold` and `theorem14_threshold` (`Computation/Concatenation/SharedThreshold.lean`) and
`Lattice.theorem15_threshold` (`Lattice/SharedThreshold.lean`) state them with the threshold of
Gottesman, Definition 14.10 (`ProtocolFamily.threshold`): the simulations form a protocol family
whose threshold is at least a positive number that depends only on the gate set of the hardware,
and on the dimension.

Theorem 15, for circuits with gates between neighbours on a lattice of any dimension, is `theorem15`
in `Lattice/Main.lean`. No code is among its hypotheses, and the output is again read by a
`VotingRule`.

## Inside `Lattice/`

| Files | Content |
|---|---|
| `Transport*` | Circuits laid out on sites (`LaidOut`, in `Computation/Layout/Sites`) stay laid out under scheduling, compilation gate by gate, and stretching of the lattice |
| `Routing*` | Every circuit without geometry runs on a connected set of sites with SWAP gates between neighbours; `Behaviour` is the calculus of operator spaces that keeps track of the faults |
| `Release`, `Simulation` | The recursive simulation for a gate set with SWAP |
| `Cell`, `Library`, `CodeBook`, `Backend` | The cells of the gates in the stretched lattice, and the three layers of the simulation in them: gate library, code, hardware |
| `Threshold`, `Main` | The theorem for a supplied code, and Theorem 15 |
| `LayeredCircuits`, `SharedThreshold` | Theorem 15 for the layered circuits of `QICLean`, and with the threshold of a protocol family |

The code must tolerate as many faults in one procedure as a faulty SWAP gate can cause.
`Computation/Concatenation/ManyFaults*.lean` builds a code that tolerates any given number of faults.

## The computation code

`Computation/Concatenation/Existence.lean` gives instances of `Definition20`. The construction is general:

1. `Level G c m` is the input: a book of gadgets that tolerates one fault, and a recovery that corrects one
   site. `Base/OneLevel.lean` has it for the polynomial code on 13 sites over the field of 17 elements.
2. `DeepRecovery`, `TowerProcedures`: recovery, gates and decoding with many levels.
3. `Registers`: the code `c.tower t r` has `r` lower levels, and every site of them is encoded in `t` more.
4. `TowerRecovery`, `TowerGadgets`: its procedures. Each one ends with recovery of the top levels, so `n`
   faults leave at most `n` bad blocks of these levels (`Finish`, `near`).
5. `SpreadOfSteps`, `TowerCode`: the spread conditions, and `Level.towerCode : Definition20 …`.

To use another code, give its `Level` and apply `Level.exists_code`.

The spread of these codes is larger than one. `shieldedCode` in `Concatenation/ShieldedCode.lean` shows
that every block code `C` with exact circuits is a computation code of spread one:

1. `BlockCircuits` is the input: circuits for `C`, exact without faults, that correct `q` errors, encode,
   decode and copy a letter. For the code of an encoder of one letter, `Base/BlockEncoder.lean`
   has the last three. A `Level` for another code over the same gates is needed too.
2. `CircuitRows`, `SiteEncoding`: circuits that encode every site of a register into a concatenated code
   and decode it again, with no interaction between the sites.
3. `ShieldedCircuit`: a circuit between these two, in its fault-tolerant version. With `n` faults at most
   `n` sites of the output are damaged.

`Computation/Direct/PolynomialCodes.lean` applies it to the polynomial codes, and
`Computation/Direct/CSSCodes.lean` to the CSS codes of Section 4. For the second, the circuits are over
the finite gate set of `Base/CSSLetters.lean` on five qubits, and the concatenated code is made from the
Golay code.

## Statement by statement

The numbers are those of the journal. In the arXiv version Theorems 2 to 6 are Theorems 1 to 5, and
Lemmas 2 to 13 are Lemmas 1 to 12. All names start with `FTQCLean.AharonovBenOr`,
except those of Theorem 9 and Lemmas 2 to 5, which start with `FTQCLean`.

| Paper | Lean | Remarks |
|---|---|---|
| Theorem 2 | `BasicErrors.theorem2`; `corrects_noise` for any spanning family | qudits of prime dimension |
| Theorem 3 | `BasicErrors.theorem3`, `finrank_cosetCode` | with the printed procedure, over any prime field; the code is the library's `QuditStabCode.ofCSS` (`cosetCode_eq_codeSpace`) and has distance at least `2t + 1` in the sense of `QCode.DistGE` (`cosetCode_distGE`) |
| Theorem 4 | `BasicErrors.theorem4`, `polynomialCosets_distGE` | |
| Theorem 5 | `gate_procedure` and the other procedures in `CSSMachine/Procedures` | distance at least three; another ancilla |
| Theorem 6 | the same names in `PolynomialMachine/Library/Procedures` | degree at least two |
| Theorem 7 | `theorem7_*` in `Numbers/Printing/TheoremSeven`, `Printer/Wiring/TheoremFourteen` | the running time needs computable gate entries: `theorem7_obstruction` |
| Theorem 8 | `theorem8_polytime` in `Numbers/Computable/Compiler` | up to a phase, and with computable entries: `phase_gap`, `theorem8_obstruction` |
| Theorem 9 | `GateDensity.Universal.extension` in `FT/Synthesis/Universality/RegisterExtension` | with the scalar phases |
| Theorem 10 | `PrimeGates.theorem10` | five qudits |
| Theorem 11 | `theorem11` in `Gates/CSS/Universality` | |
| Theorems 12, 13 | `Definition20.theorem12_13_selected` in `Computation/Bank/Threshold`, `Definition20.theorem12_13_native` in `Computation/Run/UnitSpread` | the procedures of the supplied code are substituted recursively, with classical input and without input; the code corrects `q ≥ 2ℓ` errors, `ℓ` the spread |
| Theorems 12, 13 for every `q` | `theorem12`, `theorem13` in `Computation/Code/Threshold` | the gate set of any code of Definition 20 has a threshold; the simulation uses another code, compiled to these gates |
| Definitions 17, 20 | `StepwiseSpread`, `Spread`, `Definition20`, `Definition20.Stepwise` in `Computation/Code/Definition` | `Definition20` bounds the damage of all faults together. The printed clauses, one fault at a time, are `Stepwise`; they imply the others, and the converse is false for a circuit with spread one and `q = 2` (`spread_not_stepwise` in `Computation/Direct/SpreadSeparation`) |
| Section 7.7 as a level reduction | `Corrects.levelReduction`, `Corrects.levelReduces` in `Computation/Book/SharedLevels` | the recursive simulation is an instance of the library's `LevelReduction`, with ideal decoding at the end |
| Section 7.6, the threshold of a code | `threshold_condition_iff`, `Corrects.statDist_encoded_thresholdRate` in `Computation/Book/SharedLevels` | the threshold is `(m choose k + 1) ^ (-1 / k)`, the library's `thresholdRate`. The number printed in the arXiv version has the exponent `-k`, which is smaller for `k > 1` (`printed_threshold_le`) |
| Computation codes as error-correcting codes | `Definition20.distGE`, `Corrects.isQECCWith`, `Corrects.idealDecoder` in `Computation/Code/Distance` | a code of Definition 20 for `q` errors has distance at least `2q + 1` in the sense of `QCode.DistGE`, and recovery decodes it in the sense of `IsQECCWith`, so it is a code with an ideal decoder (`QCode.IdealDecoder`) |
| Polynomial codes as computation codes | `polynomialComputationCode` in `Computation/Direct/PolynomialCodes`; `polynomialUnitCode_stepwise` in `Computation/Direct/UnitCode` | `3d + 1` sites, `q ≤ d/2` errors (no circuit corrects more: `two_mul_le` in `Computation/Concatenation/Base/PolynomialCode`), spread one, more than 13 letters; the printed clauses for `q = 1` only. The procedures are not the printed ones |
| The two families as codes of the library | `cssCode_codeSpace`, `le_cssCode_distance`, `polynomialCode_codeSpace`, `polynomialCode_distance` in `Computation/Direct/CodeSpaces` | the encoded states are the code spaces of a `CSSCode` and of a `QuditStabCode`; the polynomial codes have distance exactly `d + 1` |
| CSS codes as computation codes | `css_computation_code` in `Computation/Direct/CSSCodes` | the codes of Theorem 5, for all `q` with distance at least `2q + 1`; spread one, faults counted together. The procedures are not the printed ones |
| Theorem 14 | `theorem14` in `Computation/Concatenation/Threshold` | no code among the hypotheses |
| Theorem 14 for every bounded source alphabet | `theorem14_bounded` in `Computation/Concatenation/LayeredCircuits` | the source gates are any trace-preserving gates on at most `b` qudits of the letters of the hardware; the space is counted against the space of the source circuit |
| Theorem 14 for source qudits of any dimension | `theorem14_dimensions`, and for layered and unitary circuits `theorem14_layeredCircuit_dimensions`, `theorem14_unitaryCircuit_dimensions`, in `Computation/Concatenation/LayeredCircuits` | the source qudits have any finite alphabet `X`; each source letter is encoded by `|X|` letters of the hardware with one encoding for all circuits, and every output letter is decoded separately; the costs are counted against the encoded circuit, which has the same events and time steps |
| Theorem 14 for circuits given as in `QICLean` | `theorem14_layeredCircuit`, `theorem14_unitaryCircuit` in `Computation/Concatenation/LayeredCircuits` | layers of arbitrary trace-preserving gates (unitaries, measurements, resets, noise) each on a nonempty cell of at most `w + 1` qudits (only the cells used by the circuit are constrained); one layer is one time step; the ideal output law is `⟨y\| E(\|x⟩⟨x\|) \|y⟩`, for a unitary circuit `‖⟨y\| c \|x⟩‖ ^ 2`; the gates of a layer do not depend on measurement outcomes; the noise is adversarial local stochastic noise, noise with exponentially decaying correlations, or a channel near the identity on every wire after every gate |
| Section 2, why qubits must enter at different times (cited there from Aharonov, Ben-Or, Impagliazzo and Nisan) | `PinskerLogDepth.traceDistance_evolve_le`, `sum_abs_diag_evolve_sub_le` in `FTQCLean/FT/Noise/FreshAncillas/PinskerLogDepth` | without fresh qubits, depolarizing noise brings `n` qudits within `ε` of the maximally mixed state after a time logarithmic in `n` |
| Section 2, specific noise processes | `theorem14_onWires` in `Computation/Concatenation/PhysicalNoise`; `Lattice.Simulates.statDist_onWires` in `Lattice/Main`; `FTQCLean/Quantum/Channel/Diamond/NearIdentity` | Theorems 14 and 15 for an arbitrary channel on every wire after every gate, close to the identity in diamond norm; the distance for errors with a probability, wrong unitaries, amplitude damping and fresh environments |
| Theorem 15 | `theorem15` in `Lattice/Main` | |
| Theorem 15 for circuits given as in `QICLean` | `Lattice.theorem15_layeredCircuit`, `Lattice.theorem15_unitaryCircuit`, `Lattice.onLines_window` in `Lattice/LayeredCircuits` | the qudits are sites of `ℤ^(d+1)`; the gates are arbitrary trace-preserving Kraus families, or unitaries, on at most `w + 1` consecutive sites of a line, for instance the windows of an open chain; a layer counts as one time step; the layers do not depend on measurement outcomes; the noise is adversarial local stochastic noise, noise with exponentially decaying correlations, or a channel near the identity on every wire after every gate |
| Theorems 12, 14 and 15 with the threshold of a protocol family (Gottesman, Definition 14.10) | `Definition20.theorem12_threshold`, `theorem14_threshold` in `Computation/Concatenation/SharedThreshold`, `Lattice.theorem15_threshold` in `Lattice/SharedThreshold` | the levels of the family are numbered by their accuracy, not by the number of concatenations |
| Lemma 1 | `lemma_one` in `Gadget/Rectangle/FieldGates` | |
| Lemma 2 | `SubspaceDensity.lemma2` | the printed hypothesis is too weak: `docs/paper-gaps/abo08_dense_subgroups.tex` |
| Lemmas 3, 4, 5 | `SpecialUnitaryTwo.lemma3`, `SubspaceDensity.lemma4`, `TwoQudits.lemma5` | |
| Lemmas 6, 7, 8 | `PrimeCommutators.lemma6`, `lemma7`, `lemma8` | Lemma 8 by a different proof |
| Lemma 9 | `Corrects.replaced_channel` in `Computation/Book/LevelReduction`; `Corrects.masked` in `Computation/Response/LogicalReadout` | under sparse faults, decoding without faults gives the ideal state from the noisy one, and the noisy vote has the ideal distribution. The deviation is not counted in sites, and the schedule is not the one of Section 7.2 |
| Lemma 10 | `decodedLaw_eq_of_clean_marginal`, `decodedBorn_eq_of_partialTrace_diagonal` | |
| Lemma 11 | `badMass_le`, `bound_eq` | |
| Lemma 12 | `SignedClock.signed_bad_at_depth` | the bad part |
| Lemma 13 | `Corrects.coherent_error` in `Computation/Response/LogicalReadout` | as a bound on the distance to the output distribution of the ideal circuit |

## Where the formal statements are stronger than the source

| Source | Stronger statement | Lean |
|---|---|---|
| Theorem 3, codes over `F_2` | over every prime field, with the printed procedure | `BasicErrors.theorem3` |
| Theorem 2, basic errors | any family of operators spanning the errors | `corrects_noise` |
| Theorems 12 and 13, for a code with spread `ℓ ≤ d` | the gate set of any code of Definition 20 has a threshold, for every number of errors and every spread | `theorem12`, `theorem13` in `Computation/Code/Threshold` |
| Theorem 14, gates of a universal set `G'` approximated by Solovay–Kitaev | the source gates are arbitrary trace-preserving gates (measurements, resets, noise) on a bounded number of qudits of any dimension, simulated without approximation; the threshold depends only on the hardware gate set, not on the source gates or their arity bound; the rule that reads the output is fixed before the source circuit | `theorem14_bounded`, `theorem14_layeredCircuit`; source qudits of any dimension, `theorem14_dimensions` |
| Theorem 15, the same on a lattice | the same uniformity: the threshold depends only on the hardware and the dimension, not on the source letters, the source gates or the length `w + 1` of the cells | `Lattice.theorem15`, `Lattice.theorem15_layeredCircuit` |
| Theorems 14 and 15, probabilistic and general local noise | also noise with exponentially decaying correlations, and any channel within `δ` of the identity in diamond norm on every wire after every gate | `theorem14_decaying`, `theorem14_onWires`, `Lattice.Simulates.statDist_onWires` |
| Section 7.6, the threshold `(A choose k + 1) ^ (-k)` of the arXiv version | the threshold `(A choose k + 1) ^ (-1 / k)`, which is larger for `k > 1` | `threshold_condition_iff`, `printed_threshold_le` |
| Theorem 4, the polynomial codes correct `⌊d / 2⌋` errors | their distance is exactly `d + 1`, so no procedure corrects more | `polynomialCode_distance`, `two_mul_le` |
| Theorems 12, 14 and 15, a threshold for a fixed code | the threshold of a protocol family in the sense of Gottesman, Definition 14.10 | `Definition20.theorem12_threshold`, `theorem14_threshold`, `Lattice.theorem15_threshold` |

## What is not proved

- The printed condition of Definition 17, one fault at a time, for codes of spread one that correct more
  than one error. `polynomialComputationCode` and `css_computation_code` prove the bound for all faults together, which is
  what Theorems 12 and 13 use: `docs/paper-gaps/abo08_computation_spread.tex`.
- That the procedures of the paper for its own codes have spread one. The procedures here are others.
- Definition 20 for the polynomial codes over the fields of 11 and 13 elements that correct one error.
- The schedule of Section 7.2 as printed. The procedures here have other depths and constants.
