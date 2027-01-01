# Prior art: a threshold for the measurement-free 4D toric-code memory under non-Markovian local noise

Date: 2026-12-25. Paper only. Time box 1.5 hours.

## Target

The circuit is the measurement-free Toom-rule circuit of `dklp_measurement_free.md`: data on the
faces of `(ℤ/L)⁴`, ancillas prepared fresh, CNOT and CCZ/CCX layers, no measurement and no
classical decoder. The noise is Aliferis–Gottesman–Preskill's "local noise" (quant-ph/0504218,
§11): every location couples by a Hamiltonian `H_l`, with `‖H_l‖ ≤ η`, to one common environment
that is never renewed. The conclusion would be a trace-distance bound on the logical state *with a
reference system*, for all memory times up to exponential or stretched-exponential in `L`.

## Method

Three searches (web and arXiv) were run in parallel:
1. a full reading of Zhao–Han–Liu, arXiv:2612.22323;
2. thresholds for local, cellular-automaton, self-correcting or 4D memories under coherent,
   Hamiltonian or non-Markovian noise;
3. Balasubramanian–Kubica and related local decoders, and follow-ups of Terhal–Burkard,
   Aliferis–Gottesman–Preskill, Aharonov–Kitaev–Preskill and Ng–Preskill.

arXiv IDs were checked on abstract pages, except where marked. Key quotes from 2601.20818 and
2612.22323 were checked against the extracted text. Proofs were not checked.

## Verdict

**The target is new as far as we found.** No paper combines all four of:
- (i) the 4D toric code with a Toom or sweep local rule;
- (ii) no measurement;
- (iii) Hamiltonian or non-Markovian local noise with a common, persistent environment;
- (iv) a trace-distance conclusion.

The nearest results each have only some of these:

| Paper | (i) 4D Toom | (ii) measurement-free | (iii) non-Markovian | (iv) trace distance |
|---|---|---|---|---|
| Dünnweber–Styliaris–Trivedi, 2601.20818 | no (2D, concatenated) | yes | yes (fault-path norm, AGP-style) | yes |
| Drechsler–Oreg–Aharonov, 2610.05589 | yes (Toom, via Ahn) | yes (autonomous) | no (Pauli channels, Lindbladian) | — |
| Ponarovsky, 2610.38847 | yes (sweep cycles) | no | no (local stochastic Pauli) | — |
| Zhao–Han–Liu, 2612.22323 | no (single-shot qLDPC) | no | no (independent channels) | yes (diamond norm) |
| This library, `local_decoders.md` Statements 23–27 | no (2D toric, records) | no (measured records, perfect last measurement) | yes (common environment, `‖H_l‖`, power law) | yes, but no reference system |

So the new content of the target over each neighbour is:
- the 4D toric code with Toom's rule, compared with Dünnweber–Styliaris–Trivedi;
- non-Markovian noise, compared with Drechsler–Oreg–Aharonov;
- no measurement and a reference system, compared with the library's own Statements 23–27.

## What each paper proves

**Zhao, Han, Liu, "Fault-tolerant single-shot quantum error correction under general local circuit
noise", arXiv:2612.22323 (14 Dec 2026).** Read in full (statements and overview; appendix proofs
not line by line).
- **Setting.** Syndromes are measured: "each check is measured once using a fresh ancilla coupled
  only to the data qubits in its support". A classical decoder is "treated as noiseless and
  instantaneous".
- **Codes.** qLDPC codes with linear confinement (Thm 1), and expander, quantum Tanner and qLTC
  codes (Thm 2). No lattice dimension.
- **Noise.** General CPTP channels at every location, `½‖G̃ − G‖⋄ ≤ p`. "Within each parallel layer,
  noisy operations on disjoint supports act as a tensor product". Sec. IV: "our noise model assumes
  that local error channels act independently across circuit locations and correction cycles."
- **Conclusion.** `½‖L_T − id‖⋄ ≤ C T n (p/p*)^{c·min(t,d)}`, in diamond norm, so a reference
  system is included. The threshold is sustainable.
- **Open, verbatim (Sec. IV).** "coupling to a common bath or slow control drift can generate
  non-Markovian noise … Because a persistent environment couples the system across cycles and
  prevents the multi-cycle evolution from factoring into independent channels, establishing
  sustainable single-shot thresholds in non-Markovian settings remains an important future
  direction."
- **Relation to the target.** Different decoder (measured, single-shot) and no non-Markovian
  noise. It names our noise model as open.

**Dünnweber, Styliaris, Trivedi, "Quantum Memory and Autonomous Computation in Two Dimensions",
arXiv:2601.20818 (v3 Sep 2026).** This is the closest.
- **Setting.** A dissipative 2D quantum cellular automaton, measurement-free, with a fixed local
  rule. A concatenated code holds the data; Toom's rule protects the classical control layer, in a
  Gács-style hierarchy.
- **Noise (Definition 3, verbatim).** "The noise is local with strength η if, for every F,
  ‖E(F)‖⋄ ≤ η^|F|." Here `E(F)` sums the system–environment fault paths with faults at all
  locations of `F`. They add: "This model allows arbitrary correlations across space and time,
  mediated by the bath. It is automatically satisfied when the system-bath interaction is weak and
  local … [AGP]". The step from a Hamiltonian bound to Definition 3 is cited, not proved.
- **Result.** A constant threshold, with simulation error bounded "in trace distance". A reference
  system was not checked.
- **Relation to the target.** It shows that the AGP fault-path method works for a measurement-free
  local automaton, but for a concatenated code in 2D, not for the 4D toric code. Its "local noise"
  is a hypothesis on fault paths; the target starts from `‖H_l‖ ≤ η`.

**Drechsler, Oreg, Aharonov, arXiv:2610.05589 (Oct 2026).**
- **Result.** It reduces CSS memories under Pauli noise to classical probabilistic cellular
  automata. It proves that the 4D toric code with Toom's rule is a memory, synchronous and as a
  Floquet Lindbladian, under local Pauli noise. The classical threshold is imported from Ahn's
  thesis, and Ponarovsky (2610.38847) says that proof has gaps (see `old_open_problems_local.md`).
- **Open, as quoted by two searches.** "Addressing general Markovian noise, which includes coherent
  errors … remains an open problem for autonomous quantum memories."
- **Relation to the target.** Same code and rule, no measurement, but Pauli noise only. Even
  *Markovian* coherent noise is named open, so non-Markovian noise is a strict strengthening.

**Ponarovsky, arXiv:2610.38847 (Oct–Dec 2026).** A circuit-level threshold for local sweep cycles
on cubical toric codes, 4D included, under local stochastic Pauli noise. It uses stabilizer
measurement and bounded-depth classical processing.

**Local decoders with measurement, stochastic noise.**
- **Kubica–Preskill, arXiv:1809.10145.** Sweep rule, i.i.d. noise, perfect syndromes, `d ≥ 3`;
  noisy syndromes only numerically.
- **Breuckmann–Duivenvoorden–Michels–Terhal, arXiv:1609.00510.** 2D and 4D local decoders;
  numerical.
- **Vasmer–Browne–Kubica, arXiv:2004.07247.** 3D sweep decoder.
- **Balasubramanian–Davydova–Lake, arXiv:2412.19803 (Quantum 2026).** 2D toric code; p-bounded
  gadget noise with measurement and local feedback. Its Appendix A remarks that the proof
  "should be readily modified" for coherent and non-Markovian noise, without a proof.
- **Lake, arXiv:2510.08056.**
- **Selub–Bhardwaj–Lake, arXiv:2609.11457.**
- **Ren–Davydova–Balasubramanian–Bauer, arXiv:2611.08488.**
- **Dauphinais–Poulin, arXiv:1607.02159.** Non-Abelian anyons, stochastic noise.
- **Herold–Campbell–Eisert–Kastoryano, arXiv:1406.2338.** Numerical.
- **Guedes–Winter–Müller, arXiv:2309.03608.** Measurement-free cellular automata, coherent bit flips
  numerically.

None treats Hamiltonian-bath noise with a proof. A Balasubramanian–Kubica paper titled "local
automaton decoders for cyclic codes" was not found.

**Bath models for topological codes (with measurement and decoding).**
- **Novais–Mucciolo–Baranger, arXiv:0710.1624.** Spin-boson baths; a criterion on correlation decay;
  not a theorem for topological codes.
- **Novais–Mucciolo, arXiv:1209.2157, and Jouzdani–Novais–Mucciolo, arXiv:1304.2975.** Surface
  code and bosonic bath over one cycle; statistical-mechanics mapping; analytic and numerical.
- **Hutter–Loss, arXiv:1402.3108.** Unbounded bosonic couplings; the cycle time must shrink with the
  size in 2D Ohmic baths.
- **Preskill, arXiv:1207.6131.** A sufficient condition on correlated Hamiltonian noise for
  threshold schemes with measurement; no local decoders.

These IDs were checked only on abstract pages or in snippets: 0710.1624, 1209.2157, 1304.2975 and
1402.3108.

**Passive and self-correcting memories (Markovian).**
- **Alicki–Horodecki–Horodecki–Horodecki, arXiv:0811.0033.** The 4D Kitaev model under Davies
  weak-coupling dynamics: relaxation time exponential below `T_c`.
- **Chesi–Loss–Bravyi–Terhal, arXiv:0907.2807.**
- **Pastawski–Kay–Schuch–Cirac, arXiv:0911.3843.** No-go for passive 2D protection under
  perturbations.
- **Balasubramanian–Davydova–Lin, arXiv:2605.10943.** 3D, Davies.
- **Pastawski–Clemente–Cirac, arXiv:1010.2901.** Lindbladian 4D toric code with Ahn's rule;
  numerical critical rate.

None is non-Markovian with a decoder.

**Concatenated-code thresholds for this noise.**
- Terhal–Burkard, quant-ph/0402104.
- Aliferis–Gottesman–Preskill, quant-ph/0504218, §11.
- Aharonov–Kitaev–Preskill, quant-ph/0510231.
- Ng–Preskill, arXiv:0810.4953.

These are the source of the method: fault-path amplitudes, local boundedness `‖E(F)‖ ≤ (cη)^{|F|}`,
and truncation. We found no follow-up applying them to a local topological decoder, apart from
2601.20818 (concatenated) and this library's Statements 23–27.

## What the library already has

- **The measurement-free 4D Toom circuit and its threshold** under local stochastic Pauli noise:
  `dklp_measurement_free.md`, by reduction to `SweepRule.Dim.threshold_toomRule`, with a rate
  `κ p^{1/β}`.
- **Hamiltonian and common-environment noise for a 2D local decoder with measured records**:
  `local_decoders.md` Statements 23–27 (`bath_memory`, `hamiltonian_memory`, `power_law_memory`,
  …). These use fault-path amplitudes (`FTQCLean/FT/Hamiltonian/FaultPaths/BathAmplitudes.lean`,
  `FTQCLean/FT/Hamiltonian/FaultPaths/PeriodAmplitudes.lean`, `PeriodHamiltonian.lean`, `PeriodEvents.lean`) and
  Gottesman's Lemma 15.6. Their limits are: pure input without a reference system, a perfect last
  measurement, ideal operations between noise periods, a finite-dimensional environment, and
  records that the environment does not change.

So the target needs three things the library does not yet have:
1. the amplitude machinery applied to the measurement-free circuit, where ancillas are discarded
   rather than recorded. Discarding into the environment is harmless in the fault-path expansion,
   since the discarded ancillas can be treated as part of it;
2. the cause-set reduction of `dklp_measurement_free.md` carried out for amplitudes rather than
   probabilities. This is where `κ p^{1/β}` enters; the reduction must be local in the fault-path
   sense;
3. a reference system in the final bound. For example, run the argument on the purification
   `ψ_{RA}`: the circuit acts trivially on `R`, so the fault-path bound on `‖E(F)‖` is unchanged.

## Remarks for the proof

- **AGP §11's constant.** A Hamiltonian bound `‖H_l‖ ≤ η` gives `‖E(F)‖ ≤ (c η)^{|F|}` only after
  the sum over fault paths is organized by location. The library's `amplitudes_hamiltonian` (rate
  `η`) already does this per period; reuse it.
- **Cite 2601.20818 as the closest result**, and say what differs: the 4D toric code instead of a
  concatenated code; a Hamiltonian hypothesis instead of a fault-path-norm hypothesis; and a
  reference system.
- **Cite 2610.05589 and 2612.22323**, which both state coherent or non-Markovian noise as open, for
  autonomous memories and single-shot decoders respectively.
