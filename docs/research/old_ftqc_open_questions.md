# Open questions in the fault-tolerance papers of 1996–2008

**Scope.** The questions stated in these papers:
- Aharonov–Ben-Or (quant-ph/9611025, quant-ph/9906129);
- Aharonov–Ben-Or–Impagliazzo–Nisan (quant-ph/9611028);
- Kitaev (quant-ph/9707021);
- Knill–Laflamme–Zurek (quant-ph/9702058);
- Preskill (quant-ph/9705031, quant-ph/9712048);
- Gottesman's thesis (quant-ph/9705052);
- Aliferis–Gottesman–Preskill (quant-ph/0504218);
- Aliferis–Preskill (0710.1301);
- Terhal–Burkard (quant-ph/0402104);
- Aharonov–Kitaev–Preskill (quant-ph/0510231);
- Knill (quant-ph/0410199).

Memories, local decoders and classical-simulability bounds are left out, since other sessions
cover them.

**Method.** I extracted the text of each paper (arXiv PDF, pdftotext) and searched for "open",
"question", "conjecture", "unknown", "remains" and "would be interesting", then read each hit in
context. Quotations are verbatim from the extracted text. "Known since" comes from a short
literature search and is not exhaustive. Coverage was checked against `docs/strengthenings.md`,
`docs/research/results_by_importance.md` and the library on `claude/eager-pasteur-1slsni`.

**No stated open question was found in:** Kitaev (only "Actually, the threshold is not known",
§1); Knill–Laflamme–Zurek (only "Whether fault tolerant quantum computation can be implemented in
practice remains to be seen", §II); Preskill quant-ph/9705031; Aliferis–Preskill 0710.1301;
Aharonov–Kitaev–Preskill quant-ph/0510231.

## Ranked list

### 1. Can fault tolerance be achieved with constant time (depth) overhead?

**Sources.**
- Aharonov–Ben-Or, quant-ph/9611025, §6: "Our scheme requires a polylogarithmic blow-up in the
  depth of the circuit. … reducing this to a constant, as in the classical case, remains an open
  problem."
- Aharonov–Ben-Or, quant-ph/9906129, §12: "An open question is whether it is possible to reduce
  the time cost to a constant, as in the classical case. We conjecture that the answer is
  negative."
- Aharonov–Ben-Or–Impagliazzo–Nisan, quant-ph/9611028, §7: "Can noisy quantum circuits be made
  noise resistance with only a constant blow-up in depth?"

**Known since.** Constant *space* overhead: Gottesman, arXiv:1310.2984; Fawzi–Grospellier–Leverrier,
arXiv:1808.03821. Constant space with logarithmic time overhead: Nguyen–Pattison,
arXiv:2411.03632, whose Outlook suspects that `Ω(log)` time is necessary.

**Library.** Covered in a model, and on the side of ABO's conjecture.
`NoisyReads.time_overhead` (results_by_importance item 1; strengthenings, row Nguyen–Pattison):
noisy circuits need depth `Ω(log(W D))` times the noiseless depth for the parity of `W D` bits, and
`NoisyReads.exists_noisy_parity_circuit_of_error` shows this is tight. What is not covered: circuits
without classical input (the question for a purely quantum computation), noiseless processing that
touches the input, and heralded erasures.

**Lean outlook.** A version without classical input would settle ABO's conjecture as stated, but
it needs a new idea: the parity argument reads the input through noisy gates.

### 2. A threshold for non-Markovian noise with system-local Hamiltonians and an arbitrary bath

**Source.** Terhal–Burkard, quant-ph/0402104, §6: "Most importantly, is there a threshold result for
non-Markovian error models with system-local Hamiltonians and no further assumptions on the bath? Is
this a technical problem, … or are there specific malicious system-bath Hamiltonians that have such
effect that the norm of the bad faults does not become smaller when increasing r?" Also §5: "it is
not known whether one can derive fault-tolerance for a entirely Markovian model but with extended
spatial correlations between the baths".

**Known since.**
- Bounded `‖H_SB‖`: Aliferis–Gottesman–Preskill, quant-ph/0504218 (local noise), and
  Aharonov–Kitaev–Preskill, quant-ph/0510231 (long-range, power-law couplings). These answer the
  second question when the coupling norms are summable.
- Gaussian baths with unbounded norm: Ng–Preskill, arXiv:0810.4953.
- The general case, an unbounded bath with no further assumption, appears still open. Terhal and
  Burkard's question whether a "malicious" bath can defeat any threshold is unanswered as far as I
  found.

**Library.** Partly covered for topological memories: `LocalDecoder.Sweep.Circuit.bath_memory`,
`hamiltonian_memory` and `power_law_memory` (results_by_importance, around lines 378–400) treat
bounded environments. Unbounded baths are not covered.

**Lean outlook.** A counterexample (a bath with system-local, unbounded coupling for which every
scheme fails) would be new and decisive, but I see no candidate. Positive results need analysis
of unbounded operators, which is heavy in Lean.

### 3. Rigorous thresholds for error-detection (postselected) schemes; are their thresholds strictly higher?

**Sources.**
- Knill, quant-ph/0410199, intro: "Can the high thresholds evidenced by our simulations be
  mathematically proven? Are thresholds for postselected computing strictly higher than thresholds
  for scalable standard quantum computing?"
- AGP, quant-ph/0504218, §7.2.3: "It is an important open problem to derive a rigorous lower bound
  on the quantum accuracy threshold based on Knill's circuitry". Also §12: "Another looming
  challenge is to put Knill's recent threshold estimates on a rigorous footing."

**Known since.** Aliferis–Gottesman–Preskill, quant-ph/0703264 (QIC 8, 2008): a rigorous threshold
of about `1.04 × 10⁻³` for postselected computation. Reichardt (quant-ph/0608018 and related work)
proves a positive threshold for a postselection scheme. The gap to Knill's numerical estimate of
about 3% remains. Whether postselected thresholds are strictly higher is open; for this question
it is not even clear what the right formal statement is.

**Library.** Not covered as such. The postselection rows of strengthenings
(`Toric.postselection_exponents`) concern matching-gap postselection, not Knill's scheme.

**Lean outlook.** A malignant-set count for Knill's scheme at a fixed code is a finite computation
and could be checked, but the size of the count makes it a large project.

### 4. The power of noisy quantum circuits without fresh qubits: exactly QNC¹?

**Source.** Aharonov–Ben-Or–Impagliazzo–Nisan, quant-ph/9611028, §7: "We have shown that the power
of noisy reversible circuit is as the complexity class NC¹. Is the power of noisy quantum circuit
exactly that of the quantum analog complexity class, QNC¹?" Also the abstract: "Making these
bounds tight is left open in the quantum case."

**Known since.** Ben-Or–Gottesman–Hassidim, arXiv:1301.1995 ("Quantum Refrigerator"): with
non-unital noise, fresh qubits can be produced from the noise itself, so the logarithmic-depth
limit concerns unital noise. With depolarizing noise the computation lasts only logarithmic time.
For unital noise the exact class seems still open.

**Library.** Not covered. It is close to the classical-simulability line of other sessions, so it
should be coordinated with them.

**Lean outlook.** The entropy upper bound of ABIN (size exponential in depth) could be formalized.
It is known; it would add ABIN's quantum upper bound to the library.

### 5. Do degenerate codes beat the quantum Hamming bound?

**Source.** Gottesman, thesis quant-ph/9705052, §7.3: "It is still unknown whether there are any
degenerate codes that exceed the limits set by the quantum Hamming bound, but for certain
restricted cases, we can show that there are not. For codes using fewer than 30 qubits, the linear
programming bounds of the previous section show this. In this section, I will show that the
statement also is true for all stabilizer codes that correct one or two errors."

**Known since.**
- Still open in general.
- Sarvepalli–Klappenecker, arXiv:0812.2674: CSS codes over alphabets of size `q ≥ 5`, and codes
  with `k + d ≤ (1 − 2e q⁻²) n`, obey the bound.
- Dallas–Andreadakis–Lidar, arXiv:2208.11800: no `((n, K, d))` code with `d < 127` violates it
  (Rains' shadow bound with a bound of Li–Xing).
- Nemec–Tansuwannont, arXiv:2306.00048: a Hamming-like bound, stricter than the quantum Hamming
  bound, for degenerate stabilizer codes of sufficient length; it holds for all single-error-
  correcting degenerate stabilizer codes.

**Library.** `StabCode.hamming_bound`, `FieldStabCode.hamming_bound` and the EA versions assume
nondegeneracy. `StabCode.rains_odd` and `rains_even` (Rains, `d ≤ 16`, degenerate codes included)
and the LP/shadow machinery (`Quantum/Code/Enumerators/LinearProgramming.lean`, `RainsSmall.lean`) exist. No
degenerate Hamming bound was found.

**Lean outlook. Good.** Gottesman's argument for `t = 1` is finite combinatorics on the stabilizer:
- Let `l` be the number of independent weight-two elements and `D` the group they generate.
  Qubits untouched by `D` carry nondegenerate errors, so `[1 + 3(n − 2l)] 2^k ≤ 2^{n − l}`
  (his eq. (7.38)).
- With the weight-one reduction and the LP bounds for the small cases (`n < 13`), this gives
  `2^k (1 + 3n) ≤ 2^n` for every `[[n, k, 3]]` stabilizer code, degenerate or not.

The library has the pieces (symplectic stabilizer codes, distance, degeneracy, Rains' and LP
certificates). This is a known theorem, not an open question. But it is the exact statement of
the source, and the first step toward its `t = 2` claim, which the thesis also states. It would
remove the nondegeneracy hypothesis from `StabCode.hamming_bound` at distance 3.

### 6. Nonsolvability and universal classical computation by conjugation

**Source.** Preskill, quant-ph/9712048, §7.4: "it is tempting to conjecture that nonsolvablility is
a necessary condition for universal classical computation generated by conjugation".

**Known since.** Mochon, quant-ph/0306063, §V.A: solvable groups cannot produce a Toffoli gate by
braiding magnetic charges. Mochon, quant-ph/0206128: nonsolvable groups suffice.

**Library.** Covered: `FluxToffoli.no_toffoli_of_solvable` and `FluxToffoli.a5_toffoli`
(`FTQCLean/Quantum/FluxToffoli.lean`), with their stated restrictions.

### 7. Thresholds for larger codes (Golay, polynomial codes)

**Source.** AGP, quant-ph/0504218, §12: "It would be interesting to analyze other codes that might
conceivably yield a higher threshold, such as the [[23,1,7]] Golay code, or polynomial codes."

**Known since.** Paetznick–Reichardt, arXiv:1106.2190: a rigorous lower bound of `1.32 × 10⁻³`
per gate for the Golay code (depolarizing noise, malignant-set counting).

**Library.** Not as such. `QuantumTernaryGolay` and the code libraries exist, but no threshold
count.

**Lean outlook.** A malignant-set count is a finite but very large computation.

### 8. Questions without a formal statement

- Aharonov–Ben-Or, quant-ph/9906129, §12: whether the quantum-to-classical transition "happen[s]
  at a critical error rate". This concerns classical simulability and belongs to other sessions.
- Aharonov–Ben-Or, quant-ph/9906129, §1: "An interesting question is whether other assumptions,
  such as the locality assumption, can be relaxed". This is answered in part by AKP and by the
  power-law results of the library.
- Preskill, quant-ph/9712048, §8: "Is Nature fault tolerant?"
- Preskill, quant-ph/9712048, §7: "whether cleverly chosen two-body interactions might so frustrate
  a spin system as to produce … nonabelian Aharonov-Bohm interactions" (the material-design
  question; later work on Kitaev's honeycomb model and on string-net models bears on it).

## Proposal

**Formalize Gottesman's theorem (thesis §7.3): every `[[n, k, 3]]` qubit stabilizer code,
degenerate or not, satisfies `2^k (1 + 3n) ≤ 2^n`.** If it goes well, continue to his two-error
case.

Reasons:
- It answers, for the case the source itself treats, a question stated as open in the source
  ("It is still unknown whether there are any degenerate codes that exceed …"). The general
  question is still open (Dallas–Andreadakis–Lidar, Nemec–Tansuwannont).
- It is finite combinatorics on symplectic vectors, plus LP certificates for small `n`, both of
  which the library already uses. A rough guess is 400–800 lines.
- It removes a hypothesis from an existing library theorem (`StabCode.hamming_bound`).

What it does not do: settle the general degenerate question (non-stabilizer codes, or larger `t`
beyond Gottesman's argument).

The higher-ranked questions (1–3) are more important but less checkable. Question 1 is already
covered in a model; questions 2 and 3 need either new physics-level ideas or very large finite
counts.
