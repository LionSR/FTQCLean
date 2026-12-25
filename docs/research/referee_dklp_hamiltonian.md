# Referee report (statement level): `SweepRule.Unitary.hamiltonian_threshold`

Date: 2026-12-25. Reviewed: `FTQCLean/FT/SweepRule/Unitary/Hamiltonian.lean` (the statement, the
docstring, `IsNoise` and `evolution`) on `claude/eager-pasteur-1slsni`, and the definitions it
uses:
- `output`, `reduced` and `ext` (`Mixture.lean`);
- `envCirc` (`Environment.lean`);
- `envFull`, `envCirc_eq`, `between` and `idx` (`Periods.lean`);
- `linkedRate` and `linkedBound` (`Linked.lean`);
- `interactionsOn` (`PersistentEnvironment.lean`);
- `timeOrderedExp` (`NonMarkovianModel.lean`).

I also read the abstracts and the relevant passages of arXiv:2601.20818, 2612.22323, 2610.05589,
quant-ph/0504218 (AGP) and quant-ph/0510231 (AKP).

**Verdict: the statement models what the docstring says, with no hidden triviality.**
- The restrictions listed are the real ones. The only omission is `0 < T`, which is harmless.
- `η` is exactly AGP's noise strength `λ₀ t₀`, with `t₀ = 1`.
- Two of the three sentences on related work are accurate. The sentence on Drechsler–Oreg–Aharonov
  should be reworded: what they name as open is *general Markovian* noise (coherent, non-Pauli),
  not non-Markovian or Hamiltonian noise.

## (1) The model is not trivial

- **`IsNoise HB H η`.**
  - `HB i t` is Hermitian and continuous in `t`, with no bound.
  - `H l t ∈ interactionsOn (qubits l)`, that is, the span of `A ⊗ V` with `A` supported on the
    qubits of `l` and `V` any operator on `E`.
  - `H l t` is Hermitian, continuous in `t`, and has operator norm `≤ η` on `[0, 1]`.

  Nothing forces `H = 0`. Continuity on all of `ℝ` is not a real restriction, because only
  `[0, 1]` matters.
- **`evolution HB H i`** is `timeOrderedExp (t ↦ 1 ⊗ HB i t + Σ_{l ∈ between T L i (i+1)} H l t) 1`.
  - `timeOrderedExp` is the limit of the Riemann products. It converges for continuous generators
    (`tendsto_riemann`), and equals `exp(−iTh)` for constant ones (`timeOrderedExp_const`).
  - `between T L i (i+1)` contains the locations with `11·h + m = i`, that is, step `i`. For
    `i ≥ 22T` it is empty, and only `HB` acts.
- **`output ∅ (fun _ => evolution HB H) (start ψ e)`**:
  - sums over the states `k` of all discarded ancillas;
  - traces out `E`, through `reduced`;
  - applies `envCirc`, which by `envCirc_eq` equals `envFull U ks (2(T+L)+2)`, the circuit with
    `U i` after every step, for any `Φ`. So passing `Φ = ∅` loses nothing; the noise acts.
  - The input is `start ψ e = ψ ⊗ e`. `output_state` shows the output is a state of trace 1.
- **A nontrivial instance on paper.**
  - Take `E = Unit`, `HB = 0` and `H l t = η · (Z_q ⊗ 1)` for one data qubit `q` of each
    location, and 0 otherwise. This is a coherent `Z` rotation by angle `η` after every step.
    `IsNoise` holds: the term is Hermitian, constant, in `interactionsOn`, and has norm `η`.
  - With a qubit environment, `H l t = η (X_q ⊗ X_E)` gives correlated noise that persists across
    rounds through the environment.
- **The hypotheses on `ψ`** are satisfiable: every slice `ψ(·, r)` is in the code space, which is
  nonzero (`exists_isCode`), and `ψ` has norm 1.
- **The bound is not vacuous.** For `L < 12 931 072`, `n₀ = 1` and the bound is
  `3(exp(352 T L⁴ η/linkedRate) − 1)`, which is small when `η ≪ linkedRate/(352 T L⁴)`.
  - `linkedRate = e^(−477)/45056 ≈ 10^(−211.8)`.
  - `n₀ = ⌊L/4⌋/3 232 768 + 1` reaches 2 at `L = 12 931 072`, as the docstring says.

## (2) The restrictions

Each restriction in the docstring corresponds to one feature of the formal model:
- **Clean ancilla removal.** The register is `Anc ⊕ Dat`. `outLin k` projects the discarded
  ancillas onto `k` before the next preparation. `U` acts only on the present register and does
  not depend on `ks` (`fun _ => evolution …`). So the environment neither acts on discarded
  ancillas nor reads them. This is exactly what is stated, and nothing stronger.
- **Product initial state.** `start ψ e`: the data and the reference are in `ψ`, and the
  environment in a pure `e`, in a product. (A mixed initial environment follows by linearity of
  the trace distance bound, but is not stated.)
- **Instantaneous ideal steps.** The gates are applied exactly, and the noise acts only in the
  periods of time 1 between them.
- **Finite-dimensional environment**: `Fintype E`.
- **Perfect start**: `ψ` is in the code space.
- **Noiseless last `L + 1` rounds.** `CLoc T L` has no locations after `2T` half rounds, but `HB`
  keeps acting. That matches "only the environment evolves".
- **Dual coordinates for odd half rounds.** A physical coupling enters conjugated by Hadamard
  gates on its qubits. This is stated, and it is harmless.

**Locality** is per location: every qubit has its own location in every step, and a coupling
may act on two qubits only when they share a gate in that step. This is AGP's notion.

**Not listed in the docstring:**
- `hT : 0 < T`. The case `T = 0` would follow trivially anyway.
- `L ≥ 8`.
- `η ≤ linkedRate`, which is stated.

None of these is stronger than stated.

## (3) The noise strength and the constant 3

**AGP §11** (quant-ph/0504218, p. 48) assumes `‖H_SB,a‖ ≤ λ₀` at each time-resolved location, and
a gate time `t₀`. It states that "our Hamiltonian noise model is local, with noise strength
`η = λ₀ t₀`, for an arbitrary bath Hamiltonian `H_B`", where local noise means
`‖E(I_r)‖ ≤ η^r`. AKP (quant-ph/0510231) uses `ε ≡ max ‖H_SB,a‖ t₀`.

Here the period has length 1 and `‖H_l(t)‖ ≤ η`. So `η = λ₀ · 1`, exactly AGP's and AKP's
strength. The docstring's "an amplitude, not a probability" matches AGP: "noise strength `η` is a
fault amplitude, while for independent stochastic errors, the fault probability `ε = η²`".

**The constant 3** comes from `traceDistance_le_of_amplitudes`. The output vector for each `k` is
split into a good part `α_k ψ`, from the fault sets without a large linked set, and a remainder
`w_k`, whose total norm is bounded by the signed expansion `ε` of the bad event. In
`Tr P(ψψ† − ρ)`:
- the cross terms between `α_k ψ` and `w_k` contribute at most `2ε`;
- the term `⟨w, P w⟩` and the loss of normalization contribute at most `ε`.

That gives `3ε`. For `ε ≥ 1/3` the bound is trivial anyway. So 3 is a constant of the
amplitude-to-state step and does not depend on the code.

## (4) The sentences on related work

- **Dünnweber, Styliaris, Trivedi, arXiv:2601.20818** — "measurement-free, in two dimensions,
  with a concatenated code, and with the bound for fault paths as the definition of the noise".
  **Accurate.** The abstract has a 2D dissipative QCA with "a measurement-free concatenated
  quantum code". Their Definition 3 ("Local noise") says: "the noise is local with strength `η`
  if, for every [set of locations], [the norm of the sum over fault paths with faults there is
  at most `η^r`]". This explicitly allows "correlated and non-Markovian faults mediated by a common
  environment". Worth adding: their result also covers computation, and the noise is
  defined by the fault-path bound rather than derived from a Hamiltonian. The latter is what
  distinguishes the Lean theorem, which derives that bound from `‖H_l‖ ≤ η`.
- **Zhao, Han, Liu, arXiv:2612.22323** — "name such noise as open for single-shot decoders".
  **Accurate.** The paper treats independent local CPTP channels, coherent ones included, and
  closes with: "a persistent environment couples the system across cycles and prevents the
  multi-cycle evolution from factoring into independent channels, establishing sustainable
  single-shot thresholds in non-Markovian settings remains an important future direction."
- **Drechsler, Oreg, Aharonov, arXiv:2610.05589** — "name such noise as open … for autonomous
  memories". **Partly accurate.** Their theorem is for local *Pauli* noise channels, and what they
  name as open is different: "Addressing general Markovian noise, which includes coherent errors
  and mixed off-diagonal terms, remains an open problem for autonomous quantum memories." They also
  leave open the case of a time-independent Lindbladian.
  - They do not mention non-Markovian or Hamiltonian noise with a common environment.
  - The Lean theorem does cover coherent errors (for example `E = Unit`), and these are the open
    case they name.
  - Suggested wording: "Drechsler, Oreg and Aharonov name general (coherent, non-Pauli) Markovian
    noise as open for autonomous memories; Zhao, Han and Liu name non-Markovian noise as open for
    single-shot decoders."

One caveat on "autonomous": the Lean circuit is clocked and synchronous, with fresh ancillas and
ideal gates between noise periods. It is not a translation-invariant QCA or a Lindbladian in DOA's
sense. The docstring does not claim it is, but the comparison should keep this difference visible.

## Requested changes
1. Reword the sentence on arXiv:2610.05589 as above.
2. Optionally list `0 < T` and `L ≥ 8` among the hypotheses in the docstring.
3. Optionally note that a mixed initial environment follows by convexity, and that the comparison
   with DOA is between a clocked circuit and an autonomous QCA or Lindbladian.
