# Referee report (statement level): `SweepRule.Unitary.hamiltonian_threshold`

Date: 2026-12-25. Reviewed: `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/Hamiltonian.lean` (the statement, the
docstring, `IsNoise` and `evolution`) on `claude/eager-pasteur-1slsni`, and the definitions it
uses:
- `output`, `reduced` and `ext` (`Mixture.lean`);
- `envCirc` (`Environment.lean`);
- `envFull`, `envCirc_eq`, `between` and `idx` (`Periods.lean`);
- `linkedRate` and `linkedBound` (`Linked.lean`);
- `interactionsOn` (`PersistentEnvironment.lean`);
- `timeOrderedExp` (`FT/Hamiltonian/NonMarkovian/Model.lean`).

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

---

# Addendum (2026-12-25): `LongRange.lean`, statement level

Reviewed: `many_body_threshold`, `long_range_threshold` and `power_law_threshold` in
`FTQCLean/FT/LocalDecoder/SweepRule/Unitary/LongRange.lean` (on `claude/eager-pasteur-1slsni`), with
`IsCoupling`, `manyBodyEvolution`, `locs`, `cellLabels`, `qdist` and `card_qdist_le`. I compared
them with Aharonov, Kitaev and Preskill, quant-ph/0510231: eqs. (4), (5), (6), (21)–(25), from
the PDF.

**Verdict: the statements are faithful to AKP's long-range model.** There is no hidden
triviality. I found no error. There is one wording point (the three-body root) and one remark on
coordinates.

## (1) `long_range_threshold` against AKP (5): matches, as the author says

AKP (4)–(5) read: `H_SB = Σ_{<ij>} H_ij`, over all pairs, with the condition "for each qubit `i`
and at each time `Σ_j ‖H_ij‖ t₀ < η₀`". The Lean hypotheses are:
- `‖H i {q,q′} t‖ ≤ g i q q′` for all `t ∈ [0,1]`;
- `Σ_{q′} g i q q′ ≤ η` (with `t₀ = 1`).

So Lean asks for `Σ_{q′} sup_t ‖H‖ ≤ η`, while AKP ask for `sup_t Σ_{q′} ‖H‖ < η₀`. Lean's
condition is stronger exactly when the couplings vary in time within a step. For couplings
constant on a step the two coincide. This is what the docstring says.

Two small differences, both harmless:
- `q′ = q` is allowed, which adds single-qubit terms to the same budget.
- `H i ∅` (#S = 0 is included in `#S ≤ 2`) is unconstrained. It lies in `interactionsOn ∅`,
  which consists of operators `1 ⊗ V`, so it is part of the environment's Hamiltonian, and
  `locs ∅ = ∅` gives it no fault.

**The square root.** The rate `√η` matches AKP (21)–(24): "the norm of the sum over fault paths
… is bounded by `η′^r`, where `η′ = O(√η)`", and `ε = e^{1+1/2e} √(2η)` for gates. AKP have
constants `e^{1+1/2e}` and a factor 2 for two-qubit gates. The Lean condition `η ≤ linkedRate²`
absorbs its constants into its own locally bounded amplitudes, through
`PeriodEvents.amplitudes_events`. At the statement level this is consistent.

**`many_body_threshold`.** The hypothesis `Σ_{S ∋ q, #S ≤ m} g ≤ ρ^m` with rate `ρ` is AKP's
many-body remark (25): for three-body terms `η = max Σ ‖H_ijk‖ t₀` and `ε = O(η^{1/3})`.
*Wording:* the docstring's "mention `m = 3` with the same root of the strength" should say "with
`ε = O(η^{1/3})`", the cube root.

## (2) The power-law corollary: correct

- **`card_qdist_le`.** The qubits at max-norm distance exactly `r` are counted as follows. One
  coordinate has `|d_k| = r`: 4 choices of `k` and 2 signs. The other three coordinates take
  `(2r+1)³ ≤ 8(r+1)³` values. There are at most 16 direction sets `S` per vertex (an ancilla has
  `#S = 1`, data `#S = 2`). That gives `4 · 2 · 8 · 16 = 1024`, so `≤ 1024 (r+1)³`. The map
  through `valMinAbs` is injective because `cellOf` is. For `r = 0` the count is `≤ 16`. Correct.
- **The sum.** `Σ_{q′} λ(1+d)^{−α} ≤ Σ_r 1024 (r+1)³ λ (r+1)^{−α} = 1024 λ Σ_r (r+1)^{3−α}`. This
  is finite iff `α − 3 > 1`, that is `α > 4 = D`. That is AKP's "provided that `z > D`" under
  (6). Their `δ/|i−j|^z` is singular at distance 0, while Lean's `(1 + d)^{−α}` is not. The two
  forms agree up to the constant `2^α` for `d ≥ 1`.
- `shellSum` is a `tsum`. It is a true sum, not a junk value, because the series is summable for
  `α > 4`, and `hα` is a hypothesis.
- **Remark on coordinates.** `qdist` uses the vertex of `cellOf q` in Lean's coordinates. In odd
  half rounds these are dual coordinates, `x ↦ −x`, which preserve distances. Two qubits whose
  vertices coincide are at most about one cell apart physically. So a physical power law with
  constant `λ` gives Lean's hypothesis with `λ·2^α`, or with a slightly different constant. The
  docstring could say this.

## (3) Locations of qubits and discarded ancillas: sensible

- `locs T i S` puts each qubit `q ∈ S` at the location `(step i, cellOf q)`, its own cell.
- `cellLabels` restricts the Pauli to `{q′ : cellOf q′ = l.2}`, which is the qubit itself.
- `self_mem_supp` makes this compatible with the qubits of the location. So a `k`-body term is a
  fault at at most `k` locations (`card_locs_le`), possibly far apart. That is exactly how AKP
  count it.
- The sum in `manyBodyEvolution` runs over subsets of the register `Anc ⊕ Dat`, that is, the
  qubits present in the current half round. Discarded ancillas are not in the register, so no
  term acts on them, as the docstring states.
- After `22T` steps the condition `i < 22T` removes all couplings, so only `HB` acts.

## (4) No hidden triviality

`IsCoupling` asks only for Hermitian, continuous terms in `interactionsOn S`, with no size
condition. The conditions on `g` are sums for each qubit. They do not grow with `L` for a power
law: `λ = linkedRate²/(1024 · shellSum α) > 0` satisfies `hs` for every `L`. So nothing forces
the couplings to vanish for large `L`.

Example: a nearest-neighbour `X_q X_{q′} ⊗ V` coupling plus a weak all-to-all `λ d^{−5}` tail.
It satisfies the hypotheses of `power_law_threshold` with `α = 5` for suitable small `λ`.

The initial state `Ψ` may be correlated with the environment (`hΨ` asks only that every slice be
a code state). The constant 4 in place of 3 goes with that generality.

## Requested changes (optional)
1. `many_body_threshold` docstring: write "AKP note three-body terms with `ε = O(η^{1/3})`".
2. `power_law_threshold` docstring: note that `qdist` is measured between the base vertices of the
   cells, so a physical power law transfers with a constant factor.

---

# Second addendum (2026-12-25): condition (5) at each time

Reviewed: commits `4642af1c` and b62f7520, which change `LongRange.lean` and `PeriodEvents.lean`
(compared with `7d525eea`).

**Verdict: the new hypotheses are AKP's (5) exactly. The 2D theorems keep their statements.**

**`long_range_threshold`.** The hypothesis is now
`∀ i q, ∀ t ∈ [0,1], Σ_{q′} ‖H i {q,q′} t‖ ≤ η`. With `t₀ = 1` this is AKP (5), "for each qubit
`i` and at each time `Σ_j ‖H_ij‖ t₀ < η₀`", with `≤` in place of `<`. The difference I noted
before, a bound on the coupling over the whole step, is gone. Two inclusions remain:
- the term `q′ = q`, a single-qubit term, which AKP do not list but which is harmless;
- the pure-environment term `S = ∅`.

**`many_body_threshold`.** The hypothesis is
`∀ i q, ∀ t ∈ [0,1], Σ_{S ∋ q, #S ≤ m} ‖H i S t‖ ≤ ρ^m`. For `m = 2` it is (5) with `ρ² = η`,
and for `m = 3` it is AKP (25) at each time.

**`power_law_threshold`** keeps its pointwise power-law hypothesis and now derives (5) at each
time (`sum_le_sum` with `sum_powerLaw_le`). Its statement is unchanged.

**`PeriodEvents.lean`.**
- `IsEventPeriod` lost `g` and `norm_term_le`. Its `sum_le` is now
  `∀ l, ∀ t ∈ [0,1], Σ_{a ∋ l} ‖H a t‖ ≤ ρ^m`.
- The old pair (`‖H a t‖ ≤ g a` and `Σ_{a ∋ l} g a ≤ ρ^m`) implies the new condition, so the
  change only weakens the hypothesis.
- Only `amplitudes_events` changes its statement, by dropping `g`. Its only other user is
  `LongRange.lean`.
- `IsPairPeriod` and `IsGatePeriod` are untouched: the diff has no line on them.
- I compared the statements of the four 2D theorems at `7d525eea` and at the new head, line by
  line. `amplitudes_pairs` and `amplitudes_pairs_gates` (in `PeriodEvents.lean`), and
  `pair_memory` and `power_law_memory` (in `FT/LocalDecoder/SweepingMachine/Environment/PowerLawMemory.lean`), are **identical**.
  Their proofs now build `IsEventPeriod` from `norm_term_le` and `hsum` at each time.

I did not rebuild these modules.

---

# Third addendum (2026-12-25): `power_law_no_threshold` (statement level)

Reviewed: `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/LongRangeFailure.lean` (on `claude/eager-pasteur-1slsni`),
and the changes made by f5d0c3c7 to `FT/LocalDecoder/SweepingMachine/Environment/OrderedAncillas.lean` and `FT/LocalDecoder/SweepingMachine/Environment/LongRangeFailure.lean`.
I checked the sources from their PDFs: AKP quant-ph/0510231, Preskill 1207.6131 and
Fowler–Martinis 1401.2466.

**Verdict: correct and sharp.** The counterexample satisfies exactly the noise hypotheses of
`power_law_threshold`, except `α > 4` and the smallness of `lam`. The failure is genuine. The
listed limits are the restrictions. Two of the three literature sentences are accurate; the one
on Fowler–Martinis needs a nuance.

## (1) The same hypotheses as `power_law_threshold`

- **`IsCoupling`.** It is the same structure from `LongRange.lean`, with `E = Bool` and `HB = 0`.
- **The norm bound.** It is literally the same:
  `∀ i q q', ∀ t ∈ Icc 0 1, ‖H i {q,q′} t‖ ≤ lam (1 + qdist q q′)^(−α)`.
  - The couplings are `θ_{fu} X_u X_f ⊗ |1⟩⟨1|`, with
    `θ_{fu} = (π/2) g_{fu}/Σ_{u′} g_{fu′} ≤ g_{fu}` once `Σ_u g_{fu} ≥ π/2`
    (`exists_field_ge`).
  - They are constant in `t`, so the time convention `t₀ = 1`, `t ∈ [0,1]` is the same.
  - The norm is at most 1 times `θ` (`norm_fieldTerm_le`).
  - Singletons and other sets get 0.
- **The evolution and the output.** The evolution is the same `manyBodyEvolution T 2`, and the
  output is the same `output ∅ … (start χ e)`, a special case of the `Ψ` there.

So the theorems meet at `α = 4`: a threshold for `α > 4` with small `lam`, and failure for `α ≤ 4`
and every `lam > 0`.

*Remark.* `shellSum α` is a `tsum`, and for `α ≤ 4` the series does not converge, so Lean's
`tsum` is 0. Then `power_law_threshold`'s condition `1024 lam shellSum ≤ linkedRate²` would hold
trivially. The explicit hypothesis `hα : 4 < α` in `power_law_threshold` is what prevents a
contradiction. It is present, and it is essential. The docstring of `shellSum` could warn about
this.

## (2) The failure is genuine

- **The two states.** `ψ` and `φ = X_S ψ` (`exists_flip`) are both code states, normalized and
  orthogonal. `X_S` is `X` on the plane `{0,1}` of faces, which meets the dual plane `{2,3}` in
  one face. So it is a logical `X`.
- **The mechanism.** Fresh ancillas are in `|+⟩`, so `X_u X_f` acts as `X_f` after the
  preparation (`fieldTerm_mul`). The field `Σ_u θ_{fu} = π/2` for each `f ∈ S` turns the evolution
  after step 0 into the controlled flip `|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ X_S`, up to phases
  (`evolution_field`). After it, every operation is an operator on the data alone
  (`envFull_eq`).
- **The output.** With the environment qubit in `|+⟩`, the output for `χ` is
  `½(Aχχ†A† + A X_Sχ (A X_Sχ)†)`, which is symmetric under `χ ↔ X_S χ`. So `out φ = out ψ`.
- **Not an artefact.** This is the same output map that `power_law_threshold` bounds, with the
  discarded ancillas and the environment traced out, and `R = Unit`. Two orthogonal encoded inputs
  give the same output state, so no later recovery can tell them apart. By the triangle
  inequality, one of them is at trace distance at least `½` from its input.

## (3) The limits

The docstring lists:
- the result concerns this scheme only;
- the couplings are worst case: chosen for the code, all of one sign;
- the noise acts after step 0 only;
- there are no single-qubit terms;
- `L₀` is exponential in `1/lam` at `α = 4`. This is right: `Σ_u (1+d)^(−4)` grows like
  `Σ_r r³/r⁴`, that is like `log N`, so `N ~ exp(c/lam)`. For `α < 4` it is polynomial.

These are the restrictions. Two more facts are implied but could be stated:
- the environment is a single qubit, with `HB = 0`;
- every data qubit of the plane `S` couples to all ancillas, so the bad noise is maximally
  nonlocal, as a power law permits.

Neither is a hidden strengthening.

## (4) The literature sentences

- **AKP.** They state the convergence "provided that `z > D`" as making their theorem apply, a
  sufficient condition. Accurate.
- **Preskill 1207.6131.** p. 12: "Of course, the condition for scalability derived in Theorem 1 is
  merely sufficient and not necessary." Accurate. (His context is unbounded bath Hamiltonians.)
- **Fowler–Martinis 1401.2466.** §III models "each pair of qubits … two-qubit depolarizing noise
  with probability `Ap/rⁿ`", focusing on `n = 2`, and argues that "any qubit in an infinite 2-D
  lattice of qubits will suffer unbounded error and the surface code will fail". The argument is a
  counting one, and their simulations show practical tolerance. "Argue heuristically that there is
  no threshold" is fair. But **their abstract calls it "a provable lack of a threshold error
  rate"**, and the docstring should acknowledge that wording, e.g. "argue (they call it provable)
  that there is no threshold". Their model is stochastic two-qubit errors, not Hamiltonian
  couplings.

## The two 2D files (f5d0c3c7)

- `OrderedAncillas.lean`: `flipSet`, `controlledFlip` and their lemmas are generalized from
  `Toric.Edge L` to any finite type `D`. At `D = Toric.Edge L` they are the same definitions.
- `LongRangeFailure.lean`:
  - `controlledFlip_empty` is generalized the same way;
  - the computation in `recordState_eq` moves into a new general lemma `sum_controlledFlip`;
  - `recordState_eq` keeps its statement, now proved by `rw` and that lemma.
- No other statement lines changed (`git diff f5d0c3c7~1 f5d0c3c7`). So the main theorems of
  both files are unchanged.

I did not rebuild these modules.

## Requested changes (optional)
1. Fowler–Martinis sentence: mention that they call the absence of a threshold "provable".
2. `shellSum` docstring: note that the `tsum` is 0 for `α ≤ 4`, so `4 < α` is essential in
   `power_law_threshold`.

---

# Fourth addendum (2026-12-25): the clocked-register refactor

Reviewed: the change since fa2be96c on `claude/eager-pasteur-1slsni`. It adds
`Unitary/Register.lean` (`ClockedCircuit`), `ClockedCircuit.threshold` and `oneBlock` in
`Correlated.lean`, and `clockOp`/`extZ` in `Periods.lean`, and it replaces proofs in
`Periods.lean`, `Hamiltonian.lean`, `Correlated.lean` and `CnotCircuit.lean`.

**Verdict: no statement changed, and the abstraction is sound.**

## (1) Declarations unchanged

I compared every theorem header up to `:=` and every `def`/`structure`/`abbrev` in full, at
fa2be96c and at the head. I also checked `LongRange.lean`.

| File | Declarations then / now | Changed | New |
|---|---|---|---|
| `Periods.lean` | 14 / 21 | none | `clockOp`, `clockOp_congr`, `clockOp_extZ_succ`, `extZ`, `gateMat_isometry`, `amplitudes_halfOp_of`, `exists_amplitudes_of` |
| `Hamiltonian.lean` | 19 / 21 | none | `IsNoise.coupled`, `exists_smul_of_harmless` |
| `Correlated.lean` | 13 / 22 | none | `outVec`, `ideal`, `oneBlock`, `oneBlock_ideal`, `oneBlock_outVec`, `sum_ideal`, `threshold`, `linkedBound_nonneg`, `lower_of_parts_of`, `mulVec_of_product_of` |
| `CnotCircuit.lean` | 38 / 38 | none | — |
| `LongRange.lean` | 22 / 22 | none | — |

- My header extractor flagged `circ2`, but a direct diff of the full definition shows it identical.
- No existing definition body changed. That includes `IsNoise`, `evolution`, `envFull`, `output`,
  `Harmless2` and `cnotVec`.
- In particular, the statements of `hamiltonian_threshold`, `hamiltonian_threshold_correlated`,
  `many_body_threshold`, `long_range_threshold`, `power_law_threshold`, `cnot_circuit_threshold`
  and `threshold_of_locallyBounded` are word for word the same.

## (2) `ClockedCircuit` is a sound abstraction

The structure holds:
- `J h`, the new ancillas, an isometry;
- the steps `g m`, isometries for `m < 11`;
- `O a`, the discard, a complete family;
- the ideal action `V`, an isometry;
- a nonzero code subspace;
- one condition on error correction, `restores`.

`restores` says: for `Φ` without a large linked set, every Pauli path supported on the qubits of
`Φ`'s locations in each step, every discard sequence `ks` and every code vector `ψ` satisfy
`clockOp … ψ = c • V ψ` for some `c`.

- **The quantifiers.** `c` may depend on `ψ`, and it may be 0 for a rejected `ks`. This is not
  weaker than a uniform scalar. The map `ψ ↦ clockOp … ψ` is linear and `V` is an isometry, hence
  injective. So a linear map under which every code vector goes to a multiple of `V ψ` is `c • V`
  on the code with one `c`: every vector an eigenvector implies a scalar (cf. `exists_scalar`).
  The per-`ψ` form is the weaker-looking hypothesis and gives the same conclusion, so the theorem
  is no less general.
- **The content.** "No large linked set ⇒ every Pauli branch is a multiple of the ideal output"
  is exactly what the old proofs used (`decouples_of_harmless`, `pauliBranch_mem`). The noise
  enters only through `IsLocallyBoundedOn Q U η`. So the abstraction separates the two
  ingredients, decoding and amplitudes, without changing either.
- **`oneBlock` is the old circuit.**
  - It sets `J = injLin`, `g = gateMat`, `O k = outLin k`, `V = 1`, `code = codeSp L` and
    `Q = qubits`.
  - `fullOp_eq_clockOp` identifies `clockOp` with the old `fullOp`.
  - `restores` is proved from `exists_smul_of_harmless` and `linked_of_not_harmless`, the old
    ingredients.
  - `threshold_of_locallyBounded`, with its unchanged statement, is now derived from
    `ClockedCircuit.threshold` through `oneBlock_ideal` and `oneBlock_outVec`, with `V = 1`, so
    `ideal Ψ = Ψ` and the reduced input.
- **`ClockedCircuit.threshold`** bounds the trace distance between the reduced state of `V`
  applied to the input and the output by `4 · linkedBound T L η`. This is the old conclusion
  with `V` inserted. For the CNOT circuit the natural instance would take `V = idealCnot` and the
  code `C ⊗ C`.

Nothing became weaker. The old theorems keep their statements, and the generalization only adds a
reusable interface.

I did not rebuild these modules.
