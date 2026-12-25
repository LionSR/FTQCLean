# A quantum pure-dephasing Gaussian bath below the Ng–Preskill criterion: feasibility

**Status: paper assessment only; no Lean, no numerics.** It complements Statement 28 of
`docs/research/local_decoders.md` (branch `claude/local-decoders-lean`): `gaussian_memory`,
`random_sign_power_law_memory`, `power_law_no_memory`, and the conjecture there that "only the
commutator part of `Δ` needs to be summable".

## Sources (read through the arXiv HTML)

- **Ng–Preskill, 0810.4953.**
  - The criterion is on the modulus: `ε² = 2e max ∫∫ |Δ̄(1,2)|` (eq. (27)), which needs `D + z < 2δ`
    (eq. (36)).
  - The commutator is not split off: ordering changes only the phase, and the modulus absorbs it
    ("maximally pessimistic").
  - §VII (diagonal noise, `H_SB = Σ_x σ_z(x) ⊗ φ̃(x,t)`, eq. (74)) uses `Δ` itself on the Keldysh
    branches (eqs. (76)–(80)), with `P^bad = e^{-D} sinh D`.
  - The theorem bounds amplitudes (eq. (9)), not probabilities.
- **Novais–Mucciolo–Baranger, quant-ph/0607155 and 0710.1624.** The criterion is `D + z` against
  `2δ`, from the RG flow of the coupling (eq. (14)). No separate commutator bound.
- **Hutter–Loss, 1402.3108.**
  - Model: `σ^x` coupling to a bosonic bath, perfect syndrome measurement, a thermal bath at every
    cycle.
  - The breakdown for a 2D Ohmic bath comes from bath-mediated coherent pair terms
    `exp(-i J_ij(t) σ^x_i σ^x_j)` (eq. (6)), with the cycle time vanishing like `1/√log L`.
  - These are exactly the commutator terms.

## The exact split for a Gaussian pure-dephasing bath

Take `H = H_circuit(t) + Σ_x Z_x ⊗ φ(x,t)`, with `φ` linear in free bosons in a Gaussian state.
Write `Δ(1,2) = S(1,2) + i A(1,2)`:
- `S` is the symmetrized correlator, real and positive semidefinite;
- `A = -(i/2)[φ(1), φ(2)]` is a **c-number** for a linear bath.

The reduced dynamics is exactly the second cumulant on the Keldysh contour (Feynman–Vernon). Its
`S` part equals an average over a classical Gaussian field with covariance `S`, acting by
`exp(-i ∫ φ Z)`. Its `A` part is a deterministic, state-independent coupling of the `Z` histories.
For static `Z`s, a memory with no gates, the `A` part is the unitary `exp(i Σ_{ij} χ_ij Z_i Z_j)`,
with `χ_ij = ∫∫ θ(t-s) A(x_i t, x_j s)`.

So the quantum bath is the classical field of example C, plus a deterministic `ZZ` coupling given by
the retarded response `G_ret`.

## What the `ZZ` part does in the sweep circuit

1. **It does not commute with the relevant checks.**
   - `Z_i Z_j` commutes with the `Z`-checks but not with the `X`-checks that detect `Z` errors.
   - So it is not harmless by commutation. Its data–data part creates pairs of `Z` errors.
2. **Ancillas in `|0⟩` are coherent sources.**
   - Every `Z`-check ancilla is prepared in `|0⟩`, a `Z` eigenstate, until its CNOTs.
   - With `σ_u = +1` during that window, the `ZZ` coupling acts on a data qubit `i` as a
     single-qubit field `Σ_u ∫ ds G_ret(x_i - x_u, t - s) σ_u(s)`.
   - All terms have the same sign. This is the mechanism of `power_law_no_memory` (fields of distant
     ancillas in a fixed state add up), with `Z` in place of `X` and natural couplings in place of
     adversarial ones.
   - Per round, the data qubit is rotated by `exp(-i ω_i Z)`, `ω_i ≈ τ ρ_anc χ_stat`, where `ρ_anc` is
     the ancilla density and `χ_stat = ∫ d^Dx dt G_ret(x,t)` the static susceptibility of the bath.
   - The rotation has the same sign in every round.
3. **Data–data terms** see code states with `⟨Z_j⟩ = 0`. Their effective field on `i` has variance
   `Σ_j χ_ij²`, not a linear sum. This is the square-summable regime, like example B.

## Consequences

**(N) Negative side: divergent static susceptibility.**
- If `∫ |G_ret|` over space-time diverges with `L` (slow decay of the response), `ω_i` grows with
  `L`. Every data qubit then suffers a coherent `Z` rotation of growing angle in every round.
- This is the no-go's mechanism with natural couplings.
- Example: the 2D Ohmic bath with a constant form factor, `χ_stat ~ ∫ d²k |k|^{2r-1}` infrared
  divergent for `r = 0`. This is Hutter–Loss's case.
- Caveats:
  - The rotation is deterministic and known (a Lamb shift), so it could be compensated by
    recalibrating the gates. The library's sweep circuit does not.
  - A rigorous failure proof for natural couplings needs a lower bound on the failure of coherent
    rotations of angle `O(1)`. That is not immediate: `power_law_no_memory` uses couplings chosen by
    an adversary and an environment qubit.

**(P) Positive side: summable commutator.**
- If `∫ |G_ret| ≤ c` is small (an AKP-type condition on the commutator only), then:
  - the `ZZ` terms, including the ancilla mean field, are bounded coherent pair and one-qubit terms
    with a small sum of norms per location, the setting of `pair_memory` / `power_law_memory`;
  - the symmetric part may decay as slowly as `r^{-2δ}`, any `δ > 0`, the setting of
    `gaussian_memory`.
- This regime is not empty for natural baths:
  - at temperature `T > 0`, `S` carries the factor `coth(ω/2T)`, which enhances its low frequencies,
    while `G_ret` does not depend on `T`;
  - for relativistic fields in odd `D`, `G_ret` lives on the light cone.
- So `∫|Δ|` can diverge while `∫|G_ret|` is finite: **below the Ng–Preskill criterion with a summable
  commutator**. This is the conjecture of Statement 28 made precise.

## What a Lean statement would need, and the cost

1. **Noise model** (take as given; do not derive it from a bosonic bath).
   - A classical Gaussian field on space-time with multiscale covariance, as in `gaussian_memory`,
     **plus** deterministic coherent pair and one-qubit terms with summable norms.
   - Deriving this from oscillators (Feynman–Vernon in Lean) would be a project of its own, several
     thousand lines.
2. **Coherent rotations from the field.**
   - `gaussian_memory` assumes random Pauli frames: the error is a Pauli with probability `sin² φ`.
   - Without twirling the field's rotations are coherent, with unbounded Gaussian amplitudes, and
     the local-decoders session notes that step 3 of its recursion then needs signed weights,
     which it does not have.
   - Keeping the twirl for the field part is the only bounded option.
3. **A joint recursion.**
   - Faults of the field are stochastic given `φ`. The `ZZ` terms are amplitude-bounded.
   - The ScaleEvents recursion (probabilities of large fluctuations) must be combined with the
     fault-path amplitude expansion of `pair_memory`. They use different weights: probabilities
     against norms of operator sums.
   - A mixed expansion exists in principle (stochastic events given `φ`, amplitude expansion for
     the coherent terms, average over `φ` last). It is new. I estimate 1500–3000 lines on top of
     both machineries, with real risk in the interface.
4. **The negative side (N)** for natural couplings needs a failure lower bound for coherent
   rotations above threshold. That is open, and harder than the adversarial no-go.

## Assessment

- **Is the `ZZ` part harmless?**
  - Not by commutation.
  - Bounded and harmless when the commutator is summable, case (P).
  - Under the no-go's mechanism when the static susceptibility diverges, case (N), unless
    compensated.
- **A positive Lean theorem** for (P) is feasible in principle but large. It is the natural
  continuation of the local-decoders session's Statement 28, on their machinery (`ScaleEvents`,
  `GaussianMemory`, `PowerLawMemory`). It should be done there or in close coordination, not
  duplicated here.

## An alternative Preskill-era target (if this one goes to the local-decoders session)

**AGP Lemma 10** (malignant pairs for local non-Markovian noise), listed as **open** in
`docs/coverage/agp_threshold.md`.

- **Now.** The coherent Clifford tower (`CoherentCliffordTower.lean`) uses the level map `q ↦ c q²`
  with `c = 2 · C(810, 2) · 4² = 10484640`, which counts all pairs.
- **The change.** Lemma 10 replaces `C(810, 2)` by the number of malignant pairs. The library's
  `AmplitudeRep.hasRep_indicator` already accepts any upward-closed criterion `U`. Taking
  `U = "contains a malignant pair"` gives the cost `≈ 4 B q² + O(q³)`.
- **Gains.**
  - With the semantic count `206985` (`CSSTower.SemMal`), about `1.6×`.
  - With a true malignant count of the Clifford tower's exRec, an unknown further factor. For the
    exRecs of `FT/Tower/AGP` it is `35235`, but those are a different tower.
- **Assessment.** Bounded (several hundred lines if the semantic pairs can be reused), but the gain is
  modest.

## The mixed recursion: paper attempt (in progress, not complete)

### Noise and statement aimed at
- **Field.** A classical Gaussian field `φ` on space-time with the multiscale covariance of
  `gaussian_memory` (correlations as slow as `r^{-2δ}`, any `δ > 0`). It acts at location `l` by
  the unitary `exp(-i φ(l) Z)`.
- **Coherent terms.** Deterministic coherent one- and two-location terms (the commutator part) with
  a summable sum of norms per location, as in `pair_memory` (`α > D`).
- **Goal.** The averaged state of the corrected data has trace distance `≤ C T L² exp(-c L^κ)` to the
  encoded state.

### Observation 1: the twirl is not needed
- For a fixed realization `ζ` of the field, the field's action is a product of one-location unitaries
  with `‖U_l - cos φ(l)‖ ≤ |φ(l)|`. That is coherent local noise with location rates `|φ(l)|`, which
  the amplitude machinery (`traceDistance_le_of_amplitudes`) accepts.
- The average over `ζ` is taken last, by joint convexity of the trace distance:
  `d(ψ, E_ζ ρ_ζ) ≤ E_ζ min(1, 3 ε(ζ))`.
- So the Pauli twirl that `gaussian_memory` assumes (`sin² φ` as a probability) is **not needed**
  in an amplitude proof. The price: the small-field condition is on `|φ| ≤ η` (amplitude) instead
  of `φ² ≤ η²`, which only changes `λ`.
- **What the twirl means physically,** if it is kept: random Pauli frames, i.e. randomized
  compiling, that turn each rotation into a Pauli mixture. It is an assumption on the control, not a
  consequence of the bath.

### Observation 2: the deterministic part is available
- Forced faults are `F(ζ) = {l : |φ(l)| > η} ⊆ ∪_i H_i(l)`, the causes of step 1 of
  `gaussian_memory`. On the other locations the rate is uniform, `q = η + (pair sum)`.
- `badAt_of_rest` and `restores_of_no_badAt` (`ScaleEvents.lean`) take **arbitrary** causes `H i l`
  on any configuration space. Take `x = (ζ, Φ)` and the causes
  `H_i(l) = field cause H^f_i(l)(ζ) ∨ (l lies in a Kotecký–Preiss cluster of Φ of size in [2^i, 2^{i+1}))`.
- Every faulty location has a cause. So **failure implies a witness tree** (`badAt_{m+1}` or a high
  cause) whose leaves are field causes or coherent clusters.

### Observation 3: the obstruction
- To use `traceDistance_le_of_amplitudes` one needs, for fixed `ζ`, an **expansion** (`Expands`) of
  the bad event in `Φ` with weight `ε(ζ)`, and then `E_ζ ε(ζ)` small.
- Signed expansions do not satisfy the union bound (`SignedNoise.lean`). The library's replacement,
  `expands_cluster`, handles "some **single** cluster belongs to `Y`".
- A witness tree can contain **several distinct** coherent clusters, linked through field structures
  of `ζ`.
- Dropping all but one cluster loses the smallness of the others, and the count of trees is then not
  compensated.
- Merging linked clusters into `ζ`-dependent super-polymers keeps a single-cluster form. But the
  Kotecký–Preiss condition `Σ_{T ≁ S} w(T) ≤ a|S|` then fails near large field structures, which
  occur with positive density at every scale up to `L`.

**Missing lemma (multiscale signed cluster expansion).** For fixed `ζ`, the event "some tuple of
pairwise far clusters of `Φ` belongs to `𝒴_ζ`" has an expansion of weight
`≤ exp(Σ_{𝒮 ∈ 𝒴_ζ} Π_{S ∈ 𝒮} w(S)) - 1`. With it, `E_ζ` of the weight follows the recursion of
`prob_badAt_le`:
- field leaves are independent on disjoint regions;
- coherent leaves of scale `i` weigh at most `(c q)^{2^i} ≤ 2^{-42i-90} exp(-A β^i)` for small `q`.

I have not proved the missing lemma. It is a Kotecký–Preiss expansion for a hard-core gas of
*tuples*, whose compatibility depends on `ζ`. The single-cluster proof does not extend by a simple
argument, because products of expansions of overlapping events lose weight.

### Status
- The architecture is complete except for the missing lemma.
- I have asked the local-decoders session whether they have a tuple or multiscale version of
  `expands_cluster`, or a reason it fails.
- No line estimate is honest before that lemma is settled. Given the lemma, the Lean work would be:
  - generalizing `traceDistance_le_of_amplitudes` to rates on a subset `V`;
  - the conditional-on-field amplitude bound for one-location unitaries plus pair terms;
  - the causes and the witness trees, reusing `ScaleEvents`;
  - the `E_ζ` recursion;
  - assembly.

  That is about 1500–2500 lines, plus the lemma itself, unknown.
