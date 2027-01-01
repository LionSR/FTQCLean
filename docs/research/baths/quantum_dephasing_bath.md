# A quantum pure-dephasing Gaussian bath below the Ng–Preskill criterion: feasibility

**Status: paper assessment only; no Lean, no numerics.** It complements Statement 28 of
`docs/research/lake/local_decoders.md` (branch `claude/local-decoders-lean`): `gaussian_memory`,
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

- **Now.** The coherent Clifford tower (`FT/Tower/Coherent/Clifford/Tower.lean`) uses the level map `q ↦ c q²`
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

### Route B: the box hierarchy avoids the tuples

`general_channel_memory` (`ChannelMemory.lean`) proves a memory for coherent noise without
Kotecký–Preiss. It uses boxes of a fixed grid, with growth `128^20` per level:
- `IsBad k b Φ`: a box is bad if two distinct children are bad;
- `expands_isBad`: the bad indicator has an expansion of weight `δ^{2^k}`.

That recursion uses only products over **disjoint** boxes (`Expands.mul`) and the two-of-many
expansion (`expands_one_two`), so it mixes with field causes.

**Definitions** (fixed field `ζ`; `F(ζ)` the forced faults, `Φ` the coherent fault path on the
other locations, rate `q`):
- `FieldBad_k(b)(ζ)`: the forced faults alone make `b` bad in the modified hierarchy below. This
  depends on `ζ` only.
- `Bad_0(b) = (F(ζ) ∪ Φ) ∩ cell b ≠ ∅`.
- `Bad_{k+1}(b)`: two **non-adjacent** children of `b` are Bad_k, or a field cause of a scale in
  `(20k, 20(k+1)]` lies within one box of `b`.

**Expansion for fixed `ζ`.**
- If `FieldBad_k(b)(ζ)`, use the constant expansion `1 = ind(∅ ⊆ Φ)`, with weight `1`.
- Otherwise build the expansion recursively. Level 0 has weight `≤ (1+q)^{n₀} - 1`. Level `k+1`
  is the two-of-many over non-adjacent children with unequal weights, a small generalization of
  `expands_one_two`, which gives weight `w_{k+1}(b) ≤ (Π_c (1 + w_k(c)) - 1)²`.
- If `b` is not FieldBad, no two non-adjacent children are FieldBad. So in `Π_c (1 + w_c)` at most a bounded number of factors are `2`, and the others
  are small.

**Average over the field.**
- Write `a_k = sup_b E_ζ w_k(b)` and `f_k = sup_b P(FieldBad_k(b))`.
- Non-adjacent children depend on disjoint field variables: the causes of scale `≤ 20k` have range
  `≤ 128^{20k}/4`, which is below the child box side. So expectations of products factor, and
  ```
  a_{k+1} ≤ p_{k+1} + C n² (a_k² + f_k a_k),     f_{k+1} ≤ p_{k+1} + C n² f_k²,
  ```
  where `p_{k+1}` is the probability of a field cause of scale in `(20k, 20(k+1)]` near `b`, and `n`
  the number of children (`≈ 128^{60}`, as in the channel memory).
- The Gaussian tails give `p_k ≤ exp(-X ρ^k)` with `ρ = min(128^{20δ}, 3/2)`. So for small `λ`
  and small `q`, both recursions give `a_k, f_k ≤ exp(-c ρ^k)`, as in `prob_badAt_le`.

**Deterministic part.**
- If no top-level box is `Bad`, the faults `F(ζ) ∪ Φ` are hierarchical and the machine restores
  the state. This is `ChannelMemory`'s argument via `BoxHierarchy.lean`, with two changes:
  - the *non-adjacent* children condition, since two adjacent bad children form a blob of two child
    boxes, still small against the parent at growth `128^20`;
  - field causes of large scale treated as box badness at their level.
- This needs checking against `BoxHierarchy.lean`, which I have not done.

**Result shape.** For fixed `ζ` the trace distance is `≤ 3 Σ_b w_top(b)`, by
`traceDistance_le_of_amplitudes` with rates on the unforced locations. Averaging gives
`≤ 3 (T+1) L² · O(exp(-c L^{κ'}))`, with `κ' ≈ min(δ, 1/140)`-type exponents, as in the channel
memory.

**Still to check on paper.**
1. The non-adjacent `BoxHierarchy` lemma.
2. The amplitude local bound for fixed `ζ` with large one-location terms at forced locations, put
   into the reference evolution. Pair terms touching a forced location: the AKP expansion
   (`PeriodEvents.lean`) relative to a reference that is not ideal at forced locations.
3. The constants.

**Lean estimate (route B).**

| part | lines |
|---|---|
| amplitude bound for fixed `ζ` with forced set | 400–700 |
| `traceDistance_le_of_amplitudes` on a subset | ~100 |
| mixed `IsBad` with non-adjacent children and its expansion | 300–500 |
| deterministic hierarchy lemma (adapt `BoxHierarchy`) | 300–600 |
| field and mixed expectation recursions | 400–600 |
| assembly and averaging over `ζ` | ~300 |
| **total** | **≈ 1800–2800** |

The checkpoint at 600 lines would fall after parts 1–2, the amplitude bound and its interface.

### Route B: the two open items, closed on paper

**(i) Non-adjacent children.** In `rest_near` (`BoxHierarchy.lean`), a point that remains after
`20(k+1)` levels gives `19` bad boxes `q_i` of level `k`, `i < 19`, with
`64·128^i r ≤ d(u, ·) ≤ 4032·128^i r + 128 r`, where `r = 128^{20k}` is the box side. For `i < j`:
```
d(q_i, q_j) ≥ 64·128^j r − 4032·128^i r − 256 r ≥ (8192 − 4032)·128^i r − 256 r > 2r.
```
So **the 19 boxes are pairwise non-adjacent**, and the two of them that pigeonhole puts in one
parent are non-adjacent. The version of `IsBad` that requires non-adjacent children satisfies
`hierarchy_of_no_bad` with the same proof; only the step `hne` is strengthened from `≠` to
"non-adjacent".

Field causes need no clause in the deterministic part. Forced faults are faults, and level 0 of
`IsBad` already sees them. The causes enter only the probability bookkeeping:
- `FieldBad_k(b) ⊆ HighCause_k(b) ∪ G_k(b)`, where `G_k(b) = IsBad_k(b, ∪_{i ≤ 20k} Z_i)`,
  `Z_i = {l : H_i(l)}`, and `HighCause_k(b)` is a cause of scale `> 20k` within one box of `b`.
- `IsBad` of `b` depends only on the faults inside `b`.
- `G_{k-1}` of non-adjacent children depend on disjoint field variables, because
  `causeRange(20(k-1)) ≤ 128^{20(k-1)}/4 <` the side of a child box.

**(ii) The amplitude bound for fixed `ζ`.**
- **Model choice**, stated in the theorem: the field acts by instantaneous one-location kicks
  `exp(-i φ(l) Z)` at every location, and the coherent part (one- and two-location terms from the
  commutator, and the ancilla mean field) acts in noise periods as in `pair_memory`. Field and
  commutator act at the same time in the bath; separating them is a Trotter-type idealization,
  like the instantaneous ideal operations of `HamiltonianMemory`.
- With this model, for fixed `ζ`:
  - an unforced kick is `cos φ · 1 + (−i sin φ Z)`, with fault part of norm `≤ η`;
  - a forced kick is an arbitrary unitary, and its location is faulty in every path.
- `Bad(Φ) := Fails(Φ ∪ F(ζ))` depends only on `Φ \ F(ζ)`, so its expansion uses sets `S` of
  unforced locations only.
- The needed bound `‖Σ_{Φ ⊇ S} W_Φ‖ ≤ q^{|S|}` for such `S` sums over both options at every forced
  location, which recovers the forced unitary itself (norm `1`). It is the product of:
  - the kick bound `η^{|S ∩ kicks|}`;
  - the AKP period bound of `pair_memory` for the remaining locations of `S`.
  Composition of amplitude families of sequential operations is in `PeriodMemory.lean`
  (`amplitudes_unit_mul`, `amplitudes_period`).
- So `q = max(η, pair rate)`, and no interaction picture is needed.

**Remaining**: constants only.
- The box side grows by `128^20`, so `n ≈ 2^{420}` children, as in `general_channel_memory`.
- The Gaussian tail must give `p_k ≤ exp(−X ρ^k)` with `X` large against `log(C n²)`, which holds
  for small `λ`.
- `q ≤ exp(−A)` with `A` of the order of the channel memory's `2526`.

**Status: the paper proof of route B is complete up to constants.** The statement it gives:
- **Field:** a Pauli-free classical Gaussian field, with any `δ > 0`, acting as coherent kicks.
- **Commutator:** coherent one- and two-location terms in noise periods with summable norms,
  `α > D`.
- **Machine:** the channel memory's machine, with two copies.
- **Bound:** trace distance `≤ C (T+1) L² exp(−c L^{κ'})` to the encoded state, for small `λ` and
  `q`.
- **Not derived from a bath:** the split into kicks and periods, and the field statistics.

### Route A: the local-decoders session's answer (on paper, theirs, not checked)

1. **Tuple lemma.** For pairwise far irreducible sets, "every `S ∈ 𝒮` is a cluster of `Φ`" has an
   expansion of weight `≤ ∏ cw(S)`. The proof is the insert step of `expands_cluster`.
2. **Möbius over clusters, not over locations.**
   - Write `f(D)` for the failure indicator as a function of the set `D` of clusters. Then
     `f = Σ_{𝒮 ⊆ D} g(𝒮)` with `|g| ≤ 2^{|𝒮|}`.
   - `g(𝒮) = 0` unless every cluster of `𝒮` lies in a minimal witness inside `𝒮`.
   - This gives `ε_ζ ≤ Σ_𝒮 ∏ 2 cw(S)` over unions of minimal witnesses, with no ζ-dependent
     super-polymers.
3. **Open step: convergence.** The extra clusters must complete further witnesses. Their sum per
   level is about `2^{3(7j+13)} P_j`. They expect it to converge, but have not proved it.

Warnings from them:
- `exp(Σ ∏ w) - 1` is not the right target when witnesses share clusters.
- Running the `badAt` recursion on expansions directly loses weight through overlapping supports.

Route A would keep the exponent `1/7`, but it is not cheap: it needs (1) in Lean and the
convergence step (3). Route B stays the plan.

### Lean progress (route B, parts 1–2)

- `FTQCLean/FT/Hamiltonian/FaultPaths/ForcedAmplitudes.lean`: `ForcedAmplitudes`, `Amplitudes.toForced`, `sumOut`, `mul`.
- `FTQCLean/FT/Hamiltonian/FaultPaths/BathAmplitudesOn.lean`:
  - `Expands.norm_sum_le_on`;
  - `traceDistance_le_of_amplitudes_on`, with the bound only on the subsets of `V` and any `f` with
    `f = 1` on the failing paths (the local-decoders session's suggestion).
- `FTQCLean/FT/Hamiltonian/FaultPaths/ForcedPeriods.lean`: `forcedAmplitudes_of_periods` (large terms on `F`, then small
  terms on `A`) and `ForcedAmplitudes.nsq_le`.
- Model note: the two periods are a product, which equals the joint period when the terms commute,
  as for one-qubit kicks without an environment. The closed-form kick and its independence of the
  split are not in Lean yet.

### Route B: the probabilistic part, exact recursion (paper, before Lean)

**Notation.**
- Boxes of level `k` have side `r_k = R^k`, `R = 128^20`; `n = R³` children per box.
- **Adjacency:** two level-`k` boxes are adjacent if they have points within `16 r_k`. Each box has
  at most `Δ` adjacent boxes, a constant.
  - The `19` bad boxes of `rest_near_nonAdj` are `≥ 4160 · 128^i r` apart, so the larger adjacency
    distance costs nothing.
- **Field causes:** `H_i(l)` as in `gaussian_memory`, depending on the variables within
  `causeRange i ≤ 128^i / 4` of `l`. Scale band of level `k`: `(20(k−1), 20k]`, with band `{0}`
  for `k = 0`.
- `HC_k(b)`: a cause with a scale in the band of `k` at a location within `r_k` of `b`.

**Declared boxes and weights** (`θ ≤ 1` a constant):
```
comp_0(b)     = (1+q)^{n₀} − 1
comp_{k+1}(b) = Σ_{T ⊆ kids b, T has a non-adjacent pair} 2^{|T|} Π_{c ∈ T} w_k(c)
D_k(b)        = HC_k(b) ∨ comp_k(b) > θ
w_k(b)        = 1 if D_k(b), else comp_k(b)          (so w_k ∈ [0, θ] ∪ {1})
```
This is `Declared.weight` for this `D`, and `Declared.expands_bad` gives the expansion.

**Covering of forced faults (deterministic).**
- Every forced location `l` has a cause `H_i(l)` at `l` (step 1 of `gaussian_memory`). So the
  level-`k(i)` box containing `l` is declared by `HC`.
- Lemma: if every location of `G` lies in a box declared at some level `≤ K`, then
  `Bad_D(K, top, Φ ∪ G) → Bad_D(K, top, Φ)`.
- Proof: induction with the extra disjunct "a fault of `G` in `b` whose declared ancestor is above
  `b`'s level"; at the top that disjunct is empty.

**Locality.** `w_k(b)` depends only on the field variables within `3 r_k` of `b`, since causes of
scale `≤ 20k` have range `≤ r_k / 4`. Non-adjacent children at level `k−1` are `> 16 r_{k−1}` apart,
so their weights are independent.

**Deterministic bound for a box that is not declared** (`Δ` adjacent boxes, `w ≤ 1`):
```
Σ_{c ≠ c' non-adj} w_c w_{c'} ≥ (Σ w)² − (1 + Δ) Σ w.
```
- If `Σ_c w_c > 2(1+Δ)`, the non-adjacent pair sum exceeds `θ/4` (for `θ ≤ 8(1+Δ)²`), so `comp > θ`
  and the box is declared.
- Hence, for a box that is not declared, `Σ_c w_c ≤ 2(1+Δ)`, and
  ```
  comp_{k+1}(b) ≤ Σ_{non-adj c,c'} 4 w_c w_{c'} Π_{d ≠ c,c'} (1 + 2 w_d)
               ≤ 4 e^{4(1+Δ)} Σ_{non-adj c,c'} w_c w_{c'} =: C₁ X(b).
  ```
- If the box is declared through `comp > θ`: either `Σ w ≤ 2(1+Δ)` and `C₁ X > θ`, or
  `Σ w > 2(1+Δ)` and `X > 2(1+Δ)²`. In both cases `1[Over] ≤ max(C₁/θ, 1/(2(1+Δ)²)) · X`.

**The recursion.** With `a_k = sup_b E w_k(b)` and `p_k = sup_b P(HC_k(b))`:
```
E w_{k+1}(b) ≤ P(HC_{k+1}(b)) + E[1[Over]] + C₁ E[X(b)]
             ≤ p_{k+1} + C₂ Σ_{non-adj c,c'} E w_c · E w_{c'}  ≤ p_{k+1} + C₂ n² a_k².
```
- Starting value: `a_0 ≤ p_0 + (1+q)^{n₀} − 1`.
- Gaussian tails: `p_k ≤ (3 r_k)^3 · 2^{-42·20(k−1)} exp(−A ρ^{k−1})` with `ρ = β^{20}`. The
  doubling step needs `ρ ≤ 2`, so take `β = min(128^κ, 2^{1/20})`, i.e. `κ = min(δ, 1/140)`.
- Then `a_k ≤ exp(−c ρ^k)`, as in `prob_badAt_le`.

**Final bound.**
- For a fixed field: trace distance `≤ min(1, 3 Σ_{top boxes} w_K(b))`.
- Averaged: `≤ 3 #(top boxes) · a_K + P(a cause of scale > 20K anywhere)`. With `K` such that
  `R^K ≈ L / C`, this is `≤ C T L² exp(−c L^{κ'})`.

**Not needed:** Hölder inequalities, or exponential moments of sums of weights. The cap through
`Over` makes the product factor a deterministic constant.

**Constants:** `C₁ = 4 e^{4(1+Δ)}` with `Δ ≈ 35³` is astronomically large. The theorem only asserts
that a threshold exists, as `general_channel_memory` does.

### Lean status (route B, complete at a fixed scale)

The chain is in Lean, without `sorry`, and its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

- `FT/LocalDecoder/SweepingMachine/Environment/KickMemory.field_kick_memory`, the final theorem:
  - Setup: the Gaussian field of `gaussian_memory`, any `δ > 0`. For every value `x` of the field
    the noise is a `ForcedPeriodNoise`: forced slots where `|φ| > η`, rate `q` elsewhere.
  - Conclusion: for every `x` the trace distance is at most `g x`. The mean of `g` is at most
    `#locations · exp(-A β^(20K+1)) + 18 (T+1) L² exp(-(A/(2β^19)) β^(20K))`, at the scale `K`
    (`R^K ≤ L`).
- The chain:
  - `ForcedTrace.traceDistance_forced_le`: the fixed-field bound.
  - `ForcedMemory.forcedAmplitudes_memory`: the circuit with forced slots.
  - `BathDeclared.integral_boxWeight_le`: the recursion closes.
  - `BathDeclared.bad_union_iff_of_causes`: forced faults lie in declared boxes.
  - `BoxCauses`: the causes of the boxes and their probabilities.
  - `DeclaredRecursion`, `DeclaredStep`, `SignedNoiseDeclared`, `BoxHierarchyNonAdj`.
- Model choices, stated in the docstring:
  - Forced slots may carry any noise. Elsewhere only the rate `q` is used.
  - The commutator is represented by coherent terms in the noise periods.
  - The field statistics are assumed.
- Added afterwards:
  - `KickMemoryMean.field_kick_memory_mean`: the field-averaged state, via
    `Matrix.traceDistance_integral_le` (convexity for a mean over a probability measure). It
    assumes the entries of the state are measurable in the field.
  - `KickMemoryScale.field_kick_memory_scaled`: `K` chosen from `L`. The bound is
    `(#locations + 18 (T+1) L²) exp(-(A/(2β^19)) (L/(5000·128^20))^κ)`, `κ = log₁₂₈ β`.
  - `KickPeriods.KickRound.exists_forcedPeriodNoise` and
    `KickMemoryHamiltonian.field_kick_memory_hamiltonian`: the noise is built from Hamiltonians,
    with the forced terms of a period acting first.
    - The two slots of an edge in the last period act on the same qubit, so their operators need
      not commute.
    - The two orders agree up to phases on the Pauli basis, and `ForcedAmplitudes.congr_fun` uses
      only that.
- Constants: `A` is of order `exp(4 · 128^60)`. Only the existence of a threshold is asserted.
