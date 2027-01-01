# Open questions on local decoding and self-correction in three early papers

Survey, 2026-12-25. **Nothing here is refereed or in Lean.** Section 3 has a check of the literature for
the proposed target and a sketch of a proof.

Read (text from the arXiv PDFs):
- **DKLP**: Dennis, Kitaev, Landahl, Preskill, quant-ph/0110143, Sections III–VI, VIII.C, X and XI;
- **P97**: Preskill, quant-ph/9712048, Section 7 (the last one: 7.5 is "Is Nature Fault Tolerant?");
- **K97**: Kitaev, quant-ph/9707021, Sections 1–3 and the end.

None of them has a list of open problems. The quotes are the places where the authors say that
something is unknown, expected, or not analyzed. I searched for such words and read the hits, so a
question put in other words can be missing. "Known since" is a short search; entries marked (m) are
from memory and were not checked. Items of `old_ftqc_open_questions.md` are not repeated. DKLP Section
X was treated briefly in `old_open_problems_memory.md` (Section 4) and `old_open_problems_local.md`.

## 1. Questions in DKLP

**D1. Does their own local rule in four dimensions work with errors in every round? (Section X.C)**
"To evaluate the efficacy of the local recovery method, we need to find the equilibrium distribution
of defects. This equilibrium configuration is not so easily characterized, but it will suffice to
analyze a less effective algorithm that does attain a simple steady state — the heat bath algorithm."
Then: "we can bound its performance by assigning to it an effective temperature".
- *The rule:* on plaquettes without common links, flip if 3 or 4 links are marked, never if 0 or 1,
  "and if two links are occupied, we flip the plaquette with probability 1/2".
- *Known since:* no proof for this rule found. Simulations with independent noise: Breuckmann, Duivenvoorden,
  Michels and Terhal, arXiv:1609.00510, Section 7.2, on small lattices (linear size about 10 and less):
  "for increasing lattice size the crossing point is receding in the direction of lower physical error
  rate", with crossings between 0.4 % and 0.6 %. The comparison with the heat bath is an argument, not a
  proof: it bounds single flip probabilities, and gives no comparison of the stationary states.
- *Library:* **no threshold for local stochastic noise**: `SweepRule.Isotropic.no_threshold`; open for
  independent noise. Toom's rule and sweep rules are covered (D2).
- **Proposed target, with a negative answer for local stochastic noise. See Section 3.**

**D2. Anisotropic rules. (Section X.B)**
"following the ideas of Toom [41], it is possible to devise anisotropic deterministic procedures that
also are guaranteed to remove all strings. These procedures, in fact, remove the strings more
efficiently than our nondeterministic one, but are a little more difficult to analyze."
- *Known since:* Kubica–Preskill, arXiv:1809.10145 (sweep rule); Ponarovsky, arXiv:2610.38847.
- *Library:* **answered and strengthened.** `SweepRule.Dim.threshold_both` (both sectors, errors in
  every round), `SweepRule.Dim.async_threshold_both` (no common clock).

**D3. A local procedure without measurement. (Section X.A)**
"Because the procedure is local we can dispense with measurement without degrading its performance
very much". But "we will still need a reservoir where we can dispose the entropy".
- *Library:* **answered for Toom's rule and Pauli noise**, with a time-independent local master
  equation: `toom_memory` (`SweepRule/Async/Lindblad.lean`). Its dissipation is the reservoir. **And with
  a local unitary circuit with refreshed ancillas**, as DKLP describe it: `SweepRule.Unitary.circuit_threshold`,
  see `dklp_measurement_free.md`. There also arbitrary operators on random faulty locations
  (`decouples_threshold`). And Hamiltonian couplings to one environment,
  which include coherent errors (`hamiltonian_threshold`), if the discarded ancillas are removed cleanly.

**D4. Fewer than four dimensions. (Section X.A)**
"we do not know how to make it physically local in a space of fewer than four dimensions."
- *Known since:* Balasubramanian–Davydova–Lake, arXiv:2412.19803, and later work on 2D automata.
- *Library:* **answered in 2D** under the assumptions of Statements 11–25 of `local_decoders.md`:
  polylogarithmic memory per site, faulty gates, a translation-invariant version. Constant memory
  with a rule that does not depend on the position is not covered.

**D5. An intrinsically stable memory in fewer than four dimensions. (Section X.C)**
"In fewer than four spatial dimensions, how might we devise an intrinsically stable quantum memory,
analogous to a magnetic domain with long-range order that encodes a robust classical bit?"
- *Known since:* no-go for 2D stabilizer Hamiltonians, Bravyi–Terhal, arXiv:0810.1983; in 3D partial
  results, and preprints of 2026 with claims in both directions that we did not check.
- *Library:* the 2D no-go (`FT/Limits/CodeBounds/BravyiTerhal*.lean`: a logical operator built along a path of bounded
  energy) and the logarithmic barrier of the cubic code. 3D is open for us and not near our tools.

**D6. Attractive defects. (Section X.C)**
"Perhaps we can build a two-dimensional material with a topologically degenerate ground state, such
that errors create point defects that have infinite-range attractive interactions. That system's
quasi-long-range order at nonzero temperature could stabilize an arbitrary coherent superposition".
- *Known since:* Chesi–Röthlisberger–Loss, arXiv:0908.4264, use long-range *repulsive* interactions
  and report a lifetime polynomial in the size; attractive proposals by Hamma et al.;
  Landon-Cardinal–Yoshida–Preskill, PRA 91, 032303, find such models unstable to local perturbations.
  (Abstracts and search excerpts only.)
- *Library:* nothing. Needs the statistical mechanics of a two-dimensional Coulomb gas. Large.

**D7. Is minimum energy as good as minimum free energy? (Section IV.G)**
"we may expect that there is a vertical phase boundary in our model, occurring at a fixed value of p
for all temperatures below the critical temperature at the Nishimori point".
- *Known since:* simulations contradict it: Wang–Harrington–Preskill, quant-ph/0207088, find
  a lower threshold for matching. No proof either way found.
- *Library:* finite-torus identities (`Codes/Quantum/Toric/Nishimori.lean`). Out of reach, as already
  said in `preskill_era_survey.md`.

**D8. Efficient optimal decoding. (Section IV.G)**
"it is also reasonable to expect that, for error probability below threshold, the correct recovery
chain can be found efficiently in the three-dimensional model that incorporates measurement errors."
- *Known since:* for perfect syndromes and independent bit flips, exact and efficient by matchgates,
  Bravyi–Suchara–Vargo, arXiv:1405.4883 (m). In 3D, up to the optimal threshold: nothing found.
- *Library:* matching decoders have thresholds, but not the optimal one. Not a modest step.

**D9. The threshold for computation. (Sections IX and XI)**
"There is also an accuracy threshold for universal quantum computation, but we have not calculated it
carefully."
- *Library:* thresholds for surface-code computation exist (`FT/Surface/Universal/Computation*.lean`,
  `FT/Threshold/`). A good value is a matter of constants (`threshold_values.md`).

*Stated as facts, not as questions:* finite memory for the syndrome history ("quasilocally in time",
Section VI.B; library: `FT/Decoding/Matching/WindowMatching.lean` and the window model of
`local_decoders.md`), and encoding of an unknown state by growing the code (Section VIII.C).

## 2. Questions in P97 and K97

**P1. How cold? (P97, Section 7.1)** "At finite temperature T, there is an additional source of error,
because an uncontrolled plasma of charged particles will inevitably be present […] we would need to
keep the temperature well below the gap Δ (or else we would have to monitor the thermal plasma very
faithfully)."
- *Known since:* cooling does not make a 2D toric code a memory whose lifetime grows with its size,
  Alicki–Fannes–Horodecki, arXiv:0810.4584 (m).
- *Library:* the energy barrier in 2D only, no theorem on thermal dynamics.

**P2. The phase boundary under deformation. (P97, Section 7.2)** "The size of the region enclosed by
this boundary will determine how precisely a material will need to be fabricated".
- *Known since:* stability for small perturbations, Bravyi–Hastings–Michalakis, arXiv:1001.0344 (m).
- *Library:* nothing. Different tools (quasi-adiabatic continuation).

**P3. Gauge symmetry from fault tolerance. (P97, Section 7.2)** "It is intriguing to speculate that the
gauge symmetries known in Nature could have a similar origin." No formal statement.

**K1. Removal of errors by relaxation. (K97, Section 1)** "We can expect that 'errors', i.e. noise-
induced excitations will be removed automatically by some relaxation processes. Of course, this
requires cooling".
- *Known since:* false for 2D at positive temperature in the sense of a growing lifetime (see P1).
- *Library:* true for the 4D code with an engineered relaxation: `toom_memory`. That relaxation is not
  a thermal bath. For the thermal bath in 4D: Alicki et al., arXiv:0811.0033, not in the library.

**K2. Splitting of the ground states. (K97, Section 1)** "the splitting vanishes as exp(−ak)", from
perturbation theory. *Known since:* see P2. *Library:* nothing.

**K3. Confinement without symmetry breaking. (K97, Section 3)** "An interesting question is whether
magnetic vortices can be confined without the gauge symmetry being broken. Apparently, the answer is
'no'." *Known since:* the theory of anyon condensation treats this (m). *Library:* nothing.

**K4. General theory. (K97, Section 7)** "A general theory of anyons and topological quantum order is
lacking." and "It is also desirable to formulate and prove some theorem about existence and the number
of local degrees of freedom." No single statement to prove.

## 3. Proposal: the rule of DKLP has no threshold for local stochastic noise

*Revised on the same day after a check of novelty and of reductions. The first version aimed at a time
`exp(C (log L)²)` with a Peierls bound and 1650–2050 lines. The target is now stronger and shorter.*

**Target.** For every `p > 0` and `ε > 0` there is a time `T₀(p, ε)`, **independent of `L`**, and a local
stochastic noise of rate `p` with perfect syndromes, such that for all large `L` and all `T ≥ T₀`, after `T`
rounds of DKLP's rule on `(ℤ/L)^4`, all but a fraction `1/4` (say) of one coordinate plane is in error and
**minimum-weight decoding gives a logical error**, with probability at least `1 - ε`.

The noise: *in one fixed plane, each face is hit independently with probability `p` after its update, and a
hit creates an error but never removes one.* (It uses a subset of independent hits, so it is local stochastic.)

*Why it matters.* It answers D1 for the noise model under which Toom's rule in the same code **has** a
threshold (`threshold_both`). So the anisotropy, for DKLP only a gain in efficiency, is essential there.

*What it would not say.* Nothing about independent symmetric noise, the other half of D1. This is close to a
known open problem: stability of the symmetric nearest-neighbour majority rule under symmetric noise is "a
long-standing open problem" (arXiv:2202.10999v3, Section 1).

### 3.1 The rule in the plane, and whether it is monotone

If all errors lie in one plane, a face outside it has at most one marked edge and never flips. In the plane let
`n` be the number of the four neighbours in error. The new value is 1 if `n ≥ 3`, a fair coin if `n = 2`, and
0 if `n ≤ 1`. The old value plays no role: with old value 0 the number of marked edges is `n`, with 1 it is `4 - n`.

- **In the plane the rule is monotone**, coin included: with probability 1/2 each it applies
  `φ₂ = [n ≥ 2]` or `φ₃ = [n ≥ 3]`, both monotone.
- For general errors in four dimensions we do not claim it. The rule sees only the sum of the errors at an
  edge, so there is no evident order. The target needs only the plane.
- Updating the two checkerboard classes in turn is a synchronous automaton seen on one of the two
  space-time sublattices, because a face does not look at itself.

### 3.2 What is proved in the literature

| Source | Result | Does it cover the rule in the plane? |
|---|---|---|
| Toom 1980, Theorem 5, as quoted in arXiv:2202.10999v3, Theorem 2 and Lemma 28, and in Ponselet, arXiv:1312.3612, Proposition 8 | **Both directions**, for *deterministic* monotone binary automata and one-sided noise: eroder ⇒ stable; not an eroder ⇒ completely unstable (the density of the other state tends to 1). The second direction has a proof of a few lines: a finite island that is never erased is created again and again | **No**, because of the coin. With ties always to 0 (`φ₃`) finite islands of errors are erased and the rule is stable; with ties always to 1 it is unstable. The fair mixture lies between, and with the coin every finite island dies with positive probability |
| Swart–Szabó–Toninelli, arXiv:2202.10999 and arXiv:2501.09660 | Sufficient conditions for *stability* with random maps. The general question is called open. Conjecture 11: random-direction NEC voting is unstable in the symmetric case | **No.** Only a conjecture, for another automaton |
| Gray 1999, continuous time (not read; quoted in the two papers above and in Gács, arXiv:2306.13226) | A sufficient condition for stability. "Convincing arguments" in examples that adding the identity map can make eroders unstable and non-eroders stable | Not as quoted |
| Bramson–Gray 1991 (not read; quoted) | Another proof of Toom's stability theorem | Not as quoted |
| Gács, arXiv:2306.13226, Section 3, citing Kozlov–Vasiliev 1980 and Lebowitz–Maes–Speer 1990 | For the synchronous **heat-bath** automaton on the same four neighbours (Ising model at positive temperature): "If the transition probabilities are changed ever so slightly to prefer the 1's over the −1's, the process becomes ergodic." And, informally: with biased noise "a large island will grow!" | **Almost.** It is another automaton, but ours dominates it: 3.3 |

**Conclusion.** I found no published theorem that states the instability of this rule. But in infinite volume it
is a **short corollary of known facts**: domination of the heat bath (step 1 below), ergodicity of the
heat bath with a field, and magnetization close to 1 at low temperature. An expert would call the plane part
easy. What seems new is the statement about DKLP's rule and the 4D code, the contrast with Toom's rule, and a
time bound uniform in `L`. It should be presented in this way, with Gács's survey and Lebowitz–Maes–Speer cited.
The search was short, and the original papers of 1980 and 1990 were not read.

### 3.3 A shorter route, without contours (sketch, not refereed)

**Written out in full, with constants, in `dklp_no_threshold.md`.**

1. *Domination.* With the noise the probability of a 1 is `p`, `p`, `(1+p)/2`, `1`, `1` for `n = 0, …, 4`. The heat
   bath with field `h` and coupling `J` has log-odds `2h + 4J(n - 2)`. For `2h = log((1+p)/(1-p))` and
   **every** `J` with `4J ≥ 2h + log((1-p)/p)` its probabilities are not larger. Both are monotone.
2. *Box.* Take an `R × R` box with zeros outside. The Gibbs measure `π` with weight
   `exp(h ∑ σ - 2J · #(unequal neighbours))` is invariant when a class without common edges is updated.
3. *Density under `π`, by convexity instead of contours.* Since `log Z` is convex in `h`,
   `h · E_π[∑ σ] ≥ log Z(h) - log Z(0)`. The full box gives `log Z(h) ≥ h R² - 8JR`. A configuration is
   determined by its set of unequal pairs, so `Z(0) ≤ (1 + e^(-2J))^(2R(R+1))`. Hence the mean of `σ` over the
   box is at least `1 - (8JR + 2R(R+1) e^(-2J)) / (h R²)`. First `J` large, then `R` large: at most `δ` of the
   box is 0 on average.
4. *Seeds.* In two consecutive steps the noise fills a given box with probability at least `p^(R²)`. After that
   the errors in the box dominate the heat bath started from the full box, which dominates `π`, at every
   later time. No mixing time is needed.
5. *Average.* So after `T` rounds the expected fraction of zeros in the plane is at most
   `δ + (1 - p^(R²))^(⌊T/2⌋)`, by averaging over all translates of the box. Markov's inequality gives the
   statement for the plane. Nothing depends on `L ≥ R`.
6. *Decoding.* Let `E` be the errors, with `z < L²/2` faces of the plane free, and let `F` have the same
   syndrome and minimum weight. The complement of `E` in the plane is a candidate, so `|F| ≤ z`. For each
   position `(x, y)` count the faces of `E + F` parallel to the plane over all `(z', w')`. The parity is the same
   for all `L²` positions, and it is 0 for a stabilizer. At most `2z < L²` positions are touched by `F` or free in
   `E`, so at some position it is 1.

Steps 2 and 3 were checked by exact enumeration for `R = 4` (`scripts/dklp_ising_bound_check.py`, 12 pairs
`(h, J)`): the measure is invariant up to rounding, and the bound holds, though it is negative in most of these
cases because the box is small. The constants are absurd: `R ≈ 3600` for `p = 0.05` and `δ = 0.1`, so
`T₀ ≈ p^(-R²)`, against about 190 rounds in the simulation.

**Simulation** (`scripts/dklp_isotropic_rule.py`, one plane, the noise above, one run for each entry):

| rounds until 95 % of the plane is in error | `p = 0.2` | `0.1` | `0.07` | `0.05` |
|---|---|---|---|---|
| DKLP, `L = 64` | 6 | 18 | 49 | 177 |
| DKLP, `L = 256` | 6 | 19 | 48 | 189 |
| Toom, `L = 256` | 12 | 45 | 263 | not in 4000 rounds, density 0.063 |

- The time for DKLP's rule does not grow with `L` in these runs. This agrees with the
  target, a time that does not depend on `L`.
- At `L = 192` with a square of errors at the start, the plane fills for `p = 0.03` in all 15 runs, and
  for `p = 0.02` from squares of side 20 and more (12 of 12 runs), but not from side 10 within 6000
  rounds (0 of 3). This is the critical droplet one expects: smaller `p` needs a larger seed.
- With *symmetric* independent noise at `p = 0.05` and `0.02` (`L = 128`, one run each) a square of side
  60 disappears, and the density of errors stays at 0.07 and 0.02.

### 3.4 Size

| Part | Lines |
|---|---|
| the rule on the 4D torus with coins and classes; reduction to the plane; the noise is local stochastic | 300 |
| monotone comparison with the box, for all times | 250 |
| heat bath: invariance of `π` | 150 |
| density bound (step 3) | 150 |
| seeds and averaging (steps 4, 5) | 150 |
| minimum-weight decoding (step 6) | 100–150 |
| **Total** | **1100–1150** |

Suggested limit: 1500 lines. There is no hard step left; the risk is the bookkeeping of the coupling. Before
Lean: 3.3 written out in full, and a referee.

*Possible extension, not checked:* the unstable half of Conjecture 11. There a site looks at itself and all sites
move at once, so step 2 does not apply directly.

**Reserve.** The heat bath on the 4D toric code (DKLP, equations (116)–(120)) as a theorem: with
`e^(-β) μ₄ < 1` and errors drawn from the Gibbs measure at the start, the logical class survives for a time
exponential in `L`. The proof is stationarity and a count of loops, about 900–1300 lines. It is safe,
but close to arXiv:0811.0033. Starting from a state without errors needs an extra argument that I do
not have.
