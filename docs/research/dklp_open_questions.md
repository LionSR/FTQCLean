# Open questions on local decoding and self-correction in three early papers

Survey, 2026-12-25. **Nothing new is proved here.** Section 3 has an outline of a proof, which is
neither written out nor refereed.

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
- *Library:* **open for this rule**. Toom's rule and sweep rules are covered (D2).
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
  equation: `toom_memory` (`SweepRule/Async/Lindblad.lean`). Its dissipation is the reservoir. Not
  covered: coherent noise, and the unitary circuit with refreshed ancillas that DKLP describe.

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
- *Library:* the 2D no-go (`FT/BravyiTerhal*.lean`: a logical operator built along a path of bounded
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
- *Library:* finite-torus identities (`Codes/Quantum/ToricNishimori.lean`). Out of reach, as already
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
- *Library:* thresholds for surface-code computation exist (`FT/SurfaceComputation*.lean`,
  `FT/Threshold/`). A good value is a matter of constants (`threshold_values.md`).

*Stated as facts, not as questions:* finite memory for the syndrome history ("quasilocally in time",
Section VI.B; library: `FT/Counting/WindowMatching.lean` and the window model of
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

**Target.** For every `p > 0` there is a local stochastic noise of rate `p`, with perfect syndromes,
such that DKLP's rule on the four-dimensional torus `(ℤ/L)^4` ends with a complete coordinate plane in
error, a logical operator without syndrome, with probability at least `1 - ε`, after at most
`exp(C(p, ε) (log L)²)` rounds. A memory would need a time exponential in a power of `L`.

The noise is simple: *in one fixed plane, each face is hit independently with probability `p` after its
update, and a hit creates an error but never removes one.*

*Why it matters.* It answers D1 for the noise model under which Toom's rule in the same code **has** a
threshold (`threshold_both`). So the anisotropy, for DKLP only a gain in efficiency, is what makes the
memory work. It also shows that bounds on single flip probabilities cannot be enough, which is the form
of the effective-temperature argument.

*What it would not say.* Nothing about independent symmetric Pauli noise, for which the rule may well
have a threshold (the runs below suggest it). Whether it has one is the other half of D1, similar to
the order of noisy majority rules with symmetric noise. We have no approach.

**Outline.**
1. *Reduction to the plane.* If all errors lie in one plane, a face outside it has at most one marked
   edge. So it never flips.
2. *The rule in the plane.* Let `n` be the number of the four neighbours in error. The new value of a
   face is 1 if `n ≥ 3`, a fair coin if `n = 2`, and 0 if `n ≤ 1`; the old value plays no role. With the
   noise the probability of a 1 is `1`, `(1+p)/2`, `p`. This is monotone in the neighbours, and the
   full plane is absorbing.
3. *Comparison with an Ising model in a field.* The heat bath with coupling `J` and field `h` gives a 1
   with log-odds `2h + 4J(n - 2)`. Choose `2h = log((1+p)/(1-p))` and `J` with
   `4J ≥ 2h + log((1-p)/p)`. Then every probability is at most the one in step 2. So the errors
   dominate a heat bath with a **positive field, for every `p > 0`**. The Gibbs measure stays
   invariant when a whole class of faces without common edges is updated, in any order of the classes.
4. *Seeds.* Take square boxes of side `R = C(p) log L` and `J` of order `log L`. In any round a box is
   filled by noise with probability at least about `p^(R²)`, so every box is filled at some time before
   `p^(-R²) (2 log L + log(1/ε))`, up to constants.
5. *Seeds stay.* After that compare with the heat bath in the box with zeros outside. Starting from the
   full box dominates starting from the Gibbs measure, so at **every** later time the centre is 0 with
   at most its Gibbs probability. No mixing time is needed.
6. *Peierls bound.* For `h R` much larger than `J`, the Gibbs probability of a 0 at the centre is at most
   `L^(-3) ε`. Contours inside the box cost `J` times their length. Contours that end at the boundary
   can be free in length, but then they cut off an area of order `R²` and cost `h R²`.
7. *End.* A union bound over the centres of the `L²` translated boxes: the plane is full.

**Risks.** Step 6 is the only hard one: contours of both kinds, and an isoperimetric estimate in a box.
Contours in the plane are awkward in Lean. The library has counts of connected sets
(`ForMathlib/Combinatorics/ConnectedSetCount.lean`), but no Ising model. If step 6 with area terms is
too long, a weaker but still useful theorem should be reported as such.

**Simulation** (`scripts/dklp_isotropic_rule.py`, one plane, the noise above, one run for each entry):

| rounds until 95 % of the plane is in error | `p = 0.2` | `0.1` | `0.07` | `0.05` |
|---|---|---|---|---|
| DKLP, `L = 64` | 6 | 18 | 49 | 177 |
| DKLP, `L = 256` | 6 | 19 | 48 | 189 |
| Toom, `L = 256` | 12 | 45 | 263 | not in 4000 rounds, density 0.063 |

- The time for DKLP's rule does not grow with `L` in these runs. So the true time is probably `C(p)` for
  most of the plane; the quasi-polynomial time comes from the crude step 4.
- At `L = 192` with a square of errors at the start, the plane fills for `p = 0.03` in all 15 runs, and
  for `p = 0.02` from squares of side 20 and more (12 of 12 runs), but not from side 10 within 6000
  rounds (0 of 3). This is the critical droplet one expects: smaller `p` needs a larger seed.
- With *symmetric* independent noise at `p = 0.05` and `0.02` (`L = 128`, one run each) a square of side
  60 disappears, and the density of errors stays at 0.07 and 0.02.

**Plan and size.**

| Part | Lines |
|---|---|
| the rule on the 4D torus, any schedule of classes; reduction to the plane (cf. `Balanced/Plane.lean`) | 250 |
| the noise is local stochastic; one-round law, monotone coupling | 250 |
| heat bath in a box, invariance, domination for all times | 300 |
| Peierls bound with field and zeros at the boundary | 600–1000 |
| seeds, union bound, final theorem, logical class of the plane | 250 |
| **Total** | **1650–2050** |

My estimates have been too low before, so I would set the limit at 2500 lines. Before any Lean: step 6
on paper with constants, and a referee.

**Literature.** I found no proof or statement of this for DKLP's rule. The mechanism is classical: an
isotropic two-state rule cannot keep both states under biased noise. The closest item found is in
Swart, Szabó and Toninelli, arXiv:2202.10999v3 (April 2026), who call stability of monotone automata
with intrinsic randomness an open problem. Their Conjecture 11: the automaton that applies the maps
NEC, NWC, SWC and SEC with probabilities `r(1), …, r(4)` "is stable if r(1) ≠ r(3) or r(2) ≠ r(4), and
unstable if r(1) = r(3) and r(2) = r(4)". Stability there is meant against one-sided noise, as here.
DKLP's rule in a plane is a different automaton (the own value plays no role, ties are fair coins, and
the classes are updated in turn). So the target neither follows from the conjecture nor proves it. But
the comparison of step 3 may extend to the unstable half; that is a possible second result, not checked.
Its synchronous updates would need a new idea, since step 3 uses that updated faces are not neighbours.

**Reserve.** The heat bath on the 4D toric code (DKLP, equations (116)–(120)) as a theorem: with
`e^(-β) μ₄ < 1` and errors drawn from the Gibbs measure at the start, the logical class survives for a time
exponential in `L`. The proof is stationarity and a count of loops, about 900–1300 lines. It is safe,
but close to arXiv:0811.0033. Starting from a state without errors needs an extra argument that I do
not have.
