# Open questions on local decoding and self-correcting memories, 1996–2012: a survey

Date: 2026-12-25. Survey only; **nothing here is proved**. Quotes are from the PDF files on arXiv, read for this note, unless it says otherwise. "Open" means that we found no solution in a short search. Papers of 2026 are preprints; we did not check their proofs.
Left out, because the library covers them: Lake's conjecture, thresholds of rules of Toom type in discrete time, Harrington's decoder (`old_open_problems_local.md`).

## Ranking

| | Question | Stated | Now | Our tools | Importance |
|---|---|---|---|---|---|
| **1** | **Is the 4D toric code with Toom's rule a memory under a local master equation that does not depend on time?** | 2010, numerics; again October 2026 | open | **good** | high |
| 2 | Lifetime under depolarizing noise with a Hamiltonian that is local in 2D or 3D | 2009 | open as stated; partial results are easy | medium | high |
| 3 | A simple reliable automaton in continuous time that computes | 2001 | open as far as we found | medium | high in its field |
| 4 | The isotropic random rule of Dennis et al. in 4D | 2002 | open | low | medium |
| 5 | A fault-tolerant local dissipative encoder | 2013 | not checked in detail | low to medium | medium |
| 6 | Is the 3D Bacon–Shor model self-correcting? | 2005 | open for the thermal question, as far as we found | none | high |
| 7 | Rules without memory or clock in 2D | 2002, 2010 | largely answered in 2024–2026 | no advantage | |
| 8 | Self-correction in 3D, limits in 2D | 2008–2011 | claimed in preprints of 2026 | none | |

## 1. A local master equation for the 4D toric code (recommended)

**F. Pastawski, L. Clemente, J. I. Cirac, arXiv:1010.2901.** The model: "We derive a local master equation for protecting information encoded into the 4D toric code based on a Toom like rule introduced by Ahn". The evidence: "The numerical results (Fig. 2) strongly support the existence of a critical error rate Γ* ≈ 0.004 × Γ (where Γ is the correction rate to be specified) below which, the lifetime of the encoded information increases exponentially with the lattice size."
The conclusions: "Numerical simulations with depolarizing noise strongly suggest dissipative protection may be made spatially local in 4D."

**N. Drechsler, Y. Oreg, D. Aharonov, arXiv:2610.05589 (October 2026),** on the 4D Toom rule, Section 1.5.3: "Proving memory in the asynchronous setting for this model is an open problem". Section 1.8: "to the best of our knowledge, no fully autonomous quantum memory, i.e., one that uses a time-independent local TI Lindbladian, is rigorously proven to exist (beyond the thermal equilibrium setting)."

**What is known.**

* Discrete time: `SweepRule.Dim.threshold_both` in this library; with a clock, arXiv:2610.05589.
* Heat bath: R. Alicki, M. Horodecki, P. Horodecki and R. Horodecki, arXiv:0811.0033, for the thermal (Davies) generator. The noise and the correction then come from one bath in equilibrium. Arbitrary local Pauli noise is not covered.
* Two dimensions: A. Dünnweber, G. Styliaris and R. Trivedi, arXiv:2601.20818, have a Lindbladian for a concatenated code; the continuous-time part is an outline.
* Classical: L. Gray (1999) proved stability of Toom's two-dimensional majority rule in continuous time (as cited in arXiv:2202.10999 and arXiv:2610.40651; not read). We found no statement for loops in four dimensions.
* A repository on GitHub (`Apsiape/toom-eroders-correlated-writes`) has a claim about a "4D autonomous Toom memory". We know only a search excerpt, which speaks of times linear in the size; the repository is outside the access of this session. **Somebody has to read it before any claim of novelty.**

**Why it is not a corollary of discrete time.** In discrete time every vertex acts in every round. With independent clocks some vertices are late, and a syndrome can move many steps in a short time.

**Idea for a proof.** Every face has a Poisson clock of rate 1; when it rings, the face is flipped if both of its forward edges are marked. Look at the system at the times `Δ, 2Δ, …`.

1. *The four coordinates.* A flip at the corner `v` needs marked edges at `v`, and it marks only edges whose coordinates do not exceed those of edges that were marked. So `max x_i` of a cluster never increases, in any order of the clocks. These four functions need no gain.
2. *The height `h = ∑ x_i`.* If all marked edges at a vertex are forward, all are removed when the clocks of its faces have rung, unless a vertex behind it becomes marked meanwhile. So, going back in time, a marked vertex always has a marked vertex behind it after a waiting time with an exponential tail.
   There are at most `K^g` ways to make `g` steps back, and each takes longer than `Δ` with a probability of at most `2^g e^(-Δ/2)`. So the gain in one block is at least `c Δ`, except with probability `e^(-c' Δ)`.
3. *Speed.* A syndrome moves more than `C Δ` in one block with probability at most `e^(-c' Δ)`.
4. *Blocks.* Divide space into cubes of side `C Δ`. A cube is bad if it has a late or a fast chain, or an error, with a total probability of at most `poly(Δ) (e^(-c' Δ) + p)`. Bad cubes at a bounded distance are independent of others, so they are local stochastic.
   In the units of the blocks the gain and all displacements are constants that do not depend on `Δ`. The number of steps of a walk is polynomial in `Δ`, against `e^(-c'Δ)`. So choose `Δ` large and then `p` small.
5. *The rest* is as before: `System.reg_cluster` and `exists_cover_path` are stated for general excuses, functions and graphs; the logical class, the second sector by duality.

*A warning.* With excuses of a fixed gain 1 per block instead of `c Δ` the count fails, because the possible displacement in a block grows with `Δ`. So step 2 is the heart. It has not been tested, not even numerically.

**Statement to aim at.** `(ℤ/L)^4`, faces, both sectors. In each small time step every correction acts independently with the probability `q ≤ 1` and errors have the rate `p ≤ p₀ q`, with `p₀` independent of `q` and `L`: the failure probability after `T/q` steps is at most `poly(L) T e^(-cL)`.
Uniformity in `q` is the point: the limit `q → 0` is the master equation. The final readout is by a global decoder or by a time of order `L` without noise.

**Why it matters.** It would prove the numerical claim of 2010 and answer the question of 2026: a quantum memory with a local generator that depends neither on time nor on place, for arbitrary weak local Pauli noise and not only for a heat bath. It would be classical in its core, as the reduction for CSS codes is known (arXiv:2610.05589, Theorem 1).

**Risks.** (a) Step 2 for vertices with several marked pairs and overlapping flips. (b) Steps 2 to 4 need new probability in Lean: exponential tails for chains of clocks. A guess is 1500 to 2500 lines. (c) Competition: the question has been public since October. (d) The passage from small steps to the master equation in Lean is an extra part; it could first stay on paper.

*Later on the same day:* a proof on paper is in `async_toom.md`, with the literature and a simulation of the traces. It has not been refereed.

## 2. Depolarizing noise and geometric locality

**F. Pastawski, A. Kay, N. Schuch, J. I. Cirac, arXiv:0904.4861.** `N` qubits, depolarizing noise, any Hamiltonian, no fresh ancillas: the lifetime is at most of order `log N`, and this is reached. "Whether the same degree of protection can be obtained from a Hamiltonian which is local on a 2D or 3D lattice geometry remains an open question [17]. However, intuition suggests this might be impossible […] although this argument is not fully rigorous, and the question warrants further investigation."

*Since then.* M. Ben-Or, D. Gottesman, A. Hassidim, arXiv:1301.1995, classify the noise, but keep the bound `log N` for depolarizing noise. S. Douglas and N. Mghirbi, arXiv:2612.34269 (21 December 2026), bound the lifetime for local Hamiltonians at positive temperature under Gibbs-preserving noise. Depolarizing noise with an interacting Hamiltonian is not Gibbs-preserving, so it is a different problem.

*What seems easy.* In a circuit with local gates the deficit of entropy of a ball of radius `r` at the time `t` is at most `(1-p)^t |B(r + vt)|`. So the region from which anything can be read grows as `e^(ct)`. If the decoder acts on a region of bounded size, or is itself a local noisy circuit, the lifetime is bounded by a constant of order `(D/p) log(D/p)`.
This is weaker than the question, in which encoder and decoder are global. Classical information survives for a time `log N` without any Hamiltonian, so for the full question one has to use that the information is quantum. We have no proof.

*Assessment.* The easy part is short and clean, but an expert may call it immediate. The full question is a good second target.

## 3. Reliable computation in continuous time

**P. Gács, Reliable cellular automata with self-organization, arXiv:math/0003117, Section 22.2:** "The simple three-dimensional reliable cellular automaton in [19] […] relies strongly on being in discrete time. […] In fact, currently no (proved) construction is known in any dimension of a simple reliable cellular automaton in continuous time whose work is non-hierarchical." And: "Further progress depends on the ability to bound the probability of large local delays."

*Now.* We found no solution. A note by Gács of 2008 tries a synchronization modulo 3 (search excerpt, not read). The estimate of delays is step 2 of Section 1, so a success there would be a first step here. The new difficulty is that neighbouring planes must agree on the time.

*In the same section:* does a one-dimensional reliable automaton have to be hierarchical ("as a first step, we need a mathematically formulated conjecture"), and is the relaxation time always exponential in the size. Both are outside our tools.

## 4. The isotropic rule of 2002

**E. Dennis, A. Kitaev, A. Landahl, J. Preskill, quant-ph/0110143, Section X:** "To evaluate the efficacy of the local recovery method, we need to find the equilibrium distribution of defects. This equilibrium configuration is not so easily characterized, but it will suffice to analyze a less effective algorithm that does attain a simple steady state — the heat bath algorithm." We know no proof of a threshold for the original rule. Our method needs a direction in which walls move, so it does not apply (see `old_open_problems_local.md`).

Also there: "we do not know how to make it physically local in a space of fewer than four dimensions." This is answered by S. Balasubramanian, M. Davydova and E. Lake, arXiv:2412.19803, with a decoder in two dimensions of a hierarchical kind.

## 5. Encoding with noise

**J. Dengis, R. König, F. Pastawski, arXiv:1310.1036** (2013, just outside the period): "The most pressing open question is to incorporate noise in the form of control and initialization imperfections into the design and analysis of such an encoder. The holy grail is to engineer a reasonable, possibly time-dependent Liouvillian Master equation such that after a specified initial period physical qubits are encoded with only a constant, lattice-size independent probability of suffering uncorrectable errors."
For circuits with measurements such encoders are standard. For an autonomous local rule we did not check the literature.

## 6. The three-dimensional Bacon–Shor model

**D. Bacon, quant-ph/0506023:** "A second open question is, of course, whether our three-dimensional system is indeed self-correcting."
**F. Pastawski et al., arXiv:0911.3843,** give a "direct, negative, answer" for one fixed decoder and a special environment (local, non-Markovian, zero temperature): the readout fails after a constant time. This is not the thermal question. The review arXiv:1411.6643 (2014) lists it as open. We have no approach.

## 7. Autonomous memories in low dimensions

arXiv:1010.2901, on Harrington's scheme: "To make this into a dissipative scheme, the requirements of a) a global synchronization clock, b) logarithmically increasing local storage space c) error free evolution of classical information, all need to be relaxed. Whether these assumptions can be relaxed, or other schemes in 2D or 3D exist are important questions".
Since then: arXiv:2412.19803, 2510.08056, 2609.11457, 2601.20818; see the table in `old_open_problems_local.md`.

## 8. Thermal memories

* **S. Bravyi, B. Terhal, arXiv:0810.1983** (no-go for 2D stabilizer codes, open problems for 3D), **A. Kay, R. Colbeck, arXiv:0810.3557** ("it would be interesting to investigate if these [other Hamiltonians] can be self-correcting"), **S. Chesi, D. Loss, S. Bravyi, B. Terhal, arXiv:0907.2807** ("It is tempting to conjecture that such system may exist in lower spatial dimensions").
  In 2026 several preprints claim memories in three dimensions and limits for all local Hamiltonians (arXiv:2611.21749, 2612.34269 and works cited there). A crowded field, and not our tools.
* **S. Bravyi, J. Haah, arXiv:1105.4159:** "an exciting open question is whether any 3D stabilizer code Hamiltonian with TQO has pointlike topological defects." From memory, Haah later proved this for translation-invariant codes; not checked.

## Not read

Ahn's and Harrington's theses (the servers are blocked from here); Gray's paper of 1999; Alicki, Fannes and Horodecki, quant-ph/0702102 and arXiv:0810.4584, and Nussinov and Ortiz, arXiv:0709.2717, only for the words "open" and "conjecture", with nothing for this list.

## Recommendation

Problem 1. First a day on paper: write out step 2 with all cases, simulate the gain per block for the real rule in 3D and 4D, and have the repository named above read by somebody with access. Then decide about Lean.
