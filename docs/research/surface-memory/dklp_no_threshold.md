# The isotropic local rule of Dennis–Kitaev–Landahl–Preskill has no threshold for local stochastic noise

**Status: proof on paper, 2026-12-25; refereed (`referee_dklp_no_threshold.md`: correct, three changes of wording,
made here). In Lean: `SweepRule.Isotropic.no_threshold`
(`FTQCLean/FT/LocalDecoder/SweepRule/Isotropic/`), with a weaker hypothesis on the schedule (every face occurs in every window of `w`
steps), constants that are not explicit, and mean values of increasing functions in place of the coupling.** Source of the rule: E. Dennis, A. Kitaev,
A. Landahl, J. Preskill, quant-ph/0110143 (DKLP), Section X.B. Background and literature search:
`dklp_open_questions.md`. Checks by computer: `scripts/dklp_no_threshold_check.py`.

**What is claimed.** The instability of such a rule in a plane is a short corollary of known facts about the
Ising model in a field (Section 7). New, as far as we found: the statement for DKLP's rule in the
four-dimensional code, with a time that does not depend on the size, and the contrast with Toom's rule.

## 1. Setting and theorem

**Lattice.** `Λ = (ℤ/L)^4`, `L ≥ 3`. Qubits are on the 2-faces. An *error* `E` is a set of faces (`Z` errors;
the other sector is the same on the dual lattice). An edge is *marked* if an odd number of its six faces is in
`E`; the marked edges are the syndrome `∂E`. A *cycle* is a set of faces without marked edges. A *stabilizer* is
a sum mod 2 of boundaries of 3-cubes. A cycle that is not a stabilizer is a logical error.

**Rule.** In one step a class of faces is updated, no two of which share an edge. A face with 3 or 4 marked
edges is flipped, with 0 or 1 it is not, "and if two links are occupied, we flip the plaquette with
probability 1/2". In the next step
they take "another nonoverlapping set of plaquettes", without fixing a schedule. So the following is an **extra assumption**:

- **(S)** a *round* is a finite sequence of steps that updates every face exactly once. Classes and order are
  fixed in advance and may change from round to round.

It is enough that every face is updated *at least* once per round, if the good rounds of Lemma 5 are defined by the last
update of each face in the round.

**Noise.** Syndromes are perfect. Fix `0 < p < 1` and a coordinate plane `Π`, say all faces in the directions
`x, y` with `z = w = 0`. After the update of a face of `Π` it is *hit* with probability `p`, independently of all
other hits and of all coins. If it is hit and not in error, the noise puts an error there. Otherwise the noise
does nothing. The set of faults is a subset of the independent hits. So, for given coins too, the
probability that it contains a given set `A` of (round, face) pairs is at most `p^|A|`: the noise is **local
stochastic of rate `p`**, at most one possible fault for each face and round.

The start is `E = ∅`. Write `E_T` for the errors after `T` rounds.

**Theorem.** Let `0 < p < 1`, `0 < ε ≤ 1`, and

    R  = ⌈ (16 / (p ε)) log(16 / (p ε)) ⌉,        T₀ = p^(-R²) log(4 / ε).

For all `L ≥ R` (then `L ≥ 3`), all schedules (S) and **every `T ≥ T₀`**, the following holds with probability at least
`1 - ε` (for each `T` separately, not for all `T` at once):

- (i) more than half of the faces of `Π` are in error, and `E_T` has no other faces;
- (ii) for **every** `F` of minimum weight with `∂F = ∂E_T`, the cycle `E_T + F` is a logical error.

`R` and `T₀` do not depend on `L`. So for no `p > 0` does the memory time, with minimum-weight decoding at the end,
grow with `L`: there is no threshold for local stochastic noise.

**Contrast with Toom's rule.** On the same code, `SweepRule.Dim.threshold_both` and `threshold_toomRule` (Lean) give
a failure probability of at most `2 T L⁴ (p/p₀)^(cL)` for *every* local stochastic noise of rate `p < p₀`, also
with measurement errors. *A difference to keep in mind:* there the final recovery is `L` more rounds of Toom's
rule without noise, here it is minimum-weight decoding. The *class of noise* is the same:
the faults here are a function of the hits, with `P(A ⊆ faults) ≤ p^|A|`, and there are no measurement errors. The structure
of a round differs: in the Lean model there are new errors at the start of a round and then one application of a
deterministic rule, here a hit follows the update of each face, between the steps of a round. And the final decoders differ.

## 2. The errors stay in the plane, and the rule there

**Lemma 1.** Let `E ⊆ Π`. (a) A face outside `Π` has at most one marked edge, so it does not flip. (b) For a face
`f` of `Π` let `n` be the number of its four neighbours in `Π` (faces sharing an edge) that are in `E`. After the
update `f` is in error if `n ≥ 3`, with probability 1/2 if `n = 2`, and not in error if `n ≤ 1`.

*Proof.* All marked edges lie in `Π`. (a) A face in directions `x, y` outside `Π` has no edge in `Π`. A face with
exactly one of the directions `x, y` has two parallel edges in this direction, at different values of `z` or `w`,
and at most one of them lies in `Π`. Its other two edges have the direction `z` or `w`. A face in directions `z, w`
has no edge in `Π`. (b) An edge of `Π` lies in exactly two faces of `Π`, and it is marked iff exactly one of them is in
`E`. So `f` has `n` marked edges if `f ∉ E`, and `4 - n` if `f ∈ E`. If `f ∉ E`: it enters `E` for `n ≥ 3`, with
probability 1/2 for `n = 2`, and stays out for `n ≤ 1`. If `f ∈ E`: it leaves for `4 - n ≥ 3`, with probability 1/2 for
`n = 2`, and stays for `n ≥ 3`. ∎

Since `L ≥ 3` the four neighbours are different. Write `η(f) ∈ {0,1}` for the error at `f ∈ Π`. Including the noise,
an update of `f` gives `η(f) = 1` with probability

    q(0) = q(1) = p,     q(2) = (1 + p)/2,     q(3) = q(4) = 1,

independently for the faces of the class, given the past, since no two of them are neighbours. So we may
realize the process with independent uniform variables `U_{t,f}` on `[0,1]`, one for each round `t` and face `f` of `Π`:

    (1)     new η(f) = 1  iff  U_{t,f} ≤ q(n).

In particular: **if `U_{t,f} ≤ p` then the new value is 1, whatever `n` is.**

## 3. Comparison with a heat bath in a positive field

Put `h = artanh p = ½ log((1+p)/(1-p)) ≥ p`, and let `J` satisfy

    (2)     4J ≥ log(1 + 1/p).

Let `r(n) = 1 / (1 + exp(-2h - 4J(n - 2)))`.

**Lemma 2.** `r` is increasing and `r(n) ≤ q(n)` for `n = 0, …, 4`.

*Proof.* `J > 0`, so `r` increases. `r(2) = 1/(1 + e^(-2h)) = (1+p)/2`. For `n = 3, 4` use `r ≤ 1`. For `n ≤ 1`,
`r(n) ≤ r(1) = 1/(1 + e^(4J - 2h))`, and this is at most `p` iff `4J ≥ 2h + log((1-p)/p) = log((1+p)/p)`. ∎

**The box.** Let `B ⊆ Π` be a square of `R × R` faces, `R ≤ L`. As a graph `B` is a square of the grid `ℤ²` (if `R = L`,
two faces that touch only around the torus are not counted as neighbours). `B` has `2R(R+1)` *bonds*: the pairs
of neighbours, and one bond from each boundary side of a face to an outside vertex with the fixed value 0. For
`ζ ∈ {0,1}^B` let `σ = 2ζ - 1`, `M = ∑ σ_f`, and let `D(ζ)` be the number of bonds with different values at the ends. Let

    π(ζ) = exp(h M(ζ) - 2J D(ζ)) / Z(h),       Z(h) = ∑_ζ exp(h M(ζ) - 2J D(ζ)).

*Heat bath:* when the schedule updates `f ∈ B` in round `t`, the new `ζ(f)` is 1 iff `U_{t,f} ≤ r(m)`, where `m` is the
number of neighbours of `f` in `B` with value 1.

**Lemma 3 (invariance).** Every step of the heat bath leaves `π` invariant.

*Proof.* Given the other values, let `m` neighbours of `f` be 1. With `ζ(f) = 1` there are `4 - m` unequal bonds at
`f`, with `ζ(f) = 0` there are `m`. So the log-odds of `ζ(f) = 1` under `π` are `2h - 2J((4 - m) - m) = 2h + 4J(m - 2)`,
and the conditional probability is `r(m)`. So the update of one face resamples it from its conditional
law, which leaves `π` invariant. The updated faces in one step are not neighbours, so the step is the
composition of these updates, in any order. ∎

**Lemma 4 (comparison).** If `ζ ≤ η` on `B` at some time, and both are driven by the same `U`, then `ζ ≤ η` on `B` at all
later times. The same holds for two heat baths `ζ ≤ ζ'`.

*Proof.* At the update of `f` we have `m ≤ n`, so `r(m) ≤ r(n) ≤ q(n)`. If `U ≤ r(m)` then `U ≤ q(n)`. For the second
statement use that `r` increases. ∎

**Lemma 5.** For `f ∈ B` and every `T ≥ 0`: `P(η_T(f) = 0) ≤ (1 - p^(R²))^T + π(ζ(f) = 0)`.

*Proof.* Call round `t` *good* if `U_{t,g} ≤ p` for all `g ∈ B`. Rounds are good independently, with probability
`p^(R²)`. By (S) each `g ∈ B` is updated once in the round, so after a good round `η = 1` on all of `B`. Let `τ` be the
first good round. `P(τ > T) = (1 - p^(R²))^T`. Let `s ≤ T`. The event `τ = s` depends only on the `U` of rounds up to
`s`. Given it, start at the end of round `s` two heat baths in `B` with the `U` of the later rounds: `ζ` from the full box,
and `ζ'` from an independent sample of `π`. Then `ζ' ≤ ζ ≤ η` at all later times by Lemma 4, and `ζ'` has law `π` at the
end of round `T` by Lemma 3. So `P(η_T(f) = 0 | τ = s) ≤ π(ζ(f) = 0)`. Sum over `s`. ∎

No mixing time enters: the full box is above the stationary state from the beginning.

## 4. The density in the box

**Lemma 6.** The mean fraction of zeros `z̄ = R^(-2) ∑_{f ∈ B} π(ζ(f) = 0)` satisfies

    z̄ ≤ 4J / (h R) + (1 + 1/R) e^(-2J) / h.

*Proof.* By Jensen, `Z(0)/Z(h) = E_π[e^(-hM)] ≥ exp(-h E_π M)`, so `h E_π M ≥ log Z(h) - log Z(0)`.

*Lower bound for `Z(h)`:* the full box has `M = R²` and `D = 4R`, so `log Z(h) ≥ h R² - 8JR`.

*Upper bound for `Z(0)`:* `ζ` is determined by its set `S` of unequal bonds, since every face is connected by
bonds to the outside, where the value is 0. So
`Z(0) ≤ ∑_S e^(-2J|S|) = (1 + e^(-2J))^(2R(R+1))`, over all sets `S` of bonds, and `log Z(0) ≤ 2R(R+1) e^(-2J)`.

Hence `E_π M / R² ≥ 1 - 8J/(hR) - 2(1 + 1/R) e^(-2J)/h`, and `z̄ = (1 - E_π M / R²)/2`. ∎

**Constants.** Let `0 < δ ≤ 1`, `J = ½ log(4/(pδ))` and `R ≥ (4/(pδ)) log(4/(pδ)) = 8J/(pδ)`.

- (2) holds: `e^(4J) = 16/(pδ)² ≥ 16/p² ≥ 1 + 1/p`.
- As `h ≥ p`: `4J/(hR) ≤ δ/2`, and `(1 + 1/R) e^(-2J)/h ≤ 2 · (pδ/4)/p = δ/2`. So **`z̄ ≤ δ`**.

## 5. The density in the plane: part (i)

Take `δ = ε/4`. Then `R` in the theorem satisfies the condition above. For `T ≥ T₀`,
`(1 - p^(R²))^T ≤ exp(-T p^(R²)) ≤ ε/4 = δ`.

Let `B_v`, `v ∈ (ℤ/L)²`, be the `L²` translates of `B` in `Π`. The schedule may look different in each, but Lemmas 3–6
hold for all of them, with the same `π`. Sum Lemma 5 over `f ∈ B_v` and then over `v`. Each face of `Π` is in `R²` of the
boxes, so with `N` the number of faces of `Π` that are not in error after round `T`,

    R² · E[N] ≤ L² · R² · (δ + δ),      so      E[N] ≤ 2δ L² = ε L² / 2.

By Markov, `P(N ≥ L²/2) ≤ ε`. With Lemma 1(a) this is part (i). ∎

## 6. Minimum-weight decoding: part (ii)

**Lemma 7.** For a set `C` of faces and `(x, y) ∈ (ℤ/L)²` let `c(x, y)` be the parity of the number of faces of `C` in
directions `x, y` at the points `(x, y, z, w)`, over all `z, w`. (a) If `C` is a cycle, `c` is constant. (b) If `C` is a
stabilizer, `c = 0`.

*Proof.* (a) Consider the edges in direction `y` at `(x, y, z, w)` for all `z, w`. Each has an even number of faces in `C`.
Add these `L²` parities. A face in directions `y, z` at `(x, y, z, w)` contains two of these edges, at `z` and at `z + 1`,
so it contributes 0; the same for `y, w`. The faces in directions `x, y` that contain one of the edges are at
`(x, y, ·, ·)` and at `(x - 1, y, ·, ·)`, and each contains one. So `c(x, y) + c(x - 1, y) = 0`. In the same way with the edges
in direction `x`, `c(x, y) = c(x, y - 1)`. (b) A 3-cube with the directions `x, y, z` has two faces in directions `x, y`,
with the same `(x, y)`; the same for `x, y, w`. The other cubes have none. ∎

*Proof of (ii).* Let `N < L²/2` and `E = E_T`. `Π` is a cycle, so `E + Π`, the free faces of `Π`, has the syndrome `∂E` and the
weight `N`. Hence `|F| ≤ N`. Let `C = E + F`, a cycle. Call a position `(x, y)` *bad* if the face of `Π` there is not in `E`,
or if `F` has a face in directions `x, y` there. At most `N + |F| ≤ 2N < L²` positions are bad. At a position that is not
bad, `C` has exactly one face in directions `x, y`, so `c = 1`. By Lemma 7, `C` is not a stabilizer. ∎

## 7. What is known, and what is not claimed

**Known.**

- P. Gács, arXiv:2306.13226, Section 3, on the synchronous heat bath with the same four neighbours: it has several
  invariant distributions at low temperature, and "If the transition probabilities are changed ever so slightly to
  prefer the 1's over the −1's, the process becomes ergodic. In general, if the majority rule over the von Neumann
  neighborhood is perturbed in a way that is, say, biased towards the 1's, then a large island will grow!" He refers for
  the model to Kozlov and Vasiliev (1980) and to Lebowitz, Maes and Speer (J. Stat. Phys. 59, 117–170, 1990).
  With Lemma 2 and the uniqueness of the Gibbs state in a field this gives the instability in the infinite plane.
- That a parallel heat bath without neighbours in a class keeps the Gibbs measure is standard. Reversible automata of
  this kind are characterized by Kozlov and Vasilyev, as quoted by P. Dai Pra, P.-Y. Louis and S. Rœlly,
  arXiv:1604.07970, Section 1.
- **Not read:** the papers of 1980 and 1990. We found no copy on arXiv, and the server with the authors' copy of the
  second is blocked from here. Nothing in the proof depends on them.
- A. Toom (1980), as quoted in J. M. Swart, R. Szabó, C. Toninelli, arXiv:2202.10999v3, Theorem 2: a *deterministic* monotone
  binary automaton is stable against one-sided noise iff it is an eroder. The rule in the plane has coins. With ties
  always to 0 it is an eroder, with ties always to 1 it is unstable, so that theorem does not decide it.

**Not claimed.**

- *Independent symmetric noise.* Nothing is proved. DKLP's rule may have a threshold there. For the symmetric nearest-
  neighbour majority rule the analogous question is "a long-standing open problem" (arXiv:2202.10999v3, Section 1).
- *Other final decoders.* (ii) is for minimum weight. For an arbitrary decoder one would compare with the same process
  started from the full plane, whose errors differ from an allowed history by `Π`. For this the two processes must
  agree everywhere in the plane, which Lemma 6 does not give. Also nothing is said about further rounds of DKLP's rule
  without noise.
- *The adversary* knows whether a hit face is in error. Physical noise acting on the qubits alone does not. This is
  what local stochastic noise allows, and Toom's rule tolerates it.
- *Practical relevance of the constants.* None. For `p = 0.05` and `ε = 0.1`, `R` is about 26 000 and `T₀` about `p^(-R²)`. In the
  simulation in `dklp_open_questions.md` the plane is full after about 190 rounds at `p = 0.05`.
- *Schedules that depend on the errors,* or that update faces with a common edge at the same time.

**On DKLP's own argument.** They write that the rule "is at least as effective as a heat bath algorithm with the equivalent
temperature". The noise here is not of the kind they have in mind, since their flip probabilities depend only on the number
of marked edges. The theorem does not contradict them. It shows that bounds on the flip probabilities alone,
if the noise may depend on the error itself, do not give a memory.

## 8. Checks

`scripts/dklp_no_threshold_check.py`: Lemma 1 on 100 random errors in `(ℤ/4)^4`; Lemma 2 and the constants of Section 4 on
2000 pairs `(p, δ)` (the largest value of bound/`δ` is 0.75); Lemma 7 on 200 random stabilizers with random planes added;
Lemma 5 after the first good round, exactly, for `R = 3`, 60 rounds and six pairs `(p, J)`. `scripts/dklp_ising_bound_check.py`:
Lemmas 3 and 6 by enumeration for `R = 4`. All passed. They test the formulas for small cases and replace no step.
