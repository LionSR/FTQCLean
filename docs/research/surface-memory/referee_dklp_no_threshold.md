# Referee report: `dklp_no_threshold.md`

**Paper refereed.** `docs/research/surface-memory/dklp_no_threshold.md`, as on `claude/eager-pasteur-1slsni` on 2026-12-25, with
`scripts/dklp_no_threshold_check.py`. **Report only, on paper. Nothing here is in Lean.**

**Verdict.** The theorem and every lemma are correct as stated. I found no gap. I suggest three changes in wording (§3
below). The result is a rigorous no-threshold statement for DKLP's isotropic rule, against noise that is local
stochastic but depends on the error state, with minimum-weight decoding at the end. It says nothing about noise that is
independent of the error state, and the note says so.

## 1. The rule is DKLP's

DKLP, quant-ph/0110143v1, Section X.2. The rule is applied to "a set of nonoverlapping plaquettes (with no link shared by
two plaquettes in the set)". Three or four occupied links: "we always flip". Zero or one: "we never flip". "And if
two links are occupied, we flip the plaquette with probability 1/2." In the next time step another nonoverlapping set
is chosen. The note's rule is exactly this.

The note's schedule assumption (S) asks for more than DKLP do: every face exactly once per round, with a schedule fixed
in advance. DKLP fix no schedule. The note states (S) as an assumption, so this is a restriction, not an error.

DKLP's own comparison (Section X.3) is "at least as effective as a heat bath algorithm with the equivalent
temperature". It uses flip-failure probabilities q₀, q₁, q₃, q₄ indexed by the number of occupied links. Under the
note's noise, the probability that a face flips is not a function of that number alone. For example, with one marked
edge it is p if the face is not in error and 0 if it is. So the theorem does not contradict DKLP's argument, as the
note says in §7. It does show that their argument tacitly needs noise that does not depend on the error.

## 2. The lemmas, one by one

- **Noise is local stochastic.** The faults are a subset of the hits. The hits are independent of the coins and of
  each other, so P(faults ⊇ A | coins) ≤ p^|A|. The library's notion (`IsLocalStochastic μ p`, a law μ on fault sets
  with μ(S ⊆ Φ) ≤ p^#S, as used in `SweepRule.Dim.threshold_both`) asks only for this. In the library the rule is
  deterministic and the state is a function of Φ. So a fault set that depends on the state is allowed:
  Φ = hits ∩ {face not in error} is a function of the hits. ✓
- **Lemma 1.** (a) A face of directions x,z has two x-edges, at z and z+1, and at most one of them lies in Π. Faces with
  directions z,w, or with directions x,y outside Π, have no edge in Π. (b) An edge of Π lies in exactly two faces of
  Π. So a face has n marked edges if it is not in error, and 4−n if it is. ✓ The resulting probabilities
  q = (p, p, (1+p)/2, 1, 1) are correct in both cases, the coin included:
  - n = 2 and not in error: the face flips with probability 1/2; otherwise a hit puts an error with probability p.
  - n = 2 and in error: the face flips out with probability 1/2, and a hit puts the error back.
  - n ≤ 1 and in error: the face always flips out, and a hit restores the error with probability p.

  Faces in one class share no edge, so they are not neighbours in Π. Given the past their updates are independent, and
  the coupling (1) has the right law.
- **Lemma 2 (domination).** r(2) = 1/(1+e^{−2h}) = (1+p)/2 exactly, from e^{2h} = (1+p)/(1−p). r(1) ≤ p ⇔
  4J ≥ 2h + log((1−p)/p) = log(1+1/p). Monotonicity needs only J > 0. So r ≤ q for every J with
  4J ≥ log(1+1/p). Equality at n = 2 is allowed.
- **Lemma 4 (comparison).** It uses ζ ≡ 0 outside B, so m ≤ n. The faces of a class are updated together, but no two
  of them are neighbours, so each sees the values from before the step. ✓
- **Lemma 3 (invariance with zero boundary).** A boundary face has 4 bonds, counting the bonds to the outside 0. The
  log-odds 2h − 2J((4−m) − m) are right, with m counting neighbours inside the box only. Each update is Glauber for π,
  and the faces of a class are not neighbours. The bond count 2R(R−1) + 4R = 2R(R+1) is right. For R = L the seam
  convention keeps m ≤ n. ✓
- **Lemma 5 (stopping time).** {τ = s} is measurable with respect to the U of rounds ≤ s. The U of later rounds, and the
  independent sample ζ′, are independent of it. After a good round η ≡ 1 on B, because q(n) ≥ p for every n. Then
  ζ′ ≤ ζ ≤ η holds pathwise up to round T, and ζ′_T ~ π by Lemma 3, also for s = T. So the bound holds for **each
  fixed** T. No mixing or uniformity in T is used, and none is needed for the theorem as stated (see §3, item 1). ✓
- **Lemma 6 (counting).** The steps are:
  - Jensen gives h E_π M ≥ log Z(h) − log Z(0).
  - The full box gives Z(h) ≥ e^{hR² − 8JR}.
  - ζ ↦ S, its set of unequal bonds, is injective, because every face is joined to the outside, where the value is 0.
    So Z(0) ≤ (1+e^{−2J})^{2R(R+1)}.
  - Finally, M = R² − 2·#zeros. ✓
- **Constants.** e^{4J} = 16/(pδ)² ≥ 1+1/p, and R ≥ 8J/(pδ). With h ≥ p, the two terms are each at most δ/2. In §5,
  δ = ε/4 reproduces the R of the theorem, and exp(−T₀ p^{R²}) = ε/4. Each face lies in R² translates, so
  E N ≤ 2δL² = εL²/2. Markov's inequality gives P(N ≥ L²/2) ≤ ε. ✓
- **Lemma 7 and (ii).** I redid the edge count for both directions.
  - (a) The y,z- and y,w-faces contain two edges of the set. The x,y-faces at x and at x−1 contain one each.
  - (b) A 3-cube has 0 or 2 x,y-faces at one (x,y).
  - For (ii): Π is a cycle, so |F| ≤ N. There are at most N + |F| ≤ 2N < L² bad positions. At a good position
    c = 1, because E ⊆ Π.

  This holds for every minimum-weight F, not only those inside Π. ✓
- **Script.** It reruns here with the same output: "a ok", largest bound/δ = 0.7501, "d ok", "f ok".

## 3. Requested changes (wording only)

1. **Quantifier on T.** "For … all T ≥ T₀, with probability at least 1 − ε" should read "for every T ≥ T₀,
   P(…) ≥ 1 − ε". The proof gives the bound for each T separately, not for all T at once.
2. **"Covered by the theorem for Toom's rule"** (§1). The noise *class* is covered: the fault set is a function of the
   hits, with P(S ⊆ Φ) ≤ p^#S. But the Lean model has a different round structure: noise and measurement at the start
   of a round, then one application of a deterministic rule. Here a hit comes right after each face's update, between
   the steps of a round. Write "the same class of noise, in the round structure of the Lean model", or say how one
   round of (S) is read in that model.
3. **DKLP's schedule.** Say in §1 that DKLP choose "another nonoverlapping set" each time step and fix no schedule, so
   (S) is an extra assumption. It is harmless for any schedule that updates every face at least once per round, if the
   good round is defined by the last update of each face in the round.

## 4. Not checked

- The papers of 1980 and 1990 quoted in §7. The proof does not use them.
- The Gács quote, and the note's literature search for novelty.
- `scripts/dklp_ising_bound_check.py` was not run.
