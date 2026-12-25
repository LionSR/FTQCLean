# Old open problems near local decoders: a short survey

Date: 2026-12-25. The status of each problem was checked in the papers named below, read as PDF,
unless it says otherwise. The search was short; "open" means that we found no solution.

## Ranking

| Problem | Stated | Tractability | Impact |
|---|---|---|---|
| 1. Two-state, two-neighbour automata with noise forget | Toom et al. 1990 | medium | high in its field |
| 2. Memory of invariant local decoders: lower bound | not stated as a problem in what we read | low | high |
| 3. Noisy majority and GKL rules in one dimension | 1978, 1987 | low to medium | high |
| 4. Noisy surjective automata forget | 2019 | medium for subclasses | medium |
| 5. Self-correction of the 3D Bacon–Shor model | Bacon 2005 | low | very high |

## 1. Positive rates for the simplest automata (recommended)

A site has a state in `{0,1}`. Its next state is `1` with probability `p_{ab}`, where `a`, `b` are the
states of the site and of its right neighbour, independently for all sites. If all four numbers are
strictly between `0` and `1`, does the automaton forget its initial state?

* Gács' counterexample in one dimension needs very many states. For two states and two neighbours
  the question is open: Casse, arXiv:2212.02176 (2022), says that it is open for about 10 % of the
  parameters.
* Toom et al. (1990) conjectured the answer yes for `p_{01} = p_{10}`; this is quoted from
  Gluchowski and Menz, arXiv:2312.06935, since we have not seen the original.
* In continuous time the case `p_{01} = p_{10}` is proved in arXiv:2312.06935. The general case is
  reduced to noisy East models in arXiv:2508.08459 and arXiv:2611.17861 (November 2026). These
  authors are active, so the continuous case is not a good target. Their results do not state the
  case of discrete time.

*Numerical experiment (not a proof).* Use a dual process with the function `1` at state `0` and `y`
at state `1`, `-1 ≤ y ≤ 0`, or with the states exchanged. If the absolute values of the four
coefficients of the update sum to less than `1`, the automaton forgets exponentially fast. This is a
criterion in the manner of Leontovitch and Vaserstein, not a new method. Together with the criterion
`y = -1` without the constant term, and monotone rules up to exchanging the states, it leaves
`486` of `13824` grid points for `p_{01} = p_{10}`. We assumed that Gray's theorem holds for the
monotone rules after the exchange; this has to be checked. For random parameters without this
restriction about 6 % are left. The grid points that are left and that we looked at have, up to
symmetry, `p_{11} ≈ 0`, `p_{01} ≈ 1` and `p_{00}` in between.

*Difficulty.* In this slab two copies with the usual coupling do not meet for small `p_{00}`: with
noise `0.02` and `p_{00} = 0.2` the fraction of different sites stays near `0.43` for `3000` steps on
a ring of `20000` sites. So a finite check of coupled blocks cannot work with this coupling there,
and a dual over several steps, or a discrete form of the patch method of arXiv:2611.17861, is needed.
We do not have such a proof.

## 2. Memory of local decoders

Constant memory for the toric code is reached without translation invariance, and
`poly(log log L)` with it (Selub, Bhardwaj and Lake, arXiv:2609.11457). Among their open questions
are decoders without a global clock and with faulty classical processors. We found no lower bound.
For rules without memory (a function of the syndrome near the site) a no-go theorem looks possible:
without noise two far defects of the same kind move in the same way and never meet. It would be a
clean statement, but not the answer to a named old question.

## 3. Majority and GKL rules

Gray outlined a proof that the noisy nearest-neighbour majority rule in one dimension forgets, for
small symmetric noise; larger neighbourhoods and the symmetric majority rule in two dimensions are
open (Marcovici, Sablik and Taati, arXiv:1712.05500, Problem 7). For the GKL rule (1978) with
symmetric noise the question was open in 2012 (thesis arXiv:1312.3612); biased noise was solved by
Park. We found no later proof.

## 4. Surjective automata

"Is every perturbation of a surjective CA with a positive permutation noise ergodic?" (Problem 6 of
arXiv:1712.05500, published 2019). It is less than ten years old. `additive_fails` in this library
is a related statement for finite systems.

## 5. Three-dimensional Bacon–Shor model

Bacon, quant-ph/0506023, asks whether the model is self-correcting and suggests Monte Carlo
simulations. We found no proof in either direction. The Hamiltonian has terms that do not commute,
and we have no approach.

## Not suitable

* Toric codes in four dimensions with local rules: largely done (arXiv:1609.00510, 1809.10145).
* Undecidability of forgetting at a fixed noise rate: claimed in 2026 with Lean proofs by Douglas
  and Mghirbi (preprint, not peer reviewed; we read only its summary).

Not checked: Harrington's thesis (the server was not reachable from here), and the open questions of
Brown et al., arXiv:1411.6643, beyond a search for the word "open".
