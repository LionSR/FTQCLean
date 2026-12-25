# Toom's rule for the four-dimensional toric code in continuous time

Date: 2026-12-25. A proof on paper, one author, **no second reader, not in Lean**. The trace rules of Section 4 were tested by simulation.

## 1. The question

F. Pastawski, L. Clemente and J. I. Cirac, arXiv:1010.2901, wrote down a local master equation for the 4D toric code, with "a Toom like rule introduced by Ahn", and found numerically a critical rate of the noise. N. Drechsler, Y. Oreg and D. Aharonov, arXiv:2610.05589, Section 1.4.1: "Proving memory in the asynchronous setting for this model is an open problem".

## 2. Earlier work, and why it does not settle the question

* **L. Gray (1999), "Toom's stability theorem in continuous time".** *Not read; no copy is accessible from here.* According to Swart, Szabó and Toninelli (arXiv:2202.10999, Section 1), Gray "proved a stability theorem for monotone interacting particle systems", and "has given convincing arguments that show that the addition of the identity map can make eroders unstable and conversely, make non-eroders stable" (Examples 18.3.5 and 18.3.6). According to P. Gács (arXiv:2306.13226, Section 5) he "gave a sufficient condition, and proved […] that transition rates corresponding to the Toom rule with a small noise in continuous time are non-ergodic".
  We do not know the exact form of the condition. The theorem is for monotone systems; the rule here acts on closed loops of edges and flips faces. It is not monotone as a system of syndromes, since two loops can cancel.
* **Swart, Szabó, Toninelli, arXiv:2202.10999.** Theorem 9: a monotone automaton with random local maps `φ_1, …, φ_m` is stable if there are linear functions `L_s` with sum 0 such that `∑_s inf_k ε_{φ_k}(L_s) > 0`, with the edge speeds `ε`. The authors say that this "excludes many interesting cases such as cellular automata that apply the identity map with a positive probability". So it does not give continuous time. For the identity all speeds are 0.
* **The same authors, arXiv:2501.09660,** treat random contours, among them cooperative branching with the identity map. They work with monotone maps, and say that in continuous time stability of this example is due to Gray. No loops, no codes. We read only the introduction. See Section 9 for a conjecture there.
* **arXiv:2601.20818** (two dimensions) has a concatenated code; the continuous-time part is by its own words "an outline". The 4D toric code is mentioned only as a known thermal memory. **arXiv:2610.38847** (sweep rule) "still relies on a synchronous constant-depth correction cycle". Neither treats the question.

*What is special here.* The examples of Gray show that erosion in discrete time is not enough. In the condition of Theorem 9 the danger is a function `L_s` that gets worse when only some sites act. Here four of the five functions, the coordinates, **never get worse, for any order and any subset of the updates**. Only the fifth, the height, has to improve, and it does so with a positive speed for random clocks.

## 3. The model and the theorem

Let `d ≥ 3`, `(ℤ/L)^d`, qubits on 2-faces, checks on edges. The face `(v; i, j)` has the corner `v` with the smallest coordinates; its *forward* edges are `(v, i)` and `(v, j)`. An edge is marked if it is in the boundary of the errors.

*Small steps.* Let `0 < q ≤ 1/2`. In every step every face is active independently with probability `q`. All active faces with both forward edges marked are flipped at once. Then there are new errors, independent of the activity and local stochastic with the rate `p`. (Errors that depend on the activity are not covered.)

*Failure at a time.* A decoder gets the exact syndrome at this time. It fails if the errors plus its correction are not a boundary of 3-cells.

**Theorem.** There are constants `p₀, c, C > 0` and `L₀` that depend only on `d`, **not on `q`**, such that for `p ≤ p₀ q`, `L ≥ L₀` and every `T ≥ 1` some decoder fails after `T/q` steps with probability at most `C T L^d e^(-cL)`.

**Corollary (master equation).** Let every face have a Poisson clock of rate 1 for the correction, and let errors occur on each qubit at the rate `γ ≤ p₀`. The same bound holds at the time `T`. *Proof.* For fixed `L` this is a Markov chain on a finite set, and the chain of small steps with `q = δ`, `p = γ δ` converges to it as `δ → 0`. The bound does not depend on `δ`. ∎

**Corollary (4D toric code).** For `d = 4` let the generator have the jumps `X_f` or `Z_f` at a small rate on every face, and for every face and each sector the jump "flip `f` if both forward checks are violated", on the dual lattice for the second sector. It is local and depends neither on time nor on the place. The logical state is recovered after a time `T` up to an error of `C T L^4 e^(-cL)`.
*Proof.* Start with a code state. The syndrome is a function of the Pauli error, so the state is a mixture `∑ P(E) E ρ E†`, where `E` follows the two classical chains. Each sector fails with at most this probability, also if the errors of the two sectors are correlated. ∎

## 4. Going back in time

Fix a block of `N` steps, `Δ = q N`. Work on `ℤ^d`, with everything lifted periodically. Suppose first that there are no errors near. "The state at `t`" is the state after the step `t`. Let `h(x) = ∑ x_i`. A vertex is marked if it is an end of a marked edge. The number of marked edges at a vertex is always even.

**Lemma A (what makes a mark).** If `y` is marked at `t` and not at `t - 1`, then `y = v + e_i + e_j` for a face `(v; i, j)` that is active in the step `t`, and `v, v + e_i, v + e_j` are marked at `t - 1`.
*Proof.* Some flipped face contains an edge at `y`. Its two forward edges are marked at `t - 1`, and their ends are the other three corners. ∎

**Staying trace** for a coordinate `k`, or for the height. From `(y, t)` go back while `y` is marked. At the step where it became marked, go to `v + e_i` or `v + e_j`. For the coordinate `k` choose the one with the same `k`-th coordinate as `y`; at least one of the two has it. For the height take any.
So at the start of the block there is a marked vertex whose `k`-th coordinate (or height) is **not worse, always**. Each move lowers `h` by 1 and needs an active face at `y - e_i - e_j`. These faces are different for different moves.

**Descending trace.** From a marked `(x, t)`: let `t' ≤ t` be the largest time such that `t' = 0`, or (a) at `t'` an edge `(x - e_k, k)` is marked, or (b) in the step `t'` a face with a corner `v = x - e_k` or `v = x - e_k - e_l` is flipped that contains an edge at `x`.
In the case (a) go to `(x - e_k, t')`, in the case (b) to `(v, t' - 1)`. Both are marked, and `h` is smaller by at least 1.

**Lemma B.** Call a face *alone* in a step if it is active and no other face with the same corner is active. In the descending trace there is a pair `{i, j}` such that the face `(x; i, j)` is not alone in any of the steps `t' + 1, …, t`.
*Proof.* After `t'` no backward edge at `x` is marked, and only faces with the corner `x` change edges at `x`. They act only on marked forward edges, so the set of marked edges at `x` does not grow. At `t` it is not empty and even, so it contains two edges `i, j`, and these were marked all the time. If `(x; i, j)` were alone in a step, both would be unmarked after this step. ∎

**Lemma C (gain).** Put `D = d(d-1)/2`, `K = D (d + D)`, `q' = q 2^(-D)`. The probability that the descending trace of a given `(x, N)` can reach the time `0` with less than `g` moves is at most `g (2K)^g e^(-q' N/4)`, up to a constant factor.
*Proof.* A face is alone with probability at least `q (1-q)^(D-1) ≥ q'`. Fix the moves (at most `d + D` choices each) and the pairs (`D` choices each). Going back from the time `N`, every stretch ends at the latest at the last step before it in which its face is alone. This time is monotone in the starting time. So the number of steps up to `0` is at most a sum of `g` waiting times.
The corners have different heights, so these are independent geometric variables `G` with a parameter of at least `q'`. With `θ = q'/4` one has `E e^(θG) ≤ 2`, so the sum exceeds `N` with probability at most `2^g e^(-θN)`. ∎

**Lemma D (speed).** The probability that from a given vertex and *some* time in the block a staying trace makes at least `R` moves is at most `(2D)^R (e q N / R)^R`.
*Proof.* There are at most `(2D)^R` sequences of moves, `C(N, R)` choices of the steps, and the `R` faces are different, so each choice has the probability `q^R`. ∎

**The excuses.** Let `g = ⌊c₁ Δ⌋` and `R = ⌈C₁ Δ⌉`. For the height use the descending trace until it has made `g` moves, and then the staying trace. If neither a slow nor a fast trace exists, one gets at the start of the block

* for each coordinate `k` a marked `y` with `y_k ≥ x_k`;
* a marked `y` with `h(y) ≤ h(x) - g`;

all at a distance of at most `g + R` from `x`. For `c₁` small and `C₁` large, depending on `d` only, the exceptions have a probability of at most `e^(-c₂ Δ)`: the second phase starts at one of at most `(d + D)^g` vertices, and Lemma D covers all starting times. The active faces used in the two phases need not be independent; a union bound is enough.

## 5. Blocks in space

Put `s = ⌊g / (2d)⌋` and divide `ℤ^d` into cubes `c` of side `s`, with coordinates `c_i = ⌊x_i / s⌋`. Choose `L` as a multiple of `s`; otherwise use sides between `s` and `2s` (not written out).

*Bad.* A cube is bad in a block if a vertex at a distance of at most `K₁ s` has a slow or a fast trace in this block, or if there is an error at this distance in this block. Here `K₁` depends only on `d`, since `(g + R)/s` is bounded by a constant of `d`.

*The system.* `occ n` is the set of cubes with a vertex that is marked at the end of the block `n`, together with the bad cubes of the block; the bad cubes are the noise points. A cube in `occ (n+1)` that is not bad has a marked vertex `x`. Its excuses are the cubes of the `y` above. In the coordinates of the cubes:

* `⌊y_k/s⌋ ≥ ⌊x_k/s⌋`: no loss;
* `∑ ⌊y_k/s⌋ ≤ (h(x) - g)/s < ∑ (⌊x_k/s⌋ + 1) - 2d`, so the height improves by at least `d ≥ 1`;
* all displacements are at most `K₁`.

**The gain and the displacements in units of the cubes do not depend on `Δ`.** This is why the argument works. With a gain of 1 in units of the lattice it would fail.

*Probability of bad cubes.* Let `r` cubes in space-time be given. For the clocks: among them there are at least `r/C₂` whose neighbourhoods are disjoint or in different blocks, and these events are independent. So all are bad because of the clocks with probability at most `η₁^(r/C₂)`, `η₁ ≤ C₃ Δ^d e^(-c₂Δ)`.
For the errors: at most `C₃ Δ^d N` places for each cube, and each error serves at most `C₂` of the cubes. So the probability is at most `(C₃ Δ^d N p)^(r/C₂)`, up to a factor `C^r`, and `N p ≤ Δ p₀`. Errors and clocks are independent. Summing over the `2^r` ways to choose the reason, the bad cubes are local stochastic with a rate

`η ≤ C₄ (Δ^d e^(-c₂ Δ))^(1/C₂) + C₄ (Δ^(d+1) p₀)^(1/C₂)`.

First choose `Δ` large, then `p₀` small, and `η` is as small as we like. All `C_i` depend only on `d`. If `N = Δ/q` is not an integer, round it up. ∎ (for this section)

## 6. The rest of the proof

From here on the proof is that of Statement 34 (`SweepRule.Dim.threshold`), for the system of cubes.

1. *Explanations.* `System.reg_cluster` and `System.exists_cover_path` need only: functions with sum 0, excuses that improve the sum by at least 1, and links of bounded size. So every connected set of cubes in `occ n ∪ occ (n+1)` with the size `S` has a closed walk with `ν` different bad cubes and `length + β S ≤ α (ν - 1)`, with constants of `d`.
2. *Counting.* The number of steps from a cube is a constant of `d`. So for `η` small, except with probability `C T L^d e^(-cL)`, there is no walk of `m = c₃ L/s` steps with `m/(2α)` bad cubes. Then all connected sets have a size below `L/(32 s)`.
3. *The logical class.* Let `X` be the sum of all flips and errors in one block. If a face is flipped at some time in the block, its corner is marked then, and its staying trace leads to a marked vertex at the start of the block. So the face is at a distance of at most `K₁` cubes from `occ n`, or its own cube is bad. Take components of `occ n ∪ occ (n+1)` for a distance of `4K₁ + 4` cubes, which changes only constants in 1 and 2, and give each face of `X` to the component next to it.
   Two faces with a common edge belong to the same component. So the part `X_Q` has the boundary `(σ_n + σ_{n+1})` on `Q`. As in Statement 34 one closes the syndrome of every component inside a small box, and the class of the errors plus these closings does not change from block to block.
4. *The decoder* closes the syndrome of every component of the marked vertices inside a box of side below `L/4`. All such closings are equivalent up to boundaries. Components of the marked vertices alone are subsets of the components in 3, so this closing agrees with the one in 3 up to a boundary. ∎

*Without a decoder.* If the noise stops, the clocks still make rare slow traces. A clean time of order `L` removes all loops except with an exponentially small probability. We do not need this and did not write it out.

## 7. Test of Section 4

`docs/research/scripts/sweep_boundaries/async_trace.py`: the real rule in continuous time, `d = 3` and `4`, random errors of density 0.3 in a box. In about 270000 flips the rules of both traces were never violated (Lemma A, and the marks in the descending trace). The probability per vertex that it is marked after the time `Δ` with a gain below `g`:

| `d`, box | `Δ` | `g = 1` | `g = 2` | `g = 3` | `g = 4` | largest number of moves of a staying trace |
|---|---|---|---|---|---|---|
| 3, 14 | 2 | 0.0095 | 0.042 | 0.094 | 0.151 | 4 |
| | 4 | 0.0012 | 0.0080 | 0.025 | 0.052 | 7 |
| | 6 | 0.0001 | 0.0010 | 0.0049 | 0.014 | 8 |
| | 8 | 0 | 0.0003 | 0.0018 | 0.0052 | 12 |
| | 10 | 0 | 0.00004 | 0.0002 | 0.0010 | 12 |
| 4, 7 | 2 | 0.0079 | 0.034 | 0.075 | 0.123 | 4 |
| | 4 | 0.0008 | 0.0061 | 0.020 | 0.043 | 6 |
| | 6 | 0 | 0.0006 | 0.0042 | 0.012 | 7 |
| | 8 | 0 | 0.00005 | 0.0004 | 0.0023 | 8 |

For fixed `g` this decreases exponentially, as Lemma C says. (Vertices of one run are correlated, and in a finite box some loops have vanished, so the numbers are only an illustration. A first version of the script had no clocks at the upper sides of the box, and marks there stayed for ever; this was an error of the script.)
The script has no noise and does not test Sections 5 and 6.

## 8. What is not proved

* The isotropic rule of Dennis, Kitaev, Landahl and Preskill.
* Noise that depends on the clocks, coherent noise, and small changes of the correction rates or jumps. Faulty syndrome readings in the jumps are not covered; a jump at a wrong place at a small rate is an error on one face, so if it is independent of the clocks it is inside the theorem.
* Preparation of the code state and a local readout.
* Reasonable constants. They will be extremely small, against `0.004` in the simulation of arXiv:1010.2901.
* The decoder of arXiv:1010.2901. The jumps are the same: their Appendix D flips a qubit "if both its neighboring lower side Z edge stabilizers are not satisfied", and in the other sector if both lower cube stabilizers are not satisfied, each face on its own. (For the cubes the orientation has to be compared; both orientations are covered by a reflection.) But they read the memory with one sweep of the same rule through the lattice, in a fixed order, and we use the decoder of Section 6.

## 9. A classical by-product (sketch)

J. M. Swart, R. Szabó and C. Toninelli, arXiv:2501.09660, Section 1.5: the automaton on `ℤ²` that applies `x(0) ∨ (x(0,1) ∧ x(1,0))` with probability `r` and the identity otherwise, with noise of rate `p`. "It is natural to conjecture that [it] is stable for all r > 0 and that p_c(r) ∼ c r as r → 0 for some c > 0. Our methods allow us to confirm the first conjecture, but we stop short of proving the second one"; their Theorem 5 needs `p ≤ c r²`.

The argument of Sections 4 and 5 should give **`p_c(r) ≥ c r`**, so the lower half of the second conjecture. Follow the zeros back in time. Without noise a zero was always there before, so the functions `-x_1` and `-x_2` have no loss, and a trace that stays never moves. Whenever the first map acts at `x`, one of `x + (1,0)`, `x + (0,1)` was zero, and `x_1 + x_2` improves by 1.
The waiting times are geometric with the parameter `r`. So blocks of `Δ/r` steps and cubes of side `c Δ` give constants without `r`. We have not written this out, and we do not know if it is new, since Gray's paper was not read.

## 10. Weak points for a referee

1. Lemma B when several faces act in one step, and case (b) of the descending trace.
2. Lemma C: the stretches are chosen after the fact. The proof uses the latest possible ends and different faces.
3. Section 5, the step from vertices to cubes, and the count of bad cubes.
4. Section 6, step 3, for faces that are flipped in the middle of a block.

## 11. Estimate for Lean

| Part | Lines |
|---|---|
| Model with activity, Lemmas A and B, traces | 400 |
| Lemmas C and D: waiting times and chains | 400–600 |
| Cubes, system, probability of bad cubes | 400–500 |
| Walks and counting for the new graph | 200 (reuse) |
| Logical class with blocks | 300–400 |
| Second sector, final theorem for small steps | 150 |

About 1900 to 2300 lines for the theorem with small steps, uniform in `q`. The limit `δ → 0` and the statement about the master equation are extra, perhaps 300 to 500 lines.

## Note on access

The repository `Apsiape/toom-eroders-correlated-writes`, which a search result connects with a "4D autonomous Toom memory", was not read, since it is outside the access of this session. By mistake the first 300 characters of its README were fetched; they contain title and authors, and nothing from it is used here.
