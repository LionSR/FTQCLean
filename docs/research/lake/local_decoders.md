# Local decoders: optimal time, and the exponent of the distance

Status lines at the end say what is proved in Lean.

## What is known

| Source | Failure | Time | Remark |
| --- | --- | --- | --- |
| Lake, arXiv:2506.03266, Thm. "threshold scaling and expected decoding time" | `(p/p_c)^Ω(L^β)`, `β > log_13 2 ≈ 0.27` | mean `O((log L)^η)`, `η < log_2 13 ≈ 3.7` | offline, `2D log₂ L` bits per site, any `p`-bounded noise |
| same, Prop. "Gerrymandering" | `≥ exp(-O(L^{log_6 5}))` for some `p`-bounded noise | `Ω((log L)^{1.11})` for some `p`-bounded noise | so *that* decoder cannot have `β = η = 1` |
| same, Prop. in the same section | | `Ω((log L)^{1/D})` for i.i.d. noise, any local automaton | "we conjecture that log(L) is the best one can do for i.i.d noise with a local decoder" |
| Lake, arXiv:2510.08056; Balasubramanian–Davydova–Lake, arXiv:2412.19803; Selub–Bhardwaj–Lake, arXiv:2609.11457 | `(p/p_c)^Ω(L^β)`, `β` unspecified | | noisy measurements, real time |
| Yoshida–Lake–Yamasaki, arXiv:2602.20238 | `(p/p_th)^Ω(d^{η/log log d})` | | union-find, not local |
| Paletta, arXiv:2603.02328 | numerical: effective distance close to `(d+1)/2` for `d ≲ 30`, pseudothreshold about `0.68 %` | constant update time, real time | no theorem; one uniform rule on the 2D toric code; see Statement 12 |
| Chan–Benjamin, arXiv:2305.18534 (Actis) | none proved | `O(d³)` worst case, mean by simulation | strictly local union-find, same parity scheme as below |

## Statement 1 (lower bound; Lake's conjecture)

A decoder is `T`-local if its correction on an edge depends only on the syndrome within
`∞`-distance `T` of the edge. This allows unbounded memory and computation. The decoder is not
assumed translation invariant. A correction is *valid* if it has the measured syndrome. Let
`λ = p/(1-p) ≤ 1`.

**Theorem.** On the `D`-dimensional torus of size `L ≥ (4T+6) K`, under i.i.d. noise,
`P(valid) ≤ (1 + λ^(2T+3))^(-K^D)`.

*Proof.* Place `m = K^D` straight chains `c_i` of `2T+3` edges from `a_i` to `b_i`, in cells of side
`4T+6`. For an error `z` and `S ⊆ [m]` let `z_S = z + Σ_{i∈S} c_i`. At most one `z_S` of a coset
`{z_S}` is corrected validly. Indeed, if `z_S` and `z_S'` are, and `i ∈ S Δ S'`, let `W` be the
ball of radius `T+1` about `a_i`. The edges leaving `W` are farther than `T` from every `a_j`, `b_j`,
so the two corrections agree on them, and the sum of the corrections has even boundary in `W`.
But its boundary is `Σ_{j ∈ SΔS'} (a_j + b_j)`, which has exactly one point, `a_i`, in `W`.
The weights satisfy `w(z_S) ≥ λ^{(2T+3)|S|} w(z)`, so
`P(valid) (1+λ^{2T+3})^m ≤ Σ_{z valid} Σ_S w(z_S) ≤ 1`. ∎

Consequences: (a) `m = 1`: a decoder that runs for a fixed time `T` fails with probability at least
`λ^{2T+3}/2`; (b) every local decoder, even with a clairvoyant stopping time, needs mean time
`Ω(log L)`, in every dimension. The footnote of Lake (a matching with all edges of length
`(log L)^{1/D}` exists) is not contradicted: such a matching cannot be found locally.

## Statement 2 (upper bound: a cellular automaton with exponent 1)

One processor per check. State: a label (about `2 log₂ n` bits), a pointer to an incident edge, two
bits, one bit per incident half-edge, a clock. Each step reads the neighbours only:
`lab v := min (id(v)·n) (1 + min lab u)`; pointer to a neighbour of label one less; `y v` := own
syndrome plus the `y` of the vertices pointing to `v`; `act v := y v` at a root, else `act` of the
parent. This finds a root and a breadth-first tree in every cluster and the parity of the cluster.
Every `3R+4` steps the active vertices grow a half-edge. The output is `y` on the pointers.

* If all clusters have depth at most `R`, each phase simulates one round of the union-find growth.
* By the local primal–dual accounting (`Binary/UnionFind/Witness.lean`), depth `R` or `3R` rounds need a
  connected set of `R` edges with a constant fraction of faults: probability `n·r^R`.
* The automaton runs with a small `R` first, stores the output, then with `R = n`. Failure is
  `exp(-Ω(d))` always; the output after `O(R²)` steps is already final except with probability
  `n·r^R`. So the mean decoding time is `O(log² n)`.

The automaton is a simplified Actis; the architecture is not new. New: the proofs, that is,
exponent `β = 1` for **every** local stochastic noise and `η ≤ 2`, both explicit, with labels of the same
size `O(log L)` bits. The model is weaker than Lake's in one respect: his definition of "local"
asks for a bounded number of automaton steps per feedback operation, and here feedback comes after
`O(log L)` steps.

## Statement 3 (the gap closed in the window model)

For the model of Statement 1 (unbounded memory) the optimal mean time is `Θ(log L)`. Decode the
window of radius `6R` with `3R` rounds of union-find growth, `R = 3D (log₂ L + 1)`.

* Call moves inside a cluster of the final erasure free, and every other edge a *hop*. By induction
  on `n`, the state after `n` rounds at `x` depends on the syndrome within `n` hops of `x`.
* If `y` is within `n` hops but at distance `ℓ ≥ 2n`, a path with the fewest hops enters every final
  cluster once. The local primal–dual count, done for every final cluster separately, gives a
  connected set of `ℓ` edges with at least `ℓ/10` faults.
* So the windows suffice except with probability `L^D r^R`. The naive bound for the radius,
  rounds times cluster size, would give only `log² L`.

## Statement 4 (a memory in real time, with measurement errors)

Phenomenological local stochastic noise on `(ℤ/L)^D` for `T + 1` rounds; `N = (T+1) L^D`.

* *Pipelining.* On the space-time graph the vertex `(x, s)` carries out step `n` of the automaton in the
  round `s + 2n`. Then its neighbours, also the one in the later layer `s + 1`, have finished step
  `n - 1`. So a site needs three registers per step, receives one outcome per round and makes one
  update of each step per round. The output is exactly that of the automaton on the whole space-time
  graph, with latency `2A`, `A = (3R+5)(3R+1)`. No windows have to be glued.
* Failure is at most `N (r^L + r^(R+1))` for every local stochastic noise of rate `p ≤ q^6`,
  `r = 8 e (D+1) q ≤ 1/2`, with `3 (A+1) (8D + 13 + 2 log₂ N) + 1` bits per site.
* `R = ⌈log₂ N⌉ + k` gives `N 2^(-L) + 2^(-k)`; `R = L` gives `N exp(-Ω(L))` with latency `O(L²)`.
* In the window model latency `6R` and radius `6R` suffice (rate `p ≤ q^10`).

A parameter `R = O(log N)` does **not** give `exp(-Ω(L))` here: the bound has the term `N r^(R+1)`.
Lake (arXiv:2510.08056) and Selub–Bhardwaj–Lake (arXiv:2609.11457) have `exp(-c L^β)`, `β > 0`
unspecified, with polylogarithmic and smaller memory. Whether exactly `exp(-Ω(L))` is possible
with polylogarithmic memory is open; Statement 11 has every exponent `β < 1`.

## Statement 5 (reaction time of logical measurements)

A block is read out qubit by qubit: `b = c + z`, `c` a uniformly random cycle, the logical outcome is
the winding number of `c`, and `z` are independent errors of rate `p`; `D ≥ 2`.

* *Communication.* If the announcement depends on a ball of radius `t`, `2t + 2 ≤ L`, it is wrong with
  probability exactly `1/2`, also without noise: a straight loop avoids the ball.
* *Decoding.* Let parities be free: the announcement is any sum modulo 2 of functions of balls of
  radius `t`. For `t ≤ c log L` it is wrong with probability at least `(1 - exp(-√L))/2`. Proof: take
  `K ~ L/t` parallel rings and average over their logical bits. On one ring a sum `F` of local
  functions that is right for `y` and for `y + 1` changes under the flip of all bits, so (by
  inclusion–exclusion) under the flip of one or two neighbouring blocks. Hence the error on one ring
  is at least `η = (λ/2)^(8w)/4`, `w = 2t+1`, *independently of the length of the ring*. Rings are
  independent given the other bits, so the correlation is at most `(1-η)^K`.
* *Upper bound.* For `n` adaptive logical measurements windows of radius `6R` give all outcomes right
  except with probability `n (T+1) L^D (r^L + r^(R+1))`. This is a union bound over Statement 4.

So with free parities the reaction time is `Θ(log L)`, also for `n` polynomial in `L` and error
`1/poly(L)`, set by decoding (`reaction_time_theta` states both sides in one theorem); with nearest-neighbour signals it is at least `(L-2)/2`, set by communication.

## Statement 6 (latency and failure probability)

For every machine with nearest-neighbour signals, whatever its memory, whose corrections are complete
`ℓ` rounds after the last measurement: failure at least `λ^(2ℓ+3)/2`. With Statement 4 the failure
probability for latency `ℓ` is `exp(-Θ(min(ℓ, L)))` up to the factor `N`, for small `p`. So
`exp(-Ω(L))` with polylogarithmic latency is impossible. For the memory see Statement 8.

## Statement 7 (mean time `O(log L · log log L)` with `O(log L)` bits)

The automaton of Statement 2 finds the parities of all clusters after every round of growth. With
*doubling growth* the parities are found only at the beginning of the stages `j = 0, 1, …`, and the
stage `j` has `2^j` rounds of growth, in which a cluster grows as long as it contains a cluster that
was odd at the beginning of the stage.

* Clusters may be even and still grow, up to the end of the stage. Accounting: let `k_j` be the
  number of odd clusters (inside a connected set) at the start of the stage `j`, and `u_j` the number
  of them that take part in no merger. Then `3 k_{j+1} ≤ k_j + 2 u_j` and `Σ 2^j u_j ≤ 2 #faults`, so
  `Σ 2^j k_j ≤ 14 #faults`. The growth paths have total length at most a constant times `#faults`.
* So failure is still `exp(-Ω(d))` for every local stochastic noise, and a cluster that is odd at
  the stage `j` needs at least `2^j / 14` faults. For parameter `R` there are `log₂ R + O(1)` stages.
* All rounds of a stage are done by a single wave of `R` steps, with a counter at every site: an edge
  is grown if its end has distance less than `2^j` from an odd cluster, where grown edges have length
  `0`. So a stage takes `4R + 6` steps, and the first epoch `O(R log R)`.
* Rate `p ≤ q^58` (a crude count), no open vertices, a common clock.

A related result: Yoshida–Lake–Yamasaki, arXiv:2602.20238, bound the mean *parallel* time of
union-find with nonlocal communication. Here signals travel one site per step.

Simulation (ring, `L = 4, …, 24`, all errors): the least weight of an uncorrectable error grows
linearly, `L / weight` between 2 and 3.

## Statement 8 (small memory in real time)

Phenomenological local stochastic noise of rate `p = exp(-A)`, `A ≥ 2040 (D+1)`, on `(ℤ/L)^D` with
`T + 1` rounds. `K = 40 (D+1) 3^(D+1)`.

* *One level.* A local decoder with parameter `R` reads the syndrome within distance `6R`. Call a
  vertex bad if a connected set of more than `R` edges has one tenth of its edges among the faults
  within distance `7R + 1` of the vertex. The residual error is a sum of cycles of radius `R` and of a
  vector on edges between bad vertices. Badness is decided locally, so on blocks of side
  `b = 14R + 3` the residual is again local stochastic, with rate `exp(-A R / K)`.
* So the product of the exponent of the rate and the side of the torus loses only the factor `17 K`
  per level. With `m` levels, for every `R_j ≥ K`, the failure probability is at most
  `2 (T+1) L^D exp(-A L / (20 (17K)^m))`.
* *Memory.* The level on blocks of side `B` stores `O(R_j)` bits per block, that is `O(R_j / B^D)` per
  site. With `R_j = R B^D` every level costs `31 R` bits per site, and the sides grow doubly
  exponentially. So `m` levels need `31 (m+1) R` bits per site, `R ≤ L^(1/(D+1)^m)`, with latency
  less than `7L`.
* Hence `exp(-Ω(L))` with `O(L^ε)` bits per site for every `ε > 0`, and `exp(-A L / (20 (log₂ L)^a))`
  with `O(log log L)` bits per site.

What is counted: the logarithm of the number of states of the whole decoder. The memory of a block is
shared by its sites; computation and communication in one round are not bounded, and there is a clock.
So this is a statement about the information that has to be kept, not a cellular automaton. The sides
`L` are of a special form.

Known hierarchical decoders (Harrington; Duclos-Cianci and Poulin, arXiv:1006.1362, arXiv:1304.6100;
Bravyi and Haah, arXiv:1112.3252) lose a constant factor at each of `~log L` levels, which gives
`exp(-L^β)`, `β < 1`. The difference here is that the ratio of the sides grows from level to level, so
that `O(log log L)` levels suffice.

## Statement 9 (Statement 8 with nearest-neighbour signals and memory counted at every site)

A machine with a processor on every site of `(ℤ/L)^D`: in every round it receives one outcome and reads
the states of the adjacent sites. The decoder is that of Statement 8, so the bound for the failure
probability is the same.

* *Flooding.* Every site keeps the syndrome bits of the sites `x + k`, `|k i| ≤ 2b`, for the last
  `O(D b)` rounds, each with the delay `Σ |k i|`. The new content follows from the contents of the
  neighbours. So everything a level needs from the level below is computed at one site.
* *Simulation of the blocks.* The state of a block after `k` steps is computed at its corner and
  passed on from site to site; every site holds the states of the `3^D` nearest blocks, each with a
  delay equal to the distance of the corner. A step for blocks takes `b` rounds, exactly the time a
  signal needs from one corner to the next.
* *Result.* For `L = (14R+3)^m R`, `R ≥ K`: at most `C_D (m+1) 3^(D m) R^(D+1) + 1` bits on every
  site, latency less than `(14D+11) L`, failure at most `2 (T+1) L^D exp(-A L / (20 (17K)^m))`.
* So `exp(-Ω(L))` with `O(L^(1/a))` bits on every site, for every `a`; and with `s ~ √(log L)`,
  `exp(-A L / 2^(C s))` with `2^(C s)` bits, both `L^(1 - o(1))` and `L^(o(1))`.

The memory of a block is not shared by its sites here, so the bound is weaker than the average `O(log log
L)` of Statement 8. For the cost of the update see Statement 10.

No lower bound for the memory that grows with `L` is known to us. Statement 8 excludes one that grows faster
than `log log L` for the average memory if the exponent may lose a polylogarithmic factor.

## Statement 10 (few gates for every site and round)

The machine of Statement 9 with an explicit update rule. The state of a site is given by `β` bits, and a
Boolean circuit of fan-in two computes the new bits of the site and its corrections from the
outcome, its bits and the bits of the adjacent sites.

* Flooding and relaying need no gates. Gates are needed at the corner of a block, once in `b` rounds:
  the local decoder in a window, the parity of the block, and the step of the machine for blocks.
* *Union-find in a window* with `N` vertices: path tables of length up to `N` for the grown edges give
  the clusters and their parities in every round, and at the end the roots, the distances to them,
  the forest and the subtree parities. The growth stays within distance `t` of the defects after `t`
  rounds. So the size is a polynomial in `R`.
* *Result.* At most `C(D, m) R^c` gates for every site and round, with an exponent `c` that depends on
  `D` only. So for every `a ≥ 1`: failure `2 (T+1) L^D exp(-c' A L)` with `O(L^(1/a))` bits and
  `O(L^(1/a))` gates for every site and round.

The circuits depend on the site and on the round, and no uniformity is claimed. The gates have no
errors. The exponent `c` is large.

## Statement 11 (polylogarithmic memory and gates at every site)

In the machines of Statements 9 and 10 every site relays the whole states of the nearest blocks, which
costs a factor `3^D` per level. It is enough to relay, for every direction, the message that a block
sends to its neighbour in this direction, and the corrections of the nearest blocks (`D` bits each).
The message of a site in turn contains only one of the relayed messages. So the length of a message
grows linearly with the number `m` of levels, the memory of a site quadratically, and the number of
gates linearly.

Take all parameters equal to `R = (17K)^a`, a constant, and `m ~ log L`. The loss `(17K)^m` in the
exponent is then at most `L^(1/a)`. *Result.* For every `a ≥ 1` there is `C`: at most `C (log₂ L)²` bits
on every site, at most `C log₂ L` gates for every site and round, latency less than `(14D+11) L`, and
failure at most `2 (T+1) L^D exp(-A L^(1-1/a) / 20)`.

So the exponent `β` in `exp(-c L^β)` can be any number below `1` with polylogarithmic local memory and
local computation. Lake (arXiv:2510.08056) and Selub–Bhardwaj–Lake (arXiv:2609.11457) have an
unspecified `β > 0`, for simpler and uniform machines. Here `C` grows with `a`, the circuits depend
on the site and the round, there is a common clock, and the threshold is far below practical rates.

## Statement 12 (no common clock, one rule for all sites)

Marching soldiers (Berman–Simon, STOC 1988; used for local decoders in arXiv:2510.08056 and
arXiv:2609.11457): a site makes its next round only if no neighbour is behind it, and it keeps its
last two states and its own counter. Then the state of a site after `n` of its own rounds is that
of the synchronous machine after `n` rounds, for every order of activation. If every site is
activated at least once in every `P` consecutive events, `N` rounds take at most `N P` events.

*Noise.* Between two events of the ends of an edge, the numbers of rounds of the two ends are
constant and differ by at most one. This gives stages: for every edge and round one stage with
equal numbers, one stage for each end that is ahead. The noise is local stochastic of rate
`exp(-A)` on the errors in these stages and on the wrong outcomes. An error while one end is ahead
is seen by the two ends in different rounds; it is equivalent to a data error and a measurement
error of the synchronous run. So one fault causes at most two faults of the synchronous run, and
each of these has at most `2D+3` causes. The rate becomes `(2D+3) exp(-A/2)`.

*Result.* For every `a ≥ 1` there is `C` such that for arbitrarily large `L` and `T` there is a
machine with at most `C (log₂ L)²` bits for a state, such that for every order of activation in
which all sites finish the memory fails with probability at most
`2 (T+1) L^D exp(-A L^(1-1/a) / 80)`, `A ≥ 8160 (D+1)`. All sites use the same function at all
events. The local state contains the position, the counter and two states of the machine.

*Limits.* The order of activation is fixed before the faults are drawn. Events are serial. The
counters grow with `log T`. The gate bound of Statement 11 is not claimed for the function used by
all sites. The final outcomes are correct, and there is no error on an edge after one of its ends
has made round `T`. Only the rule is the same at all sites; the initial states contain the
positions.

## Statement 13 (what invariance under translations excludes)

Let `L = 2m` be even, and let the initial states, the rule and the corrections of a machine be
invariant under translations; the rule may depend on the round, and memory, computation and latency
are unbounded. Then the machine fails for the straight chain of `m` errors in the first round with
correct outcomes. The syndrome of the chain, two defects at distance `m`, is invariant under the
translation by `m`, so the total correction is invariant, and it crosses two planes at distance `m`
equally often. If no syndrome were left, the parity of the crossings of errors and corrections
together would be the same for all planes; but the chain crosses one of two such planes once and
the other never.

So an invariant deterministic machine on an even torus cannot always reach a state without
syndrome, as the decoders of Statements 9–12 do. This is not an obstruction to a failure
probability `exp(-Ω(L))`, because the error has weight `L/2`. For smaller errors, the blocks of
Statements 9–11 break the invariance through their positions. Statement 14 has an invariant machine
with exponent `1`, but with a memory polynomial in `L`.

*Comparison with Paletta, arXiv:2603.02328.* That paper has one processor for every check of the 2D
toric code, a synchronous rule invariant under translations (signals and anti-signals in four
directions and stacks), phenomenological noise with independent errors and equal rates for data and
outcomes, and global matching after the last, perfect round. The stacks need `O(log d)` bits, and
stacks of height at most 3 suffice in the simulations up to `d ≈ 30`. The evidence is numerical:
pseudothreshold about `0.68 %` and effective distance close to `(d+1)/2`. The paper leaves open
whether the pseudothreshold is a threshold, and it does not treat asynchronous updates, which it
expects to work. Statements 11 and 12 are theorems for every local stochastic noise and every
dimension, with any exponent below `1`, `O((log L)²)` bits (Statement 11) and no global matching.
But their machines depend on positions and rounds, and their threshold is far below practical
rates. Neither result implies the other.

*Memory.* We have no lower bound on the memory of a site that grows with `L`.

## Statement 14 (a translation-invariant memory with exponent 1)

*Machine.* One initial state, one rule and one output function for all sites and all rounds. The
rule sees the outcome of the site, its state and the states of its `2D` neighbours; it does not see
a position or the number of the round (`InvariantMachine`).

*Decoder.* The growth of the union-find decoder commutes with translations; only the choice of a
correction in a grown cluster does not. Choose it once for every orbit of clusters with their
syndromes. This is consistent if no translation fixes the cluster. A cluster fixed by `g ≠ 0`
contains `v + k g` for all `k`, so it has diameter at least `L/3`, and then there is a dense
connected set of faults of that size. The correction at an edge depends on the syndrome within
distance `6R`, as in Statement 3. Every site keeps the recent changes of the outcomes around it by
relative position and age, and applies the decoder to its own window.

*Result.* Let `1 ≤ R`, `3R < L`. There is one machine such that for every number `T` of rounds and
all local stochastic noise of rate `exp(-A)`, `A ≥ 960 (D+1)`, on errors and outcomes the memory
fails with probability at most `(T+1) L^D exp(-A (R+1) / 20)`. It has `(12R+1)^D (6(D+2)R+1) + 1`
bits for every site and latency `6(D+2)R`. With `R = ⌊(L-1)/3⌋` the failure probability is at most
`(T+1) L^D exp(-A L / 60)`: exponent `β = 1`, with `O(L^(D+1))` bits.

*Comparison.* Selub–Bhardwaj–Lake (arXiv:2609.11457) have translation-invariant decoders with
`exp(-c L^β)`, `β > 0` unspecified, and much smaller memory. Here `β` is explicit and as large as
possible, but `exp(-Ω(L^b))` costs `O(L^(b(D+1)))` bits. So neither result implies the other. With
`R` of order `(log L)²` the memory is polylogarithmic and the failure probability is smaller than
every power of `1/L`, but not of the form `exp(-c L^β)`.

*Limits.* The computation in one round is not bounded, and the output function is obtained by a
choice, not by an explicit circuit. All sites update together, although no site knows the time; the
simulation of Statement 12 would add counters. The noise ends with the round `T`, and the outcomes
of the following `6(D+2)R` rounds are correct. An explicit `β > 0` with polylogarithmic memory and
full invariance is proved for `D = 1, 2` only (Statements 15 and 16).

## Statement 15 (translation invariance, polylogarithmic memory and exponent 1/6 for the repetition code)

*Setting.* `D = 1`: the repetition code on a ring of `L` sites, with wrong outcomes, for all local
stochastic noise. The machine is an `InvariantMachine` as in Statement 14: one initial state and
one rule for all sites and rounds.

*One level of width `w`.* The inputs are charges (changes of the outcomes) at arbitrary sites and
times. A site holds at most one charge with its age. A charge of age `2w` that sees no charge
within distance `w` on its left becomes a carrier. A carrier moves to the right, one site in every
round, absorbs all charges that it meets, and stops after `w` steps; if its parity is odd, it hands
one charge to the next level. A charge of age `4w + 1` is handed on where it is. Sight and carriers
have the same speed, so that a charge to the right of the leftmost one is blocked exactly until the
carrier arrives.

*Two facts.* All activity stays within `w` sites and `5w + 1` rounds of an insertion. An even
number of charges in a box of width and duration `w`, with nothing else near, disappears
completely. So a level removes the errors near isolated points, and what it does near other points
stays near them.

*All levels.* The widths are `20 · 64^k + 2`, `k = 0, …, m`. Take chunks as in Bravyi–Haah
(arXiv:1112.3252, after Gács): a chunk of level `k + 1` consists of two disjoint chunks of level
`k` with diameter at most `4 · 64^(k+1)`. Without a chunk of level `m + 1` the faults have a
hierarchy of isolated points, and all errors are corrected. A chunk of level `m + 1` has `2^(m+1)`
points, and the chunks of level `k` have probability at most `(T+1) L (2^33 p)^(2^k)`.

*Result.* For every `L ≥ 248` there is one machine with at most `(log₂ L)²` bits for every site and
latency at most `L`, such that for every number `T` of rounds and all local stochastic noise of
rate `exp(-A)`, `A ≥ 46`, the memory fails with probability at most `(T+1) L exp(-A L^(1/6) / 6)`.

*Comparison.* Lake (arXiv:2510.08056) and Selub–Bhardwaj–Lake (arXiv:2609.11457) have `β > 0`
unspecified, also for the toric code, and the second paper has fewer bits. Here
`β = 1/6 = log 2 / log 64`, the threshold and the rule are explicit, but only in one dimension. The
proof uses only the two facts above, for any rule of a level. The ratio `64` is not optimized.

*Limits.* Only `D = 1`, which protects against one type of errors. All sites update together. The
noise ends with the round `T`, and the outcomes of the following `110 · 64^m + 13 ≤ L` rounds are
correct. Corrections are added in software. No bound on the number of gates is stated in Lean,
although the rule is explicit and compares and increments counters of `O(log L)` bits on `O(log L)`
levels. The case `D = 2` is Statement 16.

## Statement 16 (the same for the toric code, with exponent 1/7)

*Setting.* One type of errors of the toric code on the torus `(ℤ/L)²`, with wrong outcomes, for all
local stochastic noise. The machine is an `InvariantMachine`: one initial state and one rule for
all sites and rounds.

*One level of width `w`.* It has two halves. In the first half a charge of age `3w` that sees no
charge in the `w` columns on its left (up to `w` rows away) nor below it in its own column starts a
wave: two seeds run `w` steps up and down the column, and from every site that they pass a carrier
runs `w` steps to the right and collects the charges of its row. Sight and wave both need `d + |e|`
rounds for `d` columns and `e` rows. So in an isolated box all charges wait for the wave of the
lexicographically first one, and are handed on in one column, within `w + 1` rounds. The second
half is the level of Statement 15 in every column, which removes them.

*Locality.* A first idea, to let every charge walk to the least row or column of its cluster, needs
a common reference for all charges. The wave provides it: it starts at one charge only, and it ends
at a fixed distance. Everything stays within `12w + 4` of an insertion.

*All levels.* The widths are `160 · 128^k + 2`. The induction is that of Statement 15; what is
removed near an isolated point is now a cycle of the torus without winding, instead of zero.

*Result.* For every `L ≥ 5000` there is one machine with at most `2 (log₂ L)²` bits for every site
and latency at most `L`, such that for every number `T` of rounds and all local stochastic noise of
rate `exp(-A)`, `A ≥ 92`, the memory fails with probability at most `(T+1) L² exp(-A L^(1/7) / 7)`.

*Literature.* A short search (December 2026) found no explicit exponent for a translation-invariant
local decoder with noisy outcomes; it was not exhaustive. An explicit exponent is known without
invariance: Balasubramanian–Davydova–Lake (arXiv:2412.19803, informal main theorem) have a
hierarchical automaton for the toric code whose logical error rate is `(A p^γ)^(L^((log_3 2)/k))`
with `k ≤ 34` (the exponent is printed there inside a floor, which we read as a misprint). This is
an exponent of at least about `0.018`, for circuit-level gadget noise, with a reliable read-only
program of `O(log L)` bits that depends on the site and the time. So neither result implies the
other. Selub–Bhardwaj–Lake (arXiv:2609.11457) prove `T C' exp(-c L^α)` for translation-invariant
decoders of the repetition, toric and surface codes, where "there exist constants" `p_*, c, α > 0`;
their memory is as small as `poly(log log L)`. Their proof also goes through a hierarchy of scales
with a fixed ratio, so an explicit `α` could probably be extracted from it. Lake (arXiv:2510.08056)
has a `β < 1` that is not specified. Harrington's decoder (thesis, Caltech 2004) is hierarchical
with fixed blocks; we did not read the thesis for its exponent. Kubica–Preskill (arXiv:1809.10145)
treat codes in three dimensions with the sweep rule. Bravyi–Haah (arXiv:1112.3252) decode with
perfect outcomes and are not local.

*Limits.* One type of errors; for both types and faulty gates see Statement 17. The threshold is far below practical rates. All sites update together.
The noise ends with the round `T`, and the outcomes of the following `2000 · 128^m + 30 ≤ L` rounds
are correct. Corrections are added in software. No number of gates is stated in Lean.

## Statement 17 (both types of errors, and faulty gates)

*Both types.* The faults are at places: a qubit in a round, the outcome of a vertex, the outcome of
a plaquette. A faulty qubit may have any Pauli error. Two copies of the machine of Statement 16,
one on the dual lattice, fail with probability at most `2 (T+1) L² exp(-A L^(1/7) / 7)` for all
local stochastic noise of rate `exp(-A)`, `A ≥ 92`, on the places. The two types may be correlated
in any way.

*Faulty gates.* One round has one ancilla for every vertex and every plaquette, a preparation, four
layers of CNOT gates (north, west, east, south for all ancillas), and a measurement. In every layer
every data qubit takes part in exactly one gate. Every location may be faulty: preparations, gates,
measurements, and data qubits that wait during preparation and measurement. A fault inserts an
arbitrary Pauli error on the qubits of the location, and an error on an ancilla spreads to the data
by the remaining gates.

*Reduction.* Define the data errors of a round as the change of the error during this round, and
call an outcome wrong if it is not the syndrome at the beginning of its round. These faults of the
phenomenological model have the same outcomes and the same final error. A location causes at most
`8` of them, and at most `144` locations cause a given one. So local stochastic noise of rate `p`
on the locations becomes local stochastic noise of rate `r` if `144 p ≤ r^8`. This works for every
decoder that is good for all local stochastic noise. The circuit is dual to itself, so that the
second type sees the same circuit.

*Result.* For every `L ≥ 5000` there is one machine with at most `2 (log₂ L)²` bits for every site,
such that for every number `T` of rounds and all local stochastic noise of rate `exp(-A)`,
`A ≥ 828`, on the locations, two copies fail with probability at most
`2 (T+1) L² exp(-A L^(1/7) / 63)`.

*Limits.* The circuit is described by its action on Pauli frames; for the circuit on Hilbert space
see Statement 19. After `T` noisy rounds the outcomes are correct. The processors
have no faults, which is weaker than the model of arXiv:2412.19803. The rate `exp(-828)` only shows
that there is a threshold; the numbers `8` and `144` are crude.

## Statement 18 (additive machines fail)

Call a machine additive if its states are vectors over `F₂`, the initial states are zero, and rule
and corrections are additive, as for a linear cellular automaton. The rule may depend on site and
round; memory, computation and latency are unbounded. For independent faults of rate `p ≤ 1/2`
every additive machine fails with probability at least `p`, for all `L`, `T` and `D ≥ 1`.

*Proof.* The faults that an additive machine corrects are closed under sums. If it corrected every
single fault, it would correct the errors along a line around the torus, which have no syndrome. So
it fails for a single fault `f`, and for one of `Φ` and `Φ Δ {f}` for every `Φ`.

*Memory lower bounds.* This is a restriction on the class of rules, not on the memory. We have no
lower bound on the memory of general invariant machines, and we do not know whether a constant
number of bits is impossible. Selub–Bhardwaj–Lake (arXiv:2609.11457) have constant memory for the
toric code without translation invariance, and `poly(log log L)` with it; we found no lower bound
stated there or in arXiv:2510.08056. `uniform_fails` (Statement 13) says nothing about memory.
Simple attempts do not work: a cluster of few faults is small, so an adversary with few faults does
not force a site to count far, and charges can be held in place with one bit. A proof of
impossibility for constant memory would have to use noise at all scales.

## Statement 19 (the physical circuit on Hilbert space)

*The circuit.* The library has the syndrome extraction of the toric code as a product of Kraus
operators: preparations, four layers of CNOT gates in the order east, north, south, west, and the
readout, with a Pauli operator inserted after every faulty location. Without faults one round is the
joint measurement of the commuting star and plaquette generators (`dataOperator_on_syndromeSpace`,
proved before this work). `memoryOperator hs rs` is the operator of all rounds for the history `hs`
of faults and the measured records `rs`, with a perfect syndrome measurement at the end.

*The link.* A rotation of the torus by a quarter turn takes this circuit to the circuit of Statement
17, gate by gate. The `Z` errors on the data and the outcomes of the stars agree in all rounds with
the Pauli frames of Statement 17, and a physical fault gives errors only at its own location. For
the `X` errors and the plaquettes use the duality of the physical circuit.

*Result.* For every `L ≥ 5000` there is one machine with at most `2 (log₂ L)²` bits for every site,
such that for every number `T` of rounds and all local stochastic noise of rate `exp(-A)`,
`A ≥ 828`, on the locations of the physical circuit, the following holds except with probability at
most `2 (T+1) L² exp(-A L^(1/7) / 63)`. For all Pauli errors at the faulty locations, all encoded
states `ψ` and all measured records, the operator of the circuit followed by the correction that two
copies of the machine compute from the records gives `ψ` up to a phase if these records occur, and
zero if they do not. The state is also restored after a superposition of Pauli errors at the faulty
locations.

*Pauli channels.* If an independent Pauli channel with error probability at most `exp(-A)`,
`A ≥ 828`, acts after every location, the decoded state is a mixture over all assignments of Pauli
errors to the locations, and its trace distance to the encoded pure state is at most
`2 (T+1) L² exp(-A L^(1/7) / 63)`. For a correlated distribution of the errors the trace distance is
at most the probability of the failing sets of locations.

*Limits.* For channels that are not mixtures of Pauli operators see Statement 20. The encoded state is prepared without errors, the last syndrome measurement
is perfect, and its outcome is repeated for the machines in the last rounds. The correction is
applied once, at the end, without faults. The processors have no faults.

## Statement 20 (general noise channels in the circuit)

After every location of the physical circuit an arbitrary channel acts on the qubits of the
location, independent of the others. It may be coherent, for example a small rotation of every qubit
in every step. The size of the channel is the sum of the absolute values of the entries of the
difference to the identity channel, in the basis of the Pauli operators.

*Result.* For every `L ≥ 5000 · 128^20` there is one machine without positions and without a clock,
with at most `2 (log₂ L)²` bits for every site, such that for every number `T` of rounds, if all
channels have size at most `exp(-A)`, `A ≥ 2526`, the decoded state has trace distance at most
`2 (T+1) L² exp(-A L^(1/140) / 8)` to the encoded pure state.

*Why Statement 19 is not enough.* Write every channel as the identity plus a small difference and
expand. The contribution of a set of faulty locations is an operator, and only the sum over all sets
that contain a given set `S` is small, at most `p^|S|`. For probabilities one adds the bounds for
all possible chunks of faults. Here this is not allowed: the contributions have no sign, and with
absolute values the sum over all other faults grows like `(1+p)^n` with the number `n` of locations.

*Method.* Divide space-time into boxes of a fixed grid with ratio `R = 128^20`. A box is bad if it
contains two bad boxes of the level before. Boxes of one level are disjoint, so that the indicator
of a bad box is a combination of indicators of `S ⊆ Φ`, and the sum of the coefficients with weights
`p^|S|` is squared from level to level, as in the level reduction of Aliferis, Gottesman and
Preskill. Without bad boxes the faults have the hierarchy that the machine of Statement 16 needs:
otherwise a point would have other faults at `19` successive scales, thus `19` bad boxes in at most
`18` boxes of the next level. The price is the exponent `1/140 = log 2 / log R`.

*Literature.* Tamiya and Koashi, arXiv:2609.20708, prove a threshold for coherent `Z` rotations of
the data qubits with ideal syndrome measurement and maximum-likelihood recovery, for codes that
include the surface code, and name circuit-level coherent errors and practical decoders as future
work. Kim and McGinley, arXiv:2607.21706, have general local channels on the code state. For
concatenated codes thresholds for such noise in the circuit are known (arXiv:quant-ph/0504218). 
A second search (25 December 2026) found more. Han et al., arXiv:2609.20537, Theorems 18 and 19:
coherent and general local channels with ideal syndromes, minimum-weight decoding, all codes with
sparse checks, bound exponential in `d`. Zhao, Han and Liu, arXiv:2612.22323, Theorem 1: general
channels at all locations of the circuit for codes with linear confinement, which the
two-dimensional toric code does not have. A record of Z. He (Zenodo 24909645, December 2026)
announces toric memories with noisy syndromes and a global matching decoder; we could read only
excerpts. We know of no earlier result with a *local* decoder for the toric code.

*Limits.* The size is an amplitude: a rotation by a small angle `θ` counts as about `2 θ`. The
channels have no common environment. The input is a pure state without a reference system, prepared
without errors. The last syndrome measurement is perfect, and its outcome is repeated in the last
rounds. The correction is applied once, at the end, without faults, and the processors have no
faults. The numbers `5000 · 128^20` and `exp(-2526)` are only a proof that there is a threshold.

## Statement 21 (general noise channels with the exponent of stochastic noise)

`cluster_channel_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/ClusterMemory.lean`) improves Statement 20, with the same
machine and the same circuit. For `L ≥ 5000` and channels at distance at most `exp(-A)`, `A ≥ 578`,
from the identity, the trace distance is at most `128 T L² exp(-A L^(1/7) / 8)`. The exponent `1/7` is
that of Statements 16, 17 and 19 for local stochastic noise. Statement 20 has `1/140`,
`L ≥ 5000 · 128^20` and `A ≥ 2526`.

*Proof.* For stochastic noise a failure needs a tree of `2^(m+1)` faults: a point that remains after
`j` levels has another one at a distance between `64 · 128^j` and `4032 · 128^j`. For signed weights
the trees cannot be added. Instead decompose the faults into clusters, where clusters with at least
`s` faults have distance larger than `4096 s^7`. By induction a point that remains after `j` levels
has `2^j` faults of a single cluster near it (`exists_cluster_of_rest`): the faults of the two points
are different, and their distance is at most `4096 (2^j)^7`, so that they belong to the same cluster.
Hence a failure needs a cluster with `2^(m+1)` faults. The sum over clusters with signed weights is
`ClusterBound.expands_cluster`; clusters can be counted for every polynomial distance
(`ClusterGrowth.growth_of_ball_of_le`).

The argument uses only that the tree has two branches at every level and that its size grows as a
power of the scale. Statement 22 is a general form.

*Literature.* Balasubramanian, Davydova and Lake, arXiv:2412.19803 (after Definition A.11), and Selub,
Bhardwaj and Lake, arXiv:2609.11457 (before Definition 2.2), say without a proof that their methods
extend to coherent noise. We found no theorem for a local decoder of the toric code with coherent
noise in the circuit. The search consisted of a few queries, and these two papers were searched for
words only, not read completely.

*Reference system.* `reference_channel_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/ReferenceMemory.lean`): the same
bound if the encoded state is entangled with a reference system of any finite dimension. For good
sets of faults the correction times the Pauli errors has every code state as an eigenvector, so that
it is a scalar on the code space.

*Limits.* Those of Statement 20, except for the reference system.

## Statement 22 (transfer from stochastic noise to general channels, and a second decoder)

`FTQCLean/FT/Counting/FaultClusters/LinkedSets.lean`. Call a set *linked* if it is a point, or a disjoint union of two linked
sets with points at distance at most `g(m)`, where `m` is the size of the smaller one. Hierarchical
proofs of thresholds show that a failure needs a linked set of `n₀` faults.

* `linked_iff_irred`: the linked sets are exactly the clusters with the gap `g`. So a set contains a
  linked set with `n₀` points if and only if one of its clusters has `n₀` points
  (`exists_linked_iff`). Linked sets overlap; clusters are disjoint and unique, and this makes signed
  weights possible.
* `expands_linked`: let balls of radius `r` have at most `c (r+1)^D` points, and
  `g(s) + 1 ≤ exp(a √s)`, for example `g` a polynomial. For `p ≤ p₀ = exp(-(1 + 4a(D+2)))/(8c)` the
  event has an expansion with signed weights of size `exp(N (p/p₀)^n₀) - 1`. The exponent `n₀` is the
  stochastic one.
* `traceDistance_corrected_le_of_linked`: the consequence for every decoder of a stabilizer code whose
  failures need a linked set of `n₀` errors, with arbitrary independent channels on the qubits, ideal
  syndromes and a reference system.

*Second decoder.* The renormalization group decoder of Bravyi and Haah, arXiv:1112.3252, with our
exponent `log_6 3` for stochastic noise: `RGDecoder.css_channel_le` (`FTQCLean/FT/Decoding/RG/ChannelThreshold.lean`)
for CSS codes with topological order for both types of errors, and
`RGDecoder.Cubic.cubic_channel_le` (`FTQCLean/FT/Decoding/RG/CubicChannel.lean`) for Haah's cubic code on
`2 L³` qubits: for channels at distance at most `p ≤ p₀ = exp(-81)/4000` from the identity the trace
distance is at most `2 (exp(2 L³ (p/p₀)^(((⌊L/3⌋ - 2)/6)^(log_6 3))) - 1)`. The number of logical
qubits does not enter.

*Literature.* The existence of a threshold for the cubic code with such channels is known for
minimum-weight decoding: Han et al., arXiv:2609.20537, Theorem 19, with a better exponent. Zhao, Han
and Liu, arXiv:2612.22323, have a general framework for single-shot decoders with two conditions on
Pauli errors. We found no result for the renormalization group decoder with coherent noise, in a short
search. That the decoder runs in polynomial time is from the source and not proved here.

*Limits.* Ideal syndromes. Statement 21 is not deduced from `expands_linked`: its trees are of the
same type, but its proof is direct.

## Statement 23 (a common environment with memory)

`bath_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/BathMemory.lean`): the machine, the circuit and the exponent `1/7`
are those of Statement 21, but all locations interact with one common environment of any finite
dimension, which connects distant qubits and all rounds. A location acts by an isometry
`∑ a, P a ⊗ W l a` on its qubits and the environment. If it differs from `1 ⊗ V l`, for some matrix
`V l`, by at most `exp(-A)` in the operator norm, `A ≥ 578`, the data qubits have trace distance at
most `192 T L² exp(-A L^(1/7) / 8)` to the encoded state. The bound does not depend on the environment
or on its initial state.

*Proof.* The output is a vector of data qubits, records and environment, and the sum of the
amplitudes of all fault paths. The fault paths that contain `Q` have together the differences at `Q`
and isometries elsewhere, so that their sum has norm at most `exp(-A |Q|)` (`sum_paths`,
`bounded_bathMemory`). This is the local boundedness of Aliferis, Gottesman and Preskill. The clusters
of Statement 21 bound the bad fault paths together. A good fault path gives `ψ` times a state of the
environment (`good_path`). General parts: `FTQCLean/FT/Hamiltonian/FaultPaths/BathAmplitudes.lean`
(`traceDistance_le_of_amplitudes`), `FTQCLean/FT/Hamiltonian/FaultPaths/BathFamilies.lean`.

*Literature.* For concatenated codes such thresholds are known: Terhal and Burkard,
arXiv:quant-ph/0402104 (local environments), Aliferis, Gottesman and Preskill, quant-ph/0504218,
Aharonov, Kitaev and Preskill, quant-ph/0510231 (interactions of distant qubits), Ng and Preskill,
arXiv:0810.4953 (Gaussian noise). Balasubramanian, Davydova and Lake, arXiv:2412.19803, and Selub,
Bhardwaj and Lake, arXiv:2609.11457, say without a proof that non-Markovian noise can be treated for
local decoders. Han et al., arXiv:2609.20537, name it as an open challenge for sparse codes. In one
search we found no theorem for a topological code.

*Limits.* The locations act one after the other: no Hamiltonian with interactions at the same time, no
direct interaction of distant qubits. A pure input state without correlation with the environment, a
perfect last measurement, a decoder without faults, and records that the environment does not change.

## Statement 24 (Hamiltonian noise)

`hamiltonian_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/HamiltonianMemory.lean`): the machine and the bound
`192 T L² exp(-A L^(1/7) / 8)` are those of Statement 23, but the locations interact with the common
environment at the same time. A round has seven noise periods: after the preparations, after each of
the four layers of gates, before the readout, and for the data qubits at the end. In each period qubits
and environment evolve with `1 ⊗ H_B(t) + ∑_l H_l(t)`, self-adjoint and continuous in time, where
`H_l` acts on the qubits of the location `l` and the environment. If all `H_l` have norm at most
`exp(-A)`, `A ≥ 578`, with the length of a period as unit of time, the bound holds for every `H_B`,
every finite dimension and every initial state of the environment.

*Proof.* `FTQCLean/FT/Hamiltonian/FaultPaths/PeriodAmplitudes.lean`: a period has *amplitudes* `U Φ` for the sets `Φ` of its
locations. They are sums of Pauli errors on `Φ` times operators on the environment, their sum is an
isometry, and `‖∑_{Φ ⊇ Q} U Φ‖ ≤ p^|Q|`. These properties hold for products (`Amplitudes.mul`), and
`period_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/PeriodMemory.lean`) is the memory for all noise with such
amplitudes. `FTQCLean/FT/Hamiltonian/FaultPaths/PeriodHamiltonian.lean`: a Hamiltonian gives amplitudes with the rate `η`
(`amplitudes_hamiltonian`). The bound is Lemma 15.6 of Gottesman's book, from the library, used for
each period separately, so that preparations and readouts of ancillas are no problem. New is that the
amplitude of `Φ` contains only errors on `Φ`: it is a combination of evolutions with interactions in
`Φ` only, which lie in a closed algebra.

*Literature.* As for Statement 23. The model is the local non-Markovian noise of Aliferis, Gottesman
and Preskill, quant-ph/0504218. We found no earlier proof for a topological code, in a short search.

*Limits.* The ideal operations are instantaneous, between the noise periods. Gates of finite
duration are in Statement 26. A finite-dimensional environment. No direct interaction of distant qubits. A pure input state without correlation with the
environment, a perfect last measurement, a decoder without faults, and records that the environment
does not change.

## Statement 25 (long-range interactions)

`power_law_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/PowerLawMemory.lean`): the setting, the machine and the bound
`192 T L² exp(-A L^(1/7) / 8)` are those of Statement 24, but now all pairs of locations of a noise
period interact directly. The Hamiltonian of a period is `1 ⊗ H_B(t) + ∑_{s,s'} H_{s,s'}(t)`, where
`H_{s,s'}` acts on the qubits of the locations `s` and `s'` and on the environment, with norm at most
`λ (1 + d(s,s'))^(-α)` for the distance `d` on the torus. The bound holds for every `α > 2` and
`512 λ Z(α) ≤ exp(-2A)`, `A ≥ 578`, `Z(α) = ∑_{r ≥ 0} (r+1)^(1-α)`. This threshold does not depend on
`L`. `pair_memory` is the version for any strengths of the pairs: at every location their sum is at most
`exp(-2A)`.

*Proof.* `FTQCLean/FT/Hamiltonian/FaultPaths/PeriodEvents.lean`: the terms are events that touch at most `m` locations. If
the strengths at a location have a sum of at most `ρ^m`, all sets of events that touch every
location in `Q` contribute at most `ρ^|Q|` (`norm_sum_cover_limitW_le`). This is the bound of
Aharonov, Kitaev and Preskill, which the library has for a finite time step; the limit of continuous
time is taken after the sum over events. Local boundedness of the events alone would need `α > 4`.
The amplitudes of a period follow (`amplitudes_events`, `amplitudes_pairs`), and `period_memory`
applies. At most `256 (r+1)` locations have the distance `r` from a given one, so `α > 2` is enough.

*Literature.* Aharonov, Kitaev and Preskill, quant-ph/0510231, prove a threshold for concatenated codes
with this noise, if `α` is larger than the dimension; Preskill, arXiv:1207.6131, treats terms with more
qubits. Hutter and Loss, arXiv:1402.3108, study the surface code with a bosonic environment, where the
interactions are not bounded; this theorem does not apply there. Chatterjee, arXiv:2510.04561, treats
long-range correlated errors for expander codes with a statistical model. We found no earlier proof for
a topological code and a power law of the Hamiltonian, in a short search.

*Limits.* Those of Statement 24, without the restriction on distant qubits. Only locations of the same
period interact directly. The bound for `λ` is not optimized. For `α ≤ 2` see Statement 27.

## Statement 26 (gates of finite duration)

The setting is that of Statement 25, but the four layers of gates are not instantaneous. In the layer
`d` the gates are made by a Hamiltonian `∑_s G_s(t)`, `0 ≤ t ≤ 1`, where `G_s` acts on the two qubits
of the gate `s`, and whose evolution is the layer `C_d` of ideal `CNOT` gates. The noise acts at the same
time: qubits and environment evolve with `∑_s G_s(t) ⊗ 1 + 1 ⊗ H_B(t) + ∑_{s,s'} H_{s,s'}(t)`. The norm
of `G_s` is not bounded. The bound is that of Statement 25, with the same condition for the noise:
`gate_pair_memory` for any strengths of the pairs and `gate_power_law_memory` for a power law
(`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/GateDurationMemory.lean`).

*Proof.* No interaction picture is necessary. Let `V` be the evolution of the layer.

1. The covering bound of Statement 25 allows any self-adjoint Hamiltonian of the system. So
   `V = ∑_F W_F`, where `F` runs over the sets of noise terms, and the `W_F` whose terms touch every
   location in `Q` have a sum of norm at most `ρ^|Q|`. This does not change if all `W_F` are
   multiplied by the unitary `C_d†` from the right.
2. `W_F` is a combination of evolutions `V_Ξ` with the noise terms in `Ξ ⊆ F` only. Let `Φ` contain all
   locations that `F` touches. The gates outside `Φ` commute with the gates in `Φ`, with the noise terms
   in `Ξ` and with `H_B`. So `V_Ξ = V' R` and `C_d = C' R`, where `R` is the evolution of the gates
   outside `Φ`, and `V'`, `C'` are in the algebra of `Φ`. Then `V_Ξ C_d† = V' C'†` is in this algebra.
3. So `V C_d†` has amplitudes on fault paths with the rate `ρ`, and `V = (V C_d†) C_d` is an ideal
   layer followed by a noise period. `period_memory` applies.

Steps 1 and 2 are `amplitudes_gates` in `FTQCLean/FT/Hamiltonian/FaultPaths/PeriodEvents.lean`, for any commuting gates.
Hamiltonians for the gates exist: `G_s = π (1 - CNOT_s) / 2`, constant in time (`cnotPulses` in
`FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/GatePulses.lean`).

*Literature.* Noise during the gates is part of the models of Aliferis, Gottesman and Preskill,
quant-ph/0504218, and of Aharonov, Kitaev and Preskill, quant-ph/0510231, for concatenated codes. For
topological codes the remarks of Statement 25 apply; there was no new search for this statement.

*Limits.* Those of Statement 25, but only preparations and readouts are instantaneous.

## Statement 27 (slow decay destroys the memory)

**Question.** Statement 25 needs `α > 2`, as Aharonov, Kitaev and Preskill need `α > D`. What happens
for `α ≤ D`?

**Answer.** `power_law_no_memory` (`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/LongRangeFailure.lean`): for the noise model of
Statement 25, `α > 2` is sharp. For every `α ≤ 2` and every `λ > 0`
there is `L₀` such that for all `L ≥ L₀` one noise Hamiltonian, with an environment of one qubit in a
known state, in the first noise period of the first round only, has the following properties. Its terms
act on pairs of qubits with norm at most `λ (1 + d)^(-α)`, and no term acts on a single qubit of the
computer. For every code state `ψ`, the records and the data qubits have the same joint state for the
inputs `ψ` and `X̄ψ`, where `X̄` is a logical operator. So for any recovery, also one that knows the noise,
one of two orthogonal code states has trace distance at least `1/2` to the output.

*Argument.* The ancillas of the faces are prepared in `|0⟩`, so `Z_u = 1` for all of them at the same
time. They act on a data qubit as an ordered medium, and the fields of distant ancillas add up.

1. Let `S` be the support of a logical operator `X̄ = ∏_{e ∈ S} X_e`, and `w(e,u) = (1 + d(e,u))^(-α)`.
   Take `H = ∑_{e ∈ S} ∑_u θ(e,u) X_e Z_u ⊗ |1⟩⟨1|`, where `u` runs over the face ancillas and
   `θ(e,u) = (π/2) w(e,u) / W(e)`, `W(e) = ∑_u w(e,u)`. The norm of a term is `θ(e,u)`, which is at most
   `λ w(e,u)` if `W(e) ≥ π / (2λ)`.
2. There are about `8 r` faces at the distance `r`, so `W(e)` grows as `L^(2-α)` for `α < 2` and as
   `8 log L` for `α = 2`. So the condition holds for large `L`.
3. After the preparation `Z_u = 1`, and `H` acts as `(π/2) ∑_{e ∈ S} X_e ⊗ |1⟩⟨1|`. After the time `1` this
   is `X̄`, up to a phase, if the qubit of the environment is `1`, and the identity if it is `0`.
4. The environment starts in `(|0⟩ + |1⟩)/√2` and has no further interaction. The state of the computer
   is the equal mixture of `ψ` and `X̄ψ`. It is the same for the input `X̄ψ`.

The argument is for a period of the length `1` and uses the geometry only in step 2. In `D` dimensions it
gives `α ≤ D`, for every code with a logical operator that is a product of Pauli operators and
sufficiently many ancillas in a known product state.

**What this does and does not say.**

* The right quantity is the sum of the strengths at a location, not the exponent. `gate_pair_memory`
  allows any `α`, also `α = 0`, if this sum is at most `exp(-2A)`, for example for couplings divided by
  their sum (Kac normalization). The claim shows failure if the sum over the face ancillas is `π/2`.
* The noise is the worst case in the class: the signs of the couplings are chosen. The claim is not that
  a given physical interaction, for example `λ ∑ d^(-α) Z_i Z_j`, destroys the memory.
* If single-qubit terms are allowed as parts of the pair terms, the claim is trivial, because a sum of
  many of them is one strong single-qubit term. The ancillas in a known state are what makes it work
  with terms that are products of two nontrivial Pauli operators.
* For `α = 2` the size `L₀` is about `exp(π / (16 λ))`. For small `λ` this has no practical meaning.
* For couplings with independent random signs the field at a qubit has the variance `λ² ∑ w²`, which is
  finite for `α > D/2`. A threshold in `D/2 < α ≤ D` is possible there. We have no proof.

**Literature.**

* Aharonov, Kitaev and Preskill, quant-ph/0510231, prove that `z > D` in their equation (6) is
  sufficient. The paper does not discuss `z ≤ D`, neither as an open problem nor as a failure. Preskill,
  arXiv:1207.6131, says in his conclusions that his condition is sufficient and not necessary.
* Fowler and Martinis, arXiv:1401.2466, say for independent two-qubit errors with probability `p/r²`
  on the surface code that every qubit has an unbounded error and that there is no threshold. This is a
  remark with numerical data, not a proof, and the noise is stochastic. So the failure at `α = D` is
  expected; new, as far as we found, is a proof, for Hamiltonian noise and any decoder.
* Fellous-Asiani et al., arXiv:2007.01966, treat `z ≤ d` for concatenated codes at finite size, with the
  upper bounds of Aharonov, Kitaev and Preskill. They prove no failure.
* Novais, Mucciolo and Baranger, quant-ph/0607155, and Ng and Preskill, arXiv:0810.4953, have the
  criterion `D + z < 2δ` for critical environments. Ng and Preskill say that computation may be scalable
  if it is violated. Novais et al. identify the model of Aharonov, Kitaev and Preskill with `z = 0` and
  couplings `r^(-2δ)`, which gives the same criterion.
* Hutter and Loss, arXiv:1402.3108: for the surface code and an Ohmic bath in two dimensions the time
  between corrections must go to zero as `L` grows. This is not a proof of failure for any decoder.
* Van Venrooij and Flatté, arXiv:2611.13156, derive correlations `1/r²` for qubits that share a
  diffusive conductor, and note that the known sufficient condition is violated at this exponent.

We found no theorem that says that a threshold fails for `α ≤ D`. The search was short.

**Lean.** `FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/OrderedAncillas.lean`: `mediumHamiltonian` (the noise and its conditions),
`mediumHamiltonian_U_zero_mul` (its exact evolution after the preparations).
`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/LongRangeFailure.lean`: `exists_field_ge` (the sum has no bound), `recordState_flip`
(records and data do not distinguish the two inputs), `exists_logical_flip` (two orthogonal code
states), `power_law_no_memory` (any recovery that maps Hermitian matrices to Hermitian matrices),
`power_law_no_machine` (the machines of Statement 25). The proof is for the toric code in two dimensions
and this circuit; the remark on `D` dimensions and other codes is on paper only.

## Statement 28 (beyond the criterion `D + z < 2δ`)

**The old question.** Let every qubit couple to a field with the scaling dimension `δ`, so that its
correlations decay as `r^(-2δ)`, in `D` dimensions with the dynamical exponent `z`.

* Ng and Preskill, arXiv:0810.4953, prove a threshold for Gaussian noise if the integral of `|Δ|`, the
  modulus of the correlation function, is finite and small (equation (27)). This needs `D + z < 2δ`
  (equation (36)). They add that if this is violated, "scalable quantum computing might still be
  possible, but our version of the threshold theorem does not guarantee it".
* Novais, Mucciolo and Baranger, arXiv:0710.1624, conclude that fault tolerance may be possible for
  `δ < (D + z)/2`, and write: "It would be very interesting to show in any example that such is, or is
  not, the case."
* Novais and Castro Neto, arXiv:2604.18968, argue with a renormalization group, not a proof, that the
  surface code with a quantum bosonic bath has a threshold only for short-range environments.

Three examples are below the criterion. B (`random_sign_power_law_memory`) and C (`gaussian_memory`) are
proved in Lean, A is on paper only.

**A. A bounded field with constant correlations** (`δ = 0`). Couple all qubits in all periods to the same
operator of the environment: `H_s = λ X_s ⊗ σ_z`, with the environment in `(|0⟩ + |1⟩)/√2`. The
correlation function is `λ²` for all distances and times, so the integral of `|Δ|` diverges. The memory
works for `λ ≤ exp(-578)`, because `hamiltonian_memory` needs only a bound for the norm. This idea is
not new: the theorem of Aliferis, Gottesman and Preskill, quant-ph/0504218, already allows it for
concatenated codes. It is an example for the question of Novais et al., but the field is not Gaussian.

**B. Random signs** (`D/2 < α ≤ D`). Take pair terms `ε_{ss'} g_{ss'} P_s P_{s'}` that commute with each
other in a period, with independent uniform signs `ε_{ss'} = ±1`, new in every period. For one term

`E_ε[exp(-iεθP) ρ exp(iεθP)] = cos²θ ρ + sin²θ P ρ P`,

because the mixed terms are odd in `ε`. So the average over the signs is exactly a stochastic model with
independent errors `P_s P_{s'}` of probability `sin² g_{ss'}`, about `λ² (1 + d)^(-2α)`. Their sum at a
location is finite if and only if `2α > D`. For `α > D/2` and small `λ` the errors are locally
stochastic, so the memory works on average. With the
relation `α = 2δ`, `z = 0` of Novais et al., quant-ph/0607155, this is below their criterion. For
`α < D/2` a Fourier argument indicates failure, so `D/2` should be the boundary. For terms that do not
commute, the identity holds for products of exponentials but not for the exponential of the sum
(checked numerically).

*What it says.* The unknown couplings are quantum and coherent for given signs, but the signs are new in
every period. So the averaged noise is stochastic, and `α > D/2` is the condition that the probabilities
of the pair errors are summable. This is the expected stochastic analogue of the condition `α > D` of
Aharonov, Kitaev and Preskill, quant-ph/0510231, for amplitudes. Quasi-static signs, fixed over time, are
the physically relevant case of disorder and are **not covered**. `power_law_no_memory` uses couplings
chosen by an adversary (and an environment of one qubit); there amplitudes with the same sign add up,
which has no counterpart after the average over the signs.

*Proof.* An event is `p = (t, s, s')` with `s`, `s'` in the same period of the round `t`.
`π_p = sin² g_{ss'}`, `O_p = P_s P_{s'}`.

1. *Expansion.* The terms of a period commute and `O_p² = 1`, so for given signs the period is the product
   of the operators `cos g_p - i ε_p sin g_p O_p`. The other operations do not depend on the signs. So the
   operator of all rounds with the records `r` is `∑_F (∏_{p ∈ F} ε_p) K_F(r)`, over the sets `F` of events
   that act. `K_F(r)` has errors only at the locations of the events in `F`.
2. *Weights.* In `K_F` every period is a unitary operator times `∏_{p ∈ F} |sin g_p| ∏_{p ∉ F} |cos g_p|`.
   So `∑_r ‖K_F(r) ψ‖² = w(F) = ∏_{p ∈ F} π_p ∏_{p ∉ F} (1 - π_p)`, the probability of `F` for independent
   events.
3. *Average over the signs* (the main step). The average of `∏_{p ∈ F} ε_p ∏_{p ∈ F'} ε_p` is `1` for
   `F = F'` and `0` otherwise. So the average state is `∑_F ∑_r K_F(r) |ψ⟩⟨ψ| K_F(r)†`, without
   interference of different sets.
4. *Good sets.* If the decoder corrects all errors at the locations of `F`, the term of `F` is
   `w(F) |ψ⟩⟨ψ|` after the correction. So the trace distance is at most the probability that the
   locations of a random `F` are a bad set.
5. *Local stochastic noise.* If the events at every location have the total probability at most
   `exp(-2A)`, the probability that `n` given locations are all in events of `F` is at most `exp(-An)`,
   because an event has at most two locations. The bound for stochastic noise
   (`physical_invariant_memory`) gives the result.
6. *Power law.* `sin² g ≤ g² ≤ λ² (1 + d)^(-2α)`, and the sum over the torus is at most `512 λ² Z(2α)`,
   which is finite for `2α > 2`.

*A given choice of the signs* (on paper only). The infidelity `1 - ⟨ψ|ρ_ε|ψ⟩` is linear in the state, so its
average is at most the bound `b` of the theorem. By Markov's inequality it is at most `√b`, except
for a set of signs of probability at most `√b`. This is for one input state `ψ` and for signs that are
new in every period.

*Proved in Lean:* `random_sign_memory` and `random_sign_power_law_memory`
(`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/RandomSigns.lean`, with `FTQCLean/FT/Hamiltonian/BosonicBath/SignExpansion.lean`), with the machine of
Statement 19. The first has the condition `∑ s', (sin² g_{ss'} + sin² g_{s's}) ≤ exp(-2A)` at every
location, `A ≥ 828`. The second has `|g_{ss'}| ≤ λ (1 + d)^(-α)` for every `α > 1` and
`512 λ² Z(2α) ≤ exp(-2A)`. In both the state averaged over the signs has trace distance at most
`2 (T+1) L² exp(-A L^(1/7) / 63)` to the encoded state. The terms are products of two Pauli operators that
commute within a period, without an environment, and the ideal operations are instantaneous.
Step 3 is `average_sign`, steps 1 and 2 are `exists_signExpansion_memory`, and step 4 is
`traceDistance_randomSign_le`. `flipErrors` gives examples of such terms. The bound is for the averaged
state. Not in Lean: the statement for given signs, and the failure
for `α < 1`.

**C. A classical Gaussian field with any power law** (`δ > 0`). Let the error probability of a location be
`sin² φ_s`, independent for given `φ`, where `φ = ∑_k φ_k` is a Gaussian field on space-time. The parts
`φ_k` are independent, `φ_k` has the variance `λ² Q^(-2δk)` and no correlation beyond the distance `Q^k`.
Then the correlations of `φ` decay as `r^(-2δ)`. This is classical dephasing noise after a random choice
of Pauli frames.

*Claim.* For every `δ > 0` there is a threshold for `λ`, and the failure probability goes to zero faster
than any power of `L`.

*Proof.* Distances are in the maximum norm on space-time, and `Nr(ρ)` means "within the distance `ρ`".
Let `g_{i,c}` be independent standard Gaussian variables, for the scales `i = 0, 1, …, J-1` and the
locations `c`, and `φ_i(l) = λ 128^(-δi) ∑_c w_i(l,c) g_{i,c}` with `∑_c w_i(l,c)² ≤ 1`, and `w_i(l,c) = 0`
if `l` and `c` have a distance larger than `128^i / 4`. Let `u_l` be independent uniform variables in
`[0,1]`. The location `l` is faulty if `u_l < sin² φ(l)`, `φ = ∑_i φ_i`. So given `φ`, the faults are
independent. The Pauli error at a faulty location has any distribution.

1. *Large fields.* Put `θ = 128^(-δ/2)` and `η_i = η (1-θ) θ^i`, so that `∑ η_i ≤ η`. Let `H_i(l)` be the
   event `|φ_i(l)| > η_i`, and add `u_l < η²` to `H_0(l)`. If `l` is faulty, some `H_i(l)` holds: otherwise
   `|φ(l)| ≤ η` and `u_l ≥ η² ≥ sin² φ(l)`.
2. *Tail bound.* `φ_i(l)` is Gaussian with variance at most `λ² 128^(-2δi)`, so `|φ_i(l)| > η_i` has
   probability at most `2 exp(-X 128^(δi))`, `X = η² (1-θ)² / (2λ²)`. Let `β = 128^κ`, `κ = min(δ, 1/12)`,
   so `β ≤ 3/2`. As `i ≤ β^i / (β-1)`, for a small `λ`, depending on `δ` and `A` only, and
   `η² = 2^(-91) exp(-A)`:

   (H) `P(H_i(l)) ≤ 2^(-42i-90) exp(-A β^i)` for all `i`.
3. *Bad points.* `B_0(u)`: `H_0(l)` holds for some `l` in `Nr(2)` of `u`. `B_{j+1}(u)`: either `H_{j+1}(l)`
   holds for some `l` in `Nr(4064 · 128^j)` of `u`, or `B_j(u)` holds, and `B_j(v)` for some `v` in
   `Nr(4032 · 128^j)` but not in `Nr(64 · 128^j)` of `u`.
4. *Independence.* `B_j(u)` depends only on the variables `g_{i,c}`, `u_c` with `c` in `Nr(32 · 128^j)` of `u`.
   For `j = 0` this is clear. For `j+1` the variables are within `4064 · 128^j + 128^(j+1)/4 = 32 · 128^(j+1)`
   in the first case and within `(4032 + 32) · 128^j` in the second. If `v` is not in
   `Nr(64 · 128^j)` of `u`, no variable is near both, so `B_j(u)` and `B_j(v)` are independent.
5. *Recursion.* At most `2^(26+21j)` locations are in `Nr(32 · 128^j)` of a point, and at most
   `2^(39+21j)` points in `Nr(4032 · 128^j)`. With `P_j = max_u P(B_j(u))`

   `P_{j+1} ≤ 2^(26+21(j+1)) max_l P(H_{j+1}(l)) + 2^(39+21j) P_j²`,

   and (H) gives `P_j ≤ 2^(-21j-60) exp(-A β^j)` for `A ≥ 2` by induction: both terms are at most half
   of the bound, the second because `2 exp(-2Aβ^j) ≤ exp(-A β^(j+1))` for `β ≤ 3/2`, `Aβ^j ≥ 2`.
6. *Decoder.* `BoxHierarchy.lean` removes from the set `E` of error points, for `j = 0, 1, …`, every point
   `u` without another remaining point between the distances `64 · 128^j` and `4032 · 128^j`. If nothing
   remains after `m+1` levels, the machine of Statement 16 corrects the errors (`hierarchy_rest`,
   `planeSweeper_corrects`), `5000 · 128^m ≤ L`. By induction, if `u` remains after `j` levels, then
   `B_j(u)` holds, or `H_i(l)` for some `i > j` and some `l` in `Nr(32 · 128^j)` of `u`. For the step, take the
   point `v` that keeps `u`. If both `B_j(u)` and `B_j(v)` hold, `B_{j+1}(u)` holds. Otherwise there is a
   large field of a scale `i > j` in `Nr(4064 · 128^j)` of `u`; for `i = j+1` this is again `B_{j+1}(u)`.
7. *Result.* The memory fails only if `B_{m+1}(u)` for some point `u`, or `H_i(l)` for some `i > m+1` and
   some `l`. So the failure probability is at most `(T+1) L² exp(-A β^(m+1))`, and `β^(m+1) ≥ (L/5000)^κ`.

*Lean.* `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/ScaleEvents.lean`: steps 3 to 6 (`prob_badAt_le`, `badAt_of_rest`,
`restores_of_no_badAt`), for all noise with causes on many scales. `FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/GaussianMemory.lean`:
the field, steps 1, 2 and 7 (`gaussian_memory`), for every choice of the weights, and an explicit
threshold `fieldThreshold δ A`. `FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/FieldCorrelation.lean`: for averages over balls the
correlation of two locations at the distance `d` is at least
`λ² (1024 (d+1))^(-2δ) / 2048` (`ball_covariance_ge`), for `d` up to the size of the system. So for
`2δ ≤ 3` the field violates the criterion, with `D = 2`, `z = 1`. The error is averaged over the field.

*Relation to Ng and Preskill, arXiv:0810.4953.* Their theorem is for Gaussian baths, and classical fields
are a special case. It assumes that the integral of the modulus of the two-point function over
space-time is bounded by a small constant. For `2δ ≤ 3` this integral of our field grows without bound with
`L` and `T`, for every `λ > 0`. So the example is outside their theorem.

*Which tools of the library are used.* The deterministic part is there: the levels `rest` and the
sweeping machine. The recursions of the library (`SignedNoise`, `ClusterGrowth`, `css_channel_le`,
`Counting`) need a weight `p^|Q|` for every set `Q` of faults. Here it is false: a large fluctuation
gives many faults together. So the recursion of steps 3 to 5 is new, and also the noise.

*Why this does not contradict the no-go of Statement 27 or arXiv:2604.18968.* A classical field commutes
with itself. A quantum field also has a commutator, which gives interactions of the qubits with each
other, and these are what destroys the memory in Statement 27. The argument suggests that only the
commutator part of `Δ` needs to be summable, and that for the symmetric part any decay is enough. This
is a conjecture.

*Limits.* The noise is classical and has random Pauli frames; without them the errors are coherent and
the proof needs signed weights for step 3, which we do not have. The decay must be in space and time: a
field that is constant in time is not covered. For `δ = 0` there is no threshold, because one global
fluctuation has a probability that does not depend on `L`.

**Literature for example C** (`gaussian_memory`). Searches in several rounds over web search, the arXiv
interface and the papers themselves. Citation indexes (Semantic Scholar, OpenAlex) could not be reached
from here, so the papers that cite the ones below were not checked systematically. We found no earlier
theorem of this kind. The mechanism is not new.

*Closest.*

* Klesse and Frank, quant-ph/0505153 (2005): `n` qubits with a dephasing coupling to one bosonic bath,
  perfect error correction with random CSS codes. They replace all distances by the largest one, so all
  pairs have the same correlation `Γ`. Then the error is an average over one common Gaussian variable
  (their equation (6)), and has the limit `erfc(√(q/Γ))` for `n → ∞`: no threshold for a fixed `Γ`. This is
  our case `δ = 0`. If `Γ` decreases as a power of the size, which they have for a spectral exponent
  `s > 2`, they conclude that scalable correction is possible. So the reason why any power law is enough,
  a Gaussian tail with a variance that decreases as a power of the scale, is already visible there.
  New here: all distances and scales are treated, not one common variable; repeated noisy
  syndrome extraction; a local decoder; a proof. They keep the coherences of the rotations, we do
  not. They omit the phases that the bath gives between qubits (their note 13), as we do.
* Muirhead and Severo, arXiv:2206.10723 and 2206.10724: for Gaussian fields with correlations `r^(-α)`,
  any `α > 0`, the sets where the field is larger than a high level do not percolate, and for `α < 1` the
  probability of a connection to the distance `R` is about `exp(-c R^α)`. Such phase transitions for
  algebraic decays are an active subject; Molchanov and Stepanov (1983, cited there) proved, under
  conditions that we did not check, that the critical level is finite. Our recursion is of the
  same type as the renormalization arguments of this field. Their theorems do not give a decoder: a set
  without large connected parts can still have errors that are not correctable, and independent errors
  are added. With `α = 2δ` they indicate that the exponent in `gaussian_memory` could be `2δ` instead of
  `min δ (1/12)` for small `δ`.

*Criteria for summable correlations*, which `gaussian_memory` does not need, for classical noise only:
Aharonov, Kitaev and Preskill, quant-ph/0510231; Ng and Preskill, arXiv:0810.4953; Novais, Mucciolo and
Baranger, quant-ph/0607155 and arXiv:0710.1624; Preskill, arXiv:1207.6131. Terhal and Burkard,
quant-ph/0402104, and Aliferis, Gottesman and Preskill, quant-ph/0504218, need bounded couplings instead.
For bounded fields the correlations need not decay at all (example A). A Gaussian field is not bounded.

*Claims of failure for long-range correlations.* No contradiction with `gaussian_memory`:

* Novais and Mucciolo, arXiv:1209.2157, Jouzdani et al., arXiv:1304.2975, Hutter and Loss, arXiv:1402.3108,
  Novais and Castro Neto, arXiv:2604.18968: quantum bosonic baths, which also give interactions between
  the qubits.
* Sriram, O'Dea, Li, Rakovszky and Khemani, arXiv:2409.03325: rare events with a high error rate on the
  whole code and a fixed rate in time destroy the threshold of the toric code. Here a large fluctuation
  is much less probable than a small one. Tan, Pattison, McEwen and Preskill, arXiv:2406.18897, find
  numerically that single bursts on the whole code for one round can be tolerated.
* Clader, Trout, Barnes, Schultz, Quiroz and Titum, arXiv:2101.11631: classical rotation angles. For
  Gaussian angles that are the same for all qubits a code of a fixed distance suppresses the noise, but
  there is no threshold (`δ = 0`); for heavy tails the codes fail. So the Gaussian tail is essential.
* Clemens, Siddiqui and Gea-Banacloche, Phys. Rev. A 69, 062313 (2004), only the abstract was read: the
  threshold of concatenated codes goes to zero for perfectly correlated noise.
* Van Venrooij and Flatté, arXiv:2611.13156: a physical source of `1/r²` correlations; they note that the
  known criteria do not apply. If this noise is treated as a classical Gaussian field with random
  Pauli errors and with a decay also in time, `gaussian_memory` has a threshold. We did not check these
  conditions for their model.

*Other work.* Fowler and Martinis, arXiv:1401.2466 (pairs of errors, numerics); Aitchison et al.,
arXiv:2611.26506 (random error rates, replica trick and numerics); Chubb and Flammia, arXiv:1809.10704
(statistical models for correlated noise, short range); Kim and McGinley, arXiv:2607.21706 (rigorous
thresholds, also for noise with short-range correlations); Kam et al., arXiv:2410.23779 (numerics for
correlations in time). For disorder with algebraic correlations in statistical models (Weinrib and
Halperin) we found no application to error correction.

For B we found no earlier proof.

**Cost in Lean**: B has about 1080 lines without the converse. A is not in Lean (estimate 200 lines).

## Statement 29 (quasi-static random signs, on paper only)

The noise of Statement 28 B with one change: every pair keeps its sign `ε_{ss'}` in all rounds. Different
pairs are independent. Nothing in this section is proved in Lean.

**The question.** Do the amplitudes of the same pair in different rounds add up, or do the syndrome
measurements between the rounds prevent this?

**Answer in short.**

* If every noisy round is followed by one ideal round, the memory works for every `α > 1` (Proposition 1).
* With noisy extraction only, the amplitudes of different rounds are kept apart in the examples below, but
  the error *rates* stay the same in all rounds. For `1 < α ≤ 2` the averaged noise is then not locally
  stochastic for any rate below one (Proposition 2), so the proof of Statement 28 B cannot be extended.
  Whether the memory works is **open**.
* For `α > 2` and small `λ` nothing is new: `pair_memory` holds for all signs, also fixed ones.

**Proposition 1 (ideal rounds in between).** After every noisy round let there be an ideal syndrome
measurement and the correction by the decoder. Let the signs of each single round be independent and uniform,
with *any* dependence between the rounds. Let `b = 4 L² exp(-A L^(1/7) / 63)` be the bound of
`random_sign_memory` for one round. Then for every code state `ψ` the average over the signs of the trace
distance between `ψ` and the state after `T` rounds is at most `T √b`.

*Proof.* Let `N_t` be the channel of the round `t` with the ideal measurement and the correction, for given
signs. The infidelity of `N_t(ψ)` has the average at most `b`, because it is linear in the state. The trace
distance to the pure state `ψ` is at most the square root of the infidelity, so its average is at most `√b`.
Further

`N_T ⋯ N_1(ψ) - ψ = ∑_t N_T ⋯ N_{t+1}(N_t(ψ) - ψ)`,

and channels do not increase the trace distance. Only the signs of one round occur in each term. ∎

The average is here outside the trace distance, so by Markov's inequality the bound also holds for typical
signs. The counterexample to equation (80) of Aliferis, Gottesman and Preskill, quant-ph/0504218 (§11.6),
where superposed syndromes at the input let different error classes interfere, does not apply: the input
in every term is the code state `ψ` itself. This is also why the proof needs an ideal round. After a noisy
round the state depends on the signs, and the next round has the same signs.

**Proposition 2 (no local stochastic bound).** Let `1 < α ≤ 2` and `λ > 0`. There are pair terms in the class
of Statement 28 B with `|g| ≤ λ (1 + d)^(-α)` and one data qubit `a` such that, for all constants `C` and
`p < 1`, there are `n` and `L₀` with: for all `L ≥ L₀`, with ideal operations between the periods, the
probability, averaged over quasi-static signs, that `a` has an error in each of the first `n` rounds is
larger than `C p^n`.

*Proof.* In the period after the preparations take only the terms `ε_u g_u X_a Z_u`,
`g_u = λ (1 + d(a,u))^(-α)`, for all face ancillas `u`. They commute. The ancillas are in the state `|0⟩`,
so `Z_u = 1` and the period is `exp(-i h X_a)` with `h = ∑_u ε_u g_u`, the same in every round. The ideal face
measurement of the round shows if `X_a` has acted. So the rounds do not interfere, and for given signs `a`
has an error with the probability `sin² h` in every round, independently. The average for `n` rounds is
`E[sin^(2n) h]`. Choose `δ` with `cos² δ > p`. As `α ≤ 2`, `∑ g_u` diverges with `L`, and `g_u` goes to zero with the
distance. So the signs in a fixed ball can be chosen such that their part of `h` is within `δ/2` of `π/2`.
As `α > 1`, `∑ g_u²` converges, so for a large ball the rest has a variance of at most `(δ/4)²`, and is at most `δ/2`
with probability at least `3/4`. So `|h - π/2| ≤ δ` has a probability `q > 0` that does not depend on `L`,
and `E[sin^(2n) h] ≥ q cos^(2n) δ`, which is larger than `C p^n` for large `n`. ∎

*Numbers.* For `λ = 0.4`, `L = 512` and 4000 samples of the signs, `E[sin^(2n) h]^(1/n)` for `n = 1, 4, 16, 64` is
`0.21, 0.45, 0.75, 0.91` for `α = 1.5`, and `0.03, 0.08, 0.17, 0.24` for `α = 2.5`.

*What this means.*

* The sum over the partners `u` in one round is coherent, the sum over the rounds is not. The field `h`
  has the typical size `λ`, but it is unbounded for `α ≤ 2`. So a small positive density of qubits is bad in
  all rounds. This is quenched disorder with bad columns in space-time.
* It is not a failure of the memory. If the terms act on a set of data qubits without closed loops, the syndrome
  determines the error, and the noise is exactly independent bit flips with fixed random rates
  `sin² h_a`, independent for different `a`. The bad qubits are rare in space.
* The present proof fails, not only the bound. In a bad column there are faults at almost all time scales, so
  for `T` larger than about `L` the sets `rest E j` of `BoxHierarchy.lean` do not become empty. That is only a
  sufficient condition for the machine. We do not know if the machine itself fails.

*Pairs of data qubits.* For terms `X_a X_b` between data qubits there is no such static field to first order.
In the code state, for `L ≥ 3`, the field `h_{a,t} = ∑_b ε_{ab} g_{ab} X_b` at the round `t` has the second moment
`∑_b g_{ab}²` for **every** choice of the signs, because `⟨X_b X_{b'}⟩ = 0` for `b ≠ b'`. With ideal face
measurements between the rounds the values of the `X_b` are independent for different rounds, up to
products over closed loops, so `E ∏_t h_{a,t}² = (∑_b g_{ab}²)^n`. So the static fields come from qubits in a
known product state, the ancillas, as in Statement 27. This is for ideal extraction and first order only.

**What a positive theorem would need.** Boxes that are long in time around the bad columns, and a decoder that
corrects around a column that is bad at all times. Related results, of which we read only abstracts or
summaries: A. Klein, Ann. Probab. 22, 1227 (1994), multiscale proof of extinction of percolation and
contact processes in a random environment; A. Strikis, S. Benjamin and B. Brown, arXiv:2111.06432, a threshold
for a planar array with a finite density of fabrication defects at known places. Neither is for unknown
random couplings. One round of searches found no paper on this noise. The simplest open case is
independent bit flips with fixed random rates and noisy syndromes, see Statement 30.

## Statement 30 (fixed random error rates with noisy syndromes, on paper only)

The classical question left open in Statement 29. Every location of the circuit has an error rate that is
random, but the same in all rounds. In Lean: Proposition 3 for a given chain of broken checks
(`FTQCLean/FT/LocalDecoder/Automata/BrokenChecks.lean`). The rest is on paper.

**Answer in short.** It depends on *which* rates are random.

* **Checks:** if a positive density of checks has outcomes without information (rate `1/2` in all rounds), the
  memory time is at most of order `log L`, for every decoder, also one that knows all rates
  (Proposition 3). So no threshold theorem holds for arbitrary fixed random rates.
* **Data qubits only:** if all checks are good, we expect a memory. Statement 31 has an outline with a gap.

**Proposition 3 (broken checks destroy the memory).** Take the toric code on the `L × L` torus. Let every vertex
be broken with probability `q > 0`, independently, for all time. In each of `T` rounds every edge has a bit
flip with probability `p`, `0 < p < 1/2`, independently. After each round the checks of all vertices that are
not broken are read without error. The outcomes of the broken checks are independent uniform bits. At the end
there is one ideal measurement of all checks. Then there are `C(p, q)` and `c(q) > 0` such that, with
probability at least `1 - L² exp(-c L)/c` over the broken vertices, every decoder has the success probability at
most `1/2 + ε` for all `T ≥ C(p, q) log(L/ε)`, `0 < ε < 1/2`. The decoder may know `p` and the broken vertices.

*Proof.*

1. *A loop of broken vertices.* Divide the torus into boxes of side `ℓ`, or nearly `ℓ`. A box is empty if it has no
   broken vertex, with probability `ρ = (1-q)^(ℓ²)` up to rounding. Take `ℓ = ℓ(q)` with `ρ ≤ 1/16`. If there is no
   simple noncontractible loop of neighbouring boxes that are not empty, the empty boxes contain a
   noncontractible loop with diagonal steps allowed, of length at least `L/(2ℓ)`. The probability of this
   is at most `L² ∑_{n ≥ L/(2ℓ)} (8ρ)^n`.
2. *Hops.* Let `b_1, …, b_n` be broken vertices in the boxes of such a loop, `n ≤ L²`, and `S_i` a shortest path of edges
   from `b_i` to `b_{i+1}` in the two boxes, with at most `D = 6ℓ` edges. Flips on all edges of `S_i` in one round
   change only the checks at `b_i` and `b_{i+1}`, which are broken. So the records do not change.
   `S_1 + … + S_n` is a noncontractible cycle.
3. *Independent bits.* Give each `i` one of three classes such that cyclic neighbours have different
   classes, and let `S_i` act only in the rounds `t` of its class modulo 3. Then the supports in space-time of all
   `S_i(t)` are disjoint. Fix the set of errors up to the group generated by the `S_i(t)`. The bits `x_{i,t}`, which say
   if `S_i(t)` is applied, are independent, and both values have probability at least
   `η = r^D / (1 + r^D)`, `r = p/(1-p)`. So `X_i = ∑_t x_{i,t}` modulo 2 has a bias of at most
   `δ = (1-2η)^⌊T/3⌋`, and the `X_i` are independent.
4. *The end.* The records do not depend on the `x_{i,t}`. The last measurement shows only the sums
   `X_{i-1} + X_i`. So two values of `(X_i)` remain, which differ in all entries, and the two sets of errors differ by a
   noncontractible cycle: they need different corrections. The ratio of their probabilities is between
   `((1-δ)/(1+δ))^n` and its inverse. For `δ ≤ 1/2` the better guess is right with probability at most
   `1/2 + nδ`. With `n ≤ L²` this is at most `1/2 + ε` for `T` of order `log(L/ε)/η`. ∎

*Proved in Lean* (`FTQCLean/FT/LocalDecoder/Automata/BrokenChecks.lean`). `successProb_le`: for any code, if `n` sets of at most `K` edges have
boundaries in the broken checks, and their sum is closed and not trivial, every decoder succeeds with probability at most
`1/2 + n/2 (1 - r^K)^T`, `r = p/(1-p)`. `toric_successProb_le` and `toric_memory_time`: for the toric code, if every piece of `K` sites
of one row has a broken vertex, the success probability is at most `(1+ε)/2` for `T ≥ r^(-2K) log(L/ε)`. The proof is simpler than the
steps 3 and 4 above: every hop may act in every round, no classes modulo 3 are needed. If one path is added in any round, the
outcomes and the sum of all errors change in the same way, so these changes cancel each other. *Not in Lean:* step 1, the
chain for broken checks at random places.

*Comments.*

* The broken checks are rare and isolated, and all other checks are perfect. The reason is that a charge can stay
  at a broken check without being seen. A hop between two broken checks has a rate that does not depend on
  `L`, and the hops may happen at different times.
* It is a statement for this circuit. It is not a contradiction to Strikis, Benjamin and Brown,
  arXiv:2111.06432. They prove a threshold for defects at known places, but they change the measured checks:
  the region is cut out, and products of checks around it are measured (superstabilizers). Proposition 3 shows
  that a change of this kind is needed, and that a better decoder is not enough.
* Sriram et al., arXiv:2409.03325, say in their conclusion that fabrication errors give linear rare
  regions in time, and that a high-temperature expansion and duality imply a decodable phase with
  stretched exponential decay, also for the toric code. This is not a proof. We see no contradiction: rates below
  `1/2` still give information, and Proposition 3 needs rates of exactly `1/2` with positive probability.
* So the rates near `1/2` decide. A check with the rate `1/2 - η` needs about `η^(-2)` rounds for a reliable value. If the
  density of such checks is `q(η)`, the hops between them have a rate of about `p^(c/√q(η))`. This suggests that the
  memory works if `η^(-2) p^(c/√q(η)) → 0` for `η → 0`, for example for a bounded density of the rates. This is a heuristic
  argument.
* In Statement 29 the rates are `sin² h` for a random sum `h`. We have not shown that one of them is `1/2` with positive
  probability for large `L`, so Proposition 3 does not decide the quasi-static signs.

**Attempt for data qubits.** Let the checks have the error rate `q₀` in all rounds, and let a random set of edges with small
density be bad for all time, with any errors. All other edges have the rate `p`. A decoder that knows the bad edges gives
them the weight zero. Let `K` be a connected cluster of bad edges with `v` vertices. For the decoder `K` is one point, and
in each round only the parity of its `v` outcomes matters. This parity is wrong with the probability
`q_K = (1 - (1-2q₀)^v)/2 < 1/2`. So `K` is like one check with a rate below `1/2`, and the value is reliable after about
`exp(4 q₀ v)` rounds. The clusters with `v` vertices have a density that is exponentially small in `v`, so the hops between
them are much slower than this. *This is the reason why we expect a memory.*

*Where the proof stops.* The usual sum over paths has a factor of about `v √p` for leaving a cluster and returning to
it. For clusters with `v > 1/√p`, which exist for large `L`, the sum diverges, although these returns are harmless. A
proof needs a multiscale analysis in which the time scale of a cluster is exponential in its size. With the boxes of
`BoxHierarchy.lean`, where time and space have the same scale, it is not possible. A box of side `ℓ` without any fault
needs a time of about `exp(p ℓ³)`, so the next scale must be a power `ℓ^γ`, not a multiple of `ℓ`. A. Klein, Ann. Probab. 22, 1227
(1994), has such an analysis for contact and percolation processes, with a moment condition on logarithms of the
rates. We could read only the abstract. An extinction theorem is not enough by itself: the correction of the decoder can
join separate clusters of errors.

**Literature.** Searches on fixed random rates, rare regions, defective surface codes and percolation with columnar
disorder. Rates and defects: arXiv:2409.03325 (heuristic and numerical), arXiv:2111.06432 (proof, known defects, changed
checks), J. Auger et al., arXiv:1706.04912, and A. Siegel et al., arXiv:2211.08468 (numerical, changed checks), K. Tiurev et
al., arXiv:2208.02191 (code and decoder adapted to known rates, numerical). Percolation: Klein 1994; M. Hilário et al.,
arXiv:2311.14644, percolation with removed columns; P. Grassberger et al., arXiv:1704.04742, numerical, a Griffiths
phase. We found no proof for fixed random rates with an unchanged circuit, and no earlier form of Proposition 3. That
missing checks must be replaced is common knowledge in this field, so the content of Proposition 3 is expected.
Citation indexes could not be reached.

## Statement 31 (fixed bad data qubits: a multiscale proof outline)

**Status: an outline with a known gap, not a proof.** The gap is clusters with very many parts ("Dense clusters" below).
The claim is open. Nothing is in Lean. It replaces the attempt at the end of Statement 30.

*Model.* The toric code on the `L × L` torus for `T` rounds, one type of errors. Every edge is bad with probability `r`,
independently, for all time. Bad edges have any errors in any round, chosen without knowledge of the
measurement errors. A good edge has an error with probability `p` in every round, and every check outcome is
wrong with probability `p`, all independent. One ideal measurement at the end. The decoder knows the bad
edges.

*Claim (open).* There are `p₀, r₀ > 0` such that for `p < p₀`, `r < r₀`, with probability at least `1 - C/L` over the bad edges, a
decoder fails with probability at most `C T L² exp(-L / (log L)^C)`.

**Scales.** `λ_{j+1} = λ_j^(3/2)`. Bad edges are grouped into clusters: a cluster of level `j` has a diameter of order `λ_j`
and is a pair of clusters of level `j-1` closer than about `λ_j`; clusters without such a partner stay at their level.
So a cluster of level `j` has a distance of about `λ_{j+1}` to all others of level `≥ j`. If a box of side `λ_j`
meets a cluster of level `j` with probability `P_j ≤ λ_j^(-14)`, then `P_{j+1} ≤ C λ_{j+1}^4 P_j² ≤ λ_{j+1}^(-14)`. So up to
probability `C/L` the highest level has `λ_J ≤ L^(1/3)`. The main point is that a cluster of level `j` has only
about `2^j` elementary clusters, a power of `log λ_j`, although its diameter is `λ_j`.

**Stages.** At the stage `j` all clusters of level `≥ j` are *free*: their check outcomes are not used, and a cluster is
one point where chains may end at any time. The decoder has an estimate `E_j` of the errors `E`. The difference
`Z_j = E + E_j` consists of cycles and of chains between free columns. Two statements are proved together.

* **(C_j)** For any `n` different hops in `Z_j` between free columns, with lengths `R_i` and given starting times, the
  probability is at most `∏ exp(-m_j R_i)`, `m_j ≥ m_0 4^(-j)`.
* **(B_j)** For a cluster `K` of level `j` let `c` be the parity of the hops of `Z_j` that have ended at `K`. It is constant
  between hops. For every time `s` there is an estimator `Y_s` of `c`, whose error depends only on the noise in
  a box around `K` of side of order `λ_{j+1}` and duration `w_j` around `s`, and
  `P(Y_s ≠ c) ≤ 1/2 - β_j/2`, with `β_j ≥ exp(-C 2^j)`.

**From B_j and C_j to C_{j+1}.** Divide the time into blocks of length `θ_j = w_j β_j^(-2) λ_j^2`. In each block take the majority of the
`Y_s` at times with distance `2w_j`. These are independent, so it is wrong with probability at most
`exp(-λ_j)`. Now `K` is a check with a very small error rate. A minimum-weight decoder on the coarse graph, with the
clusters of level `j` as vertices and the hops as edges, gives `E_{j+1}`. In a chain of `Z_{j+1}` at least half of the
weight consists of hops of `Z_j` and wrong majorities. The paths stop at free columns, so there is no
sum over the time spent there. The sums over the next cluster converge because `θ_j λ^C exp(-m_j λ_j / 2)`
is small: `log θ_j` is of order `2^j + log λ_j`, a power of `log λ_j`. The hops and the majorities are not
independent of each other; the Cauchy-Schwarz inequality separates them. Both losses give `m_{j+1} ≥ m_j / 4`.

**B_0.** `K` has at most `v_0` vertices with `v_0 √p` small. The parity of the outcomes of `K` is wrong with probability at most
`v_0 p`. The other error is an excursion: a chain of `Z_0` that leaves `K` and returns to `K`, and is outside at the
time `s`. Its probability is at most `C v_0 √p`. So `β_0 ≥ 1/2`.

**From B_{j-1} and C_j to B_j.** This is the step that failed in Statement 30, because for large clusters some
excursion is present at almost all times. Let `K` be the pair `K₁, K₂`.

1. Run the decoder of the stage `j-1` in two disjoint boxes around `K₁` and `K₂`, with free boundary. They
   give estimators `Y¹_s`, `Y²_s` relative to the local estimates `E^i`.
2. The decoder knows `E_j` and `E^i`, so it knows the difference `W^i = E_j + E^i`. If `W^i` is zero near `K_i` at the times
   near `s`, the excursions of `E + E_j` and of `E + E^i` at `K_i` at the time `s` are the same, and
   `Y_s = Y¹_s + Y²_s +` (known) is an estimator for `K`. Otherwise `Y_s` is not used (see "Stability" below).
3. The probability that `Y_s` is not used is at most `η_j ≤ w_j λ_j^C exp(-c m_{j-1} λ_{j-1})`. For this the
   side of the boxes is a fixed fraction of the distance of `K₁` and `K₂`, which is at least of order `λ_{j-1}`.
4. The errors of `Y¹` and `Y²` depend on disjoint sets of the noise, so they are independent and the biases
   multiply: `β_j ≥ β_{j-1}² - 2η_j`.

So `β_j` is of order `exp(-C 2^j)`, while `η_j` is at most `exp(-λ_{j-1}^(1-o(1)))`, with `λ_j` doubly exponential in `j`. The additive error
of each scale is compared with the bias of the same scale, and is much smaller. This is why the product of the biases
does not have to survive a large number of errors from small scales.

**End.** At the last stage there are no free columns, so `Z_J` consists of cycles. A noncontractible cycle has length at least `L`
and probability at most `T L² exp(-m_J L)`, with `m_J ≥ (log L)^(-C)`, since `J` is of order `log log L`.

**Stability (the critical point of B_j).** The first version of this outline compared arbitrary decoders in the box and
outside, and excluded chains of the *union* of `E + E_j` and `E + E^i` from `K_i` to the boundary of the box. *This is
false as a rare event.* Let `K'` be a small cluster in the box, of level `k < j-1`. It has excursions all the time, so the
union contains long pieces of the column of `K'`. A chain from `K_i` to `K'`, which has a cost of only about
`m_k λ_{k+1}`, is then connected to the top of the box. For small `k` this is not rare in a window of length `w_j`.

The repair uses that both decoders are the same procedure on the same graph inside the box: `K_i` is free, and
all other clusters there have a level below `j-1` and are used as checks. Let the weights be such that all
minimizers are unique.

*Lemma.* Let the stages `0, …, k` be run in a box `D` with free boundary and in a larger region. Let `u` be a point at the
distance `ℓ ≥ λ_k` from the sides of `D`, and more than `w_k` from its ends in time. Then the two results differ at `u`
with probability at most `|D| exp(-c m_k ℓ)`, `c > 0` a constant, up to the entropy factors of C_k.

*Proof.* Induction on `k`. The data of the stage `k` at a cluster (the majorities) depend on the noise near the cluster and
on the results of the stage `k-1` there. So they are the same in both runs, except where the runs of the stage `k-1`
differ. Let `B` be the union of the boundary and these places. Let `Q` be the component at `u` of the difference `W` of
the two results of the stage `k`, in the coarse graph. If `Q` does not touch `B`, both results are minimal on `Q`, so
their weights on `Q` are equal, which the uniqueness excludes. So `Q` connects `u` with `B`. Every step of `Q` belongs to
exactly one of `E + E¹` and `E + E²`. So one of them contains at least half of the weight of `Q`, and in every chain of this
one at least half of the weight are true events, hops and wrong majorities. So `Q` contains or touches chains with true
events of at least a quarter of its weight. The number of such coarse sets is controlled as in C_k. ∎

*Why the bad case does not occur.* A cluster `K'` with an excursion that both results describe in the same way does not
contribute to `W`. If the difference follows the column of `K'` for a time, the two results disagree about the parity of `K'` in all
these blocks. So one of them disagrees with the truth, at a cost of about `λ_k` for each block of length `θ_k`. The
window `w_j` is at least `λ_j θ_{j-2}`, so it is too long for this.

*Unused times.* The unused `Y_s` may depend on the data in any way. In a block with `N` times the majority of the others is
wrong only if at least `β_j N / 8` times are not used, or if the sum of the independent local errors differs from its mean by
`β_j N / 8`. Both have probability at most `exp(-λ_j)` for `N ≥ C β_j^(-2) λ_j`: many unused times need chains
near many disjoint windows.

**The other points of the first list.**

* *Hops and majorities (C_j).* A chain of `Z_{j+1}` is a path of hops and vertical steps in the coarse graph. If a hop occurs
  in a block, the majority there may be the value before or after it, for both ends separately. So the coarse graph needs hops that
  end one block earlier or later, with the same weight. For edge-disjoint chains with lengths `R_i` the probabilities for the hops and for the
  majorities are separated by the Cauchy-Schwarz inequality: at most `∏ exp(-m_j R_i / 4)` times the number of
  paths. Every step costs at least `m_j λ_{j+1} / 4` or `λ_j / 4`, and has `(θ_j λ_j r)^C` choices for a hop of
  length `r`. So `m_{j+1} = m_j / 8` is enough, instead of `m_j / 4` above, for `λ_0` large. This changes only the power of `log L`.
  The sums over all scales are below.
* *Clusters of many parts: OPEN, see "Dense clusters" below.* An earlier version said that this point was done. That was wrong.
* *Boxes.* Clusters that are not grouped at the level `j-1` have distance at least `λ_{j-1}`. So boxes of radius
  `λ_{j-1} / 3` are disjoint and contain no other cluster of level `≥ j-1`. A smaller cluster that meets the side of a box
  is made part of its free boundary.
* *Adversary.* The decoder uses only the parity of the outcomes of a cluster. Errors on bad edges do not change
  this parity or anything outside the cluster. So all estimates are functions of the errors on good edges and
  of the measurement errors. The errors on bad edges may depend on everything.

**The sums over all scales.** Suppose for now that every cluster has at most `N₀` parts, with a constant `N₀`. Then the sums converge.

1. *Creation stages.* A chain of `Z_k` is created at a stage `i ≤ k`. A chain created at the stage `i ≥ 1` passes a cluster of level
   `i-1`, so all its steps in the coarse graph have length at least `λ_i`. The hops that are used at the stage `k+1` end at a
   cluster of level `k`, so they have length at least `λ_{k+1}`, whatever their creation stage. So short hops do not occur in
   the coarse graphs, and one rate `m_k` for each stage is enough.
2. *One stage.* A coarse path with the steps `r_1, …, r_n` has probability at most `∏ 2 exp(-m_k r_s / 4)`, after the Cauchy-Schwarz inequality for
   hops and majorities. The end of a step has at most `C r_s² θ_k` positions. If `m_k λ_{k+1} ≥ C (log λ_{k+1} + log θ_k)`, half of the exponent pays
   for the positions, and the sum over `n` is geometric. A hop of duration `τ > θ_k` is counted as a hop and `τ/θ_k`
   wrong majorities. This costs another factor 2. So `m_{k+1} = m_k / 20`.
3. *Connected sets* (stability). If `∑ √z_e ≤ 1/2` over the edges `e` at every vertex, the sum of `∏ z_e` over the connected sets at a
   vertex is at most 1, because a closed walk visits every edge twice.
4. *Different stages together.* A component of the difference of two runs consists of parts from the stages `k, k-1, …, 0`. The same
   true event can be used at several stages, so the probabilities do not multiply. The Hölder inequality with the
   exponents `2^(-l-1)` for the stage `l` separates them. The stage 0 loses only a factor 2, and the stage `l` loses
   `2^(l+1)`. This is small compared with `λ_l`. (Equal exponents `1/k` are not enough: the entropy at the stage 0
   would win for large `k`.)
5. *Unused times.* In a block, a fraction `β_k / 8` of the times must be unused. The number of choices costs `log(8e/β_k)` for each
   unused time, of order `4^k`, and each unused time has a cost of order `2^(-k) m_k λ_{k-1}`.
6. *Time scales.* `w_k = λ_k² θ_{k-1}`, `θ_k = C w_k β_k^(-2) λ_k`. So `log θ_k` is of order `4^k + log λ_k`.

The conditions are `m_k λ_{k+1} ≫ log λ_k + log θ_k`, `2^(-k) m_k λ_{k-1} ≫ 4^k + log θ_k` and `m_k θ_k / θ_{k-1} ≥ λ_k`. With
`m_0 = 4`, `β_k = 2^(-4^k)` and the constant 20 for every `C` they hold numerically for all levels up to
`log λ_k = 10^9` for `λ_0 = 10^8`, and not for `λ_0 = 10^5`. With `m_k = m_0 20^(-k)` the exponent at the end is `L / (log L)^C`, `C < 8`.

**Dense clusters: the gap.** The estimate `β(K) ≥ ∏ β(K_i) - 2 n η_j` for a cluster of `n` parts of level `j` is useful only if `η_j` is
smaller than the product, so about for `n 4^j < λ_j^(1-o(1))`. A cluster of level 0 with `n > λ_0` parts at distances of about
`λ_0` has a probability of about `λ_0^(-13 n)` at a given place. This is tiny, but it does not depend on `L`, so for large `L` such clusters
exist. Moving them to a higher level gives them a large isolation, but no bound for the bias: at every time some part is
near a long chain, and we do not control the *sign* of the correlation between this and the error of the estimator.

*What this means for the claim.* The outline is **not** a proof of a threshold. It covers only bad sets without dense clusters. For
`p, r ≤ (log L)^(-C)` there are none, with high probability, but this is not a constant threshold.

*A possible way.* For parts of equal size: divide space-time into boxes of side `λ_j / 10`. Call a box calm if the result of the decoder in it does
not depend on the noise far away. The decoder near a part then depends only on the connected set of boxes that are not calm. An
expansion in these sets (polymers) has the weight `exp(-c m_j λ_j)` for each box, against a factor `1/β` for each part that is
touched. This would give `β(K) ≥ ∏ β(K_i)/2` for every `n`, also with the right sign. It is not enough if a part is itself a dense
cluster of a larger size: then `1/β` of this part is much larger than the weight of one box. A multiscale expansion would be necessary.

**What is missing.** (1) Dense clusters. (2) The first and last block and the start of the induction in time. (3) A second reader, after (1).

*Constants at the stage 0.* There are no resolved clusters. A connected set of `n` edges of the space-time lattice at a
given vertex can be chosen in at most `30^n` ways, and a true error on a quarter of it has probability at most
`2^n p^(n/4)`. So for `p ≤ 2^(-32)` the sum over `n ≥ ℓ` is at most `2 · 4^(-ℓ)`. The scale `λ_0` must be large compared with the constants
above, `p ≤ λ_0^(-C)` and `r ≤ λ_0^(-16)`. So the thresholds are positive and extremely small.

*Limits.* The decoder knows the bad edges and `p`. It is not local, and it is not efficient as described. A decoder without this
knowledge is open. Learning the bad edges from the record is a possible way, not studied. Checks with rates near `1/2`
are not covered, and for rates equal to `1/2` the memory fails (Proposition 3). The noise is not at the circuit level:
a bad ancilla or gate is not covered.

*Comparison.* Sriram et al., arXiv:2409.03325, expect a decodable phase with stretched exponential decay for linear rare
regions in time, from expansions. The logical errors that they discuss there are chains in the time direction,
for stability experiments. The claim here is for chains in space, where the bound has only a power of `log L` in the exponent. So the
two do not contradict each other, and neither implies the other. Klein, Ann. Probab. 22, 1227 (1994), treats extinction
in a random environment by a multiscale method; from the abstract we know the condition on moments of logarithms, but we
could not read the proof. M. Hilário, D. Ungaretti, D. Valesin and M. E. Vares, arXiv:2108.03219, say only that Klein's
"method is a multi-scale construction that has similarities to the one we employ". Their own scales grow
geometrically in space and time, `l_{k+1} = α l_k`, `h_{k+1} = β h_k`: a half-crossing of a box implies two half-crossings
of boxes of the previous scale that are far from each other. arXiv:2506.17444 has a one-step renormalization and does
not mention Klein. So we do not know Klein's scales. A multiscale analysis with rare bad regions in space
and long times is not new in any case. What seems specific here is that the correction of a decoder is not a
percolation process: the parity of a cluster must be estimated from noisy data, with the product of the biases over the
parts and the comparison of two runs of the decoder. We make no claim of novelty before the paper of Klein has been read.

## Statement 32 (uniform long-range `ZZ` interaction with random Pauli frames)

The theorem is proved in Lean with a slightly smaller exponent, see below. The estimate (E) was also compared with exact numbers for 12 qubits.

**The noise.** `H = ∑_{a<b} J_{ab} Z_a Z_b` between the data qubits, with fixed and known or unknown signs,
`|J_{ab}| ≤ λ (1 + d(a,b))^(-α)`. The physical case has all signs equal. The noise of a round is `U = exp(-iH)` in one idle
period. The terms commute with each other and with the plaquette (`Z`) checks. `Z_a Z_b` anticommutes with the vertex (`X`) checks at the ends of
the edges `a` and `b`. So only the vertex syndrome is changed, and only `Z` errors occur. Terms `Z_a Z_u` with an ancilla `u` are **not** covered: an ancilla in the
state `|0⟩` gives a field that is the same in every round (Statement 29).

**Random frames.** In every round a random string `X^η` is applied before the period and undone after it. The bits `η_a` are independent,
uniform and known. This is the usual Pauli frame randomization. The couplings become `(-1)^(η_a + η_b) J_{ab}`.

**Theorem (with fresh random Pauli frames in every round).** Assume that every noise period is between a random string `X^η` and the same string, as above. Then for every `α > 1`
there is `λ₀(α) > 0` such that for `λ ≤ λ₀` the machine of Statement 19 keeps the encoded state under this noise, together with
independent local stochastic noise of small rate in the rest of the circuit. The threshold `λ₀` also depends on that rate. The failure probability after `T` rounds, averaged over the frames, is at most
`2 (T+1) L² exp(-c L^β)`, `β = 1/(7q)`, where `q ≥ 1` is the smallest integer with `128^(q(2α-2)) > 2`. So `q = 1` for `α > 15/14`.

No randomness of the couplings is needed. For adversarial Hamiltonians `α > 2` is necessary (`power_law_no_memory`).

*Proof.*

1. *Exact distribution.* The average over `η` of `X^η U X^η ρ X^η U† X^η` is a Pauli channel: the error `Z^E` has the probability
   `P(E) = |c_E|²`, `c_E = 2^(-n) ∑_z exp(-iH(z)) ∏_{a∈E} z_a`, `z ∈ {±1}^n`. This is because the twirl removes all products `c_E c_{E'}` with `E ≠ E'`.
   So the errors are classical, with correlations. Different rounds are independent.
2. *Sets.* For a set `S` of qubits, `P(E ⊇ S) = E_z |Δ_S exp(-iH)|²`, where `Δ_S` is the part of a function with all `z_a`, `a ∈ S`. Put
   `h_a = ∑_{b∉S} J_{ab} z_b`. Expanding the pairs inside `S`:

   `|Δ_S exp(-iH)| ≤ ∑_F ∏_{ab∈F} |sin J_{ab}| ∏_{a∈S, deg_F(a) even} |sin h_a|`,

   over all sets `F` of pairs in `S`. (With an odd degree the factor is a cosine.)
3. *Moments.* Let `C = |J|²` as a matrix, `C_{aa'} = ∑_b |J_{ab}| |J_{a'b}|`, and `ρ_S = 2 max_{a∈S} ∑_{a'∈S} C_{aa'}`. The signs of `J` are arbitrary. Every mean of a
   product of the signs `z` is 0 or 1 and at most the same mean for Gaussian variables. So one can replace the coefficients by their absolute values and then the signs by Gaussian
   variables. By Wick's formula `E ∏_{a∈A} h_a²` is at most a sum over perfect matchings of two copies of `A`, a hafnian. For a symmetric matrix with nonnegative entries
   `haf² ≤ perm`, because a pair of matchings gives alternating cycles, which can be oriented, and `perm ≤` the product of the row sums. So
   `E ∏_{a∈A} h_a² ≤ ρ_S^(#A)`.
4. *The estimate.* Let `κ_S = max_{a∈S} ∑_{b∈S} |J_{ab}|` and `x² = max(ρ_S, κ_S) ≤ 1`. At most `2 #F` points have odd degree, so with
   the triangle inequality in `L²`

   `P(E ⊇ S)^(1/2) ≤ ∑_F ∏_F |J_{ab}| x^(#S - 2 #F) = x^(#S) ∏_{ab} (1 + |J_{ab}|/x²) ≤ x^(#S) e^(#S/2)`.

   **(E)** `P(E ⊇ S) ≤ (e · max(ρ_S, κ_S))^(#S)`.

   For `α > 2` both sums are bounded for all `S`, and the noise is local stochastic. For `1 < α ≤ 2` they are not: for a ball of radius `r` they grow
   with `r`. The noise is then probably not local stochastic, because a large magnetization of the ball flips a positive part of it, with
   a probability of about `exp(-c r^(2α-2)/λ²)`. But (E) is good for sparse sets.
5. *Trees.* The theorems `physical_invariant_memory` and `toric_invariant_memory` cannot be cited: they assume local stochastic noise, that is a bound for **all** sets `S`, and (E) does not give this for
   `1 < α ≤ 2`. We use instead the deterministic statement `restores_of_no_badAt` and `traceDistance_decodedState_le`, which holds for every correlated distribution of the errors. All distances are
   in the maximum norm of space-time (`Nr₂`). If the machine fails, a point `u` remains after about `log₁₂₈ L` levels of `BoxHierarchy.lean`: at the level `j` it has a partner `v` that also
   remains, at a distance between `64 · 128^j` and `4032 · 128^j`. Use the partner only at the levels `j = 0, q, 2q, …`. The points are near faulty locations (`Nr₂ 2`), so this gives a tree
   with `2^i` different faulty locations, `i` about `log₁₂₈ L / q`. The locations below `u` at the level `j` are within `127/4 · 128^j`, so two halves have a distance of more
   than `128^j / 2`. There are at most `(T+1) L² K_q^(2^i)` trees, `K_q = 2^(54 + 21 q)`.
6. *Sums for trees.* Split a tree by rounds. Different rounds are independent, and locations of the same round are separated in space. For one round `κ_S` is at most
   `λ ∑_k 2^k (1 + 128^(qk)/2)^(-α)`. For `1 < α < 2` `C_{aa'} ≤ C_α λ² (1 + d)^(-(2α-2))`, for `α = 2` with an additional logarithm (take a slightly smaller `α`). So `ρ_S ≤ C_α λ² ∑_k 2^k 128^(-qk(2α-2))`
   up to constants, which converges by the choice of `q`. So (E)
   gives `P(E ⊇ S) ≤ (C'_α λ)^(2^i)`. With other noise of rate `p`, independent of this, the bound for a tree is `(C₀ (p + C'_α λ))^(2^i)` with a constant `C₀`.
   The sum over the trees is small for small `λ` and `p`, and `2^i` is of order `L^(1/(7q))`. The threshold `λ₀` depends on `α`, and with other noise also on `p`. ∎

*Compare with `gaussian_memory`.* The field `h_a` has correlations `r^(-(2α-2))`, as there with `δ = α - 1`. But field and errors are functions of the
same spins, so the causes are not independent and `prob_badAt_le` cannot be used. The estimate (E) replaces independence, and only for the sparse trees.

**What the stabilizers give without frames.**

* Conjugation by vertex operators gives the signs `η = ` (coboundary of a set of vertices). The average over them is the measurement of the vertex checks, so it gives
  nothing new. It does not give independent signs: two error sets that differ by a cycle still interfere.
* `random_sign_memory` cannot be applied, also with independent `η_a`: it needs an independent sign for each *pair*. With
  signs `η_a η_b` two sets of pairs with the same ends, such as `{ab, cd}` and `{ac, bd}`, interfere. This is why the estimate (E) is needed.
* *Random plaquette outcomes.* If the code state is prepared by measuring the plaquettes of a product state, their outcomes are random. The state is then
  `X^κ ψ` with a random `κ` that the outcomes determine up to stabilizers and logical operators. Together with the vertex operators this gives all `η`, except for the four logical classes. So for **one** round
  of noise with an ideal syndrome measurement, and random plaquette outcomes, the bound holds with a factor 4 and without active frames. For many rounds `κ` stays the
  same. With an ideal round after every noisy round, the argument of Proposition 1 in Statement 29 gives `2 T √b`, `b` the bound for one round.
* *All plaquette outcomes `+1` and no frames:* open, because errors that differ by a cycle interfere. The syndrome is under control (Statement 33).

**Limits.** One idle period in each round, commuting `ZZ` terms, no coupling to ancillas and no environment. The frames are applied without errors that depend on them.
The average is over the frames; for a Pauli channel this is the actual channel if the frames are forgotten. That the memory fails for `α < 1` is not proved.
Constants are not computed.

**Comparison: what the random frames buy.** They change amplitudes into probabilities. So the squares of the couplings must be summable, and not the couplings.

* *Aharonov, Kitaev and Preskill, quant-ph/0510231.* All Hamiltonians, with an environment, no frames, concatenated codes. The condition is on norms:
  `∑_b |J_{ab}|` small, so `α > D`. Here `∑_b J_{ab}²` is finite for `α > D/2`, but the noise is a special one: commuting `ZZ` terms, no
  environment, active frames.
* *Independent pair errors* with probabilities `sin² J_{ab}` (the stochastic analogue, `random_sign_memory`). There `α > D/2` is the summability of the probabilities. The
  frames alone do not give independent pairs: sets of pairs with the same ends interfere, and for dense sets the errors are more correlated.
  The estimate (E) shows that for sparse sets the result is almost as good.
* *Novais, Mucciolo and Baranger, arXiv:0710.1624.* Quantum baths with correlations `r^(-2δ)`, a scaling argument with the criterion `D + z < 2δ`. The field
  `h_a` here has `2δ = 2α - 2`, so for `α ≤ 2` its correlations are not summable in `D = 2`. It is a function of the code qubits and not of a bath, so this is an analogy
  and not an application of the criterion.
* *Klesse and Frank, quant-ph/0505153.* Dephasing by a bath with one common Gaussian variable, perfect error correction: scalable if the variance decreases with
  the size. Here the common part of the field in a ball of radius `r` decreases as `r^(-(2α-2))`, which is the same mechanism on every scale.
* *Clader et al., arXiv:2101.11631.* Classical random rotation angles, correlated in space. Heavy tails destroy the code. Here the tails of `h_a` are Gaussian, because it is a sum of
  independent signs.

So the new part is the treatment of couplings that are not summable, without randomness of the couplings, at the price of active frames. We do not claim
more than this. The frames also remove the case of adversarial signs, but only for `ZZ` terms between data qubits.

**Lean.** The estimate (E), steps 2 to 4, is proved: `sum_errorProb_superset_le` in `FTQCLean/FT/Hamiltonian/Twirling/PairPhases.lean`, for arbitrary couplings on a finite set. The moments (step 3) are
proved by an induction that pairs one sign at a time (`expect_prod_lin_le`), without the hafnian. Steps 5 and 6 without the connection to the errors are in `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/SparseMemory.lean`:
`sum_physicalFails_le_of_spread` (a memory for all noise that is controlled on sparse sets), `IsSpread.sum_powerLaw_le` and `sum_powerLaw_mul_le`. In Lean the square of the power law has the exponent `α - 1` instead of
`2α - 2`. This is shorter to prove, and it needs `128^(q(α-1)) ≥ 4`, so a larger `q`. Step 1 is `twirl_pairUnitary` in
`FTQCLean/FT/Hamiltonian/Twirling/PairTwirl.lean`. **The theorem is `random_frame_memory` in `FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/RandomFrameMemory.lean`**: for `2^(54+21q) (e R + p) ≤ exp(-A)`, `R = (1 + 2^α)(λ + 512 · 2^α Z(α+1) λ²) ≤ 1`, the trace
distance is at most `(T+1) L² exp(-A (L/5000)^(1/(7q)) / 2)`. It is a theorem about the distribution of the Pauli errors in the circuit. `frameState_eq` in
`FTQCLean/FT/LocalDecoder/SweepingMachine/Environment/RandomFrameCircuit.lean` proves that the circuit with the operator `exp(-i ∑ J Z_a Z_b)` between fresh random bit flips at the end of every round, averaged over the bit flips,
has exactly this distribution, and **`random_frame_hamiltonian_memory` is the theorem for the Hamiltonian**, with the same constants. The part on random plaquette outcomes is also not in Lean.

**Checks.** Exact distributions for 12 qubits, 60 random configurations with `1 ≤ α ≤ 2.5`: in 5760 sets `S`, those with `x² ≤ 1`, the estimate (E) always held. The largest value of
`(P(E ⊇ S) / bound)^(1/#S)` was `0.39`. An independent referee (another session, with the text only) found every step correct and asked for changes in the text, which are made here. The
referee checked (E) for `n = 12` on 446835 sets (largest root ratio `0.397`) and with an adversarial search over `J` for `n = 6, 8` (`0.403`).

**Literature.** Three searches. Pauli twirling and randomized compiling are standard (for example arXiv:2306.13752, 2303.06846). We found no theorem on long-range `ZZ` crosstalk with
random frames, and no critical `α`. Citation indexes could not be reached.

## Statement 33 (the uniform long-range `ZZ` interaction without frames: paper only, not refereed)

**Question.** The interaction of Statement 32 with `1 < α ≤ 2`, all plaquette outcomes `+1` and no random frames. Do the amplitudes add up and destroy the memory, or is `α > D` of
Aharonov, Kitaev and Preskill all that can be proved?

**Answer.** Neither is shown. For one period of the interaction on an exact code state:

1. The **syndrome** is as good as with random frames, for every `α > 1` (Proposition 1, proved below on paper).
2. We found **no counterexample**. The mechanism of `power_law_no_memory` needs qubits in a known state, and the data qubits in a code state do not give it.
3. The **phases between the logical classes** are open. A proof needs a bound for them; a counterexample must be there.

So `α > D` is sharp for the class of all pair Hamiltonians of the circuit, with ancillas (`power_law_no_memory`). For `ZZ` terms between data qubits only, nothing here shows that it is necessary.

**Why the fields do not add up.** In the `Z` basis a code state with fixed plaquette outcomes and a fixed logical class has `z_e = τ_e s_v s_w` for the edge `e = vw`, with fixed signs `τ` and
**independent uniform** signs `s_v` of the vertices. So the code state is its own random frame, but only for the vertices and not for every edge. The mean of `z_a z_b` is 0 for `a ≠ b`
(for `L ≥ 3`), also if all couplings have the same sign.

**Proposition 1.** Let `J` be any real couplings, `U = exp(-i ∑_{a<b} J_{ab} Z_a Z_b)`, and `ψ` a normalized code state, or `X^κ ψ`. Let `V` be a set of `n` vertices, no two of them
adjacent, `δv` the four edges at `v`, `S = ⋃_{v∈V} δv`. Put `C_{aa'} = ∑_b |J_{ab}| |J_{a'b}|` and

`ρ = 2 max_{v∈V} ∑_{v'∈V} max_{a∈δv, a'∈δv'} C_{aa'}`, `κ = max_{v∈V} ∑_{v'∈V, v'≠v} ∑_{a∈δv, a'∈δv'} |J_{aa'}|`, `x² = max(32 e ρ, κ)`.

If `x² ≤ 1`, the probability that all vertex checks in `V` have the outcome `-1` in the state `U ψ` is at most `(e x²)^n`.

*Proof.*

1. The vertex operator `X_v` fixes `ψ` and flips `s_v`. So the projection of `Uψ` to the outcomes `-1` on `V` is `(Δ_V f) ψ`, where `f = exp(-iH(s))` and `Δ_V f` is the part of `f` that is odd in every
   `s_v`, `v ∈ V`. In each logical class `s` is uniform, so the probability is at most the maximum over the classes of `E_s |Δ_V f|²`.
2. Two edges at the same `v` have `z_a z_{a'}` without `s_v`. So `H = H₀ + ∑_{v∈V} s_v g_v + ∑_{v<v'∈V} s_v s_{v'} K_{vv'}`, up to pairs inside one star, which are part of `H₀`. Here `g_v` and `K_{vv'}` depend only on the
   `s_u`, `u ∉ V`, `∑_{v'} |K_{vv'}| ≤ κ`, and `|g_v| ≤ ∑_{a∈δv} |h_a|` with `h_a = ∑_{b∉S} J_{ab} z_b`. For fixed `s_u`, `u ∉ V`, step 2 of Statement 32 gives
   `|Δ_V f| ≤ ∑_F ∏_{vv'∈F} |K_{vv'}| ∏_{v: deg_F(v) even} |g_v|`.
3. *Exponential moments.* The edges of the torus are a union of four disjoint sets without cycles: the horizontal edges outside one column, the vertical edges outside one row, and the two rests.
   For a set without cycles, also without the cycles around the torus, the signs `z_b` are independent and uniform. By Hölder's inequality with the exponents 4,
   `E exp(∑_b m_b z_b) ≤ exp(2 ∑_b m_b²)` for all real `m`.
4. Let `A ⊆ V` and choose `a(v) ∈ δv` for `v ∈ A`. Use `y² ≤ 2 cosh y` with `y = h/√ρ`, and 3 with `m_b = ∑_v ± J_{a(v)b}/√ρ`. Here `∑_b m_b² ≤ #A · (ρ/2)/ρ = #A/2`, so
   `E ∏_{v∈A} h_{a(v)}² ≤ ρ^(#A) 2^(#A) e^(#A) = (2 e ρ)^(#A)`. With `g_v² ≤ 4 ∑_{a∈δv} h_a²` this gives `E ∏_{v∈A} g_v² ≤ (32 e ρ)^(#A)`.
5. The triangle inequality in `L²` and step 4 of Statement 32 give `x^n e^(n/2)` for the norm. ∎

*Use.* For the sparse sets of the tree argument in Statement 32, `ρ` and `κ` are of order `λ` uniformly in `L` for every `α > 1`. The outcomes of the vertex checks are classical random variables,
so the union bound over the trees is allowed. With probability `1 - L² exp(-c L^β)` the syndrome consists of small, isolated clusters on all scales. The proof uses only that the qubits are a
union of a bounded number of sets that contain no `Z` type stabilizer and no `Z` type logical operator, and that every check has a bounded size, so it is not special to the toric code.

**What is missing.** Let `D` be the syndrome and `R(D)` the correction. In the logical class `τ` the amplitude is `c_D^τ = E_s [f(τs) ∏_{e∈R(D)} z_e]`. The memory works if
`∑_D |c_D^τ - c_D^0|²` is small. The difference is twice the sum of the amplitudes of all `Z` error sets in the wrong homology class.

* With random frames these sets do not interfere, and each of them contains a tree. Without frames their amplitudes are added first. The number of the sets that differ by contractible cycles is
  exponential in `L²`, and the gain from the trees is only `exp(-c L^β)`. So the Cauchy-Schwarz inequality is not enough.
* The inclusion and exclusion over fault paths (Aharonov, Kitaev and Preskill; `SignedNoise` here) needs sums of absolute values, that is `∑_b |J_{ab}|`, and this diverges for `α ≤ 2`.
* The operators that select "`E` contains `S`" act on functions of all `z_e`. In the norm of the code states, which sees only `z_e = τ_e s_v s_w`, products of their complements are not contractions.
* In perturbation theory the difference needs at least `L/2` couplings around the torus. This is a reason to expect that the memory works, not a proof, because the series does not converge absolutely.

**Many sectors are good.** By Statement 32 the average over all plaquette outcomes has the bound `4 b`, `b` the bound with frames. So at most a fraction `√(4b)` of the outcome patterns `κ` has an infidelity above `√(4b)`. If
the plaquettes are measured once in a product state, no active frame is needed for one round. A counterexample would be about exceptional patterns, for example all `+1`.

**Exact numbers.** Uniform couplings `J_{ab} = λ (1+d)^(-α)`, one period, exact code state, ideal syndrome and the best correction. The table has the infidelity `1 - F_e` for all plaquettes `+1`; in brackets the mean
over 12 random patterns.

| `α` | `λ` | `L = 3` | `L = 4` | `L = 5` |
|---|---|---|---|---|
| 3 | 0.05 | 2.1e-4 (2.6e-5) | 9.9e-4 (7.0e-4) | 6.9e-6 |
| 1.5 | 0.02 | 1.7e-4 (2.5e-5) | 1.3e-3 (9.9e-4) | 2.5e-5 |
| 1.5 | 0.05 | 5.3e-3 (9.0e-4) | 1.6e-2 (8.1e-3) | 2.8e-3 |
| 1 | 0.02 | 5.9e-4 (8.9e-5) | 3.4e-3 (2.3e-3) | 2.6e-4 |
| 1 | 0.05 | 1.4e-2 (3.1e-3) | 3.9e-2 (2.1e-2) | 1.3e-2 |

The sector `+1` is worse than the average, by a factor between 1.3 and 9 for these values. From `L = 3` to `L = 5` the infidelity decreases for `α = 1.5`, and for `α = 1`, `λ = 0.05` it hardly changes. These sizes are too small for a conclusion about large `L`. The estimate of
Proposition 1 was compared with exact probabilities for `L = 4`, equal and random signs, `α ∈ {1.1, 1.5, 2}`: it held for all 13320 pairs of a set and couplings with `x² ≤ 1`. The largest value of `(P / bound)^(1/n)` was 0.13.

**Limits.** One period on an exact code state. After an ideal round the state is again a code state, so Proposition 1 can be used in each round if ideal rounds are between the noisy ones. Noisy syndrome measurements, ancillas, an environment and terms that
do not commute are not covered. Nothing is formalized, and no second reader has checked the proof.

**Literature.** A short search (two web searches, two arXiv queries) found no theorem for this noise. Novais and Castro Neto, arXiv:2604.18968, abstract: a threshold exists only for short-range environments (`z > 1/(s+1)`).
This is about a quantum environment that is not reset, treated with field theory, and not about a Hamiltonian between the data qubits.

**Recommendation.** Proposition 1 alone is not a memory theorem, so a formalization has little value now. The open part is the comparison of the logical classes.

## Statement 34 (the sweep rule with measurement errors in three dimensions: proved in Lean; the extensions at the end only on paper)

**The question in print.** M. Vasmer, D. E. Browne and A. Kubica, arXiv:2004.07247, end of Section III: "In addition, we would like to prove the existence of a non-zero error threshold when measurements are
unreliable. From our investigation of this question, it seems that the proof technique in Supplementary Note 1 breaks down for this case." Their Theorem 1 is for perfect measurements.

**What was proved before.** A. Kubica and J. Preskill, arXiv:1809.10145, Theorem 3: "Consider a family of causal lattices `L` of growing linear size `L` on the `d`-dimensional torus, and define the toric code of type
`k = 2, …, d-1` on `L`. Then, there exists a constant `p*_th > 0`, such that for any phase-flip error rate `p < p*_th` the failure probability of the Sweep Decoder for perfect syndrome extraction goes to zero as
`L → ∞`." After it: "In Theorem 3 we assumed that the Sweep Rule is applied flawlessly, but in a realistic scenario the Rule itself is noisy [...]. We have numerically investigated the performance". Their numbers include the
cubic lattice with qubits on faces, for the greedy rule.

### The model

* *Code.* The cubic lattice `(Z/L)³`, qubits on the faces, `X` stabilizers on the edges. `E ⊆ {faces}` is the set of qubits with a `Z` error and `σ = ∂E` the true syndrome. Two sets of errors that differ by boundaries of cubes are equivalent;
  the logical class is in `H₂(T³; F₂)`. Only this sector is treated. The other one has point-like syndromes, and no sweep rule exists for it.
* *Round `t → t+1`* (Definition 2 of 2004.07247, with one application of the rule in each round and a fixed direction):
  1. new errors: `E' = E_t + N_t`, `N_t` a set of faces;
  2. every edge is measured once, with errors `M_t`, a set of edges: the record is `s = ∂E' + M_t`;
  3. at every vertex at the same time the rule reads `s` on the six edges at `v` and flips the faces `φ_v(s)`: `E_{t+1} = E' + ∑_v φ_v(s)`.
* *Rule.* The positive edges at `v` go from `v` to `v + e_i`, `i = 1, 2, 3`. If the record at `v` is not empty and has only positive edges, `v` is trailing. If there are two of them, `i` and `j`, flip the face `f_{ij}(v)` with the
  corners `v, v+e_i, v+e_j, v+e_i+e_j`. If `v` is not trailing, do nothing.
* *Odd vertices.* The true syndrome has an even number of edges at every vertex. The record can have one or three positive edges at a trailing vertex, only because of measurement errors. Here the rule may do **anything** that flips only
  faces `f_{ij}(v)`, for example nothing. The proof does not depend on it. The rule has no memory.
* *Noise.* The faults `(N_t, M_t)`, `t < T`, are local stochastic with the rate `p`: any `r` given faults occur together with probability at most `p^r`. Independent errors with the rates `p` and `q ≤ p` are a case of this.
* *Start and end.* `E_0 = ∅`. After `T` rounds there are `L` rounds without faults (perfect measurements, as in Algorithm 1 of 2004.07247). The memory fails if a syndrome is left or the class of `E_{T+L}` is not zero.

**Theorem.** For `L ≥ 8` and `p ≤ p₀ = (750^100 · 126)^(-28)` the memory fails with probability at most

`2 (T + L + 2) L³ (p/p₀)^(⌊L/4⌋/2800)`.

So the threshold is positive with unreliable measurements, and the time until failure grows exponentially with `L`. The constant is about `10^(-8110)`: it is a proof of existence and says nothing about real rates.

### Step 1: excuses

Let `h(x) = x₁ + x₂ + x₃`, `D = {0, e_i, e_i + e_j : i ≠ j}` (7 vectors), and

* `F_{t+1}`: the vertices `w` such that some `u ∈ w - D` is a corner of a face of `N_t` or an end of an edge of `M_t` (the *noise points*);
* `A_t`: the vertices at the edges of `∂E_t`, together with `F_t`; `A_0 = ∅`.

**Lemma 1.** Let `w ∈ A_{t+1} \ F_{t+1}`. Then there are four excuses `u⁰, u¹, u², u³ ∈ A_t ∩ (w - D)`: for `i = 1, 2, 3` the coordinate `i` of the excuse `u^i` is at least the coordinate `i` of `w`, and `h(u⁰) ≤ h(w) - 1`.

*Proof.* The record at each `u ∈ w - D` is the true syndrome `σ = ∂E_t` at `u`, no new error touches `w`, and a face flipped by the rule that contains `w` belongs to a vertex in `w - D`. So these vertices have exactly two positive edges in `σ` and no
negative one. (This is where odd vertices are excluded: they are near noise points.)

1. `w = v + e_i + e_j` for a flipped `f_{ij}(v)`. Then `v, v + e_i, v + e_j ∈ A_t`. Take `v + e_i` for `i`, `v + e_j` for `j`, and `v` for the third coordinate and for `h`.
2. Otherwise `w = v + e_i` for a flipped `f_{ij}(v)`. Then `v, w ∈ A_t`. Take `w` for the coordinates and `v` for `h`.
3. Otherwise no flipped face contains `w`, except perhaps its own `f_{ij}(w)`. As `w` has an edge in `∂E_{t+1}`, it has one in `σ`. Take `w` for the coordinates. If `σ` has a negative edge at `w`, its lower end is in `A_t`, with
   `h` smaller by 1. If not, `w` is trailing, the rule removes both edges, no other face changes the edges at `w`, and `w` has no edge in `∂E_{t+1}`, a contradiction. ∎

So a wall `x_i ≤ a` holds and the wall `h ≥ b` moves by one in each round. This is the only property of the rule that Steps 2 and 3 use. `A_t` is bounded by a monotone cellular automaton that erodes, so Toom's theorem already gives
`P(w ∈ A_t) → 0` for `p → 0`, uniformly in `t` and `L`. For the logical class one needs more, a bound for the diameter of connected sets.

### Step 2: a large connected set has many noise points

This is the proof of Toom's theorem by Berman, Simon and Gács (Gács, arXiv:2105.05968, Sections 2 and 3) with two changes: it starts from a connected set and not from a point, and there are four functionals. Work on the covering space `Z³`, with everything
lifted periodically. Put `ℓ_0 = -h`, `ℓ_i(x) = x_i`; so `∑_i ℓ_i = 0`. For a finite set `S` let `size(S) = ∑_i max_S ℓ_i ≥ 0`. All coordinates of points of `S` differ by at most `size(S)`: with `M_i = max_S x_i` one has
`∑_i (M_i - y_i) ≤ size(S)` for `y ∈ S`, and all terms are nonnegative.

A *spanned set* is a finite set with *poles* `u_0, …, u_3` in it, not necessarily different; `span = ∑_i ℓ_i(u_i)`. It is `0` if the set is one point.

**Lemma 2 (trees).** Let `R_1, …, R_m` be disjoint finite sets and let pairs `{a, b}` of points of different sets be the edges of a tree on the sets. Let `u_i` be points of `⋃ R_j`, such that every edge has a `u_i` on both sides. Then one can choose
poles in every `R_j`, among the points `u_i` and the ends of the edges, so that every `u_i` and every end of an edge is a pole of its set, and

`∑_j span(R_j) = ∑_i ℓ_i(u_i) - ∑_{edges} span(edge)`,

where the span of an edge is taken for some choice of its poles.

*Proof.* The pole `i` of `R_j` is `u_i` if `u_i ∈ R_j`, and otherwise the end in `R_j` of the first edge on the way to the set of `u_i`. For a fixed `i` this is a bijection between the sets without `u_i` and the edges. So `∑_j ℓ_i(pole i of R_j) = ℓ_i(u_i) + ∑_e ℓ_i(a_e^i)`,
`a_e^i` the end of `e` that is farther from `u_i`. Let `b_e^i` be the other end. As `∑_i ℓ_i(a) + ∑_i ℓ_i(b) = 0`, one has `∑_i ℓ_i(a_e^i) = -∑_i ℓ_i(b_e^i)`. ∎

**Proposition.** Let `S ⊆ A_t ∪ A_{t+1}` be finite, not empty and connected by lattice edges (as a set in `Z³`). There is a finite connected graph on points of space-time with

* at least `n` vertices, `n` of which are different noise points `(w, s)`, `w ∈ F_s`, `s ≤ t + 1`;
* at most `25 (n - 1)` edges, each with a displacement of at most 2 in every coordinate of space and at most 1 in time;
* `size(S) ≤ 6 (n - 1)`, and `t - T ≤ 6 (n - 1)`.

*Proof.*

*Graph.* For every `(w, s+1)`, `w ∈ A_{s+1} \ F_{s+1}`, choose excuses by Lemma 1. An *arrow* joins `(w, s+1)` with each of its four excuses at the time `s`. A *fork* joins two excuses of the same point. The displacement of a fork is `a - b`, `a, b ∈ D`, and
its span is at most `max(|a|, |b|) - |a ∩ b| ≤ 2` for all poles.

*Start.* Replace every `w ∈ S ∩ A_{t+1}` that is not in `F_{t+1}` (nor in `A_t`) by its four excuses, and keep the noise points at the time `t + 1`. The new set `S*` has `size(S*) ≥ size(S)`. It is connected by *links*, pairs with displacement at most 2, whose
span is at most 6.

*Clusters.* Use only the points that can be reached from `S*` by arrows backwards in time; there are finitely many. Two points of the same time `s` are equivalent if a path of arrows at times `≤ s` joins them. The classes are the *clusters*. A noise point has no
arrows to earlier times, so it is a cluster by itself. As `A_0 = ∅`, every cluster at the time 1 is a noise point.

*First tree.* The clusters that meet `S*` are connected by links. Take a smallest tree of links that contains four points `u_i` of `S*` with `∑ ℓ_i(u_i) = size(S*)`. If it has `m₀` clusters, Lemma 2 gives poles with
`∑ span ≥ size(S*) - 6 (m₀ - 1)`.

*Refinement.* Let `K` be a cluster of the tree with the poles `v_i`, not a noise point, at the latest time `s` that occurs. Let `u_i` be the excuse `i` of `v_i`. By Lemma 1 `∑_i ℓ_i(u_i) ≥ span(K) + 1`. The clusters at the time `s - 1` that contain excuses of points of `K`
are connected by forks: a path of arrows at times `≤ s` between two points of `K` consists of pieces inside clusters of the time `s - 1`, and visits to points of `K`, where it goes from one excuse to another. Take a smallest tree of forks
that contains the `u_i`. If it has `m` clusters, Lemma 2 gives poles with

`∑ span ≥ span(K) + 1 - 2 (m - 1)`.

Replace `K` by these clusters and the forks between them, keep the points `v_i` and add the arrows from `v_i` to `u_i`, at most four. Other edges end at `K` only in poles, so the graph remains connected if every cluster is counted as one point.

*Different clusters stay different.* If a cluster of the time `s - 1` can be reached from `K` and `K'` at the time `s`, then `K = K'`. A cluster of a later step is also different from the clusters of the first tree: these are at the time `t`, or noise points at the time `t + 1`, and children of clusters of the time `t` are at the time `t - 1`. So all clusters that appear are different, and each is refined at most once. The process ends, and then all clusters are different noise points.

*Count.* Let `g` be the number of refinements, `k` the number of links and `f` the number of forks. Every refinement adds `m - 1` clusters and `m - 1` forks, so `n - 1 = k + f`. At the end all spans are 0. So `0 ≥ size(S*) - 6 k + g - 2 f`, that is

`g + size(S) ≤ 6 (n - 1)`.

There are at most `4 g + k + f ≤ 25 (n - 1)` edges. There is no noise after the time `T`, so if `t > T` there is at least one refinement for each of the times `T+1, …, t`, and `t - T ≤ g`. ∎

### Step 3: probability

Let `m₀ = ⌊L/4⌋` from here on. Let `B` be the event that on the torus there is a walk with `m₀` steps, each with displacement at most 2 in space and 1 in time (375 possible steps, the zero step included, so shorter walks count too), between the times `0` and `T + L + 1`, that visits at least `m₀/100` different noise points.

**Lemma 3.** `P(B) ≤ 2 (T+L+2) L³ (p/p₀)^(m₀/2800)`.

*Proof.* There are at most `(T+L+2) L³ 375^(m₀)` walks and `2^(m₀+1)` sets of positions. A given point is a noise point only if one of at most `7 · (6 + 12) = 126` faults occurs: 7 vertices `u`, with 6 edges and 12 faces each. One fault makes at most `4 · 7 = 28` noise points.
So `r` given points are all noise points with probability at most `126^r p^(r/28)`. For `p ≤ p₀` the number `126 p^(1/28)` is at most 1. Together this is at most `2 (T+L+2) L³ (750 (126 p^(1/28))^(1/100))^(m₀)`. ∎

**Lemma 4.** Outside `B`, for `t < T + L`, every connected set in `A_t ∪ A_{t+1}` in the covering space has all coordinate differences below `L/32`, and `A_{T+L} = ∅`.

*Proof.* Take the graph of the Proposition. A closed walk of at most `2 · 25 (n-1)` steps visits all its vertices. Put `W = 50 (n - 1)`. If `W ≥ m₀`, cut it into at most `2W/m₀` pieces with at most `m₀` steps. One of them has at least `n m₀/(2W) ≥ m₀/100` noise points that are different in the covering space.
Within a piece coordinates differ by at most `2 m₀ ≤ L/2 < L`, so these points are different on the torus. This is `B`. So `W < m₀`, and `6 (n-1) = 6W/50 < m₀/8 ≤ L/32`. This bounds the size of the set. If `A_{T+L}` is not empty, take `t = T + L - 1` and one point of it: then `L - 1 = t - T < L/32`, a contradiction.
(An infinite connected set would contain finite connected sets with arbitrary size.) ∎

### Step 4: the logical class

Outside `B` every connected component `K` of `A_t` (vertices, connected by lattice edges) lies in a box with sides below `L/32`. The part `σ_t|_K` of the true syndrome on `K` is a cycle in the box, and so the boundary of a set `D_K` of faces in the box. Put `c_t = [E_t + ∑_K D_K] ∈ H₂(T³; F₂)`. It does not depend on the choice of
`D_K`, because a box has no `H₂`.

**Lemma 5.** Outside `B`, `c_{t+1} = c_t` for `t < T + L`.

*Proof.* Let `X = N_t + ∑_v φ_v(s)` be the change of the errors, and `U = A_t ∪ A_{t+1}`. All corners of a face of `N_t` are in `F_{t+1} ⊆ U`. Let `f_{ij}(v)` be flipped by the rule. If the record at `v` is wrong or a new error touches `v`, then `v + D ⊆ F_{t+1}`, and all corners are in `U`. Otherwise `v` has the
true edges `i, j`, and `v, v + e_i, v + e_j ∈ A_t`. So all corners in `U` of a face of `X` are in one component of `U`, and every edge of the face has an end in it.

For a component `Q` of `U` let `Z_Q` be the sum of the faces of `X` that belong to `Q` and of the `D_K` for the components `K ⊆ Q` of `A_t` and of `A_{t+1}`. The edges in `∂Z_Q` have an end in `Q`: for the faces of `X` this was shown, and `∂D_K` is the syndrome on `K`. An edge cannot have ends in two components of `U`. So the `∂Z_Q` have no common edges.
Their sum is `∂E_t + ∂E_{t+1} + ∂X = 0`, so every `∂Z_Q` is 0. `Z_Q` lies in a box with sides at most `L/32 + 2 < L`, so it is a boundary. The sum of the `Z_Q` is `E_t + E_{t+1} + ∑ D`, so `c_t = c_{t+1}`. ∎

`c_0 = 0`. Outside `B`, `A_{T+L} = ∅` by Lemma 4, so `E_{T+L}` has no syndrome and the class `c_{T+L} = 0`. This proves the theorem. ∎

### Where the older argument stops, and what replaces it

* *Kubica and Preskill* divide the initial errors into chunks. A chunk of level `n` is far from the rest, and their Lemma 2 (support, propagation, removal in a time proportional to the size) removes it before it meets anything else. Lemma 2 is about the rule without errors.
* With errors in every round, a chunk of level `n` in space-time is far only from chunks of its level and higher. During its removal it meets new small chunks at a constant rate for each site and round. The rule is not additive, so the effects cannot be separated. One can bound the union by a causal diamond, but this grows by a constant with each meeting,
  and a diamond of side `R` that needs `R` rounds meets about `p R³` or more small chunks. For large `R` the bound grows faster than the diamond shrinks. This is our reading of "breaks down"; the authors do not give the reason.
* Step 2 is the replacement. It counts only the noise points that are *needed* to explain the diameter of a set. Lemma 2 pays 2 for a fork and gains 1 in each round. This is the point where a Toom type argument is needed. Steps 1, 3 and 4 are elementary.

### Four dimensions, and other lattices

* *Qubits on the faces of `(Z/L)^d`, `d ≥ 3`.* A trailing vertex has an even number of positive edges; the rule pairs them and flips the faces of the pairs. Lemma 1 holds with the functionals `-h, x_1, …, x_d`, and Steps 2 to 4 hold with other constants. For `d = 4` the dual lattice has the qubits on faces too, so both sectors of the four-dimensional toric code are covered,
  for the noise above in each sector (a union bound; the sectors may be correlated).
* *Check against Ponarovsky, arXiv:2610.38847.* His Theorem 6.3 is stronger for `d = 4`: a circuit model and logical gates. It has the same form of the bound, `poly · p^(Ω(n))`. Both use an argument of Toom type and the fact that the class cannot change while the syndrome has small components. His conditions `d', d - d' ≥ 2` exclude `d = 3`. We read the introduction and the outline of
  his paper, not all proofs, so we cannot say how much of the present proof is in it. It is likely that his method gives the loop sector for `d = 3` as well.
* *Not covered by the theorem above:* the rhombic dodecahedral lattice, changing directions and the boundaries of 2004.07247; see the last part of this statement. The greedy rule is not covered either.
* *Not covered:* errors at the level of the circuit for the syndrome extraction. (Faults that spread over a bounded distance and time should only change the constants; not written down.)

**Correction of the proposal.** We wrote that the statement about sets of faults could be combined with `SparseMemory` for long-range noise. This does not work directly: here failure gives a *dense* set of faults along a walk, and `SparseMemory` controls only sparse sets. For general local channels the
methods for connected sets (`ClusterBound`) are the candidates.

**Numerical checks.** (1) Lemma 1 on random runs with `L = 5, 6, 9`, rates up to `0.3`, and random behaviour at odd vertices: no violation at 158912 points. (2) The identity of Lemma 2 on 3000 random trees, and the bounds 2 and 6 for forks and links by enumeration. (3) The full process with `p = q ≤ 0.006`, `L = 6, 10, 14`,
`4L` rounds: no failure in 60 runs for each case. At `p = q = 0.01` it fails more often for larger `L`, so for this rule with random behaviour at odd vertices the real threshold seems to be below `0.01`.

**Status.** An independent referee (another session, by hand) found no error in the theorem and its proof, and asked for four changes of wording, which are made (`docs/research/postselection/referee_statement34.md`). The extensions below were refereed later (`docs/research/postselection/referee_statement35.md`) and corrected; they are not in Lean. (Later: extension 1 is in Lean, `FTQCLean/FT/LocalDecoder/SweepRule/Schedule.lean`; the theorem in every dimension, for the direction `(1, …, 1)`, and for both sectors of the four-dimensional code is in Lean, `FTQCLean/FT/LocalDecoder/SweepRule/HigherDimension/`; see `old_open_problems_local.md`.)

**Lean.** The theorem is `sweep_threshold` in `FTQCLean/FT/LocalDecoder/SweepRule/Threshold.lean`: for `L ≥ 8` and `p ≤ p₀` the failure probability is at most `T L³ (p/p₀)^(⌊L/4⌋/2800)`, slightly better than above. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
`sweep_memory` is the form with free parameters, and `isBoundary_errors` the deterministic part. The rule may be different in every round, as long as it satisfies `IsSweep`; the sweep direction is any of the eight, but fixed.

| Step | File in `FTQCLean/FT/LocalDecoder/SweepRule/` | Main statement |
|---|---|---|
| model | `Model.lean` | `IsSweep`, `errors` |
| 1 | `Excuses.lean`, `Lift.lean` | `exists_excuses`, `explains` |
| 2 | `Explanation.lean`, `Paths.lean`, `Size.lean` | `System.reg_cluster`, `exists_walk_of_path` |
| 3 | `Window.lean`, `Probability.lean` | `crowded_of_walk`, `sum_crowded_le` |
| 4 | `Filling.lean`, `LogicalClass.lean` | `exists_filling`, `exists_cubes`, `Trivial.step` |

*Differences to the paper proof.* Step 2 has no trees: explanations are closed walks, and two of them are glued along a link (`Reg.glue`). Lemma 2 is then only an identity for one link. A cluster needs no smallest tree, and the functionals only need a sum of at most 0.

### Towards the setting of Vasmer, Browne and Kubica (paper only, not refereed)

Their setting (arXiv:2004.07247, Section II): the rhombic dodecahedral lattice, periodic or with boundaries (two opposite smooth ones, four rough ones), and the eight directions `ω ∈ {(±1, ±1, ±1)}` in turn. While errors occur they change the direction
"after ∼ log L sweeps", in the final part without errors after about `L` sweeps. They found the first number by simulation at `p = q = 0.021`, `L ≤ 41`.

| Change | Result |
|---|---|
| 1. changing directions, periodic lattice | **extends with a named change**: the period must be at least `C log(L T)`; for a constant period the argument breaks, and the clean rule does not remove large loops |
| 2. rhombic dodecahedral lattice, periodic | **extends with a named change**: the functionals depend on the type of the vertex |
| 3. boundaries | **breaks** in Lemma 1, case 3; for a growing period the memory fails for a local stochastic noise of any rate (Statement 35) |

**1. Changing directions.** Let the direction be constant in blocks of at least `τ` rounds, in any order, and let the rounds without faults at the end contain a full block. Put `τ' = min(τ, L)`.

*Claim.* For small `p`, independent of `L`, `T` and `τ`, the failure probability is at most `poly(L, T, τ) (p/p₁)^(c τ')`, `c = 1/54656`. So with a period `c₀ log L` and `T ≤ L^a` it goes to 0 for `p` below a constant that depends on `c₀` and `a`. The bound is then a power of `L` and not exponential.

*The event `B'`.* Put `m₀ = ⌊τ'/4⌋`. `B'` is the event that for some block there is a walk of `m₀` steps, as in Lemma 3, that starts in the space-time region of this block and has at least `m₀/488` different noise points. The noise points of a round are defined with the set `D_ω` of the direction `ω` of that round. `P(B')` is bounded by the sum over all blocks and all starting points.

*Proof.* Cut long blocks, so that all lengths are in `[τ', 2τ')`. Lemma 1 holds in every round with the coordinates `y_i = ω_i x_i` of that round. The functionals of different blocks are different; a set with coordinate differences at most `b` has span at most `3b` for the functionals of any direction.

* Take a connected set `S`, or a cluster, in a block that starts at `t₀`, and refine only back to `t₀`. Let `n` noise points and `r` clusters `R` at the time `t₀` remain, and let `g` be the number of refinements. The count gives `6 (n + r - 1) ≥ g + size(S) - ∑_R span(R)`.
* *Induction over the blocks, outside an event `B'`:* the graph of a cluster at the end of a block does not reach the start of the block. So each `R` has a graph in the block before, with `n_R` noise points, and its coordinate differences are at most `6 (n_R - 1)`. Hence `span(R) ≤ 18 (n_R - 1)`. Join the poles of `R` for the new and
  the old direction by at most four paths with at most `6 (n_R - 1)` steps each. These are walk steps of bounded length at the time `t₀`, not arrows of the graph: the poles for the new functionals need not be vertices of the old graph, and the number of steps is bounded by the coordinate differences of `R`. The count of walks needs no more. Different clusters have disjoint graphs. For the total number `ν = n + ∑ n_R` of noise points this gives
  `g + size(S) ≤ 18 (ν - 1)` and at most `122 (ν - 1)` edges.
* If `S` is at the end of the block and `r ≥ 1`, then `g ≥ τ'`, so `ν - 1 ≥ τ'/18`. The closed walk of at most `244 (ν - 1)` steps is then longer than `m₀ = ⌊τ'/4⌋`, and one of its pieces with `m₀` steps has at least `m₀/488` noise points. So `B'` occurs. Hence outside `B'` one has `r = 0`, and the induction continues.
* Outside `B'` all sets have coordinate differences below `L/32`, so Step 4 holds. After a full block without faults nothing is left. `P(B')` is bounded as in Lemma 3. ∎

*In Lean, with a simpler proof* (`FTQCLean/FT/LocalDecoder/SweepRule/Schedule.lean`): `slow_threshold`: if every direction is used for at least `τ` rounds before it changes, `L ≥ 8` and `p ≤ p₀ = (126 · 750^2000)^(-28)`, the failure probability after `T` noisy and `L` clean rounds is at most `T L³ (p/p₀)^(min(τ, ⌊L/4⌋)/56000)`.
`slow_threshold_log`: so for `p ≤ p₀/e` a period of `56000 log(T L³/ε)` rounds is enough for a failure probability `ε`. There is no upper limit for the length of the blocks. The proof has no induction over blocks and no poles.
It keeps the inequality `λ · length + β ∑ ℓ_i(u_i) ≤ α (n - 1)` for closed walks through four points `u_i` of a cluster with `n` noise points. For a new direction it holds with `5 α`: some permutation `π` of the four points satisfies `|∑ ℓ'_i(u_i)| ≤ 5 ∑ ℓ_i(u_π(i))`, and the walk for `u_π` visits the same points.
In each round the sum improves by 1, and this lowers `α` by a constant amount if `n - 1 ≤ m/49`, which holds without a crowded walk of `m` steps, with `λ = m`. After `m` rounds `α` has its old value.

*A constant period.* The count breaks, because a cluster can pass through many blocks: the gain of one block is `τ`, and the change of the functionals can cost three times the size. This is not only the proof. Without noise a flat square loop with side `s` stays in its plane.
The direction `(1,1)` cuts one corner, and `(-1,-1)` fills it again. In an exact run with the four directions `(1,1), (1,-1), (-1,1), (-1,-1)`, `τ` rounds each, for `τ = 1, 2, 4, 8`, the smallest square that is still there after `160 τ` rounds has the side `2τ + 1`. So for a constant period the removal property is false for loops larger than about `2τ`.
Whether noise itself then removes such loops, as in an Ising model at positive temperature, we do not know. For independent noise a threshold for a constant period is **not refuted**. For local stochastic noise it is refuted by Statement 37.

**2. The rhombic dodecahedral lattice.** Fix `ω = (1,1,1)`. Let `f₀ = (1,1,1)/2`, `f₁ = (-1,1,1)/2`, `f₂ = (1,-1,1)/2`, `f₃ = (1,1,-1)/2`, so `f₀ = f₁ + f₂ + f₃`. There are vertices of degree 8 (type 8), and of degree 4 with the only positive edge `f₀` (type I) or with the positive edges `f₁, f₂, f₃` (type II).

*The rule at type II is a choice.* There the restrictions of the three future faces to `v` have the sum 0. So for a syndrome `{f_i, f_j}` Definition 1 of the paper allows the face `{f_i f_j}` or the two other faces. **We require the single face `{f_i f_j}`**, as in our programs. For the other choice Lemma 1' below is false: the referee found 881 violations at 8638 points. We have no proof for that rule.

*Why the old functionals do not work.* At a vertex of type 8 the rule flips the face `v, v+f₀, v+f_i, v+f₀+f_i`. A linear functional that never grows is then not positive on `f₀`, and one that improves in every round is negative on `f₀`. So their sum cannot be 0. No choice of linear functionals satisfies Lemma 1.

*Change.* Let `g_i = f₀ + f_i` (the steps between vertices of type 8), `x = ∑ z_i(x) g_i`, and

`ℓ_i(x) = z_i(x) + o(x)` for `i = 1, 2, 3`, with `o = 0, 1/4, -1/4` for the types 8, I, II,
`ℓ_0(x) = -(ℓ_1 + ℓ_2 + ℓ_3)(x) - ψ(x)`, with `ψ = 1/3, 0, 2/3` for the types 8, I, II.

*Lemma 1'.* Without faults nearby every syndrome vertex `w` at the time `t+1` has near it, at the time `t`, for `i = 1, 2, 3` a syndrome vertex with `ℓ_i` not smaller, and one with `ℓ_0` larger by at least `1/3`.

*Proof.* The values relative to the base `v` of a flip:

| base | new vertex | `(ℓ_1, ℓ_2, ℓ_3)` | vertices with a syndrome before |
|---|---|---|---|
| 8 | `v + f₀` (II) | `(0, 0, 0)` | `v` |
| 8 | `v + g_1` (8) | `(1, 0, 0)` | `v`, and `v + f₁` with `(1, 0, 0)` |
| II | `v + f₁ + f₂` (I) | `(1, 1, 0)` | `v`, `v + f₁` with `(1, 0, 0)`, `v + f₂` with `(0, 1, 0)` |

The others follow by symmetry. The step `v → v + g_1` occurs only if `f₁` has a syndrome. A trailing vertex of type I has one positive edge, which is impossible for a true syndrome. For `ℓ_0`: along the positive edges `8→I`, `8→II`, `I→8`, `II→8` the sum
`ℓ_1 + ℓ_2 + ℓ_3 + ψ` grows by `2/3, 1/3, 1/3, 2/3`. The rest is case 3 of Lemma 1. ∎

*The count.* The sum of the four functionals is `-ψ ∈ [-2/3, 0]` and not 0. In Lemma 2 this costs at most `4/3` for each edge, and noise points have a span in `[-2/3, 0]`. So the Proposition holds with other constants. In Step 4 a flipped face can have an edge without a syndrome vertex, for example from `v + f₀` to `v + g_1`.
So call two syndrome vertices neighbours if their distance is at most a constant `b` that is larger than twice the diameter of a face, and take components for this relation. All syndrome vertices of a flipped face before and after the flip are then in one component, and faces that belong to different components have no common edge. So the class of each component is constant in time as in Step 4, as long as its diameter is below `L/2`; only the constants change. This includes the Proposition, where links have a displacement of at most `b` instead of 2, and Lemma 3, where a link is a bounded number of walk steps. The components of the errors in Step 4 are taken for the same relation. The other directions are images under the symmetries of the lattice, so part 1 applies too. *Check:* Lemma 1' was tested on 150 random errors, at 36606 points, without a violation, and every syndrome was removed after at most 20 rounds.

**3. Boundaries.** At some vertices on the boundary the rule does nothing although the syndrome there has only positive edges, because the face it needs does not exist or is not in the future (Section IV of 2004.07247; at the rough boundaries for directions that point inwards, at the smooth ones for directions that point outwards). Then case 3 of
Lemma 1 fails: such a vertex keeps its syndrome and has no excuse with `ℓ_0` larger. In the lattice of that paper with `L = 5` we counted 54 of 227 faces whose single error is not removed in 12 rounds by one, two or three of the eight directions.

* *No constant direction works for all boundaries.* The rough boundaries at opposite sides need opposite directions.
* *Period `C log L`, as part 1 needs.* In a block with a bad direction, errors at the boundary are not removed. What this does to the logical class is Statement 35. An earlier version of this text expected a failure because of errors at the *rough* boundaries. That was wrong: the logical sheets lie along the *smooth* boundaries.
* *Constant period.* The boundary is then harmless for small `p τ`, but part 1 breaks in the bulk.

*Possible ways out, none of them proved:* a direction that depends on the place, constant in time, and good at the nearest boundary (then the functionals must fit together where the directions change, and a simple test shape with a flat side across such a line already gives no gain for piecewise linear functionals); a different rule at the bad vertices; or a proof for a constant period
that uses the noise.

**What this means for the question in print.** If the proofs above are correct, the answer is yes for the periodic lattices of 2004.07247 (on the rhombic dodecahedral lattice for the rule with a single face at type II), with a fixed direction or with a period of at least `C log(L T)`. For the lattice with boundaries and a period that grows with `L`, Statement 35 speaks against a threshold for local stochastic noise (with the limits given there). For the cubic lattice, Statements 36 and 37 exclude it for a constant period (torus and boundaries) and for any period (boundaries). For independent noise the question is open.

## Statement 35 (no threshold for the sweep rule with boundaries, a growing period and local stochastic noise: paper and computer check; refereed, corrections made)

**What Vasmer, Browne and Kubica claim** (arXiv:2004.07247). Theorem 1: a threshold for the lattice with boundaries with *perfect* measurements. For noisy measurements only numbers, for independent noise with `q = p`:

* "We find that the sustainable threshold of toric codes defined on this lattice family is `p_sus ≈ 2.1%`" (Section II D, rhombic dodecahedral lattice with boundaries, `L ≤ 41`); for cubic lattices "with and without boundaries" `p_sus ≈ 1.7%` (Supplementary Note 2).
* The schedule: "changing direction after `∼ log L` sweeps in the error-suppression phase and `L` sweeps in the perfect decoding phase gave the best performance". The eight directions are used in turn.

**Theorem** (it relies on a computer check of the tiles, done for `L = 9, …, 16, 20, …, 24, 28`, see step 1; for other `L` this check is not proved). Take their rhombic dodecahedral lattice with boundaries, `L ≥ 9`, and the sweep rule once in each round. Let the schedule contain a block of `τ(L)` rounds with one direction that points out of one of the smooth boundaries, with `τ(L) → ∞` as `L → ∞`, in any way, for example `τ = c log L`. Then for **every** `p > 0` there is a local
stochastic noise of rate `p`, with perfect measurements, such that at the end of this block, after their final decoding without errors (Algorithm 1), the probability of a logical error tends to 1.

So, if the tiles stay frozen for all `L`, a threshold theorem for local stochastic noise and all reading times, as in Statement 34, is impossible for this lattice and a growing period. Four of the eight directions point out of a given smooth boundary, so every schedule with all directions has such blocks, and the memory fails if it is read directly after one of them.
We do not prove a failure at later times. If blocks with other directions follow, `S` stays, but the holes `H` below change before the final decoding, and Theorem 1 of the paper says nothing about that.

**What it does not say.**

* It does **not** refute the numbers above. They are for independent noise and small `L`. The noise here is chosen by an adversary (it withholds errors), and the theorem needs `p^24 τ ≫ 1`: with `τ = c log L` this means `L > exp(C p^(-24))`. This has no practical meaning.
* Nothing is proved for independent noise. The simulations below suggest the same mechanism.
* It is about this lattice. The smooth boundary of the cubic lattice of their Supplementary Note 2 has no bad vertices, and the argument does not apply there.

*Proof.* Coordinates as in the paper; the smooth boundaries are at the ends of the `x` direction. Let `S` be the sheet of faces next to the smooth boundary: the faces whose vertices have `x ≥ 1/2` with equality for some vertex. It has no syndrome, ends at the four rough boundaries, and crosses a line in the direction `x` an odd number of times. So it is a logical operator.

1. *Frozen tiles.* The rule cannot move a large part of `S` when `ω` points out of the smooth boundary, because faces it needs are missing. A bounded nonempty subset of `S` itself is never frozen in the bulk. So the tiles are *relaxed* regions: add a region of `S` to the tiles that are already there and run the rule to its fixed point; the tile is the difference. A tile contains faces outside `S`, and tiles can overlap.
   There are three families of tiles, for cells of side 4 (in units of the cubic lattice), each tile a set of at most 24 faces near one cell. **Computer check,** for each of the four directions:
   * every union (sum modulo 2) of tiles of the first family is a fixed point of the rule;
   * every union of the first family (complete) and any tiles of the second is a fixed point, and the same for the first two families and any tiles of the third;
   * more generally every set of tiles is a fixed point if with each tile it contains the tiles of the earlier families within two cells (this is what step 2 produces);
   * the sum of all tiles modulo 2 is exactly `S`.

   The rule is local, so for each vertex one has to check the sets of tiles that touch it. We did this for the complete lattices with `L = 9, …, 16`. The referee reproduced the tiles face for face with independent code, and checked also `L = 20, …, 24` and `28`. We expect the same for all `L`, since the tiles repeat with the period 4 and seem to depend at the rough boundaries only on `L mod 4`; **this is not proved**.
2. *The noise.* Take independent errors of rate `p` on all faces in all rounds as *candidates*. The noise uses only some of them: a subset of an independent set of rate `p` is local stochastic with rate `p`, also if it is chosen with knowledge of everything. Before the block no candidate is used, so there are no errors at its start. In the three thirds of the block the noise uses a set of candidates
   exactly when they are all faces of a missing tile (also those outside `S`) of the family 1, 2, 3 in the same round, and all tiles of the earlier families within two cells are present. By 1 the rule never changes anything.
3. *Few holes.* Let `W_t` be the event that in no round of its own third all faces of the tile `t` are candidates. It depends only on the candidates of these faces, and `P(W_t) ≤ ε = (1 - p^24)^⌊τ/3⌋`, which tends to 0. By induction over the families, a missing tile has a tile `t` with `W_t` within a bounded number of cells.
   At the end the error is `S + H`, and each face of `H` lies in a missing tile. If `r` given faces are in `H`, there are at least `c r` different tiles with `W_t` near them, and among these at least `c' r` with pairwise disjoint faces, because each tile meets a bounded number of others. For disjoint faces the events are independent. The number of choices is at most `C^r`, so the probability is at most `(C ε^(c'))^r`: `H` is local stochastic with a rate `ε' → 0`.
4. *Decoding.* `S` has no syndrome, so the decoder does the same for `S + H` as for `H`. We use the proof of Theorem 1 of the paper for `H`. Its deterministic part says that the decoder corrects every error without a chunk of level `m* = O(log L)`; for this part, on the lattice with boundaries, we rely on the paper as published.
   Its probability bound is taken from Kubica and Preskill (arXiv:1809.10145, Appendix D.2) and uses the van den Berg–Kesten inequality, so it needs independent noise. `H` is not independent, and we replace this bound by a count:

   *A chunk of level `n`* (the definition of Kubica and Preskill, Appendix D.2) is a face for `n = 0`, and the disjoint union of two chunks of level `n - 1` with a diameter of at most `Q^n / 2` otherwise. So it has `2^n` faces. Let `A_n` be the largest number of chunks of level `n` (with their division into halves) that contain a given face. The half with the given face can be chosen in `A_(n-1)` ways. The other half has a face at distance at most `Q^n`, so there are at most `c Q^(3n) A_(n-1)` choices.
   Hence `A_n ≤ c Q^(3n) A_(n-1)²` with `A_0 = 1`, and `A_n ≤ C₁^(2^n)` with `log C₁ = ∑_n (log c + 3 n log Q) / 2^n < ∞`. So the probability that `H` contains a chunk of level `n` is at most `O(L³) (C₁ ε')^(2^n)`.

   For `n = m*`, `2^(m*)` is a power of `L`, so this tends to 0 when `C₁ ε' < 1`. Then the decoder corrects `H` up to a stabilizer, and what remains is `S`. ∎

**Checks and simulations.**

* *The lattice.* We built it from the text. The rule then has bad directions exactly as the paper says: single errors at each rough boundary are not removed for the four directions that point inwards, and only for these. For this a vertex must be allowed to move a syndrome with one edge if the other edge of the face is missing; otherwise the rough boundaries never work. This is Definition 1 taken literally. (For the cubic lattice, Statement 36 is about the other rule.)
* *Two sentences of the paper* do not fit the lattice that its text defines (noted by the referee). "Some faces in L only have one or two edges": the faces have 4 or 2 edges; faces with one edge occur only if one adds rhombi with one centre, and that code has more than one logical qubit. "For each such vertex, there are two problematic directions (both of which point outwards)": with Definition 1 taken literally all four outward directions fail at the vertices next to the smooth boundary.
  The paper does not define its "trailing vertex condition" precisely, so this may be a matter of definition. The proof needs only that outward directions fail.
* *End to end*, `L = 16`: without holes the final decoder returns the logical operator `S`; also with 10 % of the cells empty, in 8 of 8 runs.
* *Independent noise*, `p = q`, a slab with two smooth boundaries, periodic in the other directions, four rows of cubes thick, only outward directions, 8000 rounds. Numbers of failures in 16 runs (logical error or a syndrome that is not removed), for periods `4, 6` (8, 12 cubes) in the plane: `p = 0.006`: 5, 5 (fixed direction) and 8, 6 (four outward directions in turn, 60 rounds each); `p = 0.01`: 12, 11 and 8, 9.
  The failure does not decrease with the size, as a bounded lifetime of the boundary layer would give. For 800 rounds and widths of at least 8 cubes there was one failure in 288 runs, at `p = 0.01`.
* *All eight directions*, 60 rounds each, 800 rounds, `p ≤ 0.01`: no failure for these sizes.
* *Rough boundaries of the cubic lattice*, direction pointing into two rough boundaries for all times: the errors at the edge between them grow into the bulk, and the class is lost after about `0.08 L/p` rounds (`L = 7, 11, 15`, `p = 0.002, 0.008`). So a fixed direction is no solution, but with a period of `c log L` this region stays much smaller than `L`.
  With one rough boundary and periodic conditions the syndrome stays within about 12 layers. (Here the rule does nothing at a vertex with a single edge.)

**What to conclude.** For the lattice with smooth boundaries of this type, the period must be bounded for a threshold with local stochastic noise. For a bounded period the bulk needs a new argument (part 1 above). For the cubic lattice with boundaries the same is true for another reason, see Statement 36. (An earlier version of this text expected a threshold there with a period `C log(L T)`. That was wrong for local stochastic noise.)

**Status.** Refereed by another session (`docs/research/postselection/referee_statement35.md`): no fatal error. The wording of step 1, the independence argument in step 3, the counting bound in step 4 and the claim about schedules were corrected after this report; the referee read the new texts of steps 3 and 4 again and found no error. Not proved: that the tiles are frozen for all `L`. Taken from the paper: the deterministic part of its Theorem 1 with boundaries. The scripts are in `docs/research/scripts/sweep_boundaries/`.

## Statement 36 (cubic lattice with boundaries: no threshold for a growing period and local stochastic noise; paper and simulation, refereed; for one of two readings of the rule)

**The lattice.** Supplementary Note 2 of arXiv:2004.07247: vertices in `[0, L] × [0, L] × [0, H-1]` (there `H = L`), qubits on faces, checks on edges, but no qubits and no checks in the planes `x = 0, L` and `y = 0, L` (rough boundaries). The boundaries in the `z` direction are smooth. The eight sweep directions `(±1, ±1, ±1)` are used in turn, each for `τ` rounds.
The paper reports `p_sus ≈ 1.7%` for independent noise, from simulations.

**The rule.** In the direction `ω`, a vertex whose marked edges all point forward and are two, `i` and `j`, flips its forward face `ij`. A vertex with a single marked edge does nothing. Such vertices exist, without measurement errors, only at rough boundaries. **This is our choice of rule.** Definition 1 of the paper, taken literally, flips a face at such a vertex: the face `ij` has the single marked edge as its restriction to the vertex. With that rule a straight wall moves in all eight directions, and the theorem does not apply.
Two things in the paper speak for our choice: condition 5, which is a condition on the code and not a part of Definition 1, asks for faces with the same causal diamond as the marked edges, and there are none here; and some syndromes near the boundary are called immobile. We do not know which rule the program of the authors uses for the cubic lattice, so **we do not claim the theorem for their decoder**.
Statement 35 uses the literal rule for the rhombic dodecahedral lattice, since there the other choice would never clean the rough boundaries. On the cubic lattice our choice cleans single errors at each rough boundary in some direction.

**Theorem.** Let `p > 0`, `δ = 34 τ e^(-pτ/2) ≤ 1/2` (true for all `τ ≥ C log(1/p)/p`), and any order of the eight directions. There is a local stochastic noise of rate `p`, with perfect measurements, such that after `L` cycles (`8 τ L` rounds), with probability at least `1 - 2 L δ^L`:

* no later sequence of sweeps without noise, of any length and in any directions, brings the error back to a stabilizer. It ends with a syndrome or with a logical error.

Directly after the last phase with noise, the expected number of faces in which the error differs from a logical operator of `L²` faces is at most `4 δ L`. So a better final decoder does not help either, if the memory is read at this time.

So for every rate `p` there is a finite period `τ₀(p)` from which on the memory time is only linear in `L`. In particular there is no threshold for periods that grow with `L`, for example `c log L` with any `c`. (The paper recommends such a period in the error-suppression phase.)

*Proof.* Fix `z₀`. The faces in the plane `z = z₀` form columns `x = 0, …, L-1` of `L` faces each. All of them together are a logical operator `S`.

1. *Height model.* Consider errors of the form: the first `n(x)` faces of each column `x`, `0 ≤ n(x) ≤ L`. The marked edges lie in the plane, on the graph of `n`. A vertex on this graph has exactly two marked edges that are both forward only at a step, and then the rule flips the face in the plane at this step. So the form is preserved. In a round with the direction `ω`, with `x' = x - ω_x` (if `x'` is a column):
   * *up phase*, `ω_y = +1`: `n(x)` increases by 1 if `n(x') > n(x) > 0`;
   * *down phase*, `ω_y = -1`: `n(x)` decreases by 1 if `n(x') < n(x) < L`.

   A constant `n` does not change: a straight wall is immobile.
2. *The noise.* Every face has in every round independently a candidate with probability `p`. The noise uses only the following candidates. In the first up phase of cycle `j`, if `n(x) < j`, the candidate at the next face of the column `x`. The set of used candidates is part of the independent set, so it is local stochastic of rate `p`.
3. *Deficits.* Let `d_j(x) = j - n(x) ≥ 0` after this phase. In up phases `n(x)` does not decrease, and the rule never raises it above a neighbour. In `s` rounds of down phases it decreases at most to the smallest value at distance `≤ s`. Hence

   `d_j(x) ≤ max(0, max_{|x'-x| ≤ 8τ} d_{j-1}(x') + 1 - K_j(x))`,

   where the `K_j(x)` are independent and binomial with parameters `τ, p` (in each round the relevant candidate is new).
4. *Counting.* If `d_L(x) ≥ r ≥ 1`, follow the maximum back until the deficit is 0. This gives `m ≥ r` columns in successive cycles with `∑ (1 - K) ≥ r`, so `∑ K ≤ m - r`. For fixed columns this has probability at most `2^(m-r) (1 - p/2)^(mτ) ≤ 2^m e^(-pτm/2)`, and there are at most `(17 τ)^m` choices. The sum over `m ≥ r` is at most `2 δ^r`.
5. *End.* `r = 1, 2, …` gives an expected number of missing faces of at most `4 δ L` after the up phase with noise of cycle `L`. `r = L` gives: `n(x) ≥ 1` for all `x`, with probability at least `1 - 2 L δ^L`. By 1 this remains true in all later rounds without noise, since a height decreases only to the height of a neighbour. An error with `n ≥ 1` is not a stabilizer: it has no syndrome only if `n = L` everywhere, and then it is `S`. ∎

**What it does not say.**

* Nothing about independent noise, and so nothing against the numerical threshold. The noise here withholds its errors in the down phases. Independent noise lowers the wall there as much as it raises it in the up phases, by the reflection `y → -y`.
* The sizes have no practical meaning: `τ = c log L ≥ τ₀(p)` needs `L ≥ exp(C log(1/p) / (c p))`. The rule helps the noise, since one new face in an up phase grows along the wall with speed 1. So we expect the true condition to be `p τ² ≥ C log(1/p)`; this is not proved.
* Nothing for periods below `τ₀(p)`. For these see Statement 37: they fail too.
* Not covered: the variant in which a vertex with a single marked edge at a rough boundary flips a face. Then the ends of the wall move, and the height model is wrong.
* The torus is not concerned. Statement 34 holds there; the walls here exist because strings can end at the rough boundaries.

**Simulation.** `docs/research/scripts/sweep_boundaries/cubic_wall.py` runs the three-dimensional rule on the whole lattice and compares it in every round with the height model: no difference. With the noise of step 2: `(L, p, τ) = (8, 0.05, 100), (12, 0.05, 120), (16, 0.1, 60)`: logical error in each run (one run each, random order of the directions; the referee found the same in 5 of 5 runs for the first and the third).
  For smaller periods the outcome depends on the run. With 8 runs each and random orders: `(12, 0.02, 60)`: 6 corrected, 1 with a syndrome left, 1 logical error; `(16, 0.05, 30)`: 7 corrected, 1 with a syndrome left. The referee, with one fixed order, found 5 of 8 and 2 of 4 corrected.

**Status.** Refereed by another session (`docs/research/postselection/referee_statement35.md`, Section 5): no error in the proof for this rule; the description of the rule and of the simulation was corrected after the report. Not in Lean.

## Statement 37 (a constant period: no threshold for local stochastic noise; the torus is proved in Lean, the lattice with boundaries only on paper)

**On the torus: proved in Lean, and stronger than the paper version below.** `FTQCLean/FT/LocalDecoder/SweepRule/Balanced*.lean` (`Plane.lean`, `NoThreshold.lean`), namespace `SweepRule.Balanced`:

* `no_threshold`: let `disp t` be the number of rounds before `t` with `(ω_x, ω_y) = (+,+)` minus the number with `(-,-)`, and `disp' t` the same for `(+,-)` and `(-,+)`. If both are at most `m` in absolute value for all `t`, then for every `p` there is a local stochastic noise of rate `p`, with perfect measurements, such that after `T` rounds the errors are a complete plane, for ever if no more noise follows, with probability at least `1 - L² (1 - p^(16m+8))^T`.
* `no_threshold_periodic`: the eight directions in any fixed order, `τ` rounds each (`m = 2τ`). For `T ≥ p^(-(32τ+8)) (2 log L + log(1/ε))` the errors are not a stabilizer with probability at least `1 - ε`. **So the life time is at most of order `log L`**, not `L²`.

*The simpler proof.* In the plane the rule is monotone: a face takes the value of the three faces behind it if these agree. Take the *boundary* of an octagon, one face thick on the straight and two faces on the diagonal sides (the octagon is a square of side `4m + 2` with cut corners). It has at most `16m + 8` faces. One round only displaces its diagonal sides, and by at most `m` in total. So this tile stays for ever. By monotonicity unions of tiles stay too, so no concave corners have to be studied, and tiles can be added everywhere at the same time.

* `no_threshold_sublog`: if `(32τ + 8) log(1/p) ≤ a log L`, the memory is lost after `L^a (2 log L + log(1/ε))` rounds.

*Constant against logarithmic periods: settled up to constants.* A first version used full octagons with about `16 m²` faces and left the range between `√(log L)` and `log L` open. With the thin boundary the life time is at most `p^(-(32τ+8)) (2 log L + log(1/ε))`. So for `τ = o(log L)` it is smaller than every power of `L`, at every fixed rate `p > 0`: **no threshold**.
For `τ ≥ C log(L T/ε)` there is a threshold (`SweepRule.slow_threshold_log`, Lean, Statement 34, extension 1). So for the eight directions in turn on the torus and local stochastic noise, a period of the order `log L` is necessary and sufficient for life times that are powers of `L`. The constants are far apart, and for independent noise nothing is proved.

**The paper version, also for the lattice with boundaries.**

**Theorem.** Take the cubic lattice with boundaries of Statement 36, and the same rule. Let the eight directions be used periodically in any fixed order, each for `τ ≥ 1` rounds, and let `L ≥ 4τ + 1`. For **every** `p > 0` there is a local stochastic noise of rate `p`, with perfect measurements, that produces a logical operator without syndrome within

`T ≤ 8 τ (2 N p^(-100 τ²) + 1)` rounds, `N ≤ (L / (4τ+1))²`, with probability at least `1 - e^(-N/4)`. The probability is over the independent candidates of the noise (step 5).

The same holds for the periodic cubic lattice. There the convention for vertices with a single marked edge plays no role, because such vertices do not occur.

**Consequence with Statement 36.** On the lattice with boundaries every period fails: for each `p > 0` there is `C(p)` such that for every `τ` and all large `L` some local stochastic noise of rate `p` destroys the memory within `C(p) (L² + τ L)` rounds, with a probability that tends to 1. So the eight directions in turn, for equal times, never give a threshold for local stochastic noise on this lattice.
On the torus there is no contradiction with Statement 34: a fixed direction works, and a period of `C log(L T)` works. For a constant period the life time is at most `C(τ, p) log L` (Lean).

*Proof.* All errors are in one plane `z = z₀`. A vertex in this plane never has a marked edge in the direction `z`, so the error stays in the plane, and only the two signs `(ω_x, ω_y)` matter. Each pair of signs is used for `2τ` rounds in a cycle.

1. *One corner.* Let the error be a region with a right-angled corner, for example the quadrant `x, y ≥ 0`. Let `c` be the number of diagonal layers that are cut off; `c = 0` is the full corner. This is the corner with low `x` and low `y`. One round with `(+,+)` cuts one more layer: `c → c + 1`. One round with `(-,-)` puts one back: `c → max(c - 1, 0)`. The other two pairs of signs do nothing.
   For a corner of the complement the same holds with region and complement exchanged, and for the other orientations after a reflection.
2. *One cycle.* So `c` is a walk reflected at 0 with `2τ` steps up and `2τ` steps down in a fixed order. The map of one cycle is `c → max(c, m)` with a constant `m ≤ 2τ` that depends on the order. If one starts with `c ≤ m`, then `c ≤ 2τ` all the time.
3. *Shapes.* Let all sides of the region have length at least `4τ + 1`. Then the corners do not influence each other. So with `G` the map of one cycle, `G(E)` differs from `E` by at most `m` layers at each corner, and `G(G(E)) = G(E)`. A side that ends at a rough boundary ends there with a single marked edge, which does not move.
4. *Tiles.* Divide the plane into `N` tiles with sides between `4τ + 1` and `8τ + 1`, and let `E_k` be the union of the first `k` tiles, row by row from the corner `(0,0)`. `E_k` has at most two corners in the interior, and its sides are long enough. So `F_k = G(E_k)` is a fixed point of `G`. `F_0 = 0`, and `F_N` is the complete plane `S`, a logical operator without syndrome.
   The set `D_k = F_(k+1) + F_k` consists of one tile and at most four corners, so `|D_k| ≤ 81 τ² + 12 τ² ≤ 100 τ²`.
5. *Noise.* Take independent candidates of rate `p`. At the start of a cycle with the error `F_k`, the noise uses the candidates of this round if they contain all of `D_k`, and then exactly `D_k`. Otherwise it does nothing, and it does nothing in all other rounds. The used set is part of the independent set, so it is local stochastic of rate `p`. At the start of each cycle the error is some `F_k`, and `k` increases with probability at least `p^(100τ²)`, independently.
   After `2 N p^(-100τ²)` cycles there are `N` successes except with probability `e^(-N/4)` (Chernoff). ∎

On the torus `E_k` has at most four corners while a row or the last rows are open, again with long sides, and the constant 100 has to be replaced by a slightly larger one.

**About the condition `p τ²`** in Statement 36. It is not the border of a region with a threshold. For small `p τ²` the wall does not climb by single errors, but large shapes do not shrink either, since the opposite directions undo each other exactly. So nothing removes them, and the noise can wait for the rare event that adds a tile. What changes is only the constant: `p^(-O(τ²))` instead of `poly(τ)`.

**What it does not say.**

* Nothing about independent noise. For independent noise new errors also act on the sides and corners of a loop, and this could remove large loops, as in an Ising model at low temperature. That would be the mechanism behind the numbers of arXiv:2004.07247, and it needs a different proof. We have none.
* The time is `p^(-O(τ²)) L²`, polynomial in `L` but large. For `τ ~ L` the bound is not small.
* Directions with unequal times are not covered, except that on the torus the Lean theorem needs only bounded differences of the times of opposite directions. On the torus unequal times can help, a fixed direction being the extreme case. On the lattice with boundaries we expect that they do not: a region at the corner `(0,0)` profits from an excess of `(+,+)`, and one at the corner `(L,L)` from an excess of `(-,-)`. This is not proved.
* Rules with memory, random rules, and directions that depend on the place are not covered.

**Simulation.** `docs/research/scripts/sweep_boundaries/tiles.py`, with the three-dimensional rule: `G(G(E)) = G(E)` for all shapes `E_k` with `L = 3(4τ+1) + 2` and for one square in the bulk, for `τ = 1, 2, 3` with 60, 12 and 3 random orders. With the noise of step 5 (`τ = 1`, `L = 11`, `p = 0.9` to make the waiting times short) both runs ended with the complete plane and no syndrome. The torus was not simulated, only the square in the bulk.

**Status.** The torus: in Lean. The paper proof was refereed by another session (`docs/research/postselection/referee_statement37.md`): no error; the referee simulated only the torus. The lattice with boundaries is not in Lean, and it uses the same choice of rule as Statement 36.

## Not covered

An automaton with `O(log L)` bits and mean time `O(log L)`; uniform
circuits; exactly `exp(-Ω(L))` with polylogarithmic
memory; preparations and readouts of finite duration; unbounded couplings to the environment;
faulty classical processors, apart from majorities of copies (`noisy_invariant_memory`); an order of
activation that depends on the faults; invariant machines with polylogarithmic memory and an explicit
exponent in dimension `D ≥ 3` (Statements 15 and 16 have `D = 1, 2`); memory lower bounds;
optimized constants;
Lake's conjecture `η = 1` for his own message-passing decoder.

## Status

* Statement 1: proved. `FTQCLean/FT/LocalDecoder/Latency/PackingBound.lean`, `FTQCLean/FT/LocalDecoder/Latency/TorusLogTime.lean`
  (`prob_valid_le`, `prob_not_valid_ge`, `exists_log_le_mean_time`).
* Statement 2: proved. `FTQCLean/Binary/UnionFind/ClusterAutomaton.lean`,
  `FTQCLean/Binary/UnionFind/Automaton.lean`, `FTQCLean/FT/Decoding/UnionFind/AutomatonTail.lean`,
  `FTQCLean/FT/LocalDecoder/Latency/ToricAutomaton.lean` (`decoder_isLocal`, `decoder_bounds`).
* Numerical checks: the automaton was simulated on `L = 8, 12` (130 samples, always a valid
  correction, and the short epoch agreed with the long one whenever its parameters sufficed); the
  packing bound was compared with all `0`-local rules on a ring of 12 edges.
* Statement 3: proved. `FTQCLean/Binary/UnionFind/WitnessMulti.lean`,
  `FTQCLean/FT/Decoding/UnionFind/Locality.lean`, `FTQCLean/FT/LocalDecoder/Latency/TorusOptimalTime.lean`
  (`windowed_isLocal`, `windowed_bounds`, `theta_log`).
* Statement 4: proved. `FTQCLean/FT/LocalDecoder/Automata/Pipeline.lean` (`pipeline_read`),
  `FTQCLean/Binary/UnionFind/AutomatonRule.lean`, `FTQCLean/FT/LocalDecoder/Latency/LocalMemory.lean`
  (`prob_memory_fail_le`, `correction_congr`, `card_site_le`), `FTQCLean/FT/LocalDecoder/Latency/LocalMemoryWindow.lean`
  (`prob_memory_fail_log_le`, `prob_window_memory_fail_le`).
* Statement 5: proved. `FTQCLean/FT/Limits/NoiseThreshold/RingParity.lean`, `FTQCLean/FT/Limits/NoiseThreshold/ParityReadout.lean`,
  `FTQCLean/FT/LocalDecoder/Latency/ReactionTime.lean` (`errorProb_eq_half_of_ball`, `errorProb_ge`,
  `exists_errorProb_ge_of_le_log`), `FTQCLean/FT/LocalDecoder/Latency/ReactionTimeUpper.lean` (`prob_transcript_ne_le`,
  `prob_transcript_ne_log_le`).
* Statement 6: proved. `FTQCLean/FT/LocalDecoder/Latency/LocalMemoryLower.lean` (`prob_stream_valid_le`,
  `prob_stream_not_valid_ge`).
* Statement 5 in one theorem: proved. `FTQCLean/FT/LocalDecoder/Latency/ReactionTimeTheta.lean` (`reaction_time_theta`).
* Statement 7: proved. `FTQCLean/Binary/UnionFind/DoublingGrowth.lean` (`sum_stage_le`),
  `FTQCLean/FT/Decoding/UnionFind/DoublingWitness.lean`, `FTQCLean/FT/Decoding/UnionFind/DoublingPath.lean`,
  `FTQCLean/FT/Decoding/UnionFind/DoublingAutomaton.lean` (`run_out_early`, `run_out_final`, `run_same`),
  `FTQCLean/FT/Decoding/UnionFind/DoublingTail.lean`, `FTQCLean/FT/LocalDecoder/Latency/ToricDoubling.lean`
  (`doublingDecoder_isLocal`, `doublingDecoder_memory`, `doublingDecoder_bounds`).
* Statement 8: proved. `FTQCLean/FT/Decoding/UnionFind/LocalResidual.lean` (`exists_residual`),
  `FTQCLean/FT/Counting/Percolation/SeparatedBad.lean`, `FTQCLean/Binary/UnionFind/CoarseGraph.lean`,
  `FTQCLean/FT/LocalDecoder/Latency/SpaceTimeCoarse.lean`, `FTQCLean/FT/LocalDecoder/Latency/CoarseNoise.lean` (`isLocalStochastic_coarse`),
  `FTQCLean/FT/LocalDecoder/Hierarchical/HierarchicalDecoder.lean`, `FTQCLean/FT/LocalDecoder/Hierarchical/HierarchicalTail.lean` (`suppresses_hier`),
  `FTQCLean/FT/LocalDecoder/Latency/StreamingDecoder.lean` (`composeStream_computes`), `FTQCLean/FT/LocalDecoder/Latency/SmallMemory.lean`
  (`small_memory`, `loglog_memory`).
* Statement 9: proved. `FTQCLean/FT/LocalDecoder/Hierarchical/FloodRegister.lean` (`flood_succ`), `FTQCLean/FT/LocalDecoder/Hierarchical/SiteDecoder.lean`
  (`composeState_succ`, `composeSite_computes`), `FTQCLean/FT/LocalDecoder/Hierarchical/SiteMemory.lean` (`site_memory`,
  `site_memory_root`, `site_memory_subpolynomial`).
* Statement 10: proved. `FTQCLean/Binary/GateCost.lean` (`Cost`),
  `FTQCLean/Binary/UnionFind/Gates.lean` (`cost_corrAt`), `FTQCLean/FT/LocalDecoder/Hierarchical/LocalGates.lean`,
  `FTQCLean/FT/LocalDecoder/Hierarchical/GateDecoder.lean` (`gateCompose`), `FTQCLean/FT/LocalDecoder/Hierarchical/GateMemory.lean` (`gate_memory`,
  `gate_memory_root`).
* Statement 11: proved. `FTQCLean/FT/LocalDecoder/Hierarchical/MessageDecoder.lean` (`msgState_step`, `msgOut_computes`),
  `FTQCLean/FT/LocalDecoder/Hierarchical/MessageCost.lean` (`msgCompose`), `FTQCLean/FT/LocalDecoder/Hierarchical/PolylogMemory.lean`
  (`polylog_memory`).
* Statement 12: proved. `FTQCLean/FT/LocalDecoder/Automata/AsyncMachine.lean` (`asyncRun_eq`, `le_count`, `sum_applied`),
  `FTQCLean/FT/LocalDecoder/Automata/AsyncNoise.lean` (`outcome_of_events`, `outcome_toFault`, `isLocalStochastic_toFault`),
  `FTQCLean/FT/LocalDecoder/Automata/AsyncMemory.lean` (`asyncFails_iff`, `count_eq_of_fair`, `async_memory`).
* Statement 13: proved. `FTQCLean/FT/LocalDecoder/Automata/UniformMachine.lean` (`uniform_fails`, `card_halfChain_le`).
* Statement 14: proved. `FTQCLean/Binary/UnionFind/Equivariant.lean` (`eqCorr_shift`, `eqCorr_congr`,
  `relBd_eqCorr`), `FTQCLean/FT/LocalDecoder/Automata/InvariantDecoder.lean` (`free_of_near`, `timeSum_mem_of_sparse`),
  `FTQCLean/FT/LocalDecoder/Automata/InvariantMachine.lean` (`run_floodMachine`, `not_runFails`),
  `FTQCLean/FT/LocalDecoder/Automata/InvariantMemory.lean` (`invariant_memory`, `invariant_memory_exp`,
  `invariant_memory_linear`).
* Statement 15: proved. `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/Level.lean` (`conservation`, `cover`,
  `Isolated.out_eq_zero`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/Chain.lean` (`level_step`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/Machine.lean` (`sweeper`, `card_state`, `sweeper_corrects`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/Memory.lean` (`hierarchy_of_no_chunk`, `prob_chunk_le`,
  `prob_sweeper_fails_le`, `polylog_invariant_memory`).
* Statement 16: proved. `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/Gather.lean` (`gconservation`, `gcover`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/GatherBox.lean`, `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/GatherWave.lean` (`Isolated₂.gathered`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/PlaneChain.lean`, `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/PlaneLevel.lean` (`planeLevel`,
  `clear_box`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/PlaneStep.lean` (`level_step₂`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/PlaneMachine.lean` (`planeSweeper`, `card_planeState`,
  `planeSweeper_corrects`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/PlaneMemory.lean` (`prob_chunk_le₂`,
  `prob_planeSweeper_fails_le`, `toric_invariant_memory`).
* Statement 17: proved. `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/JointMemory.lean` (`relBd_dual`, `exists_fails_le`,
  `toric_invariant_memory_joint`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/CircuitFrame.lean` (`layer_bijective`,
  `outcomes_phen`, `accum_phen`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/CircuitMemory.lean` (`cause`,
  `circuit_fails_le`, `dual_faceEdge`, `dual_starEdge`, `circuit_invariant_memory`).
* Statement 18: proved. `FTQCLean/FT/LocalDecoder/Automata/AdditiveMachine.lean` (`additive_fails`).
* Statement 19: proved. `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/CircuitHilbert.lean` (`partner_star`, `partner_face`,
  `frame_link`, `start_eq_evolved`, `record_eq_outcome`, `compat_errorsOf`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/HilbertMemory.lean` (`records_dual`, `restores_of_not_fails`,
  `restores_superposition`, `physical_invariant_memory`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/PauliChannelMemory.lean` (`IsLocalStochastic.of_independent`,
  `traceDistance_decodedState_le`, `pauli_channel_memory`).
* Statement 20: proved. `FTQCLean/FT/Hamiltonian/FaultPaths/SignedNoise.lean` (`Expands.norm_sum_le`, `expands_isBad`),
  `FTQCLean/FT/Noise/Location/IndependentChannels.lean` (`norm_form_le`, `traceDistance_le_of_expands`),
  `FTQCLean/FT/Hamiltonian/FaultPaths/LocalFamilies.lean`, `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/BoxHierarchy.lean` (`rest_near`,
  `hierarchy_of_no_bad`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Decoder/BoxMemory.lean` (`restores_of_no_bad`),
  `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/ChannelCircuit.lean` (`noisyRound_basis`, `noisyMemory_expand`,
  `complete_noisyMemory`), `FTQCLean/FT/LocalDecoder/SweepingMachine/Circuit/ChannelMemory.lean` (`general_channel_memory`).
