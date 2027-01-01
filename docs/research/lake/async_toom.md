# Toom's rule for the four-dimensional toric code in continuous time

Date: 2026-12-25. A proof on paper. **The theorem of Section 3 for small steps is in Lean**, uniform in `q`, in `FTQCLean/FT/LocalDecoder/SweepRule/Async/`: `SweepRule.Dim.async_threshold` for one sector and every `d ≥ 2`, and `SweepRule.Dim.async_threshold_both` for both sectors in `d = 4`, where the errors of the two sectors may be correlated in any way (so `Y` errors are included). Both are for times that are multiples of the length of a block. **The master equation of Section 3.1 is in Lean too**: `SweepRule.Dim.toom_memory` in `Async/Lindblad.lean`, for `exp(t 𝓛) ρ`, every `t > 0`, every state `ρ` of the code space (without a reference system), and rates of the noise that may differ from face to face. Not in Lean: 3.2 and Section 9. Another session refereed the note (`referee_async_toom.md`) and found no fatal error. After its reports the definition of a bad cube, one constant, one distance and several citations were corrected. Section 3.2 was only a sketch then; the version below was written after the first reports and then refereed: correct, with changes of the wording. The trace rules of Section 4 were tested by simulation.

## 1. The question

F. Pastawski, L. Clemente and J. I. Cirac, arXiv:1010.2901, wrote down a local master equation for the 4D toric code, with "a Toom like rule introduced by Ahn", and found numerically a critical rate of the noise. N. Drechsler, Y. Oreg and D. Aharonov, arXiv:2610.05589, Section 1.5.3: "Proving memory in the asynchronous setting for this model is an open problem".

*What is claimed, in one line:* Section 3.1 for the generator, Section 3.3 for the comparison, Section 8 for the limits.

## 2. Earlier work, and why it does not settle the question

* **L. Gray (1999), "Toom's stability theorem in continuous time".** *Not read; no copy is accessible from here.* According to Swart, Szabó and Toninelli (arXiv:2202.10999, Section 1), Gray "proved a stability theorem for monotone interacting particle systems", and "has given convincing arguments that show that the addition of the identity map can make eroders unstable and conversely, make non-eroders stable" (Examples 18.3.5 and 18.3.6). According to P. Gács (arXiv:2306.13226, Section 5) he "gave a sufficient condition, and proved […] that transition rates corresponding to the Toom rule with a small noise in continuous time are non-ergodic".
  arXiv:1010.2901 also cites this chapter, as its reference [13], for Toom's rule in two dimensions.
  **So the stability of Toom's classical rule in continuous time is not new, and we do not claim it.** We do not know the exact form of the condition. The theorem is for monotone systems; the rule here acts on closed loops of edges and flips faces. It is not monotone as a system of syndromes, since two loops can cancel.
* **Swart, Szabó, Toninelli, arXiv:2202.10999.** Theorem 9: a monotone automaton with random local maps `φ_1, …, φ_m` is stable if there are linear functions `L_s` with sum 0 such that `∑_s inf_k ε_{φ_k}(L_s) > 0`, with the edge speeds `ε`. The authors say that this "excludes many interesting cases such as cellular automata that apply the identity map with a positive probability". So it does not give continuous time. For the identity all speeds are 0.
* **The same authors, arXiv:2501.09660,** treat random contours, among them cooperative branching with the identity map. They work with monotone maps, and say that in continuous time stability of this example is due to Gray. No loops, no codes. We read only the introduction. See Section 9 for a conjecture there.
* **Dünnweber, Styliaris, Trivedi, arXiv:2601.20818** (two dimensions): a time-independent, translation-invariant local Lindbladian for a concatenated scheme of Toom type. The threshold theorem is in discrete time. On continuous time: "We leave a formal proof of the resulting extension of the threshold theorem to continuous time for future work"; the supplement gives, in its own words, "an outline". **arXiv:2610.38847** (sweep rule) "still relies on a synchronous constant-depth correction cycle". Neither treats the question.

*What is claimed as new.* The quantum setting: the rule of the toric code, which is not monotone on syndromes, for both sectors, with a bound uniform in `q` and so for a generator independent of time; and in Section 9 the explicit bound `p_c(r) = Θ(r)`. **Not** claimed: the stability of classical rules of Toom type in continuous time. The search for earlier work (25 December 2026, in the referee report) was not complete: no full list of citing papers was available, and Gray's chapter was not read.

*What is special here.* The examples of Gray show that erosion in discrete time is not enough. In the condition of Theorem 9 the danger is a function `L_s` that gets worse when only some sites act. Here four of the five functions, the coordinates, **never get worse, for any order and any subset of the updates**. Only the fifth, the height, has to improve, and it does so with a positive speed for random clocks.

## 3. The model and the theorem

Let `d ≥ 3`, `(ℤ/L)^d`, qubits on 2-faces, checks on edges. The face `(v; i, j)` has the corner `v` with the smallest coordinates; its *forward* edges are `(v, i)` and `(v, j)`. An edge is marked if it is in the boundary of the errors.

*Small steps.* Let `0 < q ≤ 1/2`. In every step every face is active independently with probability `q`. All active faces with both forward edges marked are flipped at once. Then there are new errors, independent of the activity and local stochastic with the rate `p`. (Errors that depend on the activity are not covered.) In the Lean theorem the new errors of a step come before the flips. This is the same process, except for the start and the end.

*Failure at a time.* A decoder gets the exact syndrome at this time. It fails if the errors plus its correction are not a boundary of 3-cells.

**Theorem.** There are constants `p₀, c, C > 0` and `L₀` that depend only on `d`, **not on `q`**, such that for `p ≤ p₀ q`, `L ≥ L₀` and every `T ≥ 1` some decoder fails after `T/q` steps with probability at most `C T L^d e^(-cL)`.

### 3.1 The generator

Write `D[A](ρ) = A ρ A† - ½ {A† A, ρ}`. Let `d = 4`, qubits on the faces `f = (v; i, j)` of `(ℤ/L)^4`. Let `E_e` be the edge checks and `C_c` the cube checks, with values `±1`, and

`P_f = ¼ (1 - E_(v,i)) (1 - E_(v,j))`, `Q_f = ¼ (1 - C) (1 - C')`,

where `C, C'` are the two cube checks that correspond to the forward edges of `f` on the dual lattice. The generator is

`𝓛(ρ) = ∑_f D[Z_f P_f](ρ) + ∑_f D[X_f Q_f](ρ) + ∑_f ∑_{A = X,Y,Z} γ_(f,A) D[A_f](ρ)`,

with constant rates `γ_(f,A) ≥ 0`. (Edge checks see `Z` errors in this convention.) The correction rate 1 is the unit of time. Put `γ = max_f max(γ_(f,Z) + γ_(f,Y), γ_(f,X) + γ_(f,Y))`. A stabilizer Hamiltonian may be added; it does not act on the states below.

**Theorem (master equation).** There are `γ₀, c, C > 0` and `L₀` that are absolute constants, such that for `γ ≤ γ₀`, `L ≥ L₀`, `T ≥ 1`, every code state `ρ` of all six logical qubits, also entangled with a reference, and one fixed decoder `𝓡` that measures all checks and applies a Pauli correction:

`𝓡(e^(t𝓛) ρ)` has fidelity at least `1 - C T L^4 e^(-cL)` with `ρ`, for every `t ≤ T`.

*Proof.*

1. *Reduction to classical chains.* A Pauli error `A` maps a code state to an eigenvector of all checks. So `Z_f P_f` maps `A ρ A†` either to 0 or to `(Z_f A) ρ (Z_f A)†`, according to the syndrome of `A`. The part without a jump, `-½ {P_f, ·}`, since `(Z_f P_f)† Z_f P_f = P_f`, multiplies `A ρ A†` by `-1` or `0`, according to the same syndrome. Hence `e^(t𝓛) ρ = ∑_A P_t(A) A ρ A†`, where `P_t` is the law at the time `t` of a Markov chain on Pauli errors modulo phases. Its `Z` part jumps as in Section 3 with rate 1 for each face with two marked forward edges, and by noise at the rate `γ_(f,Z) + γ_(f,Y)`.
   The rates of the `Z` part do not depend on the `X` part, and conversely. So each part is itself a Markov chain. The two parts may be correlated, by the `Y` errors.
2. *Small steps.* Fix `L`. The chain of the `Z` part has a finite state space and a generator `G`. For `δ ≤ ½` let `M_δ` be the transition matrix of the small steps of Section 3 with `q = δ` and independent errors, on the face `f` with probability `δ (γ_(f,Z) + γ_(f,Y))`. A step with exactly one event has the probability `δ · (rate) + O(δ²)`, and two events have the probability `O(δ²)`. So `M_δ = 1 + δ G + O(δ²)`, and `M_δ^⌊t/δ⌋ → e^(tG)` as `δ → 0`.
   The errors have the rate `p ≤ γ δ = γ q`, so the theorem of Section 3 applies for `γ ≤ p₀`, with a bound that does not contain `δ`. The set of failures does not depend on `δ` either, since the decoder is fixed. So the bound holds in the limit. (`L` is fixed while `δ → 0`; no uniformity in `L` is used.)
3. *Both sectors.* The second sector is the first one on the dual lattice. The state is recovered exactly if neither sector fails, with probability at least 1 minus the sum of the two failure probabilities. This needs no independence. ∎

### 3.2 A larger class: rates and jumps that depend on the syndrome

Let `s` be the syndrome of all checks, of both sectors. Fix `κ ≥ 1`. Replace the generator by

`∑_f D[Z_f P_f g_f(s)] + ∑_f D[X_f Q_f g'_f(s)] + ∑_f ∑_A D[A_f h_(f,A)(s)]`,

where `g_f, g'_f, h_(f,A)` are functions of the syndrome, not necessarily local, with

`1 ≤ |g_f(s)|², |g'_f(s)|² ≤ κ` and `|h_(f,A)(s)|² ≤ γ₀` for every `s`.

They may depend on time, piecewise continuously.

**Proposition.** The theorem of 3.1 holds for this generator, with constants that depend also on `κ`. In particular the bound `γ₀` on `|h_(f,A)|²` above has to be at most a threshold `γ₀(d, κ)`.

*Remarks.* If the rates of the correction are only at least `κ_min > 0`, divide the time by `κ_min`: then `κ_max/κ_min` and `γ₀/κ_min` count. This covers missed corrections with a probability bounded away from 1. A face whose correction never acts is excluded. Wrong readings of the syndrome that lead to a wrong flip at a small rate are jumps `A_f h(s)`. Since `h` may depend on both sectors, this class is not contained in the one of arXiv:2610.05589: their rate condition (Definition 2.22, equation (33)) forbids this. (Nor does it contain theirs, since they do not require a rate of the correction of at least 1.) With such an `h` the errors of one sector alone are not a Markov chain.

*Proof.*

1. *Reduction.* As in 3.1, on `A ρ A†` the syndrome has the value `s(A)`. So a jump `B h(s)` gives `|h(s(A))|² ((B A) ρ (B A)† - A ρ A†)`. The state stays a mixture `∑_A P_t(A) A ρ A†`, and `P_t` is the law of one Markov chain on the Pauli errors, **of both sectors together**.
2. *Rings.* In every small step let these events, the *rings*, be independent of each other and of the past:
   * for each sector and face a *first* ring with probability `q` and a *second* ring with probability `(κ - 1) q`;
   * for each face `f` and each `A = X, Y, Z` a *noise* ring with probability `γ₀ q`.

   For `κ = 1` there are no second rings. A first ring is always accepted. A second ring is accepted with probability `(|g_f(s)|² - 1)/(κ - 1)`, and a noise ring with probability `|h_(f,A)(s)|²/γ₀`, where `s` is the syndrome before the step. A face is active in a sector if its first ring or its accepted second ring occurs there; then Toom's rule is applied to it. An accepted noise ring is not a Toom flip: it applies `A_f`, whatever the marks are. For `q = δ → 0` the transition matrix is `1 + δ G + O(δ²)` with the generator `G` of step 1. (For rates that depend on time use the product of these matrices.)
3. *Lemmas A and B* hold for every choice of the active faces. In Lemma B call a face *alone* if its first ring occurs and no first or second ring of another face with the same corner in the same sector does. Then exactly this face is active at the corner, whatever is accepted.
4. *Lemma C.* A face is alone with probability at least `q ((1 - q)(1 - (κ - 1) q))^(D-1) ≥ q (1 - κq)^(D-1)`. This is at least `q 2^(-D)` for `q ≤ 1/(2κ)`. The rest is unchanged.
5. *Lemma D* is applied to all rings instead of the active faces. A face has a ring with probability at most `κq`, so the bound is `(2D)^R (e κ q N / R)^R`, and `R = ⌈C₁ κ Δ⌉` is enough.
6. *Bad cubes, for one sector.* A cube is bad if near it, in this block, a slow path of Lemma C or a fast path of Lemma D occurs, defined by the rings of this sector, or a noise ring that can change this sector. This event depends **only on the rings**, not on what is accepted. A cube that is not bad has its excuses for every pattern of acceptance: no accepted error is near it, and 3 to 5 apply. The rings are independent, so the bad cubes are local stochastic, as in Section 5, with `N · 2γ₀q ≤ 4γ₀Δ` for `Δ ≥ 1`.
7. *Conclusion.* So for each sector the failure is contained in an event of the rings, with the bound of Section 3. It is not used that the errors of a sector are a Markov chain, or that the sectors are independent. The state and the other sector enter only through the acceptance. The union bound over the two sectors gives the claim. ∎

### 3.3 Comparison with the two papers

**Pastawski, Clemente, Cirac, arXiv:1010.2901.** The equations (1), (2), (36)–(38); the rule is in the appendix IX, in the part "4D Quantum Toom's rule":

| Their text | Here |
|---|---|
| (36): `ρ̇ = 𝓛ρ = Γ 𝓛_4DToom ρ + Γ 𝓛_dep ρ` (two different rates; the typesetting in our copy does not separate the symbols) | correction rate 1, noise `γ` |
| (37), (38): jumps `L^Z = Z_(v,p) P^X_(v,p)`, `L^X = X_(v,p) P^Z_(v,p)`, one for each qubit and sector, all with the same rate | the same |
| (33): `P^X_(v,p) = ¼ (1 - E_(v,e₁)) (1 - E_(v,e₂))` for `p = e₁ + e₂` | the same `P_f` |
| (29), (30): the edge stabilizers are products of `Z`, the cube stabilizers of `X` | here the edge checks see `Z` errors, so they are products of `X`: **`X` and `Z` are exchanged**, which is only a relabelling. Their text for the rule: "X 'flip' a qubit if both its neighboring lower side Z edge stabilizers are not satisfied". Their (32), (33) write `Z` for the flip next to these stabilizers; we follow the text |
| the second sector "analogously", with "both its lower side X cube stabilizers" | `Q_f`; the paper does not write the two cubes out, and we take them by duality. Both orientations are covered by a reflection of this sector |
| (2): `Γ 𝓛_dep = Γ ∑_n (½ 1_n ⊗ tr_n ρ - ρ)` | `γ_X = γ_Y = γ_Z = Γ_noise/4`, so `γ = Γ_noise/2` |
| logical observables "error corrected" with one sweep of the same rule in a fixed order | **different decoder** |
| claim: "strongly support the existence of a critical error rate Γ* ≈ 0.004 × Γ […] below which, the lifetime of the encoded information increases exponentially with the lattice size" | proved, if the proof is right, for some rate, with our decoder. The value `0.004` and the behaviour above it are not touched |

**Drechsler, Oreg, Aharonov, arXiv:2610.05589.** Their question in Section 1.8: "whether autonomous quantum memories in the time-independent asynchronous setting, namely, without any periodicity, exist"; "no fully autonomous quantum memory, i.e., one that uses a time-independent local TI Lindbladian, is rigorously proven to exist (beyond the thermal equilibrium setting)". In Section 1.5.3, on the 4D Toom rule: "Proving memory in the asynchronous setting for this model is an open problem".

| Their definition | Here |
|---|---|
| Definition 2.24, correction Lindbladian: jumps `Z_i f`, `X_i f` with syndrome functions `f` in the algebra of the same sector | `Z_f P_f`, `X_f Q_f`; yes |
| Definition 2.23, `R`-local (this alone) | yes; every jump acts on one face and two checks of 6 qubits |
| "fully autonomous", Sections 1.3.1 and 1.8: independent of time and translation-invariant. This is not a part of the Definitions 2.22 to 2.25 | yes, if the rates of the noise do not depend on the place |
| Definition 2.25, Pauli noise with constant rates, `η = max γ_(P,i)` | yes, `γ ≤ 2η` |
| Definition 2.20, `ε`-memory on `[0, t]`: the worst-case fidelity after decoding is at least `1 - ε` at every readout time | yes, `ε = C T L^4 e^(-cL)` |
| their Theorem 1 deduces this from the two classical chains | not needed; step 1 above is the special case |
| the 4D Toom predicate, Definition 6.2: both "positively oriented boundary edges" of a face carry syndrome (checked in the PDF) | the same rule, up to the orientation |

*Conclusion.* The theorem answers the question as it is posed for this model: Pauli noise, a generator that is local, independent of time and place, and not in thermal equilibrium. It does not answer their two other questions: a general converter from discrete to continuous time, and stability under arbitrary local perturbations of the generator (coherent terms). The decoder at the end is global, as in both papers.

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

**Lemma C (gain).** Put `D = d(d-1)/2`, `K = D (d + D)`, `q' = q 2^(-D)`. The probability that the descending trace of a given `(x, N)` can reach the time `0` with less than `g` moves is at most `g (2 e^(1/8) K)^g e^(-q' N/4)`.
*Proof.* A face is alone with probability at least `q (1-q)^(D-1) ≥ q'`. Fix the moves (at most `d + D` choices each) and the pairs (`D` choices each). Going back from the time `N`, every stretch ends at the latest at the last step before it in which its face is alone. This time is monotone in the starting time. So the number of steps up to `0` is at most a sum of `g` waiting times.
The corners have different heights, so these are independent geometric variables `G` with a parameter of at least `q'`. With `θ = q'/4` one has `E e^(θG) ≤ 2`, and every move costs at most one step more. So the sum exceeds `N - g` with probability at most `2^g e^(θg) e^(-θN)`, and `θ ≤ 1/8`. ∎

*The event that is bounded is local:* "for some fixed sequence of fewer than `g` corners and pairs that starts at `x`, the composition of the last times at which the faces are alone reaches the start of the block". It depends only on the activity at corners at a distance of at most `2g` from `x`, and it contains the event of the trace.

**Lemma D (speed).** The probability that from a given vertex and *some* time in the block a staying trace makes at least `R` moves is at most `(2D)^R (e q N / R)^R`.
*Proof.* There are at most `(2D)^R` sequences of moves, `C(N, R)` choices of the steps, and the `R` faces are different, so each choice has the probability `q^R`. ∎

Here too the bounded event is local: "for some fixed sequence of `R` moves the faces are active at `R` different steps in the right order".

**The excuses.** Let `g = ⌊c₁ Δ⌋` and `R = ⌈C₁ Δ⌉`. For the height use the descending trace until it has made `g` moves, and then the staying trace. If neither a slow nor a fast trace exists, one gets at the start of the block

* for each coordinate `k` a marked `y` with `y_k ≥ x_k`;
* a marked `y` with `h(y) ≤ h(x) - g`;

all at a distance of at most `2g + R` from `x`. For `c₁` small and `C₁` large, depending on `d` only, the exceptions have a probability of at most `e^(-c₂ Δ)`: the second phase starts at one of at most `(d + D)^g` vertices, and Lemma D covers all starting times. The active faces used in the two phases need not be independent; a union bound is enough.

## 5. Blocks in space

Put `s = ⌊g / (2d)⌋` and divide `ℤ^d` into cubes `c` of side `s`, with coordinates `c_i = ⌊x_i / s⌋`. If `s` does not divide `L`, divide `ℤ/L` into `⌊L/s⌋` intervals with lengths between `s` and `2s`, the same in every coordinate, and lift this division periodically to `ℤ`. Let `c(z)` be the number of the interval of `z ∈ ℤ`. It is monotone, and `z - z' ≥ 2s` implies `c(z) - c(z') ≥ 1`, and `|c(z) - c(z')| ≤ |z - z'|/s + 1`.
For the height take then the following in place of the computation below. The descending trace lowers the coordinates one by one and never raises one, so with `g ≥ 2ds` moves some coordinate is lowered by at least `2s` and none is raised: the sum of the `c(y_k)` is smaller by at least 1. The staying trace after it does not raise a coordinate either. (This also works for `s | L`.)

*Bad.* A cube is bad in a block if for a vertex at a distance of at most `K₁ s` one of the two **local events** of Lemmas C and D happens in this block, or if there is an error at this distance in this block. These events depend only on the activity near the cube, and not on the marks. They contain all slow and fast traces, so a cube that is not bad has its excuses. Here `K₁` depends only on `d`, since `(2g + R)/s` is bounded by a constant of `d`.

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

*Noise.*

* **Coherent errors and non-Pauli noise**, for example amplitude damping or small unitary terms. The noise has to consist of Pauli jumps, possibly with rates that depend on the syndrome (3.2).
* **Noise with memory.** In the theorem for small steps the errors may be correlated in space and time as long as they are local stochastic, but they must be **independent of the clocks** (or accepted from independent candidates, 3.2). Local stochastic errors chosen with knowledge of the clocks are not covered. In the master equation the noise is Markovian.
* **Errors on many qubits at once**, with one jump. Jumps on a bounded number of neighbouring qubits should be fine, with other constants; not written out.
* **Loss, leakage, and permanently broken qubits or checks.** A face whose correction never acts violates the condition on the rates.

*Implementation.*

* **Circuit noise.** A jump is one elementary event. How it is made with ancillas, how long this takes and which errors it causes on several qubits is not considered.
* **Measurement errors** occur only in the form of 3.2, as wrong or missed jumps. The final syndrome is exact.
* The code is four-dimensional. An arrangement in three dimensions has long connections.

*The task.*

* **A memory only**: no preparation of the code state, no logical gates.
* **The readout** needs a global classical decoder. That a long time without noise, or the sweep of arXiv:1010.2901, works as a decoder is not proved.
* The bound is for fixed `t ≤ T`. It does not say that the decoded class is constant during the whole interval if one looks at every moment.
* No statement for `γ > γ₀`, and no phase transition.

*Rules.*

* The isotropic rule of Dennis, Kitaev, Landahl and Preskill, and rules with changing directions.
* Clocks at vertices instead of faces, and the sweep rule: probably the same proof, not written out.
* Dimension `d` with qubits on cells of other dimensions.

*Constants.* They will be extremely small, against `0.004` in the simulation of arXiv:1010.2901.

## 9. A classical by-product: cooperative branching with the identity map

**The statement in print.** J. M. Swart, R. Szabó, C. Toninelli, arXiv:2501.09660, Section 1.5. On `ℤ²` in discrete time, with states 0 and 1, every site at every step independently

* becomes 0 with probability `p` (noise);
* otherwise applies `φ_coop(x) = x(0) ∨ (x(0,1) ∧ x(1,0))` with probability `r`, and keeps its state with probability `1 - r`.

`ρ(p, r)` is the density of ones in the maximal trajectory, `p_c(r)` the critical noise parameter. "In view of this, it is natural to conjecture that the cellular automaton defined by φ_coop and φ_id is stable for all r > 0 and that p_c(r) ∼ c r as r → 0 for some c > 0. Our methods allow us to confirm the first conjecture, but we stop short of proving the second one." Their Theorem 5(ii): `ρ(p, r) → 1` if `p → 0`, `r → 0` with `p ≤ c r²`. They call this "suboptimal".

**Proposition.** There is a constant `c > 0` such that for all `0 < r ≤ 1`

`c r ≤ p_c(r) ≤ r/(1 + r)`,

and `ρ(p, r) → 1` as `p/r → 0`, uniformly in `r`. So `p_c(r)` is of the order `r`. **This is weaker than `p_c(r) ∼ c r`**, which says that `p_c(r)/r` converges; that is not proved here.

*Upper bound.* Suppose the site `x` has a one at the time `t`. Then there was no noise at `(x, t)`. If the site kept its state, `x` had a one at `t - 1`. If `φ_coop` was applied, `x` or `x + (1,0)` had a one at `t - 1`. So there is a path of ones back to the start. The expected number of such paths of length `n` is `((1-p)(1-r) + 2(1-p) r)^n = ((1-p)(1+r))^n`, which tends to 0 if `p > r/(1+r)`. Then `ρ(p, r) = 0`.

*Lower bound.* Start with ones everywhere at the time 0; it suffices to bound the probability of a zero at one site and time, uniformly in the time. Follow a zero at `(x, t)` back in a region without noise.

* `x` was zero at all earlier times, since without noise a one stays. So the functions `-x_1` and `-x_2` have an excuse without loss and without displacement.
* At the last step before `t` where `φ_coop` was applied at `x`, one of `x + (1,0)`, `x + (0,1)` was zero. Go there; `x_1 + x_2` grows by 1.

A block has `N = ⌈Δ/r⌉` steps. The second trace has at most `2^g` courses with `g` moves. Its sites are different, so the waiting times are independent and geometric with the parameter `r`. As in Lemma C, it reaches the start of the block with less than `g = ⌊c₁ Δ⌋` moves with probability at most `C e^(-c₂ Δ)`. After `g` moves it stays where it is.
Now take squares of side `s = ⌊g/4⌋`. A square is bad in a block if there is noise at a distance of at most `2g`, or if for a site `x` in it this **local event** happens: for one of the at most `2^g` fixed courses from `x`, the composition of the last times at which `φ_coop` is applied at its sites reaches the start of the block. The event depends only on the choice of the maps near the square, and it contains all slow traces. A square that has a zero at the end of a block and is not bad has excuses: for `-⌊x_1/s⌋` and `-⌊x_2/s⌋` itself, and for `⌊x_1/s⌋ + ⌊x_2/s⌋` a square with a zero where this sum is larger by more than `g/s - 2 ≥ 2`. The displacement is at most 6 squares. The three functions have the sum 0.
Bad squares are local stochastic (Section 5) with a rate `η ≤ C (Δ² e^(-c₂Δ))^(1/C') + C (Δ² N p)^(1/C')`, and `N p ≤ 2Δ p/r` for `Δ ≥ 1`. By `System.reg_cluster` a zero gives a closed walk through its square with `ν ≥ 1` different bad squares and a length of at most `α (ν - 1)`. So its probability at the end of a block is at most `∑_ν (C'' η)^ν`, which is small if first `Δ` is large and then `p/r` small. Every time is the end of a block if the first block is shorter; the start has no zeros. All constants are independent of `r`. ∎

*Status.* Refereed, no error found; the definition of a bad square was made local after the report. **Only the explicit bound is claimed**, not stability in continuous time, which is due to Gray (Section 2). Whether his condition gives a bound linear in `r` is open for us: the authors write that one "may try to apply the (highly nontrivial) methods of [Gra99]", and Gray proved stability in the continuous-time limit. We have not read Gray, and did not search for later work beyond one query. `p_c` is used as in the paper: below it `ρ > 0`.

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
