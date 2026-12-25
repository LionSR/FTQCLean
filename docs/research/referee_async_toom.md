# Referee report: `async_toom.md` (branch `claude/eager-pasteur-1slsni`)

This refereeing session (`claude/cubic-barrier-lean`) checked the claim that the asynchronous
Toom-type rule for the `d`-dimensional toric code (`d ≥ 3`, qubits on 2-faces) keeps the code
state:
* with activity `q ≤ 1/2` and local stochastic noise of rate `p ≤ p₀ q`, `p₀` independent of
  `q`, the failure probability is at most `C T L^d e^{−cL}` after `T/q` steps;
* in the limit `q → 0`, this holds for a time- and place-independent Lindblad generator in `d = 4`.

I checked the paper in the requested order, and tested Lemmas A–D with my own implementation in
`d = 3`. I did not use `async_trace.py`. The scripts are in the scratchpad and not committed.

## Verdicts

| part | verdict |
|---|---|
| §4 Lemma A | **no error found** (also numerically) |
| §4 staying trace (coordinates never worse, any order or subset) | **no error found** (also numerically) |
| §4 descending trace, Lemma B | **no error found** (also numerically) |
| §4 Lemma C (gain `cΔ` except with probability `e^{−c'Δ}`, uniform in `q`) | **no error found**; one constant to fix (below) |
| §4 Lemma D, excuses | **no error found** |
| §5 vertices to cubes: excuses and gains | **no error found** |
| §5 probability of bad cubes | **gap (fixable)**: the "bad" events must be defined through local activity events |
| §6 step 3 (faces flipped inside a block) | **no error found**, given Statement 34's closing argument |
| `q → 0` limit, and the 4D two-sector corollary | **no error found**; one gap of exposition (jump operators) |
| (i) no use of monotone-system results | **confirmed** |
| (ii) why Gray's warning does not apply | **answered below**; the rule escapes it |
| (iii) independence and union bounds | **confirmed**, with the §5 gap |

No fatal error found. The main gap is the locality of the bad events in §5, and it is fixable.

## §4

* **Lemma A.** A vertex `y` that becomes marked at `t` has an edge changed by a flipped face
  `(v; i, j)`. Its corners `v`, `v+e_i` and `v+e_j` were marked at `t−1`: `v` and the two ends of
  the forward edges. So `y = v + e_i + e_j`. This is correct and holds for any set of
  simultaneously active faces.
* **Staying trace.** Of `v+e_i` and `v+e_j`, at least one has the same `k`-th coordinate as `y`,
  since `i ≠ j`. Each move lowers `h` by 1 and occurs at a strictly earlier step. Correct for any
  activity pattern.
* **Descending trace and Lemma B.**
  * The faces with a vertex at `x` have corner `x`, `x−e_k` or `x−e_k−e_l`.
  * After `t'`, no backward edge at `x` is marked, and condition (b) excludes the faces with
    corner `x−e_k` or `x−e_k−e_l`. So only faces with corner `x` change edges at `x`, and they
    toggle only marked forward edges. The marked set at `x` is therefore non-increasing on
    `(t', t]`.
  * At `t` this set is nonempty, even and forward, so it contains a pair `i, j` that is marked
    throughout.
  * An alone `(x; i, j)` would toggle `(x,i)` and `(x,j)` exactly once: the other faces
    containing them have corner `x`, excluded by "alone", or corner `x−e_l`, excluded by (b).
    Correct.
* **Lemma C.**
  * Write `τ_m(s)` for the last step `≤ s` at which the face `f_m` is alone. It depends only on
    the activities of the faces with corner `x_m`.
  * The corners have strictly decreasing heights, so they are distinct, and the `τ_m` are
    independent.
  * Since `t'_m ≥ τ_m(t_m)` and `τ_m` is monotone, the trace times dominate the composition
    `σ_{m+1} = τ_m(σ_m) − 1`. The gaps of that composition are independent geometric variables
    with parameter `≥ q(1−q)^{D−1} ≥ q 2^{−D}`.
  * The monotone-composition step is the right way to handle the after-the-fact stretches. It
    answers the author's weak point 2.
  * `E e^{θG} ≤ 2` for `θ = q'/4` is correct.
  * **Fix:** the `−1` per stretch adds a factor `e^{θg} ≤ e^{g/8}`. It is absorbed by replacing
    `2K` with `2Ke^{1/8}`. The text's "up to a constant factor" should say this.
  * The rate is `q'N = 2^{−D} Δ`, **independent of `q`**, as claimed.
* **Lemma D.** There are `(2D)^R` move sequences, `C(N,R)` choices of distinct steps, and each
  choice has probability `q^R`. This gives `(2D eΔ/R)^R`, independent of `q`. Correct.
* **Excuses.** For `c₁` small and `C₁` large the exceptional probability is `e^{−c₂Δ}`. The
  union over the at most `(d+D)^g` second-phase starting vertices is included.
  * Minor: a descending move can have `ℓ¹` length 2, so the distance bound is `2g + R`, not
    `g + R`. This changes only `K₁`.

**Numerics (my own `d = 3` implementation, torus `L = 8–10`, initial errors of density 0.25–0.3,
`q ∈ {1, 0.7, 0.5, 0.2, 0.05}`).**
* Lemma A: 12,817 newly marked vertices checked, 0 violations. This includes `q = 1`, the fully
  synchronous rule.
* Lemma B, on 851 nontrivial `(x,t)` with `t' < t`:
  * 0 violations of the non-increasing marked set;
  * 0 violations of the existence of a never-alone marked pair;
  * every vertex moved to was marked.
* Staying trace, for every coordinate `k` of every marked `(x,N)`: always reached a marked vertex
  at time 0 with `y_k = x_k`. The largest number of moves was 4–7.
* Lemma C. The table shows the probability that a vertex is marked at `N` and its descending trace
  has fewer than `g` moves, for `g = 1, 2, 3, 4`:

  | `Δ` | `q = 0.5` | `q = 0.2` | `q = 0.05` |
  |---|---|---|---|
  | 2 | .003 .020 .066 .134 | .007 .036 .088 .150 | .005 .029 .070 .116 |
  | 4 | .0002 .001 .007 .027 | .0002 .002 .011 .028 | .001 .006 .017 .035 |
  | 6 | 0 .0002 .0015 .006 | 0 .0007 .003 .009 | 0 .0005 .003 .009 |

  The decay in `Δ` is exponential and **the same for `q` from 0.5 to 0.05**, as Lemma C's
  `q`-independent rate predicts. Vertices in one run are correlated, so this is an illustration.

## §5

* **Excuses in cube coordinates.**
  * `⌊y_k/s⌋ ≥ ⌊x_k/s⌋` holds.
  * `Σ⌊y_k/s⌋ ≤ (h(x) − g)/s < Σ⌊x_k/s⌋ + d − 2d`, using `g/s ≥ 2d`. So the cube height improves
    by at least `d`.
  * The displacements are at most `2d(2 + C₁/c₁) + O(1)` cubes, a constant of `d`.
  * The gain and the displacements in cube units are independent of `Δ`. This is the key point,
    and it is right.
* **Gap: locality of "bad".**
  * A cube is called bad when a nearby vertex "has a slow or a fast trace". That is an event of the
    *dynamics*. The trace follows marks, and marks depend on activities and errors everywhere. So
    "neighbourhoods disjoint ⇒ independent" does not apply to it as written.
  * **Fix:** define bad through the **dominating local events** that Lemmas C and D actually bound:
    * slow: "some fixed sequence of `< g` corners and pairs within distance `2g` has a composed
      alone-time reaching the block start";
    * fast: "some fixed path of `R` moves within distance `R` has its faces active at `R`
      distinct steps".
  * These depend only on the activities in a bounded neighbourhood within the block. They contain
    the dynamic events, so good cubes still have their excuses. The independence and the rate
    `η₁ ≤ C₃ Δ^d e^{−c₂Δ}` then follow as written.
  * The error part is correct: each error serves at most `C₂` cubes, `Np ≤ Δp₀`, and errors are
    independent of the clocks.
* **Minor gap:** cube sides between `s` and `2s` when `s ∤ L` are not written out.

## §6 step 3

* A face flipped at step `t` has its corner marked at `t−1`. Its staying trace reaches a marked
  vertex at the block start within distance `R`, unless that trace is fast, in which case the cube
  is bad. So it lies within `K₁` cubes of `occ n`, or in a bad cube.
* Error faces are in bad cubes.
* Faces with a common edge are at most 2 cubes apart. Their components lie within `2K₁ + 2`
  cubes of each other, so they are merged at linking distance `4K₁ + 4`.
* So `∂X_Q = (σ_n + σ_{n+1})|_Q`. The rest is Statement 34's closing argument; I did not re-check
  Statement 34. No error found. This answers the author's weak point 4.

## The limit `q → 0` and the 4D corollary

* **The limit.** On the finite state space, `P_δ = I + δQ + O(δ²)`. Two activations in one step
  have probability `O(δ²)`, the flip rate is 1, and the error rate is `γ`. So `P_δ^{T/δ} → e^{TQ}`,
  and the failure event depends on the state at `T`. The condition `p = γδ ≤ p₀δ` is
  `γ ≤ p₀`. Correct.
* **4D, two sectors.**
  * The `Z`-sector rule is the same rule on the dual lattice: 2-faces are dual to 2-faces, edges
    to 3-cells.
  * **Gap of exposition:** write the jump operators `L_f = X_f Π_f`, with `Π_f` the projector on
    "both forward checks violated". Then check that the no-jump part
    `−½{Σ L†L, ·} = −½{ΣΠ_f, ·}` is diagonal on Pauli-error mixtures of code states. It is, since
    those are syndrome eigenstates. So the evolution is the classical chain on `E`.
  * The marginal of each sector is the classical model even when `Y` errors correlate the sectors,
    and the union bound over the two sectors gives the corollary. Correct.

## (i), (ii), (iii)

* **(i) Monotone systems.** The proof never uses a monotone-system theorem. Swart–Szabó–Toninelli
  Theorem 9 and Gray are only discussed. The abstract `System` of Statement 34 needs only linear
  functions with sum 0, excuses with a gain, and bounded links. It was already used for the
  non-monotone sweep rule.
* **(ii) Why Gray's warning does not apply.**
  * Adding the identity map can destabilize an eroder when its erosion needs *coordinated*
    updates: a partial update produces configurations, never reached synchronously, from which an
    island can grow.
  * Here Lemma A and the staying trace are **pathwise statements for every subset of simultaneous
    updates**. A new mark always has a marked predecessor with the same `k`-th coordinate, so the
    `d` coordinate functions have zero loss deterministically, whatever the clocks do.
  * The only function that must improve is the height. By Lemma B, it improves whenever a single
    face at the corner acts **alone**. That is an event of probability `≥ q 2^{−D}` per step,
    independent across corners, which partial updates cannot undo: the marked set at `x` only
    shrinks in a stretch.
  * So the rule is an eroder for every asynchronous schedule with zero loss, and the identity map
    costs only time. The time is rescaled out by blocks of `Δ/q` steps. This is a genuine
    structural reason.
  * Caveat: Gray (1999) itself was not read, by the author or by me, so the comparison is with
    Gray's examples as reported by Swart–Szabó–Toninelli.
* **(iii) Independence.**
  * Activity is independent of noise by assumption. Noise that depends on activity is excluded and
    stated as such.
  * The union bounds over paths are over **deterministic** move sequences. The random clocks enter
    only through events local to fixed faces: in Lemma C through the monotone composition, and in
    Lemma D through `C(N,R) q^R`. Both are correct.
  * The remaining issue is the §5 locality gap above.

## Not checked

* §9, the by-product `p_c(r) ≥ cr` for the Swart–Szabó–Toninelli automaton. Its structure is the
  same: a zero is never created without a zero predecessor, and the map acting gives a height
  gain. It is plausible, but it is a sketch, and possibly known from Gray. Not refereed.
* The quotes from Drechsler–Oreg–Aharonov (2610.05589) and Pastawski–Clemente–Cirac (1010.2901)
  were not re-fetched.

## Addendum: §3.1–3.3, §3.2 and §9 (version 40be91e3)

| part | verdict |
|---|---|
| §3.1 generator, reduction to classical chains, `M_δ = 1 + δG + O(δ²)` | **no error found** |
| §3.2 thinning (state-dependent rates, syndrome-dependent small jumps) | **gap (plausible, to be written)** |
| §3.3 comparison with PCC and DOA | **fixable**: citation and attribution errors (below) |
| §9 cooperative branching, `c r ≤ p_c(r) ≤ r/(1+r)` | **no error found**; it inherits the §5 locality gap; novelty open |

### §3.1

* **Reduction to classical chains.** A Pauli `A` on a code state, also one entangled with a
  reference, gives an eigenvector of every check. So `D[Z_f P_f]` maps `AρA†` to
  `[s(A)]·((Z_f A)ρ(Z_f A)† − AρA†)`, since the anticommutator term is `{P_f, AρA†}/2`. The noise
  terms map `AρA†` to `(A_f A)ρ(A_f A)† − AρA†`.
* So the ansatz `Σ_A P_t(A) AρA†` solves the master equation with `P_t` a Markov chain, and the
  solution is unique.
* **Each sector is a Markov chain.** The `Z`-part rates do not depend on the `X` part, so the `Z`
  part is itself Markov (lumpable). Its noise rate is `γ_Z + γ_Y`. Correct.
* **The small-step limit.** On the finite state space,
  `M_δ = 1 + δG + O(δ²) ⇒ M_δ^{⌊t/δ⌋} → e^{tG}`. The fixed decoder makes the failure set
  independent of `δ`, and `p = δ(γ_Z+γ_Y) ≤ γδ` gives `γ ≤ p₀`. Correct.
* The added stabilizer Hamiltonian commutes with every `AρA†`. The union bound over the two sectors
  needs no independence. Correct.

### §3.2

The idea is right. The proof uses only two things: an "alone" ring acts for certain, and the
actions are dominated by independent rings. It is not yet written:

* **State-dependent rates `κ_f ∈ [1, κ]`.** Lemma C must use the rate-1 clock's "alone" event,
  with probability `≥ q(1−κq)^{O(D)}` per step, for `q ≤ 1/(2κ)`. Lemma D must use all rings,
  with rate `≤ κ`.
  * A lower rate `κ_min < 1`, for example missed corrections, needs a rescaling of time. Say so.
* **Syndrome-dependent jumps `A_f f(s)`.**
  * Accepted rings are a subset of independent rings, so "no ring near" covers the good cubes.
  * The jump term is diagonal on Pauli mixtures with weight `|f(s)|²`. This needs
    `|f(s)|² ≤ γ₀` pointwise; that is the acceptance probability.
* **Outside DOA's class.** Jumps whose syndrome function mixes the sectors violate DOA's rate
  condition (Def. 2.22, eq. (33)), and the per-sector chains are no longer Markov. The proof does
  not need DOA, but the joint domination should be written out, as the author says.

### §3.3 (PCC v2, DOA v1 fetched; quotes verified by fetch)

* **PCC (arXiv:1010.2901v2).**
  * Eq. (2): `ℒ_dep(ρ) = Σ_n (𝟙_n/2 ⊗ tr_n ρ − ρ) = Σ_n ¼ Σ_{A=X,Y,Z} (A_nρA_n − ρ)`. So
    `γ_X = γ_Y = γ_Z = Γ_ε/4` and `γ = Γ_ε/2`. ✓
  * Eqs. (36)–(38) are as stated: `Γ ℒ_4DToom + Γ_ε ℒ_dep`, with `L^Z = Z P^X` and `L^X = X P^Z`.
  * **Fix the citation:** the rule is in Appendix **IX.4** ("4D Quantum Toom's rule"), not
    "Appendix D".
  * **Fix the labelling:** PCC's edge stabilizer (eq. 29) is `Z`-type, and their rule is "XX
    'flip' a qubit if both its neighboring lower side ZZ edge stabilizers are not satisfied". So in
    PCC, edge checks detect `X` errors. The note's convention ("Edge checks see `Z` errors") is the
    opposite. This is harmless, since `X ↔ Z` is a relabelling, but the table should say so.
  * PCC itself gives two critical values, 0.004 (§IV, IX.7) and 7.5% (Fig. 4, IX.8). Not our
    concern.
  * PCC read out with "a sweep through the lattice" (IX.5, IX.8). The note's "different decoder"
    is correct.
* **DOA (arXiv:2610.05589v1).**
  * **Fix the citation:** "Proving memory in the asynchronous setting for this model is an open
    problem (see Section 1.8)" is in **§1.5.3**, not §1.4.1. §1.8 has "whether autonomous quantum
    memories in the time-independent asynchronous setting, namely, without any periodicity, exist"
    and "no fully autonomous quantum memory, i.e., one that uses a time-independent local TI
    Lindbladian, is rigorously proven to exist (beyond the thermal equilibrium setting)". Both are
    verified.
  * **Fix the attribution:** Def. 2.23 is **`R`-locality only**. Time-independence and translation
    invariance are not part of Defs. 2.22–2.25. They are the "fully autonomous" wording of §1.3.1
    and §1.8. The table should cite them so.
  * Def. 2.24 requires single-qubit jumps `Z_i f` with `f ∈ A_X`, and `X_i f` with `f ∈ A_Z`. The
    note's `Z_f P_f`, with `P_f` built from the checks that see `Z` errors, fits. So does `X_f Q_f`.
    `H = 0` in Def. 2.24; the noise is the separate Def. 2.25 (eq. (36), `η = max γ`, `γ ≤ 2η`).
    The note's "correction plus noise" is DOA's "motivating example", not literally Def. 2.24.
  * Def. 2.20: `ε_mem`-memory on `I = [0,t]` with `inf F_min ≥ 1 − ε`. This matches.
  * Def. 6.2 could not be fetched (§6 is beyond the readable HTML), so "the same rule up to
    orientation" is unverified.
* **The conclusion.** DOA's proven results are synchronous (Ahn's PCA) and Floquet. They state that
  the time-independent case is open. If §§4–6 stand, with the §5 gap fixed, the note's theorem does
  answer DOA's §1.8 question for this model and Pauli noise. The other two questions remain open,
  as the note says.

### §9

* **Upper bound.** A one at `(x,t)` has a predecessor one at `x`, under either map, or at
  `x + (1,0)` when `φ_coop` acts. The expected number of such backward paths is
  `((1−p)(1+r))^n → 0` for `p > r/(1+r)`. Correct, and elementary.
* **Lower bound.**
  * Without noise, a zero at `x` stays a zero backwards under both maps: `φ_coop` outputs 0 only if
    `x(0) = 0`. So `−x₁` and `−x₂` have zero loss.
  * At the last `φ_coop` step, a neighbour `x+(1,0)` or `x+(0,1)` was 0, so the height gains 1.
    The sites are distinct, so the waiting times are independent and geometric with parameter `r`.
  * With squares of side `⌊g/4⌋`, the gain is `≥ g/s − 2 ≥ 2`, and the displacement is `≤ 6`.
  * This is the same structure as §§4–5, with the same correctness. It also has **the same locality
    gap**: define "slow" through the `2^g` fixed courses and their clock events, not through the
    dynamic trace.
* **What it proves.** `p_c(r) = Θ(r)`, which improves STT's `p ≤ c r²` (Theorem 5(ii)) to
  `p ≤ c r`. It does not prove `p_c(r) ∼ cr`, and the note says so.
* **Novelty is open.** STT point to Gray's methods; Gray (1999) was not read.

## Addendum 2: the revised §5 (current `claude/eager-pasteur-1slsni`)

**Verdict: no error found. The §5 locality gap is closed.**

* **Locality.** A cube is now bad when one of the **local events** of Lemmas C and D happens for a
  vertex within `K₁ s`, or an error occurs at that distance.
  * Lemma C's event is that, for some fixed sequence of `< g` corners and pairs, the composed
    alone-times reach the block start. It depends only on the activities at those corners.
  * Lemma D's event is that some fixed path of `R` moves has its faces active at distinct steps.
    It depends only on the activities on that path.
  * Both are measurable with respect to the activity in a bounded neighbourhood within the block,
    independent of the marks. They contain the dynamic slow and fast traces, as the lemmas' proofs
    show. So good cubes keep their excuses, and cubes with disjoint neighbourhoods are
    independent. ✓
* **Cubes of side between `s` and `2s`.**
  * The interval map `c` is monotone, `z − z' ≥ 2s ⇒ c(z) − c(z') ≥ 1` (an interval of length
    `≤ 2s` contains differences `≤ 2s − 1`), and `|c(z) − c(z')| ≤ |z − z'|/s + 1`. ✓
  * **The new gain argument.**
    * Every descending move (`x − e_k` or `x − e_k − e_l`) and every staying move (`y − e_i` or
      `y − e_j`) lowers coordinates and never raises one.
    * `g` descending moves lower the coordinates by `≥ g ≥ 2ds` in total, so by pigeonhole some
      coordinate drops by `≥ 2s`.
    * Monotonicity then gives `c(y_k) ≤ c(x_k)` for all `k`, with strict inequality for one `k`. So
      `Σ c(y_k) ≤ Σ c(x_k) − 1`: a gain of 1 for `−Σ c_k`.
    * The coordinate excuses `y_k ≥ x_k` give `c(y_k) ≥ c(x_k)`: no loss.
    * The functions `c_1, …, c_d, −Σ c_k` sum to 0, and a gain of 1 is what `System.reg_cluster`
      needs. ✓
  * Displacements are at most `(2g + R)/s + 1 ≤ K₁`. `s = ⌊g/(2d)⌋` gives `2ds ≤ g`. The periodic
    lift satisfies `c(z + L) = c(z) + ⌊L/s⌋`, a torus of cubes. ✓
* **The other fixes.** `e^{1/8}`, the distance `2g + R` and the no-jump part are as requested.

## Novelty (search of 25 December 2026)

The search ran for about 30 minutes. It used web search, arXiv abstract and HTML pages, and the Delphi.science citation index. Semantic Scholar and link.springer.com are blocked by this session's network, so no complete citation graph was available. Read the negative findings below with that in mind.

**Work citing DOA (arXiv:2610.05589).** Delphi lists one citing record, hexagon/2612.01022, dated 2026-12-10. It is about dimension witnesses for classical memory and has nothing to do with continuous-time Toom dynamics. Web search found no other citing paper.

**Work citing PCC (arXiv:1010.2901).** Delphi does not index PCC, because it is a 2010 paper. The one relevant recent citer found is Dünnweber–Styliaris–Trivedi, arXiv:2601.20818 (v3, 25 Sep 2026), "Quantum Memory and Autonomous Computation in Two Dimensions". Per a summary of its references, it cites PCC as [43]. In its section "Continuous-Time Implementation" it describes a translation-invariant, time-independent local Lindbladian for a 2D Toom-based scheme. It does not prove a continuous-time result, and says so itself: "We leave a formal proof of the resulting extension of the threshold theorem to continuous time for future work." The paper also says its Supplement outlines such a proof, but that part of the HTML could not be read. Its proved threshold theorem (SI Thm 1) is in discrete time. The paper does not treat the 4D toric code under Toom's rule; it mentions the 4D toric code only for thermal noise. It does not cite DOA.

**Time-independent local memory for the 4D toric code in continuous time.** No paper found proves one.
- DOA proves the synchronous (PCA) and Floquet-Lindbladian versions, and states the time-independent case as open (§1.5.3).
- Ponarovsky, arXiv:2610.38847 (v3, 3 Dec 2026), proves a circuit-level threshold for a constant-depth sweep cycle on the (d,d′)-toric codes, including 4D, under local stochastic Pauli noise. That is discrete time, not a Lindbladian. Its abstract does not support the claim, reported by one web-search summary, that it discusses gaps in Ahn's 4D Toom proof. The HTML body returned 404, so that claim is unchecked.
- A GitHub release ("toom-eroders-correlated-writes") reportedly mentions an autonomous 4D memory from a time-independent Toom Lindbladian. That description came from a search-engine summary and has not been checked. No paper or proof was found behind it.

On this evidence, the manuscript's time-independent 4D result (§§3–6, given §3.2 is closed) appears to be new. That conclusion rests on an incomplete citation search.

**Gray (1999), "Toom's stability theorem in continuous time".** The condition is still not found in a precise form.
- Swart–Szabó–Toninelli (arXiv:2202.10999, §1.5) say only that Gray "proved a stability theorem for monotone interacting particle systems (i.e., in continuous time)". They cite [Gra99, Thm 18.2.1], which is Gray's eroder characterization for monotone maps, a discrete-time notion. Their §1.2 cites [Gra99, Examples 18.3.5–18.3.6], which show that adding the identity map can make an eroder unstable and a non-eroder stable.
- Gács (arXiv:2306.13226, §5) says: "In continuous time, a simple characterization of eroders similar to Theorem 1 is not available. But Gray gave a sufficient condition, and proved … that transition rates corresponding to the Toom rule with a small noise in continuous time are non-ergodic." He adds (§6) that the proof uses the Bramson–Gray decoding hierarchy.
- The Springer abstract says the obstacle is that discrete-time systems can shift space at each step while continuous-time systems cannot, and that "once those shifts are neutralized" the two have the same stability properties.

Neither secondary source states the condition, and the chapter itself (doi 10.1007/978-1-4612-2168-5_18) could not be reached.

The question for §9 therefore stands. The asynchronous Toom (NEC) rule for the classical 2D problem is known to be stable from Gray 1999 at least, as Gács's quote shows. The novelty claim for §9 should be limited to the explicit bound p_c(r) = Θ(r) and to the quantum (toric-code) setting. It should not claim the classical continuous-time stability itself. Whether Gray's sufficient condition gives a linear-in-r bound cannot be decided without the chapter.

## Addendum 3 (25 December 2026): the written §3.2, the local bad square of §9, and two citation checks

*Which text was reviewed.* The branch I was pointed to, `origin/claude/eager-pasteur-1slsni`, still holds the old §3.2 remark (commit 1385cdc4). The rewritten §3.2 is in `async_toom.md` on `origin/claude/local-decoders-lean`, commit da1454b0, and that is the text reviewed below. The citation checks used the arXiv PDFs: 2610.05589 v1 and 1010.2901 v2, both run through `pdftotext`.

### §3.2, step by step

**Verdict: correct.** I found no gap. The defects below are in wording and in the claims around the proof.

1. *Reduction.* For a jump `B h(s)` with `h` a function of the checks, `L (AρA†) L† = |h(s(A))|² (BA)ρ(BA)†`, and `L†L = |h|²(s)` acts on `AρA†` as the scalar `|h(s(A))|²`. So mixtures `∑_A P(A) AρA†` are closed under the generator, and `P_t` is one Markov chain on both sectors together. This needs no locality of `h`. With time dependence, the time-ordered propagator does the same. A Hamiltonian in the algebra of the checks commutes with every `AρA†` (both sides give the scalar `H(s(A))`), so it drops out. This also covers DOA's `H(t) ∈ 𝒜`.
2. *Rings.* **Checked; one wording fix.** In one step, the probability of a correction of `f` in a sector is `q·1 + (κ-1)q · (|g|²-1)/(κ-1) = q|g|²`, and of noise `A_f` it is `γ₀q · |h|²/γ₀ = q|h|²`. These are the rates of step 1. Two events in one step have probability `O(q²)`, uniformly, since all rates are bounded. So `M_δ = 1 + δG(t) + O(δ²)`, and for piecewise continuous `G` the product of these matrices converges to the propagator on the finite state space. All acceptance probabilities lie in `[0,1]` once `q ≤ 1/κ` and `γ₀ q ≤ 1`.
   The fix: "A face is active if one of its rings is accepted" lumps the two kinds of ring together. It should say that an accepted *correction* ring (first or second) makes the face active for the Toom flip in its sector, which flips it only if both forward edges are marked. An accepted *noise* ring applies `A_f` unconditionally. As written, an accepted `Z` noise ring would be a conditional Toom flip, which is not the jump `Z_f h`. The proof is not affected, because noise rings near a good cube are excluded anyway.
3. *Lemma B with "alone" defined by rings.* Checked. If the first ring of `(x;i,j)` rings and no other face at the corner `x` in this sector has a first or second ring, then `(x;i,j)` is the only active face at `x` in that step. Rings of the other sector act with `X` and do not change edge checks. Faces at the corners `x - e_k` that contain an edge at `x` are excluded after `t'` by case (b). Noise rings at the corner are excluded by the bad-cube definition. So both edges `i, j` become unmarked, as Lemma B needs.
4. *Lemma C.* `(1-q)(1-(κ-1)q) ≥ 1 - κq`, so a face is alone with probability `≥ q(1-κq)^(D-1) ≥ q 2^(-D)` for `κq ≤ 1/2`. The alone events at distinct corners depend on disjoint sets of rings, so the waiting times are independent as before.
5. *Lemma D on all correction rings.* `P(a ring at a face in a step) ≤ κq`. The faces of a staying trace are distinct, so the product bound holds. With `R = ⌈C₁κΔ⌉` the bound is `(2Deκq N/R)^R ≤ (2De/C₁)^R`. Then `(2g+R)/s`, and so `K₁`, depend on `κ`. That is allowed, since the statement says the constants depend on `κ`.
6. *Bad cubes from rings only.* **Checked; this is the key step and it holds.** Every place where Sections 4–6 use the dynamics near a good cube was checked:
   - Lemma A needs no accepted error near: true, since there is no noise ring of this sector (types `Z`, `Y` for the edge sector) near.
   - Lemma B needs alone ⇒ sole active face: true by step 3.
   - The slow descending trace lies in the local event of Lemma C, which is now defined through alone, an event of the rings.
   - The fast staying trace lies in the event of Lemma D on the correction rings.
   - Section 6 step 3 uses only the staying-trace speed and that errors lie in bad cubes.

   None of these uses how acceptance depends on the state. The rings are independent across faces, steps and types, and independent of the state, so the bad cubes are local stochastic by the argument of Section 5. The noise count: types `Z, Y` give `2γ₀q` per face and step, and `N ≤ Δ/q + 1 ≤ 2Δ/q` gives `N·2γ₀q ≤ 4γ₀Δ`. One wording point: `γ₀` is the bound on `|h|²` and must also be the (κ-dependent) threshold. The Proposition should say "for `γ₀ ≤ γ₀(κ)`".
7. *Conclusion.* Checked. Section 6 shows that failure in a sector implies a long walk with many bad cubes. With the bad cubes of that sector defined by rings, failure of each sector is contained in an event of the rings, and its probability is bounded as in Section 6. A union bound over the two sectors needs no independence and no Markov property of a single sector. Cross-sector dependence of `g, g', h` enters only through acceptance, which the bound never looks at.

**A claim to correct, in the Remarks.** "This class is larger than the one of arXiv:2610.05589" should read "**not contained in**". The rate condition is DOA Def. 2.22, eq. (33): `Γ_i^(X)(t) ∈ 𝒜_X`, `Γ_i^(Z)(t) ∈ 𝒜_Z`, checked in the PDF. It does forbid the cross-sector rates that §3.2 allows. But DOA's correction Lindbladians (Def. 2.24) need no lower bound `|g|² ≥ 1` on the correction rate, and §3.2 needs one. Neither class contains the other.

### §9, the local bad square

**Verdict: correct.**
- The local event, "for one of the at most `2^g` courses from `x`, the composition of the last `φ_coop` times reaches the start of the block", contains every slow trace: the trace times are exactly that composition, minus one per move. The event depends only on which maps were chosen, which is independent of the states.
- Sites on a course are distinct, since `x_1 + x_2` increases, so the waiting times are independent geometric variables with parameter `r`.
- The excuses check out:
  - `x` itself, zero at all earlier times by monotonicity, serves `-x_1` and `-x_2`.
  - The endpoint `y` of `g` moves is zero at the start of the block, again by monotonicity.
  - `⌊y_1/s⌋ + ⌊y_2/s⌋ > ⌊x_1/s⌋ + ⌊x_2/s⌋ + g/s - 2 ≥ ⌊x_1/s⌋ + ⌊x_2/s⌋ + 2`.
  - The displacement is at most `g/s + 1 ≤ 6` squares.
- Bad squares in disjoint space-time neighbourhoods are independent, and `Np ≤ 2Δp/r`.
- The upper bound `r/(1+r)` by the expected number of backward paths is correct.

### The two citation checks reported by the author

* **DOA Definition 6.2: confirmed.** The PDF reads: "Definition 6.2 (4D Toom predicate). Fix the standard coordinate orientation of Λ. … let e⁺_{i,µ} and e⁺_{i,ν} be its two positively oriented boundary edges. For s ∈ Σ_X, define the X-sector Toom predicate by a_i^(X)(s) = s_{e⁺_{i,µ}} s_{e⁺_{i,ν}}." It adds: "Equivalently, a_i^(X)(s) = 1 if and only if both positively oriented boundary edges of i carry syndrome. The Z-sector predicate a_i^(Z) is defined by the same construction on the dual lattice." So the note's table row is right. My earlier remark (Addendum 2) that Def. 6.2 could not be fetched is withdrawn: the HTML is cut off before Section 6, but the PDF has it. The open-problem sentence is in §1.5.3, as the revised note now says.
* **PCC inconsistency: confirmed.** In the PDF the rule is §IX.D, "4D Quantum Toom's rule"; the HTML renders it as IX.4.
  - Eq. (29) and the text before it define "Z type edge stabilizers"; eq. (30) defines X-type cubes.
  - The prose says to "X 'flip' a qubit if both its neighboring lower side Z edge stabilizers are not satisfied, but also to Z 'flip' a qubit if both its lower side X cube stabilizers are not satisfied".
  - Eq. (32), on the other hand, is `R^Z = Z P^X ρ P^X Z + …`, with `P^X` "the projector onto the subspace where a Z flip should be performed". Eq. (33) builds it from the edge operators: `P^X = ¼(1 - E_{ê1})(1 - E_{ê2})`.
  - So eqs. (32)–(33) pair a `Z` flip with `Z`-type edge checks. The flip commutes with those checks, so they cannot detect what it corrects. That contradicts the prose.
  - The following sentence, "R^X … introduces an X 'flip' depending on the corresponding projectors P^Z in terms of Z type stabilizers", is again consistent with the prose.

  The note's choice to follow the prose is the only reading under which the rule corrects anything.

*A further finding from the same PDF, relevant to §2 of the note.* PCC cite Gray 1999 themselves. Their reference [13] is "Gray, L. F. Toom's Stability Theorem in Continuous Time (Birkhauser Verlag AG, 1999)", cited together with Toom [12] for the 2D classical rule, "which is proven to provide an exponential survival time". So PCC knew of the continuous-time classical result. That does not affect the novelty of the quantum 4D statement, since PCC prove nothing for 4D. But the note's §2 could say that PCC cite Gray.
