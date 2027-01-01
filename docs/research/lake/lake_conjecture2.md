# Lake's Conjecture 1 (decoding time `O(log L)`): evidence, and what is proved

**Status.** The sections up to "A route to a proof" are numerical evidence and a heuristic
argument. The finite-`v` sections are notes from the outlook-nogo session. The section "What is
proved in Lean" says what is now proved, for the decoder with
instantaneous messages (`v = ∞`) only. The file name keeps the old numbering; in v4 the conjecture
is Conjecture 1.

## The conjecture

E. Lake, *Fast offline decoding with local message-passing automata*, arXiv:2506.03266v4,
Conjecture 1 (eq. (104), end of Sec. 5.3; earlier notes here called it Conjecture 2): "If `E` is a `p`-bounded error
model with local correlations, then for `p < p_c`, `t_dec = O(log L)`." Here `t_dec` is the expected
number of steps until no anyon is left, and "local correlations" means exponentially decaying
connected correlations (section 2.2). Lake proves `t_dec = O((log L)^η)` with `η < log_2 13`, and
in the proposition "Gerrymandering" constructs noise with correlations on blocks of size
`(log L)^b`, `b > log_5 6`, for which `t_dec = Ω((log L)^{log_5 6})`. The conjecture says that local
correlations rule this out.

## The observation

Lake's Gerrymandered operator `S^l(X)`, with `S(O) = O^{⊗5} ⊗ 1^{⊗|O|}` (`n = 6`), has extent
`r = 6^l` and only `w = 5^l = r^{log_6 5} ≈ r^{0.898}` errors. Lake forces every other site of its
block to be error-free, which costs `(1-p)^r`, exponentially small in `r`; this is why his noise
model needs long-range correlations. But the decoder does not need those sites to be empty:
**with only the `w` error sites fixed and i.i.d. background noise everywhere else, the pattern still
takes time about `0.4 r`.**

## The experiment

Decoder: Definition 3.1 of the paper (1D message passing, repetition code on a ring of `L`
sites), speed `v = 3`, `m_max = L`, synchronous, trivial initial messages; an anyon moves towards
the side whose message is smaller (the closer anyon) and does not move on a tie. Script
`lake_conjecture2/sim1d.py`; the pattern and the background in `lake_conjecture2/gerrymander.py`
(ring of `L = 3r + 50` sites, pattern on `[r, 2r)`, every other site an error with probability
`q`, independently). The quantity is `t_dec / r`.

| `l` | `r` | `w` | `q` | trials | min `t_dec/r` | median | fraction `≥ 0.4` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 36 | 25 | 0, 0.02, 0.05, 0.1 | 1, 6, 6, 6 | 0.53 | | 1 |
| 3 | 216 | 125 | 0 | 1 | 0.444 | | 1 |
| 3 | 216 | 125 | 0.1 | 500 | 0.472 | 0.514 | 1 |
| 3 | 216 | 125 | 0.2 | 30 | 0.537 | 0.593 | 1 |
| 3 | 216 | 125 | 0.3 | 20 | 0.653 | 0.752 | 1 |
| 4 | 1296 | 625 | 0 | 1 | 0.407 | | 1 |
| 4 | 1296 | 625 | 0.1 | 150 | 0.427 | 0.442 | 1 |
| 4 | 1296 | 625 | 0.15 | 8 | 0.442 | 0.453 | 1 |
| 5 | 7776 | 3125 | 0, 0.1, 0.1, 0.2 | 1 each | 0.401 | | 1 |
| 6 | 46656 | 15625 | 0.1 | 1 | 0.401 | | 1 |

(The rows with `q ≤ 0.3` at `l = 2, 3` and `l = 4, q = 0.15` were run with the background removed
from the neighbours of the pattern's error sites; the rows with 500 and 150 trials, and `l = 5, 6`,
were not.) Under the same decoder, i.i.d. noise of rate `0.1` alone gives mean `t_dec` 1.4, 1.9,
2.8, 3.8, 4.8 for `L = 64, 256, 1024, 4096, 16384` (maximum 9), so the slow decoding is caused by
the pattern.

For `n = 3, 4` the same construction is decoded fast (`t_dec/r → 0`), in line with Lake's remark
that `n ≥ 6` is needed at `v = 3`.

## Heuristic consequence

Suppose that, for some `ρ > 0` and all `l`, the pattern is slow (`t_dec ≥ 0.4 r`) with conditional
probability at least `ρ` given that its `w` error sites are errors and the rest is i.i.d. Under
i.i.d. noise of rate `p`, a fixed block of `r` sites contains the pattern with probability `p^w`,
and the `L/(3r)` disjoint blocks are independent. Taking `5^l ≈ log L / (2 log(1/p))`,
some block is slow with probability bounded below, so

`E t_dec ≥ c ρ (log L / log(1/p))^{log_5 6}`, with `log_5 6 ≈ 1.113`,

which contradicts `t_dec = O(log L)` already for i.i.d. noise. At simulable sizes this is invisible:
`r = 216` needs probability `p^{125}`.

## A route to a proof

The missing step is the robustness assumption. Lake gives the argument himself, for a different
quantity: in arXiv:2510.08056, proof of the theorem "message passing decoders are Gerrymandered on
average" (appendix), the Cantor string is coarsened at scale `(log L)^λ` and the background is
conditioned to have no cluster of size `(log L)^δ`, `δ < λ`. Linear erosion then removes the
background while the string's defects move by `o((log L)^λ)`, after which the string fuses as in
isolation. There the scale is `L` and the conclusion is about the logical failure rate and the memory
time. Localized to a window of size `C r` (the light cone of `r` steps), the same argument gives
the robustness assumption with `ρ → 1`, and the lower bound above with exponent
`1/(log_6 5 + ε)` for every `ε > 0`. Neither 2510.08056 nor Selub–Bhardwaj–Lake, arXiv:2609.11457 (who
write that Lake's decoding time "appears to grow as log L") draw this consequence for the decoding
time.

## Which decoder the conjecture is about: finite versus infinite message speed

Read from the arXiv HTML of v4, 16 Oct 2025. Section 6.3, Section 7 and the appendices could not be
retrieved.

* **Numbering.** In v4 the conjecture is **Conjecture 1** (eq. (104), end of Sec. 5.3): "If ℰ is a
  p-bounded error model with local correlations, then for p < p_c, T_dec^(ℰ) = O(log L)." Earlier
  versions of this document called it Conjecture 2, after the order of labels in the source. No
  "Conjecture 2" appears in the parts of v4 that were read. The file name is kept so that links
  stay valid.
* **Decoder.** `p_c` is the threshold of the message-passing decoder of Definition 3.1 / 3.4, at
  finite speed `v`. Its threshold theorem (Thm 5.1) needs `v > 2`, and `v ≥ 3` is used from Sec. 4.2.3
  on. The conjecture names no `v`. The natural reading is "for the decoder of Thm 5.1, any fixed
  `v` for which it has a threshold".
* **Definition 3.1.** Each site has messages `m⁺_r, m⁻_r ∈ {0, …, m_max}`, eq. (13).
  * Substep, eq. (15): `m⁺_r ← 1` if `r - 1` is an anyon, else `m⁺_{r-1} + 1` if that is nonzero, else
    `0`. This is a shift register at speed one site per substep, with no minimum taken.
  * One time step is `v` synchronous substeps, eq. (16), then the feedback.
  * Feedback: an anyon moves one site towards the smaller nonzero message, and does not move on a
    tie. The edge `⟨r, r+1⟩` is flipped by OR-feedback, eq. (17)–(18).
  * The printed force `f_r = sgn(-m⁺_r + m⁻_r)` points the other way from the verbal rule when both
    messages are nonzero; the verbal rule is the intended one.
  * Initial messages are `0`. `m_max = L` is allowed with `2D log₂ L` bits per site.
* **Infinite speed.** Lake states it only informally (Fig. 1 and Fig. 3 captions): at `v = ∞` each
  anyon moves towards its nearest neighbour. At finite `v` it moves towards the nearest anyon in its
  past light front, possibly towards a site where an anyon was annihilated recently. The Lean modules
  `FT/LocalDecoder/Lake/Inf*.lean` and `FT/LocalDecoder/Lake/Background*.lean` treat `v = ∞`.

### What changes at finite `v`

1. **Gerrymandered pattern.** Lake, Sec. 5.3: the recursion "takes ρ to (|1⟩⟨1|)^{⊗L} only if
   v ≥ 5. For n = 6 however, any v ≥ 3 is sufficient", and "T_dec is still clearly Θ(L) since taking
   v<∞ only slows down the decoding" (about `0.35 L` at `v = 3`, `n = 6`). That sentence is a claim,
   not a proof. The experiments above are at `v = 3`, so the numerical evidence is already for finite
   `v`. The Lean nominal recursion is at `v = ∞`. Transferring it needs a comparison principle: if
   every anyon's nearest neighbours stay within `v`, the finite-`v` step equals the `v = ∞` step. In
   the Gerrymandered pattern the gaps grow to `Θ(r)`, so this fails at the late stages, and a real
   finite-`v` argument is needed there.
2. **Background clearing.** Two things change.
   * Influence from outside an island now travels as messages. A message from an anyon at distance
     `g` carries a value `≥ g`, also when it is stale, so it does not beat an in-island partner at
     distance `< g`. The zone lemma should therefore survive, with margins increased by `O(v)` per
     step.
   * The erosion of an isolated island is the delicate part. With trivial initial messages an
     anyon does not move until a message reaches it. Stale messages can pull an anyon towards a
     recently annihilated partner. Lake's Sec. 4.2.2 says the unmodified rules erode clusters "in the
     limit v = ∞". For finite `v` his erosion lemma is proved for the rules as stated there, which were
     not checked here. An erosion lemma for Definition 3.1 at finite `v` is the first thing to prove.

### Finite `v`: an outward wobble, and a numerical check of Lake's erosion bound

**Fact about Definition 3.1** (`v = 3`, initial messages `0`, anyons at `0, 1, 5, 10`, i.e. errors on
edges `{0} ∪ [5, 10)`): the anyon sets at steps `0, 1, 2, 3, 4, 5` are `{0,1,5,10}`, `{5,10}`,
`{4,9}`, `{5,8}`, `{6,7}`, `∅`. At step 1 the anyon at `5` receives `m⁺ = 4`: the backward ray
from `5` hits the anyon at `1` during substep 2, which had already annihilated. It also receives
`m⁻ = 5` from the anyon at `10`, so it moves left. The hull `[5, 10]` becomes `[4, 9]`. At infinite
speed this cannot happen, since the outermost anyons only move inwards.

This contradicts no printed statement of Lake, as far as the parts read go:

* Lemma 4.4 only claims that anyons initially in the ball never leave it. `LakeFin.Confined.iterate`
  proves this in 1D for any initial state without messages entering from outside.
* The slice claim (40) is stated only after `t_move = W/v`. The wobble happens before (`t = 2 <
  10/3`).

It does break the naive invariant "the hull never grows", so proofs at finite `v` need Lake's
start-up time.

**Numerical check** (`lake_conjecture2/finite_v_erosion.py`): every isolated error set on at most
14 consecutive edges, `v ∈ {3, 4, 6}`, initial messages `0`.

* Every set is cleared, within at most `0.8 w + 1` steps (`w` = anyon hull width). This is below
  Lake's bound `w (1 + 1/v)` (Lemma 4.4).
* For `v ∈ {3, 4}`, with `t₀ = ⌈w/v⌉`, the anyons at every step `t ≥ t₀` lie in
  `[c + (t - t₀), d - (t - t₀)]`. This is Lake's slice claim (40) in 1D; there are no violations.

So in 1D the start-up time `t₀ = ⌈w / v⌉` suffices, and clearing takes at most `⌈w/v⌉ + w/2` steps.

**Obstacle to a formal proof.**

* The anyon on the outer line of the band never receives a message from outside: every backward ray
  outwards stays ahead of the band, which moves at speed one, slower than the ray. This part goes
  through.
* What must also be shown is that it receives some message from inside. The set of sites reached by
  `m⁻` messages is the union of the anyon trails shifted left by one site per substep. Such a trail
  has a one-site gap whenever its anyon moves right, because a backward ray crosses an anyon moving
  away from it within one step boundary without meeting it.
* Lake's argument ("B ⊂ PLF(r, t ≥ t_move)") treats the past light front as covered. A gap-free
  version needs an extra argument, for instance that some inside trail has no gap at the relevant
  site. No counterexample was found up to width 14. Whether this is a gap in Lake's proof or only in
  its exposition is open here.

## What is proved in Lean, and how it compares with the conjecture

**Proved** (`FTQCLean/FT/LocalDecoder/Lake/InfAsymp.lean`, `LakeInf.exists_log_rpow_le_mean_time`):
- **Setting.** The chain has `N` edges, and each edge is an error independently with probability
  `p`, for some `0 < p ≤ 1/416`. The decoder is `LakeInf.step`: every anyon moves one site
  towards the strictly nearer anyon, does not move on a tie, and edges are flipped by OR.
- **Statement.** For `N ≥ N₀(p)` and every stopping time `τ` at which no anyon is left,
  `(log N)^(21/20) ≤ E τ`.

The comparison below was checked against the v4 text. The quotes are from arXiv:2506.03266v4.

| Point | Lake, v4 | Lean statement | Match |
|---|---|---|---|
| Quantity | `T_dec` is "the expected number of times 𝒟 must act on an input state with definite syndrome sampled from ℰ(ρ_log) in order to obtain an anyon-free output" (Def. 5.1, eqs. (68)–(70)) | mean over the noise of the first time with no anyon (`E τ` bounds it for every valid `τ`) | yes |
| Noise | Conjecture 1: "a `p`-bounded error model with local correlations"; `p`-bounded means `P(A ⊂ R) ≤ p^{|A|}` (Def. 2.2, eq. (10)) | i.i.d. edges: `P(A ⊂ R) = p^{|A|}`, no correlations | yes (i.i.d. is both) |
| Rate | `p < p_c`; for `v ≥ 10`, `p_c > 1/29^D` (eq. (73)) | `p ≤ 1/416 < 1/29` | yes, for `v ≥ 10`, `D = 1` |
| Decoder | Def. 3.1 at speed `v`, message cap `m_max`; Thm 5.1 allows `m_max = L` with `⌈2D log₂ L⌉` control bits, "for any update velocity v > 2" | `v = ∞`: messages reach every anyon within one step | **no**: equals Def. 3.1 only for `v ≥ L` |
| Geometry | torus `Z_L^D`, periodic (Sec. 2.1) | open chain `Fin N ⊂ ℤ` (`LakeInf`); also the ring `ℤ_N` (`LakeRing.exists_log_rpow_le_mean_time`) | yes on the ring, `D = 1` |

**What this means.**
- The Lean theorems refute the analogue of Conjecture 1 for the instantaneous-message automaton,
  on an open chain and on the ring `ℤ_N`. They do not refute Conjecture 1 as stated, which is about
  a fixed `v`, independent of `L`.
- The ring version is proved (`FTQCLean/FT/LocalDecoder/Lake/Ring*.lean`):
  - `LakeRing.step` is Lake's `v = ∞` rule on `ℤ_N` with cyclic distances.
  - `LakeRing.step_eq_lift` shows that it is the line step of a five-fold periodic lift,
    restricted to one period.
  - The window argument is redone on the ring with periodic separation.
  - `LakeRing.exists_log_rpow_le_mean_time` gives `(log N)^(21/20) ≤ E τ` on the ring.
- What separates the Lean results from Conjecture 1 as stated is now only the finite-`v`
  dynamics (work in progress).
- **Exact decoupling of pattern and background fails at every finite `v`.** An earlier version of
  this note planned it for `v > 2n − 2 = 10`. That plan bounded the smaller own message of each
  pattern anyon by the run lengths at `v = ∞`. At finite `v`, an anyon whose live neighbours are
  far sees ghost messages, from pattern anyons annihilated early, with value about `v·t`. The
  measured maximum of the smaller own message per step is `v` at `v = 3` and `0.98 v` at `v = 6`. A
  stale background message, of value at least `v (t − T_bg)`, can then change a move. In all
  simulations such pulls occur but do not shorten the decoding time.
- The planned route at finite `v` is approximate:
  - Prove that the pattern collapses to one pair of anyons within `w = ε·6^l` of the `v = ∞` pair
    `{a_l, n^l − c_l}`, for any message history of bounded staleness. This would cover the
    background too.
  - `LakeFin.pattern_slow_of_perturb` (`FT/LocalDecoder/Lake/FiniteVGerry.lean`) turns this into a lower bound
    on the decoding time.
  - The collapse lemma is not proved; it is expected to need `v ≥ v₀` for an explicit `v₀`.
