# Distilling `T`-type magic states below `√(3/7)`: survey and a first search

Status: numerical exploration, nothing formalized. No protocol beating `√(3/7)` found.

## Question

Bravyi and Kitaev (quant-ph/0403025) distil the `T`-type state, Bloch vector along
`(1, 1, 1)/√3`, with the `[[5, 1, 3]]` code from every Bloch radius `r > √(3/7) ≈ 0.6547`
(infidelity `< (1 − √(3/7))/2 ≈ 0.1727`). The stabilizer octahedron meets that axis at
`r = 1/√3 ≈ 0.5774`. Whether every state in between is distillable is open.

## What is known (survey)

* `H` direction: tight. Reichardt (quant-ph/0411036) distils with the Steane code every state
  whose projection on an `H` axis is outside the octahedron (infidelity `< (1 − 1/√2)/2`); the
  planes of that threshold contain the edges of the octahedron. The same paper leaves the `T`
  direction open and remarks that the 2-qubit code of `ZZ` takes a `T`-axis state into the `xz`
  plane, where the Steane code applies.
* `T` direction, searches without success: all `[[5, 1]]` codes (Rall, arXiv:1702.06990, signed
  weight enumerators); all `[[n, 1]]` codes with the order-3 transversal Clifford for `n < 20`
  (Kalra–Prakash, arXiv:2501.10163); quadratic residue codes (2026, IOP Quantum Sci. Technol.,
  none beats the 5-qubit thresholds). Bound states near the face for every fixed `n`:
  Campbell–Browne, arXiv:0908.0836, arXiv:0908.0838.
* An unreviewed claim (GitHub issue in OpenRSI-Foundation/physics-commons) that a single
  stabilizer code beating `√(3/7)` needs at least `12` inputs. Not checked here.

## Method (`docs/research/limits/bk-scripts/`)

One round: `n` copies of `ρ = (I + r (X + Y + Z)/√3)/2`, measure the stabilizers of an `[[n, 1]]`
code, keep one syndrome, decode, Clifford-twirl. The output Bloch vector is
`v = (c_X, c_Y, c_Z)/c_I` with `c_L = Σ_{g ∈ S} s(g) σ(g L) (r/√3)^{wt(g L)}` (`σ` the sign of the
Pauli string, `s` the syndrome character), computed for all syndromes at once by a Walsh–Hadamard
transform (`senum.py`). Two routes:

* `T` route: `r' = (|v_x| + |v_y| + |v_z|)/√3`; threshold = least `r` with `r' > r`.
* `H` route: `max(|v_a| + |v_b|) > 1` puts the output beyond an edge plane, where the Steane code
  of Reichardt distils; threshold = least `r` with this.

Every `[[n, 1]]` code is a graph code up to local Cliffords; for this input the local Cliffords
reduce, modulo Paulis (syndrome relabelling) and the order-3 `T` Clifford (a symmetry of `ρ`), to
`I` or `H` on each qubit. So a code is a graph on `n + 1` vertices (vertex `0` the reference) with
a pattern of `H`.

## Results

* Check: the `5`-qubit code (cycle `C_5` plus a hub) gives exactly `√(3/7)` on the `T` route.
* The `ZZ` code: `H` route from `r ≈ 0.718`.
* Cyclic graph codes (circulant on the data, hub joined to all, `H` patterns constant or
  periodic), best thresholds:

  | n | T route | H route |
  |---|---------|---------|
  | 5 | 0.6547 (5-qubit code) | 0.7467 |
  | 6 | none | 0.7174 |
  | 7 | 0.7746 | 0.7383 |
  | 8 | 0.7756 | 0.7174 |
  | 9 | none | 0.7203 |
  | 10 | 0.8453 | 0.6891 |
  | 11 | none | 0.7307 |
  | 12 | 0.8807 | 0.7094 |
  | 13 | 0.9056 | 0.7287 |

* Random graph codes (`n = 5`, `3000` samples) and simulated annealing over Clifford walks
  (`n = 5, 6, 7`) did not even recover the `5`-qubit code: unstructured sampling is useless here.

The `H` route at `n = 10` (`0.689`) is the best non-`T` route found, still above `√(3/7)`.

* Exhaustive over all graph codes with `H` patterns for `n ≤ 7` (`docs/research/limits/bk-scripts/exh.c`; data graphs up to
  isomorphism from the networkx atlas, every set of neighbours of the reference, every `H`
  pattern: `33 728`, `628 992` and `16 971 264` codes for `n = 5, 6, 7`): at `r = 0.654` no code
  has `r' > r` on the `T` route or crosses the edge plane on the `H` route. This repeats Rall's
  `n = 5` result and extends it to `n = 6, 7`, for one round with one accepted syndrome. For
  `n = 5, 6` the same holds at each of `41` points `r = 0.578, 0.5799, …, 0.654` (step `0.0019`),
  so no such code improves anywhere on that grid, by either route; for `n = 7` only `r = 0.654`
  was run.

Exact statement of the null result: no `[[n, 1]]` stabilizer code with `n ≤ 7`, used once with one
accepted syndrome and a Clifford correction, takes a `T`-axis state of radius `0.654` to a state
of larger `T` projection or across an edge plane of the octahedron (for `n ≤ 6`, the same on the
grid above). Since beating `√(3/7)` on the `T` route needs an improving step at every radius up to
`√(3/7)`, in particular at `0.654`, no iteration of such single-round protocols with `n ≤ 7` beats
`√(3/7)`; on the `H` route, starting from `0.654` (or a grid point for `n ≤ 6`) does not reach
Reichardt's region in one step. Not excluded: multi-round schemes whose intermediate states are
off the `T` axis, codes with more logical qubits, `n ≥ 9`.
* `n = 8`, at `r = 0.654` only. Data graphs are all `12 346` graphs on `8` vertices up to
  isomorphism (`gen8.py`, from the `7`-vertex atlas). Every reference neighbourhood and every `H`
  pattern gives `805 946 880` codes. No code is a candidate.
  * `T` route: the largest `r' − r` is `1.0 · 10⁻¹⁴`, which is rounding at a stabilizer-like
    fixed point.
  * `H` route: the largest `max(|v_a| + |v_b|) − 1` is `−0.00245`.
  * So the null statement above holds for `n ≤ 8` at `r = 0.654`.
* The nearest misses on the `H` route are the star graphs (repetition codes, Reichardt's `ZZ` code
  for `n = 2`): with the best syndrome, `max(|v_a| + |v_b|)` tends to `1` from below as `n` grows,
  at every `r` (`0.9886, 0.9942` at `r = 0.6, 0.654` for `n = 7`; `0.9999` for `n = 14`), but
  crosses `1` only from `r ≈ 0.717` (even `n`). The outputs approach the edge plane without
  crossing it.

## Two steps

Step 1: every graph code with `n₁ ≤ 5` at `r = 0.654`, every syndrome (`step1.py`): `351` distinct
outputs up to signs and order of the components, of which `9` lie outside the octahedron
(`|x| + |y| + |z| > 1`; the others are stabilizer states and useless). Step 2 (`two.c`): every
graph code with `n₂ ≤ 5` on copies of one such output, with the axes of each qubit permuted
independently (the `6` local Cliffords modulo Paulis for an input off the `T` axis): `74` million
codes for `n₂ = 5`. No output has `T` projection above `0.654` or crosses an edge plane (best
margins `−8.7 · 10⁻¹¹` on the `T` route, which is the trivial code, and `−0.0024` on the `H` route).
Not covered: step 2 on copies of different step-1 outputs, more than two steps.

## Repetition codes: a uniform no-go (paper proof, not formalized)

The star graph codes are the repetition codes: stabilizers `X_i X_j` (after the `I`/`H` pattern,
each qubit measured in its `X` basis or, after `H`, the same up to the sign of `Y`), `n ≥ 2`.

**Claim.** For every `n ≥ 2`, every `I`/`H` pattern and every syndrome, a `T`-axis input of radius
`r ≤ r₁ = √3 (√2 − 1) ≈ 0.71744` gives an output that does not cross an edge plane of the
octahedron (`H` route) and whose `T` projection is at most `r` (`T` route). The bound is sharp:
for even `n` the all-equal syndrome crosses an edge plane for every `r > r₁` (for `n = 2` this is
Reichardt's `ZZ` code).

**Proof.** Write `a = r/√3` for each Bloch component. In the `X` basis of a qubit, `⟨±|ρ|±⟩ =
(1 ± a)/2` and `|⟨+|ρ|−⟩| = a/√2`, with phase `±π/4`. A syndrome is a sign pattern `s` up to a
global flip; let `m = (#plus) − (#minus)`, so `|m| ≤ n`. On the logical basis `|s⟩, |s̄⟩` the
output has longitudinal component `L = tanh(|m| λ)`, `λ = atanh a`, and transverse component
`T = γⁿ / cosh(m λ)`, `γ² = 2a²/(1 − a²) = 2r²/(3 − r²)`, along an axis or a diagonal of the
transverse plane (the phase is a multiple of `π/4`). Put `β = γ e^λ = √2 a/(1 − a)` and
`β' = γ e^{−λ} = √2 a/(1 + a)`; `r ≤ r₁` is `a ≤ √2 − 1`, that is `β ≤ 1`.

* `H` route. `T + L > 1` is equivalent to `γⁿ > e^{−|m|λ}`; since `|m| ≤ n` this needs `β > 1`.
  The diagonal case `T/√2 + L > 1` needs `β > 2^{1/(2n)} > 1`, and `√2 T > 1` needs `γ² > 1/2`,
  that is `r > √(3/5)`. Conversely for even `n`, `m = n` and `β > 1` give `T + L > 1`.
* `T` route, `r' = (c T + L)/√3` with `c = 1` (axis) or `√2` (diagonal); with `j = |m|` and
  `γ ≤ 1`, `T ≤ γ^j / cosh(jλ) = 2/(β'^{−j} + β^{−j}) ≤ 2 β'^j`. For `j = 0`, `r' ≤ √2 γ²/√3 ≤ r`.
  For `j = 1` (`n ≥ 3` odd), `T ≤ γ² · γ/cosh λ` and `(√2 γ/cosh λ + a)/√3 = r`, so `r' < r`. For
  `j ≥ 2`, `tanh(jλ) = 1 − 2/(e^{2jλ} + 1)` and `β' e^{2λ} = β`, so `r' ≤ r` follows from
  `√2 (β^j + β'^j) ≤ 1 + (3a − 1)(e^{2jλ} + 1)/2`. The left side decreases in `j` and the right
  side increases (`3a ≥ 1`), so `j = 2` suffices:
  `√2 (β² + β'²) ≤ 1 + (3a − 1)(e^{4λ} + 1)/2` on `1/3 ≤ a ≤ √2 − 1`, a one-variable inequality
  between rational functions, true with margin at least `0.116` (checked on a grid of `10⁵` points).
  A cleaner route, the one formalized: with `P = (1 + a)^k (1 − a)^l`, `Q = (1 − a)^k (1 + a)^l`,
  `W = (√2 a)^n`, the claim is `2 √2 W + |P − Q| ≤ 3 a (P + Q)`; writing `k = l + j` and dividing by
  `(1 − a²)^l`, the cases `j = 0, 1` need `2 √2 a ≤ 3 (1 − a²)` and `2 a² ≤ 1 − a²`, and `j ≥ 2`
  reduces (with `√2 a ≤ 1 − a`) to `4 √2 a² ≤ 2 a + 6 a³`, that is `a (3 a² − 2 √2 a + 1) ≥ 0`,
  whose quadratic has negative discriminant `8 − 12`. The edge planes need `√2 a ≤ 1 − a` and,
  for the diagonal pair, `2 (2 a²)^n ≤ (1 − a²)^n` with AM–GM.

Formalized: `FTQCLean/Quantum/RepetitionMagic.lean`, `RepetitionMagic.no_edge`,
`RepetitionMagic.no_gain`, `RepetitionMagic.edge_sharp` (for every `n ≥ 1`; the input identified
with the `T`-type state by `RepetitionMagic.ent_eq`, the syndrome space by
`RepetitionMagic.mem_syn_iff`).

So the repetition codes, at every `n`, neither cross an edge plane nor improve `r` below `r₁`: the
near misses of the search approach the edge plane only as `n → ∞`. This is uniform in `n`, unlike
the bound states of Campbell and Browne, but it concerns one family only. Whether it is stated in
Reichardt or Campbell–Browne: not found in the abstracts and summaries checked; for `n = 2` the
threshold `r₁` (infidelity `(1 − r₁)/2 ≈ 0.1413`) is presumably in Reichardt's remark on the `ZZ`
code.

## Not done

Exhaustive search for `n ≥ 8` (`12 346` data graphs, about `8 · 10⁸` codes); codes with
more than one logical qubit; acceptance of several syndromes with different corrections (cannot
help the threshold of one round, but can in multi-round schemes mixing protocols); exact rational
fixed points (the thresholds above are by bisection to `10⁻⁷`).
