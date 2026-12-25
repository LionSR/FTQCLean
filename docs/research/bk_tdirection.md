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

## Method (`docs/research/bk-scripts/`)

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

## Not done

Exhaustive search over graph codes with `H` patterns up to isomorphism for `n ≥ 6`; codes with
more than one logical qubit; acceptance of several syndromes with different corrections (cannot
help the threshold of one round, but can in multi-round schemes mixing protocols); exact rational
fixed points (the thresholds above are by bisection to `10⁻⁷`).
