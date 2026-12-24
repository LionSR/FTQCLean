# Checks of magic state cultivation with one verification

Sources: arXiv:2611.24852 (Balada Gaggioli, Mareček), arXiv:2409.17595 (Gidney, Shutty, Jones),
arXiv:2609.17706 (Chan et al.), arXiv:2603.05429 and arXiv:2410.02213 (gauging measurements).

## Question

A check measures `M = ∏ U_q X_q U_q†` (`U_q = T` or `T†`) on an encoded `T` state with a cat state.
arXiv:2611.24852 proves the full fault distance at every code distance `d` for a cat verified
`d - 1` times (Corollary 37) and certifies single verifications by integer programs up to `d = 9`
(Proposition 12). It leaves open whether one verification is enough at every distance.

## Result

One verification is enough at every distance if it measures the parities of all pairs of qubits
that lie in a common stabilizer generator. This holds for every stabilizer code with one logical
qubit.

* `StabCode.exists_logicalRegion` (`FTQCLean/Stabilizer/LogicalRegion.lean`): remove a correctable
  set `W`; one connected piece `C` of the rest carries the logical qubit and `Cᶜ` is correctable.
* `VerifiedCat.full_distance` (`FTQCLean/FT/VerifiedCat/Basic.lean`): any sequence of verified checks
  and stabilizer measurements, on an ideal encoded input, with an ideal decoder at the end.
* `VerifiedCat.exists_check` (`.../Explicit.lean`): explicit circuit, at most `Δ (w - 1)` parities at
  each cat qubit and `(5 + 4 Δ (w - 1)) n` locations, where generators have weight at most `w` and
  each qubit is in at most `Δ` of their supports.
* `VerifiedCat.colorCode_check` and the instances `tri7_check`, `tri17_check`, `tri49_check`.

Model: every preparation, gate, measurement and waiting step is a location; a fault replaces its
operator by an arbitrary operator on its qubits. All measurements are postselected.

Proof idea. Charge each fault to one data qubit; this gives a set `W` with `|W| < d`. Off `W` the cat
qubits agree on each verified pair, so their value is constant on `C`. Then the check acts on the
data as an operator on `Cᶜ`, or as such an operator times `M`. The code detects both.

The gadget is not fault tolerant in the sense of Shor: few faults can leave many `X` errors.

## Relation to earlier work

* The gauging papers ask for a graph with Cheeger constant at least 1 (arXiv:2410.02213, Theorem on
  graph desiderata). For one logical qubit and a cat, no expansion is needed here.
* No statement of a bounded number of verifications at every distance was found in a search of
  arXiv on 24 December 2026. This is not a proof of novelty.

## Not proved

* The input is an ideal code state, as in Theorem 4 of arXiv:2611.24852. Preparation and growth are
  not covered.
* The ladder and path circuits of Proposition 12 use fewer parities; they are not decided at `d > 9`.
* No layout on a square grid. The parities are between qubits of a common generator, so they are
  local when the code is.
* The library has no family of color codes with unbounded distance; the theorems take the distance
  of the code as a hypothesis.
* With two or more logical qubits the argument fails: two separate blocks have a piece each.
