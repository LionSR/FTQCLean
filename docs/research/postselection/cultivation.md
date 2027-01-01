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

* `StabCode.exists_logicalRegion` (`FTQCLean/Stabilizer/ErrorStructure/Erasure/LogicalRegion.lean`): remove a correctable
  set `W`; one connected piece `C` of the rest carries the logical qubit and `Cᶜ` is correctable.
* `VerifiedCat.full_distance` (`FTQCLean/FT/Magic/Cultivation/CatVerification.lean`): any sequence of verified checks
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

## Earlier modules of the library

`FTQCLean/FT/Gadget/Cat/CultivationCheck.lean` treats a check with a cat whose qubits fail one at a time: a
flipped cat qubit costs one fault. It has no preparation or verification circuit, so it does not see
one fault that flips many cat qubits. The modules here model that circuit.
`FTQCLean/FT/Magic/Cultivation/ColorCodeGrowth.lean` treats the growth of the code.

## Arbitrary input

`VerifiedCat.colorCode_cultivation` (`FTQCLean/FT/Magic/Cultivation/NoisyInput.lean`): on a self-dual
doubly even color code of distance at least `d`, run `d` rounds, each measuring all stabilizer
generators and then `H_XY^{⊗ n}`, with every cat verified once. For any input state, fewer than `d`
faults never let a wrong state pass the ideal decoder. `VerifiedCat.noisy_full_distance` is the
statement for a general code. Some round has no fault and projects any state onto the magic state;
the earlier theorem covers the rest. All rounds are on the final code; the savings of a gradual
growth, as in arXiv:2409.17595, are not analysed.

`VerifiedCat.rounds_necessary` (`FTQCLean/FT/Magic/Cultivation/RoundsNecessary.lean`): `r` rounds do not
tolerate `r` faults on an arbitrary input. The input is the encoded eigenvector of `H_XY^{⊗ n}` with
eigenvalue `-1`, and each round has one wrong readout. So exactly `d` rounds are needed. This says
nothing about inputs that already cost faults to prepare.

## Every odd distance

`FTQCLean/Stabilizer/TopologicalCodes/ColorCode/Octagon*.lean` defines a family of triangular `4.8.8` color codes, one for each
odd `d = 2 k + 1`, with `d² - d + 1` qubits.

* `OctagonCode.numLogical_code`: one logical qubit.
* `OctagonCode.distGE_code`: distance at least `d`. The operator `X` on the base has weight `d`, so
  this is the distance; the upper bound is not formalized.
* `VerifiedCat.octagon_cultivation` (`FTQCLean/FT/Magic/Cultivation/Pattern.lean`): `d` rounds of checks
  with one verification each, with real `T` and `T†` gates, on any input, tolerate fewer than `d`
  faults. No hypothesis on the distance is left.
* `VerifiedCat.pattern_cultivation`: the same for every self-dual CSS code with one logical qubit, an
  odd number of qubits and a pattern `D` of `T†` with `|S| + 2 |S ∩ D| ≡ 0 (mod 4)` on every face `S`.

The triangle is not the usual one: `ColorCode2D.tri17` and `tri49` have `(d² - 1) / 2 + d` qubits and
are doubly even, while here some octagons at the legs have weight six, so a pattern with `T†` is
needed. The pattern exists because the faces are independent; it is not written down.

Distance proof. An operator meets the base in a set `S`. If `|S|` is odd, laminar intervals of the
base with an odd number of points of `S` give `(d - |S|) / 2` disjoint cuts, sets of squares that the
operator must hit, and it has two qubits on each square that it hits. The intervals come from a stack
matching. The same linear bound fails for the usual triangle: its value is `2.5` instead of `3` at
`d = 7`.

Literature check (25 December 2026, a short search).

* The codes are known. H. Bombin, *An introduction to topological quantum codes*, arXiv:1311.0277,
  draws the member `d = 9`, a `[[73, 1, 9]]` triangular color code on the 4-8-8 lattice with a red, a
  green and a blue side (figure "triangular code"). It has the faces of
  `OctagonCode.code 4`: squares in rows of 1, 3, 5 and 7, and 20 octagons in rows of 2, 4, 6 and 8,
  of which 2 are cut to weight four and 12 to weight six, with 9 qubits on the base. The comparison
  was made by eye on the figure; it is not a Lean statement.
* Landahl, Anderson and Rice, arXiv:1108.5738, state that the distance of a triangular color code is
  its side length. Their argument multiplies `X` on all qubits by the checks away from one side, which
  gives an operator of that weight, an upper bound. No proof of the lower bound was found there or in
  arXiv:1311.0277.
* H. Bombin and M. A. Martin-Delgado, arXiv:quant-ph/0605138, say that the distance can be
  arbitrarily large, because the support of a logical `Z` must connect the three sides. They give no
  value and no further proof. Their figure shows another cut of the lattice.
* Other sources quote the distance (arXiv:1402.3037, arXiv:1911.00355). arXiv:1512.04193 proves by
  induction the distance of triply even codes built from color codes, not of the triangles.
* So a written proof of the lower bound at every distance was not found. The search was short, the
  fact is regarded as known, and it should not be called a new result.

## Folds

`FTQCLean/FT/Magic/Cultivation/Fold.lean`: a fold contracts `X^{⊗ n}` onto one data qubit by a tree of CNOT
gates, measures it and undoes the tree. With real `T` gates:

* `FoldCheck.harmful`: if `k` disjoint pairs, each untouched after its CNOT, lie in a logical
  operator `L` of least weight, `|L| - k` faults are harmful;
* `FoldCheck.exists_half_distance`: every self-dual doubly even code with one logical qubit, `n` odd
  and least weight `d` odd has a fold that fails with `(d + 1) / 2` faults;
* `FoldCheck.tri7_fold`: on the `[[7, 1, 3]]` code every fold fails with two faults.

These are Corollary 6 and Proposition 34 of arXiv:2611.24852, for folds without partner qubits. The
published circuits have partners that act as flags; they are not modelled. That every fold on every
code has at most half of the distance is not claimed, there or here.

## Rounds of parities, and the square grid

`FTQCLean/FT/Magic/Cultivation/Rounds.lean`, `PathRounds.lean`. The cat of a check may be verified in
rounds, each round the parities of the edges of a graph that is connected on the support of the
measured operator. Every location, each gate and each measurement, may suffer an arbitrary operator
on its qubits, as in the rest of `FT/Gadget/Cat/VerifiedCat`.

* `VerifiedCat.Check.slice_mem_reach_rounds`: if a check has more rounds than faults, some round
  has no fault. That round leaves values of the cat that are equal on all of the support, whatever
  earlier faults did, and later faults are charged to qubits. So the data stay of the form `O ψ`
  with `O` on the charged qubits.
* `VerifiedCat.rounds_distance`: checks with at least `d` rounds each keep the full distance `d` of
  any stabilizer code. No hypothesis on the number of logical qubits, and no parities between all
  pairs of qubits of a generator.
* `VerifiedCat.pathCheck`: each round is the `|T| - 1` parities of consecutive qubits of the
  support. `VerifiedCat.octagon_cultivation_path`: cultivation on the octagon codes at every distance
  `2 k + 1`, from any input, with these checks and `2 k + 1` rounds in each.

This is Lemma 23 of arXiv:2611.24852 with Theorem 4 there, in this circuit model; the paper asks
for `θ` rounds when at most `θ` faults occur in a gadget. The cost is `d` rounds of `|T| - 1`
parities per check, against one round of all pairs in a common generator in
`VerifiedCat.colorCode_check` and `VerifiedCat.octagon_cultivation`. Not new as mathematics.

A check with nearest-neighbour gates (`FTQCLean/FT/Magic/Cultivation/NNCheck.lean`,
`TreeCheck.lean`). `VerifiedCat.sameColor_of_commonNeighbour`: a parity on one ancilla with a CNOT
from each of two cat qubits joins two sites with a common neighbour, which have the same colour of
the chessboard, while a cat grown by CNOT gates between neighbours alternates colours. So the cat
qubits coupled to data are put on one colour and the cat grows through bridge qubits of the other
colour, which are not coupled to data.

* Layout (`VerifiedCat.nnPos`), for any code on `n` qubits: data qubit of column `i` at `(2 i, 2)`,
  its cat qubit at `(2 i, 1)`, the ancilla of the parity of columns `i` and `i + 1` at
  `(2 i + 1, 1)`, `2 n - 1` bridges at `(j, 0)`. The bridges are indexed like data qubits; their
  data qubits, at `(j, -1)`, are never touched.
* `VerifiedCat.Check.tree`, `Check.tree_ideal`: a cat grown along a tree; without faults the check
  measures `M`. `VerifiedCat.nnCheck_ideal` for this check.
* `VerifiedCat.nnCheck_adj`: every two-qubit gate of the check acts on neighbours of the grid.
  `VerifiedCat.nnPos_injective`: distinct qubits have distinct positions, except that the ancilla of
  a parity is reused in every round.
* `VerifiedCat.nnCheck_distance`: with `R ≥ d` rounds and fewer than `d` faulty locations, each an
  arbitrary operator on its qubits, the data, with the bridges in `|0⟩`, keep a projection onto the
  code that is a multiple of `ψ`, for any stabilizer code of distance `d`.
* `VerifiedCat.octagon_nnCheck`: the octagon codes at every distance `2 k + 1`, with a pattern of
  `T` and `T†` and the magic state.

A whole round on the grid (`FTQCLean/FT/Magic/Cultivation/NNCultivation.lean`). The check
`VerifiedCat.nnCheck` takes the set `T` of data qubits it couples; the cat still runs along all
the columns. `VerifiedCat.nnRound`: the `X` and the `Z` check of every face, with `T` the face,
then the check of `M`, all of them `nnCheck`s with `R` rounds of parities.

* `VerifiedCat.ext_rounds_distance`: `VerifiedCat.rounds_distance` for checks on the data and the
  bridges, from `ψ` with the bridges in `|0⟩`.
* `VerifiedCat.Rounds.isExt`: no location of an `nnCheck` touches the data qubit of a bridge
  (`VerifiedCat.nnCheck_avoids`), so the bridges stay in `|0⟩` whatever the faults. The bridges'
  data qubits are a device of the model: they need not exist.
* `VerifiedCat.pattern_cultivation_nn`: from an encoded `ψ`, any number of rounds with fewer than
  `d` faults. `VerifiedCat.pattern_cultivation_nn_noisy`: at least `d` rounds from any input on
  the data, as `VerifiedCat.pattern_cultivation_path`.
* `VerifiedCat.octagon_grid_cultivation`: the octagon codes at every distance `2 k + 1`, every
  check with `R ≥ 2 k + 1` rounds, every two-qubit gate between neighbours of the square grid.

Limits. The data sit in a row, not in the plane of the code, and every face check has a cat along
all `n` columns: the gates are nearest-neighbour, the layout is not local, and a face check costs
`O(n)` qubits and `O(n d)` parities instead of `O(1)`. A layout with the data in the plane and
short cats for the faces is not done. The paper's ring and ladders use one round and the order of
growth, certified by computer at `δ ≤ 9`; here `d` rounds of `n - 1` parities per check. Not new
as mathematics: the content is that the whole round, with gate-level faults, is checked in Lean.

The data in the plane (`FTQCLean/FT/Magic/Cultivation/Gadget.lean`, `OctagonLayout.lean`). A check
may be drawn once as a template (`VerifiedCat.Tmpl`): cat qubits at points of the grid, grown along
a tree, some coupled to the data qubit at an offset, and parities with their ancillas. Placed at a
point, it gives a check (`VerifiedCat.gCheck`); a cat qubit with no data qubit at its offset is a
bridge. Validity and locality of a template are finite statements, checked by `decide`.

* `VerifiedCat.round_cultivation`: the round theorem for any checks that measure the face
  generators and `M`, need no fault to measure, act on the data only, have `d` rounds of parities,
  and leave the bridges alone. `VerifiedCat.pattern_cultivation_nn_noisy` is an instance in
  substance.
* `VerifiedCat.octPos`: the octagon code drawn as the `4.8.8` lattice scaled by `8`, with every
  data qubit on a row `4 j` at an odd abscissa: octagon `(a, b)` centred at `(8 a, 8 b)` with its
  qubits at `(±1, ±4)`, `(±3, 0)`, `(±5, 0)`; square of cell `(x, y)` centred at `(8 x + 4, 8 y + 4)`
  with its qubits at `(±3, 0)`, `(-1, -4)`, `(1, 4)`; base qubit `i` at `(8 i + 5, 0)`.
  `VerifiedCat.faceFits`: the qubits of every face, boundary faces included, are at offsets of
  its template.
* `VerifiedCat.octTmpl` (`37` cat qubits, `16` parities a round) and `VerifiedCat.sqTmpl` (`14`
  cat qubits, `7` parities), found by a small search and checked by `decide`. A missing qubit of
  a boundary octagon leaves its tooth as a bridge, so one template serves all octagons.
* `VerifiedCat.combTmpl` (`OctagonComb.lean`): the check of `M` as one comb a data row (cat qubits
  on the row `4 j + 1` above the data, bridges on the row `4 j + 2`, ancillas between the cat
  qubits), the combs joined alternately on the left and on the right by a connector of `6`
  bridges and `3` parities. Valid and local for every `k`, by arithmetic.
* `VerifiedCat.octagon_local_cultivation`: for every `k` and `R ≥ 2 k + 1`, every two-qubit gate
  of every check, the check of `M` included, acts on neighbours of the square grid; every qubit of
  a face check lies within `6` of the face centre; the data qubits stay at `octPos`; and at least
  `2 k + 1` rounds from any input with fewer than `2 k + 1` faults leave a multiple of the magic
  state. `VerifiedCat.faceCheck_sites`, `VerifiedCat.combCheck_sites`: the qubits of each check
  are at distinct points, none on a data qubit it does not couple to.

Limits. The comb has `O(k²)` qubits and grows in time linear in its size; every check has
`2 k + 1` rounds of parities; positions are claimed per check, the ancillas and cat qubits of
different checks reusing points in time; faces are checked one after the other. Not new as
mathematics; the content is a checked local layout of the whole round.

## Constant rounds for the face checks

`FTQCLean/FT/Magic/Cultivation/OctagonFew.lean`. `VerifiedCat.rounds_reach_few`: a check with `R` rounds
that touches at most `R` data qubits needs no more: with fewer faults than rounds one round is
fault-free, and with at least `R` faults it is charged with the data qubits it touches.
`VerifiedCat.octagon_local_cultivation_few`: `8` rounds in each face check and `2 k + 1` in the
check of `M` keep the fault distance `2 k + 1` at every `k`, with the local layout.

Already in the library: one round per check suffices when the parities join all pairs of qubits of a
common generator (`VerifiedCat.colorCode_check`, `VerifiedCat.octagon_cultivation`, with
`VerifiedCat.Check.VerifiedFor`), at every distance; those parities are not nearest-neighbour. The
`2 k + 1` repetitions of the round there are for an unencoded input only.

The obstruction for the local check of `M` (`FTQCLean/FT/Magic/Cultivation/CutFault.lean`,
`OctagonCut.lean`). `VerifiedCat.Check.tree_cut_state`, `Check.tree_cut_run`: for any check whose
cat grows along a tree, a flip after one CNOT gate of the growth and a flip before each measurement
of a parity that crosses the cut are `1 + |X|` faults after which the data are left in a multiple of
`E₀ v + E₁ v`, `E₀` and `E₁` applying `U X U†` on the two sides of the cut. `VerifiedCat.comb_cut`:
for the comb, `k ≥ 1`, exactly one parity a round crosses the cut at the first connector, so `R + 1`
faults leave `E₀ (v + M v)`, with `E₀` on the data off the row `0` (`VerifiedCat.mem_cutSet`).
This error is not harmful by itself (`FTQCLean/FT/Magic/Cultivation/OctagonCutDetect.lean`,
`VerifiedCat.comb_cut_detected`): the square `(1, 0)` has one qubit on the row `0` and three off
it, and `U X U†` anticommutes with `Z` because `U` is diagonal, so both `E₀` and `E₁` anticommute
with the `Z` check of that square. On a state in the `+1` eigenspace of that check every slice of
the final state is in the `−1` eigenspace: the projection onto the code is `0`, for every `k ≥ 1`,
and the next `Z` check of the square detects it with certainty. So `comb_cut` bounds the check of
`M` alone; the fault distance of a whole round with constant `R` stays open (faults that also hide
the flipped `Z` check are not counted). For any planar layout of one cat with bounded degree, a
region of `~d` qubits has a boundary of `O(√d)` parities, which suggests `R = Ω(√d)` for a single
cat; not proved.

A cat with parities on all edges of a grid does not escape this in the sense of the charges, and
the bound `min(d, h R + 1)` with `h` the least boundary of a growth subtree is false (numerical, not
formalized). For a spine along the bottom row and teeth up the columns of an `H × W` grid (one cat
qubit per data qubit, `H W ≥ 4k² + 2k + 1`), subtrees of data weight `≥ d` have boundary `H ~ d`,
but a rectangle of `≥ d` cat qubits is made by growth faults on the tree edges it cuts and hidden by
masking the grid edges it cuts in every round: `t + R g` faults, with `(t + R g, d)` equal to
`(12, 17)`, `(17, 33)`, `(23, 65)`, `(33, 129)` for `R = 1` and `(56, 129)` for `R = 2`, that is
`O(R √d)`.

None of these cut errors is harmful alone (`FTQCLean/FT/Magic/Cultivation/CutHarmless.lean`,
`VerifiedCat.cut_harmless`): for every set `P`, the projection onto the code of `E_P ψ`,
`E_P = ∏_{q ∈ P} U X U†`, is a multiple of `ψ`, because `E_P` commutes with `M`, `M` is hermitian
and preserves the code, and its `+1` eigenvectors in the code form a line
(`VerifiedCat.proj_comm_line`, general). In the circuit model, `VerifiedCat.tree_cut_harmless`: for
every check of `M` grown along a tree, every cut and its masks (`VerifiedCat.Check.tree_cut_state`)
leave, for every outcome, a state whose projection onto the code with the bridges in `|0⟩` is a
multiple of `ψ`. A harmful attack has to combine a cut with errors that do not commute with `M`.
Numerically (exact state vectors, not formalized), for `k = 2` (`d = 5`) and the cuts of a
serpentine order of the data inside the row `0`, between rows, and inside the row `4`, no operator
on at most `3` further qubits makes the cut harmful, so such attacks cost at least `1 + R + 4 > d`;
for `k = 1` one further qubit can suffice, which costs `1 + R + 1 ≥ d`. The least weight that
corrects the syndrome of the comb cut is `d − 2` for `k ≤ 8` (integer programming).

`VerifiedCat.cut_data_harmless`: a cut `P` with any operators on a set `W` of data qubits before
and after the coupling is harmless if `|W ∪ P| < d` or `|W ∪ Pᶜ| < d` (because `E_P ψ = E_{Pᶜ} ψ`
and `E_P O E_P` stays on the support of `O`). A cut is worth the smaller of its two sides only.

The least number of faults for a harmful run of one check of `M` on the path comb, followed by the
ideal projection onto the code, in an effective model (numerical, exact state vectors, not
formalized). Model: one cut at a point of the serpentine order of the data (`1` growth fault and `R`
masks), a flip of the sign of the cat (`1` fault), and errors on data qubits before or after the
coupling (`1` fault each; a fault of a face check is counted as such an error). Two cuts cost
`2 + 2R` and are harmless alone. For `k = 1` (`d = 3`) a cut and one data error can be harmful:
`R + 2 ≥ d` faults. For `k = 2` (`d = 5`) no cut with `1` further fault (`R = 2`: `4` faults) and
no cut with `2` further faults (`R = 1`: `4` faults), over all `20` cuts, is harmful. So in this
model the minimum is `d` for `k = 1, 2` and `R = 1, 2, 3`. The cuts are those of the growth tree
of `VerifiedCat.combTmpl` (a spine of bridges in each comb with the cat qubits as leaves, the combs
joined by connectors): suffixes of the order row `0` left to right, then the rows `4 j` left to
right for odd `j` and right to left for even `j`; a cut at a single leaf is one data error. Not
covered: faults inside the rounds other than masks (flips of cat qubits between rounds), and
`k ≥ 3`. No bound on such
combinations is proved, and the charges of `VerifiedCat.rounds_reach_few` do not see the commutation, so constant `R` for the check of `M` in
the plane remains open.

## The probability of acceptance

`FTQCLean/FT/Magic/Cultivation/Acceptance.lean`, `AcceptRound.lean`. The readout of a check in the
circuit model projects the cat qubits on one string of `X` outcomes; a run gets one string with the
probability of its branch and accepts if the product of the outcomes is `+1`.

* `VerifiedCat.tree_outcome`: without faults, the probability of the string `s` is
  `2^{-(|C| + 1)} ‖v + ε_s M v‖²`. `VerifiedCat.card_accSigns`: `2^{|C| - 1}` strings are accepted.
  `VerifiedCat.tree_accept`: the probability of acceptance is `‖(v + M v)/2‖²`, which is `‖v‖²` for
  `M v = v`. `VerifiedCat.gCheck_accept` for template checks.
* `VerifiedCat.accProb`: the probability that a sequence of checks, each a finite family of
  branches, accepts. `VerifiedCat.accProb_line`: checks that keep a state on its line and accept it
  with certainty do so together. `VerifiedCat.accProb_mono`: if a noisy check's branches contain
  those without faults scaled by `√c`, the probability of acceptance is at least `∏ c` times.
* `VerifiedCat.octagon_round_accept`: any number of rounds without faults accept the magic state of
  the octagon code with certainty; noisy checks as above at least `∏ c_i`.
* `VerifiedCat.gCheck_length`: a template check has `2 N + 4 R P + 3 |T|` locations. With
  independent faults of rate `p` per location, the branch without fault gives `c = (1 - p)^L`, so
  the acceptance probability is at least `(1 - p)^{L_total}`, with `L_total = O(k² R)` a round and
  `R = 2 k + 1`, i.e. `(1 - p)^{O(k³)}` a round, `(1 - p)^{O(k⁴)}` for `2 k + 1` rounds.

Not proved: that a given Kraus noise model of rate `p` yields families with `Dom ((1 - p)^L)` (this
is the definition of the fault-free branch, not formalized as a channel); any bound better than the
fault-free branch. The bound `(1 - p)^L` is standard and weak; the formal content is that the
fault-free round accepts with certainty, summed over the accepted readout strings.

## Without verification

`VerifiedCat.unverified_two_faults` (`FTQCLean/FT/Magic/Cultivation/Unverified.lean`): the same circuit
without verified parities, with real `T` gates, on any self-dual doubly even code with one logical
qubit and `n` odd. For some order of growth of the cat, two faults let a wrong state pass, at every
distance. `VerifiedCat.unverified_harmful` is the general count, `1 + |L \ P|` faults. This is
Lemma 5 of arXiv:2611.24852 in circuit form; the paper describes the example with two faults in
words. The order is chosen for the attack; other orders may do better.

## The cost of postselection

`PostselectionCost.attempts_ge` (`FTQCLean/FT/Knill/PostselectionCost.lean`): if a protocol ends by
postselecting on the checks of a code (weight at most `w`, at most `Δ` checks at a qubit) after one
layer of independent `X` errors of rate `p`, the expected number of attempts is at least
`(1/ε)^c`, `c = p / (w² Δ log(1/p))`. This is an elementary bound for a simple model, in which only
the last layer has noise. No matching protocol and no crossover with distillation are proved.

## Relation to earlier work

* The gauging papers ask for a graph with Cheeger constant at least 1 (arXiv:2410.02213, Theorem on
  graph desiderata). For one logical qubit and a cat, no expansion is needed here.
* Chamberland and Noh (arXiv:2003.03049) already verify the GHZ state once in each check of the
  triangular color codes, with nearest-neighbour gates, by the parities of some pairs of its qubits.
  They treat `d = 3, 5, 7`, by numerical search, and leave larger distances open. Their notion is a
  `t`-flag circuit with `t = (d - 1) / 2`, which guarantees that `(d + 1) / 2` faults are needed, and
  they repeat the pair of a check and a round of error correction `(d - 1) / 2` times.
* arXiv:2409.17595, 2612.05984, 2612.17257 and 2610.06828 contain no such statement; the first says
  that GHZ states prevent the method at large distances.
* No statement of a bounded number of verifications at every distance was found in a search of
  arXiv on 24 December 2026. This is not a proof of novelty.

## The planar check of `M`: proved and open

Proved (Lean, no axiom beyond the standard three):

* `VerifiedCat.octagon_local_cultivation`, `VerifiedCat.octagon_local_cultivation_few`: every gate
  between neighbours of the square grid, fault distance `2 k + 1` with `8` rounds in each face
  check and `2 k + 1` rounds in the check of `M`.
* `VerifiedCat.octagon_round_accept`: acceptance with certainty without faults, at least `∏ c_i`
  with noise.
* `VerifiedCat.comb_cut`: in the charge sense, the comb check of `M` alone has fault distance at
  most `R + 1`.
* `VerifiedCat.comb_cut_detected`: that error flips the `Z` check of the square `(1, 0)`.
* `VerifiedCat.cut_harmless`, `VerifiedCat.tree_cut_harmless`: every cut of a check of `M` grown
  along a tree, with its masks, is harmless alone, at the level of the projection onto the code.
* `VerifiedCat.cut_data_harmless`: a cut `P` with operators on `W` is harmless if `|W ∪ P| < d` or
  `|W ∪ Pᶜ| < d`.

Numerical only (`docs/research/postselection/cultivation-scripts/`): in an effective model of one check of `M` on
the path comb, the least number of faults for a harmful run is `d` for `k = 1, 2` and
`R = 1, 2, 3`; a cat on a grid does not escape the charge-sense bound (`O(R √d)`).

Open: whether the path comb, or any planar check of `M`, keeps fault distance `2 k + 1` with a
number of rounds independent of `k`. A proof needs charges of the form "few data qubits times
factors of `M`" and a bound on the cost of undoing the syndrome of a cut.

## Not proved

* Fewer than `d` rounds on the final code after a gradual growth.
* The ladder and path circuits of Proposition 12 use fewer parities; they are not decided at `d > 9`.
* With constant rounds in the check of `M`, the planar layout (see the previous section).
* With two or more logical qubits the argument fails: two separate blocks have a piece each.

## Theorem 1 of arXiv:2611.24852

Formalized in `FTQCLean/FT/Magic/FaultCriterion/`. The results are those of the paper; the proof differs.

* `FaultCriterion.one_code_decides` (`Circuit.lean`): for a circuit of Clifford unitaries,
  postselected Pauli measurements and diagonal one-qubit gates that prepares a target `τ` and ends
  with an ideal decoder, there are a stabilizer code `C` with one qubit for each gate and linear maps
  `D` and `E` such that a fault configuration `F` is harmless if and only if `D F ≠ 0` or
  `Π_C E(F) |χ⟩` lies on the line of `Π_C |χ⟩`. Here `χ` is the resource state of the gates. If
  `D F ≠ 0` the run is discarded. `Z` faults after gates have `D = 0` and `E = Z`. The code `C`
  encodes as many qubits as the output code. `one_code_decides_t` is the case of `T` and `T†`.
* Hypotheses: the run without faults is kept and gives `τ`, and every Pauli operator that fixes `τ`
  is a stabilizer of the decoder. They are those of the paper.
* Instance (`Cultivation.lean`): `round_one_code_decides` proves the hypotheses for one round on every
  self-dual CSS code with one logical qubit, an odd number of qubits and a pattern of `T` and `T†`:
  from `|0⟩`, the `X` checks of the faces, `U†`, the measurement of `X^{⊗ n}`, `U`, and the ideal
  decoder. `octagon_one_code_decides` is the case of the octagon codes at every distance, with a
  `[[7, 1, 3]]` code first. Each measurement is one operation, so this is not a circuit of two-qubit
  gates, and its fault distance is not computed.
* Faults: at every operation an arbitrary Pauli error on any qubits after it, and a wrong outcome of
  a measurement. The decoder has no faults.
* Proof. No normal form of stabilizer states and no injection of gates is used. A gate is
  `∑ b, g b |b⟩⟨b|`, so the runs with projectors in place of the gates form a map `M_F` from bits to
  the register. Pairs of Pauli operators act on maps from the left and the right. The pairs that fix
  `M_0` up to a scalar contain a Lagrangian subspace, which is followed through the circuit
  (`Invariant.lean`). `M_0† M_0` is a multiple of `Π_C` by its Pauli expansion (`Criterion.lean`).

The number of gates (`TCount.lean`), from `Z` faults after gates only:

* `FaultCriterion.exists_code_of_harmless`: fault distance `d` gives a code on the gates with
  distance at least `d` and as many encoded qubits as the output (Corollary 21 with Lemma 15 (ii)).
* `FaultCriterion.card_gates_ge`: at least `k + 2 (d - 1)` gates, by the quantum Singleton bound.
* `FaultCriterion.card_gates_ge_five`: at least `11` gates for `d = 5`.

* `FaultCriterion.card_gates_ge_rains`: at least `3 d - 4` gates for odd `d ≤ 15` and `3 d - 6`
  for even `d ≤ 16`, the bound of Theorem 3 that comes from Rains.

The bound of Rains (`FTQCLean/Stabilizer/Bounds/RainsSmall.lean`, `StabCode.rains_odd`,
`StabCode.rains_even`): a stabilizer code with `k ≥ 1` and distance `2 t + 1` has at least `6 t - 1`
qubits, and with distance `2 t + 2` at least `6 t`, for `1 ≤ t ≤ 7`, degenerate codes included. This
is Theorem 15 of Rains, arXiv:quant-ph/9611001, for small `t`; the bound itself is known. The proof
here: an exact rational simplex method finds a certificate of the shadow linear program at `n = 6 t - 2`
and `n = 6 t - 1`, `decide` checks it (the whole file takes about a minute), and lengthening by a
qubit in `|0⟩` covers shorter codes. Certificates exist for every `t ≤ 8`; those for `t = 8` exceed
the default limits of the elaborator. A proof for all `t` would need a formula for the certificates,
which was not found; Rains' own proof goes through invariant theory of self-dual codes.

Of the other bounds of Theorem 3, `d + 7` rests on an exhaustive search of about `10^11` codes
(arXiv:2610.31115) and is not formalized. `2 d` has a short written proof there; it would add one
gate at `d = 3` and is not formalized.


Theorem 22, the fault distance of a circuit and of its code on the gates:

* `FaultCriterion.harmless_of_weight_lt` (`TCount.lean`): if `Z` faults on fewer than `d` gates are
  harmless, a fault configuration is harmless when its error on the gates is equivalent to one on
  fewer than `d` gates. This is the lower bound `min(d_C, d_sp)` of the first part.
* `FaultCriterion.exists_distillation_circuit` (`Converse.lean`), the second part: for a code `C`
  on `t` qubits that collapses the errors of weight below `d` on `|T⟩^{⊗ t}`, preparing the `T`
  states, measuring once each of the generators of a basis of `C` and the ideal decoder tolerate
  `d - 1` faults. The circuit outputs a state of `C` without faults, so the decoder does no work then.
  Only the preparation has `T` gates. This part is in the circuit model of `FT/Gadget/Cat/VerifiedCat`, with
  arbitrary operators as faults, and not in the model of `one_code_decides`.
* `FaultCriterion.fifteen_gates`: `15` gates `T` and fault distance `3`, from the `[[15, 1, 3]]` code.
  The paper has the same count, also with one round of comparison.

In its general construction the paper compares the qubits of each cat in `d - 1` rounds, each with the parities of a connected
graph. Here one round with all pairs is enough. For a generator of weight `w` that is `w (w - 1) / 2`
parities at once, against `(d - 1) (w - 1)` or more, so it is fewer rounds and not always fewer gates.
The proof splits the input into eigenvectors of the measured operator and uses the invariant of the
verified cats for each part.

Not formalized: gates that are not diagonal or act on several qubits (Proposition 16), feedforward
(Proposition 14), uniqueness of `E`, and that the least number of gates equals that of distillation.

## Distance of the triangular `6.6.6` family: a partial argument, not formalized

Let `d = 2M + 1` and `m = 3M`. Take the points `(a, b, c)` with `a, b, c ≥ 0` and `a + b + c = m`.
Points with `a - b ≡ 1 (mod 3)` are faces, the others are the `(3d² + 1)/4` qubits, and a face
contains the qubits next to it. Let `C` be a set of qubits of odd size that meets every face evenly.

* The rows `a ∈ {3j + 1, 3j + 2, 3j + 3}` are a union of faces of one colour, which cover all
  qubits off the side `a = 0`. So `C` has an even number of qubits in each of these `M` blocks and an
  odd number on the side `a = 0`. The same holds for `b` and `c`.
* If `C` meets every block in one direction, then `|C| ≥ 1 + 2M = d`.
* If `C` misses the block `j` of `a`, no face meets both sides of it, so the part of `C` with
  `a ≤ 3j` is again such a set and is no larger.

What is left is a set confined away from all three corners, a string net with three arms. An
exhaustive count of the `2^|F|` sets gives `1` such set at `d = 5` and `536` at `d = 7`; all have
weight at least `d`. A proof must count two arms in one block, which parity alone does not give. A
linear certificate from the pairings inside the faces does not reach `d` (its value is 2.25 at
`d = 7` and `9`).

The checks of `VerifiedCat.colorCode_check` and `colorCode_cultivation` use the same `T` gate on
every qubit and need a doubly even code (`4.8.8`). The `6.6.6` family needs a pattern of `T` and
`T†`; `VerifiedCat.exists_check` allows it, but the magic state is not worked out there.
